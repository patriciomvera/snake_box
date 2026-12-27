import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2478461 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 102266124582956) (lf 155653) (lf 155653)) (lf 97318524526761) (lf 14698569883) (lf 3350935)) (node (node (lf 5435957261) (lf 15301640259) (lf 5435957261) (lf 5435957261)) (lf 69823216705567) (lf 129757943210210) (lf 3375425)) (node (node (lf 1302559) (lf 138553766936676) (lf 1302559) (lf 1302559)) (lf 44535120453641) (lf 68726792429613) (lf 3457383)) (node (lf 22542605918217) (lf 14430150867) (lf 8523833451) (lf 15435874311))) (node (node (node (lf 2483134469) (lf 13893025846) (lf 2483134469) (lf 2483134469)) (lf 34638307581975) (lf 121510733455517) (lf 3211543)) (node (node (lf 1269907) (lf 125357748158536) (lf 1269907) (lf 1269907)) (lf 1441187619047604256) (lf 1071984270166769830) (lf 3490121)) (node (lf 53330676293663) (lf 745551) (lf 139104127590605) (lf 3375481)) (node (lf 1044931881915957384) (lf 990910679573217476) (lf 1711436586065690716) (lf 10201096216))) (node (node (node (lf 40134925950981) (lf 117660227125306) (lf 40134925950981) (lf 40134925950981)) (lf 94905178124557991190806554) (lf 123710025195735) (lf 3326241)) (node (node (lf 17044108140563) (lf 1966159) (lf 17044108140563) (lf 17044108140563)) (lf 55530505183301) (lf 128108608659625) (lf 3473749)) (node (lf 2886000675) (lf 7315497029) (lf 16175194349) (lf 3359103)) (node (lf 11068262641749675245580) (lf 119311441764505) (lf 1148555359906676926) (lf 12215091254))) (node (node (node (lf 6198790635083801870468) (lf 125357211287616) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 16979959965) (lf 6778806307) (lf 3178801)) (node (node (lf 118209782210711) (lf 123159664394326) (lf 118209782210711) (lf 118209782210711)) (lf 125908377182341) (lf 136904835670185) (lf 3277151)) (node (lf 56628540153895) (lf 53331750395977) (lf 2056403) (lf 12885426183)) (node (lf 11879702699) (lf 9150593986187843240136) (lf 16980385985) (lf 17046929534)))) (node (node (node (node (lf 1106053) (lf 116559775957036) (lf 1106053) (lf 1106053)) (lf 132503030833321) (lf 53332555817045) (lf 3514795)) (node (node (lf 3288604689) (lf 1966147) (lf 3288604689) (lf 3288604689)) (lf 106115691372719) (lf 1892455) (lf 3522881)) (node (node (lf 6375612447) (lf 138553901154406) (lf 6375612447) (lf 6375612447)) (lf 12101532526851584983048) (lf 13429720636300764741676) (lf 3441003)) (node (lf 26940786647049) (lf 14430134419) (lf 8255135803) (lf 16643981319))) (node (node (node (lf 1155205) (lf 125356540198966) (lf 1155205) (lf 1155205)) (lf 1396149973036613654) (lf 1826911) (lf 3375385)) (node (node (lf 1286291) (lf 138551887888456) (lf 1286291) (lf 1286291)) (lf 12953575601) (lf 57731273498697) (lf 3244363)) (node (lf 53330676293649) (lf 1695949) (lf 9298226494919463764140) (lf 3473785)) (node (lf 58827831877675) (lf 1540282755446358038) (lf 16980599021) (lf 13892780056))) (node (node (node (lf 40134926082057) (lf 16107651130) (lf 40134926082057) (lf 40134926082057)) (lf 1532061) (lf 9371954918371161129118) (lf 3227943)) (node (node (lf 47830836387863) (lf 16912449615) (lf 47830836387863) (lf 47830836387863)) (lf 55531042086981) (lf 136904835915977) (lf 3408215)) (node (lf 55528088969251) (lf 15906513101) (lf 16175177961) (lf 3473791)) (node (lf 1062946280693907596) (lf 136903762043081) (lf 17114833089) (lf 1597596))) (node (node (node (lf 647185) (lf 138551351017536) (lf 647185) (lf 647185)) (lf 35738356244527) (lf 15504023779) (lf 3408183)) (node (node (lf 18143619768329) (lf 136353804124246) (lf 18143619768329) (lf 18143619768329)) (lf 1630279) (lf 7315742763) (lf 3408225)) (node (lf 100616656707747) (lf 12396644407632502292496) (lf 25233924200) (lf 13422362631)) (node (lf 16040452263) (lf 1794139) (lf 16175079617) (lf 105564391079976)))) (node (node (node (node (lf 1204359) (lf 136350985551916) (lf 1204359) (lf 1204359)) (lf 3959873587) (lf 68725987057749) (lf 3195149)) (node (node (lf 11879456905) (lf 16912449603) (lf 11879456905) (lf 11879456905)) (lf 140200551866551) (lf 13208364209916567371846) (lf 3211591)) (node (node (lf 6375858207) (lf 138555109113976) (lf 6375858207) (lf 6375858207)) (lf 119310502109321) (lf 130307900350637) (lf 3285391)) (node (lf 10920940888539839889416) (lf 186923151433810) (lf 16980598971) (lf 17046683655))) (node (node (node (lf 319495) (lf 138550679928886) (lf 319495) (lf 319495)) (lf 12282282134) (lf 69825498701911) (lf 3522841)) (node (node (lf 1253509) (lf 14362001487) (lf 1253509) (lf 1253509)) (lf 680003) (lf 57731273269289) (lf 3178833)) (node (lf 106113677910169) (lf 1794255) (lf 69826438291503) (lf 3219847)) (node (lf 102815948431523) (lf 999917878962176198) (lf 69827243663423) (lf 125354526933016))) (node (node (node (lf 92918464454789) (lf 12885450816) (lf 92918464454789) (lf 92918464454789)) (lf 16980074653) (lf 53332555735073) (lf 3424553)) (node (node (lf 84023517438318590189256710) (lf 117661971955796) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 97926681115943859833552900) (lf 132506789388489) (lf 3539287)) (node (lf 55528088969221) (lf 647239) (lf 1007715) (lf 10201653272)) (node (lf 4228259887) (lf 136904298930389) (lf 17114734817) (lf 14228357204))) (node (node (node (lf 1302673) (lf 1695811) (lf 1302673) (lf 1302673)) (lf 35738356211743) (lf 15504007331) (lf 3522871)) (node (node (lf 153933775577096) (lf 126458870415456) (lf 153933775577096) (lf 153933775577096)) (lf 98531217821735768159698950) (lf 109412288176133265261609002) (lf 3514795)) (node (lf 127005875314855) (lf 1728595) (lf 25233924200) (lf 14227767303)) (node (lf 35737416622125) (lf 6241869851) (lf 1144052859925168320) (lf 116559507521576)))) (node (node (node (node (lf 1597603) (lf 105565330604086) (lf 1597603) (lf 1597603)) (lf 3959840787) (lf 12839492374438441861196) (lf 3260687)) (node (node (lf 1812127763) (lf 13893173320) (lf 1812127763) (lf 1812127763)) (lf 1581121) (lf 13208364209366475784230) (lf 3375433)) (node (lf 14966841503) (lf 8560262142083443769480) (lf 132507057823917) (lf 3359091)) (node (lf 96768366002312) (lf 119311307530437) (lf 16846250171) (lf 94568200896536))) (node (node (node (lf 1368199) (lf 109963645616186) (lf 1368199) (lf 1368199)) (lf 11585104751532957909034) (lf 69825364418591) (lf 3326235)) (node (node (lf 1745053) (lf 15301640271) (lf 1745053) (lf 1745053)) (lf 1728707) (lf 66527500509225) (lf 3293523)) (node (lf 8265006124671624773784) (lf 1053962173398220994) (lf 140203907735783) (lf 3441021)) (node (lf 26941055131685) (lf 999917328870719638) (lf 1720444884831944766) (lf 138548666662936))) (node (node (node (lf 92919001391241) (lf 13893107776) (lf 92919001391241) (lf 92919001391241)) (lf 12953428125) (lf 1585320401323032608) (lf 3260715)) (node (node (lf 100615985504407) (lf 16107864148) (lf 100615985504407) (lf 100615985504407)) (lf 125908377215173) (lf 128108474212521) (lf 3277149)) (node (lf 30239321546787) (lf 1695943) (lf 811059) (lf 12214255623)) (node (lf 4228243495) (lf 136904298930377) (lf 16980582625) (lf 15436316774))) (node (node (node (lf 1695919) (lf 14362001475) (lf 1695919) (lf 1695919)) (lf 34638576148527) (lf 13134550210374361710628) (lf 3522875)) (node (node (lf 14563877001) (lf 139653010145376) (lf 14563877001) (lf 14563877001)) (lf 8486466157489704943750) (lf 68726792478821) (lf 3424613)) (node (lf 6715398561535624495238) (lf 6107619411) (lf 8523849851) (lf 15033171975)) (node (lf 35737416605713) (lf 14967087323) (lf 3227907) (lf 126455112319016))))) (node (node (node (node (node (lf 286725) (lf 105564659515436) (lf 286725) (lf 286725)) (lf 106114751783081) (lf 16846119067) (lf 3416479)) (node (node (lf 2214731785) (lf 15302418532) (lf 2214731785) (lf 2214731785)) (lf 69823216672815) (lf 127558718603460) (lf 3408193)) (node (node (lf 2214846491) (lf 139653278580836) (lf 2214846491) (lf 2214846491)) (lf 44535120437257) (lf 59930162339885) (lf 3506535)) (node (lf 26940786663433) (lf 14698586323) (lf 8523833435) (lf 15436144742))) (node (node (node (lf 4630814725) (lf 116560447045686) (lf 4630814725) (lf 4630814725)) (lf 1396149973036711974) (lf 139103053717709) (lf 3227927)) (node (node (lf 14161207443) (lf 126457259802696) (lf 14161207443) (lf 14161207443)) (lf 1441187619047604256) (lf 1071983720075411622) (lf 3539273)) (node (lf 35736342700049) (lf 876623) (lf 139104127590573) (lf 3408249)) (node (lf 127555161366664) (lf 1761367) (lf 208915598884972) (lf 13087473688))) (node (node (node (lf 22541666230281) (lf 123157785346106) (lf 22541666230281) (lf 22541666230281)) (lf 12819325099) (lf 123710025195679) (lf 3195173)) (node (node (lf 30238247673875) (lf 1966287) (lf 30238247673875) (lf 30238247673875)) (lf 55531042054213) (lf 136905372803303) (lf 3490133)) (node (lf 3422871587) (lf 7315628109) (lf 16175194345) (lf 3383707)) (node (lf 11068532859376786292772) (lf 123709622509769) (lf 17114833145) (lf 12483526714))) (node (node (node (lf 7379382255801213173892) (lf 126456722931776) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1135012671697289372) (lf 7181492323) (lf 3260721)) (node (node (lf 6715326495144419672198) (lf 125358687682646) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 7822338331541218279556) (lf 8855486620552901755048) (lf 3318163)) (node (lf 88858040197222780681601030) (lf 53331750395921) (lf 1859795) (lf 12886007872)) (node (lf 16040468655) (lf 9150593986187843240088) (lf 16712081633) (lf 94569274638376)))) (node (node (node (node (lf 1204357) (lf 123156845821996) (lf 1204357) (lf 1204357)) (lf 106114751733905) (lf 68725987057755) (lf 3547567)) (node (node (lf 5436088337) (lf 1966275) (lf 5436088337) (lf 5436088337)) (lf 106115691372703) (lf 61029942616103) (lf 3547567)) (node (node (lf 2080595991) (lf 16644964472) (lf 2080595991) (lf 2080595991)) (lf 12101532530700077023240) (lf 132507057873125) (lf 3309933)) (node (lf 57727649128457) (lf 14698569875) (lf 17114833147) (lf 16644104312))) (node (node (node (lf 1613957) (lf 126456051843126) (lf 1613957) (lf 1613957)) (lf 104465886920854) (lf 53332690034775) (lf 3408153)) (node (node (lf 1745043) (lf 139651399532616) (lf 1745043) (lf 1745043)) (lf 1581233) (lf 57731273498665) (lf 3260747)) (node (lf 10625756950164884619280) (lf 1679555) (lf 1957999) (lf 3506553)) (node (lf 58827831861283) (lf 1540278906820018198) (lf 2072813) (lf 116558433779736))) (node (node (node (lf 79790579942186610048679940) (lf 136351925076026) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 2072763) (lf 1843297) (lf 3309863)) (node (node (lf 47832447000599) (lf 16913129596) (lf 47832447000599) (lf 47832447000599)) (lf 55531042021381) (lf 136904835915945) (lf 3424599)) (node (lf 55528357404707) (lf 15906480325) (lf 16175177905) (lf 3506559)) (node (lf 1433647) (lf 119311441666201) (lf 17114800369) (lf 13423050824))) (node (node (node (lf 647199) (lf 139650862661696) (lf 647199) (lf 647199)) (lf 35738356244511) (lf 15772459235) (lf 3424567)) (node (node (lf 153933775577110) (lf 138552827412566) (lf 153933775577110) (lf 153933775577110)) (lf 56630687899719) (lf 7449960547) (lf 3440993)) (node (lf 127004935774371) (lf 132506252353737) (lf 25233924200) (lf 13422878792)) (node (lf 16040583343) (lf 6376104027) (lf 1144052860462170336) (lf 109962437656616)))) (node (node (node (node (lf 1335431) (lf 138550008840236) (lf 1335431) (lf 1335431)) (lf 3691405347) (lf 68725987057741) (lf 3162383)) (node (node (lf 14026940553) (lf 16913031292) (lf 14026940553) (lf 14026940553)) (lf 140200551833775) (lf 13208364209916567371814) (lf 3227975)) (node (node (lf 12819112095) (lf 139654620758136) (lf 12819112095) (lf 12819112095)) (lf 8560262142083443769540) (lf 139104127639725) (lf 3309935)) (node (lf 10920940892388331929608) (lf 186922681647172) (lf 17114816747) (lf 17046757502))) (node (node (node (lf 581639) (lf 105565599039546) (lf 581639) (lf 581639)) (lf 104465886920854) (lf 53332690001951) (lf 3195163)) (node (node (lf 14295441541) (lf 14362992726) (lf 14295441541) (lf 14295441541)) (lf 811075) (lf 66527500738633) (lf 3211601)) (node (lf 88521223381137) (lf 1925327) (lf 13503516619794991923246) (lf 3375485)) (node (lf 1053944579064430763) (lf 999917878962176150) (lf 69826438225983) (lf 126454038577176))) (node (node (node (lf 92919001325701) (lf 13087801408) (lf 92919001325701) (lf 92919001325701)) (lf 1581229) (lf 1585320401457348688) (lf 3457321)) (node (node (lf 84023517546408279781031942) (lf 123159530176596) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 117111747322053) (lf 132506789388457) (lf 3178845)) (node (lf 55528357404677) (lf 778319) (lf 1007699) (lf 1277959)) (node (lf 7449485359) (lf 136903762026697) (lf 17114734785) (lf 14362574934))) (node (node (node (lf 1433745) (lf 1695939) (lf 1433745) (lf 1433745)) (lf 69823350956087) (lf 1876069) (lf 3359035)) (node (node (lf 10268893321) (lf 16107962464) (lf 10268893321) (lf 10268893321)) (lf 127008023060679) (lf 16040960235) (lf 3539297)) (node (lf 100617059360931) (lf 5839167571) (lf 16712016089) (lf 14228185172)) (node (lf 35737416622121) (lf 6376087635) (lf 1135043461647171776) (lf 117659019165736)))) (node (node (node (node (lf 873787397950718084) (lf 12214362166) (lf 873787397950718084) (lf 873787397950718084)) (lf 1499191) (lf 12839492372788973043788) (lf 3293455)) (node (node (lf 3422740499) (lf 116561655005256) (lf 3422740499) (lf 3422740499)) (lf 35738356162593) (lf 1071984270166999238) (lf 3408201)) (node (lf 1318945) (lf 8560262142083443753096) (lf 139104396091597) (lf 3391859)) (node (lf 127555161366694) (lf 14295916741) (lf 16846119099) (lf 100065759117336))) (node (node (node (lf 1630343) (lf 12482895930) (lf 1630343) (lf 1630343)) (lf 11585104751532957909018) (lf 105784551419033653416149022) (lf 3178785)) (node (node (lf 1745029) (lf 15302516836) (lf 1745029) (lf 1745029)) (lf 1859779) (lf 132506789404901) (lf 3375445)) (node (lf 8265006124671490523280) (lf 5436448837) (lf 132507192058031) (lf 3473789)) (node (lf 59926672416811) (lf 123709622509781) (lf 1720444884026638398) (lf 139648178307096))) (node (node (node (lf 110511187435657) (lf 116561118134336) (lf 110511187435657) (lf 110511187435657)) (lf 1417373) (lf 8302034753247350751392) (lf 3309867)) (node (node (lf 118208171548823) (lf 136353669906516) (lf 118208171548823) (lf 118208171548823)) (lf 117111478853765) (lf 136905372803273) (lf 3342685)) (node (lf 56627600613411) (lf 1827023) (lf 679987) (lf 12214919222)) (node (lf 7449468967) (lf 123709622395033) (lf 16980582593) (lf 1966236))) (node (node (node (lf 927837191354318982) (lf 14362894422) (lf 927837191354318982) (lf 927837191354318982)) (lf 34638576148511) (lf 13134568224772871192612) (lf 3211583)) (node (node (lf 972865490711134344) (lf 126459138850916) (lf 972865490711134344) (lf 972865490711134344)) (lf 1646665) (lf 59930565189677) (lf 3457381)) (node (lf 8486285992611741450374) (lf 5839151123) (lf 8389615723) (lf 15033491552)) (node (lf 35737416572945) (lf 14832853203) (lf 3252619) (lf 16107503656))))) (node (node (node (node (node (lf 286739) (lf 109962706092076) (lf 286739) (lf 286739)) (lf 132503030849705) (lf 9224371956933029675162) (lf 3449251)) (node (node (lf 3288473609) (lf 15435874371) (lf 3288473609) (lf 3288473609)) (lf 96114251527134608856825886) (lf 129757741859012) (lf 3440961)) (node (node (lf 2214846487) (lf 16108011622) (lf 2214846487) (lf 2214846487)) (lf 57729796874249) (lf 68726792233005) (lf 3539303)) (node (lf 57727649128487) (lf 14295916691) (lf 8523833403) (lf 1966087))) (node (node (node (lf 1122437) (lf 117659958689846) (lf 1122437) (lf 1122437)) (lf 1396149973036711958) (lf 121510330736797) (lf 3277079)) (node (node (lf 1253523) (lf 16107765832) (lf 1253523) (lf 1253523)) (lf 175926222913568) (lf 1908841) (lf 3162443)) (node (lf 53328528744465) (lf 876635) (lf 130307497500845) (lf 3424633)) (node (lf 32438747504683) (lf 52232641372183) (lf 208915598884956) (lf 109961363914776))) (node (node (node (lf 40133852274697) (lf 125356808634426) (lf 40133852274697) (lf 40133852274697)) (lf 1581243) (lf 140202833862871) (lf 3309861)) (node (node (lf 47830433718291) (lf 16643981391) (lf 47830433718291) (lf 47830433718291)) (lf 46734143692805) (lf 132506789404873) (lf 3539285)) (node (lf 124256223805603) (lf 6241755149) (lf 16175194321) (lf 3408255)) (node (lf 11068532859376786292748) (lf 136904298930391) (lf 17114833137) (lf 12886179904))) (node (node (node (lf 1207006482650996740) (lf 16107700288) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 1564735) (lf 6913024035) (lf 3309873)) (node (node (lf 7895918115861830975622) (lf 126458199326806) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 8412634141899923931268) (lf 7449976939) (lf 3342687)) (node (lf 88859811084653856798556166) (lf 53331750363153) (lf 16779067602) (lf 548871)) (node (lf 12819226795) (lf 9150562459341049888920) (lf 16712081601) (lf 100066832859176)))) (node (node (node (node (lf 1335429) (lf 125355869110316) (lf 1335429) (lf 1335429)) (lf 132503030800529) (lf 68725718605909) (lf 3178761)) (node (node (lf 5436219409) (lf 16643981379) (lf 5436219409) (lf 5436219409)) (lf 105015911309487) (lf 56631493189671) (lf 3178821)) (node (node (lf 4228112407) (lf 16913399932) (lf 4228112407) (lf 4228112407)) (lf 12101532530700077006856) (lf 132507057873069) (lf 3211631)) (node (lf 10920688686960707141640) (lf 1744981) (lf 16980599019) (lf 16912449543))) (node (node (node (lf 73735) (lf 16107618358) (lf 73735) (lf 73735)) (lf 12752183462) (lf 69825498701915) (lf 3424537)) (node (node (lf 1286297) (lf 14227767375) (lf 1286297) (lf 1286297)) (lf 565315) (lf 66527500755017) (lf 3293515)) (node (lf 10625756967207516225552) (lf 1794253) (lf 69826438324327) (lf 3539321)) (node (lf 10994736874783114616866) (lf 1540282755446259734) (lf 2089087) (lf 117657945423896))) (node (node (node (lf 79791760533807327459983364) (lf 138550948364346) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12550774941) (lf 53332690051153) (lf 3326247)) (node (node (lf 47832446984211) (lf 17046683727) (lf 47832446984211) (lf 47832446984211)) (lf 97926090784102505085681668) (lf 128108608430249) (lf 3473751)) (node (lf 24741763391493) (lf 1695823) (lf 16175145169) (lf 3539327)) (node (lf 3288719403) (lf 136903762043033) (lf 17114800353) (lf 1278031))) (node (node (node (lf 647215) (lf 13422362691) (lf 647215) (lf 647215)) (lf 69823350956091) (lf 15369789603) (lf 3473719)) (node (node (lf 153933305790472) (lf 139652339056726) (lf 153933305790472) (lf 153933305790472)) (lf 98530627489893313900199942) (lf 8255299691) (lf 3473761)) (node (lf 100617059377319) (lf 132505178546321) (lf 3080313) (lf 1695751)) (node (lf 1450033) (lf 6241869907) (lf 1144052860462170304) (lf 11274936360)))) (node (node (node (node (lf 1335443) (lf 139649520484396) (lf 1335443) (lf 1335443)) (lf 3691405331) (lf 68725718556749) (lf 3211535)) (node (node (lf 14027071633) (lf 17046683715) (lf 14027071633) (lf 14027071633)) (lf 140200551833759) (lf 13208337187768711561254) (lf 3260743)) (node (node (lf 12819095703) (lf 139654889193596) (lf 12819095703) (lf 12819095703)) (lf 8560226109437932765320) (lf 139104396091621) (lf 3342703)) (node (lf 10920940892388331913224) (lf 1531274456545771588) (lf 17114816731) (lf 10470227992))) (node (node (node (lf 1122439) (lf 12482797626) (lf 1122439) (lf 1122439)) (lf 104465886920854) (lf 69825498701855) (lf 3244315)) (node (node (lf 1745049) (lf 15033172047) (lf 1745049) (lf 1745049)) (lf 1614019) (lf 66527500738601) (lf 3244369)) (node (lf 123705863938193) (lf 1794243) (lf 13503584176538449985582) (lf 3391869)) (node (lf 1053944579064422562) (lf 972895731106496662) (lf 1720444884832075870) (lf 16107372568))) (node (node (node (lf 110511187370117) (lf 109964048269376) (lf 110511187370117) (lf 110511187370117)) (lf 1581213) (lf 1585320401457348640) (lf 3522857)) (node (node (lf 100615582834835) (lf 125358553464916) (lf 100615582834835) (lf 100615582834835)) (lf 125907840344261) (lf 136904835899593) (lf 3195229)) (node (lf 10773348923200854310916) (lf 909391) (lf 1007667) (lf 1278087)) (node (lf 3154468903) (lf 119311307448473) (lf 17114603713) (lf 15033663584))) (node (node (node (lf 1695889) (lf 14227767363) (lf 1695889) (lf 1695889)) (lf 69823350956079) (lf 13134568226422340206660) (lf 3391803)) (node (node (lf 14563877015) (lf 136354475212896) (lf 14563877015) (lf 14563877015)) (lf 7896134315035445444742) (lf 16846282987) (lf 3195235)) (node (lf 127005875298467) (lf 6107603027) (lf 16712007896) (lf 14362001415)) (node (lf 35737416605737) (lf 8255168603) (lf 3187075) (lf 123156577386536)))) (node (node (node (node (lf 2483101701) (lf 13087719478) (lf 2483101701) (lf 2483101701)) (lf 34638307680295) (lf 123709890978005) (lf 3326223)) (node (node (lf 5570224147) (lf 117661166649416) (lf 5570224147) (lf 5570224147)) (lf 175926223028272) (lf 1071984270166999206) (lf 3424585)) (node (lf 35736342749209) (lf 647245) (lf 139104396091565) (lf 3424627)) (node (lf 1044931881915957384) (lf 14564368581) (lf 2072701) (lf 102264782405656))) (node (node (node (lf 1122313) (lf 13893058618) (lf 1122313) (lf 1122313)) (lf 11585104751532957843482) (lf 105785658228184424664121374) (lf 3211553)) (node (node (lf 954848893111255172) (lf 15435874383) (lf 954848893111255172) (lf 954848893111255172)) (lf 1613893) (lf 136904835916005) (lf 3391829)) (node (lf 1335331) (lf 6241787981) (lf 140203907735727) (lf 3506557)) (node (lf 59926403964965) (lf 119311441764553) (lf 17114718431) (lf 11275567144))) (node (node (node (lf 110512261177481) (lf 117660629778496) (lf 110512261177481) (lf 110512261177481)) (lf 2072749) (lf 6913040483) (lf 3522861)) (node (node (lf 118209782161559) (lf 138552693194836) (lf 118209782161559) (lf 118209782161559)) (lf 125907571875973) (lf 136905372803241) (lf 3211615)) (node (lf 30239724216359) (lf 1958095) (lf 1666398938913718322) (lf 12482723847)) (node (lf 7449600047) (lf 136904298930329) (lf 16980517089) (lf 16644276344))) (node (node (node (lf 1187857) (lf 15033172035) (lf 1187857) (lf 1187857)) (lf 69823216705591) (lf 13134568226422339960868) (lf 3277119)) (node (node (lf 1270064574955216914) (lf 16107995236) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 44535120453701) (lf 68726792478765) (lf 3359079)) (node (lf 8486322024707295297670) (lf 6107586579) (lf 8389615707) (lf 15301640199)) (node (lf 11215841098488869093392) (lf 14967070931) (lf 3285391) (lf 136350717116456))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13892943916) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 97318390276241) (lf 1810525) (lf 3482023)) (node (node (lf 5435957257) (lf 15436636262) (lf 5435957257) (lf 5435957257)) (lf 96114251522628260181950494) (lf 129757943210180) (lf 3506497)) (node (node (lf 4228128799) (lf 136354877866086) (lf 4228128799) (lf 4228128799)) (lf 12101532530700077023300) (lf 13429788191944845590604) (lf 3359083)) (node (lf 57727112241161) (lf 14698602707) (lf 8255266875) (lf 1966215))) (node (node (node (lf 13221568645) (lf 123157516910646) (lf 13221568645) (lf 13221568645)) (lf 1396146124410372118) (lf 139103053717661) (lf 3326231)) (node (node (lf 14295441555) (lf 136352864600136) (lf 14295441555) (lf 14295441555)) (lf 1581247) (lf 66527500755045) (lf 3195211)) (node (lf 53330676293657) (lf 12175328519692063703106) (lf 139104127393965) (lf 3449251)) (node (lf 32438613270563) (lf 1540282755446358086) (lf 208915598770268) (lf 10201194520))) (node (node (node (lf 40134926016521) (lf 126456320278586) (lf 40134926016521) (lf 40134926016521)) (lf 1532077) (lf 140202699612375) (lf 3211559)) (node (node (lf 30238650343447) (lf 16644694136) (lf 30238650343447) (lf 30238650343447)) (lf 55530236715013) (lf 132506789404841) (lf 3359063)) (node (lf 24741763391523) (lf 14027432133) (lf 16175194289) (lf 3441023)) (node (lf 11068532859376786243596) (lf 123709622509721) (lf 17114833121) (lf 1278019))) (node (node (node (lf 385041) (lf 136352327729216) (lf 385041) (lf 385041)) (lf 35738356244535) (lf 106993846205060452603936802) (lf 3359031)) (node (node (lf 1253401) (lf 16107880534) (lf 1253401) (lf 1253401)) (lf 8412670172895966150788) (lf 7315742819) (lf 3375457)) (node (lf 88859811120685952352403462) (lf 12396576851988690042896) (lf 2039929) (lf 1597575)) (node (lf 12819226791) (lf 9150593986187708924056) (lf 16711950529) (lf 102265856147496)))) (node (node (node (node (lf 1597573) (lf 16107536428) (lf 1597573) (lf 1597573)) (lf 8855301943827497320592) (lf 53332555767885) (lf 3178765)) (node (node (lf 82209907429036952849055752) (lf 16644595832) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 105015911309471) (lf 61029808136231) (lf 3227973)) (node (node (lf 6375596055) (lf 17047617662) (lf 6375596055) (lf 6375596055)) (lf 119310502125705) (lf 139104127639781) (lf 3244399)) (node (lf 10920940892388331929636) (lf 1531274456545771588) (lf 16980599003) (lf 16912539772))) (node (node (node (lf 188423) (lf 136351656640566) (lf 188423) (lf 188423)) (lf 12752183446) (lf 53332690034719) (lf 3490073)) (node (node (lf 14295474329) (lf 14228774996) (lf 14295474329) (lf 14295474329)) (lf 581699) (lf 66527500754985) (lf 3342667)) (node (lf 123705863954589) (lf 1925325) (lf 69826438324271) (lf 3187075)) (node (lf 10994736881380318601250) (lf 119311441649815) (lf 69827243663455) (lf 123155503644696))) (node (node (node (lf 79791760605864921497911300) (lf 139650460008506) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 16980074669) (lf 53332690051105) (lf 3375401)) (node (node (lf 47832447049751) (lf 17047347326) (lf 47832447049751) (lf 47832447049751)) (lf 97926681079912863791333380) (lf 136905372803301) (lf 3490135)) (node (lf 55528357437477) (lf 663631) (lf 8892402629997261095088) (lf 10200743943)) (node (lf 3288719399) (lf 123709622493385) (lf 17114800321) (lf 1695900))) (node (node (node (lf 9961593105864873607174) (lf 13423370312) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 35738356211759) (lf 15772475619) (lf 3506487)) (node (node (lf 1261025489527685128) (lf 125359358771296) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 98531217785703672605851654) (lf 7449960491) (lf 3490145)) (node (lf 127005338443943) (lf 8855446076609906966728) (lf 25233924200) (lf 1695879)) (node (lf 26941189365801) (lf 8255152219) (lf 1144052860462039232) (lf 13892911144)))) (node (node (node (node (lf 1597587) (lf 102266795671606) (lf 1597587) (lf 1597587)) (lf 3959840803) (lf 12839366271999406669900) (lf 3244303)) (node (node (lf 7674638256168252833928) (lf 17047249022) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 9371810785588751483038) (lf 13208364209916567142438) (lf 3342663)) (node (lf 14966579351) (lf 8560262138234951729288) (lf 132507057823949) (lf 3482023)) (node (lf 128104447402121) (lf 186923151433796) (lf 17114816699) (lf 92369177608216))) (node (node (node (lf 1237127) (lf 13087752250) (lf 1237127) (lf 1237127)) (lf 1531963) (lf 69825364451415) (lf 3277083)) (node (node (lf 1286277) (lf 15034081376) (lf 1286277) (lf 1286277)) (lf 1630403) (lf 57731139051561) (lf 3227987)) (node (lf 106113677861009) (lf 1925315) (lf 132507192090855) (lf 3416479)) (node (lf 1417261) (lf 999917878962077846) (lf 1720444884832075838) (lf 136349643374616))) (node (node (node (lf 110512261111941) (lf 12885549120) (lf 110512261111941) (lf 110512261111941)) (lf 2072769) (lf 1585320401457250336) (lf 3195179)) (node (node (lf 118207768879251) (lf 126458065109076) (lf 118207768879251) (lf 118207768879251)) (lf 112713432342661) (lf 136904835899561) (lf 3244381)) (node (lf 1368103) (lf 1712335) (lf 811091) (lf 11543085063)) (node (lf 7449468971) (lf 136903762026649) (lf 16980582641) (lf 15302099044))) (node (node (node (lf 1433759) (lf 14228676692) (lf 1433759) (lf 1433759)) (lf 69823350956063) (lf 13134568226422340206628) (lf 3440955)) (node (node (lf 119307280507017) (lf 138553498501216) (lf 119307280507017) (lf 119307280507017)) (lf 8486430125394151096454) (lf 1941613) (lf 3391845)) (node (lf 127005875364007) (lf 5704933395) (lf 2056315) (lf 14362402902)) (node (lf 26941055115281) (lf 6376087579) (lf 3195139) (lf 125355600674856)))) (node (node (node (node (lf 4630585349) (lf 109963377180726) (lf 4630585349) (lf 4630585349)) (lf 30239992635415) (lf 139103053766869) (lf 3490065)) (node (node (lf 1237139) (lf 123158724870216) (lf 1237139) (lf 1237139)) (lf 175926223028256) (lf 1044962122311188646) (lf 3457353)) (node (lf 53328528793625) (lf 745549) (lf 132507057627309) (lf 3252619)) (node (lf 127554691580040) (lf 14832804037) (lf 68727732019293) (lf 105563317338136))) (node (node (node (lf 22541666164741) (lf 116560715481146) (lf 22541666164741) (lf 22541666164741)) (lf 11585104749883086422042) (lf 105785658223678075989245982) (lf 3277089)) (node (node (lf 1237015) (lf 15436734566) (lf 1237015) (lf 1237015)) (lf 46734412161093) (lf 128108608659657) (lf 3424597)) (node (lf 2617548835) (lf 6241755205) (lf 9372026984762365821102) (lf 3539325)) (node (lf 59926672416805) (lf 136903762043093) (lf 17114718399) (lf 11544002604))) (node (node (node (lf 110512261243017) (lf 123158187999296) (lf 110512261243017) (lf 110512261243017)) (lf 2072733) (lf 7181475939) (lf 3359023)) (node (node (lf 118209782145171) (lf 139652204838996) (lf 118209782145171) (lf 118209782145171)) (lf 125908377247941) (lf 132506789159081) (lf 3244383)) (node (lf 56628003282983) (lf 1712209) (lf 2056419) (lf 12483354682)) (node (lf 91277957943850287122169894) (lf 136903761928345) (lf 16980517057) (lf 16912711804))) (node (node (node (lf 2214731789) (lf 15033983072) (lf 2214731789) (lf 2214731789)) (lf 69823216705583) (lf 1062977070778040516) (lf 3350935)) (node (node (lf 120409073885339) (lf 136354743648356) (lf 120409073885339) (lf 120409073885339)) (lf 40136939708425) (lf 68726792429645) (lf 3424615)) (node (lf 1384489) (lf 102157552558725185994768402) (lf 8389615675) (lf 15301927012)) (node (lf 11215908654132681342992) (lf 16846151899) (lf 3326211) (lf 138549740404776))))))
set_option maxRecDepth 524288 in
private def p2478461 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc9c29986a70e621c32331c9870e4118fe33187110c7d2aee070822e957305b41164a6794ce169255bc07b156b00dc01c822a925b15ac49685a0956714642434ab1896615ba557c439086e264a31dc63b00dd2ab622982fd074d18ee309872f0c752aae49685a4955315e42d246438e62190a553c2f3076d18663888618954b0e9424a4aa39086213c218884085cf0ad41734a7d86e629f42b64aa186e60e4254fc35d06b212824e4c22f045a03644e443fb84ca14ac2db428b87f60fe41d8428985160a2403d4a9d953a12e425687f8953b1fac25788a2934f082c4d3429585260a5403d47258d8e1c8235ec7250e461c9c39b87390d7a2a6e2d28a998aa60e3a54bc37307552a5628088fc952711a424d4a9189a211fa547c057033d2a362bc8a8b926e1692544c4690d952a1e05f842907652a16106805d03412a0e1bc842b074d2a062bc85b88d1f1c7c3474a7f839e088a53ec9a1071d1b2e29c849a8c0b115430286ca94f70ed41db838708911abe357832694f315d426d85f094ef03bc51182a494eb0d941854113846208bc0f3811294e729c44f385a494e310441c84a6f8aa60e42536c0c70186251a535c6bd06121cdc34d4a4b8586292a534c4f70909299e4f3839094cb056c24a4a6382d2263a4d9c0cb04491bee17584948c6326cc37d462d8e4e18b2305c60b0c61185630a806e94c3237c52fc0b90fc12976390856c92a7254c2b74a5b8e4215ba52cc1710459295e2b486f713f9194e0c786078c0e194a52ac94903291946393865094a712ec24049bb937627a24a4c9490ca129464a4869c8b17162c52646a98d520c9a527c0ad0fc125ae4b586bc949b097c3f04a4b88ba11d2524c0dd0769291e1ef8574948b055c0c74a43824e03aa520c479147f155c1c94a3d85860e5a51dc265045928e602480f0946f157c26c8480946b03741174a33895a15ba518c169045928be16f8484945b05340ca46ab8db217f619385fd0d55289e0248571144e03b2515c571145303ac513c72b0c5f1bc43174a2585ba120a511c9490c59283e507819f0902120c1a5802705c5288623482f3097e127a50fc161044527364e685a2943b13040cd4a1b805e00c41134a1988ee15442d1498d824e26342d146c78e861b1a50bc06f050e1864388867c942b24b42d14a13816a1e52508c46905b212fc2414a0f85c2120a506c53708de126a505c0d900f5282605a87d0940f09cc14e4a058cce1cca27ac4f50ac9280e102807a9403142c235847e8d4b14e40b8849c8beb17d4352832693ff03744de49fd88ba11da4fdc7310bed27e617c84cd05e927de2bc85a282770bcc4de8563093d04e609c8071027527d627284eb08e927ce1b983a893e30c24043830693df117424949ed8b0a08e24f5c5550b7127a625c857093cf1ce435fc7270d7d279613e822493c715542d249e1815a1ef24efc2d908fd0e561ba840d0729277612a879493b71eac4ecc0b90f29275e236848093ab1a9c19349d3937615b24e8c27d10d5273e21885b8838f0a4411741c18382071c27481ae938327044d649cd8b72272e4c38732939305b403d49c788d211fa4e2c2090345270e0b8819e8d2b1c4434a49c18df6181e2b586070e5126fe3918568937b0bcc1da49bb92960a924dcc5790a02168a344c689054926de2bf85a4936b154c2d249b38e2e1cea4d8c2d9090526be0b48230935b117425384789357006c4d4c2b5056e0c5a089c11300f524ae1ab835906311bde49586f6934f080c03d49a58e6e1bda4d1c9a10ad90d1e18c8317068e0b9a302c6050dd525961b983928d131a244b2856a8c671cc431946578e62195a4d0c9410e45267e253856a90ef21dc00d499d86d60c6237cc7270df120de41b875f003519662e3885e8c6f18dc3888658933713640cf496f92de0a724ccc9870dcd193e333864e932f11b4241499584fa16e24c9c06f064e18544c8c7310d4d263e1168231022a03921ccc5630732120a4c6c95b05491bbe37886ee93170f5c2ba473588aa1cd439b86e893130e041da496f8b6e1d064b787408dff1c9c37f46718c1619c24c3c7430e81261637f87270e8d260e2c8856493031c9c392497f88d2130424e497d8dfa1c824bdc7470cd71c9c335497982e208b424f84a108de07ac29f49778e8e25d639386ca92e705842494971824e0a8a4b7c7430d0125b61c083b092d71cdc31547198aba169438c87430e6525a638c855c809f01bc02786130e5e18324b3c4930ab2089a30ec6970c0301bc300861c92cb182c39649638a321202361c127053d182630486c292bf049c4af496192b60a7a4afc29f12bb16944adc68312b31cdc39a4957815a1f2a4aac0b90f95254e33387208dfb1d0c37e46678e86199a4a8c09f0461253e2b7894d853e252e39289498e4e1a124a3c00700de17dc39886148bf7001c2fcc5fb0bf1251638b86fa9287182c34449418e6e1af249fc515090124f600383270bf21c7c354493b86e615bc301c7230c061af41c849398b4624de39a86030e4615b249ac4f7090117fe00386010bfd24ce2bf85a2926315fc497c5a30ad624b639a892b8e6e1c8a494c089124f01bc0fe86130e5e1982492c4c702e2068219bc3370035248e0b0849312431564111491f81960eaa48ec0cf086609c448dc3a90ab6089248cc2d90741245e47e84a71209) (ReplayFast.packedGroup 6 0x59a5a4c09901a6188431980fc968f161413e89b30b722cd421d4b4585620ab41c94ad9897e2b625a1c11d04d60a7a5a0c1f304d20a7259fcb3f10d617144324b3f8b922cf62ef890e912703f44494b198b0a2ccc58c80ea967707ec09182a29673047408780ea966b0dd41f58390800b09b42c28987165e19cc0938b01148628e407882a3007e07cc30c862501a6001410c837701322cd431a845d11252cde1b98377000f001c0694b198b0a043c58c4b358c26185434685f706ee0e441c9833f059d2cce08381090b712cc631d812c965f0d541a985b4965b0ac415986349657161421a8b18963b2c74593cb270ffd2ca6295849c964f097c3de4b2584da16e258ecb1d0f722134488890d164621a459288a90b96178c48a88f704da220e0938883053d2c9626d85e30aea23dc2e583c9024e2454475826d0e832c043a0829e95fb012457e4ad587b22b52591c2550fbd2c8605f8265045d2c7e04f898e963b2bdc4ea4b1b86ea10241c84b19850216e2548c2d515212c5e01e80f0962b225c3ee4743801e1d0a589c25f0fa108d60ab80bf046921be007886e962300bc01680ec95db2bb41da4b0f84ea09dc30b4b0d86ce17d43584b0b89b61f6a584c1f50f7d2c1e4a08a3c960b01243e54b03824e0a92580c58504da273a57fc14f08ed2bf60c98157046202fc07640e5845a08c408a809f01c92bee09387d495f3097c3e04af78bae097c3ed4af587522bce363862895e3097c3e14aef92820e5a576c0e108920ec20bdc22f0462079c0bd4aeb8b0a273a574c469097a1202573c015001a02f2572c4d5079215d2571c0bf14852b8624d849f03d214fa56cc2f308d2288424d81e915b12b7e2da8977074d2b76204840f0d5d2b6e00a800d04be02f256cc53f09e6120256bc25f0f292b56264857495a7185c34982ee95a3117424a4acf90d209543d14837801e20da40ec00f10392b362168435132529b6021812501e1289e00b86e293f30ddc1c8485384be214a4eac25f0fb9225e05b80a90e2d18de07e86370359224e2c285b70482075c277888f80de1c4c299488b81521cba443c1271471220e342862d147121fe2b183b090f707d414e487784fa08444f288738f92088a41bc019002e20da437c019002e1bc23a1c0190e851f260ae87c890a7095c3e2476b84f21daa40ec019002e1c5a3e4c159141d1e8e3e2879384ae1f7a3c3c159028e06423c1c3510c3a0bc23bfc5d70fb51dee25e84690697120c240834b05c51dde02482a5144603c23b9c14f03291dae108815d04451d9e2bc87210e5a1c8c4c3894312b22a0414f829d0b4a04241f5843b01121804372475b8b3610123aac46b0ac9025e02880968ea3118431a4743802e1cba39bc43115011cc625c8a2680371e1c00d471f8ef61c7a38ec78f0e391c6e3a8871a8e2f1e2c38b47098eb61c22383c7630e0d1cbe3b988768e031ddc38046f58f061bd2378c7550de11b8e3bf86e28dab1e4c36a46cf8ed61b3a393c35913f10ce63b78338856f00ec15b42f986b20be217ac35905e90bde1ac82f68cff1dbc33f42f186a20bc2177c35105dd0bb61a882ec85e30abc17842ef855e0bba176c2af05d90ce63b383388033006419c400f801e0ce200bc0170671006e445801a8e3f21fc00d471d9126006a38dc7a300351c5e447801a8e13207400d470790a6006a380c87b00351bd6443801a8de31f2400d46e39106006a36ac89700351b3e437801a8cff21cc00d4335866a006a15bc2b700350ae615c801a86570cac00d42b5856a006a15dc2bb0035193633f864c8c8319fc32046398cfe18e2313c67f0c4d0dfe371837e864f1b8c193406f8dc601ba30dc71f0c35192638f86488c471c7c31146938e3e1a4a233c73108cd1ae639889d48bef1cc42fb468b8e621b52308c7310c21184e39786128cab1a2c32a465d8d1619722aec7270ab91a76393869c8cbf1cdc32f46758e6e19d2047c6f1011d1ade37886ce8d431bc435046ad8e2e1c0234fc7170d3d187e3a1861e83bf1d0c0ef455d8e3a157232fc71b0ab913c638484f08c3f1c1c27844678dea119a1bfc6b906fd186e35b837e864f1ab419341df8cbe077a047c61f011d01be30d806e8c27184c03746178c2e01ba507c02f14d926a60078a0e8d4f0d54353434793520d1a027c02d009d2a1626f8a8493fb129c4fe49f9856e27e24f2c21113c9266e02f899a82cf00c40b341638062058a0b2c03102c90dfe158837e88cf0acc233453586aa14d21b3c34f06cd0b3e15682ce8a670d54299443f86a610fa21dc353087510f61a9843c85a30ab416842cd855a0b32026c02d0099012e016804a85e300cc17842ef80660bba176c03305d90da61a7836881a700bc06940d1805e0342563c291158d0b8e15a82e280c300d40304063806a018a1b7c35706dd039601b80e481c700dc071417b807205ea0bcc03902f105f601c817c88930d6c22442e5856a0b9229fc35d0a7d0be615b82f885eb0adc17a42f7856e0bda565ca6f0b492b26179849a93f70dcc06583a88c3318640374007800e27ec3104ac78b2e17024c8c43b064e264436e45f78bee001a562c16103212b0e25a88fc92d310444b44ac18e52251423e46798d1619e2339c7430ce52afe2368144957b15e44b4c9370b411c4606f822e8c6b1d0c4b445f981fa001c2fc86348d4f)) (q (ReplayFast.packedGroup 6 0x2e460e986a6971b22944738a21120908fe10880c7047d2e262ab849488c31aa423085fa84ff1d4c3e38992802f005c41f8b2704fe21242f485d3108619044274b878442064a536ca6f0b4109fe00b879d107e15c439189590e5a250c41d8835164e20cc536827f10922e3442483430f862e1c12d8b88971f200412d87c2971b2a342d286bd109e15ec2be83410ba204b44218b8b83ea2c0a5c4c4fd100109fe2b8872d128620ec41a84f909fe21245c38a8d109e174413f8842970f2dfc41d88350eba104420688430ba2213c5b8cb1916af264c08e8277053d2c660f98275053929b600b883f0ae21c8c4ac8b27109227dc2d3884f082229062e888429263195c30a41bd88e205d424e4017964e005c3d58931037924ee4d289410596054452049318f6a17a42e987af0f7619062088a8c837b15c43cf87a70e9e1e842bf87210e5a1c8c4c3894312b22d042d185a508220d0c20687af0f6a17443dd826d16e20a7c14e84e5166607ec4c94017964e005c46c81bd0b1309543e845098422287a0dec5710e46256439689430e42261c45688750ee215fc42d8b4116862dfc2d185a50c020d0c0de86af08160fac46985d111be09b454041bd8afe15c439189590b4613f4033c80904b61f4200bc57f0ae21c8c4ac8067126216942088343081a06f414c85090bd2174c3bc88b510fa005c47c450985321e1444488c111e6175400b890e837b13f4129419584fa16da0b3c66503fd04b628483270e15019e2b8872312b215fc5bc886510ae21443b085a30b4a10441a1840d0f8a217c2e8886b0b12005e193870b0d521ae435785710e462504396860b0caa1c843398b19025a019c02180f101da02245ab8193032a059c28481bd029a17fc10c80168b1313f412d8802859f0224078427f8ae21cac377872312821cb43058b1b127629b451e86b90d661b741b3845908a6047c21f4167930e199c2c485fb04320ddc31a845d02cd04b635c86dd0d5e19042b88b190e462504396860b0e42261c5b1812d04fe28e451580f10b7200fc21d837312ca03141674b7b8a5e16da5bcc72312b22504396860b12861c844c3857f1682168c2d28411068610345bc8b4316f62dfc5b14b858f2222544c94b838f0a22244c94b818ef221f44c94b7f83f62df609182a496f70d5445a88c116e217444664b798afe13f42728b7116e62dd42e88b77902a096c3f04b758fb6096c4074b738faa096c4054b7184da16da355c6ab082d2dae5b5825384aa094c3df4b6f821608ea5b6c7d5015202dc38f4b6b9006096c3e2434f869e0d4c2294b6985620ab41c74a1b94361d625b3c469097e12025b2c25b10112d8e5888b4513252c9e0028b26929715b44a5829c96c309b44a6c94d0ad92d7e1c38564945328a42b64b5d968e17ec516c03f14592d1e0a38159031d1f2611187c904492c8e23684848b1300fc0a881948b0f154c2c38589163b2d1c35740c1816e1c72002cb1d01821ee44268005159e12d448084af121211a448684a51646258c4094b2383ea2c8c48a8b5b96762d664a5856c9647174447b8873824e274a002cb1d01821ee446e884d0ae21cb44a1800516462d0c4344005959e24342b88b59121a23243c6800510e52d662b8872d12861a2414e812704da23dc2e8891496af065409f819290e71c8c4a0872d0c161c844c388c90f1a23dc2f485d110d224545a681f30b0a09b436985b8800b1cb43058a6d0e561bbc391894112861c840938a4303e6001451c80f1007e21ca11ac23503252c66396860b0e42261c58c423f84f6089200bc099047d003e4658019001e005c38e40c181822c4a3a1c8af0e852d5659d87988a37148428d452783ee065228ec51d0a4e289a290c5150a42289e4618019001e005c00d451b91fa22ec28d8019001e289a5a9c1f503152d460938688818303045784b4f823e04345154b4d8086048c07840c181822b5a20ccb47083100760c7801d03252d2e05480b70e352cee136887a965b01240c84877965a084440d47518812115235ac465092918be017802d01dd030658e887701821ad453685e18c5e1cac2b640c181821ad22e4c5c90bc223e232cc65910d51ad635a890f0bba23e235ac5c70b8a23ca304c33d06760e5a0c5c25d04be1efa060c0c10d8a18244a1860b0e5615c459f812701e2062c15241ab85720aec2b240c196362d142b687210e5a1cac339860b0dde2c4459d806b023e28e407580f1021a043c060810b007e115c22a840f06ce1ad435985fb0d72085c2c381ab04810b3e35785f50bfe1a3410b8751059d2cee2b6872d12862cfc0938b3b03e609a41514b3b8ada1cac377812711261cb430580f1007e28e45218b1110e61c82449c34f06a6115a439c1270cce2c6c5a286130c2a186430b868d0d621b843128873168e224c2c386b890e7156c1b9837701a6099c439489396362d141c98b470d720d9c167845708be10fc31a80c5042e17ea43bc5850ada1c8439687230ce6261c4a1860b12822cbc5888b19168a214c13685b90b6e2cec59a80050da614c4297887708761b7431986b9168e156c1bb8892968f0e4419f839290ef2d141b9896507220cfc20cc5fd0db21062369cb350c26186436986e108760dcc4b28391067e1062002c26d16762d144c38b19162216145978667024e0014078803f10ed059e32386dd168e) (q (ReplayFast.packedGroup 6 0x2a042da85a117e22e6c175828309ca0d944474c15879a21041eb883f06e62bc442683dd14e2210a608c57509ba2122551c3cd07ba2a8a607c4cb0ae92fc64218af1109a0f341eb8aa3107e10442294bd5881626262be85a48ebf1e7460a884317aa21041e682fb0ae6205c578884d0ebe15d45f88c0f108a212426185cb0bca211c17b884f106605842bc827317a2169441f87331312199c05f8228981f2f5442083cd0aea133c4244c0b853a0a945f1826f0252264a5eacbd5108e302c42484c30ae9302e1d183dd07ae20fc4248af1109a172c6054c01897a15d25f9c1fb18012f566088c0f106615cc40b8c1504e616b417583a315462f52379c9590d9110ae219842b13251b0635686c08c53154423a45738ae6305442145738c521bcc2b94b1f84ea09dc4c946f395e221342098c1c8c532bc4426840b183915ce58f844b0ae60e8c5f9879d15e221343ae8835107618a43f38171108e308c41f8c2510720bac42485e50b9620cc4278aa3024e15e461386d10de61cfc3a683ad08ae27dc54085b501920d9427282751325309e5f9879d024e250c305829f164203aa612c4e1183d308e578884d0822307660e88488c5318a4608cc0d109d18a6608857308622bc442685ad08962fcc3ce875d106a20ec14c81270be218a460e80f10822012441f88391843136c60fc3d30ae918a62bc86290c5618b44c389590d0a16d44fb84e516e13076225857307462fcc3ce8af1109a17942e58833109e2a8c09385790e6b1cd42d24c1b930e2a0260cc29f144603ba58fc23117e615cc1d1875f163d301e26584a08ae7306441c8af1109a21242e5884f0af217944198bf30f3a178c42181271082301c2b983bf107e10444af85a50e661cfc39e86fd1286182c37782a508b211540f685b314721f9c078803d06020c1449281a1108e055c24b4c07983220e4578884d1092172c42785790bca20cc5f9879d0bc6210c0938841107a1d7c3ae8835107615d460384dd099e211c17b87e7108a04640248bd1017e20fc077838112da18a43168aed0852261c34286eb07d216d4540845716322dfc296827706c2264a60cc84910820f2426d8574982f0f245ef4bf397e630562f188489827261424b4c119066303e2f2884897e72bc44268bf307ae20fc1e683df1072302c606c5cb109129ce1b9841114e5302e4208373108610444278aa30af2169439987390e7a1b1c35f8c098dde2ab41c74c07898621225f9cbf310912fc62088bf097e715d44218af1109a172c26d84cf109e20e4422857917a22fc253dca7b15012fa62188433142d29ee4bb83ac932f133c4cb496193ee09cc4b0466f928229c2071cbe90759027e1da83b1022e027c07143b78cde19ac35b874717e504661db8a7b02322aea602c6130c1e01925fec58117f9300e1b983a6980304a41524bff87020e825fec58313252fee05687c297f302fc1db4bf7819626cc2ad83a897eb1bf42484bf38752154c4e741818952117436486cd134a1a7c35684790612060424a470389221c0c37f86b70e8e0e9c2a98bd297e302d441f4af387522bcc0754bef890e0e742ba4bed81721f0a5f5c2eb17a92fa635b87028ddb1a7c37649499292064a52aca5505492f9e024830c927f134c49f4be5902e15fc4184be384e22f86090829e97bf13842ba4bdd877e25b25edc5f70d220bb25e0c9b3178227ea501c20d14052f6634986a88c3b124c248815f0c3a0bb218dc36b063519b6356866c85cb00ac1724a0b8aaa16da0bbc289045a08bc0bb8a0a974713ec5d14bd7842608542fb4bd589622f542ac8557143e2f041d34bd582c2125438287030ce21adc50f855b074d2e965d28832928b05840c9473b979e14044a2873b0b452f4e21885b497a310442d287390d7e28f25e7c50115fd07a624f849b03d205e24b5c96b01d92f3616184b708ea155c1c74bcb88da258a5e4c23b01322f1e11c823b09d203f431c86ae978b0dd42068bab0b492f0e26a83d90ae92f0635b866e977f0dc45384bad8fb202dc5d647098f8202dc3844bbd81be0e244de4b8189d618d25adc37314e11a7634e8738947f28fc23a495f8822257a13cc27b04f2185a00bcb27002e129425a84b9095e2d6c41f879d108a211c4248469107220ec41a875d12c620045c08411081a10543e188430ba2213c2b6872d0e46250c4ac8bbd04aa20ca5dec5790b4613f45b84b8188d22e04427893515792e0623486cb05e6210453e82bd09052d9e1c5856496b7005c25784b5094a2d9c3d588d511ae236423489630b12202442d8b5b1776234a5b3c017095e12d42528b2716ce1ec43d987b508d2258c3cc89dd17012d9e5938bb316ce09543ea85e90fb52d6e404885b0ba22d6c46f4bbb83ea21ca331c6630ad92ee63918bb7928225925d5c7390d7e0e3a5c0c79f0afe2e045ad87ba970317445d887ae96f322d45c04b67964e005c25a84b9095e24e45d584f70ada2de442a8b6710c52ed605482b497572eac4304bb38afe2ec62088a8a927315fc49c4baf83ea26325d6c7d901521bd25d5cb790ad92ea62348962974f26042b64ba584aa1f0a5b8cb7f16e12e8e22f8afe9743085431a4b9f88522a025cec6630b712e6e082810f08a9040e1358103053d222e05b888a973308641bb865e972f076c0e9818e972b05540c84103820608ea5c9c10501d9) (ReplayFast.packedGroup 6 0x26e2655c10d01d506c60d8847102ea0512654c7f111aa12d446d4a7b8e8a16da517c0bf14551fe6065843a8a4b149451745118a2232a23f5c7f50fd61fcc3ff87e50ff21e5c21882eb019629ea654c5250031329e3fd88fd09562412652c8fd096e2292651c3cd07be0bd2650c913193f23d42e8890a993b240c2e588fc94eb011c53a4c9b84fa088a536ca6d0e4524b6208892c993310441cb4c978b7207742da4c8b80de1c4a536c94112b229b262ec50b0901314648182731051306e3618c1b0d01313627f8c478826169a5f4c57908c227dc2d284ff0816264a5e9c175178b11c40f2cc85045a05140f282969653145c285800e8c7718ec095470584921f7a37fc45d02c212ac24a87050dfe19c43a3877393d6287a3adc4b70ee5147e0ab8b288a1b147c286800e81ff03fc3ad4b3785622cda556c4110af21694399898717a61b1c1b984310e721afc1c7873d0dde2ab44e781dd13e604341aa802f08aa114c045833b0c2631b2369c3530da52e162698c8a9707224c6264b4b86a62fa2215c35308551b3601886cc955f0d4c5574acd86a62b3259bc02f166d2b7e4668b84935323045c1427f8f9a09fa002c17f0009044e63e8112839307244d441a7842e069a4ffc3cb13fd00560098014952315f45e24a4b8952292a495cc511255015e26c805694a711a4529488b8a2e2a423c1c0330f05212e6338c5c8a6f131429b483d8a2a311a32cc0b9111514760568b4a8a27144c28e45218a1e14822e4c5c90cb120de41e8836903b231c40e403b80762b7a393c03b0e4d0be601d82f885ef00ec17b42418ae6212a0d3c57f034e0902360c45d06e60bac16184950d820e4a29fc57f04ce14fa336c161096219b25e0c45d095211da547c4311781072626c8a8e836b06d40e4498f98fa263a64ac46909362b842798ae885eb00ec17a4c9385122aec03d4ad18122018c0cf428d82da0a341164a3f80a2068a039c2c3147d009e26e80271916009426e806300e602440be846d132e120428b82e294c712a45684015802a298a5f6c09117d932461c480df0771323e01281a2991b0d9409484588df712a422e86fa804f13742ba8ae908d2152c2a085170906068c24d802705ea0efc1714c8b8346067c102854b13ae05f2644c85310d1321e21889cf0aa60e9a5f6cbed033d321611881150459320e05d86f098e309246384c81915e1f3e05c87ce98ff02ac05d871a953725044ac8a9a98e331c42d14c7d806e00e41184c7b81721f5a63cc0b910b5083e0cd8091041d0a4e0b68293045931de05c87da97132e241d5405780ae0b7418a4c7582e208c230fc45d0dfa15e44c9861709f214b430f8649093205040b14c7384ea14c42db4c718afe15ca060c0c10fbd31be5a5879498db1ac41b34c6b98d617942ed890c98d721942eb886898d3317c43585cb10c9319e2f185e710c9319627c84ff0d5d318e1d080ab0569217e42f82550fa9318638380a90f89317e2e785e5121d317642f85e511e5316e42d85e511b1316639780a90fa1315e0b48b6c98ab09543f04c5381721f12628c32906ae0d64173831292a302e43e045bf80ba068a29fc211143e28142d244f582ea08c2237c02501f50b9e01382e68123066c048819e814708b40f585bf0462028c23784f50a7d11be237822d0b7e14fa07bc4cb0aea05c454f8231045a00dc08a895101ee0ebc603849f0b7e07ac2af847112f201ec0d58a0300a2249207bc171046200dc2658575131e03dc4e14adf861e0bd24a8c17112a121be3e7886e8e070bac21887030aa2155c56f4b9d8ada09cc5ce4b5f8ada1c8c4a08a710aa62ec21c5c59516bd02861c580a1080911862bd84f90b45082e22f84608407082c101828900f608ce06c8232989f036407d4c4d83a2116422a808d0222185a625c6490c2d31260e981cf0925311e25d89c6975312ec5d445378a6e11bc5644c458a6e11bc24e4c4394422102544c4bb151118a631485a293131c8c4ac8c230e5a250c621872312b226042d285a70af614144c44c438816104c6054c41810e020c22b4c3f895e15aa61ecb89074d30b64be8496834307b40d04c1d82ae0662330c26f04e218043098661183a102c20986af03fa308e2bd84fd0b45307630986610b4a169c2bd857d132614140fe4c0d877e15d25f6c02500c526d64ac8941082226d45384af5985a1b424a3c52d1325047e08f843315ea03ba21ec6dd08791b360ae8159128d15ce2b98ba48cdb032c17586cd0756156c2ab82270cda1252366c6d10d9a19c435682270ab212523afcb1b087d15ce2b98817183a1d7c578884d17da20fc4248c0d109e15e42f18c22923f0dcc48f4c3b824e30e62088454986f049c4e780ef0c161d3260ecc1d109130d62ad83aa933316e44cc845498670e041df809e986316dc4bd8228985f032c1758a96985b182c076464f8326193c1144c2b844203b2614c40d13252e1e3058655170e03ba613c6850539308e4af8842983b09cc2e5884e982b0cec4c94c118992291a4c4c6850e7226246054aa38816169a3afc75f10722a8c26d884895471e743af8a4710711d7e3ce875f15461f9a379c57d15061bcc2d24aa3981a2a8c6084bf189ae15d2551cc15079a21041eb883f06e62bc442683dd108610444278aa30ae6205c2bc875d10761aec35f86c7130e1ce437589f3074e)))) (q (q (ReplayFast.packedGroup 6 0xbac1d34333816e21ba198c0cd0bed0ca619e899281f310c44f940758172098a031c0a910dd009e12282408017230c0318c2101f222ec031800b11860d5c1ae802709ba153c0f682090bae178c2e58807119622dc4678501195a26e42bc8cc304ca1ccc4c688210dfa1ea428d88bf045a08bc0ab80dd0cfe22ca013c0270fde018c46180751042178c2e588b7119e0cc419488be8663018c46184c3132d0ca6139857900c6230c194889909b6307c52388af12be1ea2194c57901f222ec031835906b60ca45e888b317ba22ba194c43105d61bfa155c0bf075901d603a80630fde03e445d800b11860d5c1ae8329113212dc15584c3153e153c0ab81ed0bc622dc5e888af13161ea4024894916050ca6031807501f2230c26d85e3183e24ac52385cb116e22bc1e487a9119e1044459812708621cd2155c0f911761fbc45f84ab08ba01d439d85ab100d03e6461806306ba0d5c00584cf0bca21642f188b70bae232c2a781ed065203e43d48b030d062fbc4da88ae81f3121c523898b0d95018e289835d06ae002c46180630a9e231c07c88b70f520cc41558858866307b443940f98a261ea466488cb06ba0d5c00588c300c6153c0f688c710e21db41a685e90ba2216446785790662201c2b680f9151a274c390872d0e46048c08e86c7130e250c4ac829d13ee308c13a85051326180420686db0e2a177a198c00b11860d5c1ae80630a9e08243f78cc91196174446785790bd22164463844b0a261ea40f688710ede1db41a6833106660ca42b687210e5a1c8c36389871286256407c8a8d13a62c644fb8b7f06862ccc43786010c2a1b9436d87150bbe0e3420686b909ca13e42da88bb08760e8c41b83e48bbf112c45784170bbe0f3c19283ed07d622cc44c85b5074e0bac299483795662f2c16e8bb48d9702c4171451b82e2331a07cc35706b62a344e984070236116a031c0f91196018c2ee88c280c7231c25285690e5a22dc03180f91196250c36581270a351b2e461833106660ca414f85c5119e09b412588368bbf0d641ad83bb12d903e64638063094a177c45b80f9104215bc390872d0e46261c4a189590d951f3e43f84a28d9721c43b6834d0d96233c2bc8273140e16e42db89f715520a7c27281d306860fac5998089132503e646385df00c601d446184a506620ccc19487cf0fde134c45d898901f2201a4c4c501125d1f3e03a88b7094a21c43b6834d06620ccc194856b125e1cb4391894312b216941a186cb119e1f3c457840d10de096c4038c2316e232d2365c5d11185177e2ef88c700ea0cc419983290d95177e0318989119e230c46385df0fde1294438876d069a20842b787210e5a1c8c333894312b22f8c3e788af08222ec435e85a713c615f42bd8341148a302c357826f03f61802555c1290c0129165f188710eda0d641a6829f053a287c09481f3117e264c54484ff1175177e46184d3098e137c45d88bf1132330439189410f9e177a4c4c44b00c6167414c85ad0bdd24b60b082288d972ec465d45df915e104451e45498422326a031c85906620ccc19480628a53104455585708a371ea4289c33106660ca465b400b91861524005450d85862b042b7407989ee27da005c51b118e002c27b88c30a5201e42e985e90bbe233c46588bb096a22dc2bc892c80f3146c463800b0a5222ec25a817f09ee230c1ac833100f22624289850d148a233c56388bf0d962a7c238817900ea24ba563c33106660ca450a857f048e20da522c4f711860cc4005851b118e14a44c485130a1a15e445d84b5125d262642c88bb096a13dc403814f03ea295c2b588bf0e5a2a7c32a8a448a53146c463800b09ee230c1ac833106ba14642908807119614a442c8989119e15e450a8a93117d26260fa88710eda0d641a68a890ba222fc45b8a15187e01d44c488208a5314a42e988ce8a5317a4294492d925a3202294ccbd116d146e00584f711860cc419985291176146c28c8b29100e2b1c41085cb119e2e14610c5e510b12e160fa8cc2958f201c03a85e510b207d42f188b706620ccc194898d197114a64618333065211cc2d585d70a51265e1ac807906ba126c54f847102f1002e2d5800a8cff2ab44578c250df622622d5c33106660ca407cc25b10dd01d6198833306b60ca41ae857f0af220dc56388ce80171fbc4618ccf0016231c03a815701f216ac46540f990b2201c27b88710eda0d34198833306b60ca41ae80f90e421cb43918667128625644fb85a31846169c46785550afe15f42e88837116e2b1c209882104462f8c605826f062307e44c940f98ada231a03ac4f70bbe174c66288ca80c70954437400b999e230c00580279992232a005c3330652167429484dd00c61dbc03c800b02fa265c5f88b85073a0c4407c802680c70d641ae8a92801713740b4854b0bc6068c64788b70cfe002c2e588cf06b201d41ad8c9117e222cc55688af18420f5c0314ccf9186332419983290a52134c2a5819a999b049c4a64ccb8d7207c40fc861494af129c52b4cc986520cc4199825f10dd331e2638a9e998b233c49b89f69987281c4ad89f6998328cc44c4cbf842a030c1134cbd8af232f265dccbb115d32f64b48c80997702e44374cb98f5232de056886e996b02b43d44a15942a30fa659cc0d183e0bd2658cc85051a01ea657c3d9078a0bd2656c29d12b6) (q (ReplayFast.packedGroup 6 0x2b446498a3b14b500e60528317068e266c0cf82dd00720ad204ac24307ae016c0528c7d01f20be404a811311e6324c46c84311216245c2b487210d8e261c4f98b01155a02fc424890d135e1642089c4df022503e606e8119135e03e2121c2f707ae016c0528119048623d447888d3113e238425682eb0ad21c843638a97017e26bc38f424387ae016c17b811918fa1b046498cc5114a10c435b890a83cb05a4518846d03ca090c0a246c18d82044e0d185df041a03640898c4e8d83129426986c1120e23ec47288d711460b0c4d5cbb90ad11b0626984a51356324c21880ad0f9602c405286c1017e036407185df18391b0611889af02ae1b0439749ab91fe238c4d588a0992327cc6484cb7894a068a35bc4ad05d61ada51dc4310d8e261c1d48553147526ae25689aa99230eb4175889a977f137c55b497d92fa15a24d5c2eb08621ade35b8568812b017c26c819f06320c5c16e89ab01aa03ec04a81128d6f0aac3904557914e236c35b824080b7280c02d83d70aea2efc4bc85f1099e136c17b8119016a155a604c22f045a02fc0ab80e28e77117439d4557815a1f4c3de87d10fb21f5c3e58c091922155a5dfc05b0bae2eae05687da8aaf32dc3e842ab8d8e0aac2ab40e38df60bac0714ab786da0c6208cc0dd0231016e02d8a0289eb037408c84f51263029407cc0b1056d016e568805b07ae029405680b1016a1f6455b856d0e421b1c07c80bf09ea24c255bc0dd023213d415b417b848e204a02dca0316e202d402d417388ba12ac5e7413385b21344189405b87ae016c099817311b60904488826d08222ab455488e90e661ce406e89870d7e2a042148bbf076505ce0568baa8267016c56880ad04ba1ef4257856b0e5a250c3e18b3b0f7d016e568824b07ae016c64d80ad156e1f4a02dc48901ba046463e8231045e05ec17b817304ca0a3c03d805b01f6046c09987bd095e253a3a8c08d08ad19de21687508abb157433b4ccf8e1a14d21ebc3d7014a02b405880f5135e1bc235bcb0105d61d2c35b8bc48e3f02c438f4cc9853e0a7404481f10c75331e2fb864702c5155e4c38556998b02b43ec4cc1814a02c438047a98b7216143d48cbd84961f0a3d4ca810fbd155e36386fd074e154c2ab85b90f52125265cc9f30e4b1c942b64cb58b6e31cc2968acc87af293c1eb8b71815a1f121ebc3d7140702b43ea43d793c2280c5b883d7196232e465a8cbb815a2ada65cc3df0ace02b41258241196a2c043a586b7196f30245e24cb5815a0f343e94cb1815a1f425b8cb71193702b45044b7196e22b443208c95815a1f7a649c0ad0fa52dc605687dd015a15b4390898719260e8c1258b70992702b43e9856d0e5a250c06e822f04ca2d4e5a9829c94f7118c296865f14f532461618180991f15e42188aa90e6a1bcc39e812102521bbc4c9836108a532063ee83d70fa1309614e829f03f618ea158c2af056221e421883a69843020c31d4c098fb22f6617587ca961b0d4439586ef0e5a250c151833d161a07cc17586a6961b0a8c19e845703f62c3202dc03500b5128e28a84d1090107ae15d81eb094503e63e880f90fa52f460fa82a497572eac3e84b09848e2c2414e4931814a02c4378459198fa164405280b1035506b649881ac947705c451d89ce979309dc5f04bc58862300a569c35115a52ed64c386c7055e321c43c4a7d805e00cc54b877486771cac3778721130e1b1c21889cf190e29f422985810b060bbc19d8bd8975719043ef4b718fa62c043e14b6f858a0e3a5a4c12108a92bae28a8a5295a302b43ee4ac7814a02c438b4ac18172236a55bcaad0fbd280e0568a02953f02943974a4588622bac4bb89f29407029405880f5046205d437846318c6211f24e4cc970d4e16d24d3c3730e8a1d2c4a086b71811265e25e8c94931b2dbc5e449798aea130c2f8494982e22f12463c471118d24ae05580bb0355249601584828f07164c2ca8018888f1e0c185420382e2080a170c595088e170209bc2e1090904c609b813100f503fe22380fe919f172c2e688f28b7b16f41d848cb8bbe2492463c175093d230e03d8295157522fe63e82950b55067e0b4819e80b7016c03d483d89ee20f245dc4e5172122de5d58aa88e4f1c4438b44a389461c9c24e48b3898e14e4250450f82162d221dbc50f09090d761c6835d076d22be16f8482907b0af44e345218666018c00c8700867312e425a88a085bf0b8416f83390843018c00c82b4883f0b6423484bf107a277c47385210702107c210489989ee294a43fc46d0ac9216642c88d690e3171c2e8890c90b3234446c883785e62a22410c0190d9d201e25c88a48fdf043407747a982ae0994115476f8a721272274c4e902591db609380ee8dff1b9421f46db88b20fac21f400b801632c2365c00b134d144600585108407002c101467f8016324a08cc00b023105de00581768bbf002c501401980160062144c00b05110a5600582948b57002c4e4454f80162ada089c00b0225146e005897880f7002c03d451388161ae2213c4690a32277a211c4c10845109601583a0884711a40e48ad087ff0ffc2b24421877a246207fc38701fd0cf622a833d08ad0ede46e87df084a1084007435d884e107c211886e8343182c4a18231045a02fc13280ef054600f40d0435b88620eda1acc1570a910d5e133829c869b) (ReplayFast.packedGroup 6 0x184c2c08b7a8ef707d43ad477395de1c8a2f0c7890bc218ba3a8c4e50d4d1ca6136871f84961e720ecc1d9092518e607e84ef0c710c4661183108deb00fc078437786ea0ddc07e46d597c6332c60546cd97c6308c1888c0a806b00d45274627814a02c436a43cd808e1b321dbc50112c10b961a885b68547097c3ea411988d60eda01ac0351405044e1518c0c815f25343ee4035806a0e3450480af006902561728bfe806b32c408c80950c4e00d44348aad079a217201ac6270232039c01a81130dea32ec47546398c722b7237ac3cd012900d604a803510622ab441283cd879a15d4151c4dd0be1044e2088aa90e7a1bbc30187390d7e09cc39989870e7e250c333869f0546044c2ad8a708c4f046401a8b7115a20f5413980e70ada1c8439687230e56199c4c3894312821bbc34f8c9514e210442ad86268d8302b43df411995ee0462226c0b1067702b437841199626214c19d844d04be1f7404a825d04be09cc4a68557023602fc07d805f0231189e13982a30c06044e11181130449180e21a8b48854704a415183e1811a116219dcb1310a60974226860307c20bec5688c930ada1c844c386c70cce09cc218833b178a16ec4f5848f0445180e22683cb15a2046613980e7015a04642abc56d0e42199c4f28cbc89eb02943784119849625343e184f5089e046227ac2730ada1c844c386670d3e1cac377872312822e6c27a81130446156c1c844f58e561bbc39689430252323415181f91009044e1a983910aa6044c2db862503b618621a9c35506a616ea226c03515f1025604a8a0280b709cc2578c3f0e421cb42ab865500b50f7e25882eb18790d8e238898285bb14cc353871506c6180204ac0b50129090e16e8486812b2dc404a89e082270dcc1bb80d0812b044c04a80e707be02b43a987c70fa211343bf87df0fb615d453c84cf0f96090c3eb444d815a1f441ef827302261dfc3ef841115021d14223c9591551090e208857904e62c1c33486e9191a090c2d087390d7e1be45e64243886210d4216835309f213fc56686af02ba189c1118229042a0342118c5850a9225ec2dc41cb82c212bc24b896705d22fe20c1c16113dd044e5b8809501ce0f7c13980ad0fba1ef43e8856d0e421cb439189871286060c3ef84110e6e2a0443d87d3022610a43df87d904861f2c58386c0830702b43e887bd0fba0f7c0c187d30862111a0c1c09507be02b43de87d10fba15b43918721130e199c3e3827301ce0e8c08987d903061f5c25a81cb0852090c3e5823104ba1efa0e5c7dd173a161465e4183815a039c1ef87bd0fba1f441d181130fb215b439689430e42199c13981cb0f9612e427a84350306152422644f58fba15b4396894304e62e742c2844d96121f0a223c2730ada1c843338bb5130e16e40f589eb0b76154c2c0858304460574301840f0d4d0d1e0a883468487261c333844683071cac350872312821cb44a1815d03062da4121444785e62a9c05f84f484870d4c39586a10e5a250c0ae81590486060e227844d054607ec0c1844684871c84333869f0e561bbc3918941191a090c30a822517ae156c5b74113822630fa27ac229044a055c2aa89eb0b6e10a429587ce87bf00d41eac0ad0f81072e23484a315b1025605687d5015a1f1404a83d507820e3405680350f8232043de87c70fa61f2c139843113d22fac39086670d8e261c48e8c87139e27ac2dd85810b06072c1114095815a1f5405687c5015a1ef40568035012a159c1e683df0efe1f0464087df0fa61f2c13984f48c4304845554095815a00d431087dd0ada1c8c396894301ce1f043e887df04e61044556887b0fa61efc1e587cb0972025458387d90d831f5c5d487da8c4302b43ee80ad0c411a7e0178031045118862b6872d128618841398b528c4300d43e041cb82ba072c0948b0c8b5707d465641e9897a07a2121c72b0dde090a2c8ca9d120e12c44534243991a2e6c30a86170486188c00080d08aaf1bf43338161095e07ac49689211549016e37e866704e6058450f81eb125a248c1098215021e14c406886210c4a016c2fb44f5886210444d3873683d311a40f4800d0ef50f5e044875084630b0c4d2814f17462c1c23c840f0812154449082310b6d0d46295815709410cee1d1856d0e421b1c4c38bb5178a273c1a882ef0b02160c19d8691081e1ae20e5cb9d13d616ec2c08a1b06aa223a0bcc6a7039605e21a3c2cb08f1090e391894116d227e42fb423182ba1a9a0f5c667130e1dca08cc5851739044e2578273012903e616189ac812b1cb432a8721130e1bf43338161143e24b44918921092a08544f5802f06aa14c4157843501a218843128bd700b718640fd801c806b293c1eb805b006a15d405684dd0fb500d65b8805b07ae025401a805300b202d407c84f502e216ac1188c850016035403d894903d503e605283d700b6025402f82f7023200f407c811311ea23c4469889f11c223bc25382eb058615a40cbc3090d3e1ca2089c05f00b2014c01a8113032e241c2ab871702d2002a0cbc431032e235c35b889a832f16ac13281970dea05a44d7800b017e2914423419788621adc4ab411380a61c0407989ae81f3017c029803501e6079411882bb032e0d2a04ac05b07ae02d404a8c7d01f213344e140f982e2321446588f302e2321446584f505ea146c2528231017e))) (q (ReplayFast.packedGroup 6 0x1b4606582730af232b44dc8a3b03f21ccc30b86670c9226cc114821302c91b261398579185e1b443648975128625643a3829d053e27dc5548a810b6e31cc04484e5134d2646351874d06120e9454042e58da225d4338874705ca08a23bfc4ff09f22e422ffc5ff18c9193e0ed86a688f700142f1847a808b032c02481f510f6330c32780450d02141427e815d0cce1b1c557891a8d332644194c0490d021a643998b7f16862c641868aa908c20ca2274c5e300090426084863a88f7243427487fb132e00120f9c2730af2168c4b08cc30e661ce408e812303e6199c4c386f90c0218543bf85b70e2a0b2c0a8853309d611ea4cbc5ad0d5a2b5447e88a5194a0b0c3188b74932308442bc86670ce6261c3b5823b0b6e2a041fb86a68ff308e43a4c14102c91ab66008caf132d14fe1ea879a893301240c941eb82c209cc2bc8005089614fc58c829f16fe047430086970dca19d40f5873313ee169420a899309ca139c2db874d0e9219c4356892d1246126406584b105d907ae33381eb0ff224b233ac40d06ea299a29fc5790d021a0c333898703d6256449685b70b4a032c063852d082a10344c844e9921a1fec55388c111122414416827302c21f6c54e8473049215cc2a4853f042219a43338415081a19d44ac868110f615e411c84e913ed2a764828579153a2dd2555cb19053e04246124aa7954e1fea022c123008a29da553c905151e00144868579154a15cc13687db04b6203c0fa887b153a1a145e1862d0ca222942588afc954b09243ed4a9d994e1cec47e4a8f97561ed20f2c29903ca2c5253cc4d301ce0bec53c8bec8b7f137c2ef85bf02da066a2dfc4df0bbe16fc03d4a7982d22c52393ca310e4d29be12487dc9493096c3ed49f395a21eda4cec2f9133927c64dc85010e721be452545af8aa21bf42d782aa934f105455744e38aea178c27143dd87ba2fc2318c9b90a02053c318493181ba269c4d78930934f0f1c06e8a4918fa26bc05880a5057116be2d78490933b137c4ce461f8fae1f1c3e982c314960bac21b843909fe27c430f498f895a12c43fe497b89fe2aba4a5c5a30e721be44c08a4b0ad223fa405c0ad0fad182615782b3092114761b9834c89970a6463e84cb0f4a137c28d816918dd146e64285df0335132e2d684ad0ad21c8c4ac879504b614743cc81e513721ec2051c171181e0f146578c070146263a18dc4cb181e32bc28d42a3881a16920ebc45d09562bfa012c02500560c6a0bdc24b02f5034e12382490f7d001600282a3000a0a642d680350f5e034c304880b10fa1de445a87d50492210c4a5882703ae23d4546856d082a103439687231286256414e8b4312b707c4188494b800a16b414c80350f5e034c3ea8249108615e443e88b50422252c34086830cce19cc4ac89e5047e08ec2d285a301860fc420a8bc6929700142d68299006a1ebc06987d50492210c10885790c12202c3bc88b5053a2d0c0f881f90c021b9447286690e8a26cc540843b07e6103453348e58af219d44ac89ed0376168a0ebc00503ae1fd42d682990c12202c472868312b226e447781e516d9239600281d70fea034c14e81ed11e6137462b819a886b074c49341d7800a075c304880b03ea10d44a588f4886b001421a82a3854623da21ac00503ae182440581f50faa0a74656868311de256421a8c708c73048c30a460984b61f5228fc667130e152428f85b6888f1a043338673131a279221ac4f711e6133c15fc9d716d9075e00280d384da210c060c2490fa9001606982bf000a256c47281d70c11001606982bf088e15cc00282990b5a00d444f8af70b0a224446487ff018220c44f9821112f623ac60b88a90d8610d434084090cce19cc4c389e513da08ec2db80c30c7103063ef80a901821b0c4d78685017e18b45214005888e034c14c85ad006a0e34002495b81a60a642d68035113f2b5c3dc444781a6075a15fc0d30b5a0a6401a82bf088d1a1e3778892888f09cc1368265088e1e74426860984be1822223c24b134e1ee21cbc56d0e5a182c52142bf84da15cc0ebc24b0e09034e0eb857901a5075e0eb859d053216b401a889e83af15e40eb80d381a6257a0ebc4110b3a16b414c80350e9e1e845568aa90f5a1ccc52289870f4a27bc2b9826d150210445548733130e15e413685b7085a1cf43778c8d0e721afc3398a71072e156c15f89ed196a075c27786a6886b09b436186870dde323421a40d3882215e4093844708b2034c046895a81a730ec2188411024e224c13b82730af2169439f87390c161afc31789f901a529161e48a78888f104422386e892b716944ad8b029477073c0e98c3093e710c454789fb12ef25dc4f5497b847e25ec59549ef84921e524e1c38901be0eca48bc9171021269e48888310ada1cb43058ae3045d26665188b14930709343ef4917849a1f72472cccd1221228e3ee8811049a090244fc7b90c821eda447caf5152d20162dc84198aa616042c1841914dd1f3e09186d28f9332142ef81988c13049c3ee8b610f8510d634386ef024e10d430446b3849a203a33bc0a9016e006a21ac4350c062664374894114dd182622c86770d021a0c3428987128218b4317835301e20e5c30482ad0d651dfe5eb87c88c47021407840d3961e188c06946b386061aca0cecb170339034e0698a428d670d9c35986b10d72) (q (ReplayFast.packedGroup 6 0x178c63b40e38a3615e403380e709120bdc0718c33030221b43b4881f113a09cc065892d0cd2199c33589590d021d1c2d1846116fe2c644bd8a808303146c44c866d12a1038e033895500ce122417b817f0b5a038c1df84e30129038e28d80670956068426e889913c20bac2188c1b01c606043564095877e0e045ee8aed065a0fe404a4181855a060415840e3805e00c407149e181721f524cec4311835226605c87d289bb0d54458870311690686244817f07a2138a033c9491262146c18d88991136237446a88d3024e019c41187d1076e2d92033c4dd0a360c6c033831b0a0226e4399873f0e721bf44a1860b03421be414f815702e2099446b822f08ba12a453180bf08ea0bfc07749498a3624c418d88dd11aa1fc446985791292019a2ffc273024e306460d8961018610b42ff477f849a20fa30fc273024e15e430f8c1b12c229542db842d0efd255e13980cb186d25262808bae9263178c44c43518196199c5058351045122e612687d091330c6c46c446b88d63172405c3db00be28d452c899c8e7716cc24843a18ac216642cd82df07411bce60985b6835b07d40fd81ac879b01041e643d987b21aa2059c0b300351ab613a84b105d61c0c356852d0826323a356c2eb0e061bcc2968b1f14ea29445f9461f8e9a1d144a1895917e62f8c58c8be88a37146c05a86ad1962146a2d7c343178d1476255873a8a371ab44ed44f5853216b405680a501621ef437884c702e225240d8c091001500e62658c950996201401c80ad0fb215b43918959113227da01cc4cb0af2001422581b109ea22e43be8039108913d62d68299096a15ac27a80ad014a02c45e986f089eb1cb44a18721130e211c1368b4114cd06c640584b50ad61c8c4ac89b9198a02b405280b10f7e06c437844cb900a1ecc3dc8c7d09961e5c26381710a35132e2bc87a70e9e0014225879504921e7401cc26d132e15b2012c4cb192a1ab426589ed000a201401c856d0e46256401280ad13ee1ef427b84d30162275c27a40258d5a0014244856d0e42261c6398b2f0e561a8439189a50d8e278449882f914fa00944ab84ad015a1b1c3e9861f0a3900e624485790ffe24c417c88eb0ada1c8401288a9095a0bac2d7402587b6137c012803893db30fc2578aab0e5a250c58c86550e42261c002844b165e2b444f680ad14f52b4658c80050896091c05687bf03ea21ec5e8826504ee00b40c9815704592aae2bc8c9493db09b45fd4033806600c424a44cb8d5a20143dc89ed09961e5a4f7c26d13de1e724f6cc3f0af21e543d3874f000a112c4cb826d04921e720efc1a502be14c40ef455d8b6e16e4299832509de13ac21d89ed06e615723fcc2110cce19cc4c3854913da16dc0ed84ef0ff214cc3268714954f09b45784a0b8cce261c50589b2924b24941a54a9d908e21146218838820b0414599855504491fe610885850ff21522533c3530f02299c4234a7b86a61d4c53387c28eaf0d4c400875714cf16142dc8109853e0a7404481088073017c01c47c98b0229ea286c4b30a1910662bc841885bb0d5416e4039816a00e2379c40b0de5047e63e87c88193032408f40a38bc6028a118c27d0461082e159820a801731f4005401782fe005a0c1c4ab030528ee0198ad2940b01745df44278976109a292c46d0a4916460bf85908a2b145459449a780b2066201bc03701c201ea494cbd7044920162d083c58636242c44488c10f0a0f140bf88050ecf15b4188c5790e42261c2db872312b21cb44a1800508960c4414e81d30ecd0c46554840d082a15e42b687210e5a261c4a18a810b6e0a7414f843903a60c44494480584da2a94424475196722cd45b146d393a6048c58f43c5878a2432359c6d310090f161e2831b0af21fec444890b151e15b43ed87210e5a1c8c4c3894312b22dfc5468b1913ee105420686b30ea216da359c88911821e141368b1f109213f435949978e421cb44c38943155616e24bac25b102120f63ee826d04920902016c02d18411ab618d87b706362b421e2c3c5151e2434239831b0af21fec3c288c11112242c61f87210fb6261c50a86ad09fa139440785b7049a09b442446ad987e1c8c4ac872d128615e450a8b7f15520d0c2068b1f10f604b2327cb7f18522aa22d0cc950f710f16547890d0912329c18d85790ff61e144608889121623f42b587210e5a1c8c4c3894312b231cc1e2447b882a13fc2d043c58af228545468b7f08c213fc2068b56863700142f183c5063600142d686ad12090f1600285e3000a17641e2831b000a2f0c45243dd940a27921e2c47b063600141ee83c517e10f761ee864f11ce24343c288890d9220b2368c4d717d9193e1ee80e708f6005433b87da87bb11ec18d800507ba1ed218dc0050bb20c6a31cc2730af218e434086830cce261c4ac8a9b045216dc23084150c9d18e61398579140e0a7c51d883c89d31404368811d12c10c6e274831a8ae7047431c43d98c92058a18dc47b02fe00142d68a8f121a1e1446088fd12ea15cc5ba89b907b21cfc48289430636303c5a1882d078a1b44473497591fa23043c2847b02fe00142d68247101e2a541ec89050636303c41683c512c2239c08e86d087b311ec00289f107b222924b2c80b0f610f661ec8bde9043018c199882088f711ec2ec8004907b048c49346c58d8a1cfc4b2883d13ed) (ReplayFast.packedGroup 6 0x103435c8a390ae631cc5298906812302440a4c0150181028e2cc875481230054453851b11b6244413282370ffa012401e8579118a1e2444687dd114607d40488123112e11b449284a50cea028c39f8c2313ee141458f40a38c16195411a80ec81231ddc3fe403d802a00f40028112807b005447f844b007a0904048811302fe0054488826d0af2229c4628789111a146c1618a91029220bc0518151023a048c0c08cc3140e13fc27c86811326261c63987f8830309b42bc81810ff21ccc4dc847b08c2249c2fe81cf0dc210ec1184151842209b42bc8961053e13fc22340a385862a4406586c9014613a45a18638829305241d180151222229c28d82c31522242c0bf826d118a1e240a88b43053e0a7409181ed0302241c0b884c7033506062bc845d095227c44938c73130a31220a8c579118a223428d86810d061a144c389590c5a2a0423d84610bfa1b8459c843a8293005448888a70a360b0c0bf826d118a1e2407388e901462d0c14f829d02460aac2bc84a913e20bac4938531039e1bca051cbb70d05024600a88a7122200f412087fd0a3622343c488c511fe02444178113096e09b416181eb03e62a4427f84f90d31024610d80150226005401e824104da23fc488851b114e012425b844b0af223143c4888d05862a441948673130e02440a483a302a204740918579150216dc21d86df0dc21a4c30c82f10a5e028c2fe4151853e3064341850f12b224ec11d847b08c2026c10b893c8293146c00a88a71222231425b82c30f1222345488329130e0e34024826d0af2039c47483e506e62a042db88b7085210e420384150292046c22d835f061a1a8c34d8943134a256458c89f50c9d0526136829f1832250c4c8409185862a4402484b70af2252c6398a8109fe13e435c86dd0ae60a7c60c89431322043c21d403d802a229c01e8091105e05fc225891111fe245c139851b0af223143c489b9076e32b4399811d024607c44c387dd00de186454085b70e261b840a484e90a660c9421d414993e22b02048c03d002a23fc00a8911114e05440c08113051a242c0488149120d024663a8171098e024401b4181843605fc00a89110af2229c462888d0a36039c4748247102214044dc87330e721bf44c386f9150216dc21b81810557241c0b880e4830311742548c730df62f04296847502960b041ec4151802a2444453826514b2241c0a888e90e4e052405d88da82a3099452c8907095211741758247102226e439986fd0e760aaa0a4c9f1122d00f600a87fd002a229c47f803d0227236c060c0b90fb9028e16084ff06121a742d140958af2147448b40678c261ac41b4403d896e24441618631122d005600a831b07ba237200ac0670a3616b414c80a30302025401e8241002a044c13680e713c21b0c60d86810862199c41283590da100f614c801509ae16b406081270be22fbc2a581a3007a03c4316868502921b0a00ac0e70b5a0a640898c7d002a135c2ba839d017602ac15d848281ef145c23f40958146019c04a85750172133c3ed40958302028c033851b077e0254120815104da278409386c30d021a144c3862d160228e444e4095877e0bd42ff839901ce025407b87ea85cb166c2b240f78bfe15e417283bf113102561df809505ea09cc13b82750fca207c40d8759104a209c024812701ee20ac1ccc4bd08d2126c5748399090613cc2b281a18b360b7a07bc43105d612c40d080f70e060d841b289468bff0efc2ff80c1017218122ffc26501721ef4123822f0f7e02fc2ff4605933a1f4a2ffc1f515f62c1453b43d181960f420c0c1810145138e05c87be87a3199c36383d089bb178c55240a39262019c28d80e70b5a0a6426e84d70636234c36881270be2055c1fc824104da0a7c34086850cce18b42a4882302d2196413180a301e11376498851b09ba090413684e289bb1374271c31b1136234c44187f089bb0994139831b1136234c3f88823009208bc0938247017e20240fa8a76898722e440443f984921f4204ac579165e22d43a581270d0d019e04a806707bb02e43ef4095812a31ec03343d1986a26ca1bcc42518c50b9605c87c10f961f54024895683432a0c205860481ef115c376830a81c702ac641409580ce146c071809501ee039c61982f7077e303c0a840f7812a019c0c0851b01ee2bec09388e1104e09245b980cb04820f744dc40f7829222644ce80f6829309cc4a840f7904e0edc5b940a3807a271204ac0e300ce146c04a80f712a902562d68299012a0fe407380a30bc6241204ac5ad09120bdc0c0809481ef038c03381490d5a03dc0a840a38146054605c87bc8293146c07384890292278444c84311812099460d414987a2138c2f18015017602ac00d40e380ce2554071851b00ce01240d08149077e0e040c0895104e627840938c1b150e30620a4c0490af20bd40c0837905ca05440a485ff12a2255c4f0437990f2206c4ab887c85cb012425b87810c3e130c2bc84dd12a209cc065895706a2306417287790d021ccc08e81231632168c23084ff16f22abc1bc83a88c3f20b4479888911821e1430f47818f0222f444288f10c3e20aa356c0b90fb117fe41288b10eea17fc47044dd904a22c43ba861f11c106860d080670b5a0a640c083f9877e02544bc82f68343038c033851b01ce02ec05580b901ca1bc40ba87d88303))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec446a8829100a202c3fb8039808a009401c40c1822615e402281a904e609b413280c1107e208c0bc892f0a02130a0bcc567094e32a452c88d6818309cc1ea827304da09940228179018106a63d582730f36011401284ca812b09cc04a88d5008a201441487b1004a00e427a88fa834f32c43d5411384e6099402288dd1062009401c8112812b09cc29f809504da069c261883e834f0114139826d04ca0306012803901a6211c52c87e6812b09cc02280c102f2207c04a883082f301141398265004a00e42b6872312b226e4089c90914b21ffa060c8dd113602562bc8501096624ba048cbf50e41011602289d5002901e6272812c802b0114060804511b6001402280950fba005448584d101220254022891111b6044c0d3882f0af2231444681790482084403c87fd03521a0434186670ce625644f2823b155227dc1f88415131906a602281a7105e05e412082110a36044c4858a0711ca19a44d981ea80f3011448888db012a069c0bf8078834f01143ee8015121613440d38091812220420d3c0450b5a069c0f287fc834f05e41208113008a005448584d110f61a04341898712b227dc27b81a7078606a45cf89c28353275c1218716834f21ec3408987008a2a0428d88e90d062564554841518461a143168941128607d400a890b09a223143628b4d0ea2077c4834179808a29ba089c0451079025602288db000a011446d88ff122205e41d18095022620bc3ee89750a3615e402288c50f1222341db89b9195a07c408e81230ae61ccc39f87390c02261c4a186bf0e2a16dc0f98325081a0dd4299845d0e3206b45eb4113812a00541e183a3008a236c485836b11fe06a4483845d0fba044c3fe84df049209040d388110412066c0b48896834f15e402288c50f12223428d89b9195a07c4399873f0e7219cc4c389430d7e2a0414f81f30ae610341ba83f70e32069c10c85f7035b0b2c1ca411388ba112c0228579118a1e24446801505f616ac25589170482044c34086830dfa26944ac8b99068e11ec5548461081a1aa434985fb05da2992089c4ab08ba146c5bf8b19053a2d0c0d6873308c2044a0d6c01505f601143c488c50c021a5c17686e50af219cc37e89870c3a1254540852d02b610ec0d683f70479025600a83c3008a242c1b588ff0f1609941368273048220bc0d48907012a1ff455d85be812b011404a41a985e62ef426288c706260c6438b82d705cd05e60228911008a23a41b9851b089615e44628789111a1f74124825b0482204413689b9195a07c4399873f0e7207e433989871286182c35f8a81053e2d0c21b85730c0218cc372871502f203f410c89f90aba1f2420a875082f30dcc11e81a91639044e2bc8045118a1e24446851b08f6193a01ec0cb086200f2049c33d18da115a03ac56308e20de2030c2d9062e0c4c04980bb00c1011603a825f002a01141e48b0b0ae9011600a804507a615d426d8c7680eb005403a84e1183e005403a8c17008901d603a8113002a0f4c26a857480eb044c00a8ae5008b01d428d831b11a2234c02283f90481044e00a85ad00ea0a642f884db183e252203ac5d91262178c5ba84dd053206dc03a404584da011201ec35b136625dc5fb4015802a275400a85d7007901160938740807b31dc18d8b12802b005401e8179008a20440898911078a1f7426980919796225a022c015012220bc01e8045074605e40898911078a07ae269851b04e61f744628789111a11ac0f581f30d0625644fb84f713ae225a0f9c57912be0a7c14e811d024607c430c86010dc2054421d89cc83d70fa4548881d057a069628b8486831b27dc554834307d622ea0bcc03d002a024441787fd02f22044089851b122223143c4888d03d60f145d4890682f30054453851b0ffa0124048882f04e624442bc88c50f1222340fa887b0d021a0c342898712b2194454085b702f2084c10a89e313ee308c1a183eb0d522d742fd898f029a1a9c0ae818c82f30054048882f04e624442bc89870b6e14ac333803d143e088c483815708d2127425d890a80f320bc13989110af2146c3fe887b0d02261c2db852b0d0625644628789111a07ac1e289f71552308c48384bb09ee14142068469093a275c0bc4045802a0244417803d114e23a417a80450226146c488888d04e61e241e286c909a6241c1a88a530e6601e2022c51b1222223441787890ffa19b448387dd12ea09cc43d868106a21294022414988160542048c015007a024445381a50292236a0d2c51b122229e41e24091829202420c0c9f71552308c1a186aa8123005448880910482146c3fe88a7118a1e2444688db0fba06041d189750af209b44af8b3b0d021a0c3428673130e256431689f71552308c1a1840d0d721b7451c811d0ae610ec0d289eb0471060600a851b0ffa229c46d87dd1216012401e80e711d20bd41f28181102214641b987fd114e2ea44838591112e0bac2368485057a29ac1c94181802a146c48885790122090413687fd12be23d448588a7007a23143c4888d16761a043418685130e25643168a810b6e27dc5548c23085210dc2958343080e1ae451c811b0ae6116c639854d1526241a048c1490121054628284fd0d5d024604880150ffa00f448888a711b6146c48582370af223143c4888d114621ec34086830d0a261c4ac862d13ee2aa461184f70686) (q (ReplayFast.packedGroup 6 0x44c2e88848805317440148267105900a60898848801b044c120826904d600340028913048215fc014813991f2049c20885a50e6a1ce439e86bf0dde04e453988ec827323e420888cd0f22167414c83a3148a22ac64681fc805300140148912812f0014014c5e3121d0036089824104ce099410a85cd0486003400dc5cb149215fc479880f082225745c5400d842a09042e6857f003600340bc857f0faa29cc3e9400d845e0e3414c80e701be172c12d80bd027200a43de800d182e0a4c01b8207012e0dbc1a4832f0369006e10a82410b9a15fc2ce82990036098c0bcc1790fe629cc3fa4179815205e200dc59d0532172c00d4179946205e200dc22f01be1fec518801b016e098a121c267046b172c41642158fba20bc120857f0b3a0a6407381c311ea049c20887350b4a10a4399873f0e72170436389430d7e17cc2a285430a8e14e429e82150ffa2e2c4ba4215920e0e3410a822f11d20f8c17c80bf06e60eac1c782eb057a0c4c45342158f161c9c51f88c2838700142258ca08227070c0894213916a049c44981eb974e1baa0e1c2490f9906ae3928c0282f302dc3848ab50355044e0898127000a07aa032c41503bd00860e281c300420192089c113000a05e20fec6010dca1d7a0efc5050b4d05e612487e10fb6172c3ee4113822607444e9411393a6034c11b800503f205e4089873f0c1618bc6558a16822708dc01c8c2303be169c282811283e7182c07541df984600e411b84150227044c0ef41eb84921f840f2c7db0ba21f520efc287142e07ac33d417984e215b439687230c1625044ac862f0072308c0bc86bd16d2169c1a0895a82f307e40028411082a2de456f85d1135104ae4e389d71759044e0868a2882132d345118b7e80f3256401c89410b4a169c54d8b690af60d042fe40398afa0a8a002c113008a15b4396894302560a7c08e829d01120424390898700f21c8c4a0800508961e3442685850b6e074c01c4113808a15b43968943022604ae08480450ada1c844c38079018209b43ae8835109a2a342068415025609dc022856d0e462564611895b0da504ae084826d171d042603c80450ada1cb44a18109053e04ac3c6811d053a022439089870e462504002844b1306204c0f88038825701142b6872d12860424089c29f023a0a740448721130e01e4060872312b225043058579151a27dc2db840d082a074c2728b62821301e438280d3008a15b4390898700f2030413a82770e4625644a0872d0c16250c5468c23081a1054084812316c5042661182a503f2092413f40c1965e15e44644079808a15b4396860b162201142b6872d1286092c553829d000a1c844c3829f01120474225818b03e21674391894100730d4c5a286b2806b01e401c8045006a112c084856d0e421cb44c38943163203043df824f14f609b43e140c188960944130880104da1d5a03cc039008a00d4225856d021201e406085850bba203c1278848821301142b6872312821cb44a18721130e00e401a844b00f20a741a981f103be22243c28109083216e203cc26d0bba016e3ed8251109100e601281e500f21ffc08988130f1a22444648045100a2ea4484805b007220c2089c1e500f21ffc0fa80450ada1cb44a18113053901e609581fd02f215e4022856d151a1c840f9807882f307f40bc81ac83fb04ac0f2803508961ef43f181fd04da09343f3412b806a112c10981ad006a0794095817984e60852095c80508961fb4095827302f21f9210ac03907a901e620a840d0af20094239803508961c843918997130e25643b285b700f227da109c579008a15b4095872103e7261c59741e5808a05fc0f281f3042623243c688130ada1c84396898712860a7414f8089048e21342c285b7166610d2109c1f303ca05fc01a844b03fb15e402280c10ad907ce0f981e5008a00d42b6872d12860a740fc81f1008a15b43968943053e1c8c4a08721130e1e3444888c9089618ec20c8b3283e707942bc804503e6198c59741f3806a112c095c579008a15b454687210e5a1c8c2068415130e250c4ac829d053e308c0fc81f1166604ac31d863d03d71d9435c41e584e606b41ea817f04e605e440241ad83ca06b20efc5dd006906b63d387a10e9e011401a844b0f7227bc0d6856c834b0b540d240c18e421cb44c3894303bd009601281a6812b0354397402592ca07ac04a802503e6011401a844b03fa15b4390872d0cce261c4a1869f06a60a7414f8089018204142aa8a7f0c7507f60f58095008a00d4225856d0e42199c4c3869f06a61c843968667130e250c14f81051991030604485b71666074c06041eb812a00941ea81ea83e707ac01a83d5008a12d42b58721130e199c225872d12861a7c1a98b19053e041461241eb83d62b5c3dc80450e9e1e843d3876683d7011425a856b0e5a250c0f5824b04ba2d543ce41eb808a12d42b587a70e9e00d422587b90af2265a012c025006a17745d5802503cb00d42ee87b481f3292c0df80f883bf16dc14e829f03a6022459980c183fa18fc095402583be086c012821b0072030440241df8f621ee43d387a10e9e011404a8035089606b42b584a7099506b62bc8045132e0c420d4c01100121c6a04ac09504da06a40568cbc83531ca404a4179804a030627a8cc4812b025401ac5ad053200d400287aa812b09cc13280950182) (ReplayFast.packedGroup 6 0x24dc028883f0afe168c3e884f700f2134c077c9d70cb1014614988c3041a01c414881c714b21c44518822d017e235c39781570b7e01442b6889b03461c843968723095a134c37e860b134a235403c80ef08ba298c17f847481c3001407040f7801e001440488750ee222b406f88d301c3174446c40df824e274c2b681f90e5a1c8c4a189590cc21b0a061c2df01ed02360b888b2801f023400780de811b003c3ee407991ba140446a400f801e001405c85cb11b1017605c88d8801f0014560400d8a221212002c005001e01e400780050fc2096c40a80c3000a003c44a88cd0f2200342b6805d0e5a1c8c08e808c8187003c002890f000a003c48985e311f2049c00685d7053e030c48a407d85de2a5a02ec00d1299003e007800d00ba01f457d894d0b861f7203ec25f001d01762e3800e8037017418a400f80fa006c007407d801e01f406fc5cb0fb501f60078567001a0924120857f12be172c03e88f2818726d4341407d8b9a003e03e800f001a244448685d101bd003e006838d01ce030c07087c70ea61f342b687210e5a1c8c33989431282256414f829d00720474091800f0fb6034c3df87c30afe005c3de8927039a08e411e855b0432085c1c985f9057a0b1416587cb0fae137c55940e1818603e4070810916e617445ba4109801a2d6443d40f984b6092406180f916ea21242bf838d0ff60a4c49b85a309ee2a5405b867702d2275c23684d9090a0514171832f036503e606180e101f217443fa8b7301c215fc49b85a309ee140447784d3057d03e612480e11481030e00687dd049209042bf895f193d01f603e878d119222443ef89111062092407c884c80fb042400681130f821f1c3a987cd0ada02bc061872d0e4604743e1894312b201f40694113849204e42e881128273038441380c31085044e42480c3105904263ee8249001a09042bf895f036903f61c6801681c3003466640c38afe0034108856d0e421cb439186670ce621dc4a189590d3e0894111823f047608e407c829d0072168c06181d502820c8c07040f9842200342b687210e5a1c8c3338673128625041128223047e0a7c14e80c3039e048c2b986010c66161c11d80fd06ee0fc41c840e1837618da06fcccd11ed02364a1895900fb0a74007c0650072256a006c00f000a003403cca4d122901ce259856f0dee01ca007c00f04be025a014c0cb1971003e0078029001a01e443888f7024e15b43968b2103e501e60068831019609c4137878d00f2112c2b6872d0e4632e430589410f9e03aa03cc00d1062032c1cb88f6801f01e400785c700fa097c57d407d84ca099c03e808d15f1025e2e287da811b08bc05f8a2880fb170c4ea4079801e00a411b826904d6099c03c8127001a20c44758265071a039c593890d11921e3c3c6817f045e2964518829301c2037c01b89090e3a177c03e80510b7e15b44e981a311521c8c49384d3134a03e44804079801a21c447b4029801a244400dc5cb1219003e0068871001e01e4006801b011a172c014408d95e22132014c00d0052092c0938265000a2ad410d800d122202343ff828d045e28c455d854f017e037c38e85df1456014465b408d91921e340938109012e285c0e886891376023204bc10d169e1cc4046c4af096a22a448488371201003e006800f00f3016c486400f8b96003400d887100f2003c10988c480f31de409385e0801f0034438800f0b8a2132007c00d00f2003c44689a3168901e61258830801f003c00680290496049c00689110ffe274c0fa817a801f05fc138826f001a00a4007808d00f215b420782c90ee50236125891080f3049c00289d30ada1cb4391872b0c1625044d286ef01e22c6c04286190c26264c49386e10d6213ec21f845706ce0c14039400f801a00a4093838d00f2023412584d308d600341328911001e274c170838b0ada07b429e853908da1cb40be860b033901e603c808d8496240203cc32d01ce134c28a8a530902121c2b182d5049622a41f382f7122224242568a2f076900a612588f6803723ac1258840801b0014089800d0aee006c427826904d600a40bc89128053001404b8138803700a400d807904d209ac12640798052023410d801b02261d7441d8078811b006c006811303fa15dc5d888428053006c0898265071a039c01485d10429006e0e1808d0226090409e801b0b961fea09ec1c3011a00342bb888d0f1223d43fe81270822169439f87390e7a250c30586bf0dde2c0c37a89f9170617ec09e8b14838717340e141b5800a3282046c265011a28c411780bf036a2db44da862b148506d6132808d0b9a2662046c1130482099c11a882e801b044c002800d011a213c134826b02f315b4002884f0afe225446687910e5a1c8c4a18959007216943f08415036a096c40a408d801a044c132808d02f209a41358243049b15fc2b6872d0e46250c4ac80390b4a104420a88b510fa1de40da8b7284871744073838d042b1f6c00b87fb146219da0bcc08d04360034089875d107605e403cc843024e21cc0e88079022207ac61c40798822049c0028a17050e19f403c86830dd20f84581408d801a00a404681fd84ce2ecc413408d80520034089875d107620d440b884304de09c42b6812708221cac37784590e4625643968943160600e42d286bd011a15ec60a41b59846256c5be899282f3))) (q (ReplayFast.packedGroup 6 0xea412f87d1006a214a1d4c58d0b1e0b7c2af85a909090d4e1fe83fe869f10042018564865b134c5e54323815a096c190c799000a200a18ec7830ac90bc6337872283d7104411f8568820f174c47340c187520a2455c406985e60f0c1894015820e230400a88c500d2107c46686630181041e00a88c500d2232408388ad03d60f9a00ac107115a01a44648567002a10441a786e7130e030446685cb1181085e1788574802b01a446283fb119e0052083c0b90f9901b61b583cf084e0bcc1a982170625005642b8015119901ae179836c80d30c8c034806d00d60c74190825f04fd04160838104859712c416540318062331a061c32d0185110622585ea8877112c2f74435889617ca219c44b08910d1622d8344825f04bc1a2442788820d1220ec41d06890eee1dd8344878f0f1c1a243c387860d121edc3db06890dae1b583448847110c1a24421888a0d1220fc5d1068904d609a8344883317a41a2440f8bba0d121fdc5e706890fe62ea8344879f0f3c1a243f785e60b521f3c411069d070e23081c2872309f41c843e58b661152103c56d151a1cb4391840b0826250c4ac8bc912b50806103820100f5027e179809e838f03540e343e38af2129c4c443e196ba064c021861682f70c240b5817a87bf0aec24043dd8ada1c8c4ac87210ce6199c2bc821104fa27944fb803900ca26321ecc01305760e4a1a2c3dd07b107a61a28ca303d10f764f088d3000a217a1ecca030f5d0f561de8310878b11b449f431782e20c5a154c05901f508ce1548233076106f60ba81bd07f608b21dfc6c70dfa2e22006cc6b14e2212a004c0090019085e0048216836b00240da43b7801216fa03ac00900e9080e004820282630024098437580120dd21dac00912550ec600486ca8753002433f4177801205da1ccc0090bbd0ad600482b4866b002419a433780120cda195c00906550a26004828880f7002403d439785da1ad2003c02f000d0db61de83b080c30ef4030401b89be0db400d439580221c6a11ccc11047105160a2823882f705ec11c43938ede08e2046c08d04710e4628f823880eb01d411c438b941a08e21a8c35104710d8e1b1823883d307a411c438995d608e2101c20304710e164bf823886f3107c11c437794b208e21bac8cb04710dbe63a823886d3109c11c4367884608e21b0c9ff04710d6e5d4823886b32b2411c435595c208e21a9c53704710d266228238868f294c11c4345980208e21a0ca89047105de0bb823886532ef411c431b95d208e20dec1bd04710c665088238862f287411c413b827608e218aca2104710c464de823882df05bc11c416b82d608e20bac17504710bce1798238861714ec11c430988e208e20b8c17104710c16263823885f3130411c42f7899a08e2178c4c904710b9e25f823885c3131411c42db894208e216bc49d04710b5624f823885a7126c11c42bf8a7208e215dc46904710ae624482f88353122417b4013897608e2008c005057d0026004801100261bc405681a8810b194c04281908353004c004801103520aec397800505721d8a165c04915890b1652b802308e90afe32c86f08573095415c4035800a00d215dc0b90573004c00480110de10aae041830a854710c4363898707522c8439b4295882226da029c05303450a460b4819a851b0994112428789a2277a130c585132909462808628801b0e0c1cd800c849f12d409e89be847308e412a87d8847308e4431424d82d2269c45f4239849a1f620e7c57f04ce0844390872d0e46199c3398943039e2564112823b020624bc2d2809907e216ba0e7c2670422250c338867906ae0a7c11182390206073c044818518961d22126c0b9015a235c00287b28487142c28b8332801b158c1c2800d057105262d281490b4504f64ac89a5029e04f2120c41114da15b211fc1f30e4508f643480b916be216a020c4b902c20bac1ef80f91506125c219855908ca118c490822703ba0334020423583fa219a06bc38901ae0ed2020ca75132618541b085f700820c2a10cc93513ed03461138223021a034210bc2db05a610820cac58503290856258849883fb1f1412d81fd042709243e241fd90ca175c1318c7910ca175c1318c6918d615e42e5884b18ce0e3420881fd0426217439c8a450d7e215410a8a3d10c1085626780a9016e1c1c236834a842731ac2d28c530822216a0d0c599034107f64258aad18d107ce4a08959159507b6136818d8af21c843968723130e250c4ac8a810b6e063414e41d5870215920e6c9d9035b06b43d541c38b4e104c35441bb894e27020dac22d150a0a520cecb710f3d05f602288df000a1eea0bdc4c70edd05e61d483a7019e28ea0a2c4c70d4905064308869100620cc2808932827b140450c413984ce1422089c46118462032080c57f0e421cb439186731286256411c8103053a04042d141098afe15ac49787210e5a19cc4a1823902060a74080c1cd0376249a07cc2eb095a125207bc1070fdd03861a281c480f30d54645853480a309bc0f8829c801f003c2b385ad000a0a6407388ad0ee221d440488dd01ee208c07088d30be6049c49b80510526308c46883e30ada274c390872d03f207c436389430d86099452c822f11ae0be405f80790afe2d0c2d185a50c2a1414289407984ca285c5a58101192228142a74051801e049c00288dd18fa) (q (ReplayFast.packedGroup 6 0x8f62c28390813f0e0404f423b85b20b9c09542258afa102c5454131879e0db2085c4ed1701007e166801f01e1026613382110d02199c112868312b219cc2bf823b0b461694085809907e20d0c244405f80be04c2119c005004908ae15f85c0844725f410bc4af12e5084e25c8b2c841f0eec5ff4203892212540ed816283c30a6c51c41a382ea0c2417083f683130bdc0c4413386d60f3c18c82b90265045e1798311022e25b20ccc2bb05a60d54279831a82ef0f4c10b4117822e10ca0b6c16d04aa1efa0b6c16d01ce0c84271880882db1b043cc413189b2068a07dc2550fb903d61a7840481e7062c3ef40dd888e10f206cc0a5192603744d7844c81ab00d446840c182d22afc14881e10732082406c822b051e11ac0d940b383b614d200dcb3d122900360cc8169003600342e78ac6801b06640b48627033205a400d800d07f62b1a006c25700360a640068c6b1221003607a819902d205b409880c10036330456382990bca02cc62d8373001a0a8c35d40c181ba0aa4060401b82ee06640ab80fb040602fc06c80f30762068c252801b05d60efc52d401b833205b410180d900f6035407d816902ee02c41d182b9056a0cdc19a832b0d9e006c5134203833205b409880f508de05a410140fb833205b4098816901ea083c07d846f014a01640608700841f06640b480dd19810666119819900b20a24079822a8407029419d40f5854e03d411741ff93ce0a520bbc1710406066402c817683130c240b583f68207055c252852b0916083a059c0a7016502be08187df015e1e54065856d0e42199c3e3818904e60f445058229091e06320c4c0af0f2a032c2b687210cce2794040410583ee11fa081c0af0f2a032c2ab40af8006039c05781050f8a15b4390872d0ce6250c13987530496062c3e184ab0b0a0844081410584ae02be3ef856d0e46256439089870ce6199c2bc80e70f8e000c55489f7068602bc040827d042227941308437093102be2b6872d12861c844c386670af21d4c3e3856704e6063450380af0b6e14c40828089093d05e62c084eb0cbd0596139818c819f08f43e24003800609f41398081974a0914109404b831207fc0a687870bed00f620d84548007297401e84310746199c36389870d3e0ac448d89cf0b7627ac06780cd0aa6160c2c0852b044615b41d3815703b61cac174848f0d421bbc16d82dd094a114c040840100de05e4254860d0c960cfc18683cd0096000c0b240818862261c4e7856d0e561bbc2c186670d3e0e8c36382b10b76160448d80cf13d6088c0ed8553074e123c16e845302ae14ac17482db094a1a841cb8c41061a0cfc353407f80fe020422b44dd8a560b6a1cbc4310ae21c843638987139e16ec2a98581074e0bbc349870f0a65070e0fd894481db03ac0e180ec862f032c06383fd07ce1a4c1cb420f85760b5a0f1c171070a0be418b8c8503c60e64100820e89b714042d344d785b20aec24144d594c21f8452787bb000a0954435437582e232141ba44cf860a05c41a444cd888e333a197c77f10110b8e0bf88db195202541ec88de812312b451982eb0121046619782e3023104d609a807a86631f440568b510f5505460a88c46810707d42578161187e1a24390872d0e46199c37e89430caa256443d8051032600745a38c2304e2020c03c84030662259a007c17f001d132e46a89371371132618582bf052d131e0b883050412066a145c26b17c1073e42d826d039d097612e88dc84330bcc14541d396262372077c4d101dd073e2bc885b0ee21ccc39f8739130e250c4c085b7053e0a742b58b330112074c04a84bc83930aec17c899b03920d2a0dec97d030506b60b08049059608543c3814d03de07dc1f34109842215ac13387210e5a073c3338943143e0d5c14f8089021104b61a184e50259025642d877110ea159c0bf84af097232a446c889b0576222c0de840f11ba13243a183e9012a06b42b6872d0e4606344a1895904ea09dc5bf89f7088605442634095895e159c0bf8ca90576236425281bd081e237404a8218899323642b3817f1952129423541bd895e159c0bf8ca9057612e444d88d9037a128c46e44c786b620220dec4af0ace05fc654885b0ee221d41ad88090ada15e43968723031a250c4ac827504ee2fcc2218148812b1cfc4a18733130e216c0bf84a5095e159c654857906b620240fa887b140e099441180b1045e06f404a441d88d622ba1b6c383083a2462036c38105e60db4170806c898b08e40f444c18d2a1b82035c38100d50ffe166868f07fd070e041847e802b00540e14207802a081a1f0c01507c10f7600a83dc829300540a441cf802a073a020c0150081042600a81088203005408040df802a037a0a8c01502a1060600a818080cf005403344bf802a2c7a1e6c015079900b600a802c897b005449344bb802a1b52258c0150d9912ae00a8cc8895300545fe420b802a082a250c0150c41127e00a863a893b0054602449b802a302a24cc0151319122600a8bc684f3005413c447f802a2cc2238c015161d11a600a8992825b0054096445b802a1aaa193c015064d112e00a85f4889300542fe4447802a1ae2222c0150d5d110e00a8600884f005430c4403802a1852037c01500dd100600a861287ff005435443fd802a185a1f3c015141d013e00a804e870b05c41c243a98b16) (ReplayFast.packedGroup 6 0x3ec252817d0aea009c1e485e511cd009e07d817d07f6179414c8ca50206317c6358411004e07cc3a24027832a009a0bbc17d02c203ec0a18177094a17946598199194905de07d816102ed05f60ed80fb028607f4073817d008a297a0edc0fb03be076c252898b0f69077e0ed80fb094a058410d817f0f6a291c0f48ca483b7058407d81430436076c0fe80450f7612940bf8a47131622ac26284b71939076e2f280fa838b13742db4163819625ac55040fb828603ec489415189ee0f7a07dc04501f6219a0a1c16102ae050c0b18150838300144f9416382c605840ab84a502860aec16a83d90aea129465988d9194606e600287b482c7058c2e781fc830b0064199806380c60ada0b1c16102ae050c0a8c3d91215050e0b084a502ae050c485839306122c520a1c15702c212940a184b702a2172c0b188e707ee0bcc1e485630b7a0b6a0b1c143096e05442e58187030a173c0fe88cf02c61ed409380cb14ed058e0b0823882a3172c452414391fe050c2e78860828723fc2e58ca518f6058446a800504721ec209fc0050f6104d62bc8273030a040c4b7412192c605b2087c4b9094a043c45088e315860bcc15f82da822723b448183151155043e1ec8b8c813b308c0a4857d02a2126a047c5cb18ed022e04582aa80f309042b6850509fa1cb41128943097501a62b682250e5a1c8c4a1895900a212c420981de807b05c41b3403386d611f44fe82bd05c201a2018c29910a5005625985690e5a250c00a81f108ba1c8437e8290802b0a2416082c3055a117425985690e421bf4019872b0dde1c8c4ac89a50e5a19544a180310922124c17e82ff0ef60054323807f08b2043c01e841b0db2112427d89fd0296058c03f89d317c607e4201403d8a022864258814b02c50056259856905121c8437e845d0062124417f82fd0926005416382c105860ab4019872b0dde00f403c864b0c9219340478635028617dc04d809d088a043c090812907f9043e0878458813b15a439189590e5a182c089408f8ad21cac377872312b21cb4305808f06fe111c04e811398461db41514079896615a439586ef08ba1c8437e803305120ab416182c1002a00c424882fd007a1cb432a82ff0ef6124c163872312b226944c080790c6a023c22384fb09e227f40dc8c2310e60a8a01ec68b007a111c2bd858108361164229812109421bfa047c3f307da114a03cc14317ae058a01ec3f507de114a018c289058e0b04156845d096615a439086fd00661cac3778723134a1cb432a865d128600c40a78ba303ea063c3ad848f02b6011c181813508ae048403f8079093a195c59d81c0806312cc2b4872312b20a2415682c100620b0c01e808f024e0a8a047c289096615a43968943053e12cc2b4872b0dde044c192845d0e421bf4019813f0c92023c03c85b30b6209cc22a845707da0bf431a8a630286080a047c4b30ad21cac37787210dfa1174217808f08aa115c1f783ed05fa18d40a18a62827f1c3c2388534822732341b2810f87d6115a047c11104e2115c17e820280ff04840948402807b12cc2b4872312b20a2415682c100620b0c22e87210dfa00cc39586ef0e5a250c01e84fb096615a439689430e561bbc22e87210dfa00cc14482ad05860b043918959006200f4277852d002a0b1c4d2865d13fa052c03f86110d16106c6468021011e04840878454811f323437e8033055a17dc296866708860ff43728649087e1154229829b05fa080c5eb8929013a042a03fc5690e421bf4019872b0dde191c36e8113087e100c03f81f902520d94620808e822715a439586ef0e5a250c39086fd02422f8c10182fd08ae043e088894e807b111c224828f0e1a1b640fc85350836180c2344031836e11cc28089b91546044c266401585120b04156845d096615a439086fd00661c8c4ac89a50e5a250c36382eb0df6124454181db006205cc28084b113fa00540a58649040500c625985690e421bf437d845d05d612440ed86c715060a2416082c3055a00cc39586ef0e4626944c3803d174600c201ec4470892111438686d9094214d420d83e5190d00c625985690e421bf437d845d05d612440ed86c715060a2416382c105860ab4019872b0dde1c8c4d281c503f200c409f89fd09f61124222842b0db2128401e40318ad21c8437e82eb0922076c3638a8300661cb44a186670062247425d84030bee2f5c1bd810a80630bac24881db0066080c018864b06f601bc1d5810f0699071625985690e421bf437d845d05d612440ed86c715060a2416382c105860ab4019872b0dde1c8c4d2872d0cba250c333828f09f613bc4fe81c502960a54018837b0216026c1d54295923a274c094849c851f111c22484450e1a1b64250853508360a8464684be8513117425985690e421bf40198723134a250423c847502a6052c0df850109f6140c144828f024e0a5422385f706fa0a8c204838e8547227c50480b904be237214ac129024215a439086fd00661cb44a1840305230a740ecc1dd03b10a3e22e84b30ad21c8c4d2847508f206fc34442898a0212cc2b4872b0d421c8c4d2872d1286117415782ad1112224423c8307037e0a2422885c504960a8426a826d10690a2625985690e4625045b487c7017221d209ac45d0066298c24881db159a14d403c870d085e111a097c12f026909f646880031045)))) (q (q (ReplayFast.packedGroup 6 0x12bc52d86670dfa248c20c841f10ba09cc476402d895e07d45e8802d032500be017890d0002011c20c8868808f000420f802104e62452017c02f04ae2194257856f0e42199c09c805a80830bac6168a32805f00042074021803a12bc4be8922803b12bc4a9400182c212bc0958c3f0e421cac33386c70dfa1a8437789670c12085c24b8923005e0434232811304de000402080cd074a00740fd829b0802024a00ec01d032617ec62083fc800330fc3908667095e1bf4491811304de099c139821708c611942a8855902c2259c086802f092e060c304872b0dde1c8c4ac872d0cba250c095808901ce00040878020800309bc139816100020a6c03f818f003a190c0aa400182c2011c213806f08861b8431286450d2e04d406882ed00020c045ca4047808e070a010c1f5003a064c0108129008f021c023813509820bb2010c42700de1004370865b0e16183430781af009a0c04010831f087e114c1a180e08043141c01041358db6115a089cc3f0e421bf410b85510112044c2ce8bb1019e0954504411390a62b3a087ca15044a16945f9834308d10226087808902c212bc065897d12a6259a044c4af0ad6043c0b084af0e421cb433386fd197e259c3048217092e248c23284af02c21954017811303a2031c305808905da1a4434b85f7088600fc167408983a2031c01786550c1612bc0d6808903c204d2044c089147104d60378166825712bc3034113842a00745ed410f895e27743cf810f0f7215c4390866702721c7a087c9dd0f3e1d3c3d08161095e04242b5879d0e421cb439186670dfa250c32a8959042e248c2a8827104de091c2d2816d03ea2f440c989db082200b2081c4af037904060e6879e813308441338099053e0d5c04481010ad90376170835881b70b9c51240d792b225041648a9908f50326022856d00aa1c8c4ac872d128615e4103814909420a9202ac721130e15e463982750319009e0a781ba8033009c25a801900aa2b0c064890301ae2184001841881af009c00c84b500aa0324481817f0ace035c05c80ae81af08cc65440c9804e015456184b50192171448040c982ae12940b0802700aa2b0c15f82db05d20e4c2af80190ada1c8433386c701920eb41d584290ab60a3411540c9804e12d402a817f0ace03246548019019602d43d840c9804e0154561801906e615b4391894114e2107a02ac019004e12940b081570576032440384d711b201542b687210e5a1b1c4a182d505d22a5c110887b16e901560138019019205842528055100e135c46c8373096a12e40ac815d01ae036c178856c81b70fe443240d786e6055c48785790ada1c8439186c7130e256406d8a9705d20bbc16d86910a5616dc10e863508ce139c2d140c9804e05842b381570192035c06e831905c503ee1ad816c81bb009c00c837300aa058415d84b5094a05640ae81570ada1c8439186c7130e037406d8a9705d20b5206ec027003215b439189590e5a250c2b381610576055c252839300aa167406b843b112a21ac4b1816d10f60194611803904e2088406e8cb881af03240b082bb02ae12941c9802700aa006420c856d00061c8c4a0895901ae2d6c46f40d785760e4c06b828681b715e4110821f0b6e197c0bc853308ce1c3206bc4f71266091442740c982c20aec0ab84a50726015400c83a3004e12e417a82db11560aec29580c910aa198c0ca8245107103262bc82730b6e1d344a1887b024101560b0802709720154095880680ab05842528055121a135c46c807b951e001412b886480ab058415d8019004e159c2528157072601ec02a89150006106418c82e3000a21a203dc5a100ab058415d8157094a0e4c00c8027081e000c5264019804e12e40b08157003201545c680c902860e244754055896a129456183390f62238c07d83cb07ee0b6c06b813b06120c2c37180db00aa2adc03d40c9804e055c0b084b9096a043c089813502c2009c25c8157171a12d408781130af2006425280c910ba1eb405a88d1083205444b440c982c2009c25c8157096a129418a885501921ccc1228a9d02a224ca064c027097205840ab84a5057612d408781130af20e44064401982ae058401384b904360064081856d0e42261c0b1817710aa0c5442e417782c2009c25c81570436006408184b5021e15b4390898702c604d40894163897212d408781130af2129443080fb18a20712081c0e7096a159c0bf810306722184471800519520ef404f41038972159c5c6810302870c54095c3891151040e5c6885d113a23ac002837905c503ee25a833905e6238a00cc157094a05840138019067212d447182f305b614ac25c810f022615b43908987032a032200cc15702c2009c25c84b5021e044c0c384a50576095c16b852b003222a42bc856d0e421cb44c3860b185616da00cc4a502c20aec0ab802709722e3412b801912c605b425a810f02260fdc43c88eb07ba03261228a9c80c713dc49c80808033058401384b902ae2e3415d84b5021e044c25282d50692032444d889d1152030c2bc856d0e420e4454e81d50342166c09582430032018a064c2bb07ee0c64468402781f605f40bb829918b603ec0be84a507f615d42ed81db0286061c01383c901922454476841102c503260b080fb02fa009c17d83fb03b6061c0ae8103019610c41b980c915e6223c0928a3a8207) (q (ReplayFast.packedGroup 6 0x31c3ee856d0fb60144070c41f0fc1027601587d10abe15dc2ca85930b460b7c53440518e46256439089870d8e1f1403a87df00561f4401d87c7155206043ed840707d60fb4540826d0f8602741dd83a100a1027601587d10fa604cc1a687ca80eb103c3ed4051870221fc008404d8056282201dc7c500761ef402680f301a61f0c3ed87c7018e1f742b681ed0fc21c8c4ac872d12862d0407d87d708c2014414e81fb083e031c3ee856d0e4625642bf85a512660d0c396894305162f5413f40518f8e031c3ee856d03da1f8439189590afe169449983430e5a250c5a0875304d6107c5ea8bf308d1013601d87bd0f8a01343e1807504ca099c3e08051045901d60fa80e080a31f1401587d102ea0042026c0c70fba15b4396894300561f4412587df10f6099402687c1045a05d43ed8051096a12e43eb87cb057608ec44580db0a1621bc378859b16cd014606387dd0ada1c8c01587d1027a1f5c15d8013090610740d0839f07360d4c07a404d818e1f742b6872d12862f440fa872312b21f1c3a98a0700a21f8404e81e4807700ac3e887c5018e1f743e387db0076092c3ef804d0f8215b40b287e10b2e05ec1da404d80761f6c1828171036100ee3e2802b0fa203dc3ed83050f8601342ce80fd0f820ddc0b8836f099e0dd408a84c906ba0b5c16d8075075e00ea07ec02b0fa202d406387dd04ce15b439689430f2a0a7c093840e81ef1f6c0bf80c70fba1f1c3a980f3010a034c3e080990f8503a606989390f85038661380c7174e1f72068c0d30f85033612287c28063174c3f0402b80561f1401887df071a00d404b87e0806300c406387dd047e15b2018c02b0f8a0e3401a87e108220792015c299010200ac01887df018e24e43ee402b80621f7c12985010fae1f6c14c8081048a13dc06387dd0056033405280fd0f7a134c24382bd083207fc64c402b818e1f741c680b10056121c26980170f79033601887df04a614043eb87db09ee031c3ee86f113ae12940f58418818f02f43ed40c58ada1f7205ec0bd018d01f6062807c817b172c2b380bc818f17940fe409d8942027205ec04509a902ee3dc800511b902ae3d280051135029e25380850071023e40c8823000a1e6a044c0a704a60674044808f0b9600e2053c0ab011e02ec05380b70fa102ee04780a90fa202ae0028b6a814f039c04780470179023e1298c53011e02262b380888023004405a8c7e802302ec0558010812704fc4304089808a2dda03dc07b1219021e12e816c810b131c0b6400f836e003a041c32d02d901fe100816c801300240b6406f86d205b2032c1b702810176292816c80b706dc0d9404d836e098a025c52302d9010e104816c807300e4547403f8086149a000c161095e15bc3908667197e1cb432a860b0dfa1b1c000804b00b606440428b97007e0c5c496822717ae013202dc161197e05340a385f70d22016c4908229092a032c176405b828e058465f814d0bee07740268227018e0f9c0fb83e0809b077433d8691000a1564108849505da27ec2d981110509012e0b08049059606b410a8787029a24b40fb81ef0bf603dc1fe40418092084c0c981bf0b4500e646c87db000a00e2016c7db005a00e612a8864805b02b43da800500b900861e0838117fe029c21282b4803712bc00d8570803b02ec371401b8036008400e8257005a02b45d987de805b326c010401d803a00860b087210422199c50f85490042315402040218e42199c09c80210f3e174c3da402182c208443908667044e032c05f8a1f04ca04e411b80010a560084214802d0b8215841d983b903520ef400b402d820e2172010c01b02c21c843338cbf095e1bf401c8211143e09ec10d8a1b044e15243b581390e561bbc3968655167e033c2e9802108aa00b4208890c80730abc1598494805b12bc396872b0dde08443908667143e006c01c833d08aa058411380cb197e086c50d876b00022434205802c8073010c1eb8b86805b09ec108827908d2186c085402182c212bc09280e900de100c0c981910cca2224025401b84221c843338a1f02c2152409c8021003600b4020401b803600b62e483f910d10086390866702c204e4010802d07f22dc2010c0210e42199c0b0854909aa1c840b082110cce089c05f8139009a032c1fc8038809b27743cf403990b621741c083bb08420eca010c21b0afe1c8443b82110cce287c0b085490ed604e43918021000100be19187c480432564010816d005e010412c87e0805f0fe420f886480430194611803909990076390866702722dc2000c161011200740268021000200b62a48a4e804312bc2ac8222800300bc214804d004200740b084af044e04342b787210dfa261c10b85510b6a213c000824510d50006257856f0e42261c21486fd042e15442da872d12860004026812b00420224073816104de00b45bb404784b605b2017c01d0112000401783c7095e011a026c01d0112000401783c7095e1084023c97d0395010613389d0805f12bc0178047009a0104010810311021df4430810904e601fc422404181122eac0268047005e0004044804107b6016a020c4af02c201043b4886d10aa0424010883904e601fe04180d280b7013402382b900020dac268813306260af402d885b083e008413988de80b712bc4d5404d809a2eac044404d80021062023c8e70002) (ReplayFast.packedGroup 6 0x94073809f11aa005c012883f04da21d43b887f10132208c053856b129e1cb402a8123023a250c25e829c813f0a6441f8585039e16941368875013d009614c883f0b0a073c2d2826d10ea009404fc4730cc6037a04ec41f09a9024e14c8009013a02b4049409d8172235204bc0470011025618581e705b501a60138068812309240044069817a00e200cc069003201b600f823480d3009c034406b8ace16740254069801200441248016800723ac001883080c3145c1ef401d803e218200cc4d5008a12d400c84d50532009c034401989aa007426a809709aa011425782bb00320e8c25c84a50632201c43682f50716030c410838305ca028a00ec045003a12bc14c83190121008600881cc803b12e401588a88033135402284b5095e12e414c801d012a00641398061013a01a445088fd07020ef41ea806b00da045c05f8429043208a4118866b108a1d1c5408901013e0d8c010409d89aa0114257801d012a12e404b831910da1354022802b115201be0b2856c80c3011425a84af0972129444e88e301aa0aec473837913be01bc47584f71709007626a8045096a12bc25c84a5003a2274473877511c621e415d806111d6035416c89df00de280428b8521019204c2030c4d5008a12bc25a801d11c60aec47384b90946227200ec02b09aa011425784b509720a640308069114223f41de81a306520072030c4d5008a12bc252817f012e0e0404e82f306c2018204ec4d5012e0e0402284af057612e4252880710da22a42b2809d014720e40f6856c813b028c061859b1041025e02282990121025626a8045096a12bc25c8299094a207c41482bb1362024601a809480eb02ec434406990c208cc46a406388be13ec23b405d8fd200143f84051825e0022027c0ab10a9013646d882311ba1dc443a80688097033c433403f808a219a01dc0b7001100c60548008801b00340f1402b84be0022013c0b90011007e12a8008802302b4004c009019a00443eb80c70fba002400f82530a0224e200fc7930011004600482990f46004406387dd00561f442b6872312b21cb43058721130e002414c87c70ea6094c0408c230afe24cc2d287db0a0a038422d83eb0f52325c130826505021f0405a822f0f2a02fc07640118022094c004401180561f4401384f70fb60044143846d003d004606387dd004e1f6c27b802b0fa21f2c00887e1151a02d43ca80c70fba15b439586a10e5a182c00f846d13ae121425284d3057a1ef40248a3908a20c32008c0110fa6031c3ee856d0e46256404e802b0fa20e0443f801e804f031c3ee856d0e46256400489330199004606387dd0ada1c8c4ac8c23044a1c8437e87c7074600443e582f5004e27dc2d185a70fc2154420983270e261f6c1a080f901660242013c0110f96031c3ee856d0e46256461182250e42261c3e385050fb6009c3e080310af210c435b89c880631f6c0188008804f031c3ee8009015e00c2008c02b0fa20b6406387dd00120a64008801f8056038c3e8401180c62c8a004c01f00121f5c02587e1002201743918959137201d43ef401f8f8a031c3ee804b0fc2017439189a50e5a19543058943002200243eb803b08ba129c0158753002a01343ca8127004e007c162803f03e207e45e4804f01e100fe06387dd0f8a00ec00487d7009a1e5409384a70d11007e3e2804d0f2a049c06387dd002200243eb803b002a017439189a50e5a182c0158503007e007c4d681bf13a500fe00487d7002213ec28187c500961f8402e872312b226e43ef8721130e1f1c346844b0b0610b45928cbc804f049c00a845d094e053c57f81f5004e25c401f8503003e1a3c238404b802200243eb805d0e46012c4ac84db012e1f7a025c051009603142038011018e1f7400487d700761174253802b0fa21f1c3a9805d0e421c8c37e89a512b2075c23b8475058a052c15e833f0106083c22d841705f61f4c36b8bd9012219242fd820309da0dec5d040c58022031c3ee80090fae00ec22e84a70f8a00ac3e3801500ba1c8c4d2895908ee11d40a98083867e0b341ff868f0dae308c20d404b80961f6a02ec0c7018901463ed83ef0076031c3ee80090fae129c02585c5125e1f7a025c01100121f5c28085c50fbd004606387dd00121f5c3e2802b0f8e15b43908723130e2564008818b0fbe034c23087c3126615fc27f85a50fb6116c1f58b2501c10046079802b0fa2284c3e3804b00121f5c3e280c70fba15b4391895908c200442cf872d0c16250c39086fd007611742538753024e333458180eb03b2043408786230979004606387dd007600243eb84a7002224ba025c0c70fba2a2c008c57f01a1002606387dd00a2002402587df09ee03a2004c0510f8a00ac3e880c70fba00243f0805d016a004424284810ada1e5415e82d9073e0e7425287210e5a1cac3e589870c161a8406987c304da1f6c04185850b7210a43de8049110e28e4186811b06be0d1206fc9f70af216dc54083eb025901763e2802b00ba1f42004c0510f8a00ac3e8800900bb11b4008400980561f4409b80110012017418e405181ee1f0406387dd0f8a014401587d10f8e1d4c05a801101ea1e543de80df0fbe0f143ed40f7818e1f743e2856d0e5a182c028802b0fa202d40088795024e03ac05f80f5135e1ef207ac0c70fba014401587d1016a1e545dd87c480a3))) (q (ReplayFast.packedGroup 6 0x7400f804b004e004400a800500ea1e843a78078803b009c00e8038806b007c0328037004e005403180750ada268401a404797ca14a201ac03d006a0af427b8411153225a2019c033008d00fe00b8818800700ac001403780ca009c0318067014a05ac01e80b10569000e01b802704fa19040014037804e015401b88dd106215b4390807b00c6004c026823d070e0b94426403780aa13dc01380630af225a40298037007e24e43a1883f070e0b9202ac05500a501264f484b90092065a011c0230059002e534800a801b003400540218042002a033c1c90015019617c800a80c70aec005406185ce002a02dc3150015004e009800a80ab0d1c005405193ae002a026c51500150116445800a807f142c005403d8906002a01dc4d1001500de28b800a806b120400540298242002a011c4d30015007607d800b8016025a00cc0450469002e016801f00b602f401e803f0016019c00c801d000a018c42a400b80b601b4033838d007a007403080050046017426f803700520ddc0b88375190a002c187804c8053019c0028061006e0f0c42e803d003a0e34011805d00da137c05e803f01ce023c014856d019610e4390872d0d8e182c02a803506a100de01e80190b3a00742808067006e014401d4037817a00fc0738407006d0146030801d007a019c1c680050046017403684df00a208140b7819a8077018400c859d003a00f4033838d000a008c02e806d06d60d14214802906ee05c4132800b1502272c0324029800a0e3401e80bd007e039c0478029007501b601e801d017a00fc1f18018809b02540264061803e016c01e80190af20074280896900c1006600f803d00323222033c01f007a00440804061807a0114036403d803e00ac04b8067003a00f4037801100c21404120805a807721740c48056806300c401d407380860372037c06f00cd01c6008807480df07f40254067813a00b2031cab10e4625042808072805f00bc00a4061804e02ea01ec01100c200f402d4061802208d40dc805a807700ec1ca401d8126007200cc0270031017e0e68009800a002201bc101000a00da01ec0bd001e00144334037957a21a2019c55f007a00dc0c282d2804707f443388510ec212d40a7856f0e421c8c36389a51276018c432802b10d22f3c2808abd02e6008c286840d10aa111c10580330d2201f442e405b804e005202cc049172628e202bc03b18c1015617482f3123e217201ac2830069002e542800a80a716b4220404d8b5a0a5a023c5c109a9010e15f84d4807b165426a40378b26135201acb1101d9008e20a80d680430aec06d401b8b12005200cc2330011005e01a8008802b002442d400f8f6e02f43da400983a6003c411801911b600dc0048091107e006c3f88267002a21d43b88109199a00e42528022801f025c00c88db0012003c3f884af006e07d4198400f8076316400b800f008e2b9a007c0170f562b6c0074017806e006414c803d002e135400a80b1153e22fc02c8293004205a40cf8abf023e136402d8119086900f601c801709aa00f4021820d117e1eac125800e807b005400b84d5007a1eac2e2800f01a500f626981c70182014c397400f802e003c26a4009812200e441f800900aa005415d801911b6005c26a834101f6171420f885905d223742bf856d15160134390872d028a159436389430fe20dc41d3844f17a100260048036804b135420f8038801b003401e40098072005400487f105f2005c26a80fb0712003c011c0250f55002644d801911b6005415d801709aa27a439189590046015c1a0801307120bd424088dd09ee142c49985a70e8620fc20380ff0011015e00c829900ad008e00a80190532008c02bc02b0869015600a8019002e135414c83a90b2616543a18037086a008e0098060802b005446d8019817a236200ac01911aa00e400a87f10046093c46e4015802a00e42b38019002e135402a804d083d015601c8023802e171426a40158072006400b84d5002a03643d585c5001d005601c801709aa0e8c00a8171011a06d417a40158072235400c801709aa21d425385690e4600dc00a80230b8a2372011c959134a14041288a1909b62f540118082806f00e400b809c804305a41268c8500fd00660d380190112236a00cc08700720024197801709aa107c66688d5002e135420f812710ea1dc4135826704d2208c00c872d0e46250c3058959160611845ea8c4d0c4611a200cc56711aa267c2b880851951005e00b81d3008a132c02281d3004211cc2bc859d0ace16b443a8771053210ec2f680370fe215b400c872d0e461cac02a892f128619544ac86a109ee2dfc2d28343002e07d443d8a2d04ee11c400480670d1e0b440778be71135005e0e980450986005a01bc29903a6167402285670b5a17b42bc84d3006e24bc27b89d70cb2002201bc29903a6167402285670b5a17b4269846b087611cc43a8037104609cc02b84ad113606943a183e90ada2a343908723130e25640c080de80af01bc02240378532074c2ce80450ace16b42f68037068e15041c240378532074c2ce80450ace16b42f684d308d610ec256889b076e0dac0d2807700e21d0c211805711a20f0c1c380370765015e02281d30af20e8c15c856d151a015c391840712b2168c27b89d7146e0284397402581620294397846d13ae0d2c2a5805e802f) (q (ReplayFast.packedGroup 4 0x16000809c8007007c0fe885300950006016801f0006009c02f8851002a006400980310ec204040028c89187e1c8c4ac801700021cac350872d0caa182c39084af0af20034027804102be056c51c80590e62002c23f8a2d01162cdc175848d0c6a026c003400d8006007c013805f0032004c0188c89187e1c8c4ac803b0019005e00f802e8027007c00c856d0e46256400f8023004e017c644800d93ee13dc028801a800b007c0138005005601d2002c01f004e017c0358018800701a40018004801707bc0824003805600440018027004a007c0138075002a018c20882410ada1af415e800a800700440018027003e01d4080800d003a15b439687230caa256400b804f007212e42bc8063002600a4020815705aa0ba402482bd0079005e00f802100c2009c03a856d0e4625644fb84f700a2005a006c171001a016c072403180ba1e5a001c0050056000a00dc03100ad000e0138003004a009c00d801f00e1006e013801b003e00fa00bc027002e318200dc0970036007c013801100be21441ee8080803b005c3f4401b804e006a001c003000b009c46d801f0382219a001c02b006a009c00f80150006012c00e800510621f940fa8b59053a099401c8033103e024425c804680670184031804300e60114169882500660ba421481aa800b) (ReplayFast.packedGroup 1 0x110002000c0138009001d000e01380010012227c0018001004e002400287b48007007c2b68723004e26d400a4001803e219400080030139))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478461 : (runProg 6 (evenMask 217) (s2478461,get4 s2478461 0) p2478461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h28 h44 h56 h58 h59 h64 h74 h90 h94 h122 h123 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u89 := (R u94 (R u90 (R u74 Z1320 74) 90) 94)
  have u92 := (R u94 (R u90 (R u74 Z1326 74) 90) 94)
  have u82 := (R u94 (R u90 (R u74 Z1331 74) 90) 94)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478461 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4001,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1209,(R u101 Z2320 101),Z3328⟩,⟨⟨(R u7 Z338 7),Z4091,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1569,(R (R Z2589 u82 82) u122 122),Z3614⟩,⟨⟨Z705,Z4156,Z705,Z705⟩,Z1825,Z2771,Z3789⟩,⟨Z973,(R u121 Z2093 121),(R u57 Z3116 57),Z3929⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4040,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1358,Z2362,Z3424⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4108,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,(R (R Z1630 u30 30) u64 64),(R Z2645 u123 123),Z3658⟩,⟨Z768,(R u37 Z1879 37),Z2796,Z3858⟩,⟨(R Z1021 u92 92),(R Z2164 u122 122),(R (R Z3179 u58 58) u64 64),Z3946⟩⟩,⟨⟨⟨Z157,Z4057,Z157,Z157⟩,Z1473,Z2409,Z3475⟩,⟨⟨Z494,(R Z4124 u56 56),Z494,Z494⟩,Z1724,Z2677,Z3712⟩,⟨(R u1 Z823 1),(R u37 Z1911 37),(R u128 Z2887 128),Z3880⟩,⟨(R Z1097 u30 30),Z2253,(R Z3263 u123 123),(R Z3963 u14 14)⟩⟩,⟨⟨⟨Z188,Z4073,Z188,Z188⟩,(R u94 Z1546 94),(R u57 Z2497 57),Z3545⟩,⟨⟨Z538,Z4140,Z538,Z538⟩,Z1758,Z2693,Z3754⟩,⟨Z926,Z2022,(R u121 Z2940 121),Z3909⟩,⟨(R u71 Z1158 71),Z2270,(R u128 Z3306 128),(R Z3979 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4008,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1221,Z2330,Z3337⟩,⟨⟨(R u7 Z342 7),(R Z4095 u56 56),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1584,Z2594,Z3619⟩,⟨⟨(R u7 Z714 7),Z4160,(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1842 u44 44),(R Z2776 u56 56),Z3805⟩,⟨Z982,(R u121 Z2106 121),(R u57 Z3124 57),Z3933⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4044,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R (R Z1366 u28 28) u59 59),Z2382,Z3432⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4112,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,(R u128 Z1641 128),Z2650,Z3665⟩,⟨Z778,(R u101 Z1889 101),Z2804,Z3862⟩,⟨Z1032,(R (R Z2193 u44 44) u59 59),(R u94 Z3193 94),Z3950⟩⟩,⟨⟨⟨Z161,(R Z4061 u56 56),Z161,Z161⟩,(R u94 (R u90 Z1532 90) 94),Z2432,Z3501⟩,⟨⟨Z500,Z4128,Z500,Z500⟩,Z1729,Z2681,Z3718⟩,⟨Z868,(R u101 Z1934 101),(R u128 Z2896 128),Z3884⟩,⟨(R Z1125 u82 82),Z2257,(R u128 Z3294 128),(R Z3967 u14 14)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4077,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1555,(R u121 Z2516 121),Z3574⟩,⟨⟨Z551,Z4144,Z551,Z551⟩,Z1765,(R u37 Z2710 37),Z3759⟩,⟨Z945,(R Z2035 u56 56),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z3915⟩,⟨(R u71 Z1174 71),Z2276,(R u128 Z3310 128),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4014,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u57 Z1248 57),Z2341,Z3373⟩,⟨⟨(R u71 Z366 71),Z4099,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1592,(R Z2615 u59 59),Z3644⟩,⟨⟨(R u7 Z725 7),Z4165,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1859,Z2786,Z3823⟩,⟨(R Z994 u28 28),(R (R (R Z2140 u10 10) u44 44) u58 58),(R u121 Z3138 121),Z3937⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4048,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2388,Z3439⟩,⟨⟨(R u90 (R u74 Z480 74) 90),Z4116,(R u90 (R u74 Z480 74) 90),(R u90 (R u74 Z480 74) 90)⟩,(R u37 (R u1 Z1677 1) 37),Z2657,Z3689⟩,⟨Z790,(R u101 Z1895 101),Z2824,Z3868⟩,⟨Z1054,(R Z2217 u123 123),Z3226,Z3954⟩⟩,⟨⟨⟨Z179,Z4065,Z179,Z179⟩,(R u94 Z1536 94),Z2450,Z3510⟩,⟨⟨Z515,Z4132,Z515,Z515⟩,Z1737,Z2685,Z3724⟩,⟨Z880,(R u37 (R u7 Z1971 7) 37),(R u57 Z2923 57),Z3896⟩,⟨(R u7 Z1137 7),Z2261,(R u128 Z3298 128),(R Z3971 u14 14)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4082,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1559,(R u121 Z2529 121),Z3579⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),Z4148,(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,Z1791,Z2722,Z3763⟩,⟨Z952,Z2064,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z3921⟩,⟨Z1184,(R u37 Z2285 37),(R u128 Z3314 128),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4035,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u57 Z1254 57),(R Z2353 u14 14),Z3386⟩,⟨⟨(R u1 Z398 1),Z4104,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1606,(R Z2620 u59 59),Z3652⟩,⟨(R u71 Z751 71),Z1869,Z2792,Z3833⟩,⟨(R (R Z1017 u82 82) u92 92),Z2145,(R u121 Z3149 121),Z3941⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4053,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1469 u30 30),Z2401,Z3449⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4120,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,(R u101 (R u65 Z1703 65) 101),Z2667,Z3704⟩,⟨Z807,(R u101 (R Z1904 u69 69) 101),Z2837,Z3876⟩,⟨Z1077,(R Z2222 u123 123),(R (R Z3234 u59 59) u64 64),Z3958⟩⟩,⟨⟨⟨Z184,Z4069,Z184,Z184⟩,(R u94 Z1540 94),(R (R Z2461 u44 44) u64 64),Z3522⟩,⟨⟨Z525,(R Z4136 u56 56),Z525,Z525⟩,Z1752,Z2689,Z3746⟩,⟨Z919,(R u101 (R u71 Z1997 71) 101),(R u57 Z2927 57),Z3905⟩,⟨(R u7 Z1146 7),Z2266,(R u128 Z3302 128),(R Z3975 u14 14)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4087,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1564,(R Z2565 u58 58),Z3596⟩,⟨⟨(R u74 Z587 74),Z4152,(R u74 Z587 74),(R u74 Z587 74)⟩,Z1817,Z2758,Z3778⟩,⟨Z964,(R u57 Z2076 57),(R u57 Z3106 57),Z3925⟩,⟨Z1196,(R u101 Z2304 101),Z3321,Z3994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4002,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1213,(R u101 Z2322 101),Z3331⟩,⟨⟨(R u7 Z339 7),Z4092,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1571,(R (R Z2591 u82 82) u122 122),Z3615⟩,⟨⟨(R u7 Z707 7),Z4157,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1831,Z2772,Z3791⟩,⟨Z976,(R u121 Z2096 121),(R u57 Z3117 57),Z3930⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4041,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1363 u28 28) u59 59),Z2372,Z3425⟩,⟨⟨(R u65 Z428 65),Z4109,(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R Z1631 u28 28) u64 64),(R Z2646 u123 123),Z3660⟩,⟨Z775,(R u37 Z1880 37),Z2797,Z3859⟩,⟨(R (R Z1022 u82 82) u92 92),Z2170,(R (R (R Z3180 u30 30) u58 58) u64 64),Z3947⟩⟩,⟨⟨⟨Z158,Z4058,Z158,Z158⟩,(R u94 Z1475 94),Z2412,Z3489⟩,⟨⟨Z496,(R Z4125 u56 56),Z496,Z496⟩,Z1726,Z2678,Z3713⟩,⟨(R u1 Z825 1),(R u37 Z1913 37),(R u128 Z2890 128),Z3881⟩,⟨(R Z1098 u30 30),Z2254,(R u128 Z3291 128),(R Z3964 u14 14)⟩⟩,⟨⟨⟨Z189,Z4074,Z189,Z189⟩,(R u94 Z1550 94),(R u57 Z2499 57),Z3548⟩,⟨⟨Z540,Z4141,Z540,Z540⟩,Z1760,Z2696,Z3756⟩,⟨Z938,Z2026,(R u121 Z2942 121),Z3910⟩,⟨(R u71 Z1165 71),Z2272,(R u128 Z3307 128),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4010,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1225,Z2332,Z3339⟩,⟨⟨(R u7 Z343 7),(R Z4096 u56 56),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1585,Z2601,Z3620⟩,⟨⟨(R u7 Z716 7),(R Z4162 u56 56),(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1843 u44 44),Z2780,Z3816⟩,⟨Z989,(R u121 Z2109 121),(R u121 Z3132 121),Z3934⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4045,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R (R Z1388 u89 89) u92 92),Z2383,Z3433⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z4113,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,(R u128 (R u94 Z1647 94) 128),Z2651,Z3666⟩,⟨(R Z780 u14 14),(R u101 Z1890 101),Z2806,Z3863⟩,⟨Z1041,(R (R Z2194 u44 44) u59 59),(R u128 (R u94 Z3199 94) 128),Z3951⟩⟩,⟨⟨⟨Z162,Z4062,Z162,Z162⟩,(R u94 (R u90 Z1533 90) 94),Z2435,Z3505⟩,⟨⟨Z503,Z4129,Z503,Z503⟩,Z1732,Z2682,Z3719⟩,⟨Z871,(R u101 Z1937 101),(R u128 Z2900 128),Z3885⟩,⟨Z1129,Z2258,(R u128 Z3295 128),(R Z3968 u14 14)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4078,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1556,(R u121 Z2519 121),Z3575⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),Z4145,(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,Z1773,(R u37 Z2712 37),Z3760⟩,⟨Z947,Z2054,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),Z3916⟩,⟨(R u71 Z1175 71),(R u37 Z2278 37),(R u128 Z3311 128),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4015,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u57 Z1250 57),Z2343,Z3382⟩,⟨⟨(R u71 Z367 71),Z4100,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1597,(R Z2616 u59 59),Z3645⟩,⟨⟨(R u71 Z739 71),Z4166,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1865,Z2788,Z3824⟩,⟨(R Z995 u28 28),(R (R (R Z2141 u10 10) u44 44) u58 58),(R u121 Z3142 121),Z3938⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4050,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1392 u92 92) u123 123),Z2389,Z3443⟩,⟨⟨(R u74 Z481 74),Z4117,(R u74 Z481 74),(R u74 Z481 74)⟩,(R u37 (R u1 Z1678 1) 37),Z2661,Z3690⟩,⟨Z795,(R u101 Z1896 101),(R Z2829 u56 56),Z3873⟩,⟨(R Z1073 u69 69),(R Z2219 u123 123),Z3231,Z3955⟩⟩,⟨⟨⟨Z181,Z4066,Z181,Z181⟩,(R u94 (R u90 Z1537 90) 94),(R (R Z2456 u44 44) u64 64),Z3512⟩,⟨⟨Z519,Z4133,Z519,Z519⟩,Z1749,Z2686,Z3742⟩,⟨Z883,(R u37 (R u7 Z1973 7) 37),(R u57 Z2924 57),(R Z3897 u14 14)⟩,⟨(R u7 Z1139 7),Z2263,(R u128 Z3299 128),(R Z3972 u14 14)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4084,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1560,Z2541,Z3589⟩,⟨⟨(R u74 Z574 74),(R Z4149 u56 56),(R u74 Z574 74),(R u74 Z574 74)⟩,Z1799,(R u101 Z2729 101),Z3764⟩,⟨Z954,(R u57 Z2067 57),(R u128 Z3095 128),Z3922⟩,⟨Z1187,(R u37 Z2287 37),(R u128 Z3316 128),Z3991⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4036,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1341,(R Z2354 u14 14),Z3388⟩,⟨⟨(R u1 Z401 1),Z4105,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1614,(R Z2641 u123 123),Z3653⟩,⟨Z758,Z1870,Z2793,Z3835⟩,⟨(R (R Z1018 u82 82) u92 92),(R u74 Z2152 74),(R u121 Z3150 121),Z3943⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4054,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1470 u30 30),Z2404,Z3469⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z4121,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,(R u101 (R u65 Z1704 65) 101),Z2674,Z3707⟩,⟨Z810,(R u37 Z1906 37),Z2839,Z3877⟩,⟨Z1080,Z2250,(R (R Z3236 u59 59) u64 64),Z3959⟩⟩,⟨⟨⟨Z185,Z4070,Z185,Z185⟩,(R u94 (R u90 Z1543 90) 94),Z2483,Z3524⟩,⟨⟨Z526,Z4137,Z526,Z526⟩,Z1753,Z2690,Z3749⟩,⟨Z921,(R u101 (R u71 Z1999 71) 101),(R u57 Z2928 57),Z3906⟩,⟨(R u7 Z1148 7),Z2267,(R u128 Z3303 128),(R (R Z3976 u14 14) u56 56)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4088,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1565,(R Z2566 u58 58),Z3608⟩,⟨⟨(R Z597 u92 92),Z4153,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1818,Z2760,Z3780⟩,⟨Z966,(R u57 Z2080 57),(R u57 Z3110 57),Z3926⟩,⟨Z1199,(R u101 Z2307 101),Z3322,(R Z3995 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4005,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1215,Z2325,Z3333⟩,⟨⟨(R u7 Z340 7),Z4093,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1577,(R (R Z2592 u82 82) u122 122),Z3616⟩,⟨⟨(R u7 Z710 7),(R Z4158 u56 56),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1837,Z2773,Z3792⟩,⟨Z977,(R u121 Z2100 121),(R u57 Z3118 57),(R Z3931 u56 56)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4042,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R (R Z1364 u28 28) u59 59),Z2373,Z3427⟩,⟨⟨(R u90 (R u74 Z469 74) 90),(R Z4110 u56 56),(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2647,Z3661⟩,⟨Z776,(R u37 Z1885 37),Z2798,Z3860⟩,⟨Z1025,Z2188,(R (R (R Z3181 u30 30) u58 58) u64 64),Z3948⟩⟩,⟨⟨⟨Z159,Z4059,Z159,Z159⟩,(R u94 (R u90 Z1527 90) 94),Z2414,Z3495⟩,⟨⟨Z497,Z4126,Z497,Z497⟩,Z1727,Z2679,Z3715⟩,⟨(R (R Z859 u82 82) u89 89),(R u37 Z1914 37),(R u128 Z2893 128),Z3882⟩,⟨(R Z1100 u30 30),Z2255,(R u128 Z3292 128),(R Z3965 u14 14)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),(R Z4075 u56 56),(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z1553,(R u57 Z2503 57),Z3550⟩,⟨⟨Z541,Z4142,Z541,Z541⟩,Z1761,(R u37 Z2703 37),Z3757⟩,⟨Z940,Z2029,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),Z3911⟩,⟨(R u71 Z1169 71),Z2273,(R u128 Z3308 128),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4011,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1227,Z2335,Z3351⟩,⟨⟨(R u7 Z344 7),Z4097,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1590,Z2610,Z3632⟩,⟨⟨(R u7 Z722 7),(R Z4163 u56 56),(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1844 u44 44),Z2783,Z3820⟩,⟨(R Z991 u28 28),Z2117,(R u121 Z3136 121),Z3935⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4046 u56 56),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2385,Z3434⟩,⟨⟨(R u90 (R u74 Z478 74) 90),Z4114,(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,(R u37 (R u1 Z1666 1) 37),Z2655,Z3668⟩,⟨(R Z782 u14 14),(R u101 Z1891 101),Z2817,Z3864⟩,⟨(R Z1046 u5 5),(R (R Z2195 u44 44) u59 59),Z3211,Z3952⟩⟩,⟨⟨⟨Z163,Z4063,Z163,Z163⟩,(R u94 Z1534 94),Z2437,Z3506⟩,⟨⟨Z509,Z4130,Z509,Z509⟩,Z1734,Z2683,Z3721⟩,⟨Z876,Z1958,(R u128 Z2902 128),Z3886⟩,⟨(R u7 Z1132 7),Z2259,(R u128 Z3296 128),(R Z3969 u14 14)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4079,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1557,(R u121 Z2523 121),Z3577⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z4146,(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,Z1787,(R u37 Z2714 37),Z3761⟩,⟨Z948,Z2056,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3918⟩,⟨Z1182,(R u37 Z2281 37),(R u128 Z3312 128),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4016,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u57 Z1251 57),Z2346,Z3384⟩,⟨⟨(R u71 Z369 71),Z4101,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1598,(R Z2618 u59 59),Z3647⟩,⟨⟨(R u71 Z748 71),Z4167,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1867,Z2790,Z3825⟩,⟨(R Z996 u28 28),(R (R Z2142 u10 10) u58 58),(R u121 Z3143 121),(R Z3939 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4051,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1393 u89 89) u123 123),Z2392,Z3445⟩,⟨⟨(R u90 (R u74 Z482 74) 90),Z4118,(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,(R u101 (R u65 Z1692 65) 101),Z2662,Z3691⟩,⟨Z799,(R u101 Z1898 101),(R Z2830 u56 56),Z3874⟩,⟨(R Z1075 u69 69),(R Z2220 u123 123),(R (R Z3232 u59 59) u64 64),(R Z3956 u56 56)⟩⟩,⟨⟨⟨Z182,Z4067,Z182,Z182⟩,(R u94 (R u90 Z1538 90) 94),(R (R Z2458 u44 44) u64 64),Z3515⟩,⟨⟨Z522,Z4134,Z522,Z522⟩,Z1750,Z2687,Z3743⟩,⟨(R Z889 u26 26),(R u37 (R u7 Z1974 7) 37),(R u57 Z2925 57),(R Z3898 u14 14)⟩,⟨(R u7 Z1141 7),Z2264,(R u128 Z3300 128),(R Z3973 u14 14)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4085,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1562,(R Z2562 u58 58),Z3591⟩,⟨⟨(R u74 Z576 74),Z4150,(R u74 Z576 74),(R u74 Z576 74)⟩,Z1813,(R u101 Z2740 101),Z3767⟩,⟨Z958,(R u57 Z2070 57),(R (R (R Z3102 u92 92) u122 122) u123 123),Z3923⟩,⟨Z1193,(R u37 Z2290 37),Z3318,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4037,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1352,Z2356,Z3390⟩,⟨⟨(R u1 Z402 1),Z4106,(R u1 Z402 1),(R u1 Z402 1)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z2642 u123 123),Z3654⟩,⟨Z764,(R u37 Z1873 37),Z2794,Z3837⟩,⟨(R Z1019 u82 82),(R u74 Z2158 74),Z3158,Z3944⟩⟩,⟨⟨⟨Z141,Z4055,Z141,Z141⟩,(R Z1471 u30 30),Z2406,Z3470⟩,⟨⟨(R u74 Z488 74),Z4122,(R u74 Z488 74),(R u74 Z488 74)⟩,Z1712,Z2675,Z3708⟩,⟨Z811,(R u37 Z1907 37),Z2841,Z3878⟩,⟨Z1083,Z2251,(R u128 Z3245 128),(R Z3960 u14 14)⟩⟩,⟨⟨⟨Z186,Z4071,Z186,Z186⟩,(R u94 (R u90 Z1544 90) 94),(R u57 Z2490 57),Z3534⟩,⟨⟨Z529,Z4138,Z529,Z529⟩,Z1754,Z2691,Z3752⟩,⟨Z922,(R u101 (R u71 Z2000 71) 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3907⟩,⟨(R u7 Z1149 7),Z2268,(R u128 Z3304 128),(R Z3977 u14 14)⟩⟩,⟨⟨⟨Z334,Z4089,Z334,Z334⟩,Z1566,(R Z2567 u58 58),Z3610⟩,⟨⟨(R (R Z621 u5 5) u14 14),(R Z4154 u56 56),(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,Z1819,Z2762,Z3784⟩,⟨Z969,(R u57 Z2083 57),(R u57 Z3111 57),Z3927⟩,⟨(R Z1205 u56 56),(R u101 Z2313 101),Z3324,Z3996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4007,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1220,Z2329,Z3335⟩,⟨⟨(R u7 Z341 7),Z4094,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1579,(R (R Z2593 u82 82) u122 122),Z3618⟩,⟨⟨(R u7 Z713 7),Z4159,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1839 u44 44),(R Z2774 u56 56),Z3801⟩,⟨Z980,(R u121 Z2102 121),(R u57 Z3123 57),(R Z3932 u56 56)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4043,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1365 u28 28) u59 59),Z2374,Z3430⟩,⟨⟨(R u74 Z470 74),Z4111,(R u74 Z470 74),(R u74 Z470 74)⟩,(R u128 (R u94 Z1636 94) 128),Z2649,Z3663⟩,⟨Z777,(R u37 (R Z1888 u5 5) 37),Z2799,Z3861⟩,⟨Z1028,(R (R Z2191 u44 44) u59 59),(R (R (R Z3184 u30 30) u58 58) u64 64),Z3949⟩⟩,⟨⟨⟨Z160,Z4060,Z160,Z160⟩,(R u94 (R u90 Z1531 90) 94),Z2420,Z3500⟩,⟨⟨Z499,Z4127,Z499,Z499⟩,Z1728,Z2680,Z3716⟩,⟨Z865,(R u101 Z1932 101),(R u128 Z2894 128),Z3883⟩,⟨(R Z1102 u30 30),Z2256,(R u128 Z3293 128),(R Z3966 u14 14)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4076,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1554,Z2511,Z3572⟩,⟨⟨Z546,(R Z4143 u56 56),Z546,Z546⟩,Z1763,(R u37 Z2706 37),Z3758⟩,⟨Z943,(R Z2034 u56 56),Z3052,Z3914⟩,⟨(R u71 Z1172 71),Z2275,(R u128 Z3309 128),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4013 u56 56),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1232,Z2340,Z3372⟩,⟨⟨Z360,Z4098,Z360,Z360⟩,Z1591,Z2613,Z3635⟩,⟨⟨(R u7 Z723 7),(R Z4164 u56 56),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1853,Z2784,Z3821⟩,⟨(R Z992 u28 28),(R (R Z2138 u44 44) u58 58),(R u121 Z3137 121),Z3936⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4047,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2386,Z3437⟩,⟨⟨(R u74 Z479 74),Z4115,(R u74 Z479 74),(R u74 Z479 74)⟩,(R u37 (R u1 Z1672 1) 37),Z2656,Z3670⟩,⟨Z788,(R u101 Z1892 101),Z2821,Z3866⟩,⟨(R Z1049 u5 5),Z2205,Z3225,Z3953⟩⟩,⟨⟨⟨Z164,Z4064,Z164,Z164⟩,(R u94 Z1535 94),Z2439,Z3508⟩,⟨⟨Z512,Z4131,Z512,Z512⟩,Z1735,Z2684,Z3722⟩,⟨Z877,(R u37 (R u7 Z1962 7) 37),Z2908,Z3895⟩,⟨(R u7 Z1135 7),Z2260,(R u128 Z3297 128),(R Z3970 u14 14)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4080,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1558,(R u121 Z2525 121),Z3578⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4147,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1788,(R u37 Z2716 37),Z3762⟩,⟨Z950,Z2058,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z3920⟩,⟨Z1183,(R u37 Z2284 37),(R u128 Z3313 128),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4034,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 Z1253 57),(R Z2351 u14 14),Z3385⟩,⟨⟨Z386,Z4102,Z386,Z386⟩,Z1603,(R Z2619 u59 59),Z3651⟩,⟨(R u71 Z749 71),Z1868,Z2791,Z3830⟩,⟨Z1006,(R (R (R Z2143 u10 10) u44 44) u58 58),(R u121 Z3144 121),Z3940⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4052,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1447,Z2394,Z3446⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4119,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,(R u101 (R u65 Z1698 65) 101),Z2663,Z3701⟩,⟨Z801,(R u101 Z1899 101),Z2833,Z3875⟩,⟨Z1076,(R Z2221 u123 123),(R (R Z3233 u59 59) u64 64),Z3957⟩⟩,⟨⟨⟨Z183,Z4068,Z183,Z183⟩,(R u94 (R u90 Z1539 90) 94),(R (R Z2460 u44 44) u64 64),Z3519⟩,⟨⟨Z523,Z4135,Z523,Z523⟩,Z1751,Z2688,Z3745⟩,⟨Z917,(R u101 (R u71 Z1988 71) 101),(R u57 Z2926 57),Z3901⟩,⟨(R u7 Z1145 7),Z2265,(R u128 Z3301 128),(R Z3974 u14 14)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4086,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1563,(R Z2563 u58 58),Z3593⟩,⟨⟨Z581,Z4151,Z581,Z581⟩,Z1814,Z2753,Z3776⟩,⟨Z961,(R u57 Z2074 57),Z3105,Z3924⟩,⟨Z1194,(R u37 Z2291 37),Z3319,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4038,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1355,Z2361,Z3397⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4107,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z2644 u123 123),Z3656⟩,⟨Z765,(R u37 Z1875 37),Z2795,Z3854⟩,⟨(R (R Z1020 u82 82) u92 92),(R u74 Z2161 74),Z3166,Z3945⟩⟩,⟨⟨⟨Z155,Z4056,Z155,Z155⟩,(R Z1472 u30 30),Z2408,Z3472⟩,⟨⟨Z493,Z4123,Z493,Z493⟩,Z1723,Z2676,Z3710⟩,⟨(R u1 Z814 1),(R u37 Z1910 37),Z2856,Z3879⟩,⟨Z1089,Z2252,(R u128 Z3246 128),(R Z3961 u14 14)⟩⟩,⟨⟨⟨Z187,Z4072,Z187,Z187⟩,(R u94 (R u90 Z1545 90) 94),(R u57 Z2493 57),Z3536⟩,⟨⟨Z535,Z4139,Z535,Z535⟩,Z1755,Z2692,Z3753⟩,⟨Z924,Z2011,(R u121 Z2939 121),Z3908⟩,⟨Z1151,Z2269,(R u128 Z3305 128),(R Z3978 u14 14)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4090,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1568,(R Z2588 u122 122),Z3613⟩,⟨⟨Z635,Z4155,Z635,Z635⟩,Z1822,Z2770,Z3787⟩,⟨Z970,Z2086,(R u57 Z3112 57),Z3928⟩,⟨(R Z1206 u56 56),(R u101 Z2316 101),Z3327,Z3997⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478461 ok2478461)
