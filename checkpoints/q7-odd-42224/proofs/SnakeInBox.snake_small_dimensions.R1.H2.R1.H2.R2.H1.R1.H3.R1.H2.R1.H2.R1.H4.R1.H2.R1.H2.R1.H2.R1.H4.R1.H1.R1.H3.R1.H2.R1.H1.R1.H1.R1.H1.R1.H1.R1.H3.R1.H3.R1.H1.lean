import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 704519) (lf 286739) (lf 286739)) (lf 10994736881380318601250) (lf 121510599237829) (lf 2039929)) (node (node (lf 5436088337) (lf 131952938975276) (lf 5436088337) (lf 5436088337)) (lf 106114751733905) (lf 1135028616763703500) (lf 3326221)) (node (node (lf 972865490711117960) (lf 704579) (lf 972865490711117960) (lf 972865490711117960)) (lf 8523358239) (lf 66527500754985) (lf 3326271)) (node (node (lf 1400995) (lf 138554572243056) (lf 1400995) (lf 1400995)) (lf 745539) (lf 1957999) (lf 3441003))) (node (node (node (lf 188423) (lf 92369177608216) (lf 188423) (lf 188423)) (lf 130303739125925) (lf 123709622493337) (lf 8523833451)) (node (node (lf 5704425491) (lf 131953475846196) (lf 5704425491) (lf 5704425491)) (lf 169328347856932) (lf 1008928926708908190) (lf 3424537)) (node (node (lf 1279072873453092876) (lf 138551887888456) (lf 1279072873453092876) (lf 1279072873453092876)) (lf 12953551024) (lf 136905372803301) (lf 3424585)) (node (lf 99517413531813) (lf 6241755149) (lf 140203907735727) (lf 3391859))) (node (node (node (lf 79791760533807327459983364) (lf 138548666662936) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 16040452263) (lf 6376087579) (lf 16980345020)) (node (node (lf 14228553877) (lf 136351656640566) (lf 14228553877) (lf 14228553877)) (lf 1499286) (lf 8302034753247350751392) (lf 3211559)) (node (node (lf 2214846489) (lf 17047347326) (lf 2214846489) (lf 2214846489)) (lf 125908377247941) (lf 13355992209000642732074) (lf 3490133)) (node (lf 100616656707747) (lf 1958095) (lf 13577312605488510992464) (lf 3441021))) (node (node (node (lf 1187975) (lf 131952670539816) (lf 1187975) (lf 1187975)) (lf 62126769446929) (lf 6510321749) (lf 3195139)) (node (node (lf 1253401) (lf 139650460008506) (lf 1253401) (lf 1253401)) (lf 139100906021045) (lf 1892455) (lf 3309873)) (node (node (lf 123708011454623) (lf 15302656096) (lf 123708011454623) (lf 123708011454623)) (lf 44535120437257) (lf 132507057873125) (lf 3375457)) (node (lf 10920940892388331929636) (lf 132505178546321) (lf 974931) (lf 12080021511)))) (node (node (node (node (lf 872488965) (lf 1867783) (lf 872488965) (lf 872488965)) (lf 1053937981860438178) (lf 990910679573102740) (lf 206716307161192)) (node (node (lf 14026940553) (lf 100067638165556) (lf 14026940553) (lf 14026940553)) (lf 8855234388183685070992) (lf 69825498701911) (lf 3260687)) (node (node (lf 6107389979) (lf 16107044931) (lf 6107389979) (lf 6107389979)) (lf 8523309103) (lf 62129453998121) (lf 3440961)) (node (node (lf 29140078338083) (lf 139654889193596) (lf 29140078338083) (lf 29140078338083)) (lf 1925325) (lf 69826572574823) (lf 3244399))) (node (node (node (lf 1237127) (lf 102264782405656) (lf 1237127) (lf 1237127)) (lf 8707655931444491223180) (lf 136904298930377) (lf 8255135803)) (node (node (lf 5704458261) (lf 102266795671606) (lf 5704458261) (lf 5704458261)) (lf 169328347742228) (lf 53332555735073) (lf 3195163)) (node (node (lf 2080595991) (lf 704591) (lf 2080595991) (lf 2080595991)) (lf 106115489988768) (lf 136904835899561) (lf 3162443)) (node (lf 810742502202319010) (lf 14832771277) (lf 8855513644349823500462) (lf 3375481))) (node (node (node (lf 110512261243017) (lf 100066832859176) (lf 110512261243017) (lf 110512261243017)) (lf 35737416622121) (lf 14832853147) (lf 2089087)) (node (node (lf 47830433718291) (lf 12482797626) (lf 47830433718291) (lf 47830433718291)) (lf 1531963) (lf 1013430876934635680) (lf 3408169)) (node (node (lf 2214797329) (lf 126458065109076) (lf 2214797329) (lf 2214797329)) (lf 56630687899719) (lf 1958123) (lf 3424599)) (node (lf 100617059360931) (lf 62128917192781) (lf 13577312604388730732592) (lf 3359103))) (node (node (node (lf 1433735) (lf 98967589650476) (lf 1433735) (lf 1433735)) (lf 97318524526761) (lf 68725718556749) (lf 3326211)) (node (node (lf 1261025489527685128) (lf 13893107776) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 139101174472877) (lf 13208400242012188368934) (lf 3424565)) (node (node (lf 123708011454609) (lf 138553498501216) (lf 123708011454609) (lf 123708011454609)) (lf 12101532530700077023240) (lf 139104127639725) (lf 3490145)) (node (lf 128104984289447) (lf 8855446076609906966672) (lf 679987) (lf 12482723847)))) (node (node (node (node (lf 1409392645) (lf 16107044871) (lf 1409392645) (lf 1409392645)) (lf 59926403964965) (lf 990910679573102740) (lf 2040024)) (node (node (lf 1812127763) (lf 109963242962996) (lf 1812127763) (lf 1812127763)) (lf 3557187619) (lf 52232909938719) (lf 3522835)) (node (node (lf 2214813717) (lf 13422420040) (lf 2214813717) (lf 2214813717)) (lf 11732417493144888000542) (lf 136904835916005) (lf 3547567)) (node (lf 29140078338053) (lf 5436448837) (lf 69826438291503) (lf 3375473))) (node (node (node (lf 22541666164741) (lf 10201194520) (lf 22541666164741) (lf 22541666164741)) (lf 385067) (lf 1117015867454554312) (lf 208915598884972)) (node (node (lf 3556941829) (lf 12214460470) (lf 3556941829) (lf 3556941829)) (lf 12148048020) (lf 1585320401457250336) (lf 3391773)) (node (node (lf 778271) (lf 15435874383) (lf 778271) (lf 778271)) (lf 1613893) (lf 132506789159081) (lf 3293515)) (node (lf 30239321546787) (lf 15906611405) (lf 62129856946281) (lf 3473785))) (node (node (node (lf 3020038157) (lf 109962437656616) (lf 3020038157) (lf 3020038157)) (lf 26941055115281) (lf 53332555817045) (lf 14093884496544902529118)) (node (node (lf 47832446984211) (lf 116560715481146) (lf 47832446984211) (lf 47832446984211)) (lf 11585104749883086422042) (lf 1925351) (lf 3195179)) (node (node (lf 6509830161) (lf 139652204838996) (lf 6509830161) (lf 6509830161)) (lf 1035941177416278150) (lf 68727060930667) (lf 3359067)) (node (lf 8486322024707295297670) (lf 62127843385361) (lf 132506789224625) (lf 3506559))) (node (node (node (lf 1140957193) (lf 11543273516) (lf 1140957193) (lf 1140957193)) (lf 132503030849705) (lf 123709890978005) (lf 3482023)) (node (node (lf 119307817394327) (lf 15302393920) (lf 119307817394327) (lf 119307817394327)) (lf 4362559543) (lf 16040927463) (lf 3359031)) (node (node (lf 2885984291) (lf 16644866168) (lf 2885984291) (lf 2885984291)) (lf 7969930299079227113608) (lf 139104396091597) (lf 3408231)) (node (lf 1044928033423917192) (lf 6107619411) (lf 8121147479) (lf 548871)))) (node (node (node (node (lf 4630683653) (lf 16912449543) (lf 4630683653) (lf 4630683653)) (lf 11068532859376786292772) (lf 12618104419007622332438) (lf 8523849851)) (node (node (lf 1677893651) (lf 12080300084) (lf 1677893651) (lf 1677893651)) (lf 3691405331) (lf 105785658223678075989245982) (lf 3277079)) (node (node (lf 6241296397) (lf 15302459464) (lf 6241296397) (lf 6241296397)) (lf 4362477601) (lf 132506789404841) (lf 3211591)) (node (lf 99517145063587) (lf 6241755205) (lf 132507192090855) (lf 3482023))) (node (node (node (lf 40133852274697) (lf 15302066200) (lf 40133852274697) (lf 40133852274697)) (lf 11879702699) (lf 1794139) (lf 208915598770268)) (node (node (lf 83418980840614172431630340) (lf 123157516910646) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 3691307031) (lf 123710025212065) (lf 3359011)) (node (node (lf 10671579287) (lf 16644694136) (lf 10671579287) (lf 10671579287)) (lf 11953868503918561476612) (lf 9150666052578913616040) (lf 3244369)) (node (lf 56628540153895) (lf 909391) (lf 62129856716849) (lf 3219847))) (node (node (node (lf 9887797121270329483268) (lf 11274993704) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 62125695672337) (lf 6241869909) (lf 17114710238)) (node (node (lf 84023517546408279781031942) (lf 126456320278586) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 106115557187765) (lf 15906709733) (lf 3457325)) (node (node (lf 53330676293657) (lf 16107044950) (lf 53330676293657) (lf 53330676293657)) (lf 40136939708425) (lf 68727060930605) (lf 3244383)) (node (lf 26940786647049) (lf 123709085556937) (lf 1085498367919390896) (lf 11274616839))) (node (node (node (lf 2214731785) (lf 11543429164) (lf 2214731785) (lf 2214731785)) (lf 132503030833321) (lf 139103322218709) (lf 3211529)) (node (node (lf 7969714099905612644488) (lf 138551351017536) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4362526767) (lf 66528037642343) (lf 3522871)) (node (node (lf 11476967587) (lf 136354877866086) (lf 11476967587) (lf 11476967587)) (lf 8560262142083443753096) (lf 139104127590573) (lf 3539303)) (node (lf 32438747504683) (lf 1531274456545771540) (lf 8523800631) (lf 1105999))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1106006) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 102816082665643) (lf 121510599237781) (lf 206716307161192)) (node (node (lf 5436219409) (lf 136350985551916) (lf 5436219409) (lf 5436219409)) (lf 132504104607913) (lf 1826911) (lf 3162383)) (node (node (lf 1269787) (lf 15033172035) (lf 1269787) (lf 1269787)) (lf 3959873583) (lf 57731273269289) (lf 3350935)) (node (node (lf 1351717) (lf 139654083887216) (lf 1351717) (lf 1351717)) (lf 876611) (lf 62129856929895) (lf 3457387))) (node (node (node (lf 319495) (lf 94568200896536) (lf 319495) (lf 319495)) (lf 130304812916909) (lf 136903762026697) (lf 8523833435)) (node (node (lf 46732801122323) (lf 136351522422836) (lf 46732801122323) (lf 46732801122323)) (lf 169328347856916) (lf 1144036915530023070) (lf 3473689)) (node (node (lf 1279072873855746060) (lf 139651399532616) (lf 1279072873855746060) (lf 1279072873855746060)) (lf 12953551008) (lf 132506789388489) (lf 3457353)) (node (lf 125905692598437) (lf 7315496973) (lf 140203773485287) (lf 3473779))) (node (node (node (lf 79791760605864921497911300) (lf 139648178307096) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1450033) (lf 6107586587) (lf 139104060407996)) (node (node (lf 1237015) (lf 138550679928886) (lf 1237015) (lf 1237015)) (lf 12282282134) (lf 1013431976714764448) (lf 3227943)) (node (node (lf 4362346527) (lf 14227783764) (lf 4362346527) (lf 4362346527)) (lf 125358017413317) (lf 16040960235) (lf 3539285)) (node (lf 100617059377319) (lf 1712209) (lf 13577312605488510992432) (lf 3473789))) (node (node (node (lf 1302673) (lf 136350717116456) (lf 1302673) (lf 1302673)) (lf 91880723694654925561987088) (lf 68725987057741) (lf 3227907)) (node (node (lf 10330320810210796666888) (lf 12885450816) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 139100906021037) (lf 57731273252903) (lf 3326257)) (node (node (lf 106113677861009) (lf 126458870415456) (lf 106113677861009) (lf 106113677861009)) (lf 57729796874249) (lf 139104396091627) (lf 3408225)) (node (lf 10920940888539839889416) (lf 132506252353681) (lf 974899) (lf 12080701492)))) (node (node (node (node (lf 1409359877) (lf 1867911) (lf 1409359877) (lf 1409359877)) (lf 1417261) (lf 120960776315028) (lf 25233924200)) (node (node (lf 11879587985) (lf 102266661453876) (lf 11879587985) (lf 11879587985)) (lf 8855301943827497320592) (lf 53332690001951) (lf 3293455)) (node (node (lf 10404369013426501148690) (lf 16643981379) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 8523309087) (lf 66527500509225) (lf 3473729)) (node (lf 29140078370853) (lf 1925339) (lf 62129856897071) (lf 3285391))) (node (node (node (lf 1368199) (lf 105563317338136) (lf 1368199) (lf 1368199)) (lf 3288719399) (lf 123709622395033) (lf 2072701)) (node (node (lf 29138736029701) (lf 105565330604086) (lf 29138736029701) (lf 29138736029701)) (lf 103366241058964) (lf 1585320401457348688) (lf 3244315)) (node (node (lf 253979) (lf 15033172047) (lf 253979) (lf 253979)) (lf 565315) (lf 128108474212521) (lf 3195211)) (node (lf 1026915284316102818) (lf 15906513101) (lf 9372026984762365821102) (lf 3408249))) (node (node (node (lf 756688309946753158) (lf 102265856147496) (lf 756688309946753158) (lf 756688309946753158)) (lf 62125695688745) (lf 14967070875) (lf 8523833455)) (node (node (lf 30238650343447) (lf 109963645616186) (lf 30238650343447) (lf 30238650343447)) (lf 3959840795) (lf 1892581) (lf 3424553)) (node (node (lf 4362346521) (lf 131955623329876) (lf 4362346521) (lf 4362346521)) (lf 98530627489893313900199942) (lf 16040943787) (lf 3473751)) (node (lf 127005875298467) (lf 53331750395921) (lf 132507192107241) (lf 3383707))) (node (node (node (lf 1433759) (lf 100067101294636) (lf 1433759) (lf 1433759)) (lf 106114751783085) (lf 6241820749) (lf 3350935)) (node (node (lf 1261025489527668744) (lf 116561118134336) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 139100905971885) (lf 13208400238713586106406) (lf 3473717)) (node (node (lf 1008911880453079184) (lf 139653010145376) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 12101532530700077006856) (lf 139104396091621) (lf 3514795)) (node (lf 792726454291169416) (lf 5839167571) (lf 1666398940255895602) (lf 12483354682)))) (node (node (node (node (lf 2483134469) (lf 16107233392) (lf 2483134469) (lf 2483134469)) (lf 26941055082509) (lf 47834326425623) (lf 16712007896)) (node (node (lf 3422740499) (lf 12080242740) (lf 3422740499) (lf 3422740499)) (lf 3557187603) (lf 69825364418591) (lf 3195157)) (node (node (lf 2214764557) (lf 116561655005256) (lf 2214764557) (lf 2214764557)) (lf 11732696719620588290078) (lf 128108608659625) (lf 3178821)) (node (lf 10773096719422698307588) (lf 6241787981) (lf 110620845065368920025317422) (lf 3408241))) (node (node (node (lf 40133852209157) (lf 116558433779736) (lf 40133852209157) (lf 40133852209157)) (lf 385063) (lf 1008925627771322520) (lf 208915598884956)) (node (node (lf 5704425477) (lf 13893025846) (lf 5704425477) (lf 5704425477)) (lf 103366241058964) (lf 1585320401323032608) (lf 3440925)) (node (node (lf 10805829787) (lf 16107044943) (lf 10805829787) (lf 10805829787)) (lf 46734412161093) (lf 136904835670185) (lf 3342667)) (node (lf 56627600613411) (lf 663631) (lf 62129856946257) (lf 3506553))) (node (node (node (lf 5167521805) (lf 11274936360) (lf 5167521805) (lf 5167521805)) (lf 62125695672361) (lf 68725987057755) (lf 17114710238)) (node (node (lf 47832447049751) (lf 12482953274) (lf 47832447049751) (lf 47832447049751)) (lf 12617998506) (lf 1892515) (lf 3309867)) (node (node (lf 6510092321) (lf 15033172054) (lf 6510092321) (lf 6510092321)) (lf 126457663250566) (lf 62129722712109) (lf 3440987)) (node (lf 1384489) (lf 62128917192721) (lf 1085498367919587536) (lf 3539327))) (node (node (node (lf 2214731789) (lf 109962706092076) (lf 2214731789) (lf 2214731789)) (lf 132504104607919) (lf 139103322218715) (lf 3514795)) (node (node (lf 119307280507017) (lf 126456722931776) (lf 119307280507017) (lf 119307280507017)) (lf 4362559535) (lf 131407277777063) (lf 3408183)) (node (node (lf 2886000675) (lf 16913301628) (lf 2886000675) (lf 2886000675)) (lf 8560226109437932765320) (lf 139104396091565) (lf 3424615)) (node (lf 1044931881915957384) (lf 5839151123) (lf 8121147447) (lf 1105987)))) (node (node (node (node (lf 4630814725) (lf 16912539772) (lf 4630814725) (lf 4630814725)) (lf 11068532859376786292748) (lf 12618104422856248573974) (lf 8389615723)) (node (node (lf 29138736029715) (lf 123157382692916) (lf 29138736029715) (lf 29138736029715)) (lf 3959840803) (lf 140202833862875) (lf 3326231)) (node (node (lf 1279039888104259596) (lf 126457259802696) (lf 1279039888104259596) (lf 1279039888104259596)) (lf 175926222913568) (lf 136904835915977) (lf 3227975)) (node (lf 125905424130211) (lf 7315497029) (lf 140203907735787) (lf 3506545))) (node (node (node (lf 40134926016521) (lf 126454038577176) (lf 40134926016521) (lf 40134926016521)) (lf 16040468655) (lf 6376104027) (lf 139104127525053)) (node (node (lf 117110136316053) (lf 15302311990) (lf 117110136316053) (lf 117110136316053)) (lf 11437512780695877238806) (lf 123710025179297) (lf 3457315)) (node (node (lf 14966579355) (lf 16912449615) (lf 14966579355) (lf 14966579355)) (lf 117111747322053) (lf 1925227) (lf 3375445)) (node (lf 56628540137507) (lf 1712335) (lf 62129722695729) (lf 3375485))) (node (node (node (lf 13691388045) (lf 123156577386536) (lf 13691388045) (lf 13691388045)) (lf 35737416572945) (lf 8389369947) (lf 17114710238)) (node (node (lf 100615985504407) (lf 131953878499386) (lf 100615985504407) (lf 100615985504407)) (lf 106115557187757) (lf 15638241477) (lf 3522861)) (node (node (lf 53330676293649) (lf 16643981398) (lf 53330676293649) (lf 53330676293649)) (lf 57729796874311) (lf 62129722466349) (lf 3277151)) (node (lf 57727649128485) (lf 132506252353741) (lf 1085498367650955440) (lf 11275395112))) (node (node (node (lf 3288473609) (lf 123156845821996) (lf 3288473609) (lf 3288473609)) (lf 106114751766673) (lf 139103322218701) (lf 3227913)) (node (node (lf 972865490711134356) (lf 139650862661696) (lf 972865490711134356) (lf 972865490711134356)) (lf 4362526751) (lf 62129454243913) (lf 3359035)) (node (node (lf 1351843) (lf 138553901154406) (lf 1351843) (lf 1351843)) (lf 630851) (lf 139104127393965) (lf 3211625)) (node (lf 32438613270563) (lf 1531270608053633044) (lf 7986798679) (lf 1695879))))) (node (node (node (node (node (lf 1335431) (lf 15033171975) (lf 1335431) (lf 1335431)) (lf 102815948431523) (lf 121510330671253) (lf 206716307161192)) (node (node (lf 10805715081) (lf 138550008840236) (lf 10805715081) (lf 10805715081)) (lf 132503030800529) (lf 53332690034775) (lf 3211535)) (node (node (lf 3959676955) (lf 1867843) (lf 3959676955) (lf 3959676955)) (lf 3959873567) (lf 66528037642313) (lf 3375425)) (node (node (lf 24741763391523) (lf 138555109113976) (lf 24741763391523) (lf 24741763391523)) (lf 12175328519692063703106) (lf 69826572574827) (lf 3309933))) (node (node (node (lf 581639) (lf 98966247473176) (lf 581639) (lf 581639)) (lf 130304812884133) (lf 119311307448473) (lf 8523833403)) (node (node (lf 1677893637) (lf 138550545711156) (lf 1677893637) (lf 1677893637)) (lf 1387137825643986964) (lf 1843297) (lf 3490073)) (node (node (lf 2214846487) (lf 14227767375) (lf 2214846487) (lf 2214846487)) (lf 106115489988768) (lf 132506789388457) (lf 3490121)) (node (lf 125906229469349) (lf 100344827939109294114897932) (lf 140203773485231) (lf 3506547))) (node (node (node (lf 92919001391241) (lf 94569274638376) (lf 92919001391241) (lf 92919001391241)) (lf 26941189365801) (lf 104576584825608357357961242) (lf 139104060407996)) (node (node (lf 17044108140563) (lf 139650191573046) (lf 17044108140563) (lf 17044108140563)) (lf 12282282134) (lf 1013431976714698912) (lf 3309863)) (node (node (lf 6509830175) (lf 123159530176596) (lf 6509830175) (lf 6509830175)) (lf 125358554316997) (lf 1941739) (lf 3359063)) (node (lf 127005338443943) (lf 53331750395977) (lf 13577312605488510795824) (lf 3506557))) (node (node (node (lf 1433745) (lf 138549740404776) (lf 1433745) (lf 1433745)) (lf 91882494582086001678942224) (lf 6510321741) (lf 3252619)) (node (node (lf 1261025489527685140) (lf 109964048269376) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 106115557138605) (lf 61029808136231) (lf 3375413)) (node (node (lf 123705863905425) (lf 131956428636256) (lf 123705863905425) (lf 123705863905425)) (lf 12101532530700077023300) (lf 132507057873069) (lf 3440993)) (node (lf 10920940892388331929608) (lf 8265082710607389065360) (lf 1007699) (lf 12214255623)))) (node (node (node (node (lf 2483101701) (lf 15435874311) (lf 2483101701) (lf 2483101701)) (lf 26941055131661) (lf 118761551593620) (lf 16712007896)) (node (node (lf 1543675923) (lf 105565196386356) (lf 1543675923) (lf 1543675923)) (lf 3691421747) (lf 69825498701855) (lf 3326223)) (node (node (lf 12483543195) (lf 16912449603) (lf 12483543195) (lf 12483543195)) (lf 8523276335) (lf 13282160193960348811304) (lf 3506497)) (node (lf 24741763391493) (lf 128657491869900) (lf 69826572574767) (lf 3309935))) (node (node (node (lf 1630343) (lf 10201096216) (lf 1630343) (lf 1630343)) (lf 401455) (lf 136904298930329) (lf 68727732019293)) (node (node (lf 46730922074117) (lf 12214362166) (lf 46730922074117) (lf 46730922074117)) (lf 12617949348) (lf 12986944728738600452128) (lf 3277083)) (node (node (lf 253975) (lf 1867855) (lf 253975) (lf 253975)) (lf 581699) (lf 136905372803273) (lf 3244363)) (node (lf 1026919682631049378) (lf 14832738501) (lf 9372022478413690945710) (lf 3424633))) (node (node (node (lf 900803498022609030) (lf 105564391079976) (lf 900803498022609030) (lf 900803498022609030)) (lf 62126769446959) (lf 122060556427418) (lf 8523800671)) (node (node (lf 47830836387863) (lf 12482895930) (lf 47830836387863) (lf 47830836387863)) (lf 3959775259) (lf 1925349) (lf 3457321)) (node (node (lf 6509830169) (lf 136353669906516) (lf 6509830169) (lf 6509830169)) (lf 98531217785703672605851654) (lf 1925291) (lf 3490135)) (node (lf 127005875364007) (lf 62128917192777) (lf 132507192107185) (lf 3408255))) (node (node (node (lf 927837191354318982) (lf 102266124582956) (lf 927837191354318982) (lf 927837191354318982)) (lf 132503030849709) (lf 8389369941) (lf 3416479)) (node (node (lf 88520954929301) (lf 12885606464) (lf 88520954929301) (lf 88520954929301)) (lf 864795044787683500) (lf 108203214782563847118569510) (lf 3506485)) (node (node (lf 1335331) (lf 15436906598) (lf 1335331) (lf 1335331)) (lf 128107132035269) (lf 132507057823949) (lf 3539297)) (node (lf 1044931881915957412) (lf 6107603027) (lf 8523817079) (lf 12885426183)))) (node (node (node (node (lf 4630618117) (lf 16643981319) (lf 4630618117) (lf 4630618117)) (lf 59926672416805) (lf 12618104422856248672326) (lf 16712007896)) (node (node (lf 82814444134824463330082835) (lf 13893009460) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3959873587) (lf 105784551419033653416149022) (lf 3211543)) (node (node (lf 6241394709) (lf 13422477384) (lf 6241394709) (lf 6241394709)) (lf 11732696716321784971294) (lf 136905372803303) (lf 3195205)) (node (lf 10773132750418740527108) (lf 7315529805) (lf 110621361578709332567638062) (lf 3441009))) (node (node (node (lf 40134925950981) (lf 10201251864) (lf 40134925950981) (lf 40134925950981)) (lf 7449468967) (lf 1117015867454554264) (lf 1711436586065690716)) (node (node (lf 5704687637) (lf 116560447045686) (lf 5704687637) (lf 5704687637)) (lf 1499191) (lf 123710025212121) (lf 3490077)) (node (node (lf 10805829783) (lf 16107823216) (lf 10805829783) (lf 10805829783)) (lf 46734143692805) (lf 8855486620552901755048) (lf 3440973)) (node (lf 30239724216359) (lf 647239) (lf 62129856946225) (lf 3539321))) (node (node (node (lf 3020005381) (lf 13892911144) (lf 3020005381) (lf 3020005381)) (lf 35737416605713) (lf 6510321755) (lf 2089198)) (node (node (lf 84022336846697872777953286) (lf 123157785346106) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12617998490) (lf 1925283) (lf 3391789)) (node (node (lf 35736342700049) (lf 1867862) (lf 35736342700049) (lf 35736342700049)) (lf 1646665) (lf 68726792478765) (lf 3162463)) (node (lf 26940786663461) (lf 101553310987325458780586000) (lf 1085498367919587504) (lf 10200743943))) (node (node (node (lf 3288473613) (lf 11543371820) (lf 3288473613) (lf 3288473613)) (lf 106114751766697) (lf 139103053766869) (lf 3547567)) (node (node (lf 119307817394325) (lf 131954281152576) (lf 119307817394325) (lf 119307817394325)) (lf 4362559519) (lf 1071984270166769830) (lf 3424567)) (node (node (lf 10699336765825203077155) (lf 17047519358) (lf 10699336765825203077155) (lf 10699336765825203077155)) (lf 8560262138234951729288) (lf 132507057627309) (lf 3457383)) (node (lf 1044931881915941000) (lf 1744981) (lf 8523800679) (lf 13422362631)))) (node (node (node (node (lf 1105927) (lf 17046683655) (lf 1105927) (lf 1105927)) (lf 11068532857727317475340) (lf 123709622493385) (lf 8389615707)) (node (node (lf 46730922074131) (lf 15302295604) (lf 46730922074131) (lf 46730922074131)) (lf 3959840787) (lf 123710025195679) (lf 3375385)) (node (node (lf 1279072873855795220) (lf 131954818023496) (lf 1279072873855795220) (lf 1279072873855795220)) (lf 106115557105825) (lf 136904835915945) (lf 3342663)) (node (lf 99517413499043) (lf 5167947789) (lf 140203907735783) (lf 3539313))) (node (node (node (lf 40134926082057) (lf 131951596797976) (lf 40134926082057) (lf 40134926082057)) (lf 11745452199) (lf 6241869851) (lf 16980476124)) (node (node (lf 12080840853) (lf 126456051843126) (lf 12080840853) (lf 12080840853)) (lf 12282282134) (lf 123709890896033) (lf 3178789)) (node (node (lf 14966579351) (lf 16913129596) (lf 14966579351) (lf 14966579351)) (lf 125907840344261) (lf 7449976939) (lf 3391829)) (node (lf 88858040197222780681601030) (lf 1695943) (lf 62129722499121) (lf 3391869))) (node (node (node (lf 385041) (lf 15302197288) (lf 385041) (lf 385041)) (lf 62126769446953) (lf 53332555767885) (lf 3162371)) (node (node (lf 86871620378758) (lf 136351925076026) (lf 86871620378758) (lf 86871620378758)) (lf 139101174472891) (lf 130307766132901) (lf 3178801)) (node (node (lf 106113677910169) (lf 16912449622) (lf 106113677910169) (lf 106113677910169)) (lf 44535120453641) (lf 68726792233005) (lf 3318163)) (node (lf 57727649128457) (lf 132506252353737) (lf 1085497268139327664) (lf 11543085063))) (node (node (node (lf 5435957257) (lf 15302230060) (lf 5435957257) (lf 5435957257)) (lf 132504104607917) (lf 139103053717709) (lf 3178765)) (node (node (lf 972861642219094152) (lf 13422362691) (lf 972861642219094152) (lf 972861642219094152)) (lf 8523358263) (lf 62129454243881) (lf 3244351)) (node (node (lf 11476983971) (lf 139653412798566) (lf 11476983971) (lf 11476983971)) (lf 745549) (lf 8855504637150434525356) (lf 3359083)) (node (lf 58827831877675) (lf 12544200348022960848916) (lf 7986798647) (lf 14227767303))))) (node (node (node (node (node (lf 1327238) (lf 15033491552) (lf 1327238) (lf 1327238)) (lf 129205167038635) (lf 120960776315076) (lf 25233924214)) (node (node (lf 11879456905) (lf 139649520484396) (lf 11879456905) (lf 11879456905)) (lf 132504104607889) (lf 69825498701915) (lf 3244303)) (node (node (lf 3959644179) (lf 15435874371) (lf 3959644179) (lf 3959644179)) (lf 8523309111) (lf 66528037642281) (lf 3408193)) (node (node (lf 29139809902627) (lf 139654620758136) (lf 29139809902627) (lf 29139809902627)) (lf 1794253) (lf 62129856929839) (lf 3211631))) (node (node (node (lf 1122439) (lf 100065759117336) (lf 1122439) (lf 1122439)) (lf 8707709976289488486564) (lf 136903762026649) (lf 8255266875)) (node (node (lf 3556974613) (lf 139650057355316) (lf 3556974613) (lf 3556974613)) (lf 1387137825643986964) (lf 53332690051105) (lf 3522841)) (node (node (lf 270367) (lf 14228774996) (lf 270367) (lf 270367)) (lf 12953452704) (lf 136904835899593) (lf 3539273)) (node (lf 125906229502117) (lf 14027432133) (lf 140203773452463) (lf 3252619))) (node (node (node (lf 110511187435657) (lf 98967321215016) (lf 110511187435657) (lf 110511187435657)) (lf 35737416622125) (lf 14967087323) (lf 139104060407996)) (node (node (lf 30238247673875) (lf 105565599039546) (lf 30238247673875) (lf 30238247673875)) (lf 12282282134) (lf 1013431976446263456) (lf 3375401)) (node (node (lf 35736342749209) (lf 15302557780) (lf 35736342749209) (lf 35736342749209)) (lf 1630279) (lf 15906726059) (lf 3408215)) (node (lf 127005875314855) (lf 62127843418185) (lf 13577312605488242360368) (lf 3539325))) (node (node (node (lf 1302663) (lf 139649252048936) (lf 1302663) (lf 1302663)) (lf 91882494649641645491191824) (lf 8389402717) (lf 3285391)) (node (node (lf 1261021641035644936) (lf 12885549120) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 139101174472885) (lf 13208400242012188368966) (lf 3391797)) (node (node (lf 123708011454617) (lf 136354475212896) (lf 123708011454617) (lf 123708011454617)) (lf 12101532526851584983048) (lf 139104127639781) (lf 3473761)) (node (lf 10920940892388331913224) (lf 8855378520966094717072) (lf 1007667) (lf 12214919222)))) (node (node (node (node (lf 4630585349) (lf 15436144742) (lf 4630585349) (lf 4630585349)) (lf 59926672416811) (lf 120960574849172) (lf 2040040)) (node (node (lf 3422724115) (lf 12080144436) (lf 3422724115) (lf 3422724115)) (lf 3959857203) (lf 69825364451415) (lf 3490067)) (node (node (lf 14631026843) (lf 17046683715) (lf 14631026843) (lf 14631026843)) (lf 8523276319) (lf 132506789404901) (lf 3522881)) (node (lf 29139809902597) (lf 1679437) (lf 69826438324327) (lf 3342703))) (node (node (node (lf 1122313) (lf 109961363914776) (lf 1122313) (lf 1122313)) (lf 7449485359) (lf 136903761928345) (lf 1711436586065690716)) (node (node (lf 46732801155093) (lf 109963377180726) (lf 46732801155093) (lf 46732801155093)) (lf 12617949332) (lf 1585320401457348640) (lf 3375389)) (node (node (lf 6375596055) (lf 1867983) (lf 6375596055) (lf 6375596055)) (lf 680003) (lf 136905372803241) (lf 3260747)) (node (lf 1368103) (lf 15906480325) (lf 1974385) (lf 3449251))) (node (node (node (lf 900812294115631238) (lf 11274838056) (lf 900812294115631238) (lf 900812294115631238)) (lf 35737416605737) (lf 1810525) (lf 8523735135)) (node (node (lf 47832447000599) (lf 13893058618) (lf 47832447000599) (lf 47832447000599)) (lf 8254873627) (lf 1876131) (lf 3522857)) (node (node (lf 4362346513) (lf 138552693194836) (lf 4362346513) (lf 4362346513)) (lf 113263121064070) (lf 1941613) (lf 3539287)) (node (lf 8486285992611741450374) (lf 53331750363153) (lf 132507192074417) (lf 3441023))) (node (node (node (lf 1187857) (lf 105564659515436) (lf 1187857) (lf 1187857)) (lf 106114751783081) (lf 8389369933) (lf 3449251)) (node (node (lf 119307280507029) (lf 123158187999296) (lf 119307280507029) (lf 119307280507029)) (lf 1135012671898730668) (lf 13208400242012120989734) (lf 3522869)) (node (node (lf 2617548835) (lf 16107995248) (lf 2617548835) (lf 2617548835)) (lf 8560262142083443769540) (lf 132507057823917) (lf 3359079)) (node (lf 8560081976655523119240) (lf 5704933395) (lf 8121147495) (lf 12886007872)))) (node (node (node (node (lf 2483200005) (lf 16644104312) (lf 2483200005) (lf 2483200005)) (lf 59926672416781) (lf 12618104422856248672278) (lf 16712007896)) (node (node (lf 1220629) (lf 116560312827956) (lf 1220629) (lf 1220629)) (lf 3691405347) (lf 105785658228184424664121374) (lf 3227927)) (node (node (lf 6241394701) (lf 123158724870216) (lf 6241394701) (lf 6241394701)) (lf 1581121) (lf 132506789404873) (lf 3227973)) (node (lf 95119098552483) (lf 5436448781) (lf 110621361574202983892762670) (lf 3457393))) (node (node (node (lf 22541666230281) (lf 123155503644696) (lf 22541666230281) (lf 22541666230281)) (lf 909359) (lf 1117015867454455960) (lf 1711436586065690716)) (node (node (lf 46732801122309) (lf 12214517814) (lf 46732801122309) (lf 46732801122309)) (lf 3691405335) (lf 123710025212113) (lf 3522845)) (node (node (lf 14966595743) (lf 16643981391) (lf 14966595743) (lf 14966595743)) (lf 11953832472922519257092) (lf 9150634525732254580904) (lf 3178833)) (node (lf 56628003282983) (lf 778319) (lf 62129856913489) (lf 3187075))) (node (node (node (lf 5167751181) (lf 116559507521576) (lf 5167751181) (lf 5167751181)) (lf 62126769446957) (lf 68725718605909) (lf 2089182)) (node (node (lf 84023517438318590189256710) (lf 15302344762) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12550750362) (lf 128658297356450) (lf 3440941)) (node (node (lf 53328528744465) (lf 15435874390) (lf 53328528744465) (lf 53328528744465)) (lf 44535120453701) (lf 68727060930637) (lf 3211615)) (node (lf 22542605918217) (lf 101553901283135817486237712) (lf 8892402629997261095088) (lf 10201653272))) (node (node (node (lf 5435957261) (lf 116559775957036) (lf 5435957261) (lf 5435957261)) (lf 97318390276241) (lf 123709890928845) (lf 3178761)) (node (node (lf 720660063086346376) (lf 136352327729216) (lf 720660063086346376) (lf 720660063086346376)) (lf 8523358267) (lf 1908841) (lf 3473719)) (node (node (lf 11208532131) (lf 131956831289446) (lf 11208532131) (lf 11208532131)) (lf 8560262142083443769480) (lf 139104127590605) (lf 3506535)) (node (lf 1400875) (lf 1531274456545771588) (lf 8523800663) (lf 13422878792)))) (node (node (node (node (lf 73735) (lf 17046757502) (lf 73735) (lf 73735)) (lf 11068532859376786243596) (lf 136904298930389) (lf 8389615675)) (node (node (lf 3556941843) (lf 126455917625396) (lf 3556941843) (lf 3556941843)) (lf 1482805) (lf 140202833862815) (lf 3408153)) (node (node (lf 1279072873855795212) (lf 136352864600136) (lf 1279072873855795212) (lf 1279072873855795212)) (lf 106115489988768) (lf 128108608430249) (lf 3375433)) (node (lf 125906229436579) (lf 7315628109) (lf 132507192058031) (lf 3359091))) (node (node (node (lf 79790579942186610048679940) (lf 136349643374616) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 16040452267) (lf 8255168603) (lf 16980476092)) (node (node (lf 14228324501) (lf 131953610063926) (lf 14228324501) (lf 14228324501)) (lf 1499302) (lf 1013431976714764496) (lf 3326245)) (node (node (lf 1318945) (lf 17046683727) (lf 1318945) (lf 1318945)) (lf 125908377215173) (lf 7449960491) (lf 3424597)) (node (lf 88859811084653856798556166) (lf 1827023) (lf 62129454063665) (lf 3416479))) (node (node (node (lf 9961593105864873607174) (lf 126455112319016) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62125695639569) (lf 68725987057749) (lf 3187075)) (node (node (lf 100066162565254) (lf 138550948364346) (lf 100066162565254) (lf 100066162565254)) (lf 103916399665325) (lf 1062977070777794724) (lf 3244337)) (node (node (lf 123705863954585) (lf 17046683734) (lf 123705863954585) (lf 123705863954585)) (lf 57729796874309) (lf 13429734148749316948012) (lf 3342687)) (node (lf 10920688686960707141640) (lf 123709085524113) (lf 1007735) (lf 11543830572))) (node (node (node (lf 3288604689) (lf 126455380754476) (lf 3288604689) (lf 3288604689)) (lf 132503030833297) (lf 1008927827197329612) (lf 3195149)) (node (node (lf 972865490711134344) (lf 14227767363) (lf 972865490711134344) (lf 972865490711134344)) (lf 8523358255) (lf 66527500755017) (lf 3277119)) (node (node (lf 1368227) (lf 136355548954736) (lf 1368227) (lf 1368227)) (lf 876621) (lf 9298226494919463764140) (lf 3391851)) (node (lf 10994736874783114616866) (lf 1531274456545656852) (lf 7986667575) (lf 14228185172))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2de650480ea96ef02ec1574b75966618224d4c9a916712dce28d860c95a32b443664b71885e1842338c6710d992dbe02f87370f6e1a0a5b6c153159b2b343054b6b8be22da61f5860914d20fe2365c7af0d952d9e0d382b296cb030c16049cb93961b2a5b1c9cb0e412d861e684b28e5b1cb41c24b5f8d9a1e643514a07940e1cf25aec4a701c92d6e0ac80e496b3097418d4b57829a2d5601e80ea96a710b43084b518c1626a44e14b4f8bde25f25a6c0af07f52d2e2f78b4989fe18224e2c9c50c0d2d1e0e082be968b2714305472f831a079a333c3850cce1cba5a1c1af09d52d0601e860b01ce2cfe3d98b3d8ed61a9259dc9cb0d412ce614789ec93fb057c4fe4b378a2607b259ac02100460aea599c9a905412cc605782a88e8b1f2c3a24b2f8892043a596c16305020c9a595c05f062a1a243c586fe8117022c0364b298682101a593c59b164b158c2e94b238bda181a590c0db00d909c6138806c963f134c0034b1d850e09cc0364b1b8ac62c662b8838c962f17b43024729811608ec036465f8cbe1ca41c24b158c3218c2589c7af0f812c461f58416961f02bc15185e907f52b0e285860a8e7f1f04339c7af0e7d19be37486ed0cde19cc3e0874115852c3610282d29617163c3284b098bce18ca583c44f081d17062c485c0960b153c3224b038e560e12580c2df05a91ad633986b495ff0a3c1534afd860e23ea57dc40b112d19b633686e695ef2bdc08d49f393e60b4a57ccaf70551080e10182d295ef26c43594af58a5a1832208c33f08212bce33787ad15e119b633687ab15e317cc3034aef83e605dc0fa4aed88be12ca522ca450edd2bae3e08638844f08141134ae9940a0a9a0cdc19b03e12a162b98a8495cf2174265885e875b0eb41a24a67833a299a358c7bf0d61191e2b9864695cb279c41c4ae382fe001a570c54f089e18f256fc73d0cda1eac56ec5f10c0d2b6e13c81f4937318f426689b8875f0ebc1d6863c95b306845334ad78ad618f256ac59d0ca92b4e1548a2b94561b9a568c6710f612b3e4cf82b0959b1eb43378709063528ae3368a2a959717cc54bca9706352b26387831a958f11b4562c61f0c652b0e1fe85e50c652b060f9802b133e07d255fc6e7157b19b43d58606954f087c55386309577108c3094ab98fde274c4784ab78be60a344f482a4956b059c21680fe956707040034ab18056001a557c76b0f892ab60038aab83820b0a554c6710dd51ade33a86b6954f1f0c36cc7990db12a963ef89d310f92a8e137806c954322743f189d2835b07d40f9817703592a7e0cc82ac953b19b43b184b2953710bc54cc5330c252a5e384866f0f5a181a1d3c37706ea0e9c1a24a9589662a4e33787649523119c0914a8f8af22a12546c16701f12a2e1f583fa951310bc53a4a878ae618fa4f3c4cb10751c3e4f3870e950b0ba431f46a98f721aa236ac7bf0da91b5e36b86e89507204c0034a81902e001a36bc7af0dad29fe13a81a103d529f60d082b090df21bc13a827911e921be4378283110129ee3f1800694f321743ed89d294ef15e431f4a758a4e184a539c9a70e0d29c63ef800694df11841ff46d18f721b42536c8390fae274a535c2e5055929a64dd87aa94cf0bac1564a658af2191230bc42f0c2d298e1ee837694c310bc212894c94bf13e430249278ffe249c0364a5d8fde001a52dc7eb000d29660d282ac94af23c40b3896094ab0b9c3204a53885e256a528c52b034a07c2527c2830bb528362b38a0c949b14443064a4b8a52185a524c13b021d291e1d683428807100c3204a458f961e422c5c58b0b06290e02f83850d0a29063dc872a947f26f418d4a3d8a42183251dc56b0c7d28e62418656946f14843074a358a22183a519c9dd063528c638687698ed61da2517c4af145b1ef43df876294571c1c18d4a2993b61e4a513c5c30ca21f243c84a25834e0ab23b9c7af0ee5288e05d82e7055d1be633a86f8944311840a984ae8f931f2c3e44a1f819e245250ec7af0f59286e3b784e8943313a44eb87a8942f12242574a1582960c6a37ac7af0de9284e0e382be94231f3c507c7af0e9128362bb838c941719d43774a098dce281e3df869e940b27843764a0388da18ca500c2a113ff060c0fa49fd82ca01b24fdc79f0bd527e6141815d064d27de02f80430d061edc33b49f58bfa13a24f9c205000d27c622786388d1b1c74335c05f0cd61a324f7c467095d27b60c582a093d709f419249e98dde279e30486750f6927961f585ea93c726c43e049e18ce61d024efc28f0545277638389db8f7e1ef2332c6650c1d2766213861093af1f2c3b746f18f961bc24eac9190fee274e267800693a3067c00349cf8a5e183a4e6c7ad13971ebc38449c98006017c33087b90d09199629089188cc7000c3328662938f18244e2c7ab0cda1b9c15149c3851e0a824e0c28d054126fe14682a2937b19d438749bb8f7e1cf24dcc47308f60e324dbc003070a198c3d3872c936b11e431e49b385ce18fa4d8c66f0dd119a6001866b0cd126be31889ad8c0a26ae3de87bf0f5526a63d589a78f7e1b9a4d2c05f04ca268e34187b70db926862d08654933f0664003499d8a32071c0f9499b82f2001a4ccc1b909d1265e2ff80cf083126561e484650965264e22a8485095d264645e84f9117d263e19f8406931b25b44c5c4f912dd) (ReplayFast.packedGroup 6 0x19ac3af43bd877a1d744e447cb893611323dfc2910526198a3dcc6390c62116c237861b0e59081610287988f6f142c5a047af8bfe31623d3c807000d1e9640d80068f471f5c00347a18fce001a3ccc7ff000d1e5e40180068f07202c0034781903e001a3bfc7db000d1df63fb80068ed71fec1c6475d8ff2001a381c01d000d0ef63f9800686a70ef41a9434f877a0d3a1a8c3bd06a10d361da834c86970ed41a5434d865a0d321a5c32d06951c0638187008dc71c0c37146bf8e061afa34dc7030d351a063818680870b1d741c2405f8eba017a361c7a70d851a5e3d386968e371e9c38d47558f722c0a001c7b900051c563dc87148d271ee4349467f8f7219fa341c7b70d051c463db8754812b1c4404a46cf8e221b3a36dc7110db51c863d787208e6b1efc39a46b98f7e1ae2345c76b0d151d363b5874c8e4b1dac39246bb8f321aea347c7990d1d1dd63cc87968ea71e643ba47238f321c8a398c7cb0e611a463e5869082eb1f2c0ba45eb8f4617aa3a8c7a50bd51cd63d085ea8a831e042a047318efa150235dc7830a811ae63bf8540888b1d4c22246918ea211121d2c73507490e16398838482eb1ae40ba468f8d7605d204ac69101291a2e347809480bf1a2c02f46838d06017a343c68700bd29465f58c0493ef00845c3472b87721caa394c01f13ed16ae0248a50837b008c0de40d5804203520dfc023037d16561dc859487af0ecc1eb433786560cda2c9c3b90b25165e1dc859689330edc24c4495876e125224bc3b7092d0ce619583388087007c0214041803e010201fc01f007d0d36012834c869700941a543d587660f5206cc02101b1035e01080d687830f045e043e787821ca2027c027009d012e013804a809b009c02643bb87760f9a1f2c3bb07c90fa61dd83e881bb00a406e40df8052037a0e7c02b039d16a61e085a883a300ac0e844a3878216aa1dfc3bf094512861df84a08b5b0f042d64bbf847e2efa62dcb890c6531661f580cf082d1a26344805e97a711b45e947ad8c0e1eb43d787c118af117c3194c5585260a440c7866298a702bc4ef4a41819e0aea330c38514821d5a001c661000531460dc81e2989f141c4b74c4d8c3e2af43184b45851e2d1237dc7cb0df51af630c85ed157a18ba32ec49b0cad064e00181930cba1edc35e4c1f88da307a625c50b0c1119b6146866d054509fe13f826d00d9312637289fb8f9627ea623c3df09811cae1c285930e561ee43c34c458f921ea25e2c7ad0c322f12621c6ef0c111cf622386568ddf1ed43d587110f7e1bbc39e8b85970a0a8a620c9e3055130fe5c086328edf1f2c3b784e6919f30ec03647eb919e1faa589c04902011ba658986e8987b166c32a4c2f8c3230bc58b4c3b805600a41634c3987520ec42ec4c3781b60b0a52fc5ef14bd30d62a186549867043c16a4c318c1230be4d58636985b141430144938926123c5214c2b8906196e2c0865a985312ac1ab8414984f132c40741a38ade068c26f45a38b4619525e9c0b517a530962c484e88f17186431946898f161a22589cb131589308e2f885f3116d308646a88e10912234a60fc0b51791307605a844f179127963d4879f8f961e7c4f24c1b85b60c9250dc7cb14352a4e1f58a930c0d306622482d4982f0a9436681e0982b17cc30287b50e221bbc4df4207840e0b4a575c44f0c0a1eb43d78aea98270cc404b83fc9823132c42e4c0f87d60fe2606c44f17a1302e45d8c09899622f2603c80f000d2f1e30c8bc6980b176c2ee83b10a860e32601c977099625ba600c4cb12e92ffe2658838969f17b45a74bfd899623c2162c0c305892fee2f9828d16e92fe60c5885c97ef00ac01684f497eb0a344f64bf397e6142c27f885e97e72144280891a97e31f6c28587f6954702d45b5428185022a8a5e5cbcb11e12fbe3a287a897db2af431c4beb87820eec2ed4aaf8be62af23a0c741155e18e25f4c7ad0f561ebc3df87c10e7a2f9e31985e507ed2f961f5841897c715644b74be1858200a40034bdf899622ea5e1c3cd0b911b9e5e189ed0dce1ba43df87af0f561f0430385df0c652f76283860497b70afc0e1806d17b3036c1604bd792c62f56265896097a72f1c1514bd18c3217b45e7cabd0c6517862f485e113892f3626589568fd71fac0364bcb899623ca5e4cbc3138a0a8c2ef8bc78dd22f1658986329787178c55e8b089783132c26685ac977f152c1044bbd87e2121420a4bbb8be2180a38bc7a70e2d2ee606780e6976f01240f94bb5818e039a33dc7a70cf52a4e53483f68e9312bc5498748976725f42fe88c4953b257c2ff88c48f7b2a743de4bb193ae1b1a5d7c2a3175b28141fc4bab8c0e1eac3df873d016a2e144e24ba98c3e2e9e23386328e671ccc1c24ba5815e2e725d1c5430bb52e8616f82b2973f03a459d831a973b1a940754b9b851a0aea5ccc50112ea132c4be4b919722029c352c6a50ed61bb41514b97903e274c4ba4abd957a1ef25cac1c3057d2e4e5c6873f0c652e4605380ea952b2a543d64b8f815e03aa5c6c45f07f12e2e29684290c292e262f283f8970f032c06389c8970b17a41fc4aa98e8a1b1a366caa90d992e0e31b8b818e7e0fe25bfc63116fb28a42e449a3869213aa13dc27b04d601b2131c2631346017a5bdc14d09651a9e55786a48d431ebc35046758cea1a9a342c68500bd)) (q (ReplayFast.packedGroup 6 0x1d1a6e0c1b9182d36fe3a686ec948306e45204dbd883e1832366c6cd190136ee0a583f9140e03926dcc41f0c2136de0cf82ac9b6b056412e803d079a142407586a30d421dd43b285c70c9e12c26d9c417194203926d8c14d01c936be3a687769b5b11e43204dab8a9219523b3c7230ecd36a612e8c80948f291c2054da7875e0d0a4e5c9cb03c936964eb84ea9b47069415546358c6a28a42e24da19152187c4614d9f821e0b5a502ca0505452e960ac8ba4970302a42368b81158d3676120865497d71c641a5451581562b4c18d800d17d50a1611e817d041109c6142827086a3183428a852d06a106ce0d988651b3714a44b94d9983420b7c1564d978e0a1c2438589d70d421dd427380eb06ba171a587c9a713762c3a6cac33106e1364e6b986a118e31c2450a41b392e6149c490803d0a2225ec6388981015213dc0d980e7018625740678d918582230a0d9c93b121a20640d9895c8f0b063c3c241b38d3e26ec33a80a90bf6303c22c81b29b1f04f406e4d8d823a048c09580590cfe1a12346c4e909ce06dc346834a8def1d4c37b4d8b806202940754b21857e0b040e68b209b130fc41f989b68923106420d83f30cc61cb424886869b0f033406489c8852f0a5c14c80029b0b0cfc2064d838e921eba519ca330c7136062d286548e7f2c5451485c28b0f18cc39f8c0e83670d2401e87270e9e1de41b3836917ca13ac273833506660f4406480cd0366161a6bfc6a10ec935f628183490bf60da41e185d30b02139a6bdc5f7091219426bcc63113c60a82374c6e918a535de13e82e5065135d61ee8429099135ce054814b16a92dfe2ac825316fd35c617283229adf0ecc1da8d030e420da2082c105028204722c5c5c90b860f4c1e4858a9adb0c1418186869ad711b45e84d5d9aba181a6b4c7c10ce60fda6b3c4cb1acb133c6034d6387de0fea097c7b5141631da092c125025e12ba6b0c8bb099e1e823aec75d1259357e1ea85c69abb1eac6adc9db158d356609280e68ebb133c3ae4d57849e349a6aac2ff0602290a6a9c2371485354646b84cf14b529ae0d38a6a8f0b1a142afc18700050e162af83850f0935166a289609a9f20744878a429a9b20444848a429a97096c6a4c1550635351e2678a829a8b133c3d34d4388d2155c3174d4187660edc2554d3f865e0cac1fb4d3d966a1f9269dccbb19e6290a69cc92d120a20245214d3782aa32da69ac257108934ce2c184e69a63098454b472f9a5e198c018872e9a5f06140d881e09a5b05543434d2b9a4a03a2694c1e702de0792693c1590635349616281e496df2dbc1ea493d927a0e3263bc28f18ed348e56b88d6963324d458c4d2184a2079a68fc037029203aa49ac56b0aee24d41c64b1992de24bc58c4d018ae6340268ec5f11621346e440856b10f93466187830d0d09345e3df872c9a2b31d459882910526063c689c663196534460a884b29927172464983d30d09343e0bb82be9a1b078400681e49a1705b43d145878006198c34285870e59342601e81e29a0f339c14a88ac9a0b008400f80e89a070ecc1dc85c69a0315e44b74cff825a039267ec3b3076e12c267dc337151533e61e4845d095533de1fc839907f533d600d80030d8133b6676849499e70cbc19583fa99e3141c12e8acc99df051c09780e499db0fb421d83f899d7122406c469187da1144243869099d30ee41db865099cf0cbc4fd4c938b92170c1e48c9290ab21541c6408986ea0dbc044804a99cb1834290885c99c712942194ce1946e217266fc2e90645337651b897299b725cc66cc4cf0f49335e2148b7299ab10a453a4cd38a122f0a668c7750dd5333e2c485f50ca133361e184b099970fb422883f8998f331c31e4a2789fa16245134cc9807a247a663c56b12e1331666089709987159c3224cc1899e2a0265cca37128d31f653982a08d17170c10cc5810ca907ee0538cb8818b062c59886eb0db21bb463e821f0432015c02a80c483f31b244d382a8818b02bc14781fb03f207f439687330cc619ac1f78107018a1a2a474c8e9071932fe0a58b9c997b062c43e4cbb8042007c0734cb9829632de51589de858b06bc1624cb583162b4a659c2ff06021a1a658c3d70cbe1cda657cad7113932b62c483490bf61de42734cab8d9e19d46544a1584ba285244ac895071932a60f381e5030606bc15882c3012e329e06180e6994b150c2d448b391660e32651c1af057d32863a2869c993f1da43cd4c9d833e297264dc0a908c20fe2508c6511422105264cc0b5054d325e228845d0e65136641c84d90c7932561e783c51909324e2c287549923132c4bd4c8f8d0e1c6c1a64b5d819e0fac37286ed0e8a2cf44f08b5c8e431c843ca4b5d8f5e2d741fc4c8d85d2191a645c9791913132c4b84c8794ca25c2642c487091a290a641c03702ae03aa640c03d0a12079a63fc4cb12f105d60fd817498fb0944028821e98f70fbc1fc4c798cae120c3d788d298ef029c1514c75815e0a8a639c97b099625ca5b1cb6306d531c6290897298df06741564c6d8af225d2635c3c9148531a628a860e98cf299c52d4c61836a3182632c74518c728e43d74c61836227da62fc2e711393176365879498b306c40c281e2980b146c293896c97d72cec0754bc188ce054c08e4b8790a6213c4e44b41920624ac40289c8960709342a88a428fff) (ReplayFast.packedGroup 6 0x18f2656c4fb1959365e0548dba8e43097c3904a938be22a4a614c45f0c3218cc3dd87c91af61d141f585f7091210543e0867307ee1f143b48c29046e2c4409683b9004212bc25580810d0e1c6c1a683910d061cdc2c483d69b13098470b4d0389f6365a2dcc3b30b71162e681858a9b0f33f473347218a121c8264ac3b7192916361dc858c98d70ecc6354d4f876e38ba4e4c023139126662fe8998944f00846c347038bea289a249c3b709250ef638183bc990b0edc642476f8bf61dba508c623142135361978d889a3724fc6a74b87926635321a8c7d9170d02162968084853700b41a84175853605d2348c6230d211f2e23887ca926b159c49a4d019a02346a49cc93907190d4e01683529df705f40e74ef985ce28ea77bc4fd04ba07826ddc46d1b753bd622383be9cd339a406f4ef38ad218fa6d8c0cf1b61157e15182a10162157a778c19d0f013bbe29786149ddb0b843204eeb8372140c37b494192820e32774c8911daa2262773c9191daa25522dcc5bd0b713b965a387809dc70d243b74ee1968e2a0250cc1af14313b7e26d84069dbb0b741914edb8ab225ca1a7c02d069d3b665a38c069daf0b747594ed589f616246e44ecd93b618da746ce8d1d993b4e1e7815b09653b461e784b09d9f2d1c3d14ecd809a07c2765c6190ca13b265a387828ea31d343a84ec78b0607f42a04ec587d611b40548b829d870b046c786569d831d144eb84e71856106a6fdc5fd0692033c6fd84e69d7f0f3475f47bd88ce054c3de4be79376276c5f349f193b627c2523ca4708193afe0a684670f793af609c82d69d772d1c53d4eb9857e2ace0158ab29d6f06243314eb58ab22c52759c2c102720b5209ac13501b937460a984611ba13ac614581f48e8302a4236874107f13abe0548ead88da30fa755c2e11d530bdc6a84ea785c20b52752c2ad03321e82751c139177e0b5a74bce97057d3a86476825710f13a7e475825710ed3a76479825710fd3a6e4f087c10c5d2bfe7488afe8dc71b8c3994e9983321e926e8cdd1095d3a5e0e087a48e6301240fa45b998d616e439848dd85c20b9c46e82f711ed3a560ac8b54827304e406e4e93815600cc075404f809e03fa748c6ed136227843e08c5a9d1f11b46074e8d83da021c0f84e8b88ce28ba744c619174d37261a485f709123722506c9391419022e099808a963724e458d4e8790d63a160c588489d071dac0034e319c620aea317cb890c5d3a06599860a9cff115424384ae9cfb060c27481af03d539ee1e684aa9cf3119c0538bc89c7b116c71e4e778a9e113c3214dcb9b961ed273ac455090e12aa568c1e115a21822739cb17135726ac58a4e7196120a825d5c461175539be0d781ee9cdb01ec5954e6b81b603fa734c101026a03f2733c22d096612bc04181310d0d10f6091843d021508be3df8e64845708bc11584e89ccb027c1514e63850607b2730c5630c7d397e03d807d0b91388e19183211c460f9a72ec00f0671396e03e8079096139662f785010c09395e0548b6a8f7b1ef431c4b0385f20bec33586830dba2c0c22984631c2e1ccc72ac2651ca7186c2aa863096071a0c36e86330c72186c30e8b03148615741324e518b1e290a727c2611607155c5814e4d8692106a725c45308c61d524e4c1b503622722724c745083538c60eb80e68def17f406783491c6210642f482bb0dee13aa718c5fd1c621d2a6bac15908be12ba042c42907ba0ddc0258085010e35d4263844714a1391e2fe80cf06922f92056c09d015a000a722c4571485390e14b82ba9c8314743094e3f88a638f630e86329c77118c71cc5570c7138de3198631073e38d6229872c8b8318643178a290b8137b612d8dec9c67275c2764e318ea613aa717c48b090a290a716c65509e60afa5bec25316f938ae053814b16f32de41544e2985520a8405587be9c4f108c57a4e258d0a1a1c00187bf01360a8a2e7c5cf0ca9388e09a82c09c4314a43074b7d96fa18e270fc5590c71387622f8bad815e2eb43e387c1141619cc5c24bad815e2c243198c750bca2eb2277c1af09dd2d0e5a182c29c371a140c781870526000a508c3f1091e17dc2c48349142138662998aba9c2b154470a4e17849a2c0c5218e158c3618c22c6c58d0b0a290a709c2a918aa0a8a5c9c3eb08be2e4a517ca2f0c6528b651686329c230f3427d85c09c1f05344f74e0d812e0ac2705c7bf196538263e486509ba337443b1472180760f4470287210b8d381e04680d49c0b13ec1a483689c0718bc51684aa9c031a5c06a4b5982b22d626ffc34d177937f60e582c69bf736bc20d4df9879a12c26fbc57b0c8937d62c484e69be7120c2584df184c20c6a6f5c6211bd537be1f58414947f28fc3b64ded82b60c6a6f5c623148537a623a840a9bcf188c3284de593ae378a635c3d318d5378e65184e8847717742e9823b0b592d5e0538b56878317742e9823b0781348e257844f1a4537861a3841a9bbf029c6eec6a501c92d761468b5c9bb714743074a45948a171a6ecc3cd0a12171a539c153016a0c6c53982a29baf11d43204dd588462dca6e9c3b10c8137464dd83f8948b29142734dcf889e19026e6c2a914122d5a6e5ca0b0551319e633886c9b93139c3bb87730e9a1f3c20a8dc78bca35ea5aec0af16b937162308dc387d60fe46e1841496bb2d7463a4dc39376))) (q (q (ReplayFast.packedGroup 6 0x3e5e4418985063609741038f970c8d40360a9824f03160c6c56987070e1a02c44d3876913da12c43df83cf1965402e30c8e8aa013228c4a68fff87d63ffa803c883196b093c65a4d13816a18645e985e9187d023e30c845f0c661f1c50582a10552023c14880b71a2540160cc8a808c9b05642ef845f0c99400e54f8a80a00325442fb89429e831e042fb879699132e447a088a697232e443008c891fe13ffe05a8dd09ff7102c22784ae9913132c7de8b90839b2ffc0e682bc97232e446448ff09c5b3d0c5404c89972232225ffc16302ba01b25c8cb9116a62ffc7168b911f823ea43078c3b0582195415f865701b60904250806d0716058c2d485cf064d2e465c88e2d1ff53e467c889829ffb26242fa897a9feb25ac2fb89529f9f26242fb895c8adb15b42b089389f770b8c31f4fb989963f727d8c8490bfe21627d7c2711339300626a893897ff30045ff8ddb1f9d3eb661d8bda833707040cd4bff9f5a2e445ff8b531ff52ffe7d68b5317fd3eb67fa8fb91f5a2e447fd8faf13b2183c7dd8fab0bc614847d8825d14e53fee41a85fb10753fd630785111fea27644b085e31ff3255470b89469fef011c0364bb3976617d42fc88bc953b302c54e4c7f92e231fc4c34bff97222ffa7facb9110713f067e085f50bee255a7f9c53b14853fc67f885ef0be2255a7f8c95b0bf625e26b2cd6512d93fbe26683409fdb11f41c64feb92de3fa628289189fcf0cec1c64fe58bbe28b45b04fe388fa3f8623a89409fab11ec7ea4fdf8a1624627eec4d30f050d061a0838c9fb705b40034fd98b360e327ebc47d1fab15dc31e4fd38c82374c23a89389fa315ac4dc4a0d936a19745064fcd8cea030c0744fbd8be22552599cb3315853ede285850712392e465c885ef0be22f325c8cb911803256c2fd8c8a969f30045a74f898b4201b25c8c611172238b47d48fcd1f7602bc7de85e318ea1bb459e8fab1c423ebc01e8b6501cd2e467168fcf1f1238b45c88fae9f1318447168f89094a183c07084330a4e3eaa7c4c4231f6d38b63078a351f1238b47d94e239c4619527c4ca351f113f3e7108faa9f9b36e47d64fbd9f7a3eda7d0c7691f4129de4908a7710e53f2e09680e89f93025c0724fc794263b627e0cfc112f93f161168e249f87132c7824fc18bf6257a7c4cf8912e93efe12b8d269f7b10a47d64fbb929217ec4a14fa98bfa3ea27dcc8ed0bf623ca7dbc91b0bf624527dac2190b8d3ece45d85ff12a93a0e20084df02f613347414da788ea369a7d8c9770bf625627d7c85f0bf621627d6c9630bf6254a7d5c9550bf625b27d3c4791b4d17f62fe8fa69f5322f42ff89569f4f17ec45b4fa585e235427d1cbf9197a21127d0ca391bf13e7e3848f9d8f823e6e7c08b031a4d2e9e4cb84988ff7177c5d342818ff60a02045c7fb01152c863fd8b2084e31fec138427b8ff609ea1c6c7fb07192f6e3fd8bda919f1fec467427f8ff609fa58ec7fb163926e63fd89b893fb1fec4fe406d8ff601b27ccc0af16b53e5e23a847d1271369e6d384069f2b354417b88f09f27095c5158c74981717e42fa8c0a978f2f1c1504b91807a178c5c84f918bee2562643c44f190d31fe2fa8c7e9f1f030c5cf4f8d8f16113c78f4f8b9a0222142b789809f1317dc2fa8bcd979a2552326c64d145d10462118410872712bc1c984b08c8f2614441864712fd3e1e4bc852f12ed3e1617186449f0713ec1a4876e8d77161435d4f8182b637c2688c3d31a211c76334871c8b830f3427d845f0b813d9e12b8f669eff0d2420a4f7d82de0aea7bdc61f1ee53de62ab846f0c713dde06880029eeb272415d4f738ab218c24f2c9e50c053c8679082a89ee33bf43df80a305453c6e2ab8f1a9edf17946674a3f82b2097451f8df89edb113c3c54f6b87d612246e84f698b1213f41298f678ab21cfa110c22105650ca61e68a3f09650a2614483289ecb0b8c53b4b91829a2e42497c0c308351fee3fd89d3125d315662a8b309ec71ed43034f6183160aa27afc08314853d7617082ae9743069c5d04f5b88ce2f427acc41309d53d5e16e863e9b97372c3044f5596ca03927a9c7c1143a39627a8c17f039d3d3e2f789ae811b023415d4f4d84aa290a7a5c14b152d3d260178b6501d1398e29281a51cc5031e14c80c7057526ae4d586049dcf25b47738960869f10a41a74f47928e02bc41c4b5f807a07945af80e69e8b1b3c0f24f4383960afa504ca0901c9317662e85c29e8317dc44c4f3f9a7e028c0014f3d85fa22fa79dc8a104ba211a79cc85b04ba259279bc5af1e5e217279ac8ef11ea239447d8ed511e53ca642d885110b23ca442f4f3385fa23c2798c85d12da13f44b74f2f92de142448c4f2d814e052c5694dd39ba618fa795c5df0c613ca64308ed510cd3c9e4d389db16120a8a792c47508fa22ca791c31b05520a8412d8cb31e4302c43df4dcd814e373278fc423131d3c7605783f898f7027463d4f1b84be092c6424f0d9e1a1e8278cc1910f7d3c5e11b86509e2b22ec0cf87a09e27055c788c03701d13c3e02f878c8c5f26ec4ed862e9e1b36dc45d41a989be05ec0d44f0b82f21e82784c54705a53c1e344869901b13c164ba8f0385fa22ea102c20505a53c0623685869dff30ec58f4efd831e061c3314e678ada158449e4e2f85e2230a70bc461016a0fac5d74dbb88ea) (ReplayFast.packedGroup 6 0x3bec80b8489205e40644c2502f89122c8c3d487b50f661d143e489bd0ed22a8c83482ff060240bc05d82af02a641344f7888505be40c2817c949129e24942808ecb17a2163c23184531486096c0ad8acca02f256c7dc82c515523bec7ad895c9df73bec4a680bb201b23741574efb9e6a0abc17582e11df610945f98f3f96da093c8174f3581761e645338efb9292416c43b4be1855e0ab405d80ef0f3205dc1614aa995522f8477d8c2913093bee2448b230f521d145b28d1c97c32aa44ad87ad8f5a2572554c2c51552256c24483eb11ba2f82554c6070f6a26f45548d1305d60b8482f902e9a270fac2448be1855e025c6e84aa9921e0bdc469490f85c20abc15680ef058605dc5f042c59f72243c162864791ee10bc4768f35146e23c2162c90f1f720b1444d896712d6109c4a2864712d225f62368d128c8f259c754885b12c610bc48b850312a60d24213894510b625f477d887a858b243c7dc82c51146229c44f842f1dd2228451b889c858b243c1628647130e2624213895f12a202d470b85e7172525f6127818b05820afc06181af12fa2f92323c6471552109c49f901d129d2e361e284aa9553261480e895a92fb2aa40f0464787ea40444be842f0c8e0fd461490168c8f20044948901122a257422f86470f1525f649b890b102a218c4c28c2908be294c3c5891f0c8f1f043e286730ed20bfc1808ed3011e1a143438187031e3bf479f83ef17190b164878fb90c8e261c217842712be248c16289508e8f0a3c70b42c590ce25f4281834908c202d45c287710e8e13ac1628be48c8f243c7dc864710c610bc6708f288c8f243c7dc903314c2191c213893f129224943fe88ff12263b544a5900d10ee15cc7dd8ea88c8f054c5308937121620544a6891f12b612248068ea90c56220c1718646a067404c7548461016a2e1438390631df70b8c11e443187ea10c25c2c9a713762e1249fc95b084e250a11ec2d3057e08f477d490f927e243c47d88ef1eb623e2487d055127e3ee415a90370c0e1ed43d98a0b0ed240cc40e890f10ce26244be850102a6119c5b6903f2082361a819d035175641742128bf30c0e1ea43a28aa301c2419c83083b9206624c2830c6070f521d14244906906021ecc3b48f5b09124194490505d9eb6253a700c3f31c0232ca829c697012540ce6e489109c93396c0f34aa3865a0cbc4808489082924fe7dc82b501c224fc44688e70fda23ec42688ef11e6140430387a90f661d143b488ed09122a8c475842511ca0d246e48ed1083610542c883f3025a1a2434c80d4954711845514d538c4a0a3c4fd48e9899a23a249fd0551aa6030c7dc8e49114e2074487893f10ce25f44af8501175640fc3038b6d12a21ea43da825b049210943a28a0b124641041a486870916106a724cd5301863ee4819885f108e216480a8489084a2c8c42887a906923922819cd5301863ee483082b51f72354c81980db0052030c0708b230f521d14835905920a61224171820320d201b4037905ca0d710945f9906b20cd417659187a90e8a4164244841b065a0ed41809048a067038482e842517e640ca830c89f11321404244860b0f521d1420d8d1d0692225c21288909aa7354c82ac89b12d624ac481880510b6411e59187b5141640fc82082ff208d354e7dc8d53114e2074487893f10ce25f430387a90f6a1d145058153175640fc8208a9712a2096c12484250d0e257c491848b025a3932828d05520a1354e7dc906110be211c429884f0fb2216480a815309122c8c21287b317e621443b48ed11b920c044c983930b1e354a830cfb9056a41842128bf30c161ea43d987450ed2419c244906906020bfc835888f1126227c4488dc906923b440a9858f177a19ac836c3930e6541ae5f9860b0f521d14244906906021ecc3b480e102a640fc5b68cfd04b632cc8248697065a035420d50678c161ed45058899100224a4480903f16da410482250338c161ed44de87a90e8a0c04831848920d2419c8198868a0d30084012841aa0cf182c3d9876920661224438887310ea41967689048a0c7417c43c5061a0ba414c1718b0d20a1417630387b5137a417443b905f82a6413282ecbab113e21a482dc5012065416644c8bab1285415e6f5868919ee1a647034ff7804e3fda6a0c7b30ed2350418087a90e8a12245b58d1d095e381c0ad869719654156163817d05a5414e17b888b17562342828c2c705a608f40e7504f9c7a394c82687330286053c3354e8b82a63a2a826c24f063540468088864a097118405a8c0ea093181c3da8a0b207e41043d487c90abe3c5c3434ed182a23b422afd03f0c0e1ed450587a90e8a179c2f289c50abe105c34a8e06a08f410c54b904584b632ca821c143029e1a1a820cefd1e4140fe149809f138940f61718a648127381c06a8093138940ee2448dee991f0ed46475039804200945f28800a06f229c7ad88a4a06b3d6c4324f219e420a82819c24f16d940c617b88dea05f0bdc436502d8ad625d2815c5af1a0140a617b888aa04f0bdc4255025851e235a811c2f711ad1eb630c87aca0430ac480fc19f150140762449018a03730a44b950098912402280cc1532015405e4ae9013129d4036244900ca02b216442b901389123ffa808c8591852215a807cf170e5619427cbcc2910c9191e7cb870d0ed212bc6fc844f0c8d)) (q (ReplayFast.packedGroup 6 0x11463d6809708a20b846898f6b10b1344e28086050f6a26f4689879702a6299c826887888a30ad459187b30ed2114444c84891441114680a80e10a0211448334e1b85c20ab23d6ce1b1c9a1eb472ac9250ffa23fc4a18cf9129d1eb630384a7894e1eb2726c94d130a30a44ad4e1b9c36393472a900d1145395681482af05d6409c2808f3e9c9b3d744518f5d112e211c44c8e59094f12242534e1b853e3804804895a9c030a7c5d59059124a1ff447f8b0a9beb39643da8a0b118e1ea43e4830b051e18943d987690a021fb447188e7056a038447684891af6163c5a2903f05424124058818702a219a473f906c8dc30b542afcb2f08150c462448e590f661da43da8a0b0f521f243a2903f20821bf42af8f171af60c442c781451cfe1b822afc4890bca1884311855f082e1cb423281249bc72a040a98de3130a3a243e389bd14160bfc180831b05520a8c12d8e1a9bc7228c04b8cb5110637161718b0c9a83247c6c2897099f71eac4ed8e889617054c2448add152e1ea43d987c90ed20c04258839313262c2a67cc48915ba2f443d487b50f66118c22987c9137a1da417f8ecb0602163c521815b0636325e04184b083ab39643da8a0b05521ea43e489d70a0227142f3829319d22db412d81d509d600941968efd19651b861c9872c845f054c18d825b1d1224ec48688191e4632cc0c7822f2081117612d868688a3181c3d4874520760ed42448d1d20d22a8c3d987690f5626ec3da86cf0f920fac280830105fe350467c845d08a2325c72d90570dc2290a64bc45108ba14041a483b50912079c0f2818f09ca19443108c970e5a1a6c38b8e0719f533e6180825b20a632ca666c955099e1e5a64ec4cd071909de5c2870684d326b431941118f0e1652077c0ef1dca04420cbc19703d609a413b806c992b13ec6fa44938926333a642c77d1daa315e4e78a8281df03bc0888fb9085e183c2948c218a5e2aaa5f7c0b51b892d0e77488a0959f3b545414aab9dce25ba077c0ef1556044246ac2f711a92aae5a387a68d83000c36081bc81e72aac3d340ef81e60444160802901de2b3a530c1990f31233e3b487b28b5716ac0cd8ab0894f1ecc3b48a20869712243cb40f3869603cc24488ec81e70d2c47b8fb911e6044425380c301e623b446788eb084a2fbc47248cf91da23dc68e87450f52233a507c9d71685129e1a584a6919f180c27b88f103362972253c111155629721a5cfb90696129c49b890b102a25e4530891f127e232e16080c30692122420d8a0f0f9e054c24483491196106a029c4890692014c3e8874d0ed20c0420d84151da23802029c15309120d24467841b177a10542f283f306020bfc6bd80d50b1e1a5434c86a90eaa1a24085846500a60e4c08f86b70ed9233e0a9848911971d143b083011cfe3b441c982ff148637ac370c58f1af5129e1a5811103a63ee446588cf0582030c0148b75076e121c246848912ba255c4008901122a186427f8f4f0c0e2f441cf87ab094e276c54b82ff1c9e1b840378bda8dc312341db805f190a1b8472a4bef89fe0d243018bef0835233e2128943129224943fe88ff129e122430c860717a21ea43d587b308c6114c3e489db0ed23b2c66782ff06022c542c0858f1296153c521853102b633342e948cb869604447dc82c1018600a406d80f3119610944a189490912181c3d487450f92105c2f28ccf129614c41388aef0f31232e0e988cb16ea0edc24489571132200448a84ff0c0e2db43d487b50486275c505864f17c232cc0378255119e21e4171820297c324044008e7d1e412dd65f0889f101a241c498891b12ae054c81f8607152e1ea43d987450ed2105c20d83011da237e425885e906b60bfc659805f138a2dd437080b11d6e09925f0c6070f521ecc3a287c90ed22a8c2189069082e106c2f283f1076a194417f81530602163c54b84b107263d7a218c91502a63b4418082ff0861232e5f082c50c0e1ea43a282f7119639344694b0b85fe020c6f58b0b14852f8617b8c2093a30d2427f84ea88630e4c67e88011bd619ac73f86510b1e1cca1a5c3f508620d2c8048a528697044421882c10052036c7dc80c30696255c244890f9a3a191e5f786068697181c3d4874513ae40e44878489076e0d545ca806d00de191c4ac858909f232cc15f871b035e0d2c276490f921e2e54036490f80de1ea43d987450f921da455190391a3a24a43238959199e33e431086231aa9191e024853104e22bbc3cb42c585ee2362088c2c50222191c07782c08c8f207c15889d112e904467dc890f0c8e243c162811111d602ec348c69105612f1647c8467178a2eea348cc9d11e104467dc890f022223ba1fbc61918ad0446479884d0a02180c3d987690f5626ec3d487c90e8a1fb447188e7056a038423088ed09120fac68e84af09560fe41fb81251c0e054408883910d2a1a6434887550d12188478b490f9a8a243c1628be110ae02ec42c82af09120bdc42582e1203221925f0c90f07ea404448782c510b212241f58dd1012e2aa615782f705c2212a487c2c51f722aa43008427121e24fc5f084891d5640644a7490f885e243c64a8489185225ec490834902a611843a4903a992b243c217895d100224044ab891508be140c3c587bb0f8a275c3b482ff02a627bc2598c950b1e378a487c90f1d512aa61628fb91552) (ReplayFast.packedGroup 6 0x30407d4efb917e22dc76a88ae8cfb12cc6c380831e421a2434186ad0cfa042c08e811f01620e5c10980589dd30bf44614ee7851a2f4a765c16f037d32160518c849d4b133444a4a31946228826b1c0a31ac539fe1708ea49cfb1efc0c482a09347140c4d14e65891239ea029c05315713956486861919cd358617e888880a7014c17e8d608e5731ac2c9872b0f1e0f2c3354a1b8b12286a725c3eb07de035a6fac78505c20b4c78582ac8a37146c30b4c978c32117c31987c705fe282c3438f71011d32161f78bae844f06741134c2183ca34340204bdb899a21523d0cb0d0f412f5623a8fec91d311d423e88e895b728ec4b24acf816a26fa560cfdd12d9286650c887c8e3b1c741a64aad97e625e4281891e89bb137431f4aab85fa22d203fc07f192d28660ce8782933f1cd432584e8931b0bf4424492f85fa22f2403c2fd116d1e1617e82f7115116ae0cf877e8863198c6c343a79ca618cc725868481e7095c54b40ef85e61e12029cb9701de014c0798a9914963904610861283e70e9c02480bb0562069452340f380a603cc022802717b503ce0f9805301de0e9c77f80f2874f02ec07e82b10052267a0cdc5ab074d03ce07980ef00a630ec1a98df50862066c4b8896f131a162452f8a19057d10c66fa8531074d03ce029843112ce258c4a2891712a613fc1a486030f521d145f280c301e510c60298c3b03e610c455584cf100d10c62188ac117b209c2218c52512da14944b88955125e24620f9c0ef00a610c47208a4b03e62582472c52f15b5201e3cb877d159e301a0f9c05303e601147d6805283e703bc0298431153203bc029843118762ab406d8a4b12aa3b6464281c1155614bc0f9443188622f54218896712c6201c029895317c2239448b4e4d9f763806171857b0ad2190423a838c97fb3dbc20b4be191960d2427f8b230f5223ce327876e91cb37d44b04431886223dc5fe805311e623b424488cb11ca1fbc6fa88f0919713fc1a488ca96eb233c301443180a6284c21841f384e207ca585c02701f9066e4b6852b0336301a497c4ff06921224465c92f0c0510c60298c3b086237d44b8896d125a20244828b0b12a910c60298c3b0862074c5ba8937121620544bc88cb123d2dd62448b6516e910c64ad8899122a255c4948801120213fc5b68b2304861ea43da87b313ae1f2450587690862193c5ed806f008a2f846594df5809214ac0cd8006925f24bc3d44b439686227a5ebcbd710fd378e23688e70f8e1e2a5d8cbb109d9371623a847d1939283e05d8a46925f1d144978a0e978b25cc4968809120a2f126a0c2e310d1014e077861100a52f5e43c88731daa2202162c0970551014e162805317ad33ee096841699f3396c0f242c5858a014c5e54bc59d122bee47387c6858b0b140298c8a858b0b140298ae6858b0b140298afb01762c8c3d987691dfe2524510848912ad2bee0298afb00a61ea43da87b30e8a26f45058769178a33e47a18a7a99f326f45058b69091241a4551815319fa1a425e2c80d120e24c4348889e89a7134c267896c95531ed430242c5858a2f145548865179b33ec3034bc5858a216456e87b30ed212240778bc502a63fea5e2c2c5202a211a57dcadd17991eb612d815b152d0b163d68053058a132c81147ad95f63d745e282af05be054c56e87ad1c0221e25e2cf5d0f6a1eac3d989bd13b61da40a987ad091227bc82682af05be221257dcafb164523be4a788ef0f8e3a2257dc15301de1ea43da87b30e8a26f45058769178a1224257906914422a8c67e844f0d222bea5e2c7b511322da650589bd12522004480869091df282c4de89250ffa23fc348405380a623bc46a805311de259c5e2809710b614045b4889b017625144a98b6b089e11b47768968978b235442d8501100a240c4958b6911363d744b486190c0a1ed43d589bd13b60bfc4d7878b073e413c43d82df055d2da64028903125639643da88e7937a282c348c31108a341041498e6486230bfc82190450635014e029884d11ee1404228809711da1a444468311168a231a348c097017623ac2308b68894f119c793445180a623dc42684510d22129a471c3930fdb264c52144a79bea2232228c05311ee213428088ed08a23d745e2445180a623dc42688ed0623223416487ed11c6239c15a80e10621014e0298ea8845f407c4b841d5849e21b2029c45100a6025c05d81d5126e242c40a88631bc6228a0eac45100a602ec0ea84a7045e33e2253c8591ea61eb20eac45100a602ec04b84a703aa214c42787d916150756029809708a202ec280860b0f6a26f40a981d5209a29ec6e28868894f216444c879702a632d46e2887880a7114407784a700a5344e19f852306dd014e4ad8815121624dc16482b501c2014c6a044a7894e344c42c8cf990ca1f64427885319f1344e11782af05be344a700c7c7137a4132689c5010c161ed43d587b3137a276c3b487ad0912054c4f7904d11091eb6744895c845f39643d487450a022a8c833848920d21eb472c87ab13b61ed450589bd045d1eb6452889319f1129e2538853109e1f645858858894f14047ae860b0f521d14833848920d22a8c3d9876902a633f458544519d521eb404b8d1308a239542538f9710b1129e28084a70c0911463d6809708a2344e4ad8f6b1299114627087ad08a2215c7008f35112d)))) (q (q (q (ReplayFast.packedGroup 6 0xac47aa8cd5034e067c432886110be2144422900909f6162412b873e833f39141588f55034e067c4118a830f4a02b4603842d0c2613dc12e85890e7e15647584f5590ba39144b98f31055e405c4b64e458c0202b47228f5519aa3fb4490891d10a2097427e858905ee354439f83f70ab221ca7aac85d1e620afc4b9896d202e3d54156501792de09742c482f70e7e35442ac82df10f939160569015202e2194430885f0b12402427d873f04ae391280bc0ad16a6208a722c61905ee35441fb8e449047210441e883b04ba13f417b85891052208c39f50158c2210b441c5013838207b2767c89109f62d9476750119c363542806c2bf018606bc783500990c221742ac9005908a3fee1fb8ea894c711ec31e452b8c3214aa1efc35314c50a2e1ef828a9f7325e427d8fb912e13fb64bc8cd5123535a621589fd01f6040406d8ff68a5711b46b48a02833710ac024852b03353f762d58e1a9fb706643c14fb99fa225fa531c53114c53e5e19684e69f270fac7bf4f6f88ae18ca411c3f70ab2208a7b5ca37107132561a48c949e0f162427d8dae9d9f227c76788a098670e2c6194ecf8b1236bc4484179950205e41694ceb905233ac4204e9785c23a5c4324daf86922f946d784ec8b5706942d5444388860fbc0854eb18c320afc72282b102ee29c2722c879012e3c0268bc2471a2d35d60aa8684815b02b46a24b5b889e3ac2512c76919f902b6324831707ea02b472243f785be289206cc0211e0d02b6324831707ea358c17e80d9015a3b3c41340d988be18640ac83f7096603640418f6a81b335d4244845f02b233f418082fd0c3218cc3e387c10cea19cc6828c7b19661a5c06c80a916b50fde3b189db07ed3dae31989dd1a4d39167228cda815b023c72280ad1ac62104410845f05ee35443c587c7137a054c18d824f10463d2616f8f0a945b273c45040ad85fa22246b188251d76229422f8619145a211c452845f0f161f1c3e086750ce631ec05689bd1a9502b66ba848905fe0c0417e8893111e1f843f18cb30d0a1a5c06c8b5b1fb602b24cdc2e113353c2e05f82ae9337266c1694e459c8a3aac7a442b39e160aca4cdc2ad1876266a7aac1770f053d36195800f04ba163419980429e930bdc7228d511d4e19042248dd308fd3ce680282b29e6b13344b84eb194ca2272722c08f154123be477882499d70b8416981790f4523be17b8829040b0b84753863f0c82374c2248f090719023e55c8ceb040a023c4a288ef11c9345e7298f4c9907396c0744adb852627ea472c85711ab38844a3408f840a33ac46a808f015e3cd44958903100a25a44b282fd06020bfc45c8c830306345c42d82c10186239443d818903222eb42348e450d3e03940aa8adb1c4939164ed8e531985239616080c3015e2394017814b08da038c793869e9a2f2014481892b1bc5320e5988adb93621f04569c46d0f15023e6b1883710820c045a0845f0f161f1c4de87d5105a20c44108ded011d23561028ceb06020bfc6418adb12d223544028903125616bc42d8f3915a6061c0c78d17162a1f1c4de8a0b1a96389268bc0af0aae154466187071a96389452189b108ae1f043c54cc3934e3c9c15184571a2d2b4e30c80af16622b4c4d881550f821e2c6a18e151c89320e675820506020bfc56d80af1c3a243440c893b1906219464bce2112e5320e0ac825d1a4e2b4c28a87070e12061c4d386a11906389256dcd63106220b43ea88371082117c3c587c7137a2d044108f81011f2b6c0474b419c4220e256dc18f192d23567108960840b33ac6b188d5106608144a58ea9128a05640538adb05c621dc65a89cf10ad2b6e51d8946840b23544a28d6310660814754815905c621dc17e8fbf014e22d438486a11ea9081646a8d631d52251441982fd116a081416a810305a6029c0ac88771f7e32d438388570d62251c08e8b95168e113c661820891ab33ac6b18f3515b6235441b8b4112ca02bc43d814b139e32d442d4b419682235617188d4968316bc057887b04ae052c7968f93196a0c6c17e830105fe060c0c481910526216c38488b912c22d04350852900de2e547a48eb095b73cd47b58adb12c13dae6b18f35106e0bf417b88b91aa20b54169810303ee052c0578805120624ac35c869f1ea91ae605786b1134e2e1408d8c751662113c22c846b0026179c14882930c8a198c2a786b89e3331d478c8b309e6b358c7b780af02b20bf41808f970e0e1a7c3b1831b1e6a2d6c0758cfd00f632cc34b8f6a9f2f02bc2308b849ed7404c2308f6a8d731cb42c286b89edf358c809883499d733ac4b3894d08c23dba7b8c0030cf2010a7b7cd6319d620fc4b3894d015e056440a8b850e0e1a7c3b1830106362d6c25782fd1b0e122434b8f6b81b232161498c8499d7358c67588371256240c4028945015e181c3da87ab141619d44dd89c5055217a45a6801b0f7e052c54b80eb00f632ca675cd630c0e1ed43d587b3141619d44dd87691e6a3cfc1808bab106624940ac8a9705fe33ac05389c501d60a447a9c07b001a3892675c2fd02b20a841548e2905220a4c0558cb3000601ec03f869519d603a279fc32f065623fc5a6882c9e6b00843fe8f990fa93bc677882ac9ac7014c5cb4a05814628146b1403b807627220adc18900061a140ad8f2384aa2b2a22ec9bd14160c6c228845c9e2f) (ReplayFast.packedGroup 6 0x17a423487a90f6a1eac3e48a0b0cea26ec4ed8ce9166232ec79f83fb1c2a006c661409397be0bf400c8d150c92024c6c98fc31179044e4c8860481270c0455e8d930f16115c58a8e150c32350c17e80ad094a181c3d487450f9233a467a87330eaa044c34d87190eae14142d88093069a19445f2849499eb284c48341138c322af41808d930c0e1ea43e48ce90e8a40e43d887750f6a26f43c584571c2a350c17e87331b12355434d831b0102024c2e3864f1622044a5efcbdf1a29067e148819e97bf02fc17e8ee111812a9e1f582a305520a4414984e9037a33d41fd499197be2642295c155152d006668a8d6b0031044e15f81c712ad006617f82f7017e242c40a8937114635444ad83eb20060b7c44182571d6a156423687c714661b6c821846d0c3214ac61f80190142044c3318aa702e2086a68acd151a5a260443280bf130a141c30287b5103224ec48688e69a5b34546968933121221844088de29a5b34b405f886315ce364e30c84f91ae534b630c8d931a5a2f726c9c0bf1216205449b8de29a2b34546398d15180634545738d151b262f74569c7ab13b62b4a6c9c0bf12f20bf471688c09aeb137418d4d259ad625fa68acd15017e34944328819121a24ec4c28981114a13f412e8e590b121ea43da87b10f9226f43ba82f70b8e170c46f839507ee221482685530286053c17f8deb1486333c247895c9a4b345405f86191a4a21844bf8d2d1cb134962c480bf1a4a218c42384f91ece4012692c5890c3202fc27e8f671a4a35ce3028d2d8f56276c5014d2591463fec4414d1592e602fc6b5897096bf376c76c40bf817e38845af4cbf8a5206947464b5f817e32fc4b68b5f1a07273c4b74cbf9bb602fa5afc6491e0a02b405f88ef1232255480682c0937315cc7dd48ef88522a6226ec1471ae90cd61468c74833f1efc7128d151be102fe056819f066a3f4475480bf015a067c19a84dd108e23bc05788611eca21140a582570636335442884cb10be162468148ef96a6208226ecea905c2190431f8dd308e6159c42a4335817e2172110c221108a3e8c12b8f2c84430b8c7dd8eb10ad219042398854817f02b426e8cd5015a02fc69684dd08522dcc07080851e6225bc4b6825d0b120bf419a8905125a2d7c45d40bf833e02b426e8d2d01c202141fa8ea911de18fc6e98cbf1a4a26e416980bf044134b605684dd19aa34b265fc20b13733c242be48ef85c2227226ec0ad033e23bc26e89b9122223f43fa8cbf1fa2132c48e891b05fa2d7c4574cbf923226e647780ad033e1374057803d1ae63f444dc8d51051e32fa4dcc9b905c63e8c7154d739d9e3aa47b2803d1ae638ac350818b0e12285444044dd91de02b40cf8eaf09ba22447e88d931141137617b8d5109ba183a757cef7015a067c44e8eaf1d513bde48c88ef1d9f364c4b74eb188f637da2a3c7851d4e0b4c320863f1ba611242a388b291df02b45a988ef015a067c7e888389d5f0b844dcc63f0c82374c2b18473071923be056819f11de40545a980ad099620f4417883b0a120974418882d0faa16244dc854f0b86239c3ce44dd9c360b8426e4d2590d23eec2bd85690c8211cc44a48ef815a067c5a988ee833f067c6928cdc9a5b40540564d25833e33840cf8c691a4a0384056819f1a5a0216214829b010934b60cf8a371a5939161f58eae9a5b3494696896d12322554705ceeb117534b669286190582030c353c14b01521a9c5014d25833e02b45a98f6a9a2b051c6964ca98d421b2c6544bb1937a2ec20b9c173037d067e17e819f17be3bfc0cf4c55807a07925afc0af0b1213f412e82ff060231246598c550dd61dd42e185c7072a37ac5af4c5598aa31d2624c1551a9600dc38486a10d9634940714b5f815a129412e84fd0b1202bc17f830116be061c0c78c4919652d7e15489a716bd2c3e18d87070a2a2c3a656c01b0f7d312677e87bf1c4a0fbc6244bb19416352c68a4b6f89fa097477b81e7036e00dc01e8b6e96bf1b243c98c8103ce171c01b8b6e866b009400f8023176207920cfc19f1dd2067c4c6819f066a0bf444482fd11621f944568de2866b3cf449782fd09fa16247b3886b1ff622ea0cfc0ad033e0cd43ec884f10a62194430885f16be211c057885d19aa21445d6846908ae0b040618cad06020c646c486a78d4e0392656c4fb0b121cfc2a88d55180f055401c8b9e96bf21842c480ad05ee354442e8cd507ee214442284fb1ecd0cd60cf833512f6301c4bb4b0f93b638546614335833e02b45af8981195a22844b78cd5123a00f44998811121202bc16080c301ce1a7c35089a7161e1c2415183351a96382a656c6191d5203841fa8f491102093c4b78cd5123a140c01e8cab0f8e280a5afc19f015a097427e8c07195a2294057897319aa248416080c319462d7a656c4fd12e63354490803d195632b44ae4c078c32208e50a89dd1405067e0cf8823108e219405a86191e022162411c823033e02b460388411032243449d88a5130225ec21686130a4e24844ae88e70ef23252603c19f180e203449889071bc6227a603c19f180e204449989091bc62282603c823033e02b4603842d0c26149c15f81af0582030c7228ecf1e0e244447e87f51bc5391644c8929120220046f14c078faa20b44188de31049208e42e8973033e22744048905125a378a0cfc0ad1c8a)) (q (ReplayFast.packedGroup 6 0x19247a18f409047007c2d780190bbe19244118ffc803f007c3248acd15392a9e55388c0959b007c3248aa6955b3fdc1b84aa79dfe3f0200fc5af003d056e0c8815a953f0ecc5b74a1b97222fba436c55310d919f6116867c91c733f44714a0586562f7a395c3b90e55268e2fd89a2938b17c47a549578bf636ba46cc5f51435234e5c8903e90db189c763469197222712222c2931409065e002819687fb17ec7c94381804a323a113c2df044d0dee5c88baa86af2e445ee434f83a62ab2159c2e7153d0a6e1aa8f36833715ac7334179869e0a6a089c04503d503561708d408147028c059c2930545007e06a82fd05ee006400f88a9016639fc44481130f6a1eac4de8a0b137627f405a82a30bd20bf417b88a90fca22b4458864919662f7c7908f050f7e0ff40c8844f207a21aa059c2fd0fca22b445882f71152212428381790c0a22243da89bd033621ac826814f0165066e17087a081670bf445887e519660bdc45488ad109205e444482e105a63a9c08185070c0a1eac4dd87b50d6e26f43d487c9143a097418082ff015a129418d80b30516025c15940b38a0e18143d887750f5626ec1f580a119ee0d5c1fc401f81aa0bdc059801f119a23243f481791096284c46c819b11a5007e06a80b3003e284c1bd87a90f6a1d144de903913fa284c1bd87a90f9202d43da8a0b0546179c67482910f5626ec4eb81d305fe0bf465986c3037a0e0427c8cf512ae2f7c5454381816a0e045ef8a8b184a255a1c0c32d09d633d21bdc60515ba13e44ab401f816a006422287a90f6a1eac3e489bd14161b3c4dd82a30bce33a400f89fd06a1007e00f80230fb2097428381e486a302d450582a305260a442f482a906020bfc659837b109e0d445ef819110ba0ff4661884486f702d4473818b06560dec1c0838310e234e466183fc888b181456e850710b10c6608182d482f3141c4738aa88167035418082ff05ee006405684a5016605e4466888b0fd22b64509886d11a6236412b8add09f22b343d487b1029e275c3ba897882f30bdc0bc8a13088a226444f8add0f6a26f44fe8add0f621dd43d489d709f2224c3f0830105fe02b4252897906321a424bcc6830e6e162464a88dd8b86171c1ca83d48d231f8418082ff11261a1433f8add0f5626ec3da86b7137a30ec056831b04ae21a4171820305aa040c00a80971ad22f84448401587d62a2c67b811b002a0162222c1d305c23f741acca9f0f0505e60bc88248167035417b80190166212c44585070c0a1ed44de8359029e413463343598a0e18143d887750f5626ec3da89bd05ee234c12e87e91192233418082ff05fa32cc1ac80a106350d663f488c9119a111463340a18d2e19ec30287b50d9e1ea43a280a08167035400c899b108e3cec28386050f6a26f44c8899b11261f8418082ff05fa32cc34b867b1336211c28386050f6a1b3c4de87a90e8a1f84447831b016621a4171889901422d6c5b540b38d2e19ec28386050f621dd43d589bb0f6a1b3c3d4874511261f844478899088a028605980a1022a381c3318a9317ca34a41ac8040888b0fac5b58cf708b2163452185530b850d5e22784590c8a16343ab428b8d121d6c34d8ced0ca20a2c2c6846b11ba0ffa145c3ed08b211120bcc62b19d6386a06ac019017e20fc06a80bf10c60bdc6a882fd1182284c4bc858906a6256c00c817911462054485881705fe02b418b80b506ae1c1438389d7134e26ec1548183154e13dc7dc891f0856012434881f106ee07d40e1828a86af02fc17b8d5105fa23040bc88a3142625e44ad835713fb09844c8c14f06351a4602482e304060b544fe8e6b021e01b4597844b188d0d5e05f8815126e32cc05a83eb12160c0417f82f713220c641ab85e71bd611ac5d74357902a24dc34286a9016a0fac6a8890b0d221cec3a187c914161adc6678f210546123c4b882930f7e042c009819106ae0482661c44f20791a4605a8937102a242c67b83f907f6113c22c811714862f7c37286eb13f61b643df86910aa6064410f4bdf9e4232b41514991902a24dc65980b505ee3544485831b04ae220c17182d502062b6c3a1899095b7282c35b8f210546046c00987be932302d464383f891bb0e740904357889e0d5a06ac0bf05ee35440bc88a3016a035438389a7170a0aa4227818b0d2325c41abd03d1105035605f8815126e0bdc6a882fd02f2228c48588e70e8602d412e830105fe1a44188831b0dca1a5c0a7869b06ae03547258ada8d37179434d435785fe02fc40a89370602097417b8d5102f2228c18d814f0d121d6c48588e70fa61d0c05a80ad094a0d5c6768ccf19150d5e05f8937102a0c0417f86830e6e1e743a7874304ba0fac5f2841719ee0fec32788dd191e14241ab85c691bb1e743bc825d015a129427e8c951abd05e646e817905591d5e2a785c2892b02bc30387b50cea282c4de814b171e2714598800d033d006600c8981092a345234dccf71bd516c60a580a901c9125605f89850c0e1ea417e88c3142625ec27c8a1312f616246f240939a2a00644c08841017e2614486881903a602b41fa82fd118625745098add12f61ea44eb8093114a066e56e87ab13761ed450587a913ae13e42c482ff05fa02d45534093942625ec1a9895d192a25cc0cd8920803302fc69280190c320fd45ef809301c202bc4e28bad0c0e) (ReplayFast.packedGroup 6 0x201448b831110b506f60a581bd203a3a2442c89150f8e00f47e682c0837b226c42d82c107ee030c43d824f02960c6c5cf8707007a276c7448916804b20dc0fb86ab092a07dc20f8837037a28f479e81f7083e20dc2bb8495037a29343d082fd004a22f20dec4cb083e28f42bb81bd10c2201e48e893312122044188c03d062106f63d081bd0aed1e86361885f0a12246a361c4fb09fa21420dec2b5004a217c4988907101a09740538a1518921c1c65989a708a1009617f8b910c3216243d087050e0e275c3e489a713b63e5c6748ccf162a1e2c70a855708761cb436180a705460a44274802508a206f23d0c301142a214c3ec884f10a2052c18d88590b1228447278b151f061eea24ac1f7106e1254355c41f1495125624a8ea88c2700f412e81e4892b07dc41b84951ac2107c51e84cb131a3cf430982fd10d60b7c3d04613925e156412e864917660bf427e8589115e170c3c889d7192a201a24ac1f7106e15dc20f8a3d092a211c4508f3b1122142401e814b142a1c2435086cb1a55125620f8a3d0c2629341fb84f7092a328c3554495892a2182355c3f70aee272c01e8fed123a1aac43949cb87ee2d4c440814b049e272c18d4b5384ba07943658c70892b217c4228257092907de41b81f70aed2d064de8a0b1a9632cc57dce291dfa026c70943118296029c7158b9d01d6063c18841f78c920bf457d88b5002a02fc0fb88be95f7388457d8857002a33844304afb829628dc32780bf1226252c01e82c104ba3e3a57bcc0b112d28965e289608fa31864674892b0fa205645124acd85fe289c65987bf1bb92a9e01e892d120a2024553818f0296029c0758b9d06231a843df870906212a9e01e8e2a93cf34146509068906f25cc41b89e710ba19247648f0493cf24642bb803d12aa36e44b0815909120bf445d82c1018603a4350876513dd1d265de84530e911d9e258876706d124f6480901d120520de416864903ee1362416c4d90bea300c3eac015128d193e3249001002a3e420e4c1c9057915de2bb805319810f7e215804914260f7a277c3490e8a275c5f283fd0186193c27782bc8aef014c4b842c5931a3cf42c4825d05fa13f417b8d511eca3a1c4da854f0aee159c2e188b30f3a37a450582c4845f133449e405380a608bc32483170faa2a9a01dc03500751f563248c8889b302fc4a3422f80a608bc5a08820845f209411787d510822e4405f88331072371441c8a3d107a136441b89e7172202fc419825d0b1220b43ce883b937a20c60a9831a905b376441644d9972202fc419847909b218323eac22f104a20e42658b91017e20cc41c8a3d107a2b343ea882d9e3e20ba3eac83b0a0620c441687d50b12097439f85510aae239c3ce87c70b8e38f41e88d54959b1864418882d0faa113c57d8632845f20945c880bf106620e41178937946e20f2117c41f106e08bc4f3412997563ba2029c9370252014c05d82fd1e2a0ac2094c12900a62aaa553cb531ac508be21188351daa20ba029c9370252192418b822f00a617dc63f893f0c2108be49b8129045e2d4c4a680bb204108be49b822f025225c42168aa7017625b466b8a46954f3bfc4a4493795ca08be0948649062e17d45368d6316a6253405d822f05611ae63cc84cf128d1aae12784fd092b16242fa85590b8637943c8428b9ad631ca050c12901420a2a222c4ff12310a2e1458d6b20610a2e6b588651d2e3a6415640a1851617b472c87b5137a0bfc3d589bb0f52275c28084450bce189430c8e55004a237c49d831107ee2214127904d0602053c6f5895d08d602846074445851639643d589db14063362012c025004613aa145c28b0c3225ca145ce590f56276c50189728253192409485f9154e04a42fb80150c9225640fbcc691f8104a605f8cc4802b0054754401f8252024406c4015803e02a40fb85ed0c0e1eac4dd8cf302961ed433a8d0505fe1ea43e48301002a125434880198bce33a200acacd11260c0400f81f7029617b430387b50cea341417f87ab13761adc0548019152e098412b868501aa19fc16a8103002a0a2a0fbcacd17de111400f80a903ee1c1c4d386b1172202fc49b890b102a052c00c82c90d36220c17182d50206321c08e469b8602028c054814b1e321aac65980510236048c33dc4590215111645180bf0bea11120fbcbef159a07dc5c885f5114611166ed889e83ef007c0a582ff063602fc40a8937003e2b34451890b0296006412b888305c60b5408182d303ee1ae434f82611966007c054814b15b61f4c3a183010cd61d7c342867f0cf6095c05684a505fa1a6c07580e515ee33b406c8651190a111422c8f4c95ef02a41f58a8b19ee2814007805915ed2fbe00f8acd0152052c18082ff17de17b430387b50f5619d44dd8d0519e633c4423885309292fbe566864918162fbc17e801f01c23acc4604bef803e2b34054814b003219241718bef1817322405f4bef9146401c4314bdf8296285469a831a8a9b15340c084d685170c042f6801f0c0e1eac4dd80a919e61ed433a814b1a0a0bfc35b87a90f9202b42528a1d04c20a2a566c019159a2eae17e8df4956304e46fe8ab1058d2dbe3da8b5b8cea16c2566c0191047266c7544019904616bc6058018904716bc00c85ed0bea322c4118acd14263042566c8230b5e00642fa8b5f10bd208e2d780191046))) (q (q (ReplayFast.packedGroup 6 0xa2e01285ed0c920c5c6b180ad1065028601280a1051506f601289731ad6251a05fcdcf095d023e05e8de8810b02a46e8404b98022a02012c04b004a3302025c971004b02146ed8025010a386402586491f8202fc477808f14c20ab2042c025010a108c5b98025010a15dc070864f0aee06f407082f71aa2012c55882d4837b012c2bb80e105ee354416a813920a1021604281bd0c92023c4118292837b02140258dad0a2905de07080bc8113163c47140858aee03840128177010a023c0de8423011106f642e8177010a289444e4085810a00942bb80e1037a10a44b980898a4e0cfc1f08088810b0b1426580250aee03840428177113a21744b7874b0aed0b160de8025085215dc07083530c9a00942bb80e1010a05dc44e8f3110ba25bc482892d04ba20244b68b410b121f1c1b1873e837b19240bb8c890a8e06f405f8577124a23fc3fe8857004a03840428749058905de012819f02ed193e21183531e0619362938311867e02220bbc64902ee0a4e54e80bf155505de02582ad057e05dc3cc86491e8202fa110c06b02f30374160404b82f20094025864f1c32023a025c0250f42108c53a804b052619346b08221131a15dc754815905c60bf4188886a8c9b012c1708784852700943d084230c1a19340128221009614b442e857702b23aa41718fa305260c44440464d8c9a22723d0c1790c9e023e32483171912023c2a3464f9d56012a326c8230097009402585330c9a2aec0de422182f22582025c2210c9e19344c081bd004a108c293857701c2012a326c64d0c9e00943abc42314e9012e02583e189960d4a025c33f1a260dd41f0804a8c9b05e42bb864d128640744a247539d12029c620464f8c9e067c012464f8c9e06f632481bd129d193e0bc8577128e193632480bf0c9a3fd2110c025044210f6293860e844300943ea819f884618420bcc02519aa00942148a9902f200942bb80e1010a25ba0bcc02519aa00942148a99033e15dc0bc8ea905c608847d1829384ba3cb20cfc02511de193c2bb8179004a03840428753033e26044848811126621847c68b410f8d067e01287530a4e193c0bc819f10ca0974012833f0aee132c50a8f2d12f61c2c0c1858909fa1dd43ab84de833f0bdc01281790c9e15dc3a98f8d0f8e2e4430c87bb0f9233a43d0884f0fb21adc50589bd06020bfc0a580a706360aa415182610526067c659868500262b6c354843c8f4326f450a85768ea700942bb80e1010a25bc0bc89730aee21743a5c905101224b43a4cb410f8e2c541b1c55706c5193e0bc8b91017e009466a894686c7385450a8e3d0e0e0d8c3964179804a05e466a889c82f33aac28a80250852193c44e874911420f740bc8d128e93009447780250a2a193c44e8527094a16bc79d8847004a0cfc45287e10aee2854265889f06021c2c3ba87090d96162427e85c30b8e153c2ab84df03062a7a327c02519aa193c7544721860e22ea327c2df0aee052c43e8025171625bc12b831b0e0e276c75a89728a8f192457b4515804a33540128b8b1059009628a802519811456012897089b30b842018f5c8803298470d42c58c9e02fc4a541a9814e2de2094c47511290096012857705ee35440948e210aee009417b8d5102520bf40d48849115e22dc16288b9091228fc51b88be858b15dc01282f71aa2151c0d482fd0252192464484d90e96107c51e8a4d058a22f20d4c1290a8e192464484d90e961d2428a8521147a15ac56b8f65080206a228ac64909963ca440386491e52052c17f825d0f421c8448888fd122a029c7968a150a2a31240c38709144e1a84072472184ba00f46b78721014e36d2390c25d0296254c402890312c6029c79685890e4214540c38acc8e971d2444d874b15ae11f423a8ea48e97132c5a14749883e11e476f860c89b302fc42b88971eca21dc0a58311814e32d2094c91905fa1d2c09484d90ea6192464482ff0e921f444e782fd117e256418889648fa3052c07085af0fa2203445d43119bb60c444bb480d9bb60b0409c82d505c62f5c43d47d184ae0c6c28a87090d42029c79680eb01ca062401c8905125a289c4aa47539112273c5098b431b72226a26cc6490252322426c41298c56208c094474b8a8e246444e8aa710b91d2620f8fa68a8f0bf441182e10a8d12560c4866908af15742aa873287db115c1f68c3e804b0094660802512e10d8e4d38afa83ef0b7c4f94025804a325c0fb4311869212240ac82bf058206bc061841b0e9e1d2c3a286750ea61d8407484b106c613aa0fbc02510ca15dc01281f7106e25a4648895d091219247e78921007a056440c890d12760d242818ed51dd61d9c6e4898111860f0c1e283cf0b02163c29081591aaa10e45de819b0e9e175c33a86cf048634aa0fbc025106e0c440fb86ab129d0c4601288651dd2009441b8577124219247e7895d03ee253c20f8a3d1302142401e84a5062222944c0850904ba00f440c890d12760c0417f84cb12f616243908cb3092a36a4694818f1dfa289c04d8f830d3a039a24ac6c70d96275c3ca8978862309746548c7083ef19240decfcf017d009641b8e21004a20dc2bb8ea9037a192454e87d105fa0c0417f8849115e22b43f288b7117200f40ac8c0909120d2428187490ece37241e283cf1ca106f60de8b910fa224f40fb901d1d1221645b487c683ef) (ReplayFast.packedGroup 6 0x27843e08d3d015a1932221c61d0c36110a326c5df0c9a0edc333464d81c20fd479f80af0c3a186c3268d3a8cf7224c3f0888f1132195c0678483162219ec3a780ad1b1226f43aa8d7486bf02441af873e8d37049c0968db28c9b2eb423480af02aa0984587435f82060be417d8657090619ec70a80ad014218c41af87af0e9e26f4505833511261f8444787551c9e35d21afc8011202226449482171c9e0cd40aa8a2a81231a6c2f385df0bca186c30e86e30206195432e859b06de0d7c048436f8caa16741a9859b0cae120c32e8889118222dc45988bd18ea0f6c37286ed0e8a27841fe8b4d115e0cc4214852d06dd024632b848302060be417d86df0c9a085c3d7874f14161be419a8d3d1126024210bc929042d1d2e05783350e93033c504469b8d360be439fce45116d1a6e08186e30cae1954241859d1f521a6c17d8127025a222445b80af07d636ca34dc69b0dc7040c45088bf015e195c4ac89bf09061b943a287ae8d37040c00a869b14051b7e00287e30f2e1a9e05787af1b7e26fa34dc6550b3a3ea432b84830f761d1481c86670cf61f9c595864d80de193233dc7c714161eec3a287af066a2262327c7c70f8226f433a8a1d063603a40ee860a8bc3281c6074293917e273c42441798cae127c06e4103820600540bc85e1052600543d589db158e23822f0c1790bc2193c0a5867b1aba18042f88ff112b2284c67888588cf7180432a859d1fe23572333c3b51bde24a2327c1031aa1193632b8655093e3e222f0c1791846181c3d589db158e1782323ce531a2e352452145e182f2308c30387a90e8a040c63c88a88887290c6c48d4882f3040c0bc80151aa2110c4af41798206354417885e1198a35440bc80e107ea13ce15f82c10cae195430786111b3a04f42798433094214b41c585a88bc30bc40bc861f1172056422f8547947228ba0bcc0e10cae127c0bc88b708870fac5c0410382060edc1da892907d602a42368ead0bbe370a1ffc2570ab217143c9879513b62874795860687bf17c43238dee873b0b5432b838f889629221b1c6890d0a1d6c14b84970c3a1cd2081c14b02050d7e1c7838c85272d3c30342179202200452141d588d20e8a02ec05d046e17142e1835f07a9040e08180a908da07541f58c0f0e8230fc13287430ce6157430e8021018604b406789bd0f820f7c68b831a83ab11b4054836302060b2400a822d042e0a4c132812d03a9085e081822d04aa11b41648801042e0e740968264842f08b423680a90f8e1adc08e81230256085c34286a908861d021efc2c111590e76050839d0747157431c439d849e095412b8e53170e0e7468b8815139e1f621cec90b139e213a1bec5f1121d0a4e2f982fb0c0e1ea43da87ab0e8a19d44dd89db1a0a02841498be91a7e18e41cd8d1685270954335875f002a117c23484971a2e1ebc480410382061c1c149822d0635040e23680a91376303c23686b1023a040c5808878852711b4054829306c70c6c38383519376276c62d429384ca008423680a905261f1c3e086750d6e19cc075812307fe01ec004839d1b190a4e132802108da02a4501863917121d0c33a86b701d6048c03d800907463632132c6a70bca365a0eac46d01520c5437f81d50d3e3414075807b0d11084e24c837d07ad07564ed80a1137618cc31c8be71a7e186c1cd8666815b11a471c40a18c3a3dba048c88f1485007e4d282650fe21b8a00cccad1661005600a80250bda181c3da86751ad616c406182fd1b21005601285ed015a005400c82f711b63f4446b401985260b2405081d3004a17b430387ab13761ed435b8675141626f40a580a90b62075418d8d0501d60bf418082ff00f60d4410980910032224c342801f0d5219ec6074019804a17b430387ab137602a467987b50cea052c68286b714161ea43e48c7500321a6a109c0a902360474109844f166232ba1a8c0250bda181c3d589bb015233cc3da86750296341435b8a0b002a24cc34d88a083ab00942f686070f5626ec3da8675141626f400a814b01520c6c68280eb06020bfc03d8265134a1b7c1b18892814300942f686070f6a26f400a835103aa028401285ed0c0e1eac4dd87b50cea052c05482f71a0a33cc44588cd1762212a0eac14b05ee0c6c0ea884a81430bac17b80a086a30f7c14980250bda181c3d589bb0f6a19d44de814b01520c6c68280eb00f6151c423885306a1151e01285ed0c0e1ed433a80a9029603ac4de831b1416093c0ec8b3110d10f7e1718293004a17b430387ab13761ed433a89bd029602a418d8d0501d601ec543801512660d44450429385c200942f686070f6a1adc0a580a91d4e040c6e7811c81432a1c46d4093837a00546a380930bc206f2049c0250bda024c149893b121a206443280a1208e2292050c2fd0142230a1b1c0b5140a0d8a145c4d50719024e012828b0a8e17b404982fd1ad617b446183df142625744908be112f5151e2a381bd002a20f42f0cfd1051502de2bb80b703220aa22bbce7d0cc5151e14988408a2b02d434844ef964600921fdc0b507c30a3c34841bd928e1924782828b05ee06f441c83e1004a17b400a8809120a24b44b7889d07f624641ef904710b90fee01285ed0c0e1ed43d4892d120a2024473885d14262554277896c87c3266c46b43638bc20fea162c44f17a225ca149cd6b0049)) (q (ReplayFast.packedGroup 6 0x153c00a88b515ae14a445f860d1b7a095c21188b91a4e22bc38583cd0eea0df239ec2a3013615da37ec707134e1b8a33dc94f0cf625a2221ce530ab218e431884430742086c10f817104011b8e4e0818913820644712467b9b3636f2333c2f1117518b645a88b91b7a14a445d46138cae195424185811bf5178612b8edb0b8517163a489be824b049406c45b19a5207940db8a268b47277431c454981523a3a219c6090f52275c4cc43b3851a0a3c454437d8432171218cc9351632158c4b742ed8a8a0e32165c48306f90886214861080bb14b430740518442073a00cc5290f05005600a805d0032262418b854905960c6402882c918da0bb2028c319002a0064028814b0596229c3a588c5015201744c488e105c6221c0a58cb51dca219a18cc019002a0b2c45380a900a20fac02e89890c82113c78e8baf0e860a3c35b88e106320eca165c549002a0b2c02e80191312168c31d843305c21184470896b05e2231416086110c1e0afc061842909ee06bc2d889230d4619c44ba8e2115ae219c30989828b470fd40708f0a8a9302a40a5801500a2017400c89890c7e18f42278433114e1d2c5c288c50d3e1e52219c0a9002a014400c805d13120b8447082f1118a0b0406185e10b610dbe57182be859f0a3c5d742cb80a2005400c89870596229c0a5836e8597014400c8015130e17c402e8989029610cc17082eb11c2221c07989830596113c56b8974859701441f585f10152303c39d87430d6e0ecc16782cb13f510ce0548019002a261c00a805d003226240288641089e2b7c60743b3829602a408e4051802a257c00cc3b300a2006432b84831ffd00660708ec300a2006431683b30cce10cc32b44ad80f6093c3944433917219743d086550a8618f425a86108767052c02884331aa2314c3768769167a0a3c17a82f30b460ad43168657090615245d28f9908c2321425683b300fa03622a4cd5118a61bb459e82b50caa195c18b89530cba127c4018929015e03942a4838d0cf621e423d857b0c7919ee14f820b0cf60e342a182ed0c7d169610582ec8a93150c2d2863d00da113c0378c8501b110ce316801900a202bc1fa80e10296040c171854910f210cc65a88588dbf1d8c25745498caa152432e867b0719168e2d18d510d370bc445b45a38296168c45b467b9faa255232fcc350719168e02883350dda1da432b84831442254c028833513621c2418d862d0caa0c5c33d89591d420b8c58687968033052c2d1805106de00621efc57107190dbe3a58b91015e0dbc32f83b5076e0f7a132c38f05ad006648580510b461d2c0578b9107d609941b780150d361a7c35089a713761c2463a8c5315160c6c00c822d0dfa0c5234dc5a300a202bc07280c30e960b0446045a38296256c494880100a2168c32f467b8b3619ea32fc0af1722005432f41799bf200e40bc462d8296014402e869b118602bc31683eb17221b7a34dc0510c5a199e19a8c650dc9197e3038691152e1ed4147822d0cea02b47368b8e8c5b01744ae45a3851a18b2279c5c7185612c20bcc7ff0931014632f83eb02f2014427988a30b461b8c44d44f38cbe05e402883eb07ea038432b84830b46226c0ac84330152199c56a84f3113e030c2fd8db28ccf3cec5188d2689e7197c0bc805101c20fd433388890b4610cc56a84f28867183c30885330865168e32f817900a2195c24183eb0cba052c054869b1b6617ec2d1889e8d37197c0bc80510cba1a6c2d1c5a3112a3f5444e469b8cbe05e402886671112030c75d84f389e60b1a333c69b0cbd040e32a86410e7a374c31f8543071902162a5823f0b51014602880e11d85014604283eb0cae19540818d5105e60bd417888ad0fca052c2d8869f1376326c45c865d00a1040e75382e105a6112c6e98102810b0fac06786570906199c04288b88ccf033c32a865d0fa1014633382eb10d602a445886b10faa113c23d8123023a22cc028805702123fca3eac63d0a861e823e8c5490f4322cc7ea88ba89e736747a841798cbe13cc0bc479596ca16c23c2c1551a611cfe0cd897289e713cc2f883eb029602a436f46e395ba29a464d46df8cae120c5b28db289e7017446180cf16de2b720bcc65f0dbe01744c280e102f20fd425284f282f30b040bc89688dbf0174461869b819e195c24187af16b61d3a32fc65f05e2038476188b68cf719741c6857114c5199e6e9863f0a8622ca32fc8991aa201744ae864d85c20b4c32a8dd30c82152c60c838c8207152c1c6405d802a01740818091114d18b605786908a8f187c2a3446980121ca21b7d039194232ea1afc5a90ca90996098869a815b049c67f409188da2eb202ec05d16ca099202ec05d0206024444480af08da2f22048c05d020617cc30387b514160cd444c80cf14720df202ec10300ba0bcc17a82f11112314c4d887c1051e02bc05687e5115a22c456280a108d2024470a8d891a6e290a048c8bf116e0fac1b7405d8206017405686570122120c44d815908be360c44c40ad9112387445c40919c3a0cd4372874518c6254a02ec09106be187430d85e50bbe179c25281030cce222445888ad0fca02bc63a86570dca1bb437589b1116e120c3a28b3d13c21dd43e08a8b181e02b434d862d0c9a197c6c4873700b9199e30e861b0bbe179c08182f905f619ec19a86e50dda26c43788745167a) (ReplayFast.packedGroup 6 0x21dc0708b47020a252c2ac86310c3e0b0432a8ea311a1046617a83a6820b00544a7814b002a21dc4a185f10c0e1eac4ed8e530f6a19d43d4874501c22d1c5ca88ff0ffa249454b8255048e0b0450982bf018604e44a481af01ca03a4005810511a2187c17a8631095a157410a834902ea1242082cc3d04120b5a03ac021002a253c43b88ff0ffa249418b88b50be601d474f82f1020a051c30382f90f6a1eac26e89bd0db6276c3688442820b005445a85f301e501d600a88b50be6253c43b86070f56276c729814b0be600544a186070f6a19d43d480cf12961ff44928649159603940748255048e0bec005866b095a1e3c2ca8ad512920d2427f876e806717cc0ac8acb0c0e09543d589db1605008603a885d00ea00cc010801510ae15e47eb8dbb17b5040e23a885480eb331401080330c9a01d408c81291c42376c6dc814b020635441478961014e05e422782a3173a32dc376807b049a1ad43b48123020a33f45b0846882f316bc320863d044608945ce802f03d6070c652865482070b8c0814129806633140108075023219347268d51076604a40a581f702f218f46dd844f08fa0e3429d869b014e19ec45687e511620a8c65b86ed049a098435a8769020a26543f6417980ea331401080330c9a0464726812903ee052c1d98d510a9e15ec2b4838d08721a6c053867b115a1f9445882a3196e2e7437689b1049a098435a8769132a0bd452186550cae189c2c084830a8237e416687290012046a094c41f136a08842bc8fa68233193409481191aa23aec352812983420bac3088403055504661718d991f76374c3208569025101d60108033198a01d4200864d02f222fc4ac814b023105e62b9852f04f218f46dd85d508fa3f6203accc5004200cc56c8a2c804329e475c837d198a008420f814b084601d40bc88c3117228e41b7417980ea029c0a5828d137e17145ce89b112ba2004494890112a6245401c87090f822c0c18d402180ea33141be8eef02f214a40a58a4b03ee029c01041f7814e07da294c2210c1a14a45234021804222ea26cc0cf12b907de0a588b90b8a254a010c28d0042168c4ae417980ea05de14f81768043056426c89bf0042033c4d88959125224047cf40759d7200cc03a81791aa21a9404b8a7c82f301d404b837d00663664452889911123314309889b08ce22640a585ff198a0be42dd8423112207dc450865715aa120c44f84af069205e43b045bb85f2331477788a103ee22446c2889c83ef119c0a5888f0fc23afc5b085570aa21db444e89bd09960c6c7c0889f0b6a16ec6a78dfa80eb00cc03a881b118607dc4524075998a01d43558d508d63119c5b046ab9c42199a352c2f111111a2e266889c80eb33141be80330416366444487e11126223c44c814b0c26226c6d884670d3e1a8435889db0e121d9417d81230c720c6c4c9807505f2393c4d24613911236f420f82211c8213dc309464d802a235226cca09137d0dbe05384671e4e1b7a0fbc2f103ee354219cc0a7137d0a4e38b8338806700cc14987db06dd0a4e662837d006638846dc8e190c1e13dc200887d04ae25847df870b0eea0a4c48c4401968e315a1bec01511ca331210fcac513c6277a019c0331092052c10f886510b23e943268119108d0a4e1e68fb4843f00cc4228863002a215c10f82570ab22f7c383870b13b61dd431c846710b636f427b868a843f218c424801510ae2184713885110b23ec456a885f069205e43b0821f083e216c51c8e0e843f33944304179819e1d1451c841a806700cc10f8293080213640bc886b11761334792837c82f3052c0bc8879023221a20bcc14b0c9205e435284230d563efc33d870d1f422242352c60d0a661a92355c14b083e046444d46a58296183472084f70232184e4488613113d05e644c88011252029c3528179122a1d5c4aa46a592a61aac4aa44d99bb6183c6dc84d91c323ea427b8fa510d622bc45b88bd1172095c1a483cd04322912200c14b002a22d44a18fa50802046444b44d989b21842149c293043d19ee053828d0d4a36c2316cfd70ad62b5c6dd8e8285270a4c4e78ddb0c1e3e1c27b8533123a184c4ac421f8066220c460821f0c5a259c7df87090d4219ec45180a71b62256a0bccfbf0e121a846d8870d0ed2052c5b0845502f119ee31689671f7e1c2435088c112b636c417880971aa20b8479c41799bf203ac67782f902f118b600a894d141a25c210fc14b1182087c451828d014e256c2d1c0cf1bb9087e00a894d12fe087c46082e11f49087e7308fd28067331410f80330b4622144618fbf0e121a8431688a5014e36c44ae462d9f7e1c2435088c312e606944ae8e0d1b61168e23385a310d6119c2d1887510e21f743168869051a029c1518f2713621c1c7ce462d88ce168c00a887702b20c5c0708e1910e63f945b08ebf0ec21db44eb89bd10fa349c65f84cb0b7616d40d784e91d39168e2ac85a31f7d00ce00a867b002a18b400a803310ee36e443d40338daa15640a5825706361c1c4ed86391e5638646dc8917120624ac4028953019e0be417d80328dab00544a2860f1bb623bc27b89491286184c489421f998a340c4e78d468233033c1468dde8067052c18d87090d421c1c36a87050de22e7c0728c070066026408c8685052e000c7be821e8e931cb430e8e368e7b1efc39e437d8c7a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ed418082ff0522282c33a82a91ea603aa0d4c14d03510d8e2f784ff06920d8a059c1b91345026e04d80b288af012428f81f08887394c0ea80a10e5910ee0c2818d136d0a9631281fd0d75075e06780af051a2e4439d87430de21d14505867505762f9415280e701ca02b41198e31001a01e4394805f06921b140eb425f9722354a125c24b04be1a22201c4671c3d1006296861687ff2a0c267896e81af0aec09680d687ab0be417d836d9c2a38f47bc8a431b12264219dc36d080d0bae1758aa48517101c19d828a83af075c76543b9802e38921dbc5f70e8a1f245fe43b584be07921d3c18b03c10e1e290862d14790df62818c5486df2b5c4784363819e3b02197cdbf1c8d0c560a6900a859b0f345bf429784be092c5214269888e0e32132c4890835014602882be846302a46d84223870e0e2c2be4217870e0e2c2bf421387d6347420a80d10e39034e20b841501a60e02106c651045a37aa0eec46704d104963d9876902b212bc0988cfd0f6a19d468286890eb612cc3d589db0f521d1424c85f10d121bfc31c8633072a186c30f8a43062a033c0bc411f82b2119c10b8bd11a4e08b408f87a90f6a1eac3d987450cea276c3b48d05175238f431c86331c1e12cc67e83950bca186c098808314861a24595832d0eb62e9a08fc11f0416085c693822d08ce2f440ac86070c162b742ef87fb1d161f1c3e283b7026219d43b48d050966020c2df89a50d121a0c561875b0e6e084a08fc2171a4e08b42338bd102b2049412a81dd0c0e2b742f185df0be61fec74587bb0f8e0edc09886fb0cea1adc682868916561d6c24c844105a2083408f41dd842e349c092825502b24134116846717a218ac3da87ab0f6619d44ed87691a0a2ea471e86391ca6383c67e855d02622cac3238d1b056a00cc4274125842e349c116846702b21f744388875024a1eac3d989db0ed238f431c86331c1e12cc1ca861b02623d7a092c875042e349c23381590c0e182c56e85ef0be61fec43f886b0f8e1f1433a8769142612cc422808303ba193c092809901d5085e383870913b628743fd860681fb39a407e420f80522c2a0fbc2f114b5070e20e840a8303394c43e41558a0216aa0a3c0bb0842040208cc5f113a104160938fca80eb0ee478785948067008403a8033110a230c4b48159020900ce0108075006621ac45c8c230c0e1ed44de8d27048e09540ac88b10fca22b43d587b313b61da40a388a91b4204620a3c8b10fca19241648b2b026227ba019c02100ea19242f986070f56276c3da89bd0066051c3ee887110ea3e6c43d41478be6181c3da867500661f7443a887910f6033c0ac81f6806717cc30382fb0f56276c3d4874505f204bc0a385f30c0e1ecc3b487b50cea1ea43a2815919fa3414019832d065e265c4804147920620144a980cf034104be0aa8f2282530604132407580ea230c4428021029604164ae85f30c0e1ed433a89bd0f521d1437880cf1032243449d80f3063603a4072898104aa091c00582fb0d0e1a14256829705762b544bd8349037610641f9866280eb00846118075020a1f74438887510d621a443c828d019e1a4430380ab0f521ed43788a0b0cea0aec4e082f905f605bc71281550f0a07da082cc23094a19240948105115a1f944588889117e095c2ac80f30f0a181c0a387b50f561ec40978b2b046208dc50586db13b61dd410d85c307fe088431c83a10a0a1ce41ea41058386051c0aa821702aa051c18b880112b23a84494890111322abc08282f90df904a6611864902521f944588889116e181c09788bb0a4a052c10742218e7a0644714420f8c0e1ed433a8a0b0f521d1454b824304aa091c595812d026203a420b802f0bd22802094cc23094a1924094814702aa083c10bc0cf0c0e1ea43d586f10e8a276c0bc82f903421f841468b34841f200449489011132181c3da8a0b05f21b8a094cc23094a192409480cf0c0e2b2c3d487b50f56095412387450cea276c68282fb02f206860d083b5076e106a0bcc32d065e1062094cc23100224a448088990c0e2b2c3da8255048e282c17d86e280eb008403a8c23094a1924094820f10d6220443c80cf0f0a052c30382f90f56276c3d4874510ea21c43ee8acb05f61a243ad81790c6238f4727420f894a19240a58c23038603cc45f41c38c0e1ea43da87ab0e8a26f44ed82f90636095c12a82fb1022242449981c312b104a62d78021184604a43ee887510d621e406786070f6a19d40a581f781d22b2c03d82f905f62692094c0210252052c30f8c2305e222b43f288b10c0e2a5c3d58255048e276c17a86310cd6153c22b88bb0872069429284cd0682137a094c14b0251070e06781a18d1219ac3ad81790c6618c422b83f10876105a0bcc5e50c3a125c20b41298042308c55e8e530c9204a43f288b1116e181c54b87a90f6a1ec41218255048e1d1433a8b2b025a04c405680e9082e002c01785e90bca18cc318846f042a083c6a688bb0d1e06942928e6e825300846118abd1e460be417d8e53094a1924094854f0aba38f469c81a50a4a133426f865d068104a661186310c72179c2f2861d0c0e1ea43d587450f6a308c33a86f91a7a11bc10b80cf083203940748417065a0ed40058362820b0bc417c831b09ba0bec0aa86d10dc61b5c2214075804200544a789430be2181c3d589db00ea) (ReplayFast.packedGroup 6 0x200c21287f7000a1e9c01580270fe61fe400e802911a604643ef89ed03121f6c405866901ee07ac0f8813f050613dc2898993102635944ca83491a661cca08cc2e90c82374c38840b38d5601f43f1828d0d2217cc30387b514160a8400b818303461eac4ed87a913ae04940198803084a1fdc00287a70056119c71e88d30c7206ec53880b3030e05bc3ed8119101609d459b880e81671aac2f986070f6a282c14682a10d22005c3d589db1c7a234c233863903761ea44eb87f3003a02cc0c941bb8fe61fe400e849483471aac03e87e3100600143d38a5d05f606ec0f7881b003a1fcc3fc86ab0be6181c3da8a0b05e20bec4de87b30ed21adc0a988311326119c0d141ef80ce0184034801d0fe61fe4355828d0be6181c3da8a0b05420bc43f582f905c61f7c469815a837700cc35585f30c0e1ea44eb8125100610943fb81bb0fb602ce05986fc837700143d386ab00fa1f8c2f98607024a00cc4018a5d0f661c943d589db0f6a282c4de828d084a1fdc0dd881b0542060c41881d30d5600ac01387f30ff200741218b0303de09841e7807b09ee204c1b485190e9506ee0028a5d00fa1f8c40187a70c821aac2f9860705f61ecc3b487b50d6e282c4de87f30ff2007422781531062264c17881a391a619f20b5ca7107ee202a03ec07d006602ec0abc06700c2009c014816b01ed01f601980bb024a10943fb80050f4e1aac2f9802b004e00a407b81570dc20c743e08a1d0c0613dc5f8807d03dd055e5bb80338066200a0aac03d18a101f628585ab101500ce35585f3000a1e8c30387b50cea1e9c01980971b6100ce00286ab0be61e9c3d186070f6a19d40678033029a03a2021c0cf0be60aec11981b9070100ce37e880b000a1e8c35585f30c0e1ea437880cf0c02049421b84350f4e1d143e487b50cea083c3c08043132e00cc20b848b09060d543d9876913ae1fe419f8155046606e43ed851f0e52055c03e8b070965055600287810d56196c4fa40338d5617cc15a802b000a13dc28084f90f06138c3ed8813067e0aec0d1828d0fc6398c0aa803314b9010e35585f3000a1e9c30387a90de21ed433a8355019e1ecc3b485e907e60aec0dd848b0086055c074807d0966113c3168782808708cc35585f30c0e1ed433a87f30ff200743418677029a0394074800b1392010a0ddc6ab0be6181c3d486f10bd2033c15d823307e600143d387450f56276c3da867506aa1ecc3b4841b0dfa138c0dc81bb0fb608c424283bd0a3e039c07480ab09c9147e35585f30c0e1eac4ed87b50cea002c00680e5156e13960ac87e310161fbc3708da2890b1fcc00e80ad020a002c7b8423182ae320a107c3550d56033c2448265082e0c3418785e90bca0aec6bd84e50b02203c1c08bf71e26147c3ed4125824a1aac2f98005041e1e8c30387b50cea1e9c40180970e25049640182310d5617cc002820f0f46181c3d987690f6a19d43d3806900ce01840678717124e1b5c0ac8a1701ca03a425784b3090a01f4355806900ce018417882f90fd6049440d8de90e391b5e00287a7041e1e8c11887ef0dae1f8c3b687810d5617cc30387a9019e1d143ca85e51472105a3cac0050f4e083c3d182310dae1f8c3b6878100c201a40338717124e1e5425086568f2b1aac2f986070f56276c6f4863310351db635585f30c0e1ea437880cf051a0aec11987b30ed21f243a287f3003a1224132830f0956105c2f283f11af61604272880f0e562fdc2c288130a1e202a36bc0050d5617cc30387ab13b61e9c36b86e1800a0b641738a5b1752206a36bc06100d2019c38b8927000a1aac2f986070f56276c3d386d70dc2206a3a5c3491ac91b86034806700c22ea437087ea8daf1b5c4054717800a083c3d187170f4d1cf63b5856710151c5e00286ab0be6181c3d487450f5e12246318780846300143d3820f0f461aac2f9860710061c5c04b844f0f6a19d420582310f311c76033810f014e3a9c3f147178f6a19d4389cdb10d551bfe40980f30fbd083e00286ff0f321e9c35585f3041e025c23086070f5626ec60788028dff1b7c37f40bf827e02fa37fc6ab0fc60a3437f86908e2311d4326876a8dff025c10746fd901e1b8e265880a8dbf02ec107415589ee15ac26584df02aa359236bc2e70c7e19046e9856708ea1daa36ac0bb1b451aee05386908d6328dc40546ab98761f9a352c4f91e9d1a6e3cf87ba8cf711b45c2465d9e4e1eaa327cb611afe2d5a326c2e91de5191e1e68e751cca122423284b11da205142c6820d0b8d18b619f840e8c27054c35845e385d229922efc25d106117160c58bfa87db18741f645bf8ab22df22ddc25d1a4e2cec74a45a385ba19022cac28f05a103be6f680ee8ae7269457d86868a830a8c14882a91722056407280eb152e04b403d800d1f8914a65c88606895b0be482743d58f56276c3da89bd07a90e4630389f10f5506d61ee841d1a25032e0a48f108063033c2f98d1f01961edc0738031036a10642f483f31ee906d61a683810e3206d472140cb81960504072436188ce2f3a19bc6110c1e10bc29a400f88c217cc05486070f6a1eac3d9867513761da407580e514de332c25784ad06c201f4065800f07220cdc38987110d060c3424c44dd8be626ba256c46116f5124623c8a5481270054049411382263eb2234c14b014e2e445918691152e)) (q (ReplayFast.packedGroup 6 0xb4013861506e214b41f440338922001424a8429085a1e5c3be802b8f4600cc3bf802b0f05128e0028782892f29d43c144958c22124600e8816866f138419b448589c21532042c4e10109115e28d8d6480a31384028443f88ae359221bc4e1194910d65b98d64869f13841a7423d89c208f21fbcb1f1ac90f666348d64877b13847d5439d9f5e35920e6c1cd1ac90e3e7a18d6486eb1384798423b89c208ea1b9cdd51ac90d8e6ed8d6486bf2b546b243539642359219ec4e117e507160e28d648397072c6b2433b8b3e3592189c5a71ac908a62cc8d64838f071c6b2420f89c214d2104c5191ac907de2898d6483e314746b241ef89c214da0f5c5171ac9073e27081ce83a313842d441c389c207420ddc4f51ac906d62ce8d64834713c46b241a189c2135a0b5c4d11ac9055e2708352828f13842d6412f933a3592092c50f1ac9046651a8d6481671f6c405802b80561aaa019c01d0066205a021c01d0c1e205a014c01d102e00a43ed80339c42202a014c6e300b600140148a5d00d20e242d4801d004a19543c040298052202a015ceeb184d00a6014805b071201a4265835e8053016c409801d102e00ac014880f0a22202a014c01d102e00cc3eb80290fee149c4054033803a205c355880b0a4e00cc3fb402b80b6204c034838909461aac016802b000a13d46b280b30fee010c014c81f003a205c013800500522ad43d38ed5100502ce40586ab00d2016c1c484a3005a00ac27a8d650372207c4098589016617e400e8817004e001419e837306ea0f6421784e90f4e200c3d187790eee1dcc33a86f90e9a1f3c10740b3805a00ac27b84fd09ea203a050c5030df9016e00e86b1102d010e3d180339dd6200a018c18b0a022fea00ec0430d56001417e87810caa0184018838900b61aac021801d0fc600141468691014e1f5c0138029012e00cc03480670be6181c3da8a0b159e249c21080f9027e2b2c12182fd0f020a840c1854b0a86166c11486fe806300cc355801d0fc60a3402180050d22025c2f9860705fa1e04030806900ce1ed45058acf124e029c3eb842100621f2c3b58477081501f61e885c680871fbc355801d0fc60a340198691012e01a40338061004e00a405a80a7124e1f5c2108a8c803b0184034806700fa249c019801d0fae108436f403180ce157a00ec6ab0be600c430387ab13b61ed433a87a90e8a200c030806900ce00cc25287f3003a033c17887eb0142206c02182df05f61f7c17c812f05fa0682021c0310d5617cc30387b50cea200c067804281430b84021c14b1f920aba018c06100d2019c03e892700661fbc0188491103500c63f7804310061aac002802700660184034806700fa249c09287a3019e02cc3d486f1094a17cc01880a10bce186421f82bb026208cc24b83130e021d7a050c06700c201a401887eb000a02cc3d589db0c6618c40b588030d560014013803300c201a4033807d124e04943d180cf01661ed433a802d00561564409880b036a398c3fb87db0f6e00f408a80e880631aac01984a501661eac4ed800500860284183861f00621e02050c6ab0fe61fe400282d905ca296c3ef83070c3e0c147298e3d0c66125c23786608087200c3558005004e00cc030806900ce01f449381250f46033c05987ab13b61ed433a87a90e8a1bc425285f300561fcc00e80430c92105c2f485e5057608cc05082d905ca296c3ef83051ee60684409880b0196398c3ed40a18166010c3d589db0142187c018c6330062113c08c4031901e2b540188812824b059c0a340318c3e02cc3d589db0f6a19d43d487450de2200c030806900ce01f449386ab0056009c3f987f9003a00147b98a71101629fc5b387db012e02ec0184119864600cc05987b50cea1ea4401806100d2019c03e89270d56001409f81670f46033c1b180e50fee025c0e140a180d2019c030839d0fd5010e05987a90f92200c030806900ce01f449380330d5617cc300802b004e001440f83070c321fac328830f05b20b541698c33071e2cbc1048a7f0fb6010c050403180621e8a021c6ab01661ed433a87a90e8a1bc401985f3000a04fc0b387a3019e105c20d80cb01d217a401e8042814316044f588130b12203c5fb84cb0a72107419d84c080fb200c002807d01421fbc05982d905ce1eac52d8d5b1035028601986ab0be6181c03e8125103604643fb87ab13b602844dd87b5137a1fcc3fc801d07aa280c747846d0c36025c549863906660e1440584ad0b560ac2092c6ab000a0b840fb407d80fa206c019863f0c82374c239873c80fb001403e8a5d00661aac2f9860702321fdc3d589db0f6a26f43f987f9003a0f54501846d17d2028431c861b0666202c1c28a59095a1f6a08cc0150fae1aac01680270fe61fe400e842b07aa11b44098be907ba365203ec0b30f5626ec03e40b395e21aaa03ec0b30fae00cc0b38027005203dc04b83eb07f23a3c03e40b387d61aac2f9860701521eac4dd854907f201f66e7881a8067001403e87990d5617cc30387b5141600cc56787e2806700143d386ab0be6181c3d589db01661b840198125055e03d419140b3800a01f43cc87a708c21aac2f986070f5626ec01980b307f2025c0ab40b387d6200a03ec6ab00fa1f8c14686910be6181c3da8a0b0542005c0c180970166206c0d187b30ed21ea44eb81250066) (ReplayFast.packedGroup 6 0x4023e8c50516ea39922d5cbcb05ce1f44410885710ba02ec2d582aa8fa30b9c6b383588f9f020425543998ed21c941e68e7b0b1a0e641b547cb891233e403fc48900fd1efe191816101ea0c8232dc42d0c2905260d881490cb6026407481410d991ee613d810089c3138431f47af97222e6a1dac03707691e9e0538b9108da310a3d2c28d0d751e867f185e28f3f14f426b479987ba2942007c0a912ea005447d881d05ce18fc52a8dd30ace113c4a08c0f001e11ca088c53107ba0de205bc6850221028e05180b68f2f06442bb479588f218f23c0c5890edd135e27f84d6824f18143da89bd024d1dfe50e8b1687cf126c1f3470f8e1e41323bec47b0c791dce29984290c291db607a83268ed7297c002475f820e042437e44d182c2134226ec61f0a0e13723aec16102d2010a3aacc450ca11d3636f8aa88e970f741bb47498936195a39ec167064d1cce4d68ba88a6b14c429a472d88ce2f1a2ebc39f0a7a0e1219dc33b0bad125603184948e5302ec07d471d87ba14760b481610a391676238898e85170a2c00340af9306005447d80af150a221a057c01511f602bc45382e7205a18fa057cb99015e062c5c88dca846f029c2ce41278636049c2ac87ab0f62276c3ba85c3046e0db238bc009072e0162389c5f1157e270a388c41f0c191c063ae8748895b1d7425641498eba05222b9c75d0ae511a63ae84688c8f1d7432343d58eba0f52007c75d001d00763ae801c805b1d7401640ef8eba03ba2a0c75d0a81075e3ae81d684971d7412544438eba110a14bc75d052d08363ae820c8dff1d74658436d8eba0db221dc75d087516c63ae85b08dfb1d744db401f8eba007a01dc75d0075056e3ae815a8df31d7468b46e38eba269206cc75d01b111763ae845c8dc31d746f546df8eba239a36bc75d2085098e3ae82628d9b1d744e446c18eba3892346c75d0d191ac63ae8c928d571d746b646898eba3462062c75d01891a1e3ae8a42870b1d741c246858eba1d52341c75d0e6519ae3ae866a8cfb1d7434446798eba1a1202fc75d00bd19863ae86828cb71d74630462d8eba1cb22ffc75d0d0d17e63ae87b88bcf1d7459545ad8eba1ca22d4c3db0991169e0b384c28b3f02bc36682a68b3b094c0c586cd1ec10fde1fb83228b33233c257455f82c2010a2a6c4710719152e23d852c8a7311ec3214537885a184229ac3dd0bb914b6239838c8a5711e4320451f897e132409b81690a3b010c030833b0bb5146e2158167099108a623982290719003e0a6800e842717fc10945198bea232a069c5ff01a5055628181548047008c36045178bf63dfa278c5fb169109962fb8264894b14c4278447f894a11fa1f2c4a507c9128625284a0898f131c6a244c189823512262c4c51a89130e2618d44897f12fc6a244c9899235120b2c1651a8905a60b48d4482bf057c6a2416182c23512239c4731a8911c62388d4482cf059c6a244bb89763512215c42b1a8912f625e8d4487c70f8c6a243dd87ba351225cc4b91a8912de25b8d44893f127c6a2449d893a351224dc49b1a890f6e1ed8d4488ef11dc6a2447b88f6351225ac4b51a8910862108d4488f311e46a2442d885a351220fc41f1a89107620e8d44845308a4592451385ba14461418320885310a46a2450f8b46354227ac115054500fe33c803e89e30a0c5db44e999fa361c2318e3489cb00945cb44e3878a118c25944e19ba619042b48fe089ab135400342cd85b60b3226bcb491dc61ea2268c06d0641070e12081c2899714c439844ad8e5e079401b8686874711bc1d144a381fe03ec017809703f2077a24bcc5d0739125606d804e8923074c010443d85ce0ab468781aa87ef0c840ae806087d31c2450e8e5900090f9e0da86528773121416942859352181211cc4cd0509052607580e7029227da097c1c7025e0b0c0178ca6811708e404543a785ba0c821cec253074d0d4e61b80f4868b07b40e28042862b032407342cd86460c840ae806c8513122418a4281961a001a002c00507ed09fe0028e2284f700145ff4271800a0e720e6c005039903d600282808117001404540b3800a0d4a050c00504e101b6002827a80d3001413f4067800a0f9a030c0051639016e00289d280870014036403388da18e2016c7b50f56282c4ed89c1137e1ee40c8809f0aed00ae2338bec803b2e4400e82550a5500a6147802783162cca00ec28f1722181c3da8a0b0542062434882f505e60ee2003c005000d006623680b500320a9c37689b11d3500662f385e917050016002801d09220064021401d800a124400e80270efa108c24b4027803a00143cb849113b200aa00ec005005a1e8c030806900ce249c013877d00521e5c24880050efe1aac2ff86fd069200745418a370f05007635581b9003a001452e80250f0200cc3d380a102a6118432a8b610b0238cc3b04029800a00cc3d3806100d2019c493802d0f46009c3be86ab00b61e0c3cb802914f60a3470b40298922010c30884910a4201a403082af14d603d41444027892200a42178617004e149c1a2405b8166001402d877e81671aac002828d052a29ec16c8d5080b701840348067124e001401987a700b629ec70b879680b700cc00287a701420b6417382e51aa21e94538861f00b60b34541402d800a1e5c00280b30efa124421e84a2804f00cc248802900c2))) (q (q (ReplayFast.packedGroup 6 0xc1c0818011001217cc01a86030f661da400d80730fca236c01d820900821f6c0c18bfb111501ce4158829104220f416e8283017e0c9200dc5f3006a180c3d9876902060c341878489003500d618380351aa1010614189f9165a0d1201ac2fd02062f2c24482fd020600d42f986070f521d14551801100120c1c0c1804115ca2b9c83486f10a2601cc3eb807706aa359c7f54077830613dc48e843f0e6206bc437850d0f5e06440c48f770ef501ce24482fd020600d42f986070f521d14551801100120c1c0c1804115ca2b9c83486f109ee1414039889d03062464024843f0e6206bc0e282750f5e09ec43e80c301fe06440c484250426251a039c1031acd015616e8a3b13723e8a020ce1b1096231c1598a5a8077212c463851111b500d6081830d061e12242f986070f521ecc3a287c90ed22a8c83480351af617943118621082a00ec02c8ed1069a1c64232868480770e04370835b008100d62f984890c0e1ea43a2906915461ecc3b48103061a0c3c01d80730a0a00d41c08bbd00a900d62f986070f661da4244830f061a040c01d80730b6e00d2039c4890f521d148348aa30b261e3c335807300ed02e620989fa80ef1ecc3b4803480e71e3c33587890e361cac1e78dfe80b31f3c257403b8c9617cc24486070f521d1415b87b514161eac004801102060c1c17e85850e6a0fac15086d50b561f5a004c103061a0c3c18382fd091217cc30387a90f6a1ecc3a287c914161b6c3b49069056e0024283850b00b2198402f80d30e6e1e342f28d7b0b2600ec1bf853f07ae12ac258844f022e13d4039821d1a0219143ed80d5111501ce0ed811a80b3002428585f30c0e1ea43a28aa30f661da43da86cf0db61f24081830d060e0bf4244807f1cb601646bd85e50c46188420b841505720d340ef87190da21a141c983cb00e612ac227839f00ed01662f986070f661da424480090f521d1415b87b50d9e1b6c3e4864b13f60fc42448e5b00fe17cc08184f70b0204840ef8507061a0c1c17e805906fe0e4c1e5859300e612ac3c3844f073e1b4403bc0b9023606141004059891201fc2f981030c96141c55182fd201e14fc29e8059010201dc257844f023504860d782b91bc206ea08dc21b0173359c62788f1191a21f202cc489006900262f986070f661da4081830d061e1224004801b80360f4c01a401b89121ea43a2906915461ecc3b487c900360e040698bbd1b8e01562c2858d18d6010623284aa803712243d4874520d22a8c3d887750f661da43e48646801312242f986070f521d148348aa30f661da43da86cf0f92040c186830f003605cc004805f0f1a00ec6bd85e50dc2034c1cf8b8c807714f42c9401b891217cc30387a90e8a41a455187b30ed21c943da86cf0d6e1f2437887ab0022040c187830700361f2c15c81b1082e106c1f983f100761c64768834c80771aa4001810b002e004c01a8081023500d60a884b08037122415b906915460c34187830705fa1a2433086dd0082006c20b841501a20ae401a81e506ba12ac39a84650dc1006e02f878d0cc21b7435485ff0bca0fcc1f88d7b006a042c2c9837f00760794366801b002e004c02a836a80770fcc35483f102163bf41f586930e2a19fc01d800d0576000c05c84131a5e397402c836500ab0484254811a80830c3c18686610dba19dc34482fd09120e04069826507e60ae4610803583b2099c0c68c59000500262f984890c0e1ea43a282b720d21ecc3b487b50d9e1b6c3e486f10f620044081830d061e0bf40b986890cc2017c33b86dd0f1a015415d81e303c20344133803501a601042f280091af6164c29f821c806b12243a2906900be1e3455187c9006a000c0df84150bca35ec347853f0b2506fe244874520d22a8c209835d0956119437089fa80ab0c3418784890be6181c3d4874520d21ed436787b30ed205cc02f878d15461b6c3e481030572105c20d85e507e635ec1c085930a7e01520b9c48900fe392202ac30d061e0bf401d81e700fe198436686dd04ce015410e401182060c3418782fd091217cc0678b230f521ed43d986f10e8a1f2433a86db0d9e1da45519069056e105c20d8231057617941f983f1068e0e04330805f035e35ec36e878d0b0206ec27b8173007a1b343db8399002e00442c981e70a7e14f410e826682e7122406785f316461ea43a2841b068e1bc415b82bb035e040c3e484170bca35ec2c081bb09ee0c3418790690f661da43da86750462017c362838107e22a8c3d887750db60bf40df817302de07dc3e8858d073e0e84358821d04c507de0fb885d041225ba0fbc1f7024a2182081c4890be6040c0dc85010c161ea43d586f10e8a275c1db82b78bd20adc20b43b785763d644cf410382060edc18382fd0be6181c3d589bb20961f6444588c711b63be446b47d98fae1f6c3ec8a590fbd0ede2448a5f09f21ea43f083b682070c1c17e84890be6181c3d487b30ed2040c1db84f90fc30ae446c41038912040c42588c711b60a0c193813f1a45040e3f08857109a218416e8f570c82374c2b181028fc31f843f187e58a260ffa3f1c8eb11ea23a456b47e191e20b741dc47d7908e1f5c44647df8fb60ee236ac88b1096234441488d70fb61b523eecfdd10b91f6e17082e7118d1f6642688611df221723ebc5131141070e2ea804915de070a3eac049084a) (ReplayFast.packedGroup 6 0xb9c4d98a551ba612e41c683250ad2090c2568aa4832b20ac06788ec82bb136442040d78caa1442068c001060e0bc43da8a0b06a616040688ab9159e2ce4552829502ce035c32c849f00da0c940ae8cda81af26244a8815d09c103460008307017214444c482d3114d02e610c8352816f08442ad875f05a1000614a85f3056a1ea43788d3d03720aec18383030f56276c3da86cf1416275c1a985010c3e341c06880e11c7a02dc3188e151ef63de42da82b70d0a1a0c0f08d0d0d2a1afc0ca800101ae02e427540d18be60d4c28082b50c3e1ea468381b9052a1bc415d83051a7a0c1c18187ab13b61ed436780d1016f187c71e86310c6614f423780b681a306e42c183b51c7a3de414b88351a1a034468586fc876b0ed471e8f790d0d14461788afc8a1b059c279cd771549092e1ee85230bb9004600888d681ef288c453402f81ee0c7c017824a89bf0c1c44542e98a9e15e426f85c282bb0ba44f68aa480cf0b9c191832102ba019c32a44e784f60c9a21ac43515ad0ae64ed82b889bf094c55244d58ea210520b6c60f0caa195c16085cb027a05b431e41f7839e0b0a0bec2bf0caa07dc120817d039d01461568d0f00a1043e16e810e891b0f740f5851c88ab133441c44418a9618f221ac47308f632721d0c6ef16950e5e26a8bd486db299c552412388ce054c09143478486093c2ee83118ade2a920ffc46702a6195c24181239d1612bc2f287610e8a145a084c1091c422082084c109126d04763e0836c8213119c415815304ba048c419811d08460422091c15306361c1c4ed8403154a119c31c854f16121c343b489bb14e62b1c5018b61154235442f2882f034e2e842938c1309bd0476091811d1079048e415815302461f1c3e289bd0ed2184c417831b04ba2a6441041239056119c31c88390ff6054c0918a4b1041048e30080251086074c12e8329063620bc382870b0e1a359c293831113ae1dd43b484fd068e13cc2d984e6823b28f441c4109865220ba02fc05f0d0e1b4c22a81090c52047435786b30df626c42ca82a902e207fa038c14d167a1ad43b480eb0246047425784b300e21c5c1cb844107410f4e1ee843487931d54301436b89fa16241e683d307921d144eb87c906d6123446c8651036e179431086e109ce1a1421f8bea891b13f42c483cd07a61224246868c86cb0da472e8364802300444b9422988f608a213ec27d183513d665c894a89c725d401288f085b70c1c19082db1aa112a61ee851a892f0a3439644938ab235e2245c015107106a617482dd154a3544147818b0c0223f43fa81a9105e06c44ec81df122506a6147818b04a616245c880a7029a06a47b08c17006e1b9437689b1036e1f243b4886d06160dac4ca8686890f06e44908589060e354416e8f5714ee153c129849688970564225448580422082140c2df0501112e12e83288887141c70f8a290ab2170a21fc48b19f510d606984c68867117c766441399be2a92207c137064d08d66b383cd007a381411a872687e305642a34367807a05642074293807a17ec1a4850302b2005427387790eee1b3c392876907e20d9c271829281d317ec0748ec10d39103e1e78a390ecd0fc606685ff049216c21ebc27d15490f2e16d8aa4876f018c0ae813d009d0e86340868287373eec5524399864609ec1378320861f22241738f0c85a70b9c187427f85d22a9211ccc7711ad04ce13f8b96821f0b4c15f8133021e08e2099c2d3090a3f1a087c5e304ea0b5460c831f0266043a1c0c8a50fae222a1bfc3490a2e106c1f880cd0d0d0dae2438de6805300a4468401b80363b72080c42b02ce04021b0c61f06c1011e05d80470f7104ee225813b09410d7630e8453179d0d6e23c871d00e50a6620e859c83c702ec3ea41bd87ba17620a4c015037902963da867501ce1ea4378829506060aec05281488207040c1c2400b8016005c0f1408d85320232125c24303c90206125867d0b92397c04080ea86a717cc2808432869b0f7421584c6868b142c684416186460584190430f82ce0c8a186c0b5168905860b0806081170b5404582d285733de415bce3d08a2385431642b39722103c04b89c684cf11f431e42659a961b02131c1b90f5d08d64de8b588463107c308421b864e084e2e7860e8413054c5b04201885210d20fbcebd058105a60b4855f064d05a60b4832683cf0af409a832683bf412c05a8ae881ff14c407f41798ec626ec82541658b02255a07fc04908561d2a022c04502ca03fa011c5ef069213c43d487b50e8a282c0bc84190bd20fcc15180b10e8a17bc6d2876f083208d401185e902de3a020e2cb170f621dd43d487c90b1217bc12b82ff0602171c56485c3072a02042a986e1092506fe27f89d48227001c0bd8112837725d476a896e8363294c48a4185869217ec6d24173809210ac07f411395660d4c089416d888e12820a8c46d06a1048605685e6823705b4003410387360e541b240d59ca6064437e40d382ca057c02140a38c0e1ed43d58a0b13b6028c22140bf84aa091c2ff40778cc61b5a039c41d00ab0f74264404188562c4a01dc3dd0ba500267ad800919b500d62f98bcc803709bc13d401185ba19047ab8c190631002618382fd091217cc00480350c061ea43da874514160adc00d8011109a212c43087dd108e0154150401185fa040c5e5848905fa)) (q (ReplayFast.packedGroup 6 0x6e416188ba825325cc0ff895481df016c0778107939e2172077c05d12320144077828d11760d7c16082bf0caa255428180c3035e0592077c3f300a2385c4aa40e98e8e2552028c6b913b2014421e40ab82ea0e32028c35f020e354409a8051157206dc1a24051820e0c3409a89cf06be02ac06b818d00a102ae53689cf026a2ae43008aa1090a041c6a8828f07e602ac0c58c7d1aad02ae4e7813515721804550848506be041c6a8830d00ba0fcc0558521062203a4490895d007a029c74a869d0d46275c3918d7c81d30a3c5c883f50c3e03bc67380e90e0e269c63b40e982b216bc17a8d4b1a4e0bcc1a380e907861d9451c84b081df056434e86e50e0a1c7c3dd8d051386026c17a8d4b1a4e0bcc562867901de0d1c0ed84630e2a0cb447e83c306c902ae51c80aa81d31a844d88d050ae502ae18683f3026a2ae44e78601090a041c1af805d043202aa066c74506fd02ae6a8897312320564550828f007a0bcc1f88b9d08c6114c05589550a0600f40ac8b910692279c1b380e9019a0a4c1c18d38820f0d7c61e86570252041c4e7835f0cae19542d084cf039e363c16341b7826a2ae402e86010922121451b8430820f0c3402e83f3026a2ae4300810702b212441af8485048a06dc06b8aa1014e101434f8b5701ca287c45741b788ce17f46ab87050e0e1bc44ed8b09036e22bc5208914836f119c6ab870713b618e42ae85550bfa1c143788b091a7a1c343b487090d96093c0ac837d1da627bc0dc81b7115a353c45b410787e604d4083830d861a354421e838708720e2c1af81290cad10e621e8c3d07be10e221ec135021201741f98ce314790c36186816d07e510e66dd826707190c3602e813515721804186838706be10c4010883888630ed448c430d826a2ae4178830c88331c1c202c0a7094d04a609481a087f31484297885c87e714dc09a8ab914da005411886b8876b255470588388427062433186aa826b28dc10983b51072273c42e83d90c1e017427b8919026a22ec0dc86f712a90eee0678954876b2684273421b92aa2d7441c4135858204d410d43a9851e2e444fd43a792ba18644af436d880a0eb2083c10710710c3645588b5002a209a177c29d0f050b4650c82b082130b444a341078212210206bc10701ae2ae407b82ac81af035c16d417f83fa0e3206bc00702fe035c14e836d022e0afc6a88657090638bc30f8e8a848b230c186884081af08c41228ab90a6e0bbc08b8d5105d6091435c8015108220d406b8838868b0bc4413430d92ba3bac49042ef848a08c4308829d0d7210b43d1801514b90b4624588f0848b03dc168824485cb10a457a42e384220c8216fcab905b718042724107820e001a169ca8f15490a061408aa484fb09f4552422385b62a92105c20b04450b462688aa4859b37dc55242c99c022a9215bc2cd15490aae105843c853b31bc55242798c9a2a9210bc20b042d0606105818084eb2a14552426d9f0a2a920cbc197154909ae5868aa4848b35c45524227841632f2036c06d154908966468aa4843b082c5df406980d22a92103c2071549080e1018aa4835b082c0d6421584da2a92108c26b154907f62b48aa483cb082c2bf41ab841615f20d3c2751549067610581aa832b15ec552418d84160bba0bac565154905762ba8aa482ab15e45524141844a2a9208cc2e31549045e16f8aa4820f0674552410584f22a9207bc2e51549035e164861f05de3c040d38e0c806f00dc69040d1837200f40aa837d18b2063412882450cc604142ff40c5807a0d140f282150c61027604e8bb4805b00b430240b9844e2a92057c61f1dcd025618c863e811b2f8c626408197c62c5202cc29d020e02641f980950e9e1062017c42d098e130c1d483ba801f00bc4bf896f001e2a2439d891d0e8a04644ac83fd0906122432b898280332f8c00c402f8a6e25fa007c00f12fe005402c400f92fe23d40178981001e016641e8959209614da017c46d016a303c4ac400f814e25fc5478aa5001e1d0c5058e211ec22182007c00f20962562007c97f001e247400dc4290c21003e4bf8a8f154a029c4ac8a8b181e0ccc227863d0a9e143c0078e2110c1003e1478459014e2424408803d031627b40628b9d0dd609141288141022e1b645c381fd0439002e00d83a6800314042f986050172020418387b51416144400089890016254400789c303162a944ba84cd0f41003e183895101ee1442005c1b90f521bc4183800113120a54288808101c2003c18285f3056a34f415d83030f661da43d589bb0a02118418688a705ce3bc4552800b16d6332c1fc8e4b0d321a5c33e875909320162005c0810be614040dc87a913ae02bc00782950de20aec06182b51a7a1ecc3b487b50d9e025c005808d005e0aac09f818315a205d421840af865a13aa040c3530b02035c05c85f30a02003c39982950f521bc418282b51a7a06e415d830706061ec43ba87b30ed21ed433a8a0b108626240678c77114e0b9c0a686410c7e113c2a784af01a210e423a84990d721d6c0548081015d03461738dd30c7e25042b38974801f0a543d486f1060a17cc0dc82bb060e0bc43d589bb0f6a1b3c50583530b02140400080d1032a0574421898918ee229c173852b001e1ae20aec5f3052a0aec32c815d09360a542f982b51a7a0aec1818a6d018e033c63b89011132) (ReplayFast.packedGroup 6 0x21c008834f12e20f741e0413d805213dc04385af044a04f419e827506320f74266823a827b359c1128029027a13dc114885d07ba3f7a09ec22500520aac4a380870b5e0c6442e86431fbe0b9c1ee848d09522274262895514da120c1df813d0d4e0b0445d42ab89ee11e456b827506b63f7c42e42758a022172112c005050600a427b85af09fe0c6414985dd12320f6c64e4029810e2e5c112856304ea17b473082dd005229b426682651366227214dc7b5141608e444e4029844a09d4730827f05ba158c4d987950536044c15582c30572244c01488968573089413a829b1cc20b7413f81130556158c4d982b90d150b0e0b3856313661e5404383dd0856096406d8f168573021c5cb85ed016a27a47b042ab8ac61e544d9884710ae0fec425429b9cc20b742b1879513660a6c44488b5016a0ecc348429b810e2e5c2b187951366398416e827f053617b418b862b0b5e0aac15c83811132189414a89e4857302d41d989c68557158c3ca84cd128d0a6e14d82ab060e2342155c4df016a062c55b429b83a622241d98e851d010a4e141853484eb08940088f34844b0044112893908f6331a113c5a90719089613a83df010e2e5c2f6838d08f614e456b82dd05ce0894536826515ae317a112c47b15ae08941ed808702ce13141df813d0582227411383b31d0109d61ef89b3071a11ec56b889d071a11ec56b83df0a720b74112827510962fe45a8427595ae021c5cb82830e7a17b4536826593d208e2043c2650efa021a132c571010f021c3a4838c810f166c32985630f2a166c008849f04ca2c9c2ec8d810142010c0438275096a05ac0ab84cd03de0eb41b842758ac618f2132c563096e18f20dec243037908f612b897113162b220edc02511ed06ee2a281aa83631ed43d589bd13b60bec18d8e3d07461be20d4c55d13550676030873c825302ec15884d3033903461f38b96801f09940088601172e1844217842d001e035c1ff80d101de359c2c482c304ea0aac6bd855908661f32077c91912aa25cc1e684890c32117c2ac8e0281a318442168b970022099416f800f07fe035c21782e701a224644aa83cd07d606ec244836310ba0a6c12981a91aa203bc3b087911cf639dc2e440ef891217dc14f8745082e0c1c06182c1061d034630882df001e0b9c2168b97002209941ff842f1ace38846db86410bea1624361863f0526113c17487910f361d143b48aa320720dac1a584aa801f099430080111542003c15c81d304ca2a8430882df085a10bc0088b9701de04a448c89551e5e0f3424481a91aa203441478bf903bd06a67ab85a3056e153c22782530b92327c255412985be10b45cb81d304ca10bc00886011ace0b4c2c48253031604a40d88dd90f3a282c5fa8efb0352076c6a841a9851e3262094c2d304a613f431581d31daa122424388af035208f431f8d510a9e189438140ef85720994308842d085e18045cb80ef1ace09d422f85890f1630a43e187c50362240440087750ed238446ec81291cf50b0e5cb8619074e3b5449040ef8c2210b413280ef12a90ae6308842d085e004402d891912aa21740dd8362855706c44ae85590b81019613f827900ca14b4320429390a23b5442c427592423b544ae4265972e18040088611085e109c2168913129624fc76a800484b3132477a84c6848b00441ff4221867226c408ec2fb05f21c2408e4219897a176a0ffc2590d5506b602485310359076e16e823c839f09746938707134e276c57d8e151c761c020dbc2530ab2334a0c7c9a7057106360a98cb480ab1074246805480cb11ec166404780ca011a05cc0b9000d061e4e1818f030e0bcc17a826482db17bc27c816584ae049a097c2210bfd04160828534825b061c1488e8081a309fc20982e304f5027601e809d01a104ae147859e8253154478d410781320c52072c283025d038e064809901c90336729857709d100e61168b5501d602b401c86e280bb04b409580e31782076457c4051865e0cd2008c01102523daa008c3d9146e255402e81070a0600f451b8905101205b42fa801100a212246e485910b1e0d240a68e0f019a1d9a083c3f90c1d03361e283cf019a1d82028c0510c1e00440b686190a4239144aa405d80ba1992028c2311971004651b861100220b9448c85af02ca2ae41ec8973020e04a441c81d300a225d420f84f512aa0ed41f5818d1dae2a846a8862518a60ea43724011946e041c0db8cdd146e16bc0b28ab9025220e427a816d03a6017448c81cf205606cc5508011031a1c820e7c129039e20e20dbccdd0c22273c6708165157204a421181db044a18f42b58839123229540db41db8846273c67085af02ca2ae40948475063228dc41c8919039f09d431f82e7036f2a840d9c18b1b99063606b860f055606ca0b6c051146e25d20b2c05105b504a602d8128826b0b641fb40118c560042094c129085a100409a8eef0c2a1cf40b380610ba20edc263413580a21804271412987b204a4550813513b232e209ac13512aa01444ba83490912286a09ac401123104a64ec86b912aa014416d8ab907ee0b9c077d01b12e9014609a8ab907e6017402880ef1542273c51b83d90c1e13dc1de891910ba25541a4812902ca1b1c0c6816d1175063606b824f037207841788183202105961f5874513ae10545f284830186194c2c084ed035e)))) (q (q (q (ReplayFast.packedGroup 6 0x10645ac405d82b200340388025172e00845c884050e0e1bcc6938d4b0492017422e812f0bce19f43e386ed03721ab471f86b5018e042c5e0405d880a1c1c693869f02b200340128b9700ba0082075c1d301c20d7c4ad8eeb02fa2302056c00d1989023e0068025172e00841148a14807325cc00689850022260401280150d722e5c010803906620cfc490808f007a14245ac83cd16c5023e20f84db0c1901ee20f840c807300e40068985002a1ae403d8757124101ee00a86b9089e00344c28011130200945cb8021089611dc238822e807300344c280111302005435c8025172e008401c8097080e3c7c20f85bb124100e600a86b912ba00444c084110812248411a841e801b016c006401d89362e5a006c01d120a20240a580a71722017c4b98a970c0e04843da822d141619d415480eb007202b40ec800d00f616b200ec905101205540a580a717222a5c3488607003a0954123828d011e1ed20aac905101211a202fc0150d72038402f41218442052c0538b91152e1e1430384690d2209343da828f011f19d4090405f811e017c23a8a6d04da05545c886070f6a282c164823884db09b41638794811f017c6dd815514da00945cb802100be0a7c6808971142a1c24350874916ae2464211808e80bf017c1c6819504cd017e14c82cd00be35420fdc83f002220f202fca6d03fa1e540128b970042029c0a9853b03f6277c12e825b04921bb417a805f00e3242c008890880bf2cf468280a700e2119402f42cd83fa0a643ca8455058f2e4405386070d221ed41478a0b0cea23243f4854085330464137838d03fa0e6a137c47d05990946058809f0df9078635c837b154102fe2f785010e1d01de75b80be802f005c0c482f9013e01da093c24f0a0e049a0d4c25d0a0a2e440c5860515921ed44de8a0b0d9e07844fe814308a206a2119c5df0453063c383411b8236198a097c12f0ae5021e14c841d099a021c1c641bd9722187c1478ce6835308cc2ff413191e2054c084894708ce25bc404890506a20fb474887070ec61e4c3d58aed14420f0c0d4889d037a217412e8cf112e204c406b861708ae2f8c27b858a837b042454d897114be2bc47e388ba83530dec56785df12e222ec42e842f0a662d7c024815706ed003e4b7889d17c606a44b8800f13b22a6c4a3891908be0f3431c87c50ed228e425541a9822622ec5f18b91101224140d4802c8203012430c811311762274146864917a6251c18b85af020206f452b827b092e09bc4ff41bd8092044c45d828d0faa025c3c182a315de26c40d387c1010106a63c1898b09a504062998971022622ec02481a9012e04045cb800912a906a644e853312e213dc0898c15117506067de836080cf2e5c233861f00ce22ec14a8971002227644b78e1f128e25547d9869a80cf044c15f8bd910ba019c4b9861f08ce19542c0824104f60c9c121806112de2f8c221863512e20f345b889188133044c3904079814e3d8203ac22900ea0bc446b85c5040a227203ac9730132093c404890515e61c243e0904d05f2394c17d811d0c92074c404896f06be0d4c0dc82751cb201d43da80791e89031618388d681332e5c2f68229013215644d54099835203141148b97162e1eac4ed8181013106a61148b97162e1eac4ed8e3c818b08a45cb85ed035102664b78229172e24144048b1705fa23c43d589db0f521f2430c862b0bda0b1c316868513561e2c744854f089e031480782510906026441c84210b4d02663da86cf0cea2e5c114872f0132347c34440c584522e5c4828809162e0bf447887b514162fd444e87ab13b61b3c3d486f10c3217b418383530372235c2c08135107203140638919037a1cba128c68504a10b1e4b9894704522e5c5698b1684a3094434442c3983e251a15cc02912e618644a385ed1ae508a611482b912e213dc30742b99ace13f4122822919810a7607b829c855718640c5849285373cbc12fc01112e1066e18c819b1301092e05a867a847700a4283844f183a08ec05a895d181e1d0c5058f6107ae3e2c125425983a62fe430c80250bda1b7c3e387d31eda0604318878b1c7a0e7c316900f1e42120c4d884c10e1204fc826423b8a163edc01489208453140400240ed814e197458b408788ee2ca2014c02908e602f452a8ad7113a00a423980bd010e03b456b8b97128e255411485a311ad08a61f580b5051e0a8c0edc25f0dc903b605e802908e62b5c07684a90842369a076c02908e6004456b80ed12e1072639088d681db00a42398ad7017a29540438b970bda29b429582dd0536181a05ec087172e03b401480bd08e62b5c78140ed805211cc1b740bd805211cc56b8087172e04f4014847315ae23c40438b97017a10845368029002211cc56b81db0476052c59187b50cea341444e890508d102f60148473047603b40708229017a102a0a4c4730c7903b601482b9093a29b4043847315ae0aac1ee825901a6052420580ed0392001a155cb9715ae0aaa15cc087172e00a42398ad7097e0f74155cda7027908ee01484731dda021c56b8f95172d08a60438b97005211cc56b813c844b1b7c3da8e58805310d40144149827a2e5a014c02902920e342b884408293021c5cb85630f2a04f6478804b8292251a014c011005213dc09e8b1b044a0a0c2ee83db00950896008813d163600a44318c8b09ee) (ReplayFast.packedGroup 6 0x3460128ccd038a3f1a05cc0250052001c4c582fd071e22ea044c11904d501fe047889d12aa009429487b5137a0c043d987690f521f2400488bb0912241440485ed02a61b7c418839310ba0bfc03f820d01123f1a054c26f0736375c0bf407b80f6001a047c973011e001417b83b911ad027613a8004811f0b8481140878a9e02e203dc1992025017e22380610316087a026c5d5002b082403d809d0a9e113c35e801500f611c402f84470052253c47c804d02ce0d32026c07b013a153c22786bd002a11c403d802900be23e404e8029124201ec2f6844f009a229405a86ef18962194025c2830e790056238809d00f6153c22780290b5e012c04380150d7a01344b9808f1acd012e238807b013a153c22780290096021e35e894e809701ec04e854f089e00a400a80a910823074412804b01a208940438275185d02a61ee838b00f602741d8854f089e00a405486bd01b2089443280e50bb60f5c0f2895d16d6140411d80d11149039635e80290a4625ca06cc09d00f6153c22786bd089217b4014804b114a036411f8f63141631dc16b88de81b3027403d854f089e1af4014804b114a2064054838b028e25746078b6b0e86075c33a88c301ca07dc11d886480f701ec223818681570fac0eb8f1c80f702ac2e685cb0f3201ea055c22f0411028e0bc817700c101d645d807511e101ee1d8807b0ac20e34117807b013a00a42d7804b025e023c051856107620e3423886b8811f24840cd808f1149028e04e812f0bde012c03d8311015623f43fa80a2815702742a784ff0bde2baa03dc09d005201ec4b98919128e05f4025812f113a2d2c12587aa8147028c448409d80223312047c44f08e2253c05a83a0810f15841d8804b010e01341348178810f034402583b10a9e113c01483dd044a021c29186b90bb609cc2408447015a05e40ec8c0d14f221044ae85011cad021e043847107620584055404d809a14341d88029042e120411485610a9901362a7844f0022013435c8471013a1af40478970813b00a402686b908e21cfa026c0d10bea012c2a7844f005200442d781250622050402681a5130a242c40a81fb123e218c30c803d015218bc5c186371d8a1dc434f86c907de1f0404e80e70346347c46080d9045632a20d2c5f50a9e113c30482210f521ed43d588411032243449089d70cea1b3c4dd8c7b01522dac432803d013a068c68f80e7118603641158caa809b0a0c0264141824a1584068854f089e00a400884f7069e050435e84ff1241050602583b10022218c1418219034904960688011024a11144b8412581a217d42a7844f0052097c110897281a308d4092802901a2153c2278011028103461d8816b01a20e3211acd67009608d42ed84bd047a03dc192423d876205860148160846b00a41eb83b102c315140f2414192e61af44b8407b8a8a01ea00aca6d002a08f203dc3b10a99012e1d88543005208d40b0807b0622095402580bb16ee0504158404b84ca0c44014854f009604bc4b985ef0721099618888f084ab150c1d8838d08e204220b0c0f702c108f635e88f8846b016c0f2422f888e05e20d2c225050600a427981e5009b14940d2804c845300a41148421090108a65078480844b14c41ee8a4e83eb10ac024804106da0442026c5db03ea0f8c02642218c3230c210fc32702d212e40aa8178842f00a402d821684130ec417641d9802216bc0ec41f78d7a25ca0ecc98512b607ec30c8ec483832a5430341978382012461b8196839f04bc01dc1eb007506f63e38a0b067106ee2c0817c836b16040bc41a3807a35645aa418d9ba606ec31f413782aa05f2050c3dd00e614c425f8137003a02845d18fe6828f19240a3418b8c920efa0c3c657172d05f632a8b9682f319645cb4177893e2e5a0acc313172d05562d08b968273166c5cb412f836a2e5a090c5af047902de2a980b68217089401240eb8bda0f22064c011066d00be008802e80b3032402c40c78be21e7a05ec5fb09ad02b621583d28127154c152408b863a022a047c0110ad901ee06b8cc480e33f7c14d405f81261ae2029c60100a501765c8898b04c900e623680b5159e26c4337832b0239008623081790411003602d800d12e201c418b803900ba02f40068025172e005435c879500be082c01084790316107c03d86eb0ce236a4145891880f70c5c0068025172e008402e8039002a1ae420f80bd0f2a017c10584791ec2025c20483af0cbd01c601c805d062e02f44b7405d801a00945cb80210072017c053818c8073016c01c805d001a00945cb802112e220244828011039e25ba02ec0150d7200340128b97007202b420f860d0042074c038807b00ba1d240478fe7041e068c32a408f801a00946d58b9680f700340128b970072005435c87491fde0172038c05d001a00945cb8021002a1ae4008897100e230f41a04071810e247c0e980e108e2126c22683e712b604e477588c1099e194c2d081f680bb01c402e828f02ee00340128b970042005435c80a70296087c2278409083e10746648b9c80e301745d4800d004a2e5c01087bb0f8e06f44de8a0b16b2061c40a801110210176053800d1aa205dc0128b970042005435c805d00f6242c40a808f12fe25c404380eb123d01760068071018e0044645800d0022205402e40c780e2204402e8c0280e300340128b970042)) (q (ReplayFast.packedGroup 6 0xd6407b8007107200dc05d894708da025c000896f1c3e1f043398047981e255201bc08711e2001c41c816700ce25c4000896f1f7a0abc07b82d917c6235c7bd87c1143a00dc45d84dd10ba01046168918806f021c47882af01ee00044b7806712e20b6446b8f7b0f8228747de80370c0500d6210842b00e20ae2000c001000e20e404388f1009e1cf401a82d911ae026474487c1143a21740528955000e20e40338971010e23c46148bbb128e3f7c2128046806b001c41c808711e2013c39e8001063e04fc0b18467006a22ec0898955091216640464035800e20e404388f1009e1cf40008067006a25c2027c08711e2001c41c8283050e0184000813511ae02944aa804f01b61c82027c08711e2001c41c827304f60a1c141806712e2000430c804f095210ac227872901f6251c04b8586809f2174038804f08420ae2052ce890f8228744aa808d800e20e4033897100122eec45d82750165000604388f1011a22ec000885d0506001c41c813511ae019c4b881810e79023604388f1000e20e409a88d700ce25c47de82c101b60d840ce400180ce25c404388f1000e20e409a88d70002023a03dc58106a604ba01bc06712e2262c7e38c4f10b9001e04388f1017203dc16c8109006e001c03d854f00ce25c446b80c90be6021c478808d014a1bc43d486091646028a052c955019e235c14a82b503920aec0dc81ce811b2554067806712e217cc482891900e2182401e87b5014a19d4065407b91ae019c4b885f300ce31344b84007810e23c405c82d911ae00dc03389710be603dc42e808d006e021c47880b905b2001c062808e800f021c4788283006e042405c82d900ce25c403d82250a62001c0cc81ed048205a203dc5f3056a24642228b4b0f521d144aa81c9019e0d2420d876f090606d2039c96f17c61a9201bc8bb0212021c47880b905b2235c30f80f700ce25c4482880901ba17b403d8b2317a235ac62687b5089e11bc22d89470a9e15545f186750d9e01540398919007a2554083843b061200dc185868680e70f7420e8073097e0c7424185d90b0203aa02ac50100aa3f7a03dc8bb01ba042405c806712e2021c478885d023613dc7e3898b050601ea08dc85d00ce25c42f6808711e20b6446b80f70c061eac4ed8f7b162a25bc2a782830a6a246442e806712e217b430187a911763f1c4aa834911e6146206ec2c1021203840c3817701b9028e6278501028e04bc0514109810e23c405c82d911ae187c233814d145e120c0c3806701e73d6c4b840d786420c8c108875c819325bc5f184dc81730324156406780ce14dc41c8955017225cc00880d717c608c44a383eb0e81019e05c8973002225bc06b806710ba100c3e087c30ce61dd40db891916e220e40cf894701df15244aa406781ae02e44b9835900ce276441c823101cf00445f1896f1d7e038e70c891880cf02e44b9808711e20b6446b861f0022035c5f1896f0c02251c23686370f8219cc07380e310722dc4077806681cf02e44b9853712aa152441c40e38e820fac4aa40c982f61e0a05cc08711e20b9c008818d01ad021e05c8025010e25c40718839019222ec1788d51062e0424102814b002225bc12b831b0e161dd438389db12e6100c20f860d09ee06ec2f040e3819222ec04380b912e214dc07182f1040a3542071c01112de095c4b9840310761f1a064c0b912e2021c008896f04ae0c5c06488390212052c18d87070e16276c3ba82310296021c05c8971002225bc12b840312e61844307842309ee24645e18ae1065103263c18ec9017225c415f80c9039502e6073897301721ae404389051012038c45d89550be611b456e8bcf0f5606c417c861d0c36276c0a7814303aa1a1a073c317010e039c46b80f310ba266c03a40f39fb6386a073c66701c7255418b80b9027a1ae4160818701860b2a05cc9550be202e441c814b01c6021c482880901ce22ec17888d71dda25cc0d8860681cf3b2405c88390296021c42e83e9209902e60718087017602e442e824f08161094210807116d9038e043844f01c611e44b980e7084203cc2f6878b0f82287430281f304ea04a2079c0e701c611e44b9844f010e241440489550be203cc12b81270ab205947f4885d146604fc0f140f381c611dc238811b0719039e071847108ee0e3404388390296039c4aa85f101e6046e4b78117827205f2073c0e308f20b12071c0e31072047c1cb897281c7038c42e80b9817602e2071c153010e41340a0870881733f6c15840878502235c0438eb90ccd021e05c88d7022e039c41c80d712e204940a5885d01c61ed43d589bd13b6285418d896f0486081c043861904d606840474087810e18c205cc0e7107202e44aa40e39cb22b0205cc12501ae25c408f814b10ba241440485f1138a33c430382430492096c17b82f512de1ed40a385ff0cea02e4071811a81cf039c05d82d0828f074c27b8fdf04ea0f7409785da81cf039c46b86b901ae25c4092846d158a1f040a0ca1d15ba2552073c11701cd04964b982eb05dd039e135878281b3036445d82fd02f9036648288090f6a05f47e380d881cb1f0427b877e81a305dc0c340b99b162cfc30540a99fd625c2047c12f02f901fe03f897281130464054407f804a023c2f6807f00520ffc811889d000e022440489050172181417e87b51176034406cc6df10b9) (ReplayFast.packedGroup 6 0x23c4000801b00a200a44b782570c5601fc44e8b91120a20245ee8c4f035205f43da87b1159216045058775029e2374228873880a318ac00188f100fe015c4b78001004201440f08d011b7618f423e8059822e0e3202bc001113a015c46b828f000623c40288153004218ac03f8b91120a202402c8ccd15ba1c4c3d487b311a61a4454b87690162098412682f5132626540c9868702e2061c31385b91be501665c885df139a2f7202bc0010042014404481e080a318ac00188f100fe000444e800d107201444a38479084214ac3ca811903fa06541c6801d089a130c0af810c80a300a44b780010042227405a805111ae2d1427c800480a3014442e862b000623c403f80290232015c45d817d0406081c0e88fc680af000444e80b50cda0082028c001113a02d4014896f0c56000c478807f00422e445ee8c4f04ba1ec45a2877511ae05f408c82070b02152c58285c28043000c4788001113a003441c897100360084027c9d9128d0086008896f000623c4000889d001a20e4027885d153624640108954809f1184000889d016a00444b782770bbd006e4b8800311e2002e000889d001a14dc41c4007803a0e32001c0010036001c44e80031072002c45d810f008f014446b400b8036000c41c80010f4a2272001c0470002006c00380030a9e2274089800b0766235c1cc827f0c76013c4a38057000a0a0c2b881ad088a0d0c1594057822622ec000889d120a20244b7895515ba1a4446987b50f62025c0588a0b0eea0a840c4866303fe015c024842501f9015e4b789191fd62f0a027c001000e002c44e81130766145400d40478036001c000889d008e0b7446b804f013220e4028c0a707c1013e02382dd0052006c0038001113a013c41c818702fa05dc07a805d02b205a2027c003008e18ec0038167009e251c21080650985013e00381131176059c00d8001113a00a44b78b9107ea2b3c4d387ab185a24640608040808f1efc003403f82b21d7200dc007000625c4008824506c6011c10580510036251c4aa86110846246476a818702fa128403584368037014400d82dd007d006e028804f1072001c4b88363048a000c2a78001113a006c45d810f0c1e04cc46b8533051e246463a8cd11c21006e028804f00350146023804f1072001c4b88363048a000c2a78001113a2e4448288090ee624644aa80a7069208c44a3805107d622ec087861111ae0a3c02c80670c4a01bc1538191031219a4043848f00ae1a0c04985ea80af11ac02b833319ee0f1c33983a4810f0fac26a406f87d6076a033c187097601960bb876c809f001c4b889d90a6e002c01f8946800f000444e8b9110ba011c0278839000e0274030c6090f6a282c03c400790ba000444e804f1072011c5fc8971002225bc12980071176184403089470846246464080a703f1018630784f7002225bc000889d16621bac3388ca30739001e030804712e2013c003801110ba000444e837500e20dcc10d8946800f217441c801b128e00444b78001113a01e40d986eb123219c4003837280c321740238971002225bc129804f1072000444e8bf900c222ec308841f08523b5c4a389190256235a030c85d008e25c4008896f04a6013c41c8001113a2fe4030823700cd0186000889d051a00444b7885d1072251c7a3859f123208041ba8dc0809f000444e804710ba2e44027809d00c20b7414288d680c32174027809d000222740238b910646181419087b514162ce404588d6809f000444e804717f225c400889d90a6e25544a3804f11761844307842f041e018419182dd204a077a030c0f10399013e0238971000227644a389550a6e22745fc828d03bd011e13f800303fa06541c68dd7128e1904032844905aa00fe02788d68037000410d889c800f06e41ce4003800222745c8800700363d5c13c88d70006217459c89a70f5602743024003800222747ab88d7051e006c00180098d7620e2001c001113a011c7ab88d7051e001c31e844f04f21e5400d81131176021c4b78005050601844aa80e103a600041c4889d1722241440480090c123a0409c87b50f66060c0c881890bb2282c39284cb078626fc48c83e5013e0d240378003007e0da2043c1131176000444e89051012255456e83e111a61ed43d980b114161da44e18d110425018627b8275088a0a0c08981c30949011e4a38001113a3d5c31e88d7089e0a3c05a89470002227402382a28037001c1c5838912e218f400d89d908fe14da00dc001113a25c4003863d089e09e4008896f07160e245c88839014e01844a3847f0036246411b885d06c613ec4aa8c0f0692370c39d84830f02061a023c6ed13c2011a030c839000222744b88f5711ae0a3c003879500c2019e0cf891880c30534000889d014e00444b78279071608dc42e836312aa3b543078ddd12aa030c06788bb030e0af425081e9081d001e003838d00c2099c4a34061800e0e347ab88d70c7a11ec027c00101d22272003c63f0292000444e82dd11ae0a3c31e84751ff1000604388f1000225cc17380b88003021c478800112de001c02787ab13b6018420180f680c30bbc000804f0f56276c003840312dd013e0338971000200de3b5896e800f001c3d5804e800f001c41c80370176251c2368783000225bc04388f113b6387c14e404f800225bc0338971010e23c47de8bdd10ba))) (q (q (ReplayFast.packedGroup 6 0x217400288bb1e660c5c0018973113a24144048919000e25c4031803312de20e452b830704fa235a003c85d1232000400288bb1e66000c4b9889d120a2024008896f031e019434f8839014e00f45dc8954800b001c002800911e2014400bcb950eb9002600b800912e200140038001113a003441c801d004625bc07f81571581008e0018973120a20240b68fc6803b005c00280070002227400cc00d1072065c3c14017923200244b88005000222745c88ccd0c0e1ea456081bf00b100564b88001113a246466682b503a602a47e382c10186008a004c005000e0914118877312322d7c27d8001113a251c05a800312e611b46668c0f00b21cea002c8bb0002227400c8971051a002445d8015000a001c52b8173030e05dc06f4015802e00144788001113a00644b880071232006c141808f002a26fc4d387ab09e2255200dc001113a25c40018973172224144048be3015200b200bc001113a00644b8800511e2001c0d3866d002b23c4000889d014e20e452b8326800b000444e800d107200644b88007002a001400b80ff02ae023a00bc90500022274404801912e2005400b84451581005e02b8016800b00144b740158002227400688390036251c2108007003a00a40828049002a02840884029803a246400c897102fa160409780bd12a90076000889d001a20e400d8947084200644b8800312e60a3400381d317222414404896f023a0f5452f89b10dea18144df89c11fd6025c04f80b10092064c0b782bb018603e40be815901a5006e000889d003225c40018c1f12e500660038001113a000c4b98b911012002c11889470ee611b405a891912aa02ac60788390e76295c216865b0e8a07c41fe834909062f9401780c30089002e122800312e6000444e8809001a00e40278838800f000444e800312e62e44482880910ba002c00d801912e2018c051896f000e00740308838803b2f640ce4007920a000444e800312e6217400c89711012018c4b7800b01460f5c39e88390f4e251c013841d07ba061c003801d02aa04e43ae838d08ee089a013c001113a029c482800312e62024031896f1722246462587b5141619d411c8b55027e09f200cc001113a08c44a3800312e600440138bf90031009e0058231128e25541f58001113a02d4001897308da035c1e582cf11ad006e005885d000625cc000889d120a202445d801b12e2307c4a38027083a018c4b7807b07ba001c01883dd03d600ec00a851e800f0f5c2ec801502ea057400384be804f22ec42e8001113a006c4b8828d123200cc41c8027005100ce5c88339134e1eac62540299176217400189730002227400d8971183e251c210800b062e295c482880900c625bc03d83d7005211c461c804d071a07bc0b5401b802225bc000889d117621740018973120a20240c7879300362fd45f1825313621f040be80330b02251c2e184f70e21006e42e8001113a00444b78809120a000c4b9818f0de622ec00580651072006c01f894700cf0dcc1dd8262807f000444e800312e60ce437689e101dd006e0018973002225bc000889d1176002c0328839067226c43e08e151c7a24147bc86850f0e1a0c42e8809031e1e4c48c80710122251c388820f0036235c18183050b2e0a5c03e866a80370f2c0be803f003501960018973000222744ec82b7128e02bc46b400b90ba000444e800312e6241440488f1001625c4031896f00ca2fe402e824f1722181456487b50f56282c4ed8f61022a39c2032c809120a000444e800312e6002c4b8806312de003441c8b9100ce01943028147042a01a40bb80ac80cb002c4b8806710122414000889d000625cc031896f001a20e43d580650496251c0ab83dd085605f40c38155027205dc00e8fe71559019e404890500022274001897300c625bc5c889191fbe18143da87ab0f66282c4ed872508a217e471e806512aa031c1a4810280cb000444e812f01b1018e1ab818f0f55017613a808e80b30afc0d7818480a30c9c06880f48083000c0408972806f000444e88bb051a000c4b9885d17f22fd415589a712de1eac008897100ea2f1c60f8b17089e01544a34029898616a400e8058800b000c4b98905101205b40024021834e0c7a00dc187064a05dc0364003800623c4000801b00420784028862b00fe00a44b78041006e22ec2d2815302fa061c09780bf10ba2d1c09d821d05ad01066eb8094806f0084028800311e2000400d889d120a202401b82470081015e60a8bfb05f6027c058807680832e4430388d30f6a282c17d815b138100de00d800311e200040108153113a2e4454b40298042014400188f10002227400d86011722054c0908004803700a44b7801b006e22ec0208c4f09f23f1c42e40418c56000c478807f0002227402b88d7051e006c028802912de095c0068839172224144048ac90c0a2d1409f87a90f6a1ec404b86fb14161dd44f689c305e60bd442e8191031205f42c080410b8e170c48c83c707a2154c05b86290d0d015e315800311e201fc0148001113a003441c805710ba00dc45d817d1f5a3f1c0c38063010a00746cf403780ae217400188f10002006c028802912de095c44e800d10722414404801709ee3fa427c842b009205ac01b89470f2a082c0d58fe707560de201bc001113a2b3c4d387ab006d005e5c88ac9182a005c5fd40578006) (ReplayFast.packedGroup 5 0x6a006c009002a001c000889d11e2003441c8049003203fc0ab81c7186e09c200cc019000e0024002801b000625cc30c80731f8d006600a80070012000444e801911e1006e00480150ee625c2004c005000625cc000889d120a202442e8009003625c4031896f004620e44be8947003a01e44d889a70f821eac3c58b17089e015200ec015000222740018973000a217400d8971004620e44be8947083a2414404806312de0f74004861917220f5c00e84bf00aa120c58b8e7301da1ea422d85d71c11008e00a890500022274001897310ba006c4b8880900c625bc1ee8009062e001c0028a57085612a416184c7003a017c12183d701b630dc5fc81af0945006e0048015000a000c4b98001113a0044214896f046218544a38c0508da14dc7b4883901ae1ba41e588d6801300540018973000a1864000889d1722241440488f1027a0034012810b0dbe002420e883900c61f1c3e984f7189e2c543c58f6d1c7a0f742a782590bae194424184c102be034c034833a802b001c002800312e6000444e89051012246400d801511e2044c41c80a7004625c45e88b2311a61a44237845b0f6a1eac1478291141619d44ed88d7055203540e983cb0326008409f8e928047000444e80070036005447881131072029c0018973000a186411889471e02255200ac01b1232001c002800312e6000444e89051012009466684ef17a2234c3da87ab08de116c50589db162a00540118e530c5a1e5c79040238b5e0e140638fc6802b001c000889d000a006c00680530029006e0028001113a2174038801b004e20e403c89a700461eac58b8970804f20244828001113a000c4b9800510ba01c400488f1000e295c29b897100c625bc01a84950339006e404890500022274002885d00e20024478801b1072008c01389708047000c4b98001113a08c40488946803720244828001113a000c4b9800510ba01c400488f10a6e25c4031896f07ae1cf2004cb910e9a0092003c005000625cc000889d11763ccc00380090036008c41c833913621f040208b150a9e0a4a011c01b0012001445d8f33062e000c4b9800114ae04044b781f50951006e45d8001113a00a44b88023005222ec0028f33000e006c02580088053001c00288bb000222740088537008206f441c4009800e00dc0024007800e002445d40238f4a20e2004c0051e66069c1114007800a22ec799800312e6000444e890510122174003800912e2307c031894712de0f5c1ee801d00aa146c60a80a7107100761ee844f08e21e2c0728a5080130014799800312e61864000889d120a2024008896f1dce063c03289470de6019c41c40078002)) (q (ReplayFast.packedGroup 4 0x276c3b485e50c3602c41ca80830b7a0334116843f003d0026000889d000e001400189730022002470c8947016a04c2004c005000e091448c83cd11e2054c001897308ce2414404800b117633343de832916be155c2a88261049a353c0914007800625cc002800701e6000c4b98005000e002441c828912a900260018973000a001c4ec894718522552003c85d000625cc00284670002227400489710dce001c0018973000a000444e800912e239e441c890510ba2024031896f17220adc46b805d0e650026002800312e6000444e800916e220e470e819f128d00360538db112a90026008896f10ba000c4b9800508ce000444e8919001220e40a6864e80130014008896f10ba01c4001897308ce000444e8919079a16fc00389051012276415b894711ae02d430f815107da30fc57f8b930ec60fbc77e84b309561d640a28498800f2414000889d1722000c4b9800510ba23c4404823312de00444b8800706aa054c233802b0f5a0d745e781c10c360e5437f400790122414000889d000625cc002823312de00444b8815308ce2e4448c807103ba0d740968bc90382186c1e28250800b000c4b980050c32001c00a80090036003408980191f8e005c0398283044a05a412081e6802f0f2c00b80208033000444e8007001200340898839008e) (q (ReplayFast.packedGroup 3 0x2a44151894700260a44073819280130024001897300022274002800b0c32001c08988bb1dce251c4ec80f280170024003800312e600142338001113a00344b88245001622ec0898839029a101470e8763128e2d84071400d8012001c002800312e6000444e8e79107200340078b2d13f204dc021400d8002000c4b9889d000e001473c883907322e441e5836111ad002e0048005000625cc000889d001620e4202869f0019002e0088007000a000c4b98001001e0192004c00703a6000c4b9800508ce000444e8b91120a20244788153001225c4666802b15ba1ea43da87ab0f660d744698bcf1792070454b87451416) (ReplayFast.packedGroup 1 0x16c001897300022274002800b1d121f1c35b8a0b000e074c4828809001220e43a98e79029a029c70e809b12e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305422 : (runProg 6 (evenMask 217) (s2305422,get4 s2305422 0) p2305422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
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
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  intro h14 h28 h30 h31 h44 h50 h58 h64 h66 h73 h92 h107 h113 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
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
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3923 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1049 u5 5),Z2154,Z3052⟩,⟨⟨(R u7 Z343 7),Z4013,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1225,(R Z2380 u78 78),Z3380⟩,⟨⟨(R Z598 u92 92),(R Z4087 u107 107),(R Z598 u92 92),(R Z598 u92 92)⟩,(R u31 Z1563 31),Z2656,Z3612⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4163,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R u37 Z1882 37),Z2806,Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3940,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1109,Z2262,(R u57 Z3116 57)⟩,⟨⟨(R u14 Z447 14),Z4030,(R u14 Z447 14),(R u14 Z447 14)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z2430 u107 107),Z3434⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4112,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,(R (R (R Z1654 u92 92) u95 95) u128 128),Z2684,Z3654⟩,⟨Z901,(R u37 Z1914 37),Z2841,Z3835⟩⟩,⟨⟨⟨Z163,Z3958,Z163,Z163⟩,(R u71 Z1174 71),(R u37 Z2291 37),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨(R (R (R Z491 u66 66) u73 73) u78 78),Z4047,(R (R (R Z491 u66 66) u73 73) u78 78),(R (R (R Z491 u66 66) u73 73) u78 78)⟩,(R (R (R (R Z1390 u89 89) u92 92) u95 95) u123 123),Z2483,Z3500⟩,⟨⟨(R u14 Z759 14),Z4131,(R u14 Z759 14),(R u14 Z759 14)⟩,Z1755,(R Z2722 u49 49),Z3713⟩,⟨Z945,(R u101 (R u71 Z2000 71) 101),(R Z2880 u64 64),Z3876⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3995,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1202,(R u14 Z2342 14),Z3319⟩,⟨⟨Z546,Z4064,Z546,Z546⟩,Z1533,Z2594,Z3550⟩,⟨⟨Z794,(R Z4147 u50 50),Z794,Z794⟩,Z1831,Z2780,Z3758⟩,⟨(R Z992 u28 28),Z2056,(R u57 Z2921 57),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3927 u50 50),(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1072 u69 69),(R Z2165 u105 105),(R (R (R Z3076 u28 28) u44 44) u58 58)⟩,⟨⟨(R u71 Z367 71),Z4017,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1231,Z2388,Z3386⟩,⟨⟨(R u14 Z609 14),Z4095,(R u14 Z609 14),(R u14 Z609 14)⟩,(R u31 Z1568 31),Z2666,Z3616⟩,⟨⟨Z869,Z4167,Z869,Z869⟩,(R u101 Z1892 101),Z2811,Z3821⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3944,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1125,Z2266,(R u57 Z3124 57)⟩,⟨⟨(R u14 Z453 14),Z4034,(R u14 Z453 14),(R u14 Z453 14)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2450,Z3443⟩,⟨⟨(R u7 Z716 7),(R Z4116 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R Z1658 u92 92) u128 128),Z2688,Z3661⟩,⟨(R Z911 u66 66),(R u101 Z1933 101),Z2855,Z3858⟩⟩,⟨⟨⟨Z187,Z3982,Z187,Z187⟩,Z1187,(R u101 Z2311 101),Z3211⟩,⟨⟨Z497,Z4051,Z497,Z497⟩,Z1447,(R Z2487 u128 128),Z3509⟩,⟨⟨(R u14 Z769 14),Z4135,(R u14 Z769 14),(R u14 Z769 14)⟩,Z1773,(R u113 (R u101 Z2738 101) 113),Z3719⟩,⟨Z954,Z2025,(R Z2885 u64 64),Z3880⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3999,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1209,Z2346,Z3327⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4069,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1541,(R Z2616 u49 49),Z3566⟩,⟨⟨Z804,Z4151,Z804,Z804⟩,(R Z1843 u44 44),Z2788,Z3762⟩,⟨Z1003,Z2061,(R u57 Z2928 57),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3931,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1083,(R Z2169 u122 122),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R u1 Z398 1),Z4022,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u57 Z1244 57),Z2395,Z3410⟩,⟨⟨(R u14 Z653 14),Z4103,(R u14 Z653 14),(R u14 Z653 14)⟩,(R u31 Z1574 31),Z2675,Z3620⟩,⟨Z881,(R u37 Z1906 37),Z2824,Z3826⟩⟩,⟨⟨⟨Z155,Z3949,Z155,Z155⟩,(R u31 (R u7 Z1143 7) 31),(R Z2270 u107 107),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u14 Z457 14),Z4039,(R u14 Z457 14),(R u14 Z457 14)⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R Z2460 u44 44) u64 64),Z3452⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z4122,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,Z1712,Z2692,Z3668⟩,⟨Z919,(R u101 Z1939 101),Z2860,Z3862⟩⟩,⟨⟨⟨(R u14 Z261 14),Z3987,(R u14 Z261 14),(R u14 Z261 14)⟩,Z1194,Z2330,(R Z3232 u64 64)⟩,⟨⟨Z509,Z4056,Z509,Z509⟩,(R Z1472 u30 30),(R u121 (R u113 Z2525 113) 121),Z3519⟩,⟨⟨(R u14 Z773 14),Z4139,(R u14 Z773 14),(R u14 Z773 14)⟩,(R Z1814 u97 97),Z2755,Z3733⟩,⟨Z969,Z2030,Z2904,Z3885⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4003,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1215,Z2356,Z3335⟩,⟨⟨Z579,(R Z4073 u50 50),Z579,Z579⟩,(R u31 Z1554 31),(R u113 Z2621 113),Z3572⟩,⟨⟨(R u1 Z817 1),(R Z4155 u50 50),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1866,Z2793,Z3786⟩,⟨(R Z1020 u92 92),(R u57 Z2076 57),(R u57 Z3002 57),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3935,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1098 u30 30),(R Z2194 u44 44),(R u57 Z3106 57)⟩,⟨⟨(R u14 Z441 14),(R Z4026 u107 107),(R u14 Z441 14),(R u14 Z441 14)⟩,(R u57 Z1251 57),Z2408,Z3427⟩,⟨⟨(R u14 Z670 14),(R Z4108 u50 50),(R u14 Z670 14),(R u14 Z670 14)⟩,(R u31 Z1614 31),Z2680,Z3644⟩,⟨Z892,(R u37 Z1910 37),Z2833,Z3830⟩⟩,⟨⟨⟨Z159,(R Z3954 u50 50),Z159,Z159⟩,(R u71 Z1158 71),Z2276,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z464,Z4043,Z464,Z464⟩,(R u31 Z1358 31),Z2465,Z3477⟩,⟨⟨(R u71 Z742 71),Z4127,(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z1737 u50 50),Z2699,Z3691⟩,⟨Z926,(R u37 (R u7 Z1974 7) 37),Z2869,Z3868⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z3991 u107 107),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1198,(R u14 Z2336 14),(R (R (R Z3262 u95 95) u123 123) u128 128)⟩,⟨⟨Z519,Z4060,Z519,Z519⟩,Z1527,(R u113 Z2568 113),Z3531⟩,⟨⟨Z777,(R Z4143 u107 107),Z777,Z777⟩,Z1822,Z2768,Z3753⟩,⟨Z982,Z2048,(R Z2909 u128 128),Z3899⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z4009 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1221,Z2367,Z3352⟩,⟨⟨Z594,Z4077,Z594,Z594⟩,(R u31 Z1558 31),Z2652,Z3579⟩,⟨⟨(R u65 Z843 65),Z4159,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1870,Z2797,Z3792⟩,⟨Z1025,(R (R Z2140 u44 44) u58 58),(R u57 Z3012 57),Z3919⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3924 u107 107),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1051,Z2156,(R (R (R Z3073 u44 44) u58 58) u64 64)⟩,⟨⟨(R u7 Z344 7),Z4014,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1226,Z2382,Z3382⟩,⟨⟨Z599,Z4089,Z599,Z599⟩,(R u31 Z1564 31),Z2657,Z3613⟩,⟨⟨Z864,Z4164,Z864,Z864⟩,(R u37 Z1883 37),Z2807,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3941,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1117,Z2263,(R u57 Z3117 57)⟩,⟨⟨Z450,Z4031,Z450,Z450⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z2434 u107 107),Z3436⟩,⟨⟨(R (R u14 Z678 14) u30 30),Z4113,(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,(R (R (R Z1655 u92 92) u95 95) u128 128),Z2685,Z3656⟩,⟨Z903,(R u37 Z1915 37),Z2843,Z3839⟩⟩,⟨⟨⟨Z164,Z3959,Z164,Z164⟩,Z1182,(R u37 Z2294 37),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z493,Z4048,Z493,Z493⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),(R Z2484 u128 128),Z3501⟩,⟨⟨(R u14 Z761 14),(R Z4132 u107 107),(R u14 Z761 14),(R u14 Z761 14)⟩,(R (R Z1761 u66 66) u97 97),(R u101 Z2729 101),Z3715⟩,⟨Z948,Z2011,(R Z2881 u64 64),Z3877⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3996,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1203,Z2343,Z3321⟩,⟨⟨(R Z567 u28 28),Z4065,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1535,Z2604,Z3551⟩,⟨⟨Z801,Z4148,Z801,Z801⟩,Z1837,Z2781,Z3759⟩,⟨(R Z994 u28 28),Z2057,(R u57 Z2922 57),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3928 u50 50),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1076,(R (R Z2166 u105 105) u122 122),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 Z368 71),Z4018,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1232,Z2389,Z3388⟩,⟨⟨(R Z625 u5 5),Z4097,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u31 Z1569 31),Z2667,Z3617⟩,⟨Z875,(R u101 Z1901 101),Z2813,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3945,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1135 7),Z2267,Z3158⟩,⟨⟨Z454,Z4035,Z454,Z454⟩,(R (R Z1335 u89 89) u92 92),(R (R Z2456 u44 44) u64 64),Z3445⟩,⟨⟨(R u31 (R u7 Z719 7) 31),Z4118,(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,(R u37 (R u1 Z1666 1) 37),Z2689,Z3663⟩,⟨(R Z913 u66 66),(R u101 Z1934 101),Z2856,Z3859⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3983,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1189,(R u101 Z2317 101),(R u31 Z3226 31)⟩,⟨⟨Z499,Z4053,Z499,Z499⟩,(R u31 Z1459 31),(R u121 (R u113 Z2516 113) 121),Z3510⟩,⟨⟨(R u14 Z770 14),Z4136,(R u14 Z770 14),(R u14 Z770 14)⟩,Z1787,(R u101 Z2742 101),Z3721⟩,⟨Z958,Z2026,Z2886,Z3881⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4000,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1210,(R u14 Z2347 14),Z3328⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4070,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1544,(R Z2618 u49 49),Z3568⟩,⟨⟨(R Z808 u78 78),Z4152,(R Z808 u78 78),(R Z808 u78 78)⟩,(R Z1844 u44 44),Z2790,Z3763⟩,⟨(R Z1017 u92 92),(R u57 Z2067 57),(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3932,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1088,Z2185,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u1 Z401 1),Z4023,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u57 Z1245 57),Z2401,Z3413⟩,⟨⟨(R u14 Z663 14),Z4105,(R u14 Z663 14),(R u14 Z663 14)⟩,(R u31 Z1577 31),Z2677,Z3632⟩,⟨(R Z887 u50 50),(R u37 Z1907 37),Z2829,Z3827⟩⟩,⟨⟨⟨Z156,Z3951,Z156,Z156⟩,(R u31 (R u7 Z1146 7) 31),(R Z2271 u107 107),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u14 Z458 14),Z4040,(R u14 Z458 14),(R u14 Z458 14)⟩,(R (R Z1339 u89 89) u122 122),(R (R Z2461 u44 44) u64 64),Z3454⟩,⟨⟨(R u71 Z733 71),Z4124,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1723,Z2693,Z3670⟩,⟨Z921,(R u37 (R u7 Z1962 7) 37),Z2862,Z3863⟩⟩,⟨⟨⟨(R u14 Z262 14),Z3988,(R u14 Z262 14),(R u14 Z262 14)⟩,Z1195,Z2332,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z512,(R Z4057 u107 107),Z512,Z512⟩,(R (R (R Z1495 u89 89) u95 95) u125 125),(R u121 (R u113 Z2529 113) 121),Z3524⟩,⟨⟨(R u14 Z774 14),(R Z4140 u107 107),(R u14 Z774 14),(R u14 Z774 14)⟩,(R (R Z1817 u97 97) u107 107),Z2757,Z3737⟩,⟨Z970,Z2031,(R Z2906 u128 128),Z3886⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4005,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1217,Z2358,Z3337⟩,⟨⟨Z581,Z4074,Z581,Z581⟩,(R u31 Z1555 31),Z2627,Z3574⟩,⟨⟨(R u1 Z823 1),(R Z4156 u50 50),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1867,Z2794,Z3787⟩,⟨(R Z1021 u92 92),(R u57 Z2080 57),(R u57 Z3003 57),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3936,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1100 u30 30),(R Z2195 u44 44),(R u57 Z3110 57)⟩,⟨⟨Z443,Z4027,Z443,Z443⟩,(R u57 Z1253 57),Z2411,Z3430⟩,⟨⟨(R (R u14 Z673 14) u30 30),Z4109,(R (R u14 Z673 14) u30 30),(R (R u14 Z673 14) u30 30)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2681,Z3645⟩,⟨Z894,(R u37 Z1911 37),Z2834,Z3831⟩⟩,⟨⟨⟨Z160,Z3955,Z160,Z160⟩,(R u71 Z1165 71),(R u37 Z2278 37),Z3204⟩,⟨⟨Z482,(R Z4044 u50 50),Z482,Z482⟩,(R Z1365 u28 28),Z2468,Z3483⟩,⟨⟨(R u71 Z746 71),Z4128,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1749,Z2700,Z3707⟩,⟨Z932,(R u101 (R u71 Z1988 71) 101),Z2872,Z3873⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u78 78),Z3992,(R (R (R Z295 u66 66) u69 69) u78 78),(R (R (R Z295 u66 66) u69 69) u78 78)⟩,Z1199,(R u14 Z2339 14),(R (R (R Z3263 u95 95) u123 123) u125 125)⟩,⟨⟨Z525,Z4061,Z525,Z525⟩,Z1528,(R u113 Z2570 113),Z3534⟩,⟨⟨Z778,(R Z4144 u107 107),Z778,Z778⟩,Z1824,Z2769,Z3754⟩,⟨Z983,Z2051,(R Z2910 u128 128),Z3900⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4010,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1222,Z2369,Z3353⟩,⟨⟨(R Z595 u92 92),Z4078,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u31 Z1559 31),Z2653,Z3589⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4160,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,(R u37 Z1874 37),Z2799,Z3794⟩,⟨Z1028,(R (R Z2141 u44 44) u58 58),(R u57 Z3013 57),Z3920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3925,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1054,Z2161,(R (R (R Z3074 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z365 71),Z4015,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1227,Z2383,Z3384⟩,⟨⟨(R u14 Z602 14),(R Z4091 u50 50),(R u14 Z602 14),(R u14 Z602 14)⟩,(R u31 Z1565 31),Z2664,Z3614⟩,⟨⟨Z865,Z4165,Z865,Z865⟩,(R u37 (R Z1888 u5 5) 37),Z2808,Z3816⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3942,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1120,Z2264,(R u57 Z3118 57)⟩,⟨⟨(R u14 Z451 14),Z4032,(R u14 Z451 14),(R u14 Z451 14)⟩,(R (R Z1312 u28 28) u58 58),Z2435,Z3437⟩,⟨⟨(R u7 Z710 7),Z4114,(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z1656 u95 95) u128 128),Z2686,Z3658⟩,⟨Z905,Z1931,Z2847,Z3840⟩⟩,⟨⟨⟨Z184,Z3980,Z184,Z184⟩,Z1183,Z2299,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z494,Z4049,Z494,Z494⟩,(R (R (R Z1392 u92 92) u95 95) u123 123),(R Z2485 u128 128),Z3505⟩,⟨⟨(R u14 Z762 14),Z4133,(R u14 Z762 14),(R u14 Z762 14)⟩,(R (R Z1763 u66 66) u97 97),(R u113 (R u101 Z2732 101) 113),Z3716⟩,⟨Z950,Z2022,(R Z2883 u64 64),Z3878⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3997,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1205,(R u14 Z2344 14),Z3322⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4067,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1537,Z2613,Z3563⟩,⟨⟨Z802,Z4149,Z802,Z802⟩,(R Z1839 u44 44),Z2783,Z3760⟩,⟨(R Z995 u28 28),Z2059,(R u57 Z2924 57),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3929,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1079,(R (R Z2167 u105 105) u122 122),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R u1 Z389 1),Z4019,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u57 Z1239 57),Z2392,Z3390⟩,⟨⟨(R (R (R Z646 u69 69) u73 73) u78 78),Z4099,(R (R (R Z646 u69 69) u73 73) u78 78),(R (R (R Z646 u69 69) u73 73) u78 78)⟩,(R u31 Z1571 31),(R Z2670 u50 50),Z3618⟩,⟨Z876,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2815,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3946,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u31 (R u7 Z1137 7) 31),Z2268,Z3166⟩,⟨⟨Z455,Z4036,Z455,Z455⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),(R Z2457 u44 44),Z3446⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R Z4120 u50 50),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,(R u37 (R u1 Z1672 1) 37),Z2690,Z3665⟩,⟨(R Z915 u66 66),(R u101 Z1936 101),Z2858,Z3860⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3984,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1191,(R (R Z2325 u105 105) u125 125),(R u31 Z3230 31)⟩,⟨⟨Z500,Z4054,Z500,Z500⟩,(R u31 Z1461 31),(R u121 (R u113 Z2519 113) 121),Z3512⟩,⟨⟨(R u14 Z771 14),Z4137,(R u14 Z771 14),(R u14 Z771 14)⟩,Z1788,(R u113 (R u101 Z2745 101) 113),Z3722⟩,⟨Z961,Z2028,Z2889,Z3882⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4001,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1212,(R u14 Z2348 14),Z3331⟩,⟨⟨Z573,(R Z4071 u107 107),Z573,Z573⟩,(R Z1547 u78 78),Z2619,Z3569⟩,⟨⟨Z811,(R Z4153 u50 50),Z811,Z811⟩,Z1856,Z2791,Z3764⟩,⟨(R Z1018 u92 92),(R u57 Z2070 57),(R u57 Z3000 57),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3933,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1089,(R Z2191 u44 44),(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨Z410,Z4024,Z410,Z410⟩,(R u57 Z1248 57),Z2404,Z3424⟩,⟨⟨(R u14 Z665 14),(R Z4106 u107 107),(R u14 Z665 14),(R u14 Z665 14)⟩,(R u31 Z1579 31),Z2678,Z3633⟩,⟨(R Z889 u50 50),(R u37 Z1908 37),Z2830,Z3828⟩⟩,⟨⟨⟨Z157,(R Z3952 u107 107),Z157,Z157⟩,(R u7 Z1148 7),(R Z2272 u107 107),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u14 Z459 14),Z4041,(R u14 Z459 14),(R u14 Z459 14)⟩,Z1341,Z2462,Z3456⟩,⟨⟨(R u71 Z736 71),Z4125,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1727,Z2696,Z3674⟩,⟨Z922,(R u37 (R u7 Z1971 7) 37),Z2863,Z3864⟩⟩,⟨⟨⟨(R u14 Z264 14),Z3989,(R u14 Z264 14),(R u14 Z264 14)⟩,Z1196,(R u14 Z2333 14),(R (R (R (R Z3259 u95 95) u123 123) u125 125) u128 128)⟩,⟨⟨Z514,Z4058,Z514,Z514⟩,(R (R (R Z1496 u89 89) u95 95) u125 125),(R u121 (R u113 Z2532 113) 121),Z3528⟩,⟨⟨Z775,(R (R Z4141 u50 50) u107 107),Z775,Z775⟩,Z1818,Z2762,Z3750⟩,⟨Z971,Z2033,(R Z2907 u128 128),Z3895⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4006,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1219,Z2361,Z3339⟩,⟨⟨Z585,Z4075,Z585,Z585⟩,(R u31 Z1556 31),(R Z2645 u123 123),Z3575⟩,⟨⟨(R Z833 u49 49),(R Z4157 u50 50),(R Z833 u49 49),(R Z833 u49 49)⟩,Z1868,Z2795,Z3789⟩,⟨(R Z1022 u92 92),Z2117,(R u57 Z3010 57),Z3915⟩⟩⟩,⟨⟨⟨⟨Z88,Z3937,Z88,Z88⟩,(R Z1101 u30 30),Z2260,(R u57 Z3111 57)⟩,⟨⟨Z444,(R Z4028 u50 50),Z444,Z444⟩,(R u57 Z1254 57),Z2412,Z3432⟩,⟨⟨(R (R u14 Z675 14) u30 30),Z4110,(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,Z1646,Z2682,Z3651⟩,⟨Z895,(R u37 Z1912 37),Z2837,Z3832⟩⟩,⟨⟨⟨Z161,Z3956,Z161,Z161⟩,(R u71 Z1167 71),(R u37 Z2285 37),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨(R (R (R Z487 u66 66) u73 73) u78 78),Z4045,(R (R (R Z487 u66 66) u73 73) u78 78),(R (R (R Z487 u66 66) u73 73) u78 78)⟩,(R (R (R Z1388 u89 89) u92 92) u95 95),Z2476,Z3488⟩,⟨⟨(R u71 Z749 71),Z4129,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1750,(R u37 Z2703 37),Z3708⟩,⟨Z938,(R u101 (R u71 Z1997 71) 101),Z2875,Z3874⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z3993 u50 50),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1200,Z2340,Z3317⟩,⟨⟨(R (R Z541 u73 73) u107 107),Z4062,(R (R Z541 u73 73) u107 107),(R (R Z541 u73 73) u107 107)⟩,Z1530,Z2580,Z3545⟩,⟨⟨Z790,(R Z4145 u107 107),Z790,Z790⟩,Z1825,Z2773,Z3756⟩,⟨Z989,Z2054,(R Z2911 u128 128),Z3901⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z4011 u50 50),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1223,Z2372,Z3372⟩,⟨⟨(R Z596 u92 92),Z4079,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u31 Z1560 31),Z2654,Z3609⟩,⟨⟨(R u65 Z849 65),Z4161,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u37 Z1875 37),Z2802,Z3801⟩,⟨Z1032,(R Z2142 u58 58),(R u57 Z3014 57),Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z3926,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z1058,(R (R Z2164 u105 105) u122 122),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 Z366 71),Z4016,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1228,Z2385,Z3385⟩,⟨⟨(R u14 Z605 14),Z4093,(R u14 Z605 14),(R u14 Z605 14)⟩,(R u31 Z1566 31),Z2665,Z3615⟩,⟨⟨Z866,Z4166,Z866,Z866⟩,(R u101 Z1891 101),Z2810,Z3820⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3943,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1124,Z2265,(R u57 Z3123 57)⟩,⟨⟨(R u14 Z452 14),Z4033,(R u14 Z452 14),(R u14 Z452 14)⟩,(R (R Z1313 u30 30) u58 58),Z2439,Z3439⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z4115,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,(R (R (R Z1657 u92 92) u95 95) u128 128),Z2687,Z3660⟩,⟨Z908,(R u101 Z1932 101),Z2850,Z3854⟩⟩,⟨⟨⟨Z185,Z3981,Z185,Z185⟩,Z1184,(R u101 Z2304 101),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z496,Z4050,Z496,Z496⟩,(R (R (R Z1393 u89 89) u95 95) u123 123),(R Z2486 u128 128),Z3508⟩,⟨⟨Z764,(R Z4134 u50 50),Z764,Z764⟩,Z1765,(R u101 Z2736 101),Z3718⟩,⟨Z952,Z2023,(R Z2884 u64 64),Z3879⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3998,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1206,(R u14 Z2345 14),Z3324⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4068,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1539,(R Z2615 u49 49),Z3564⟩,⟨⟨Z803,Z4150,Z803,Z803⟩,(R Z1842 u44 44),Z2784,Z3761⟩,⟨(R Z996 u28 28),Z2060,(R u57 Z2925 57),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3930,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1080,(R (R Z2168 u105 105) u122 122),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R u1 Z395 1),Z4020,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u57 Z1242 57),Z2394,Z3408⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u78 78),Z4101,(R (R (R Z647 u69 69) u73 73) u78 78),(R (R (R Z647 u69 69) u73 73) u78 78)⟩,(R u31 Z1572 31),Z2674,Z3619⟩,⟨Z878,Z1905,Z2817,Z3825⟩⟩,⟨⟨⟨Z141,Z3948,Z141,Z141⟩,(R u7 Z1139 7),Z2269,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z456,Z4038,Z456,Z456⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R Z2458 u44 44) u64 64),Z3451⟩,⟨⟨(R u7 Z723 7),(R Z4121 u50 50),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u37 (R u1 Z1677 1) 37),Z2691,Z3666⟩,⟨Z917,(R u101 Z1937 101),Z2859,Z3861⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3985,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1193,Z2329,(R u31 Z3231 31)⟩,⟨⟨Z503,Z4055,Z503,Z503⟩,(R u31 Z1463 31),(R u121 (R u113 Z2523 113) 121),Z3515⟩,⟨⟨(R u14 Z772 14),Z4138,(R u14 Z772 14),(R u14 Z772 14)⟩,(R (R Z1813 u97 97) u107 107),Z2753,Z3724⟩,⟨Z966,Z2029,Z2892,Z3883⟩⟩,⟨⟨⟨Z334,Z4002,Z334,Z334⟩,Z1213,(R u14 Z2349 14),Z3333⟩,⟨⟨Z576,Z4072,Z576,Z576⟩,(R Z1550 u78 78),(R Z2620 u49 49),Z3570⟩,⟨⟨(R u1 Z814 1),(R Z4154 u50 50),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1865,Z2792,Z3784⟩,⟨Z1019,(R u57 Z2074 57),(R u57 Z3001 57),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3934,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1092,(R Z2193 u44 44),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z440,Z4025,Z440,Z440⟩,(R u57 Z1250 57),Z2406,Z3425⟩,⟨⟨(R u14 Z667 14),Z4107,(R u14 Z667 14),(R u14 Z667 14)⟩,Z1606,Z2679,Z3635⟩,⟨Z891,(R u37 Z1909 37),Z2832,Z3829⟩⟩,⟨⟨⟨Z158,Z3953,Z158,Z158⟩,(R u31 (R u7 Z1149 7) 31),(R Z2274 u107 107),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z460,(R Z4042 u107 107),Z460,Z460⟩,(R u31 Z1353 31),Z2463,Z3458⟩,⟨⟨(R u71 Z740 71),Z4126,(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z1735 u50 50),Z2697,Z3689⟩,⟨Z924,(R u37 (R u7 Z1973 7) 37),Z2865,Z3866⟩⟩,⟨⟨⟨(R u14 Z267 14),Z3990,(R u14 Z267 14),(R u14 Z267 14)⟩,Z1197,Z2335,(R (R (R (R Z3260 u95 95) u123 123) u125 125) u128 128)⟩,⟨⟨Z515,(R Z4059 u50 50),Z515,Z515⟩,(R (R (R Z1499 u89 89) u95 95) u125 125),(R u113 (R Z2537 u97 97) 113),Z3530⟩,⟨⟨Z776,(R Z4142 u107 107),Z776,Z776⟩,Z1819,Z2767,Z3752⟩,⟨Z973,Z2034,Z2908,Z3896⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4008,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1220,Z2366,Z3351⟩,⟨⟨(R Z593 u92 92),Z4076,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u31 Z1557 31),Z2647,Z3577⟩,⟨⟨(R u65 Z840 65),Z4158,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1869,Z2796,Z3791⟩,⟨Z1023,(R (R Z2138 u44 44) u58 58),(R u57 Z3011 57),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3938,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1102 u30 30),Z2261,(R u57 Z3112 57)⟩,⟨⟨(R u14 Z446 14),Z4029,(R u14 Z446 14),(R u14 Z446 14)⟩,Z1288,Z2418,Z3433⟩,⟨⟨(R (R u14 Z676 14) u30 30),Z4111,(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,(R (R Z1653 u92 92) u95 95),Z2683,Z3652⟩,⟨Z899,(R u37 Z1913 37),Z2839,Z3833⟩⟩,⟨⟨⟨Z162,Z3957,Z162,Z162⟩,(R u71 Z1171 71),(R u37 Z2290 37),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨(R (R (R Z488 u66 66) u73 73) u78 78),Z4046,(R (R (R Z488 u66 66) u73 73) u78 78),(R (R (R Z488 u66 66) u73 73) u78 78)⟩,(R (R (R (R Z1389 u89 89) u92 92) u95 95) u123 123),(R Z2482 u128 128),Z3496⟩,⟨⟨Z758,Z4130,Z758,Z758⟩,Z1752,(R u37 Z2716 37),Z3710⟩,⟨Z940,(R u101 (R u71 Z1999 71) 101),Z2878,Z3875⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3994,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1201,Z2341,Z3318⟩,⟨⟨(R (R Z545 u73 73) u107 107),Z4063,(R (R Z545 u73 73) u107 107),(R (R Z545 u73 73) u107 107)⟩,Z1531,(R Z2593 u122 122),Z3547⟩,⟨⟨Z791,(R Z4146 u107 107),Z791,Z791⟩,Z1830,(R Z2776 u50 50),Z3757⟩,⟨(R Z991 u28 28),Z2055,(R u57 Z2919 57),Z3902⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4012,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1224,(R Z2377 u78 78),Z3373⟩,⟨⟨(R Z597 u92 92),Z4085,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u31 Z1562 31),Z2655,Z3610⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4162,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R u37 Z1876 37),Z2804,Z3803⟩,⟨(R Z1046 u5 5),(R (R Z2143 u44 44) u58 58),(R u57 Z3015 57),Z3922⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
