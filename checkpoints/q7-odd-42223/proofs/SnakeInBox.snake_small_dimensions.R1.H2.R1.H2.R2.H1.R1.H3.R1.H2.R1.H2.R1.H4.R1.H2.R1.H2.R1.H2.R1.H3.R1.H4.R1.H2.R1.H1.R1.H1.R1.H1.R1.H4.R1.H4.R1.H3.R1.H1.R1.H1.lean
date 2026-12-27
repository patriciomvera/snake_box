import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def s2479892 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3309935) (lf 155653) (lf 155653)) (lf 55528088969221) (lf 44535120453701) (lf 131407143526599)) (node (node (lf 112711552966797) (lf 10469629980) (lf 112711552966797) (lf 112711552966797)) (lf 8560118009301034123400) (lf 1958095) (lf 17114718443)) (node (node (lf 47832447000599) (lf 109964048269376) (lf 47832447000599) (lf 47832447000599)) (lf 3691421747) (lf 5973385241) (lf 7986667575)) (node (lf 3468267126628559306774) (lf 173727132581916) (lf 9371950412022486253726) (lf 3227927))) (node (node (node (lf 4630814725) (lf 12214919222) (lf 4630814725) (lf 4630814725)) (lf 125905424130181) (lf 8560262142083443769540) (lf 7047274537)) (node (node (lf 1433735) (lf 13892911144) (lf 1433735) (lf 1433735)) (lf 130303739125925) (lf 8265082710607389065360) (lf 17248919729)) (node (node (lf 7896026202252887867526) (lf 14362001475) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 3557179428) (lf 6376087635) (lf 2056427)) (node (lf 53328528777241) (lf 106115288670369) (lf 141302345474257) (lf 3178801))) (node (node (node (lf 1122439) (lf 15033491552) (lf 1122439) (lf 1122439)) (lf 88859811084653856798556166) (lf 1794255) (lf 1049465172316979368)) (node (node (lf 11879587985) (lf 14362706006) (lf 11879587985) (lf 11879587985)) (lf 4228243495) (lf 48384216547396) (lf 811091)) (node (node (lf 1269787) (lf 126457259802696) (lf 1269787) (lf 1269787)) (lf 101717107859607) (lf 53332555767885) (lf 1153061709118619886)) (node (lf 88521223381137) (lf 1630403) (lf 15772459235) (lf 3195205))) (node (node (node (lf 92919001325701) (lf 10201194520) (lf 92919001325701) (lf 92919001325701)) (lf 26940786663433) (lf 14027432077) (lf 1639370194860933196)) (node (node (lf 12147990675) (lf 126455917625396) (lf 12147990675) (lf 12147990675)) (lf 106114751783085) (lf 1777753) (lf 1859795)) (node (node (lf 10537361549) (lf 15301640276) (lf 10537361549) (lf 10537361549)) (lf 106115288604825) (lf 69825498701911) (lf 3285391)) (node (lf 3422904355) (lf 125907571875973) (lf 9003074085041039229124) (lf 3342673)))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (lf 10773348927598900822020) (lf 3837319128084159971396) (lf 131407143297191)) (node (node (lf 385041) (lf 123155772080156) (lf 385041) (lf 385041)) (lf 96218878664867) (lf 53331750363153) (lf 140203773485287)) (node (node (lf 84023517546408279781031942) (lf 117660629778496) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3691405331) (lf 5973286937) (lf 16577781975)) (node (lf 10671579287) (lf 69823350956079) (lf 436900847076180048) (lf 3244315))) (node (node (node (lf 13221568645) (lf 1105987) (lf 13221568645) (lf 13221568645)) (lf 125906229436549) (lf 8560262142083443769480) (lf 57731139051561)) (node (node (lf 927837191354318982) (lf 125355600674856) (lf 927837191354318982) (lf 927837191354318982)) (lf 130304007577741) (lf 5704933395) (lf 1153052362330144944)) (node (node (lf 48380189523976) (lf 15301640259) (lf 48380189523976) (lf 48380189523976)) (lf 16443187381) (lf 14832853203) (lf 893021)) (node (lf 53328528744465) (lf 106115221553312) (lf 9445746397716005191840) (lf 3277107))) (node (node (node (lf 1122313) (lf 15436144742) (lf 1122313) (lf 1122313)) (lf 100617059377319) (lf 1925339) (lf 7449960547)) (node (node (lf 1204243) (lf 17047060606) (lf 1204243) (lf 1204243)) (lf 11879702695) (lf 47834326425623) (lf 2023669)) (node (node (lf 14698127515) (lf 14362001487) (lf 14698127515) (lf 14698127515)) (lf 9076626847213796245654) (lf 6510321693) (lf 1148555360443678942)) (node (lf 123705863938193) (lf 46734412161093) (lf 8634112179769926238370) (lf 3227975))) (node (node (node (lf 110512261177481) (lf 123155503644696) (lf 110512261177481) (lf 110512261177481)) (lf 468400752277372936) (lf 15906611405) (lf 15906676941)) (node (node (lf 12147990661) (lf 13087719478) (lf 12147990661) (lf 12147990661)) (lf 12953460911) (lf 48934106603545) (lf 16443547829)) (node (node (lf 14832378013) (lf 125358687682646) (lf 14832378013) (lf 14832378013)) (lf 864792845361676440) (lf 69825364418591) (lf 3178761)) (node (lf 12013838499) (lf 1026930679425286276) (lf 9003074083391570215076) (lf 3162463)))) (node (node (node (node (lf 1335431) (lf 10470088732) (lf 1335431) (lf 1335431)) (lf 99517413499043) (lf 114912455614661) (lf 9076843046387410583718)) (node (node (lf 647199) (lf 11544100904) (lf 647199) (lf 647199)) (lf 11745452195) (lf 14027432137) (lf 16040960233)) (node (node (lf 118208171548823) (lf 139650862661696) (lf 118208171548823) (lf 118208171548823)) (lf 12148170915) (lf 123709622395033) (lf 1040507)) (node (lf 1318945) (lf 11732417495893667069982) (lf 436899747296051232) (lf 3178789))) (node (node (node (lf 1351813) (lf 1695751) (lf 1351813) (lf 1351813)) (lf 30239321546787) (lf 745551) (lf 128108608659625)) (node (node (lf 3288473609) (lf 12215222326) (lf 3288473609) (lf 3288473609)) (lf 1062946280693907596) (lf 14698602707) (lf 1153051262549885104)) (node (node (lf 12416393367) (lf 17046683715) (lf 12416393367) (lf 12416393367)) (lf 34638307680279) (lf 14698569883) (lf 69827243532351)) (node (lf 87046200935750735069642768) (lf 1153027619828400288) (lf 1859683) (lf 3277117))) (node (node (node (lf 22541666230281) (lf 92369177608216) (lf 22541666230281) (lf 22541666230281)) (lf 127005875364007) (lf 6241787981) (lf 15906726115)) (node (node (lf 369322658980085779) (lf 13087703092) (lf 369322658980085779) (lf 369322658980085779)) (lf 16040452263) (lf 4353827965996922093590) (lf 2007219)) (node (node (lf 981871590655615122) (lf 15301640271) (lf 981871590655615122) (lf 981871590655615122)) (lf 101717107974313) (lf 123709890863261) (lf 17248821441)) (node (lf 123708011454617) (lf 55530236715013) (lf 59930162520101) (lf 3195211))) (node (node (node (lf 7379454317793297612932) (lf 92369446043676) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 128104447402149) (lf 1695823) (lf 1067481769849749676)) (node (node (lf 98966248243332) (lf 12214501430) (lf 98966248243332) (lf 98966248243332)) (lf 106114751766673) (lf 5973401673) (lf 974951)) (node (node (lf 2214846487) (lf 126458870415456) (lf 2214846487) (lf 2214846487)) (lf 16778674346) (lf 140202833862875) (lf 3195149)) (node (lf 15235113123) (lf 98530627489893313900199942) (lf 61029808365639) (lf 3318163)))) (node (node (node (node (lf 873787397950718084) (lf 1409159) (lf 873787397950718084) (lf 873787397950718084)) (lf 95119098552453) (lf 119310502125705) (lf 7047274597)) (node (node (lf 1302673) (lf 11274838056) (lf 1302673) (lf 1302673)) (lf 97318390292645) (lf 15101206729) (lf 16040927441)) (node (node (lf 118209782145171) (lf 1597519) (lf 118209782145171) (lf 118209782145171)) (lf 12282388627) (lf 123159866572952) (lf 8523833435)) (node (lf 53328528793625) (lf 4362592289) (lf 141302345490641) (lf 3227943))) (node (node (node (lf 73735) (lf 1106004) (lf 73735) (lf 73735)) (lf 56628540153895) (lf 1695949) (lf 15638241481)) (node (node (lf 5436219409) (lf 13423181896) (lf 5436219409) (lf 5436219409)) (lf 3288719399) (lf 51132995625029) (lf 974899)) (node (node (lf 12416393353) (lf 13422461000) (lf 12416393353) (lf 12416393353)) (lf 531458844581576742) (lf 53332555817045) (lf 572024230804963390)) (node (lf 123705863954589) (lf 581699) (lf 7181492323) (lf 3244351))) (node (node (node (lf 79790579942186610048679940) (lf 105563317338136) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8486322024707362447494) (lf 7315628109) (lf 9224444023324234498218)) (node (node (lf 10403111059) (lf 12080283700) (lf 10403111059) (lf 10403111059)) (lf 35737416572945) (lf 9076798002144061571222) (lf 2023603)) (node (node (lf 414348759850500108) (lf 17046683727) (lf 414348759850500108) (lf 414348759850500108)) (lf 101717107875993) (lf 123160135041180) (lf 3195139)) (node (lf 1335331) (lf 97926681079912863791333380) (lf 486445941139456036) (lf 3342667))) (node (node (node (lf 112710479126669) (lf 105563585773596) (lf 112710479126669) (lf 112710479126669)) (lf 6789194545579406164104) (lf 909391) (lf 69826438291503)) (node (node (lf 30238247673875) (lf 126456051843126) (lf 30238247673875) (lf 30238247673875)) (lf 12953460905) (lf 6510288981) (lf 8523800663)) (node (node (lf 6375596059) (lf 139653412798566) (lf 6375596059) (lf 6375596059)) (lf 4362510365) (lf 140202699612375) (lf 3260687)) (node (lf 55528088969251) (lf 7896134315035445444742) (lf 4353900032388126785574) (lf 3260781))))) (node (node (node (node (node (lf 286725) (lf 3342703) (lf 286725) (lf 286725)) (lf 55528894275589) (lf 40136939708425) (lf 131407143526567)) (node (node (lf 918820095555379332) (lf 13892812828) (lf 918820095555379332) (lf 918820095555379332)) (lf 8560118009301034107016) (lf 1712209) (lf 17114718439)) (node (node (lf 47832446984211) (lf 12885549120) (lf 47832446984211) (lf 47832446984211)) (lf 3557187619) (lf 6510288969) (lf 17114783975)) (node (lf 10805829787) (lf 35738356211759) (lf 1843297) (lf 3277079))) (node (node (node (lf 9463472261) (lf 12885426183) (lf 9463472261) (lf 9463472261)) (lf 99517413499013) (lf 7969930299079227113608) (lf 57731273269289)) (node (node (lf 1433759) (lf 11274977320) (lf 1433759) (lf 1433759)) (lf 130303739125901) (lf 1728595) (lf 17248886961)) (node (node (lf 1253401) (lf 14362894422) (lf 1253401) (lf 1253401)) (lf 12416622771) (lf 6376087579) (lf 2056411)) (node (lf 53328528777233) (lf 141300197695665) (lf 141302345441441) (lf 3211569))) (node (node (node (lf 1237127) (lf 15301640199) (lf 1237127) (lf 1237127)) (lf 88859811120685952352403462) (lf 1925327) (lf 1925227)) (node (node (lf 14027071633) (lf 15033794656) (lf 14027071633) (lf 14027071633)) (lf 7449468967) (lf 50583239802948) (lf 811059)) (node (node (lf 1270064574955216914) (lf 139651399532616) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 828762948696850582) (lf 6510321749) (lf 1153061709118619870)) (node (lf 106113677893785) (lf 1728707) (lf 15369789603) (lf 3227973))) (node (node (node (lf 110512261111941) (lf 13892780056) (lf 110512261111941) (lf 110512261111941)) (lf 26940786647049) (lf 14832738501) (lf 15906726117)) (node (node (lf 10537345157) (lf 139650057355316) (lf 10537345157) (lf 10537345157)) (lf 11879702701) (lf 53332287348821) (lf 1859763)) (node (node (lf 14832345243) (lf 15435874388) (lf 14832345243) (lf 14832345243)) (lf 864792845495992472) (lf 53332690001951) (lf 3293443)) (node (lf 3615787041520735256611) (lf 125907840311429) (lf 9003074085041039229092) (lf 3227987)))) (node (node (node (node (lf 1335429) (lf 10200743943) (lf 1335429) (lf 1335429)) (lf 95119098552483) (lf 3837319124235667931144) (lf 9076870068535266394310)) (node (node (lf 647185) (lf 125354795368476) (lf 647185) (lf 647185)) (lf 11745468587) (lf 12396576851988690042896) (lf 131407411994799)) (node (node (lf 100615582834835) (lf 123158187999296) (lf 100615582834835) (lf 100615582834835)) (lf 11289650596080848748562) (lf 123709622509769) (lf 16577781943)) (node (lf 14966579355) (lf 69823350956063) (lf 436900847076180000) (lf 3178785))) (node (node (node (lf 1155205) (lf 1597575) (lf 1155205) (lf 1155205)) (lf 6641602578041397330052) (lf 8560262142083443753096) (lf 7047028777)) (node (node (lf 1187857) (lf 126455112319016) (lf 1187857) (lf 1187857)) (lf 130303739076749) (lf 6107619411) (lf 1071986469257216176)) (node (node (lf 396334361072549896) (lf 15302418532) (lf 396334361072549896) (lf 396334361072549896)) (lf 16443154597) (lf 16846135515) (lf 8188166236)) (node (lf 53330676293657) (lf 140750441873584) (lf 9445746397716005126304) (lf 3178813))) (node (node (node (lf 22541666164741) (lf 17046683655) (lf 22541666164741) (lf 22541666164741)) (lf 127005338443943) (lf 1053962173398220994) (lf 7449960491)) (node (node (lf 1812127763) (lf 100067638165556) (lf 1812127763) (lf 1812127763)) (lf 16040468655) (lf 52232641372183) (lf 2056437)) (node (node (lf 10671579283) (lf 14362992726) (lf 10671579283) (lf 10671579283)) (lf 1107986675685179542) (lf 6241820749) (lf 17249067233)) (node (lf 123708011454621) (lf 55530505183301) (lf 1876069) (lf 3260743))) (node (node (node (lf 110512261243017) (lf 125354526933016) (lf 110512261243017) (lf 110512261243017)) (lf 468400752277356552) (lf 14832738445) (lf 15906676909)) (node (node (lf 810733705035399300) (lf 109963377180726) (lf 810733705035399300) (lf 810733705035399300)) (lf 106114751766697) (lf 53332287348809) (lf 16443539636)) (node (node (lf 14832345229) (lf 126458199326806) (lf 14832345229) (lf 14832345229)) (lf 12013887643) (lf 105784551419033653416149022) (lf 3211529)) (node (lf 15235063971) (lf 1026932878448541828) (lf 9003074085041038983332) (lf 3211615)))) (node (node (node (node (lf 1335443) (lf 11274616839) (lf 1335443) (lf 1335443)) (lf 125905692565667) (lf 119310502125765) (lf 9076870068535266164902)) (node (node (lf 647215) (lf 98967321215016) (lf 647215) (lf 647215)) (lf 15772016811) (lf 15101206733) (lf 17248936173)) (node (node (lf 118209782161559) (lf 13422362691) (lf 118209782161559) (lf 118209782161559)) (lf 12148170899) (lf 123159866687688) (lf 1007723)) (node (lf 18144022470681) (lf 11732696719620923834398) (lf 123710025212121) (lf 3195173))) (node (node (node (lf 1613957) (lf 1105999) (lf 1613957) (lf 1613957)) (lf 56627600613411) (lf 876623) (lf 15638257865)) (node (node (lf 5435957257) (lf 12886310976) (lf 5435957257) (lf 5435957257)) (lf 1062944631225090188) (lf 14430134419) (lf 1007735)) (node (node (lf 88520954929289) (lf 17047249022) (lf 88520954929289) (lf 88520954929289)) (lf 30239992635415) (lf 16846119067) (lf 69826438225983)) (node (lf 87046201075363972919820304) (lf 1153027619828400288) (lf 6913040483) (lf 3309885))) (node (node (node (lf 40133852274697) (lf 11543969816) (lf 40133852274697) (lf 40133852274697)) (lf 6715398561535624495238) (lf 7315529805) (lf 15906726059)) (node (node (lf 1237139) (lf 109963242962996) (lf 1237139) (lf 1237139)) (lf 1071953480082866342) (lf 4353854988144777674774) (lf 2056439)) (node (node (lf 1286173) (lf 15302516836) (lf 1286173) (lf 1286173)) (lf 101717107974297) (lf 123160135155916) (lf 141304291655872)) (node (lf 123708011454609) (lf 55531042086981) (lf 57731139018789) (lf 3244363))) (node (node (node (lf 1207006482650996740) (lf 11544002588) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 101716705222823) (lf 663631) (lf 1957999)) (node (node (lf 98966516678788) (lf 117659958689846) (lf 98966516678788) (lf 98966516678788)) (lf 12953460909) (lf 48934106505241) (lf 974935)) (node (node (lf 4228128799) (lf 139653010145376) (lf 4228128799) (lf 4228128799)) (lf 16778674330) (lf 140202833862871) (lf 3162383)) (node (lf 8338730055520019054755) (lf 98531217785703672605851654) (lf 61029808136231) (lf 3342687)))) (node (node (node (node (lf 1089541) (lf 12080021511) (lf 1089541) (lf 1089541)) (lf 125905692598437) (lf 128106595147913) (lf 57731273498697)) (node (node (lf 1433745) (lf 13087604776) (lf 1433745) (lf 1433745)) (lf 97318390292621) (lf 123709085524113) (lf 16040927409)) (node (node (lf 118209782210711) (lf 1695939) (lf 118209782210711) (lf 118209782210711)) (lf 1466531) (lf 1794139) (lf 17114816747)) (node (lf 53330676293663) (lf 35738356162593) (lf 123710025113761) (lf 3309863))) (node (node (node (lf 188423) (lf 14362001415) (lf 188423) (lf 188423)) (lf 56628540137507) (lf 1679555) (lf 15638241449)) (node (node (lf 9731940489) (lf 1409103) (lf 9731940489) (lf 9731940489)) (lf 4228259887) (lf 51133264076869) (lf 1007715)) (node (node (lf 14563877001) (lf 117661166649416) (lf 14563877001) (lf 14563877001)) (lf 531458844581576726) (lf 6510321755) (lf 572024230268092478)) (node (lf 106113677910169) (lf 680003) (lf 6913024035) (lf 3277119))) (node (node (node (lf 79791760533807327459983364) (lf 10201096216) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8486322024707295297670) (lf 14027432133) (lf 1941613)) (node (node (lf 14161240211) (lf 117659824472116) (lf 14161240211) (lf 14161240211)) (lf 1369121227842846736) (lf 9076770979996205891734) (lf 2056419)) (node (node (lf 10805813403) (lf 17047347326) (lf 10805813403) (lf 10805813403)) (lf 106115288703145) (lf 1826911) (lf 3227907)) (node (lf 2617548835) (lf 97926681115943859833552900) (lf 468429893160960036) (lf 3178833))) (node (node (node (lf 112711552868493) (lf 10469531676) (lf 112711552868493) (lf 112711552868493)) (lf 8560118009301034123428) (lf 1712335) (lf 13503516619794991923246)) (node (node (lf 47830433718291) (lf 139650191573046) (lf 47830433718291) (lf 47830433718291)) (lf 11879653521) (lf 53332287332377) (lf 8523800631)) (node (lf 4228112407) (lf 532533) (lf 140202699612319) (lf 3293455)) (node (lf 55528894275619) (lf 8486430125394151096454) (lf 4353927054535982366758) (lf 3211631))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3252619) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10773132748219717271556) (lf 44535120453641) (lf 135805726941383)) (node (node (lf 139271) (lf 10469670940) (lf 139271) (lf 139271)) (lf 1400875) (lf 53331750395977) (lf 16040911023)) (node (node (lf 47832447049751) (lf 13893107776) (lf 47832447049751) (lf 47832447049751)) (lf 3557187603) (lf 53332287234073) (lf 17114783959)) (node (lf 10805829783) (lf 35738356211743) (lf 53332690051105) (lf 3326231))) (node (node (node (lf 1122437) (lf 12886007872) (lf 1122437) (lf 1122437)) (lf 125906229502117) (lf 8560226109437932765320) (lf 7047258185)) (node (node (lf 1695903) (lf 117659019165736) (lf 1695903) (lf 1695903)) (lf 97318390243469) (lf 5839167571) (lf 15638077617)) (node (node (lf 18143619768329) (lf 15033172035) (lf 18143619768329) (lf 18143619768329)) (lf 12416622757) (lf 4501428942933745877018) (lf 8255283293)) (node (lf 53330676293661) (lf 141300197695649) (lf 9445746397716005191888) (lf 3309873))) (node (node (node (lf 1368199) (lf 15301927012) (lf 1368199) (lf 1368199)) (lf 100616656707747) (lf 1794243) (lf 7449976939)) (node (node (lf 14027202705) (lf 15302230116) (lf 14027202705) (lf 14027202705)) (lf 7449600047) (lf 50583441154116) (lf 679987)) (node (node (lf 10671595675) (lf 688207) (lf 10671595675) (lf 10671595675)) (lf 1107986675685277862) (lf 53332555767837) (lf 1153061709118554334)) (node (lf 123705863938201) (lf 1859779) (lf 15772475619) (lf 3342661))) (node (node (node (lf 92919001391241) (lf 10201235480) (lf 92919001391241) (lf 92919001391241)) (lf 468400752277372964) (lf 15906480325) (lf 15906726061)) (node (node (lf 12147990681) (lf 105565330604086) (lf 12147990681) (lf 12147990681)) (lf 106114751783081) (lf 48934106603593) (lf 1728691)) (node (node (lf 121506572230797) (lf 17046683732) (lf 121506572230797) (lf 121506572230797)) (lf 833265998702641304) (lf 69825498701855) (lf 3326211)) (node (lf 11208532131) (lf 1026932878649893058) (lf 8707908163813707907236) (lf 3277139)))) (node (node (node (node (lf 1597573) (lf 10201653272) (lf 1597573) (lf 1597573)) (lf 99517145063587) (lf 3837319128084159971336) (lf 9076870068535266394278)) (node (node (lf 385031) (lf 126454307012636) (lf 385031) (lf 385031)) (lf 11611234467) (lf 12396644407632502292496) (lf 140203773452463)) (node (node (lf 118207768879251) (lf 125357211287616) (lf 118207768879251) (lf 118207768879251)) (lf 12282405043) (lf 123709622509721) (lf 16577650871)) (node (lf 14966579351) (lf 69823216672815) (lf 436900847076114464) (lf 3277089))) (node (node (node (lf 11074117765) (lf 13422362631) (lf 11074117765) (lf 11074117765)) (lf 8412526037914533249156) (lf 647245) (lf 15638257893)) (node (node (lf 5435957261) (lf 139649252048936) (lf 5435957261) (lf 5435957261)) (lf 792728653582860428) (lf 5839151123) (lf 1153052362329948336)) (node (node (lf 48380659310600) (lf 15435874371) (lf 48380659310600) (lf 48380659310600)) (lf 1098979476296319140) (lf 14832853147) (lf 2089087)) (node (lf 53330676293649) (lf 140750441873568) (lf 9445746397715736690848) (lf 3195197))) (node (node (node (lf 40133852209157) (lf 17046757502) (lf 40133852209157) (lf 40133852209157)) (lf 127005875314855) (lf 1679437) (lf 4501501009324950700074)) (node (node (lf 3422740499) (lf 105565196386356) (lf 3422740499) (lf 3422740499)) (lf 11745452199) (lf 4353854988144777773126) (lf 2007267)) (node (node (lf 14698143899) (lf 15033172047) (lf 14698143899) (lf 14698143899)) (lf 1107986125593821334) (lf 6241820701) (lf 17249067201)) (node (lf 106113677861009) (lf 55531042054213) (lf 57731139264549) (lf 3342663))) (node (node (node (lf 6198790635083801870468) (lf 126454038577176) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 97318121824421) (lf 15906480269) (lf 15906480301)) (node (node (lf 85772108710020) (lf 12214460470) (lf 85772108710020) (lf 85772108710020)) (lf 97318390276241) (lf 6510288983) (lf 2023543)) (node (node (lf 990879889489084556) (lf 139652339056726) (lf 990879889489084556) (lf 990879889489084556)) (lf 16845725851) (lf 105785658223678075989245982) (lf 3227913)) (node (lf 11476983971) (lf 1630279) (lf 1892455) (lf 3244383)))) (node (node (node (node (lf 1597587) (lf 11275395112) (lf 1597587) (lf 1597587)) (lf 125906229436579) (lf 119311039013063) (lf 9076870067985174806694)) (node (node (lf 9961593105864873607174) (lf 100066832859176) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 15771984035) (lf 123709085556881) (lf 16040960209)) (node (node (lf 100615985488019) (lf 13423370312) (lf 100615985488019) (lf 100615985488019)) (lf 1499315) (lf 123159866687640) (lf 1007707)) (node (lf 53328528793629) (lf 1581121) (lf 123710025212113) (lf 3309861))) (node (node (node (lf 13221798021) (lf 1695879) (lf 13221798021) (lf 13221798021)) (lf 30239724216359) (lf 876635) (lf 15638257833)) (node (node (lf 3288604689) (lf 1409091) (lf 3288604689) (lf 3288604689)) (lf 1062946280693858444) (lf 14698569875) (lf 974947)) (node (node (lf 101715631349911) (lf 13422420040) (lf 101715631349911) (lf 101715631349911)) (lf 34638307581975) (lf 9224371956933029675162) (lf 572024230805094494)) (node (lf 88521357631641) (lf 1597507) (lf 7181475939) (lf 3326269))) (node (node (node (lf 40134926016521) (lf 98966247473176) (lf 40134926016521) (lf 40134926016521)) (lf 8486285992611741450374) (lf 6241755205) (lf 16040943787)) (node (node (lf 1269907) (lf 12080242740) (lf 1269907) (lf 1269907)) (lf 1450033) (lf 9076798002144061571270) (lf 2023651)) (node (node (lf 2214830107) (lf 15435874383) (lf 2214830107) (lf 2214830107)) (lf 106115288719529) (lf 123160135155868) (lf 3162371)) (node (lf 8264866511433774596240) (lf 55531042021381) (lf 59930162274341) (lf 3260747))) (node (node (node (lf 95117487743109) (lf 98966515908636) (lf 95117487743109) (lf 95117487743109)) (lf 128105521160359) (lf 647239) (lf 69826438324327)) (node (node (lf 98966516727940) (lf 123157516910646) (lf 98966516727940) (lf 98966516727940)) (lf 11879686289) (lf 5973401625) (lf 974903)) (node (node (lf 6375612447) (lf 126459138850916) (lf 6375612447) (lf 6375612447)) (lf 16778608794) (lf 123710025162911) (lf 3211535)) (node (lf 1351717) (lf 98531217821735768159698950) (lf 4353927054535982596166) (lf 3228003)))) (node (node (node (node (lf 2483101701) (lf 12080701492) (lf 2483101701) (lf 2483101701)) (lf 99517145063557) (lf 128107668971721) (lf 57731273498665)) (node (node (lf 1695889) (lf 109962437656616) (lf 1695889) (lf 1695889)) (lf 130304007577771) (lf 14027399313) (lf 17248936113)) (node (node (lf 6715326495144419672198) (lf 688195) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1466515) (lf 6376104027) (lf 17114816731)) (node (lf 18143888220177) (lf 4362477601) (lf 141302345474265) (lf 3195179))) (node (node (node (lf 319495) (lf 14362402902) (lf 319495) (lf 319495)) (lf 56628540203047) (lf 1794253) (lf 128108474212521)) (node (node (lf 14026940557) (lf 1695916) (lf 14026940557) (lf 14026940557)) (lf 7449485359) (lf 414379549934633028) (lf 1007699)) (node (node (lf 14564139161) (lf 123158724870216) (lf 14564139161) (lf 14564139161)) (lf 531454995955236886) (lf 53332555816989) (lf 572022031244836926)) (node (lf 123705863954585) (lf 811075) (lf 106993846205060452603936802) (lf 3350935))) (node (node (node (lf 79791760605864921497911300) (lf 13087473688) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1384489) (lf 14832771277) (lf 7315742821)) (node (node (lf 10537345171) (lf 123157382692916) (lf 10537345171) (lf 10537345171)) (lf 1369129474381430800) (lf 9076798002144061472918) (lf 2056403)) (node (node (lf 88521223397517) (lf 14362001492) (lf 88521223397517) (lf 88521223397517)) (lf 106115288703129) (lf 53332690034775) (lf 3252619)) (node (lf 2886000675) (lf 125907840344261) (lf 486444291670442020) (lf 3211601))) (node (node (node (lf 95118293049477) (lf 13087506460) (lf 95118293049477) (lf 95118293049477)) (lf 8560081976655523119240) (lf 1695943) (lf 13503584176538449985582)) (node (node (lf 30238650343447) (lf 12885450816) (lf 30238650343447) (lf 30238650343447)) (lf 12953460881) (lf 5973385289) (lf 7986798679)) (node (lf 6375596055) (lf 532509) (lf 8265145767599913156766) (lf 3326223)) (node (lf 29139809902597) (lf 8486466157489704943750) (lf 4353927053985891008550) (lf 3244399))))) (node (node (node (node (node (lf 1106053) (lf 3187075) (lf 1106053) (lf 1106053)) (lf 10773348921001831055364) (lf 44535120437257) (lf 135805726941351)) (node (node (lf 253969) (lf 117658213859356) (lf 253969) (lf 253969)) (lf 163834346455083) (lf 53331750395921) (lf 17114718383)) (node (node (lf 84023517438318590189256710) (lf 12885590080) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3691405347) (lf 6510288921) (lf 17114783927)) (node (lf 14966595743) (lf 69823350956087) (lf 53332689952801) (lf 3195163))) (node (node (node (lf 11074084997) (lf 1597447) (lf 11074084997) (lf 11074084997)) (lf 125905692565637) (lf 8560262138234951729288) (lf 7047258153)) (node (node (lf 1695919) (lf 123156577386536) (lf 1695919) (lf 1695919)) (lf 130304007577765) (lf 6107603027) (lf 1153052362330144976)) (node (node (lf 48380659310614) (lf 15033983072) (lf 48380659310614) (lf 48380659310614)) (lf 134702591025317) (lf 14967087323) (lf 1007725)) (node (lf 35736342700049) (lf 141300197630113) (lf 8302034753247350751392) (lf 3326257))) (node (node (node (lf 1630343) (lf 15435874311) (lf 1630343) (lf 1630343)) (lf 127004935774371) (lf 1925315) (lf 7315742819)) (node (node (lf 7674638256168252833928) (lf 15436447846) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702699) (lf 1761367) (lf 549504032302579762)) (node (node (lf 10537361555) (lf 1695828) (lf 10537361555) (lf 10537361555)) (lf 1107986675685277846) (lf 6510321741) (lf 1153061708850118878)) (node (lf 106113677893777) (lf 1613893) (lf 15504007331) (lf 3211591))) (node (node (node (lf 110511187435657) (lf 117657945423896) (lf 110511187435657) (lf 110511187435657)) (lf 468396903785332744) (lf 13758931085) (lf 130307900350637)) (node (node (lf 12147957893) (lf 12214362166) (lf 12147957893) (lf 12147957893)) (lf 11879702697) (lf 5973401685) (lf 9224480056518695862450)) (node (node (lf 10805813389) (lf 123159664394326) (lf 10805813389) (lf 10805813389)) (lf 864792845495894168) (lf 69825364451415) (lf 3350935)) (node (lf 11476967587) (lf 918844288368394372) (lf 9003056068993060733092) (lf 3342675)))) (node (node (node (node (lf 1204359) (lf 10469212167) (lf 1204359) (lf 1204359)) (lf 125905424130211) (lf 3837319128084159954952) (lf 8781695141208057757862)) (node (node (lf 385055) (lf 139648446742556) (lf 385055) (lf 385055)) (lf 15772000427) (lf 123709085556937) (lf 9372022478413690945710)) (node (node (lf 100615985504407) (lf 126456722931776) (lf 100615985504407) (lf 100615985504407)) (lf 1482931) (lf 119311441666201) (lf 2056315)) (node (lf 999887088878043286) (lf 69823216672799) (lf 436900846807679008) (lf 3293473))) (node (node (node (lf 13221601413) (lf 13422878792) (lf 13221601413) (lf 13221601413)) (lf 1368103) (lf 745549) (lf 128108608659657)) (node (node (lf 2214731785) (lf 12081004596) (lf 2214731785) (lf 2214731785)) (lf 1062946280693907620) (lf 102157552558725185994768402) (lf 1153052362061512880)) (node (node (lf 10805780631) (lf 15436636262) (lf 10805780631) (lf 10805780631)) (lf 1499191) (lf 14967070875) (lf 69827243663423)) (node (lf 87045020344130017658339344) (lf 140750441808032) (lf 9445746396616225063072) (lf 3244349))) (node (node (node (lf 40134925950981) (lf 85772107743256) (lf 40134925950981) (lf 40134925950981)) (lf 127005875298467) (lf 5436448837) (lf 16040960235)) (node (node (lf 5570224147) (lf 12080144436) (lf 5570224147) (lf 5570224147)) (lf 16040452267) (lf 4353854988144777773078) (lf 2007251)) (node (node (lf 14698111123) (lf 15034081376) (lf 14698111123) (lf 14698111123)) (lf 106115288719541) (lf 123709890977949) (lf 141304358772929)) (node (lf 123705863905425) (lf 46734143692805) (lf 59930162520133) (lf 3162443))) (node (node (node (lf 7379382255801213173892) (lf 139648178307096) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 92919941079177) (lf 8707854109071898083468) (lf 130307497500845)) (node (node (lf 98966516727954) (lf 13893025846) (lf 98966516727954) (lf 98966516727954)) (lf 11879686313) (lf 53332287348761) (lf 1040503)) (node (node (lf 1302559) (lf 125359358771296) (lf 1302559) (lf 1302559)) (lf 11946770586) (lf 123710025195735) (lf 3326217)) (node (lf 12013854883) (lf 56630687899719) (lf 61029942616135) (lf 3277151)))) (node (node (node (node (lf 1597603) (lf 1409031) (lf 1597603) (lf 1597603)) (lf 99517413531813) (lf 114912455614601) (lf 1908841)) (node (node (lf 1187975) (lf 105564391079976) (lf 1187975) (lf 1187975)) (lf 1053937981860438178) (lf 14027432081) (lf 16040960177)) (node (node (lf 118208171532435) (lf 1695811) (lf 118208171532435) (lf 118208171532435)) (lf 12282388643) (lf 119311374549144) (lf 8523833451)) (node (lf 35736342749209) (lf 4362592305) (lf 123710025212065) (lf 3211559))) (node (node (node (lf 1105927) (lf 688135) (lf 1105927) (lf 1105927)) (lf 56628003282983) (lf 12175328519692063703106) (lf 128108608430249)) (node (node (lf 5436088337) (lf 1597612) (lf 5436088337) (lf 5436088337)) (lf 1433647) (lf 981902380672499858) (lf 974931)) (node (node (lf 10805780617) (lf 13893173320) (lf 10805780617) (lf 10805780617)) (lf 279253416822489110) (lf 1810525) (lf 572024230805094462)) (node (lf 106113677910173) (lf 565315) (lf 6778806307) (lf 3211583))) (node (node (node (lf 40134926082057) (lf 100065759117336) (lf 40134926082057) (lf 40134926082057)) (lf 8486322021408760414342) (lf 7315497029) (lf 16846250155)) (node (node (lf 1728659) (lf 13893009460) (lf 1728659) (lf 1728659)) (lf 35737416622121) (lf 8191327264458147414166) (lf 2023635)) (node (node (lf 6241394717) (lf 15436734566) (lf 6241394717) (lf 6241394717)) (lf 106115288719513) (lf 121510666272924) (lf 3187075)) (node (lf 8265006124671624741008) (lf 97926090784102505085681668) (lf 486445941139456068) (lf 3293515))) (node (node (node (lf 95118293082253) (lf 100066027552796) (lf 95118293082253) (lf 95118293082253)) (lf 97318121808009) (lf 778319) (lf 69826438324271)) (node (node (lf 1237015) (lf 125356540198966) (lf 1237015) (lf 1237015)) (lf 106114751733905) (lf 53332287332425) (lf 8523800679)) (node (node (lf 2080595991) (lf 139653278580836) (lf 2080595991) (lf 2080595991)) (lf 137450900242586) (lf 140202833862815) (lf 3244303)) (node (lf 29139809902627) (lf 127008023060679) (lf 4353927054535982596134) (lf 3178861)))) (node (node (node (node (lf 4630585349) (lf 12214255623) (lf 4630585349) (lf 4630585349)) (lf 125906229469349) (lf 128107668906121) (lf 7047274569)) (node (node (lf 1302663) (lf 11274936360) (lf 1302663) (lf 1302663)) (lf 95119232770189) (lf 15101206673) (lf 17248919785)) (node (node (lf 7895918115861830975622) (lf 1597524) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1482805) (lf 6241869907) (lf 2089211)) (node (lf 35736342732825) (lf 35738289045536) (lf 123709890961569) (lf 3309867))) (node (node (node (lf 581639) (lf 15033171975) (lf 581639) (lf 581639)) (lf 88858040197222780681601030) (lf 1925325) (lf 15638012073)) (node (node (lf 10805715081) (lf 1409108) (lf 10805715081) (lf 10805715081)) (lf 4228243499) (lf 50583441154130) (lf 1007667)) (node (node (lf 7969822190145161576584) (lf 125357748158536) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 531458844581478422) (lf 6241869909) (lf 9445881521099734106334)) (node (lf 123708011454623) (lf 1614019) (lf 15504023779) (lf 3178821))) (node (node (node (lf 92918464454789) (lf 109961363914776) (lf 92918464454789) (lf 92918464454789)) (lf 22542605918217) (lf 15906513101) (lf 7315693645)) (node (node (lf 12147957907) (lf 125356405981236) (lf 12147957907) (lf 12147957907)) (lf 97318524526761) (lf 9076798001593970114710) (lf 2056371)) (node (node (lf 121506840682651) (lf 15033172052) (lf 121506840682651) (lf 121506840682651)) (lf 101716973658265) (lf 69825498701915) (lf 3260675)) (node (lf 3422871587) (lf 112713432342661) (lf 486445941139210276) (lf 3293521))) (node (node (node (lf 112711552835717) (lf 109961632350236) (lf 112711552835717) (lf 112711552835717)) (lf 8560118005452542083208) (lf 1827023) (lf 16040943847)) (node (node (lf 47830836387863) (lf 13087801408) (lf 47830836387863) (lf 47830836387863)) (lf 1466419) (lf 48933972287513) (lf 7986798647)) (node (lf 6375858207) (lf 434205) (lf 9371954918371161129118) (lf 3211543)) (node (lf 55528894308389) (lf 1646665) (lf 128108608413863) (lf 3285391))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37c073820d0031 0x25ee36c86c9065a 0x25f64ae84ed12bd 0x25fe26786c50675) (w 0x26060828563070a 0x8e42fb86c30671 0x111e22380189307 0xeba4c2c1e7052e)) (q (w 0x6e405449878396 0x1c7422549898392 0x894320498b8e36 0x201c3d0498d842e) (w 0xb6e04a82db0ee6 0x263e00287670ec9 0x10dc3ad88050fa5 0x3dc19d4991800a))) (q (q (w 0x143ae875a9327 0x1d6440487748eb7 0x17223aec005012a 0x12d437341eb83d6) (w 0x26561ad83aa8b93 0x265e0968049018d 0x178a4ccc7070e85 0x1bfc4c1499b8cd6)) (q (w 0x19ac11285e29307 0x267e1e384c0933b 0x2a24d0c2390671 0xeba4d1c1bf03a6) (w 0x22e448089a585e6 0x2a24d3c8d306f6 0xdcc43f8183038e 0x1b64417893706fe)))) (q (q (q (w 0x26ae0f6825a9353 0x269c4d4837b1201 0x1d0c46987450d0e 0x26a603b80c6934f) (w 0x2a24d6c5490b15 0x26c60dd89af839a 0x1d9e04a87670ef9 0x22e23bec0770569)) (q (w 0x26361408279131a 0x16cc141863b127d 0x8bc12d85f7041a 0x23ac37f882f131a) (w 0x1b0c19e49b39282 0x49a4dac6ff0bee 0x217c4dbc10109ea 0x64405f89b306be))) (q (q (w 0x16b24dcc2fb11d6 0x6ac49e849f0a2e 0x48c08084f5024e 0xd7c4d949bb9276) (w 0x217a4d9c2fb00ca 0x24044dc89b31376 0x23ac49d82fb132a 0x26e60a283729367)) (q (w 0x26ee093819f10fe 0x1743b988070ed1 0x12409549bd812a 0xd6c1d8898d0322) (w 0x8bc4dd890105f2 0x250408084f5136a 0xbe40dd83b0931b 0x26fe2a684be9377))))) (q (q (q (q (w 0x25ea4e0c4e7094a 0x2a44c6885f06be 0x20bc49b89151366 0x25ee475893b0db2) (w 0x1a5c13281f50bc5 0xec234dc2d50d36 0x21fa4c6c35d1362 0x24041be89b181ca)) (q (w 0x24fc42f869b131a 0x17dc4da85b30202 0x24ec4bd889d0472 0x1d0c36486d50e0a) (w 0x1a1c339882f126e 0x25044cc88eb0dfe 0x25ee4d387450d06 0xd844dd89af0761))) (q (q (w 0x188444e498d85f2 0x25044178937131a 0x26663108940931b 0x269e3a2868312f6) (w 0xd7c4d7c37b11a5 0x1a0c4bd898d1202 0x269c44e87450d0e 0x26ee187832c9367)) (q (w 0x234c4e1c6e9043e 0x26cc4d3889d06f6 0x24fc343898d1202 0x1d1434189410c32) (w 0x13d449d497b92f6 0x15442a7844a931b 0xad405e86b0934f 0x17da4d9c66b05ea)))) (q (q (q (w 0x156c39a49c58472 0x27262b0858a938f 0x272e2df86310c19 0x273611c862104c9) (w 0x6962a281a50b15 0x10dc3ba88090fa1 0x62c0a849cf812a 0xd7c10f827e93a3)) (q (w 0xd7c44b49d38c7a 0x18e446f49d586ba 0x276627c84c493af 0x276e28881d1027d) (w 0x277641c89470151 0x277e2d986190bb5 0x624f0c4990851 0xd84466491f923e))) (q (q (w 0x85c46249e386be 0x1e76404879c93cb 0x22ca4ecc54513b1 0x9e24f3c2ef05f2) (w 0x27a6175821706b6 0x18423c3c8090f0d 0x1d4435849eb87ee 0x27b633582f30932)) (q (w 0x139c4f7c4a50981 0x109c22d83ea93e3 0xc4419649f38852 0x27de106832c93eb) (w 0x10a24fcc2e50151 0xa024fdc47b08fa 0xd2a4fec2e50492 0x9244ffc3430db2)))))) (q (q (q (q (q (w 0xabc23680829403 0xc0419c4a03855a 0x109a503c6f5140b 0x64504c3bf0782) (w 0x283638387409417 0xa0a507c3010641 0xc5c1a44a1193ce 0x85c1414a13848a)) (q (w 0x1b4c1b94a1585d6 0x136a50cc347142f 0x1f2a50dc3f70e12 0x93413f47cb8ffe) (w 0x287e3838346943b 0x288610b82ef0505 0x9fa511c5bf0bc1 0xc6c00c4a25841e))) (q (q (w 0xa341574a27863a 0x28ae12480a89453 0x28b614081e50505 0x28be24c85110b5d) (w 0xdca518c48f0b5d 0x158439c4a338306 0xc540a28a18946b 0x28e61468376946f)) (q (w 0x1d0a51dc1450151 0x63a51ec5730e0a 0xa8c0b64a3f828a 0x290e3e884369483) (w 0x178a522c28d06dd 0xfdc26f4a478b86 0x28561ad8a149493 0xdc251dc28b1475)))) (q (q (q (w 0x26e40544a4b8516 0x128c26c4a4d9496 0x70c0e2890a949f 0x1b2c03b8a4c94a3) (w 0x1afc39c4a538da2 0x1acc39d4a558d72 0x2ec03746b38e7a 0x9ec13e83590046)) (q (w 0x102c05984088e77 0x295e25284ce8e7b 0x29660c5852f0afd 0x296e32286490bad) (w 0x29761df83c50bd1 0x297e23d84810d55 0x29861b9852f0e91 0x1762531c8090eb1))) (q (q (w 0x1f3c21b4a658b66 0xb2c05447578eae 0xba405442cb8182 0x1b6c3a04a6785fa) (w 0x198c2e085e094d3 0xb9e17380a894d7 0x1352536c10f0151 0x1d1a537c56f0962)) (q (w 0x1c0c3578a670aee 0x44426c4a718d06 0x84c00c4a738aea 0x3040544a75844e) (w 0x1eea53cc18714ef 0x26ea3ddc7790ffe 0x29f63748a7b86ba 0xbdc53fc3610761))))) (q (q (q (q (w 0x14b40a84a81839a 0x194c2254a8381aa 0xc541b94a8588d2 0x8e43118266950f) (w 0x1c8c0c481509513 0xcf2545c37106de 0x2682546c03b007a 0x18bc30849a18dfe)) (q (w 0x2a3e2df870907ee 0x4a2548c3e10bcd 0xad2549c0570a12 0x1d843ea4a958102) (w 0x9141a24761886e 0x2a5e31f86b08fab 0x178a54cc13304f1 0x7d41904a9b8c62))) (q (q (w 0x44c1ac8346953b 0x2a863788978953f 0x13fc551c0570259 0x2a9e1e384c4954b) (w 0xd1a554c1a11545 0xf342624aab8226 0x1302557c4f7155b 0x2aba558c5db0d82)) (q (w 0x6ac0934ab38a8a 0x1241354ab589f6 0x2ae61178264956f 0x136a55dc585024d) (w 0x16cc2eb4abd8226 0x2b0625284bc957f 0x2b0e1fd851909b5 0x23ea3e9c7d3086d)))) (q (q (q (w 0x4641a44ac58dea 0x2b261f6860a958f 0x17a2565c62d0bc5 0xd6c1964acd88ce) (w 0x129425f4acf843e 0x2b4e069834695a3 0xd1256ac6df0da6 0x2041594ad7849a)) (q (w 0x2b6e2d985f495b3 0x49a3bac7750129 0x14145544add8202 0x2b8633986ac95bf) (w 0x2a2571c1a10b21 0x17e2572c2f105c2 0x1c0419d4ae787de 0x8bc1344ae98202))) (q (q (w 0x2bb611985f895d7 0x12fa577c55b09bd 0x17a2578c3210d8a 0x131439583c70cb6) (w 0x2afe1e68abe95e7 0x1d7257ac1ff141d 0x2b3a57bc0fd01f2 0x1af425f4acf8dd2)) (q (w 0x112a579caf315f3 0xfdc537860b0b8a 0x2bf62a184be95f7 0xcb257fc06b084d) (w 0x1302580c6c90db2 0x12942728b03879a 0x2c1e06e8018960b 0x1b4c1a24b0981c6))))))) (q (q (q (q (q (q (w 0x2c3607b81269617 0xdec4714b0f9402 0x2c4e37086149623 0x137a58ac721150d) (w 0x244220cc4d90832 0x12242064b1786f6 0x2c6e180833c9633 0x10da58ec37f111d)) (q (w 0x4dc0374b1f8fb2 0x2802590c0bf004a 0x1a0c3054a0186aa 0x20143b64b238e06) (w 0x2c9607c81288edb 0x4a2593c06b0501 0x20143e14b298202 0x201c3aa80048f87))) (q (q (w 0x2cae38887388eab 0x1576255855d0999 0x1b3412586850c19 0x7d45074b2d8d92) (w 0x2cc614681f2965f 0x1a3a599c655052d 0x136259ac5bf0b82 0x1a3a59bc0f70ab6)) (q (w 0x19ac157828b051e 0x155259cc9051166 0x17822aac559087a 0x117425045598c72) (w 0x1a1c35486ad0c72 0x11142a94b3b8152 0x12942684b3d8876 0x17ac36685e4967f)))) (q (q (q (w 0x2d0635e84bc8bd7 0x2d0e240847b0d5d 0x1d163a386d30e89 0x15cc2bb883d0151) (w 0x138427385ad08fe 0x12941f784d08e8f 0x2d1e08880a8968b 0x1d124fcc2f713f1)) (q (w 0x22725a4ca670aee 0xf0421049999332 0x187c4554b4b877e 0x1d124ccc9990c56) (w 0x1a0c3a78a710b2a 0x114023861294e3 0x110c33886a6969b 0x2d34538843908f6))) (q (q (w 0x2d3e34187030e9e 0x29c42df847d1645 0x1a0c3198b4d169e 0x262c3a14a718e06) (w 0x1c142b985ad08ba 0x1174210498b8e9e 0x2d1c26e4b4d88c6 0x112c2ca849b0d16)) (q (w 0x29bc5a6842915f6 0x1a2e288870907ee 0x1cda537c6ef1541 0x7442aa4aa18ce6) (w 0x193c2254afb8386 0x2d1e35786b108d2 0x17aa5a7c2490689 0x43c5154b518c76))))) (q (q (q (q (w 0x1792515c347068a 0x13625a9c46308d2 0x1d2c59c4b558226 0x86c33586b10d56) (w 0x18644f3890d0932 0x2164035868b121e 0x139c280890b1212 0x209448288ff09f2)) (q (w 0x1792345c6171166 0x17aa2f2c21b0b7e 0x24343958b398cb6 0x7d42e986bd078e) (w 0x14dc50784bf098a 0x174e472868b0c2e 0x10ac32785a10e7d 0x1c142b9806b0896))) (q (q (w 0x242c48488590a9e 0x138427c84e70a02 0x175c48883c7097e 0x1aec35e871110f2) (w 0x14dc395837f0e1e 0x11a432d890511fe 0x19ac48645a18c7e 0x13622d0c8b30b42)) (q (w 0x1af4395468b821a 0x13145abc4bf0baa 0xdda5acc4f9141e 0x2d6e03e8165144e) (w 0x153c225828f0566 0xdfc0fa88790aa2 0x209448288ff141e 0x24341e385ea96bb)))) (q (q (q (w 0x7d427c8b59098a 0x1c842254b5f941e 0x2d742a8854f16c3 0xdfc43c8b5f1216) (w 0x22cc48288ff0a6e 0x18fc47285d30b42 0x17a42318b608b43 0x1b6c365852b121a)) (q (w 0x283c5ae81f503fe 0x174e459890511fe 0x19ac48681ff0641 0x174e18088b30ba6) (w 0x1d941ec87bd0f89 0x12a4395800508ae 0x7f426284bf0d7a 0x13e45ac8a0f03ee))) (q (q (w 0xffc29b85d31216 0x225c47288fd1046 0x139c25e45a18b42 0x6dc1d745d3894a) (w 0x155442089731676 0x1ac45a189ed093a 0x2cee179866b0c72 0x268c5aec6870e89)) (q (w 0x142c4c54b5f8b2e 0x1a0433286ac9317 0x16b4288836496c7 0x220c31f81cb0766) (w 0x1264179847f1686 0x262c1bf888696cb 0x12645b189a716be 0x2bec3a3498b85e6)))))) (q (q (q (q (q (w 0x140404b80a1101a 0x16b42b989228e8f 0x262e24c8b5f1316 0x2d945afc1530aad) (w 0xeba5b1c4390882 0x7fc5324b658322 0x18e432d8891118a 0x2d1c35686170c7e)) (q (w 0x1a045a488bd116e 0x206445b854f134e 0x21da5a4c499117a 0x1a0c3574b6786fe) (w 0x261c4454b698c66 0xdfc35e872b0baa 0x14dc57884bf098a 0xbcc2c1872d1676))) (q (q (w 0x1d1c4c54b3b8ea2 0x2d8c59d84e109ce 0x1d1e24c8751063e 0x2d244c5c37f10e5) (w 0x1d443a38a71118e 0x15d453383ae8e8f 0x2b44460850b0b5a 0x14dc1bf88730396)) (q (w 0x22f440c84990ea2 0x224457a88c494e3 0x299c5a3863f0c72 0x2bec2d685270aea) (w 0x139c28088c110a6 0x22f44588a7109c2 0x12643a888b71032 0x2cee51386e694e3)))) (q (q (q (w 0x14a429586070c06 0x1d42ab827d088a 0x1a3c06380770556 0x25c04d81d300d2) (w 0xfac21542ab88d2 0x181459d46039696 0xff4294852b0c02 0x1abc1e08047168e)) (q (w 0xfae1df83ea8c03 0x142c1f586010849 0x11a418f86eb0c06 0x180624c863f0d62) (w 0x16b42858121031d 0xb441b089a30152 0x9f4141852d0a4e 0x1c0068219168e))) (q (q (w 0x199415586010012 0x1ac435789ed0dd6 0xbcc18f8b630c7e 0xeba155c7510932) (w 0xb3c1ba459f8b3e 0x14b429385ad1346 0x167c5a58b470a56 0x10424c87510d5e)) (q (w 0x2d8c179863f0556 0x155a155c31f0ea2 0x167e063846b00ee 0xeba300cb4b168d) (w 0x180e179875115f6 0xeaa302c66d0d59 0x1d4418f860786ca 0x29c4155860305e6))))) (q (q (q (q (w 0xd841d442ab8e8e 0x27b657d82f90e8f 0x23ca4d4c49d1351 0x154a538c6f30dea) (w 0xdca59dc4390882 0xac25a3c52b0a5a 0x4f41d44b499476 0x13e427389669697)) (q (w 0x2dae18089a096c7 0x29125b6c4690aa5 0x58c0718019144e 0x291659e855501ba) (w 0x7fc15a866b1089 0x20540b58a0f03ea 0x15541798a451042 0x154a4f6c2ab13da))) (q (q (w 0x7d42e18b4716a6 0x38c5078019144e 0x2d64462863901ba 0x230c40c8b3d0aaa) (w 0xaac4f688b10a6e 0x29160ff88c493db 0x2d4e27c850110d1 0x26a2562c6ef1589)) (q (w 0x1caa4d4c2f3038e 0x1af415a8b6f8cb6 0x5ac57884bf03ea 0x1b7c1b74b718a6e) (w 0x2d4c5b8437586ea 0x29a45914b738aaa 0x7d45784a698d06 0x27b41798b7296eb)))) (q (q (q (w 0x18e42f54b738556 0x1cac32d85d5118a 0x12fc26286bd078e 0x2d4c4588a0f03ea) (w 0x14dc15589ed16e6 0x27b626585f88557 0x2523bcc7ff0ef1 0x2dce1c987bb8f76)) (q (w 0xdd4584c28d1611 0x15525bbc0a9028a 0x11042ab4b7996e2 0xfdc26e4b7b8872) (w 0x20243c94b7d8e12 0x2dfe36084be8f27 0x135e26b86d709b9 0x1376021804113b5))) (q (q (w 0xac24edc6890e81 0x340784b6f96de 0xa3c4d38b81802a 0xb84054814506ea) (w 0xdfc4274b8385e2 0x16825c3c501170b 0x2d6448642ab8556 0x19ac10d85ea8b43)) (q (w 0x2e2e27e8b709713 0xb8c5bb4b8d8aaa 0x2cf45c68b7785ea 0x2e362aa88251676) (w 0x1e2e3b988070f15 0x2bda5c7c095035e 0x4b413481a9046a 0x225c02b8a9303ee)))))))) (q (q (q (q (q (q (q (w 0x185c5bc82d513ce 0xf3c395865b0bd6 0x24340fa86bd078e 0x2abc5078afd098a) (w 0x242c27e8b8d10b2 0x23f448188e51202 0x2e3615585371046 0x24f25c8c23103c5)) (q (w 0x2de45c9c4fd09f2 0x1c2430a4b798556 0x1c143a44b958b7e 0x156c26b4b978e3e) (w 0xbcc5bc4b99907a 0x10042664b79971a 0x1ef43f94b8d8b12 0x129c002856d0eca))) (q (q (w 0x12fc0fe81f70952 0x1e2c04a47f395e2 0x1d3434186a88f17 0x17dc32284369737) (w 0x1ef446387d90472 0x142f587650c5a 0x12a425383c70792 0x7d40fe81f70d82)) (q (w 0x205c5078afd098a 0x231437a88bb116a 0x1d96315865b16b2 0x12942e985611719) (w 0xc6c59987408fb3 0x5141ba83730db2 0x1c7c174874d14ce 0x18ec3b28890973b)))) (q (q (q (w 0x1af4395865b0bd6 0x22e45ac88c515fa 0x13141e38a0f03ea 0x2de45c988c31162) (w 0x2dd23b2c2ab0a6e 0x19941594b7989fa 0xa3c3908b5b16f2 0x24041bf8879134e)) (q (w 0x14dc47f8905104a 0xeba5bcc7650556 0x2e861798b9f8ea2 0xa3c3908b5b0561) (w 0x129c4c84ba3934e 0x12fc0fe81f70952 0x180c3b24ba595e2 0x19945d1460396f2))) (q (q (w 0x23bc47489a71042 0x13141e48ba49747 0x20cc41489a70c86 0xbac5c188151056) (w 0x2a3429b831f1716 0x2e2e37a830109fa 0x254c549863b1141 0x1b245794ba7879a)) (q (w 0x2e9c07b84df0daa 0x252c4a9865b0bd6 0x12941e383cd0e56 0x13140fa84a30d7a) (w 0x11f44318af1097e 0x14dc27e8b8b08fe 0x2d6c5ba82ac9717 0x2e0c4d3828f0e42))))) (q (q (q (q (w 0x217c41789150a02 0x14dc18f8b8b126e 0x18ec1b283b296b7 0xa2c4d14b8b8ea2) (w 0x17ac1798b8b055e 0xf34395888b0cb6 0x13140fa86bd078e 0x21fc4088af1097e)) (q (w 0x2dec18f8b8706fe 0xaac3b28b7916b6 0x2e8a5adc5370c06 0x23bc1bf88771706) (w 0x180c5bc8b5b1042 0xdca301c765063e 0x1b641b84b5b82a2 0x2dee5ce83ae96f3))) (q (q (w 0x2b44460850d14e5 0xdcc1b286d90dca 0x299c4f38145075a 0x14dc18f8721173e) (w 0xaac45c84fd1032 0x22f445b89a70396 0x180c45987650ea2 0x167a155c6031316)) (q (w 0xad400c845d004e 0x2a140af81470aa6 0x2d1c17a8077051a 0x1c7c526837106e6) (w 0x167e59d8b3d062a 0xaaa301c66b0bd5 0x2bc22cfc8250b3e 0xa642f4890d03fe)))) (q (q (q (w 0x5142a9836f08c6 0x2a436d86cb0a56 0xbd41718897149a 0x1cac32d8b7113ce) (w 0x13e44128b3b0a6e 0x167c48887111216 0x2bc22cfc2ab062a 0x5a41d4835716a6)) (q (w 0x11a429b8a9503ea 0xbcc18a8b470aa6 0xdc20b4c59f0556 0x1d96390859f851e) (w 0x23fc4d38a73862a 0x2cee1558169120a 0xd0a59ec751130d 0x2dc618a8043008a))) (q (q (w 0x44c26b4b838152 0x2cec1798b3c9717 0xdfc43c416982d2 0xea259ec1691677) (w 0x2e8e57d8b9d86ae 0xd325d3c6df0689 0x10c022884d0e0e 0x2eae2808af09753)) (q (w 0x11ac15a81f5170a 0xc545a3855708d2 0x11ae1798ba30a6e 0x2e16386811b068d) (w 0x2eb6273850110cd 0xaac0b4846b1679 0x11ae1ab83ac82d3 0x118c2f44afb95f6)))))) (q (q (q (q (q (w 0x1b6c3658a850aa6 0xc545438375168e 0x2eac0fa81ff118a 0xd540e5815f1122) (w 0x22f445b83ab075e 0x2a1629b8afb10a6 0x18e4316811b1585 0x1c3425f84a314ce)) (q (w 0x11a42f58ad11182 0x206445b855308c6 0x23140fa8501117a 0x14dc4298bab03fe) (w 0x2c540a28a669587 0xc545a38ac3134e 0x2bec45e8819116e 0x6dc5c14afb950a))) (q (q (w 0xd5417b82e5075a 0x22f45428afb1122 0x6dc58780a8950b 0xd541d48191038e) (w 0x2c3e2ad84d495f7 0x2cf628c83fb0e6a 0x1d3431c862d1192 0x128c35b872b0c8a)) (q (w 0x1c345d284bf0e26 0x11a42f58ad11182 0x205c2a9844d08c6 0x206445b88bb116a) (w 0x23140fa8501117a 0x14dc4298bab03fe 0x2d1c57d88910ea2 0x2e8c4298501062a)))) (q (q (q (w 0x2bee54288bd1032 0xe8c533810f146d 0x2bec5428819117a 0x2b0c17c8890946f) (w 0x2bec51b8315168e 0x269c0b18b14946f 0x262c45e88b7146e 0x5a615581691166)) (q (w 0xaae28884990b4d 0x19ec3e888090ff5 0xa3458347d1886e 0x269e15a82af00fa) (w 0x2bf251bc72106e1 0xdd2542c72b0d7a 0x199422581491482 0x2a744d34a418cda))) (q (q (w 0x241447f81691482 0xab2561c301104a 0x2d8251dc16d1476 0x289c1ba83710292) (w 0x2c1e03e82a315f7 0x2c2603b8b090561 0x2bea58acb4902d9 0x2c54040807d053e)) (q (w 0xdc24d3c9a71612 0x29d42d04b09851a 0xdd40ae8147055a 0x6d42a180a90516) (w 0x23fc5618a510382 0x269a2d0c825120a 0xb8c05449a79482 0x23fc5bb4a4185ea))))) (q (q (q (q (w 0x168648288250b42 0x20414d807d15f5 0x16862d088e494eb 0x289c0a3872306e5) (w 0xa3c03e80190896 0xabc54a82b5051a 0x9422f80c6944f 0x51c32980f10896)) (q (w 0x28ec0b682ad0292 0x2b0e0408b069477 0x242c542c5431509 0xab451d828b1312) (w 0x7d4513865b1586 0x23fc0b4831f141e 0x21642808825120a 0x5b40a28a4095f7))) (q (q (w 0x2c564128905160f 0x150c2c5838d0fe5 0x97c4858af70672 0x225c4c4805103ee) (w 0x23f441182ef05c6 0xc0441289051206 0x3f4080801d0322 0x1bd40968127141e)) (q (w 0x29d458a81910a02 0x241447f816915f6 0x16923f9c859104a 0x1fca57dc4990a16) (w 0x168659d88e50b42 0x23fc0b489a71675 0x2dba3f9c825120a 0x1c84145844b0102)))) (q (q (q (w 0x2934054870f0e46 0x29440e081b50a86 0xc54412890511fe 0x1fce3f985a11676) (w 0x1f3c40387f70cc1 0x51c07847cf886e 0x28ea3fbc16d0062 0xdba51dca271586)) (q (w 0x20414f844b0292 0xc545398a3b0fee 0x294608c83468fef 0xc7c1bf87f710f1) (w 0x209448288ff02d2 0x1caa561c7f30b42 0x56c1b94b158e22 0x196c58a89110e3e))) (q (q (w 0x23fc5d581f5144e 0xc545618825120a 0x1fcc42c837f10f2 0x1b0c2ec47f38b42) (w 0x2d2633682b0944f 0x1c8c1b7844b02ba 0x7244c48a4d0516 0x29cc3f985431216)) (q (w 0x209448288ff062a 0xdfc43c8ac30b42 0xdbc53a8b0686df 0x5a447f8905104a) (w 0x1b4c1b483448fe7 0x2a452682df0592 0x1fcc59d4a75862a 0xd1409a834c8fe7))))))) (q (q (q (q (q (q (w 0xc5452682c90da6 0x209448281b50152 0xdbc3f980c10b42 0xd341398368826b) (w 0x29d43698185068e 0x4d40608315149a 0x16844128905063e 0x4d659d87f306de)) (q (w 0x9ce2a184f915e1 0x10221b7c3cd0bbd 0x7d413945a1879a 0x29d603b82b50fe7) (w 0x2a436886cb1371 0xabc495828b14ba 0x29d413981f503fe 0x226c2a18b150cb6))) (q (q (w 0x5a44d389271266 0x269e09a83a906c2 0x17da52ec5430e55 0x1d344d34a758ce6) (w 0x2d624d3c135075e 0x1d444d34ac38a86 0x135a4d3c135075e 0xcf41d480f7027a)) (q (w 0x256c3ec82391296 0x18b43a6893712ae 0x19ac52f86ad0c72 0x1d1c4508ac312a6) (w 0x11f423d847f0902 0x13e437a85430602 0x1d442d547d9929e 0x11ec23f87d914bf)))) (q (q (q (w 0x1f645ce88ee8fb3 0x1f6609a8169134e 0x269e18f8b2f1475 0x269a561c65b14b9) (w 0x28ea4d3c31f1702 0xc7c47488f50fe6 0x1fce3ec8169134e 0x1fce3f98b9f0269)) (q (w 0xb4a3acc7590009 0x1b242f449a78496 0x34c26f8a3b8daa 0x254c146807d0032) (w 0x196c2ea82af056a 0x12941e38a5d1296 0x2bf426284a30d7a 0x11f448d847f0a86))) (q (q (w 0x11ec52f4b0783ea 0x283c583894f08fe 0x218c280813502d2 0x1fce3f988ef0fb2) (w 0x5a418f8b810fed 0x2cf23f9c7f30fb2 0x1c3432286390c5a 0xe423fbcba50bd6)) (q (w 0x1c7c3a443918f76 0x9ca597c7070f77 0x1d444a74b07960e 0x140409a83af160e) (w 0x1f663ec87f310c6 0x28ba3f9c74d075d 0x1fcc58e4a2f8ea2 0x2d9a583c7d9026a))))) (q (q (q (q (w 0x27144464b1d8dea 0x2e9430b862d0c8a 0x1b041e384570bd6 0x150c52e8afd098a) (w 0x222c3358b9f1112 0x1c4450781f503fe 0xdfc440887b101e 0x14531877e967b)) (q (w 0x1de63bc809494c7 0x21c25acc7511111 0x21dc1bf8747167a 0x22225b0cb1d06fe) (w 0x13f41bf887f145e 0xfdc57f4b6789f2 0x2c1c5b38b6095ff 0x2e743ec813502d2))) (q (q (w 0x2e7c4444b07826a 0x2d444454b618a86 0x131432d83c70baa 0x2cf44388b61162a) (w 0x7d41bf87f3111e 0x4042674b3d941e 0x182a5b3c4a516c3 0x4d25b7c70907ee)) (q (w 0xdfc43b87d9167a 0x1f645c387d9163a 0x1fdc4454b1d960e 0x196c22b83c7110e) (w 0x128c25281f503fe 0x2bf41398a5d098a 0x21f43a888890a86 0x1c44440887b101e)))) (q (q (q (w 0x21c43f9888f0dde 0xd541d78b070fb2 0xdfc58e81350752 0x1fdc3a88b528fef) (w 0x4d609a8b07075e 0x1f6409a837f1105 0x1f662d985f6826b 0x29623fbc74d0761)) (q (w 0x58c5414a5988fe 0x2a0e0208b2082c7 0x1c2583c2cf1665 0x10c09040718082) (w 0xfee1e083fa8243 0x1a3a12bc04504ad 0xf041fc468f8902 0xff61e083fc87f3))) (q (q (w 0x16022bec47f0af9 0xf140f5458188fe 0xfa61df83e883d7 0x12da1f2c3bf07c9) (w 0x11fc2bf44b78786 0x25f65b1897c8aff 0x94a12dc04504b5 0x11412a4253808a)) (q (w 0x966022825884ab 0x4724d5c2cd1355 0x10c08f411d8086 0x128623d84a0823f) (w 0x1b2037c04100dd 0xefc1f3406d8082 0x29e623f8a7887cf 0x2cd2165c4810595)))))) (q (q (q (q (q (w 0x18d45964b1d8902 0x2676374899c9643 0x422083c03b020d 0x11cc24641098076) (w 0xfc601f83f0891b 0xfd21f9c03f07e5 0xe402c43f5807e 0x16e01c805a80b3)) (q (w 0xf5a02ec03900b9 0xedc1ed43d7876e 0x15ae23b856a87b7 0x19ea2b6c4770ad9) (w 0xedc1ec467b88f2 0x122e239848a87b3 0x16f233ec4790cf9 0xeec25745bd877a))) (q (q (w 0x90601e8240895f 0x90a11fc03d047d 0x1ac4e94243807a 0x27f61aa89fc93a7) (w 0x2992596c3151495 0x7445174a658c32 0x179631885e4945f 0x28623f9c2f30fe5)) (q (w 0x14040964a19862a 0x2cd62748b669667 0x27ca4dec0391379 0x1c8c53049f39412) (w 0x29862738ad09413 0x1f42554c4f71551 0x1c044c047d188f2 0x293618a8a4c9303)))) (q (q (q (w 0x180257bc03b15ed 0xd6451546019686 0x1fce3f98b7a9457 0x1259ec4eb1719) (w 0x1d8c002475f8ebe 0x1d8e3bb8094800b 0x2523b9c7730129 0x1ea418540958ef6)) (q (w 0x10de3eb84368617 0x12ba3bbc7e5095d 0x1f8c257477b8fce 0x16f63fa85bc895f) (w 0x1dca3d4c8070fd1 0x20243b84773900e 0x1eb640487ac8ee3 0x1d623e0c8090f81))) (q (q (w 0x202452147599012 0x1f2640287c88faf 0x1e623c0c8050f01 0x20142574799900a) (w 0x16f640285bc895f 0x1d7a3f1c7ff0ff1 0x1fc43ef475f8ffe 0x1e3e3f8878e8fbf)) (q (w 0x252002c7f10009 0x1fc421b40958fe2 0x1dbe3de876e886f 0x1e9a3c2c7bd0f09) (w 0x1ef43da47a78f7a 0xf161e280188f6b 0x621dfc3bf0031 0xf0c00c443b8876))))) (q (q (q (q (w 0xed61da80188787 0x621e0c3c10031 0x209c00c4445888a 0x1f9648c80188f7b) (w 0x623f3c91b0031 0x22dc00c47e9922a 0x1fd644d80188fe3 0x623fcc9330031)) (q (w 0x21f400c47ff9256 0x201e4978018900b 0x62404c9230031 0x23fc00c482791a2) (w 0x226e474801890fb 0x6242ec85d0031 0x542254019924e 0x36006844a802b))) (q (q (w 0x112a00bc0170895 0xee41f8444b9056 0xfce1dc83f287e3 0xfc21fac3b907e9) (w 0x11d41f943f188ea 0xfd623a83f487e7 0xfea3f3c8350fcd 0x11f41fc43fb88fa)) (q (w 0xff623e83fc87f3 0xed2415c0451355 0x11c1e043b59052 0x1ef601b87bc8783) (w 0x112a3f2c8330fc9 0x20bc3f4444b906a 0x1fc640c87f08fd3 0x1fe23fac8150fe9)))) (q (q (q (w 0x21143ff47f9909a 0x201640888048fff 0x2022403c849100d 0x20e448f4809907a) (w 0x209e40e88269023 0x226a41cc82510f9 0x203442e487d9042 0x66420801890bb)) (q (w 0x1fca44dc7011669 0x5441c47f38e9a 0x34482828d051e 0x8b245bc905051e) (w 0x19943358017001a 0x20a468c2b1055a 0x1f9c05448e9805e 0x204247fc28b051a))) (q (q (w 0x53c2224915802a 0x183c36a86129233 0x246e180833a8c1f 0x247e43881ff1115) (w 0xdd2491c31b06ed 0x24ae0548927828a 0x1ddc4c785b70d8d 0x157c2b08b1f0ec2)) (q (w 0x24ce36c8a16925f 0x24ae17082f11255 0x31a4d5c71f06e5 0x1c7c1b84a1780be) (w 0x2a1a5b1c3151487 0x1d6a5b3c723029a 0x2a1a181c303060a 0x11125bbc1490e46))))))))) (q (q (q (q (q (q (q (q (w 0x217a5bdc31d0636 0x219a5c0c5070a06 0x217a5c3c4f10a12 0x14d24c6cb87131a) (w 0x2e1e391814f0ade 0x14d25c6c4ed1295 0x1b2c1b94b9d8e46 0x24dc281894e973f)) (q (w 0x2e365c6894e9747 0x2e964a7850710c5 0x2ebe18e87650029 0x28de1468a37002d) (w 0x1c2c1b8828d04a9 0xc541a183470da6 0x1d1e17587468687 0xb84572810f0685))) (q (q (w 0x2ec61ab87470752 0x2ece1da87e50eb9 0x182a5dac0770559 0xf9a344c7030d12) (w 0x2ede2f385e308ca 0x2bda5dcc3cf0989 0x156c2c54bbb8462 0x2eee11a8bba977b)) (q (w 0x201248ac0171229 0x13525dfc017002a 0x5c3f84bc18dc2 0xfb426b4bc3802a) (w 0xc44108832c978b 0x254400867a978f 0x5400688389793 0x344134bcb802e)))) (q (q (q (w 0x12fa5e6c017002a 0x345e14bcf8952 0x12a407c80d09787 0x2f4e025826697a3) (w 0x4b4093805115ed 0x2c4e58984de97ab 0x2f5e02881a90259 0x2f662af8565139d)) (q (w 0x18a45edc3cd1561 0x2f7e2d985f897bb 0x18745ef4be18472 0xfca5efc6ff0472) (w 0x28d25f1c7630f92 0x12145ec4a358df2 0xf342ed4be58912 0x2fa62a284be97cf))) (q (q (w 0x5443e4beb89f6 0x2fb64778017001a 0x2fbe0d5819f1111 0xd245f8c0f70251) (w 0x2fce1868269045e 0x1f6a5e6c8d71799 0x17625fac48b0eae 0x1d8a5fbc5b30c3a)) (q (w 0x182a5fcc3890716 0x4a25fdc3ed0ce6 0x2efa5fec03b0072 0x12945f54bbf801a) (w 0x2f2e4828bca97ff 0x300611780f70699 0x25c4601cbff12d5 0x24560068914980b))))) (q (q (q (q (w 0x301e1ee862f0bc1 0x12fa2acc3dd0ab1 0x3c2604c4a70a72 0x6240b64c0b81aa) (w 0x5c00a87f4981b 0x1b1a607c8a1001a 0x1cd2608c3bb077a 0x6ca609c47908ee)) (q (w 0x5d439c41b38f16 0x11541ec478b82e6 0x1d6425484bf0982 0x30563b987750f7e) (w 0x12a4531ca630211 0x147425f4c17894a 0x5f40934c19894e 0xe7a60ec1971837))) (q (q (w 0x15aa60fc2d9034e 0xedc2604c218fd6 0x30642b54c238776 0x12fa613c739184b) (w 0x11542604c2982ae 0x30b63eb8c2b897e 0x30be025802104d5 0x163a618c4570989)) (q (w 0x1b9a619c47308ee 0x131261ac3c3078a 0x164261bc451089e 0xe40954c398916) (w 0x16ec2fc4c3b8076 0x30fe29c858a987b 0x25ba620c05704cd 0x2172621c8c3044a)))) (q (q (q (w 0x9a2622c0e101d2 0x5a623c265003a 0x1642624c211152a 0x69c0964c4b8346) (w 0x5ec0934c4d80a2 0xcb2628c199189f 0x1762629c30d069e 0xe343ba4c5583f2)) (q (w 0x1bd44654c57871e 0x316e07b834698b3 0x295a62ec4990b55 0x6740964a578de6) (w 0x124c2d54c5f80a2 0x24564a3891498c3 0x318e186834f0689 0x30041344c658e0e))) (q (q (w 0x31a6040846e98cf 0x9a2635c1a1024d 0x9aa636c26b03b6 0x1d12637c04b0402) (w 0xfc42fc4c718ae6 0x319e633812a98e7 0xcea63ac7910411 0xeb263bc3391776)) (q (w 0x1c245244c79869e 0x31ee25886e69493 0x25444948843139d 0x2ff461189ce98fb) (w 0x16fc31785e298ff 0x1ca455385e89903 0x16dc62a4c838cb6 0x131402583d898ab)))))) (q (q (q (q (q (w 0x207a642caa5025a 0xedc25e4c87951a 0xc4c43e4c898776 0x11cc23b85889917) (w 0x1fc40708872991b 0x8a41128215191f 0x324e02b840c9923 0x222407080e90031)) (q (w 0x325e2848938992b 0x4aa64cc0570815 0x1cda64dc19901fa 0x129c25e4c9d8cee) (w 0x328605a812c993f 0x234651c2dd04d1 0x263c01c803d010a 0xb723d3cb1f0f4e))) (q (q (w 0x329e04a8ca58f4a 0x1d643d282dd18d9 0x2ac2654c775012a 0xcb2655c3d50402) (w 0x1832656c6e9044a 0x32be38585c7049e 0xcd41344cb18c66 0x32d617981349967)) (q (w 0x32de3e985b70eb5 0x32e607080e90fc9 0x32ee132822f0689 0x32f6340871b0e7d) (w 0x31d265fc4a7097d 0x1b042fc4c758eaa 0x2a4c0b88aa49983 0x33162da85d69987)))) (q (q (q (w 0x992663c2bd0fa1 0x1b1a664c2c3057a 0x3844084ccb8952 0xc9415a4ccd81d2) (w 0x5c40be858a999f 0x334e25484c099a3 0x31c266ac2f10ef9 0x16fc4ce4c718e96)) (q (w 0x2234070880699af 0x126428585ae99b3 0x336e4b9894312da 0x10762d5841d0b51) (w 0x2bf266ec4fb15f9 0x13a45684cdf894a 0x27be27489ee95a3 0x338643b80e910f9))) (q (q (w 0x336644680e919b1 0x12f2671c5c31339 0x180a672c5d70d82 0xb441294ce7844a) (w 0xece17983b299d3 0x1be42668bfb0e69 0x1be42b0873497f7 0xe1c37d873899d7)) (q (w 0x9a2677c71119db 0x125c3024cf18472 0xc243ac460585ea 0x3ec3ae4cf3860e) (w 0x9445364cf581fe 0x29b61ab8345068e 0x4b267bc6bf0e6d 0x12642154cf98096))))) (q (q (q (q (w 0x33f60c2811c99f7 0xfc467fc7c90fa5 0x340e18a83469a03 0xb9a682c2171375) (w 0x7b414b42e785f6 0xc740a3837285f7 0x342618d8b089a0f 0xbea685c2030641)) (q (w 0x124423742fb859a 0x1d643e383f09a1b 0x34462df86109a1f 0x3be077800901e9) (w 0x17d207ac1ab073d 0xd41f34d1387de 0x1b1435b8c769a2b 0x3466131812c9a2f))) (q (q (w 0x133a5fbc1ff17ed 0x4042778ae90d8a 0x347638c87349a37 0x135a68fc6c10be9) (w 0x1c644e74d2181ee 0x349625284cc9a47 0x1782691c7171a45 0x156c2c74d159a2a)) (q (w 0x634069811c9a4f 0x1caa694c4db09aa 0x128c57e4d2b8d76 0x34be11785fa9a5b) (w 0x9fa698c1a11359 0x273a699c0250062 0x175a69ac3890716 0x6441d44d2b9a56)))) (q (q (q (w 0x34e629d87d29a6f 0xcf269dc44f139d 0x32cc0954d3d99e6 0x1bfc0808b449967) (w 0x19740fc8990968b 0x350636284d09a7f 0x162a6a1ccf30ee9 0x6ac6a2c4fb0a86)) (q (w 0x8d4118875c9a8f 0x1d843f7856c8ebb 0x352e0c8812c9a93 0x163a660ccc10999) (w 0x1d026a6c0b3015e 0x49a6a7c6830e06 0x119c1f34d518322 0x179415a8d53805e))) (q (q (w 0x2dba6aac66b0436 0x355e2df8a8f19d2 0x2a526acc1b70151 0xd6c13d4d5b85de) (w 0x17145b74d5d85f2 0x71c6ac4d5f8cfe 0x335e3168cd69ab3 0x17da6b0c1fb0eb5)) (q (w 0x1d8a6b1c2bd0572 0x16442c580b902fe 0xe1c5954d658576 0x28761ac8a1c9acf) (w 0xf5a346c68d0e81 0x29b26b4c7550f7e 0x1c0c3464a6d8e16 0x2a4087834a8d1b))))))) (q (q (q (q (q (q (w 0xd2e1b082f705ca 0x1b1a65bc5b5196d 0x1dde3e987770e2e 0x14f629e855f0b15) (w 0x35ae26086c10bad 0xc160ff83050641 0x1caa6b6c74d0755 0x143408e4d6f95f2)) (q (w 0x15cc38284df09aa 0x5c1e183c11012 0x27d26b8c44b002a 0x2b324fac6e9042a) (w 0x1c1463d4acd88da 0x150c5794c7b8e3a 0x15c282812c95e7 0x18dc1fb86129ae7))) (q (q (w 0x60c53b46138e12 0x94c385825494ef 0x220e4418bbe9aeb 0x18425dfc30f06e5) (w 0x16fc110820f0782 0x2b1e18c8ac69aef 0x35e600480130459 0x2b426bdc3170781)) (q (w 0xa41f54d7d8a9a 0x17fe2ff83fa9aff 0xd226c0c025027d 0x47a6c1c317049e) (w 0x6ac6b941898312 0x361603482829ae7 0xd1a6c3c06b0505 0x35fc2104d89822a)))) (q (q (q (w 0x362e21c847b08fa 0x3636240847f0e7d 0x362618c8d890151 0x315c3ba85650e71) (w 0x1a1c3a04d8f8df6 0x148e29181429b23 0xea26c9c3f7084d 0x11941f54d959ab2)) (q (w 0x366635584251b2f 0x222a6cdc7db0915 0x20e26cec7ff01c2 0xc444fb4d9f81d2) (w 0xe2433c873693ef 0x77411f4da18dee 0x19d432687990bfa 0x1c444e787630cba))) (q (q (w 0x6220eec5b30dee 0xc5c3ea418981b2 0x17f610c8282847f 0x1f5613d80270501) (w 0x368e0d085490b21 0x369602180450691 0x369e106821d0785 0x1b9a6d4c319023d)) (q (w 0x3a46ce4dab896e 0x1c4439a4dad9116 0x36c61bd88589b5f 0x1af42664db390aa) (w 0x26426dac561146a 0x2b9a6dbc3cb07a2 0x163a573c61b0b66 0x46426f4db98912))))) (q (q (q (q (w 0x7ac3734dbb8966 0xeb41728d5883d7 0x1b9426a4dbd8756 0x370618a8b4e9b7f) (w 0x27f26e1cb850151 0xfe26e2c09b00de 0x9c13d43f9808e 0x27f412482e51b8a)) (q (w 0x34463188d109b8b 0x371e37186d515ad 0x34062b0855f1a01 0x93431b8dc713d5) (w 0x1c340c449eb8e16 0x372618a83449b8f 0x34426e5c2f71b09 0x178a6e6c24d0e16))) (q (q (w 0x13426e7c6d50d92 0x57c0a84d1f9a3e 0xa841b980c708de 0x2401a80270532) (w 0x543fc4dd180ea 0x176a6e9c95b002e 0x250a1e8c3d10406 0x13bc6354dd587de)) (q (w 0x1b4c5bc4dd78202 0x3766147837696f3 0x2f9e2d9861b17cd 0x350e028804b1a85) (w 0x33ea6edc1ed04a9 0x346e94ddd8a22 0x11c1fd4dd392b6 0xff602383fc87f7)))) (q (q (q (w 0x17fa474c46711d1 0x22f45e145ff808a 0x1a262e286889787 0x357a622c0e51889) (w 0x1c346dd4d5f8c66 0x2b1e3868ac69b77 0x295a5c3c4b3170d 0x19a42ac4a5789ce)) (q (w 0x301e2df8c068ab3 0x2af2565c5bf1595 0x1c1c5a74abd8e1a 0x377e3a68d90969f) (w 0x2afa6c5cd8b13f5 0xc245e84abf8c36 0x378627d8cde97a3 0x29a26abc62f1aad))) (q (q (w 0x19b46ad4a698e06 0x2d162728b449ab7 0x35da6e2c3551b89 0xc6c51b4d778c62) (w 0x305e01d8c16946f 0x337a6b4c3b71ad1 0x3c6c44de389c6 0x340623b8d009b13)) (q (w 0x347a4f5c35513d5 0x11dc5ec4d1f8dfa 0x2ece3de8bb297b3 0x31426f2c6f90e69) (w 0xec67a4c518a0e 0x346e3808d1a99eb 0x1d7268bc3bb1a2d 0x1c044bf475d807a)))))) (q (q (q (q (q (w 0x36d637c8db492ff 0x36da5f2c47717c9 0x141458c4db7876e 0x350e01c8d429bcf) (w 0x30526b2cc331ac9 0x11dc4974c159846 0x11f4240860e925f 0x114023860e9bd3)) (q (w 0x305e1dd8c169bd7 0x34026aac2ef1aa9 0x14c6f34d018772 0x24be608892e9bcf) (w 0x19625cec1491739 0x196614786650cfe 0xc0437f82390679 0x171c1058b308cff))) (q (q (w 0x29544d04ded8636 0x37c61ab83469bdf 0x171c506868d04a5 0x1c0c307860b0db6) (w 0x7f40fb875a8d1b 0x37d602b812a9be7 0x37de4bb838711ed 0x37e63bc87830211)) (q (w 0xdca345c4b30d15 0x37f63918dfb8292 0x5a26ffc28b0559 0x198c2f14e01872a) (w 0x248e39089229c07 0xdc2702c6db0e85 0x25440042938526 0x6a4028812a9c0f)))) (q (q (q (w 0x1ce416287349c13 0x322e1888c8a9c17 0x1312706c07d0569 0x3841b24e0f8a86) (w 0x38c1b24e1181ba 0x54c708887d19c2 0xf3427e8d6a9c23 0x248a70ac6251c27)) (q (w 0x19945f64e17852a 0x4d44784e198cda 0xa347084e1b9042 0x5846674e1186ea) (w 0x297432d8e11199f 0x386c465835b11e2 0x1c445d083a911ea 0x22c417987f311f6))) (q (q (w 0x38461ca882111de 0x5240ae8e190561 0x1aa270cc28b06ea 0x377a70dc6af08be) (w 0x3846704e1d8e3e 0x22c2710c1531c3f 0x6dc5338d591c32 0x384670888ef1042)) (q (w 0xab270cc6df1bbd 0x128c25f42898512 0x1d643cb82429c47 0x34607d80d08487) (w 0x28e207dca270641 0x1e5e0a4872316f6 0x17ec36087330999 0x1c0427889a10bf2))))) (q (q (q (q (w 0x28e6311823907de 0x49a58cc0551631 0x19bc00b4e2599ea 0xac433688d09c4f) (w 0x6ac1bd885491a3 0x38ae1bd890a9c53 0xe7a333c6671c4d 0x1c4451a4e279c52)) (q (w 0x84c33382b29c53 0x38b61bd890c8ccf 0xab432d81f50bb1 0x2c444884e2f8562) (w 0x38c61bd890e9623 0x91c6f64e3391c2 0x1e5c0408a369bdb 0x31a51bc0110016))) (q (q (w 0x11543e84ab7956e 0x2cde59b87389c6b 0x38de36186b50671 0x38e6451862712c1) (w 0x290271dc169120d 0x2c3cb88d1124e 0xc7c51b828d0022 0x13e46b748d19bda)) (q (w 0x1ae419b4e3d8a86 0x4941344337867e 0x7fc470433f866e 0xb5455c46b992ea) (w 0x1e5c33280169573 0xac271fc0110016 0x248c0a28e3f1482 0x1e5c1468a37002e)))) (q (q (q (w 0x9623cbc0110016 0x29045a449238592 0x28dc1ba81451693 0x1e5e3cb8011051a) (w 0x224a51bc37b1125 0xeca71fc8df0c4e 0x27a431f869f1506 0x220a541cd5d06b6)) (q (w 0x7440e1894f0a92 0x390622084430872 0x2c4a721c6e109bd 0x4044a58b138e12) (w 0x15c284812b01ee 0xebc0c88e4110c6 0x391623e847f0902 0x175c3e882c31c6d))) (q (q (w 0x251c1e6854b198a 0xe1c39b8b2b0a3a 0x1c443958e45120a 0x24dc31386f5122e) (w 0x39164ab8de90c66 0x256c38f87031b19 0x94c6f4869f1c8a 0x255c32d80a704ba)) (q (w 0x19c414e828d11de 0x363622184390b96 0x1d22722ca5d128d 0x11fc240871f0e06) (w 0x39263888e449c8f 0x138427e8d8b126d 0x4044314e4b928e 0x169c26b81c51296)))))))) (q (q (q (q (q (q (q (w 0x3dc23e847b08fe 0x393e07487e69c9b 0xcda728c16d028e 0x220c72885a31c9a) (w 0x24141bd837d11ae 0x10e4724894f0ea2 0x1cac29b84410886 0x39144a74e4d8e22)) (q (w 0x39341c389050ea2 0x256c3888de9045e 0x120423d86af1c8e 0xa8c6c688a10c6a) (w 0x172c338828d053a 0x255c32d84430872 0xbec6f44d8d91de 0x391e221866b0c5a))) (q (q (w 0xdf406a8e4f1105 0x235c629890506e6 0x228431385d903fe 0x9342d886cd0db6) (w 0x110c21c8de90c16 0x1c2c18a847d0882 0x384c4a34e4d8902 0x196c49b89531ca7)) (q (w 0x363472686170c66 0xa8414689530cb6 0x10e44ab8e470ce2 0x2afc4a34d8d8886) (w 0x395631f89371c8f 0x252c4318c4d1c49 0x16942858191038a 0x80429b894f083a)))) (q (q (q (w 0x31543958e450976 0x251c6d08a650bae 0x10e4320837d1106 0x1104221847b08fe) (w 0x16cc2f6891708e2 0x2284388861712a6 0x38964a98e55083b 0xd5446b8bf71141)) (q (w 0x389448283ab069e 0x11fc2408b2f12b6 0x12ec5ea4bf792a6 0xcf225dc91708e2) (w 0x35a4712c30901f2 0x64472088630976 0x19e43958455075e 0x8e437f88310e22))) (q (q (w 0x11fc24087448977 0x315410084ba9caf 0xffc2fb8a650bae 0x254c2d985ed0c82) (w 0x395c4ad86ff0c2e 0x1dda25dc8a10472 0x3e408084af0ebe 0x72c4318ba3024e)) (q (w 0x147c44181911c82 0x7ec1e5837f075e 0x2afc2eb83d10e56 0x235c18086c714ca) (w 0x12ec31f8a83126e 0x10e472b895b0e22 0x20c423884410886 0x185c4a985b3122e))))) (q (q (q (q (w 0x2fdc47786ff1056 0xa74335869f0bda 0x256a1e5c65b0542 0x395420e83d18e8a) (w 0x120434f83cb120a 0x254c6c6865b08fe 0x9403643cb8cd6 0xf1c6c584250276)) (q (w 0x11ec55f85d7126e 0x251c2d9847d013a 0x12ee4a988a10c3a 0x394435e8beb1105) (w 0x253c5b681d714ba 0x29404e84430872 0x218c4a3865b0882 0x2c542a6888283af))) (q (q (w 0x168c2ce895b1ca2 0x110c21c81d70e96 0x75e4a3865b0882 0x75c28fc37b11ad) (w 0xf1c6c5842500d6 0x186455f85d7126e 0x16cc32d847d08f6 0x12ec4a3890512a6)) (q (w 0xa8c146866b0cb6 0x253a0ebc29d1686 0x1d343a8895b1c92 0xf2c5a181d70977) (w 0x75e6c6865b053a 0xf2e44181cb0b55 0x37a20ebc1d71179 0x87c6ae4a838c6a)))) (q (q (q (w 0x9344774b438c76 0xd6c4dd4b6d92ae 0x24125fbc21f0dd2 0x218a6c6c74d06f6) (w 0x57407c8e498e8e 0x7ec10182ad131e 0x396648b883103ea 0x245c2388b1f0642)) (q (w 0xdec48288a105de 0x1c4439585470a76 0x220c0eb83750602 0x19ac4a9865b06fe) (w 0x10e42208443117a 0x109403187e69cb7 0x18941e38ded126e 0x29942ec85dd12ae))) (q (q (w 0x39222eec47d08f6 0xab43bd815d0202 0x33c2ee81f51cb2 0x51c72d85b50d8e) (w 0x75c180833d06ea 0x220c34f88a105de 0x14ec21c844306fe 0x24143a8894f0a86)) (q (w 0x256c388872b06f6 0x22f433589531b1a 0x38ba2eec65b0882 0xdd42d9861902ba) (w 0x9341aa89570752 0x1dec2ee88ee8ef7 0xdec1bf89051106 0xbbc0eb84430872)))))) (q (q (q (q (q (w 0x19ac4a984411142 0xdda2eec22f117a 0x34123bdc6cb02c2 0x5841ba4d8d86a2) (w 0x240a883749c93 0x2741568e491406 0xbbc10b8441014a 0x1bc437a8b6c9cb3)) (q (w 0x235a2eec8a10bba 0x22f40eb85dd1cb2 0x391c4ab45dd9142 0x1abc31f89370c6a) (w 0x1774177848108f6 0x19ac4a988a10cb6 0x2cbc4ad45dd917a 0x2db623f84810e22))) (q (q (w 0x9f40118e491405 0xab42ee809d0d3e 0x228445e82ef03ea 0x51c3f3402383ae) (w 0x8c72a86ae9c8f 0x196c23d848114ca 0x254c541895705de 0x228445e85dd0cd6)) (q (w 0x17763a68e568047 0x1f9a541cd7310c5 0x2e2c5c64d7381c2 0x395633588bc9c93) (w 0x396622184390ce1 0x24dc02b80e510c5 0x7d4156807d1b32 0x120413482650092)))) (q (q (q (w 0x37a4117847d08f6 0x362c28888629b33 0x33141e68937025a 0x251c725854b0fa2) (w 0x189c32d891704c6 0x33160118e5512a6 0x177c2da8455198d 0x1cdc28e8cc50bb2)) (q (w 0xb5c1cb839d0e72 0x245c35087531b32 0xdf4441872d03ae 0xdec46b84430872) (w 0x189c48286ef0e56 0x395472c871112a6 0x255c32d84410046 0x23bc6578e4c8bbf))) (q (q (w 0x16ac0c8839f070e 0xb541538e45129e 0x12044ab85df0d5e 0x1cac29b847b08fe) (w 0x39643888953120a 0x33d2153c65b1caa 0x1244318129189a 0x142c21285111296)) (q (w 0x392c55f89371b16 0xf1c722894f128e 0x29946d085d70402 0x1c4462a82a70b66) (w 0x245c23e847108f6 0x24144a986270cb6 0x16aa153c0231caa 0x220c3a5837702b6))))) (q (q (q (q (w 0xdf429b894f0e3e 0x11fc21c872b1c8a 0x177e220844308f6 0xc3c2ef870f06e1) (w 0x241453281ff11ae 0x171c59782528bbf 0x177c4ab8b231bd2 0x11fc24082a712b6)) (q (w 0x75c32d847d014e 0x8c72a895304ba 0x1abc1798670854f 0x110c23d84390902) (w 0x196c72a82a70976 0x15341e5894e854f 0x11ec23f843914ba 0x251c29b84410886))) (q (q (w 0x196c34f87110e56 0x395c4ad43cb854e 0xf2e153869f0796 0x11fc24086ef07a1) (w 0x18cc729893687a3 0x10744ad44bb8c2e 0x196c25d89570bbe 0xa9c34f825d03ae)) (q (w 0x8c1e5890512a6 0x138472440239caa 0x162a0ebc47d08fe 0x137a153c5611a6e) (w 0x1c3408989471a5a 0x75c4a7847d08fe 0xa9c72083a88797 0x256c1e5894b083b)))) (q (q (q (w 0x253c1ab86a30e9a 0xbcc45e43cb83ae 0xf2c2efc6ad0977 0xf2e011847b0902) (w 0xf2c2efc7510bbd 0xf2e011847b0902 0x11ec01184810bbd 0x1a7e28089468ce3)) (q (w 0xd0a591ca93126d 0x6441d2812701ee 0x120417986ad026a 0x8c41a80a708f6) (w 0x22f434f825d120a 0x2bb44ab43a5928e 0x1b043e3863307e2 0x33743d387d7126e))) (q (q (w 0x245c2388c09155e 0x19742a18bcf0c2e 0x1bbc5b68a5d0cbe 0x35b44a9895b1956) (w 0xc3445e82f3195a 0x251c1d288d7069e 0x1a7c338894f098e 0x185c48283cb10c6)) (q (w 0x2f5c6288390874b 0x38a4705883108e2 0x17744ad856116da 0x253c1d2894b0de6) (w 0xf2c431869f0ce2 0x2c4a1d2c905065e 0xcec4ab822f01ee 0x11fc24089a10672))))))) (q (q (q (q (q (q (w 0x39444143cb88fa 0x1f9c11188bc8ce3 0x1b342e389bb01be 0x10744a587090c2a) (w 0x1a7e23e848106ba 0x11f423f851909a9 0x252c6f189468f4f 0x185437087a71627)) (q (w 0x1e9e2c1847d0902 0x1a7c3d387091625 0x160c5d185dd12b6 0x1a7c57a88d68d3f) (w 0x255c316863312a6 0x23bc25d822f0472 0x107234fc905074a 0x70c09a441d86ba))) (q (q (w 0x254a3d3c8bd1106 0x17e2589c62d15ea 0x16cc3638b6d8992 0x28e449b863912a6) (w 0xc0419e8b1312ae 0x1bd4276841d11ae 0x17744ad87110c2e 0x1e9a20ec9050976)) (q (w 0x110c21c894706fe 0x1e9e48288350882 0x11fc36486cf09bd 0x79c1584a3988fa) (w 0xc404187e7117a 0x28e407280df1376 0x28e61ae809d0872 0xd7451c812f0751)))) (q (q (q (w 0x10744a587a711ae 0xe9447784bb0046 0x350c094441d920a 0xcf419b838d071e) (w 0x329a25dc91708e2 0x20c42388c4717ae 0x15c31c89368f4f 0x2bdc0fc8ca912a6)) (q (w 0x185c48b883108e2 0x1e9c5eb80f901fa 0x12ec1c680fd0f4f 0x185c48285dd12b6) (w 0x9940288ca69473 0x11c41c68a3904ce 0x2e9425d80fd1062 0x1bd42ee895b0b06))) (q (q (w 0xe944778617120a 0x99a51cc41d10c6 0x245c2388d430f4e 0x24da3d3c0fd0c2e) (w 0x255c134863300ae 0xf2c3d38679057a 0x12ec4a58a390e6e 0x10744318583174a)) (q (w 0x1bd42ee895b0e22 0x185c48283a511de 0x218c5d284bb0202 0x17744ad869f083a) (w 0xe9447786f5120a 0x177c4a743a58b06 0x8c23d8481074a 0x150c55743a5920a))))) (q (q (q (q (w 0x86401582b48797 0x12ee10c8e0c883b 0x1d444a783cb128d 0xbe44a989370d5a) (w 0xe94450863b0c7e 0x8c23d8481120a 0x9a4204805a874b 0x1db41fa82010baa)) (q (w 0x368466482c30f92 0x197c32e8bd90fa6 0x157c2c28587162a 0x6ac5958a350e6e) (w 0x245c41884710732 0xdd202dc7110dde 0xa6410882231c8e 0x19745ec8d4488e3))) (q (q (w 0x218c72289470cbe 0x16c1cf838901ca 0xb5438889171062 0x110421c837d1106) (w 0x2f5c431405b8886 0xdf4441805b01ca 0x10e445e82ef1142 0x2a0a02dc4410886)) (q (w 0x10e41be888301ca 0x228449b84410886 0x16c4a9863b0c72 0x8e419b405b8c2e) (w 0x228447783870b0b 0x18fc0eb80f712ae 0x2e345d284d70c66 0x1ab402d84e11746)))) (q (q (q (w 0x11fc240872d0ea6 0xe54011847d08f6 0x395a02dc583074a 0x38447f41d78d46) (w 0x27415a82af00fa 0x35ca2c3c835014a 0x220c2c382110446 0x110c21c837d117a)) (q (w 0x6b43b345878882 0x256c0eb85868bbb 0x16e1d2802300b6 0x1bbc1e8874b12b5) (w 0xcb43bd82b283af 0x3a447f87e70422 0x20d4052809d01c2 0x59c2d543d18046))) (q (q (w 0xabc15986a302d6 0xc9407080e911fe 0xdf445e888307a2 0x11ec23f8439061a) (w 0x1104052809d0886 0x253c1d28023106a 0xbbc157405b80b6 0x2741e888ff06ce)) (q (w 0x8440118835014a 0x38407487e70622 0xe9402d839501ca 0x2965e0861480b7) (w 0xe941be805b1105 0x22f422184410872 0x2aaa02dc3a50a3e 0xdf433843a58e1a)))))) (q (q (q (q (q (w 0x241422084430872 0x24141bd88d705e6 0x11ec24086ab05e6 0x147e45e805b0046) (w 0x254a2c3c29b06e1 0x102c1e383cd19ce 0x8bc6f4895707de 0x177e02b862b04d2)) (q (w 0x338c1f080e1077d 0x1d7c185467199ce 0x2992185c9171062 0x2f3c094872904be) (w 0x97e119830b019a 0x9a4024899f0849 0x31bc2d986c704be 0x97e23e847b0c42))) (q (q (w 0x182c72886db0b0d 0x97c4ab8caf0e16 0x254c6c585a30b3a 0x12942ef89370ce2) (w 0xb5441a847d0902 0x22843a5895b0e22 0xdf444181d705de 0x110c2208439061e)) (q (w 0x1d44482837b11ae 0xd0472141d7865e 0x11fc2408de90c16 0x137a12fc70d08fa) (w 0xd04684830b8dba 0x11f4053847f04aa 0xc3c1a640a78e1a 0x342472745878e1a)))) (q (q (q (w 0x142c59145df8dba 0x161c07b85df09aa 0x1c346dd825f014e 0x11f423f81d71296) (w 0xf4435582ef1142 0x220c1bd88d7061e 0x1a9c3a8890506fa 0x110c240847b0046)) (q (w 0xd9c4a384390882 0x235c441830f07a2 0x110c21c837b06fa 0x241428f88630882) (w 0x1aac17786a70ea2 0x8c23d848100b6 0x1084014806c814f 0x1384284893713f6))) (q (q (w 0x11f404e82ef014e 0x11ec240805b0d56 0x22f428f88630046 0x1d241b38b008053) (w 0x1c7c4418b2f08e2 0x1d4c1bd837d11ae 0x120417982ef120a 0x1104221847f0872)) (q (w 0x1a9c3558029117a 0x120423d802300b6 0x3dc26940238a3e 0x16e0f682528053) (w 0x1f4a04ec5b703c5 0x4f419640a79be6 0x97e0ff80fa83af 0xf461ab81c30751))))) (q (q (q (w 0x10e61a28dc713fd 0x992220c75d0679 0xfbc26644438582 0x11ee037827888e3) (w 0x1600287950409 0x2a7a102c2eb0269 0x26f223ec70d062a 0xc541a4447f803e)) (q (w 0x162c228858e8903 0x147e130812a88a3 0x19622c3c0bf00d9 0x21e22dbc5c50e42) (w 0x17aa2e2c37f06f6 0xf8e337822707c6 0xab22efc37b1165 0x364a32cc0810062))) (q (q (w 0x2622338c06307be 0x8c054469f8046 0x1a8e0118a4c8153 0x294a3b6c0231345) (w 0x8c533477b8046 0x1e9e0118a408f2b 0x28aa3f3c0231705 0x8c3f948318046)) (q (w 0x20d60118bb08fe7 0x24aa00bc023002d 0x8c57248638046 0x22f60118bae9143) (w 0x3200ac0230029 0x8c624400d8046 0xb9e01182e691af 0x477c02314d9)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,163423802697231364241838096388),(6,128657491853445),(10,128657491853459),(11,128657491853475),(12,1008895386771816544),(17,207),(20,5571448186699267104838),(44,9740061028098951421956),(45,819750801170038951),(46,9740205152083120300036),(54,756688309946753156),(55,900803498022609028),(56,900812294652502148),(74,14942214005766452543494),(78,3726467505962992566307),(82,609138438938069845619039060134),(83,17614096554156082120614530692296097798),(84,95668115996806),(104,3210102791484442091539),(119,12080873624),(122,436884902143983641),(125,486445941139087396),(131,10256777031044749778962),(132,10256777044239291965458),(142,819742003801809042),(143,963857191877664914),(144,963870386017198226),(154,53199119357142800555049013),(177,14832353435),(180,121501739647029),(196,117658147291287),(210,3579091737048842248221),(217,1947304459941199242945950717706246),(235,9002988488607149621401),(238,95042092008905096180214940642416841966230317176061958),(245,5071211541165355121754211632955557),(258,477897147441575265350059556917),(287,1107986675685204131),(288,10847144907794660253730),(289,2068969203979851894350259825983492),(297,819750800968704162),(298,1035923583082487970),(299,1035927981128999074),(300,1035927981531660455),(301,1035927981531652258),(303,486445941139087401),(313,53332018634788),(324,6494042138999314997388),(329,137454725513391),(339,477900472245684983484025339991),(341,8302034753246343725209),(357,1076457628526428294),(365,23575861470592067547824134),(371,97318121750662),(381,128654404575399),(385,14647012061241271173124),(386,55528894308371),(389,9261373532570748764310),(411,34088551759894),(415,257510268550921167363929022489),(417,6789226073526046621846),(421,4989982852131919602931171549454470),(439,3984965149813551734820),(442,1392794),(456,193137991266166129909121024006),(466,968375087236792473),(473,1153027619828375712),(474,89070240825411),(479,887298196832829572),(480,109412279795844),(481,950348591616016516),(482,1022406185653944452),(485,55531847458889),(488,869295345208893593),(491,11953868503918762827780),(492,11953940561512800755716),(493,11953940565911115702276),(497,1044961021390069893),(498,125358017413317),(499,112163609419908),(500,125357748953220),(501,125358017388676),(504,179226167279687),(505,179227241021511),(506,179227241136199),(508,14362935495),(509,15436677319),(510,15436792007),(524,74357129229057803381031049),(526,1062946280693899397),(539,14942340130748496445506),(540,6789226075724600008856),(541,923326993851793540),(544,160626238498417080042890779954383341879300),(545,3837206520499544596516),(546,986377388634980484),(547,1058434982672908420),(549,128657491853447),(552,436900846807654432),(565,1153027619761160345),(568,35667112131297494145056841),(573,4056937535863762914958918949142660),(574,118209782292633),(575,193140409339130255956431208457),(576,1107986675685179542),(581,1513254010118275088),(582,1513262256791060496),(592,1008921229187940496),(599,14647120165776485146642),(603,119861130453138),(605,8707655931444424056965),(619,999917878962077846),(622,8301940162809621061767),(655,26598175997110092726214678),(657,1270067323734286354),(670,4685909893919765954589),(682,15034196124),(684,1099004218328064201),(686,4353868500592994476102),(693,12913153249393756520478),(694,12913288357382577635358),(702,1008928926708973726),(703,1144037465621479582),(704,1144036915530088606),(706,463904850170945558),(707,756693258285949060),(719,137454725513389),(720,31435797948646749693878342),(731,15772475565),(734,14647192232167689969698),(738,12886179893),(740,75566940623001157109170323),(745,50583374045252),(750,1012664271464551554390421651462),(751,12886310965),(754,8707903660212067082409),(757,1062977070777794724),(766,70124486732196270763475077),(767,128106528039079),(768,633895425966095133300089233584),(769,1044961020786090148),(770,1153052360249286801),(771,77378373718302819108585624),(775,1071984270166769830),(777,8781690628810659405990),(812,7563957798874498965637),(819,69219046881190300020400268),(824,574474001664461018863875989637),(829,1648378493627318318),(830,1648386740300103726),(831,463901001746030614),(836,1148547113166889158),(837,9076798002144061104275),(838,77380661366798129219289256),(839,1144045712696983726),(845,604186980938614244832480403494),(847,1013405584475791494),(849,9224196290704877682822),(857,69826371108926),(860,8486529193584326156325),(925,4706014259377751952948559950749830),(926,3837319124235667931153),(930,140754603065566),(931,869289847181017241),(938,14351864145614343290884),(939,14352044320389790793794),(940,14499438098204019703812),(941,14647012050793696116740),(942,1582191373794258791636246970105860),(943,14794586003383372529668),(944,14794766178158820032578),(945,14610172612439680614406),(946,15772041389),(947,15089787958356128956422),(950,1013416030708703366),(951,3350793),(952,3219725),(953,14351918195407746891782),(954,14462598659850004201478),(955,36541956653704932515147708198584287634233619791890),(956,14794640053176776130566),(957,1103477026998820998),(958,8707655931444088512657),(960,3252503),(962,3350807),(963,3219739),(965,572024230804463647),(967,3318049),(969,3219749),(970,106114751643782),(971,113261308829853),(972,3252519),(974,3219755),(979,97318390186118),(980,3187039),(982,3219773),(986,3350845),(989,140204243271902),(990,89070240825351),(992,3219781),(993,3252549),(996,3252551),(997,3285319),(999,32947139744651717431099458),(1000,33551602663466231138893870),(1001,14610298737421724516418),(1002,8560118009301034123397),(1003,14499618272979467206722),(1004,4353927054535982620710),(1007,3318097),(1009,3285357),(1010,89070240825423),(1011,828762948428349584),(1012,900808995714924616),(1016,94568872820868),(1017,1148524018590261382),(1018,756693807639068712),(1019,1148524020201029792),(1020,1144003375592931454),(1023,1026909785281298532),(1026,729668911339962396),(1027,1035916984536039526),(1028,963859390498111574),(1032,89070240825428),(1043,810737003167514676),(1045,126456052408487),(1048,74355690216364324613652614),(1050,7121267466302190198918),(1052,864780198695960640),(1070,729666712316706840),(1073,7121240444705097097350),(1086,819744202422255670),(1089,1053962173263609884),(1101,423386199433338905),(1104,869292046472691846),(1115,8043699256026075586624),(1118,119860459053203),(1128,8523323598695747002421),(1131,584378428746742609997659922589),(1140,108312365498509),(1143,69822587350213885338714246),(1151,52292351196454935610835076),(1162,128657491853396),(1164,986377389238960260),(1165,531458844581601302),(1167,8412471988114417819676),(1169,1035927981732987047),(1171,11409809565),(1175,11602029752402043787644045980056605914803732529156),(1177,2023578),(1213,77380661420835825108852808),(1214,15034138713),(1215,3468384250457521315862),(1216,3579064714899979952159),(1217,4058752127206357917737),(1218,52594619603403980974112900),(1219,1153045212618424477),(1221,11544002613),(1222,117661167190105),(1223,15089733908562725355524),(1224,2150158270771006118228631549427716),(1225,680108419080183858),(1226,1153027619627073705),(1227,515036254982392440546467774489),(1228,126457260343401),(1229,9003056068993060544676),(1230,1044961022799421613),(1231,108307801612370),(1232,463904850171019305),(1234,140750441783456),(1235,8781690607368437842089),(1236,7416460407477615337608),(1237,17114218650),(1238,436900846807285789),(1239,109963242963009),(1240,900819441544658972),(1241,9445777926758532939921),(1242,4058752127205888016406),(1243,47832447057945),(1244,137450900152477),(1245,134152768102564),(1246,193140408490553001469529890820),(1247,48384216547357),(1248,5839167517),(1249,125906430894249),(1250,35667370430758769427669033),(1251,1004372544080232558),(1252,4685909894469522219040),(1253,9076870067985375895718),(1254,463901001410486308),(1255,2150158270771006118235229424582662),(1256,1004422574141300882),(1257,8449514108801221181593),(1258,833265447134036008),(1259,1049449226176331828),(1260,53332018757661),(1261,9445881521099734081767),(1262,95668115996756),(1263,56631627382820),(1264,8560302678878136615048),(1265,833258850064269364),(1266,1026920232185536612),(1267,11879653440),(1268,7121258459103539544200),(1269,8523364146487569604777),(1270,292185285143130409415026720791),(1271,47834460618777),(1272,5839167556),(1273,70126110225834137407783044),(1274,125906430894243),(1275,1098979476296245411),(1276,7600927850414539522182),(1278,8560158545546373832840),(1279,101167352037526),(1280,869295345141883030),(1281,53199119402195294268555396),(1282,531458844581601318),(1283,34088551882790),(1284,1148553160883396786),(1285,574469467638996418572978274436),(1286,1153061709118554295),(1287,3691421732),(1288,8560118005452407636032),(1289,9076626847213192241302),(1290,8560158544446727987336),(1291,62870636635070970534658181),(1292,101167351939222),(1293,8523368657784919367830),(1294,70126220757662197494259848),(1295,1148519072331612310),(1296,8560118012050081652872),(1297,9003074085041173471428),(1298,70126146975189502417723528),(1299,486445941139071012),(1300,1062946280693858467),(1302,8560118009301034098824),(1303,1013430875927879833),(1304,77379554481080115515695264),(1305,137450900168863),(1306,572024229395619902),(1307,98967321321512),(1309,1112518865702125732),(1310,1153061709118447831),(1311,999887088878067862),(1313,17114218666),(1314,1026915276597567525),(1315,9003074085041038721187),(1316,8523395679382683590806),(1317,137450900283565),(1319,9076798002144061079635),(1320,9076766459352336187539),(1322,69825297104947),(1323,51682885672982),(1324,139653010940059),(1325,499958389490360388),(1326,67077457846357),(1327,8302034753246813757600),(1328,6174728277),(1329,1744450650320982405170890815881220),(1330,59380540940324),(1332,1153061707910537414),(1333,1099007517265797316),(1335,17047535735),(1336,14362787959),(1337,15772082349),(1338,8818075149170713051174),(1339,7600855791170697257094),(1340,1004400035360940166),(1341,1098984424098529433),(1342,1031430429687971993),(1343,9445602257235738886297),(1344,1153027618821578897),(1346,59380138180693),(1347,16778715290),(1348,3800358072196287201288),(1349,801734202630529170),(1350,64874877435911),(1351,1040457422434017446),(1352,73753035317191153861034117),(1353,40134926082070),(1354,8707786537483153735837),(1355,9445795929614049476777),(1356,455615133428830169469295992983),(1357,73753182900152593737392292),(1358,11073396786),(1360,1076430138118160446),(1361,396356902134743065),(1362,382846103252631577),(1363,108308070072405),(1364,3579051196402905620505),(1365,9076766459352336187545),(1366,454914145805574217),(1367,454916894853079113),(1368,3837377679278167588900),(1369,454916894383218717),(1370,436895897461399574),(1371,4219177000815758872965461175509028),(1372,797228950245154852),(1373,3579096243397449687062),(1374,7969961829224420925593),(1375,486445391383535689),(1376,414379550068875332),(1377,130300315967573),(1378,17047142519),(1379,968375087236694163),(1380,9076870068535266394183),(1381,1099008066954502308),(1382,9003042556543501631629),(1383,1031430429688086697),(1384,50583374045209),(1385,1107986675685277843),(1386,138001058816147),(1387,9076838516946374115497),(1388,8707786535833684967581),(1389,4353927054535982620742),(1390,396364599655661593),(1391,436889298781052953),(1392,1153051260939010159),(1393,3579082729849251667993),(1395,4353895527688249614374),(1396,391847256133091353),(1397,752158315597078536),(1398,35667149065323534627446819),(1399,9076766473646993752159),(1400,414379549934395428),(1401,73752924623181820881207381),(1402,55529028624425),(1403,1582191373794443236556237485244420),(1404,67626139844693),(1405,9445746397716005183689),(1406,53332220223570),(1407,574474001664461016664517189785),(1408,135802035544228),(1409,454911946580967497),(1410,55531176370249),(1411,131403183644834),(1412,137450900267171),(1413,1130504673822130342),(1414,83019033739289),(1415,9076770979996205891679),(1416,139650863104126),(1418,8523710556),(1419,139650862661685),(1420,31435650374687562276347921),(1421,531454996156563478),(1422,1144045712361414830),(1423,15053020595190753755202),(1424,134705677983913),(1426,396347005456244744),(1427,70125113957525223174881433),(1428,396364599655604232),(1429,69826907979838),(1430,137451235827885),(1431,140203706269879),(1432,8338730057169286496419),(1433,46731391868936),(1434,4353854987594887520281),(1435,4990007617582793217391287194861591),(1436,1044961020786016365),(1437,105563585773621),(1438,292183169190877664491053064261),(1439,4353827965997123420182),(1440,553993337607725124),(1441,1031430429688012966),(1442,3800421139085892444185),(1443,14832853170),(1444,62267243654439828041334918),(1445,977387233823948953),(1446,8560284664479895593158),(1447,9408668240540568248489),(1448,1062975419295539364),(1449,123155503587413),(1450,74357129233564152391721113),(1451,3726656682439263952933),(1452,1157531217576067100),(1453,9224353919440681926802),(1454,140754602934447),(1455,121510666272797),(1456,35666780062882019517325337),(1457,17114259626),(1458,140750441807905),(1459,14698340511),(1460,9445881510651823202480),(1461,463904850171043881),(1462,292185285143130405016711774231),(1463,8781695141208057897161),(1464,12349530247),(1465,311984466314865308045613858822),(1466,743144521957285941),(1467,14698340509),(1468,2023594),(1469,120408536825988),(1470,8523395679932774949014),(1471,54432000311381),(1472,109961364119641),(1474,968375087236792479),(1475,1013430877136019603),(1476,1044961020786090153),(1477,8191327264457341984921),(1479,1582186419313723367543556622385158),(1480,29620711947609596695445539),(1481,123158724812885),(1482,8781690636508180562086),(1483,140203706269911),(1484,7969885235041178214486),(1485,9408902454662783312048),(1486,999920078253867165),(1487,16443130010),(1488,123708011552928),(1491,1130538758749741222),(1492,100617260425342),(1493,414377898519330841),(1494,117657945448533),(1497,3286111874179291240596150509764612),(1498,6494033130150792765585),(1499,73753035317191153793925252),(1500,414379549934559237),(1501,1582191373794258791633498526580740),(1502,1004356049392304160),(1503,16778698906),(1505,128657491853484),(1506,999917878961684551),(1507,1098979476296278179),(1508,274854729019061305799199555590),(1509,1053962173263904832),(1510,1053962173263806516),(1511,50583441154067),(1512,382836206641291283),(1513,3837107435809445978117),(1514,14623090145007869045209964046367006724),(1515,436897545118228497),(1516,2576128492272046993798200480104454),(1517,3837377679278167629860),(1518,3726638666390681493540),(1519,463926291654434857),(1520,35667149065325183895003177),(1521,252563344724350988826827685894),(1522,2576128492272047016320048250077190),(1523,463926292661215268),(1524,436897548071485469),(1525,436895898602283033),(1526,1053962173263822902),(1527,1008892082800304153),(1528,83019033681928),(1529,40877493286893997108255926470918217736),(1530,262470492148165809933201719312),(1531,125907034874025),(1532,119688341966159519812812806),(1533,40878466961410817424006821977403351122),(1534,5905784839),(1535,436896998315237401),(1536,1107986125592780823),(1537,69521130293725219243925529),(1538,69521499733012600479522841),(1539,9003074084491283243209),(1540,53332421574741),(1541,98966449619076),(1542,8117288055794293727372),(1543,1053962173263708200),(1544,67078128689202),(1545,69827176611919),(1546,136127570000526976178834296865758493327364),(1547,25692736069540179337207812),(1548,52232909946965),(1549,427890345259556889),(1550,427890347474149401),(1551,292768063391211537),(1552,14462679751585358856222),(1553,5906276419),(1554,105784551419032553904578590),(1555,58156300983702769641168045028365811742),(1556,396363501955981341),(1557,48384216547405),(1558,973052910733338980513516994626),(1559,3837233542096906035205),(1560,490942942824538189),(1561,53332220174368),(1562,619044377583409274917980520580),(1563,48384216539213),(1564,831925026245498467605738160144),(1565,48380659310599),(1566,4353900032386247475235),(1567,3579091738698311180320),(1568,3837251552646923583513),(1569,1008905833407086688),(1570,99516675235864),(1571,468400752277372933),(1573,3579082729849251667985),(1574,396352504088174609),(1575,396351403972616217),(1577,1098984424232886436),(1578,486445941138989091),(1579,118479416146543790589607942),(1580,100067638698036),(1581,1107986675685277719),(1582,9445746397716005068960),(1583,396339309143334929),(1584,9445746397716005101728),(1585,1107991623487627430),(1586,1148524020133961894),(1587,40877472992081720651228159970367447048),(1588,71334740861516989100040349),(1589,436897544312922134),(1590,468400752277348360),(1591,3837377657284981891077),(1592,140203706294487),(1593,807172572763133262769930436646),(1594,247607957051727731906119254020),(1595,19607695129203419520865495694713159684),(1596,1153027619761332384),(1597,9408938480160462266546),(1598,564532698138107373520033136656),(1599,17614096578917603432241712414689796112),(1600,9003074084491283210404),(1601,73752924623181821686513749),(1602,6571748327399539154355085660913689),(1603,100063477383175),(1604,50583441154115),(1605,819754649997312054),(1606,53332488683599),(1607,815246101426765852),(1608,125906229436444),(1609,31435318297265438485454873),(1610,1008905833205727260),(1611,109957136154649),(1612,31435318265738591692202009),(1613,3579064697305511960584),(1614,4686022498755132506159),(1615,414381199403425860),(1616,396343706921345032),(1617,752698978318211617057430175752),(1618,1819489437118480400),(1621,3837377679278167367685),(1622,1031425481885761709),(1624,1071983718397567139),(1625,2109588495269298967992738181750792),(1626,58337054090504974547550261),(1627,2048768509300306193827614299308036),(1628,99516675235919),(1629,609122116668419397081599647780),(1630,1153061708850094302),(1631,50583642505301),(1632,292185285143112391168226803750),(1633,382846103252623385),(1635,33551602663466231138893873),(1636,499956736397221924),(1637,4501537032622934736915),(1638,99516675235924),(1639,71333449467818695030186139),(1640,436899747295649815),(1641,48384216432659),(1642,8707732492637753811089),(1643,127008962420909),(1644,1035927430969999388),(1645,633902075020948267349203140680),(1646,53332018872345),(1647,53332220239957),(1648,6715430083433071034396),(1649,1044961019779457187),(1650,32644834507276465109377092),(1652,1076460377775333538),(1653,572024230268117079),(1654,572024229194113079),(1655,69825297129527),(1656,3837386668332997222408),(1657,14499438109751106387972),(1658,1764762774112797123438590556241924),(1659,572022031244574771),(1660,396339309344661509),(1661,8560302678878136598664),(1662,819743653069250706),(1663,12064648055249806393410),(1664,38387305919409498479984711),(1665,135252279746710),(1666,1098979476296278185),(1667,16778502291),(1668,16778633379),(1669,55528894382085),(1670,8707854107422362206348),(1671,212947450041573385342862540804),(1672,9076838541686392299686),(1673,35667370430758769427931209),(1674,604186074354943536046485864613),(1675,205521622862499596563317391364),(1676,3246847655897093898265),(1677,3579091736497542848537),(1678,572022031244836955),(1679,33249297426088779860983830),(1680,999917878962077719),(1681,2576170576490284032236265043787782),(1682,4353854988144777797702),(1683,1004356049123803168),(1684,74356907868128918665347224),(1685,486445941139406916),(1687,6161744005855139651654),(1688,436900846807261209),(1689,1044936279962468485),(1690,21103644591356310488466182758950109190),(1692,119687567288492211101597762),(1693,17614096561584326929975633642000613382),(1694,973056536625205464232729034756),(1695,148379895306585960579731324446134734209028),(1696,4353827965996116631574),(1697,1582191373794627758048966672064521),(1698,436900846605959193),(1699,436900846606229529),(1700,2555846082063747991168796903096350),(1701,88516591820808),(1702,436900846807162889),(1703,140754603163879),(1704,88516591820822),(1705,13423386765),(1706,1040457421427155113),(1707,69823915659915026832359586),(1708,7600927848764735201414),(1709,923333042709495965),(1710,8560158544446459527332),(1711,129208120172745),(1712,982954919004746136508650536964),(1713,4353900032388126613551),(1714,980477830959744093445263982598),(1715,572022030170857527),(1716,207996898847158477818741964804),(1717,3984965149813753159748),(1718,140200686059696),(1719,59379802636373),(1720,42373889006630359676255567456345555030),(1722,1112484776747786402),(1723,74357461333478982599090322),(1724,1026919682362613907),(1725,896316943174353028),(1726,47834460299289),(1727,125358017388681),(1728,7969822190145161576581),(1729,9076838516946373992598),(1730,70125113957525223174865041),(1731,70125113957525223174865049),(1732,74356538793621011007955088),(1734,1098978926540464297),(1735,7951019038277249810684646955024390),(1736,1153061709118619823),(1738,62266800982124954521936006),(1739,130307430326404),(1741,1747441190741540880),(1742,8412530538213410635804),(1743,7084364964908001017920),(1744,572024229798092847),(1745,436897547735506969),(1746,1107986675685277831),(1747,7785341243557791547526),(1748,7896030720696392024215),(1749,619044377583625478490983645330),(1750,1026920231715242012),(1751,69826908110942),(1752,105563317248024),(1753,105565197107224),(1754,4685909892270431715390),(1755,2150185509078721673959301611405318),(1756,3579091737048036671505),(1757,999917328065290387),(1758,77378853383190530011406470),(1759,9076798002144061472947),(1760,1107986675685253289),(1761,532376483361649747334257574022),(1762,70125077104573321095487640),(1764,135252279746726),(1765,70125113998062017867710609),(1766,1040457421293019305),(1767,1112518865903722660),(1768,340318592603072409200148006774656132587653),(1769,1144042962843959422),(1770,9371846778646071795783),(1771,436896996301971481),(1772,1126029111405682842),(1773,1035923583283822759),(1774,8560302670631463493768),(1775,1148555360443310255),(1776,53332153114649),(1777,6510272597),(1778,572024230268092503),(1779,3837359656632313913361),(1781,130857454854279),(1782,127005204226211),(1783,4685936917165052977193),(1784,9076667379610442473622),(1785,119988322805682997972582406),(1786,3246955742287815188502),(1787,9371972910221762240575),(1788,1744480360882367976155257424183302),(1789,137453651771549),(1790,14698299549),(1791,792729753295814796),(1792,121508987576373),(1793,9003069581441411858596),(1794,1153061708850028766),(1795,13540261456164526620678),(1796,3579064689608527888401),(1797,572024230804963375),(1798,8707655931444088512645),(1799,53332220223556),(1800,106115087179830),(1801,486445941139349577),(1802,59380406591561),(1803,15771918490),(1804,1148553157863170223),(1805,1153052362061488304),(1806,140204242903215),(1807,6715430083433809231900),(1808,819754648856666166),(1809,116004651466837),(1810,531454995149824019),(1811,6641512467009475428400),(1812,69825498636350),(1813,123158187999285),(1814,125357211287605),(1815,53199119402182096639008866),(1816,126456722931765),(1817,126456723570790),(1818,274854729019128883985483579438),(1819,54429986775078),(1820,125355600715860),(1821,121508920295477),(1822,7248552021),(1823,1026919682362122292)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2479892,get4 s2479892 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2479892 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x370a482c0231ab1 0x8c6c449178046 0x24de0118d709257 0x29da1a5c0230695) (w 0x8c6ca49478046 0x199e01186669297 0x23424a7c02313f1 0x8c5a448d18046)) (q (w 0x1e5e011879692a7 0x266a011c0231b79 0x15b24abc21b0b7e 0x224228ec5910a3a) (w 0x1a0c306495b948a 0x266e0f282529313 0x13524d1c22f13fd 0x1bbc58b49f987f6))) (q (q (w 0x28ae00b87e893f7 0x1adc1bd8cdd120d 0x1242114a399c56 0x29363a587429483) (w 0x243c484868318e1 0x1bc451c89fb06f6 0xdec4834a398de6 0x1a0c319868c94a7)) (q (w 0x2592533c74d07ee 0x344034a6d8dde 0x283253bc015002e 0x23d4506c74d0d06) (w 0x28345384a8392e2 0x2b962458588953f 0x3844589ca0d1471 0x2c8e53686f51472)))) (q (q (q (w 0xc544d28ba91209 0x23e4463874d1bbe 0x28e437786ed1646 0x2c8e53686f50de2) (w 0x1bd41bf8b1310ed 0x2232589cb2314da 0x2c8c5898b4986fe 0x189c49f4b138de2)) (q (w 0x1c7c5894b238c56 0x33744b94a6d94da 0x3372589c6ef0d6e 0x1bd43788a830d6e) (w 0x29b4589871f1626 0x5c00c4a6d9472 0x2022541c015001a 0x2c4e0068015002e))) (q (q (w 0x23225c1c2f10d45 0x16a42b78dd314e6 0x1bbc379896d158a 0x23245c183ae971b) (w 0x1d4456281cb109a 0x223c3778a6d1472 0x2e325c1c6ef06fe 0x1bcc4b6850b1462)) (q (w 0xb545754a318dde 0x2a4c07b83af069a 0x250c02b862b0dda 0xdfc44781cb1462) (w 0x1b7c3a8896502d2 0xe543778ac51706 0x28f2518ca6d1472 0x2fc426f4b838e9e))))) (q (q (q (q (w 0x28f454f896a971b 0x28c437986f10e9e 0x28c438f8a3914da 0x2a7e34189749463) (w 0x1bc4455871f1419 0x22b451c86f5112a 0x35ea518c6ef1462 0xd546e44ba38632)) (q (w 0x28c4537824d0dda 0xd32537cac513f6 0x5245414ba5862a 0x18443ea8ba2975f) (w 0x21da3eac6e3049a 0x1bcc4b54bb19c22 0x1146e44bc18de2 0x3c003880697e3))) (q (q (w 0x31461bd89089893 0x325a638c6f11c61 0x2e9c3a14c978a02 0x36a25d3c24d06aa) (w 0x2e9c4ff83450aee 0x1fda653c24d06aa 0x2d3c48b876d05ee 0x1bb46538a7085ef)) (q (w 0xbac4c34ca78e9e 0x2e9c1bf88b110ee 0x1bb4653874f0ae6 0x29bc37a8a310246) (w 0xbda4c3ca3914da 0x1d0c11f86df1892 0x2f0447c857306aa 0x1bd4537874f130e)))) (q (q (q (w 0x28c45368a390de2 0x37441c42f78dda 0x28c63228cc6930f 0x166635485990d55) (w 0x28e61ac824d1a65 0x2892536c0670151 0x36944184a25848a 0x29be12786109063)) (q (w 0x31635380c50d51 0x1ffa49bc00d126d 0x2e9e0068015002e 0x1cfa624c01510b9) (w 0x340a2bcc71d0af2 0x6ec0544ca78226 0x1c7c6834ca9839a 0x276e38d89da995f))) (q (q (w 0x287a1a5c24d0695 0x2e8c1a44cc5821e 0xd641268a391a22 0x27ec1ab8d029473) (w 0x25b456281130dda 0x1bbc17b886f0de6 0x2b1602a840c93f7 0x20e2673c2f71b61)) (q (w 0x177c4688caf01c6 0x339c4fd837b0b8a 0x153c2a88b1291a3 0x1c6c38e801699cf) (w 0x3400b8c489a23 0x34b601985e69893 0x2414450813510c9 0x2a1c5968ba9028a)))))) (q (q (q (q (q (w 0x213c429871f062a 0xbdc42b839506fe 0x23444fd86f50dde 0x23040e188349a67) (w 0x27ea69bc37f110e 0x37c436f88d1141a 0x1bcc3768d370226 0x2344699835716e2)) (q (w 0x1bd41bf8bb093f7 0x31c4468c9fb11a2 0x28361ab8ca693f7 0xbdc43686ed13f6) (w 0x2f0437886f511f2 0x171c53742f791a2 0x1c2c128834c91a3 0x374071881093f7))) (q (q (w 0x374071880894df 0x382c3e887349783 0x329e1bd882698e3 0x22ba699c19b0b15) (w 0x35663cb8d3786f6 0x2f726b8c70b1b05 0xdec46c4d7383fe 0x360e0fc875a9af7)) (q (w 0x1c641f9844f19fd 0x36d42e985890e2e 0x20ea67fc561146a 0x362601d803f167e) (w 0x362e1dc8db51241 0x2f8a6c9c0071011 0x15846924be388ea 0x36660d18db89b2b)))) (q (q (q (w 0x1cda6d2c0e3104d 0xdf44384da98e22 0x370e1be88889b7b 0x20126e3c37d111d) (w 0x158452b4de986fa 0x37c07388389c23 0x2aae1868aaa9c57 0xd341b882cd04a9)) (q (w 0xd340f683709c83 0x29b60208a6c9c87 0x11442c782d917e9 0x30ac6914e45873e) (w 0x1f42723c19b035a 0x114472282d707de 0x19e47238475073e 0x28d435987170e32))) (q (q (w 0x11d41dc84a50ac2 0xec01f84d29c8f 0x236c1bc88869c93 0x22341f7887e9c97) (w 0x393e7218e409c9b 0x1b1a728ce111181 0x2982729cceb0be2 0x15842664e558a8a)) (q (w 0x395e1dc83bb1242 0x2cac72cc3990b15 0x39761bf88849cb7 0x16243c580b7171d) (w 0x376a72fce0b0b16 0xdc41a28ddb859a 0x1e9c15a4e61862a 0x396a732c66b1cc7))))) (q (q (q (q (w 0xd4c5554e678a86 0x39a607288869557 0x2aaa735c37d110d 0x3944424aab8e1a) (w 0x2f92737c37d1cdb 0x3944444e718cea 0x30a472f4e7386fa 0x19d45ec4c298b16)) (q (w 0x21d272fc7371b42 0x39de1be8e7586f6 0x236273cc37b11b5 0x38c4c34e7b94a6) (w 0x2fa65f48878930f 0x133436089a30bf1 0x37c07388089347 0x12940728be89cfb))) (q (q (w 0x37400c4be9920e 0x39c00c4e7f81c6 0x15847334e8181be 0x3a0e07387f89ccf) (w 0x3a1647180e51b8d 0x2e8e3728ba31579 0x164261fc55f187d 0xc547274e878906)) (q (w 0x3a262ac8bca9c9f 0x3746accd59104d 0xdec73b835301c6 0x1e5c2ef4e7786a6) (w 0x3a2e07180dd1072 0x3a364668b3b9676 0x163a73bc3531cee 0x15842674e8f8172)))) (q (q (q (w 0x3a4e6f188da9d23 0x2212737ce6f11b1 0xc541d24e9586fa 0x3947338e6a9d2f) (w 0xdec4be8e6f1d26 0x3a5a4bece771d2e 0x395443c4e6f9cee 0x39de46689071d16)) (q (w 0x242473b84ed17d1 0x230a4bec97d1cde 0x2fa64448e7f0f2e 0x39cc46e4e6f86f2) (w 0x39ce4858e6f9cde 0x2ac351497d92fa 0x3741bd8d589cef 0x35661be8e7501c6))) (q (q (w 0x12da73fc37d1119 0x353413445318a62 0x37c07383c09d27 0x3a6624e84289d2f) (w 0x2872014c0291345 0x93438586311aee 0x187c1f780289347 0x87c374832c8053)) (q (w 0xefa50ec30d06b2 0x274c51283e1008a 0x37c21389f306b2 0x2b5e3858ad6944b) (w 0x2444742897d162d 0x150c2e9497d92fa 0x106c1fd4d77879a 0x1de416c8c468837))))))) (q (q (q (q (q (q (w 0x1dfc3c18cf31d37 0x19e41dc8565020e 0xc2452a803b08f2 0x16144c18e370bf2) (w 0x266474ec2391342 0x3a7e475889d070e 0x3a8631083871d39 0x3a7c28788f3114a)) (q (w 0x391c4784e9f8246 0x39246da8a551342 0x1cbc2fb4db58ac2 0xf3445c472f8d8e) (w 0xf542ed4e47918a 0x321c23c8bc89d47 0x33b452a86b30e2e 0x1f1c2a087d69793))) (q (q (w 0xfcc38b871919fe 0x362c6ca8a3508ea 0x8bc3074541898e 0x8d433d4cff8ce6) (w 0x295435987170672 0x3a3a6c5c561146a 0x3a6c3ac4e8f816a 0x19e4083877f0f06)) (q (w 0x260c183830902fa 0x8e44d08def0b0a 0x38dc4f64e9b870e 0x8e43108def0b0a) (w 0x182c0f28ce893db 0xdec4654ce98c22 0x3a9611383e69bdf 0x131c0918e9d1c65)))) (q (q (q (w 0x26644be8def0a26 0x3a7e74f896a9bdf 0x258a753cdb50a81 0x143c74f8ea71b6a) (w 0x13844be8def07fe 0x11347528a229b6b 0x237c3e7862d1596 0x2abc32d855f0c8a)) (q (w 0x150c52e8b2b0e6e 0x235469b88d30e22 0x37be6da837b119e 0xf243168ac90811) (w 0x19cc32287cf090a 0x297459587370abe 0x233c46a88d30e22 0x1b34375837b0b96))) (q (q (w 0x36d428987091bde 0x18ac4d743c989c2 0x39e21e4ce7b0792 0x13841ff85ed0a82) (w 0x6b45e445418a1e 0x28144c08e45046a 0x158467687170e32 0x236448e894512ba)) (q (w 0xffc287854111e2 0x25f46da85ed0792 0x2c645c743c989c2 0x2f945ca859107da) (w 0x1cdc66886450ce6 0x1c442a18a5d1656 0x24043158d73121a 0x23f448181530a26))))) (q (q (q (q (w 0x243c48d89071046 0x281411a822f16d6 0x1ff46c5454189c2 0x24246ca83f30f92) (w 0x2dac2a083ff0a1e 0xf2447288cd120e 0x394270897d0246 0xdec07288ca8793)) (q (w 0x25f41e483870a83 0x260607288cc8793 0xf261e489af9d16 0x225c1bd80e51125) (w 0x39446e43c98792 0xf261e4890b06f6 0x281601d803d066d 0x75e187822503ad))) (q (q (w 0x39fc564ccd71115 0x21fc3158e9d155e 0x399c73588730a1e 0x21d444283870a86) (w 0xdf4270812310ee 0x2e561e4897d0b8a 0x36f20cdc19b0bb9 0x37ca2eec3c9172a)) (q (w 0x2bc45cac4bf0952 0x75e37481d69793 0x24042878a611211 0x23340eb890d1566) (w 0x241c2a2837f1166 0x75e1e485dd10f2 0x75c48583c91b85 0xf2636c8dbe83af)))) (q (q (q (w 0x17764be854110ed 0x1cdc2ad86730149 0xcec11786bf14aa 0x41a052c709066e) (w 0xb641cf4be58efe 0x8a44034d738322 0x3dc0524d8b842a 0x3a8a052c3f716fa)) (q (w 0xd42134db58402 0xfb42fc4dbd93e6 0x37be07b84d71b7f 0x2b22722c0e51ab1) (w 0x2234052887f155e 0x39ac750855b10e6 0x39d42a18e291656 0xe1c7228871110a))) (q (q (w 0xdf40eb81230bba 0x28a61088a288bbb 0xce2564c0b905b5 0x38a615c82bd19ee) (w 0x17744d7c9af10f1 0x39ae11c87d89c8b 0x65425e82351a75 0x1c5c38c83390346)) (q (w 0x29542c585890d7a 0x37ba69dc5450e72 0x8e431085851c6e 0x1ba41128af29bdf) (w 0x243273ac4f90b7e 0x23344598e75155e 0x243c052890106fe 0x156c2b089091bde)))))) (q (q (q (q (q (w 0x208c47e89031a76 0x15144be84f911ca 0x129c3e74d3b920e 0x36bc61484530c8a) (w 0x16242e5871114ba 0x208c47e85451206 0x122a614c90709f2 0x19ea6f7c5d307a6)) (q (w 0x1c4452e8daf0cba 0x2acc6f783f117c2 0x1f34614890d0c4e 0x1dcc3b388010fb6) (w 0x162c2c481a3012a 0x13e441189030246 0xe341c789070a8a 0x2f864be88e51a76))) (q (q (w 0x50c2c880ad02b1 0x1e243b184a90346 0x2b62a28bc9097e 0x17ec4da83ed1a41) (w 0x22ca0a1c2390c42 0xa2c05441a39cea 0x2ac5be81111516 0x197c45989cf1202)) (q (w 0x243452e865d1566 0x243c384868b0346 0x2b4466830f0286 0x158439987311212) (w 0xe345f0855b0abe 0x39140a98d3b071e 0x225c412890709f2 0x240c47e882311ca)))) (q (q (q (w 0x2b60eb897d0bba 0xc740a38dd90029 0x75e18e85c88347 0x41a2e4c2111009) (w 0x17aa2eec4a50952 0x121c3b3473187c2 0x121e33d87d11006 0x14923c4c7111821)) (q (w 0x2cdc48d45258956 0x188c1f78cc09007 0x27b474d4b3789d6 0x39ca5e4c3870c42) (w 0xb7c6ff40ad815a 0x2f8610c827c85bf 0x304623c84770d65 0x1cdc3c182c30ef1))) (q (q (w 0x304425f86bd0bba 0xd7c10f832c9853 0x34864fb8e2a9983 0x27dc06f80e71021) (w 0x2e42c84d3b86be 0x2b220d6c1ad073e 0x2b261cf8591057a 0xcea699c5651a65)) (q (w 0x6b469983391852 0x186456d4c29870e 0x3743cb8da495b7 0x279c15a4def90ea) (w 0x20e46ffc07d0432 0x177c32d879701ba 0x2604388887914ba 0x1ba4559890c9303))))) (q (q (q (q (w 0xdfc46689e31a42 0x18fc51088b29a43 0x2334690890100d6 0x21da4f1c37f13c6) (w 0x23942a0c54106fa 0x150c3628c289a43 0xe1c0918a0515fa 0x21e2614c4f91a42)) (q (w 0x1b2c68449819302 0x30a44f189809a43 0x2362056c0ad12fa 0xdf4442837b01ca) (w 0x2b6056890712fb 0x39ca4c0c1870afd 0x1543ae40ad815a 0x30a606f8e8293c7))) (q (q (w 0x3a12722c35f13ee 0x2b60568911162e 0x219265dc3971975 0x1ce2739c50716a6) (w 0x396638c855f1cb2 0x39d638c855f0e71 0x172564cac90e6d 0x30523b5c7590ed6)) (q (w 0x7fc028805703ee 0x5246244e7b803a 0x1a8c17a877c9cff 0x3a166a6812a9d07) (w 0x122c02e876f0fc1 0x4b40598c37080e 0x17627d84c50b22 0x2b923b7c2c10bed)))) (q (q (q (w 0x2b963b38bd90fc2 0x29a61bc2731215 0x29e27d8c09179e 0x36bc28c83fb161d) (w 0x28ec322862d0c72 0x115c48687cf0bd6 0x242425183c70baa 0x37846048cdd098a)) (q (w 0x23f44818a5d0cb6 0x241c27d85430e22 0x30dc0fa890b10b2 0x2c3e056837b120e) (w 0x17261bc2cf0d1d 0x30ea74dc12d003e 0x18e43554e9d89f6 0x33606686c69d3f))) (q (q (w 0x1312750ccf318ed 0x1fd2751c12d003e 0x22443cb80e101d2 0xed2753c8711d4b) (w 0x3aa643d80e101d2 0x1cdc7138e5f1461 0x28c62c88453035a 0x32ec30b87a70d61)) (q (w 0x232c18a870d170a 0x224c1b48a31070e 0x1c44467881b103a 0x120c72c8e5b0cb6) (w 0x28c642a81ab0b22 0x237a564cd331591 0x18fc31d88d3155e 0x120c51882ef0d62)))))))) (q (q (q (q (q (q (q (w 0x196c6f185911cf2 0x1c442a18a5d1a6e 0x28c642a84fb0356 0x214c65dc7971889) (w 0x39661be8d33909e 0x297432d8e870d59 0x114c2c84e5b8a86 0x1cdc3398e5a9cbf)) (q (w 0xb540d584fb0e22 0x1d4c5188e5901ea 0x122a72dc0ad161e 0x1e043f081091bea) (w 0xe2c1c38bf90ece 0x16442298bd70712 0x29746098de3179e 0x150c38881ab09f6))) (q (q (w 0x37d632f872a8fc3 0x1f8273cc65d0e55 0x3a9a3f0c1ab1d3a 0x9aa743c7e106fa) (w 0x3962755c0570c56 0x1d4c5188e5b1d0e 0x2b2272dc0ad161e 0x150c564c73908ee)) (q (w 0x13ec0d58e9d0e22 0x2ad2743c25d1cb2 0xe1c5fc87810212 0x2fe627d8bcf0716) (w 0x2fe4756c0b30259 0x399c27d81ab0b22 0x150c38884fb1826 0x3a1c72c81ab1d3a)))) (q (q (q (w 0x2c3c3a98a311cb6 0x46426c4a31815a 0x89c7324bf98966 0x3a407083c49cb7) (w 0x2c72733c797133a 0x267435582af0516 0x367258ec2250cd6 0x367644588c50f2e)) (q (w 0xc468289f7191d 0x3a1e1be832d1d4e 0x28c26fcc03b1bf1 0x3962518c72d072a) (w 0x3abe1ca872d015a 0x3ac61a380f71569 0x34866708d211161 0x348262dcc5b024d))) (q (q (w 0xdf41b980d51d62 0x1b2c36486d1070e 0x3d2690c1f51376 0x34840968ac904c6) (w 0x3abc0d584fb1d3a 0x34862a187111462 0x22c443b87971c3d 0x3ac675383511c3f)) (q (w 0x3abc1be83870fc2 0x114c5ec47e19a42 0x32242c8864505ae 0x2c5439b80f5035a) (w 0x1c440d584fb0e72 0x2b240d58e9d0a86 0x13ec74e87e101eb 0x150c3888eaf0356))))) (q (q (q (q (w 0x356c6fe8bcc835b 0x209a3f0c31514e6 0x2e1408c87a71c1a 0x232c18a870d068e) (w 0x1e5c32d881d070e 0x21d46f188db01ea 0x7d458a837d1a6e 0x206c2a187111462)) (q (w 0x6b442a84fb0356 0xe5439680ad161e 0x34dc3f088749593 0xe1c465836906fa) (w 0x2c3c0d68a3103ea 0x2b241ca872d015a 0x206c0d584fb01ea 0x1c442a181ad10aa))) (q (q (w 0x1cb41ca8b0f015a 0x6b61cc812681eb 0xcda3f0c7971929 0x854523451f8a3e) (w 0x370c1be87e09463 0x1cb407a8b0f11ba 0x1f8607a88c3072a 0x3252523c1a70ee9)) (q (w 0xaf416d4ac9847e 0x7b42228150961f 0xd141b98371021e 0x1b2c07280e7068e) (w 0x2dc4186832d0d92 0x8443fa4d2181be 0x1fc26e1c8910446 0x383610b820d043a)))) (q (q (q (w 0xcc67d4dc39b86 0x1c845ad4e9d804a 0x3b25adc2fb0892 0x13942384eaf81a6) (w 0xef42fa44e5894a 0x1cf40ee4eb38772 0xfbc2b385690cbe 0x21ec44383cd157e)) (q (w 0x18fc4f041dd9116 0xf0a75ac3fd13c3 0x2fc450980e701be 0x14343868113157a) (w 0x2fc45098e9697e3 0x2232509c70d0226 0x120c2114bf181ca 0x22604481b09d2f))) (q (q (w 0xf9a0d8c0dd1b49 0x91413d4da58926 0xb9c6c280a89d6f 0x92413d4d858c7e) (w 0x3ae631f82e71b0a 0x336275dc3990255 0x3afe4468ebd8f2e 0x68e0d187210029)) (q (w 0x17da760c54f0aa2 0x9a2761c4bf0d82 0x1a7c0b64ec580ae 0x175a764c28b1d8f) (w 0x37ba765c3b7077a 0x3af44634def86fa 0x3846c94ebd911a 0x221c4608e6719c6)))))) (q (q (q (q (q (w 0x11e423b8de49b27 0x345154de59292 0x65c5234a2b802a 0x2e740408bcc948f) (w 0x3b3632d86a69ccf 0xcb407385c910e5 0xdf472c80e501be 0x6245df45c9861a)) (q (w 0x37d2720c30d1c82 0x30040954df58a96 0x16d468c85d89803 0x37d4395853f198e) (w 0x3b3e69988549a33 0x3b4669080df1b85 0x1b24374823f1b59 0x316a769c3511a0a))) (q (q (w 0x9741a88e870d92 0x306463f4ed5861e 0x33cc19d4c7f983a 0x10c08d80a89daf) (w 0x130e36084c29db3 0x16a645c30d1915 0x1c2c468405b859a 0x276e38189da91a3)) (q (w 0x2e9276dc7071a05 0x1c142bc4edd8e0e 0x27ee18a89fa8af3 0x39ca518c6e91461) (w 0x1c345fc4e738b06 0x6c607281b097f3 0x255a48dc2f71235 0x1bf457349578c5a)))) (q (q (q (w 0x26e618a89b895cf 0x33025f1c03f17c5 0x1bf42724cc18dd2 0x3b7e3a683ac89cb) (w 0x19c258dc2f71635 0x143c57f46718c6e 0x1f5636c87d495ff 0x20c21a5c70b0695)) (q (w 0x1be46ca483186b2 0x187630e8e6a9b2b 0x348272dc0071cb5 0x18c451c4d2186a6) (w 0x32de1de8cb69473 0x284a721c3171c85 0x1bf459b4a1386a6 0x27b637c89ec966f))) (q (q (w 0x2bca243c479090d 0x1bec0524af389f2 0x374604c8dd0814b 0x39ea401c2f71005) (w 0x32345724e6b8072 0x28363868a0c95cb 0x2bfa73dc30f1959 0x1c1c4184aff8c6e)) (q (w 0x36562718d949063 0x28e230ec6ff0c39 0x18941b74a398e16 0x28960358a2486df) (w 0x37420a1c6ff0285 0x295419d4dd1887a 0xcea0bbc17902ee 0x5c60b8878b0d7e))))) (q (q (q (q (w 0x2eda0bcca6d0845 0x5c61a4d2d9a5a 0x36c2984ee1801a 0x1bec67b8ae88a63) (w 0x11fe0d3847e99ef 0x175a771c35115ad 0xdf47674ee58cbe 0xfc01e85f89d9f)) (q (w 0x1b243658e609dcf 0x1722774c5ed0b92 0x9747744eeb8dd2 0x24ec0358eb49dd3) (w 0x139c27e83a5114a 0x289275ac30d09c2 0x2896288863f1d3a 0x1392776c0e510e1))) (q (q (w 0x187c072888703ba 0xff46c48a251362 0x36846098eed1426 0x1bbc3f085ed1d6a) (w 0x3ba4388837d1dd6 0x186449f41dd9d9e 0x170c40249b18c3e 0x93c1088b309427)) (q (w 0x39c43988050b8e 0x2fc418680e501be 0x278a512ce5906fa 0xd41df49e3809e) (w 0x380e2e08e029663 0xcda72cc7971999 0x33de0808cf719fe 0x31a6249866d18d1)))) (q (q (q (w 0x3aea67fc4ab099d 0x2ba275ac34701ee 0x364c46d4d419a82 0x35060808d409b27) (w 0x3aee3b987db0919 0xe7c07f82d705b2 0x368416d4ee98256 0x3bae33485ea85b7)) (q (w 0x163a777c65306ed 0x346a6cdc4511b36 0xfc45764d1b8ac2 0x13be27789c895db) (w 0x21da768c3531da1 0x7745124ef181ca 0xe1c69981dd86a6 0x39b44324a25863e))) (q (q (w 0x28961be8a251a67 0xdf45128ef110ad 0x30846384a25870e 0x34da610cc130fae) (w 0x35646d94ef19bde 0x237a512c395144a 0x1ac5104d5986f6 0x77618f81dc9b67)) (q (w 0xe5405687e110c9 0x2fb2779c6ef0e5a 0x153c2a888b10eca 0x1d961c3837d10ee) (w 0x3bd6007800710b9 0x772767c37b1d9d 0x3b3c7788ecf065e 0x23c3e841dd86f6))))))) (q (q (q (q (q (q (w 0xee45ef4ef79842 0xe7a5e4c6ef1792 0x331c3e8878d0112 0x30442b385690ec2) (w 0x1e3629f8c9e8113 0x1bbc39b80891ded 0x32243948eca993f 0xf3452d878d193e)) (q (w 0x1cdc6fa8b2b09fa 0x234a64fc6ef0e22 0x2f0a663c87f01ca 0x153c2a880890c86) (w 0x71405282ab1182 0x156c2c18873118e 0x35cc3ba4ef78a22 0x1b1c29b8cf30556))) (q (q (w 0x16d433b872b1b6a 0x12942b480890cba 0x156c38887371bea 0xdec64f8cc71656) (w 0x189c6088a051792 0xaaa044c5830dde 0x221c0e285b719ce 0x37bc75e80a50112)) (q (w 0x2cac2ad8df51dee 0x331c28887110e6e 0x28145e4837b193e 0x160c37786271822) (w 0x1ca42e989208113 0xedc4968ecb014a 0x327c66385110112 0x160c1bd8b2b0ab6)))) (q (q (q (w 0x189c6088a051792 0x3bcc1be85410dde 0x1ca426240899d9e 0x13f41e68abf014b) (w 0x150675388928557 0x9f41af82ef115d 0x277c11781f504fe 0x37741f683c70bf2)) (q (w 0x144431f806b13c2 0x16cc1558541198e 0x21ca13fc6ef06f6 0x18fc1af80e51442) (w 0x331c2a08ef100d6 0x160c13f8c9f0557 0x1894155427f86f6 0x3bcc1be837b04fe))) (q (q (w 0x28940ee80891d9e 0x23841fb88da8113 0xdec07288de83bb 0x224435837d1116) (w 0x9fe31f86aa8113 0x18fc6d942ab8932 0x25f4432454186be 0xf7477540898112)) (q (w 0x27863cb880692fb 0x180a512cd150bc5 0x86c17782b51aa6 0x28dc69b863b0cd6) (w 0xc3c6608eec9793 0x8241e7840a9823 0x9a463687930be6 0xe7452387371d56))))) (q (q (q (q (w 0x15c5528da10732 0x32e43f487938e22 0x172c3cb80e101d2 0x335c75e8621063e) (w 0x291e377850117fa 0x291c440879310fd 0x3af4310831f0b96 0x1bbc2808bfd19ae)) (q (w 0x364c76c8e4e8f27 0xb8c1e386db13e2 0x373c30185e305ea 0x1e4c24c8639163a) (w 0x335c1128e7b06ce 0x1cb41ca81230cd6 0x1ba418f86ef0fc2 0x152c6b7479384ba))) (q (q (w 0x19d42e189cf1906 0x307460c87f11b42 0x3840748ebd189a 0x205c43986e91596) (w 0x1ce439b88bb116a 0x1e4c38886ef0a02 0xe6455248bb9922 0x198c6fe8bc2948f)) (q (w 0x291c45d8c9f8cd2 0x1e4c439830f1172 0x17ac1ee8bc29177 0x2f0a523c6391c06) (w 0x341c36d87210ab2 0x37f452382290fe2 0x21cc18786e91462 0x327c45d86390f26)))) (q (q (q (w 0xdf43c9830f10e6 0x13042518b9c8f27 0x1cac1e38bc30a6e 0x28c464185e70cd2) (w 0x38407487f10b86 0x87c6768e030ab6 0x21cc1a88e1f0c76 0x1ba474387111122)) (q (w 0x12646d248bb861e 0xbbc3018b1d083a 0x19ac1128ea70c76 0x1bbc3f0872d1176) (w 0x1e4e280879306fa 0xe644998c5b1195 0xb8c76348bb870e 0xc7445d42a5854a))) (q (q (w 0x126474f4a47828e 0x3aac1ce812c963b 0x19cc58e88d300ae 0x3b041528a470e6e) (w 0x7d41138827028e 0x9741b4866b0fc2 0x140438883950246 0x21d43cb881d0dde)) (q (w 0x291e3c98d3706f6 0x209c0d1831d1bf9 0x18e430183e107ba 0xc5475a4c5b8f2e) (w 0x9741b483871196 0x238264fc3950246 0x9a411785f30c1e 0x1cdc33986ab05aa)))))) (q (q (q (q (q (w 0x102c24183ed193e 0x180c6e783c7081e 0x15c315866b0dde 0x232c3698e82998f) (w 0x339e40e8387193e 0x1fbc2a58ad11849 0x313460e877918fe 0x1c4460987e10b06)) (q (w 0x19d4612c6ef0a02 0x339c595873718ff 0x331c31688e11b42 0x291c62d88d300ae) (w 0x1c441bd88751036 0x1e4c69b866b0a02 0x316c43a4a478dde 0x2f2451b821b06f6))) (q (q (w 0x1e4c69b837d148e 0x69c774856a8f27 0x1f743f5848d010e 0x2cac39b8a5b0fae) (w 0x21e37787111826 0x232c75d86d31ced 0xe1c1c58389193e 0x15c3c6840f010e)) (q (w 0x304c3f08583079a 0x38fc467881b103a 0xdec46f8df504ba 0x1bbc28087110f26) (w 0x2cac6d08c7e810f 0x69e37787110e6e 0x3b040b680d71ccd 0x5b42ce8e9c891b)))) (q (q (q (w 0x514246882700fa 0x1a9c17187a70d3e 0x207431985b70d56 0x23822cec4990f2e) (w 0x206c3f0859d034e 0x1cdc3398b2b0ab6 0x37f22cec6ef0e22 0x1fae5ce86e58dca)) (q (w 0x19b43958bcd0a6e 0x156c2ce865b0cca 0x167638886ef1656 0x1e9c41381150685) (w 0x19b454a83df05c6 0x37f45e6855118d2 0xe1c465831514e6 0xda437787e10b3a))) (q (q (w 0x20741ca812304ba 0xc411641158f2e 0x21c46981150687 0x9741bd88750f2e) (w 0x1232043cd370f26 0x209c14581470d3e 0x356c04080350562 0x37f45e6855118d2)) (q (w 0x156c465831514e6 0x1bbc39b8735070e 0x4563cb881d05de 0x31a4249827f07d1) (w 0x209c06b8b9d0346 0xd3213fc79705de 0x22ec465893304ea 0x156c2cc8b2b19da))))) (q (q (q (q (w 0x51c760827f01a6 0x19cc25d8827063a 0x1c4417786ef022a 0x2ddc46541158f2e) (w 0x1b945ce855b19da 0x19b43958bcd0a6e 0x1c4408a865b0cca 0x28dc1bd8d3710ea)) (q (w 0x1e4c37785010fc2 0x398a043c37d010e 0x456003807d0446 0x32dc3e98d830bb5) (w 0x1c213ac78d14b6 0x31c35585a7083e 0x58415888ff093e 0x156c12e87a702b6))) (q (q (w 0x1c4439b86731656 0x51408a81470dde 0x31a431983e880e3 0x1c413fc44b1bd6) (w 0x51c08a88070b6e 0x1e5c3f08149028a 0x1bbc38887370ce6 0x23fc3d382b080e3)) (q (w 0xf7e0b681c90372 0x182c5ee86330fd1 0xddc15786d303ea 0xd041b343778782) (w 0x1b4c1968615031e 0x18521a0c30f0d96 0x1a8c1b382531602 0x23fc14f869f0682)))) (q (q (q (w 0x1e5c1e283c10516 0x249c3d3448d80ee 0xf141ef848d06ee 0x3a412e8797061e) (w 0x1ffc40385b704fe 0x9fe07080e90f2e 0x3af41e080450c29 0x1b8436b84b50786)) (q (w 0x1c4074827f173a 0x156c3398bfd034e 0xe540918b2b0e6e 0x1e4c37785010fc2) (w 0x1c63888797010e 0x376c1df86330849 0x1fa41a68499008a 0x24cc1ba83c110fa))) (q (q (w 0x3843cb830f01d2 0x33d43948c5484ff 0x189c2808c2314c2 0x12a44cf842286ef) (w 0xddc4048df90a16 0xf043ff87e90932 0x38413f8145022a 0x4b455280f70092)) (q (w 0x1e4c3f08c4d024e 0x304c12e8797010e 0x1bbc2808cf90e22 0xe1c1c583890732) (w 0xd44743407180e2 0x1b2c75380e119c2 0x1e5c1878387177e 0xf340528e1284ff))))))))) (q (q (q (q (q (q (q (q (w 0xaac3f480a58c4a 0x3843fa87ff05de 0x3a413f87370ce6 0x1c443cb86ef0fc2) (w 0xa3c22588fe84ff 0x356c17782af0efa 0x51c08a8dc30fea 0x1c413f8149028a)) (q (w 0x1e5c04387930a02 0x994119880680e3 0x126421281f90c66 0x15c02887e91766) (w 0x1d944998c670092 0xe2c1c483970732 0x2f3c043830f0fc2 0x189c65583c10a6e))) (q (q (w 0x1bbc28087930ffe 0xf7e6648c2484ff 0x2cac39b82750baa 0x37d432e827f0847) (w 0x1ef43ff86271956 0x15443cb879307d6 0x2f3c64487e11d82 0x1c446098537162a)) (q (w 0x21c07486ef0a02 0x7d424f8ab684ff 0x1e9c15882b511fe 0xe5c3b28a730896) (w 0x1f8476085510a9e 0x37d432e84230dde 0x1ef43ff86271956 0x57c0b28145022a)))) (q (q (q (w 0x1c4458a8c1304fe 0x1e5c043830f0f26 0x2f3c64487e11d82 0x57e28086ef0a6e) (w 0xad20b2c07d0565 0x1e5c3fa82ef02d6 0x1bbc3f08ec11b86 0x21c038815f01d2)) (q (w 0x112c1518ec880e3 0x34620afcdfd06ea 0x1f8213fc39f034e 0x21c18786ef02be) (w 0x57e32d8b150a6e 0x16cc65b80d11841 0x304c36186c10b6a 0x1a7c24f899681a3))) (q (q (w 0x344717828b11fe 0x160c1c5839902c2 0x50437785010fc2 0x1ef41da8793174e) (w 0x1e9c0a38797001a 0x199433681490896 0xa2c6ba4423828a 0x18cc717860f0c16)) (q (w 0x384c40380d10fd2 0x19cc0b081a7183a 0x1e9c2118b2b0e6e 0xf043138cab078a) (w 0x2e9c22583b50f7a 0x5240a28147001a 0x14fc2a5815f0282 0x1f842c18711162a))))) (q (q (q (q (w 0x1e5c3c986ef0a02 0x97433686650cb6 0x1a470a87e88847 0x23fc34f849f018e) (w 0x370c0b082ad0516 0x2e9c2258c0f0f4e 0x5240a28147001a 0x1994336842302be)) (q (w 0x1f843cb80710cb6 0x1c637780870f26 0x2efa0afc7211bb1 0x57c211c8830e46) (w 0x30820afc087061e 0x19742538d35034e 0x14dc3958ad1097e 0x12360198c4d08de))) (q (q (w 0x1fc15a87a702de 0x21c2c180070446 0x124c28087111bea 0x37e22ccc6ef0fc2) (w 0xe241cc812706ee 0x189c65583870716 0x63a1bbc501189a 0x33ec35387a70b46)) (q (w 0xf3443f86330d56 0x156c3398275111a 0xddc5958737034e 0x119c03d806d01a6) (w 0x32ac12e87111bea 0x1f8424985010c4e 0x3b4064800f0dde 0x21ec407815f0b32)))) (q (q (q (w 0x48c44087931116 0x176c69f85d684eb 0x1cda1c4c78d196e 0x17541bb8b2b07be) (w 0x11bc29b872b0cba 0x32413a8389078e 0x57c249859901da 0x21ec44087e10246)) (q (w 0x32ac3888df5101e 0x14043c9888b0c4e 0x124c246415f8dde 0x1e9c0b7814d1106) (w 0xac15982b5051e 0x1f842c180070446 0x203c43d8881010e 0x1bbc28087111bea))) (q (q (w 0x9d60af87931116 0x57c13a80d501d9 0x10720afc0710246 0xb6a13ac87105de) (w 0xe7c096888d0162 0x63c35581910c6a 0x33b439b855b0ce6 0x1b2c7438eb1070e)) (q (w 0x220418786ef177e 0x21c41778711101e 0x1ec05480d302de 0x3b400784230926) (w 0x14043f0812304ea 0xa3c14582b50dde 0xbbc0438217055e 0x534441427590e2)))))) (q (q (q (q (q (w 0x1c03a807f0152 0x2a403d888280ff 0x3b4007814b029e 0xa2c147827500fe) (w 0x85c17782b5055e 0x21c091815f10e2 0x2efc043415f80e2 0x199433688830e46)) (q (w 0xddc06880cc84eb 0x37d43f085830716 0x14043138cab0e22 0x9fc39b40cd8dde) (w 0x12e40c88127019a 0x127c0128d6b018e 0xac156828b0152 0x220437787e10c4e))) (q (q (w 0x203c43d87931116 0x196c58a853f0e22 0x1e9c11181410a02 0x21c0a780ed000e) (w 0x220c13a814d0246 0x21da068c6650cda 0x9fe43883871daa 0x1cdc1cf8c1d161d)) (q (w 0x285c0c8827f1656 0xa2c05480ab093e 0x344438802b055a 0x3b400382230f4e) (w 0x220c13a814f029a 0x1c440af86650cda 0x48c0388881101e 0x1bbc04385010fc2)))) (q (q (q (w 0x19cc1a088c680e3 0x2cfc39b81a707da 0x63409388c10732 0xd9c1a680f71db2) (w 0x1b2c03c832d0152 0x5c17d81f10522 0x37f4499837506e6 0x1bbc28083950246)) (q (w 0x97440b8711061e 0x3843f88e170022 0x1302068c167010e 0x79c1ba415f9c8e) (w 0xa442a88ec684eb 0x446fe8375002e 0x9d4068827f9c2e 0x1bbc3f080e10fe2))) (q (q (w 0x21c0748087061e 0x142c362815e81a3 0x63c07b81210676 0xe1c676855b0b4e) (w 0x2a41968eb106a2 0xa44365849300f2 0x37f41ba8373002e 0x224418786ef0fc2)) (q (w 0x48670b80111b86 0x109446083ed1a81 0x1ca4709415f8a16 0x391c45c84c50c4a) (w 0x1245944275918a 0x57e28588c102be 0x59c0b581210fe1 0x1e4c280812301c2))))) (q (q (q (q (w 0x1c40688711010e 0x38413f87f081a3 0x21c18787e101a2 0x21c07480710dde) (w 0x4863908eee81a3 0x19dc19b81011841 0x9fe39b86790586 0x12a45e7853f0199)) (q (w 0x304c1cc8377024e 0x33637785010e22 0x230413f8be31a81 0x169c658850b1162) (w 0x307460c8673118e 0x2cac39b81a70ab6 0x205c2c18c4d019a 0x1c444628df5116a))) (q (q (w 0x1e4c13a849907fe 0x33637787e10a02 0x57a0d3c3511d71 0x19cc2d382ab1b2e) (w 0xe1c67687370ab6 0xb9c31f81a71162 0x4406688911b86 0x56c13a87f10932)) (q (w 0x1f8438880e902c6 0x21c3c986ef0a02 0x3440a381450282 0x1c6038887300e2) (w 0x1c2043c069018d 0x1c44609407186fa 0x104022827c819b 0x57e3a58a3c81a3)))) (q (q (q (w 0x230c460827f8e3e 0xa1c04e42ab9192 0xb6e2ad889a8567 0x12dc58381f10dcd) (w 0x37f4683874106e2 0x3a43fc43418e3e 0x2040b680d506ef 0x223c6e987970aa2)) (q (w 0x1c8439189731192 0x20ec4e7438b8e3e 0x57c40443df9242 0x1ba461a442381d2) (w 0x108a246c0e91b5a 0x32541c58d071a12 0x12de1c582ab1a12 0x390c25cc0e90fe1))) (q (q (w 0x166668388b10e0e 0x167607483291869 0x1c1c5978a0913a1 0x1b5e3a587408b47) (w 0x3b741a88ddb0d06 0x13445c46e19db6 0x169c3ad850b025a 0x2a405584950ec6)) (q (w 0x2f0c00881d90aa2 0x1d241678655160e 0x22d446087050ae6 0x3252372cc3b1186) (w 0x2f443728d090846 0x5041b8837d0a02 0xdcc0a28d071bfa 0x13a40934423861e))))))) (q (q (q (q (q (q (w 0xe0c1c284230202 0xc3c1b9815b0732 0x40427481ac8847 0x108c444815f110e) (w 0x6242cc41ad86fa 0xc3c1b982ab098e 0x2ea434f84b68557 0x167476d4423861e)) (q (w 0x1c1c21184c70312 0x34241458ce11752 0xdf403881230556 0x341c187837106e6) (w 0x230c6848c94896f 0x1b8225bc37d096e 0x2224383815f0312 0x48c0d684b710ee))) (q (q (w 0xc3c1b8837306fa 0x34246838376835b 0x1c40d688c9111e 0x56c1ba41ad86fa) (w 0x2324447869f0516 0x1c7c1c5884d12e6 0x6b61be8071035a 0x12e21bbc55b1a8d)) (q (w 0xc3c68383710522 0x2f4475187588717 0x76405480ab0eea 0x205c2a184fb0022) (w 0xe141c584b9116a 0x5040d683990706 0xc3c1b981451a0e 0x2c1c1bb8b2e8717)))) (q (q (q (w 0x390a1bbc30f06e2 0x1c1c1bbc377161a 0x13ec1cc838b1162 0xcac0f5438b835a) (w 0x12fc15a8e7b0946 0x1a741878161199e 0x1d243a186830d26 0xc3c1b8828f06e6)) (q (w 0x3a4530880883d7 0x156c0f587050657 0x150c27d83991a8a 0xe2c6848d07035a) (w 0x456336811483d7 0x2ea42ce8b0d1db5 0xad21c5c30f19c2 0x1d243a186930d3a))) (q (q (w 0x88c03f8d450ab6 0x34241b98399100a 0xdf4439828b051e 0xdcc06a830f06e2) (w 0x12de18781eb035a 0x164472680491d2d 0x174c1e384d10256 0x14541fe84a50202)) (q (w 0x1bb43828703110e 0xdf41cc8123096e 0x6b42a184fb0b06 0x1fc15a44b783d6) (w 0x354402407f8446 0x1d0c349869d00fe 0x1c1c6a2855b165e 0xa3c14584b710ee))))) (q (q (q (q (w 0xe640f588731a12 0xdc41b981ad06fa 0x4546e941ad861e 0x37f468381450ff2) (w 0x23244478d09051e 0x1c41b98371035a 0x1fe208ac37d061e 0x1e5c0d6c0e901c2)) (q (w 0x1c7c464888f03d7 0x456038837d022a 0x349225bc52f13a1 0x9fc4a444b98de6) (w 0x11d423b85010972 0x30ca13fc07112b2 0x9fc2ccc94d0356 0x21a08ac1150a02))) (q (q (w 0x34944a4408785ce 0x894157427f88ea 0x1b961a88ac88dc3 0x1d142d586870d3d) (w 0xf7a3b2c4930aa2 0x37f400643df9292 0x1d143b286d90d02 0x40452b855b0e86)) (q (w 0x20743a58a3d11b6 0x1e5c65788270e3e 0xdf443a88cb1a6e 0x27323b2c37b022a) (w 0x12ec15a8a3703ea 0x1a4c341869d11c2 0x34dc03e87430e92 0xf1c52088d28d3b)))) (q (q (q (w 0x4042e98b450256 0x236c28a83fd11c2 0x140409187050e06 0x16442ad84830d3a) (w 0x1d9446e85431a8a 0x1c7c3cb8caf104e 0xdec69b88751196 0x14041cb839906fa)) (q (w 0xa74063469d822a 0x1254019802508de 0x1a7c5e688270aa2 0x1e5c03b8d071bfa) (w 0xc5459686a314e6 0x34dc5b188750e3e 0x313a14ec81d06fa 0x131c6c4476582e6))) (q (q (w 0x11dc13f479389d2 0x19b46e8877c8fc3 0xbd4413883b892e 0x1e5c0a48147179a) (w 0xdcc43a8a730d46 0xc541be8d3716c6 0x1a7608a881d0d3a 0x341c54a8dd10031)) (q (w 0x1e5c17a89530cda 0x1e603c84971082 0x15f234ec37b0d39 0x1a7245dc18b0a5e) (w 0xe5408a8b110e3e 0x54770411580e2 0x1544630469d8896 0x317428b85a891ff)))))) (q (q (q (q (q (w 0x265e6e1832c9243 0x1e5c07480e11011 0x273638f8742933f 0x35022bdc57b0e85) (w 0x7e404e49d18e02 0x291e6c880a89483 0x238255bc3f3167d 0x27e2564c9750dd2)) (q (w 0x341446449f98a32 0x2c3e32d8d6e9603 0x1fae2b8854f0fd5 0x12ec22f815b142d) (w 0x51403e80a905da 0x209c145828f179a 0x341c1b88dfd06e6 0x273225dc797103a))) (q (q (w 0x443f849cd8ae6 0x16925d9c00f000e 0x156c13e873f0d32 0x167459a8041008a) (w 0x3841778e1f14e2 0x363410b8d05133e 0xc3c0a983410f2e 0x14c43734699939a)) (q (w 0x2eca090c6510242 0x1ab4173c2e705de 0x1a042bb85950242 0x15442a7869d197a) (w 0x273418783408243 0xbbc068859c8683 0x1e5c10b8d0501c2 0x1a6428b863f0682)))) (q (q (q (w 0xc3c09189cd0242 0x100c3b540d18e96 0x4a44f880ab003e 0x27445e880a90772) (w 0xdc40a081450522 0x1e4c3f881d91266 0x140408a80e901c2 0x4045d986ed061e)) (q (w 0x387c12e87051182 0x11fa090c1530e0e 0x4a460e89f1047a 0x2cd419b8b45024e) (w 0x267c75e8cb90202 0x54c28081150f2e 0x1c0c70f812104ba 0x34437687050e0e))) (q (q (w 0x7c46d540d182a6 0x30d40af83711bfa 0x2ecc18780e901c2 0x57e19782aa8243) (w 0x3a43f881e716f1 0x1c1c1b380e1065a 0xc3c1ca81230242 0x12fc3948a268243)) (q (w 0x32ac6268d1718ee 0x1bd442281f50c4e 0xd9c70f8e7b065a 0x48c02180451dba) (w 0xc3c2808115072a 0x4042c2423d9d4e 0x1c0c5898bed1d7a 0x10ec22387050e0e))))) (q (q (q (q (w 0x1f9411e8445186a 0x3a40708ea7076a 0x45406881210f2e 0x230a068c30f02a6) (w 0x7c41b8412199ba 0x1fc409084a30dce 0x7c618780e901c2 0x230445881011569)) (q (w 0x230c0f887050e0e 0x35142518aee83e3 0x6ac2a184bf0656 0x30d400c83c10086) (w 0x3a43cb850101c2 0xcaa11ec1f1061e 0x3a407080190a86 0x7c43cb823d0e0a))) (q (q (w 0x12545e640d181a2 0x1df450b8bb50ca6 0x7c610c807d05da 0xbfc37a8993031d) (w 0x12ec4658577028a 0x1a7c0f886a30152 0x209c03e821905be 0x63e3cb881d195e)) (q (w 0x2c7c3218c691799 0x30ac4c785370a7e 0x345c1848307097e 0x232c37a8c4d18ee) (w 0x235440d8501022a 0xa7400d8033119e 0x1fac3cb8caf104e 0x4543f5818f146e)))) (q (q (q (w 0x7c6068818f9a6e 0x8f62a18e9b0989 0x9740d5829d8a02 0x3440f882ab91ba) (w 0x122c02b8c9a85ff 0x12f43ee8775089e 0x164416b8d171d42 0x1bd47138c1f19f2)) (q (w 0x235440d81231196 0x14040d58543119e 0x20ec5e6432b822a 0x341c6fe87a7104e) (w 0x2d8c4dc8a730fce 0xda41958315165a 0x7c446e82ff146e 0x34469b881d0f2e))) (q (q (w 0x3612068c3950246 0xdc41b98291028a 0x1b442808bb304ea 0xca407487f101a2) (w 0x7c670680d10dd2 0x156c2b9889b1181 0x7c607081f084eb 0x24dc5828d850fd1)) (q (w 0xa3c14587970876 0xa446ad844a8523 0xdc46fe8145051e 0x36b40748217177e) (w 0xca4070879702a6 0x7c406886e90da2 0x47c263842283e3 0x3b6c5a789b90523)))))))) (q (q (q (q (q (q (w 0x48c07081f106a2 0x344368815300e2 0x1b2452641f18b06 0x57c06888b104ea) (w 0x57e2c180710246 0x264432686730dad 0x1b0c183853f0e52 0x31dc25f8c2b0d7e)) (q (w 0x2f446558c1f1a2e 0x32e475487bd0c4e 0x4540748ea71b3a 0x1ba436481530a02) (w 0x1bd43688371050a 0x54c5df814119c2 0x3b6a0a0c0e10f2e 0x1c409183290522))) (q (q (w 0x2cb44dc858302a6 0x7c40af80e10282 0x6ac11e414181a2 0xce4130823c82bf) (w 0x1bd409681210d8a 0x6ac08a8501073e 0x4860a088b11186 0x54c280815f1929)) (q (w 0x4840a0825d0f2e 0x6ac67c8d1682bf 0x32547538afd17ae 0x54c2808599022a) (w 0x57c3cb8e210f2e 0xe2a090c1410242 0x14040388351047e 0x57e683832f02a6)))) (q (q (q (w 0x230c0d5850106ed 0x1b940d5815e83e3 0x1e4541415f82a6 0xc9c73040798da2) (w 0x1d0c3498e830d06 0x1e2130c6c9165e 0x1a8c53989b91a8e 0x7c40af82610ab6)) (q (w 0x1c45d486c91bfa 0x3440a081210da2 0xaac090c18f00f3 0x396c413414180f2) (w 0xcac4dc877b1a0e 0x48446e8141146e 0x34dc40e86eb0f2e 0x31da03cc0d100f2))) (q (q (w 0x1e2068c115183e 0x14513407986f6 0x28f44434005860e 0x4863a588770202) (w 0x185c31d80051115 0x130413e8729003e 0x1b141848049097e 0xcdc19d8129045e)) (q (w 0x21ec28082ef0242 0x97443b86f5101e 0x45443a8873042e 0x2bdc28f400586fa) (w 0x48660f839f05ae 0x65c1ce875d067d 0x34418483070242 0x307c44586271956))))) (q (q (q (q (w 0x48c1b388711cf6 0x21ec2808115072a 0x34643b86f51102 0x145f7823d1111) (w 0x21d428080d104ba 0x168a002c37d10e6 0x1bc430c85b314ea 0xd1444680d9045e)) (q (w 0xd447718ed31db6 0x3902068c707061e 0x1d2c51e87410d06 0x3440918d090e0e) (w 0x4861be8873177e 0x393c03f80d91009 0x2cbc3a186830d26 0xe7c6a382d50ab6))) (q (q (w 0x3440908bef1112 0x2cb45398bbf1a12 0x21d443980050e0e 0x1e42e2811506fa) (w 0x323a002c71f072a 0x7ac464407981d2 0x1c46e38071000a 0x80c6b0407f800a)) (q (w 0xe5403f8b1081a3 0x2942002c071000a 0x381c33e40718632 0x187c2fc407f88f2) (w 0x3a6208ac6f307de 0x7a41a241218c72 0x1894558414183ca 0x2f8a0afc3cd09ee)))) (q (q (q (w 0x63e26784cd020a 0x18d40cbc7031311 0x7ae14a837083d3 0x7c6482828b06e9) (w 0x80e14788630561 0x8f636586d11495 0x134a130c7070689 0x333444242758ac2)) (q (w 0xa563898e788523 0x20e2155c7ad0701 0x226a16bc0e113ea 0xb146a142ff8ac2) (w 0x8e42c2861d067a 0x1d0c0c58372864f 0x188c7624329948e 0x2f8c02881288657))) (q (q (w 0x2ba411c823502fe 0x1294268889b067a 0x3a416b433f8202 0x1c6c38e8e8885af) (w 0x7d450843418db6 0x14c0d4812a86ef 0x4ae1178a0680a7 0xe2e412837b1039)) (q (w 0x4be09780d319f9 0xcf419c817b020d 0x1d64027840c820f 0x2c644e78775090a) (w 0x12cc08684da873b 0x18d43ea8ad6821b 0xbc23383ea873f 0x108e31e873087d7)))))) (q (q (q (q (q (w 0x4c609e813109b5 0x2c7434f82cf06e9 0x5a40a382a5026a 0x2a9442c42cf8cd6) (w 0x240409a8191038a 0x20e40a382cf054a 0x5a44128213044e 0x2a6a152c5c50bbe)) (q (w 0x59441c42cf8b7e 0x5963cb81a3116e 0x112e5d5872901f5 0x189c7458859120e) (w 0x139c25c446783fe 0x1256745885888ff 0xa9615286030bbd 0x19ac41c8b8702c9))) (q (q (w 0xc842ef81f50f2e 0x27bc26089090d8a 0xa941e383dd07c2 0x24342808e3b0c72) (w 0x59624a890708ce 0x5b40408dfd0345 0x3992152c31d028e 0x1f4113816d028a)) (q (w 0x20943cb82a51072 0x240455281910bbe 0x38ec24a890702ca 0x136a0b2c467121a) (w 0x18b428c80f707f6 0x1f141ec83ff1526 0x24244c785eb1476 0x196c1e384570946)))) (q (q (q (w 0x298442c81fd03ee 0x9cc6b784c515fa 0x1e5c5e78b75130e 0x208c47e89070a86) (w 0x5944858467121a 0x13e448342a58bbe 0x5960b2890b054a 0xcf416281030739)) (q (w 0x1b0c2dd85b91c6e 0x4542ae85fb0ac6 0x1bcc11c83ef166e 0xf341c442a58c56) (w 0x170c6cf439d9bea 0x1ba411280e115e6 0x164405c826a88cf 0x351224ac1a900a2))) (q (q (w 0x150c5728bd90332 0x1cdc15d84428977 0x175424a84bb1992 0x37d414a839d0712) (w 0x119c48686271956 0x1c440568859179e 0x240c47e89110dde 0x160c0b288cd1046)) (q (w 0x2b6483854309f2 0x16246048a611a91 0x66461c444389f2 0x1e843d287730fbe) (w 0x16440cc844288cf 0x30245fa444389f2 0xe242ea84950886 0x150c27c8627179e))))) (q (w 0x3845188d9e8887 0x2164221890d0c72 0x241c411890311fa 0x1cb40b288cd0cb6) (w 0x23340728901015a 0x44382ca 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,5704785945),(6,128657491853445),(10,128657491853459),(11,128657491853475),(12,1008895386771816544),(17,9445602261633785372806),(20,455617247167162834287646662729),(41,3579064707200713932817),(44,9740061028098951421956),(45,100067035119783),(46,29319845709392280750858244),(54,756688309946753156),(55,900803498022609028),(56,1108003718182658195),(60,815246101426970652),(63,38085258972452033805811718),(67,515043811100873989199422914694),(68,125352848924696),(74,14942214005766452543494),(78,3726467505962992566307),(82,55531243479113),(83,1182071540368334500109677942478795286432129030),(84,95668115996806),(86,628931574779595256424036827177),(98,1153052362330144913),(102,8523792463),(104,119989614136321549866778630),(119,12080873624),(122,8264713367052251471937),(125,486445941139087396),(131,688330328327437770552456183826),(132,10256777044239291965458),(134,9076770979995400216723),(138,463924643527991334),(142,819742003801809042),(143,963857191877664914),(144,8449581673792694001800),(149,91813382119477),(151,12215132311),(152,9076766473646994038937),(154,53199119357142800555049013),(160,1107986675685171363),(161,67103352950386161659338793),(175,454916894383218724),(177,14832353435),(178,864777444413317161),(180,121501739647029),(184,4686004453566807547935),(187,4686004453566807531547),(188,534852968530387177594783252633),(196,117658147291287),(199,19608181976366408559500213862661472272),(203,1148545463832297638),(205,123616244075262640916799494),(209,981896880563921043),(210,3579091737048842248221),(211,60755274759210546018631814),(214,1144013822027341950),(216,89070979194932),(217,1947304459941199242945950717706246),(235,9224480056518695936147),(238,7416487432919978786868),(244,1148544913740472486),(245,137454725513379),(248,7121222423708645408902),(257,71335294196267611172470918),(258,477897147441575265350059556917),(286,16443105453),(287,1107986675685204131),(288,10847144907794660253730),(289,2068969203979851894350259825983492),(297,819750800968704162),(298,1035923583082487970),(299,1035927981128999074),(300,1035927981531660455),(301,1035927981531652258),(303,486445941139087401),(304,1148519072331612326),(313,53332018634788),(314,38387748641263419956707350),(319,7895737939986670592079),(324,6494042138999314997388),(328,99516674637852),(329,137454725513391),(330,7181475932),(334,436895895783735321),(338,17115778057366090004492059910343041030),(339,477900472245684983484025339991),(341,216058330251292),(345,737844303674773939675023573027),(357,1076457628526428294),(359,9003074084491282948260),(363,8449473578054647521344),(365,1004350551364132889),(367,788225053888381068),(371,11879653534),(379,974901),(381,128654404575399),(383,4685909891720541560857),(385,14647012061241271173124),(386,55528894308371),(389,9261373532570748764310),(403,160630393045845194110829033518820856348681),(404,77380661420849017771917446),(405,3800358068347996520473),(411,34088551759894),(415,2393542236975084184354286167466009),(416,77078282364961828732665920),(417,1026919682362613922),(421,69822587350213336656715910),(439,486444290798067748),(442,1392794),(443,8560118005450527997989),(452,1159776239023060614091099775593485391796158468),(453,12886376583),(456,193137991266166129909121024006),(462,1360487031358295631337547246395140041548546052),(463,1040432681274704041),(466,968375087236792473),(473,1153027619828375712),(474,89070240825411),(479,887298196832829572),(480,109412279795844),(481,950348591616016516),(482,1022406185653944452),(484,999917878962077875),(485,55531847458889),(488,869295345208893593),(491,11953868503918762827780),(492,11953940561512800755716),(493,11953940565911115702276),(495,529870376669163829950157144080),(497,1044961021390069893),(498,125358017413317),(499,112163609419908),(500,125357748953220),(501,15302434957),(504,179226167279687),(505,179227241021511),(506,179227241136199),(508,14362935495),(509,15436677319),(510,15436792007),(524,74357129229057803381031049),(525,128108541304969),(526,1062946280693899397),(529,8707894637617837539461),(539,14942340130748496445506),(540,6789226075724600008856),(541,923326993851793540),(544,160626238498417080042890779954383341879300),(545,261365605535297799487612943246054186622980),(546,986377388634980484),(547,1058434982672908420),(549,3837377677626752401433),(552,436900846807654432),(563,415160606399193402090001597527828855914502),(565,1153027619761160345),(568,35667112131297494145056841),(573,4056937535863762914958918949142660),(574,118209782292633),(575,51682885673030),(576,1107986675685179542),(579,18445188629502782599727253331441336326),(581,1513254010118275088),(582,41543364789229216736900997466068647964),(586,257520848017082000808675057681),(592,1008921229187940496),(599,14647120165776485146642),(603,122606016749714),(604,423386749323616326),(609,54432000286788),(619,999917878962077846),(622,8301940162809621061767),(626,463922444504834121),(631,4685909894469454659609),(654,7099155351487940967603626408411166),(657,1270067323734286354),(658,4501428942933745917978),(670,4685909893919765954589),(672,905323042515001497),(682,15034196124),(684,1099004218328064201),(693,12913153249393756520478),(694,12913288357382577635358),(700,1153061708313092311),(701,9445881521099733950623),(702,1008928926708973726),(703,1144037465621479582),(704,1144036915530088606),(706,463904850170945558),(707,756693258285949060),(719,137454725513389),(720,31435797948646749693878342),(731,15772475565),(734,14647192232167689969698),(738,12886179893),(740,9002839870919158538264),(745,50583374045252),(750,10256772556582583205911),(751,12886310965),(754,8707903660212067082409),(757,1062977070777794724),(766,70124486732196270763475077),(767,128106528039079),(768,633895425966095133300089233584),(769,1044961020786090148),(770,1153052360249286801),(771,77378373718302819108585624),(775,1071984270166769830),(777,8781690628810659405990),(782,495452590638030889),(812,7563957798874498965637),(819,8449590665596907053196),(824,69823436044571310682349701),(829,1648378493627318318),(830,1648386740300103726),(831,463901001746030614),(836,1148547113166889158),(837,9076798002144061104275),(838,77380661366798129219289256),(839,1144045712696983726),(845,604186980938614244832480403494),(846,75566940623005555088785586),(849,9224196290704877682822),(857,69826371108926),(860,8486529193584326156325),(880,8707894626623191097514),(919,2576158204948905274243567503949862),(925,4706014259377751952948559950749830),(926,3837319124235667931153),(930,140754603065566),(931,869289847181017241),(938,14351864145614343290884),(939,14352044320389790793794),(940,14499438098204019703812),(941,14647012050793696116740),(942,1582191373794258791636246970105860),(943,14794586003383372529668),(944,14794766178158820032578),(945,14610172612439680614406),(946,48382739734553),(947,15089787958356128956422),(950,1013416030708703366),(951,35667370430758769427734575),(952,3219725),(953,14351918195407746891782),(954,14462598659850004201478),(955,36541956653704932515147708198584287634233619791890),(956,14794640053176776130566),(960,3252503),(962,3350807),(963,3219739),(964,69826907758642),(965,572024230804463647),(966,50033685340228),(967,3318049),(970,106114751643782),(971,11611168925),(972,3252519),(974,3219755),(979,97318390186118),(980,3187039),(982,3219773),(986,3350845),(989,140204243271902),(990,89070240825351),(992,3219781),(993,3252549),(996,3252551),(997,3285319),(999,32947139744651717431099458),(1000,33551602663466231138893870),(1001,14610298737421724516418),(1003,14499618272979467206722),(1004,4353927054535982620710),(1008,963835197349601359),(1009,3285357),(1010,89070240825423),(1012,900808995714924616),(1016,94568872820868),(1017,1148524018590261382),(1018,756693807639068712),(1019,1148524020201029792),(1020,1144003375592931454),(1023,1026909785281298532),(1025,4990007617582793217391283436707893),(1026,729668911339962396),(1027,1035916984536039526),(1028,963859390498111574),(1032,89070240825428),(1043,810737003167514676),(1045,126456052408487),(1048,9408663734191557648528),(1050,7121267466302190198918),(1052,864780198695960640),(1070,729666712316706840),(1073,7121240444705097097350),(1086,819744202422255670),(1089,1053962173263609884),(1101,423386199433338905),(1104,869292046472691846),(1117,123160269340827),(1118,119860459053203),(1128,1044962120432017571),(1131,584378428746742609997659922589),(1140,108312365498509),(1143,69822587350213885338714246),(1151,9445746397714998100125),(1154,869290396399935622),(1162,128657491853396),(1163,64986552030362043277246598),(1164,986377389238960260),(1165,34088551882774),(1167,8412471988114417819676),(1168,77379554490089514397335704),(1169,1035927981732987047),(1171,11409809565),(1173,9076626847213527654544),(1175,11602029752402043787644045980056605914803732529156),(1177,2023578),(1187,797232802361991302),(1189,7121271971552024567942),(1191,869292046204256390),(1193,7563944286425543966854),(1195,1099005318040756393),(1197,1026915284315185189),(1213,77380661420835825108852808),(1214,1044961021390299300),(1215,3468384250457521315862),(1216,1144037465621479585),(1217,4058752127206357917737),(1218,52594619603403980974112900),(1221,11544002613),(1222,117661167190105),(1223,15089733908562725355524),(1224,2150158270771006118228631549427716),(1226,1153027619627073705),(1227,9002839869819446247464),(1228,126457260343401),(1229,819750800968704165),(1230,1044961022799421613),(1232,463904850171019305),(1233,69823915515782244624121992),(1234,140750441783456),(1235,8781690607368437842089),(1236,7416460407477615337608),(1237,17114218650),(1238,436900846807285789),(1239,105563384447004),(1240,125357748199527),(1241,9445777926758532939921),(1242,4058752127205888016406),(1243,47832447057945),(1244,137451235696797),(1245,134152768102564),(1246,193140408490553001469529890820),(1247,48384216547357),(1248,5839167517),(1249,125906430894249),(1250,35667370430758769427669033),(1251,1004372544080232558),(1252,4685909894469522219040),(1253,9076870067985375895718),(1255,2150158270771006118235229424582662),(1256,3247018808627530489881),(1257,8449514108801221181593),(1258,833265447134036008),(1259,1049449226176331828),(1260,53332018757661),(1261,140754603040999),(1262,95668115996756),(1263,56631627382820),(1264,8486281482963390595174),(1265,1582208708279871308746537518120969),(1266,1026920232185536612),(1267,11879653440),(1268,7121258459103539544200),(1269,8523364146487569604777),(1270,4685936913316762279977),(1271,47834460618777),(1272,5839167556),(1273,70126110225834137407783044),(1274,125906430894243),(1275,1098979476296245411),(1276,609136020828176198778664583320),(1277,127005875363990),(1278,8560158545546373832840),(1279,101167352037526),(1280,869295345141883030),(1281,53199119402195294268555396),(1282,4161200135),(1283,34088551882790),(1284,1148553160883396786),(1285,574469467638996418572978274436),(1286,118210453495961),(1287,3691421732),(1289,8449631188646093684764),(1290,8560158544446727987336),(1292,101167351939222),(1293,8523368657784919367830),(1294,1031424932129874073),(1295,1148519072331612310),(1296,8560118012050081652872),(1297,9003074085041173471428),(1298,73753182904656193365049544),(1300,1062949029674328227),(1301,1053962173263970376),(1302,8560118009301034098824),(1303,1013430875927879833),(1304,1062977070777671843),(1305,137450900168863),(1306,572024229395619902),(1307,98967321321512),(1308,8523427186985137283222),(1309,1112518865702125732),(1311,999887088878067862),(1312,3726467505963193909283),(1313,17114218666),(1314,1026915276597567525),(1316,8523395679382683590806),(1319,9076798002144061079635),(1321,12885590069),(1322,69825297104947),(1323,51682885672982),(1324,139653010940059),(1325,499958389490360388),(1326,67077457846357),(1327,8302034753246813757600),(1328,6174728277),(1329,1744450650320982405170890815881220),(1330,59380540940324),(1331,9408879927316784357544),(1332,1153061707910537414),(1333,1099007517265797316),(1334,905319193217540233),(1335,89070979194964),(1336,14362787959),(1337,15772082349),(1339,1053968771273293926),(1340,1004400035360940166),(1341,1098984424098529433),(1342,1031430429687971993),(1343,9445602257235738886297),(1344,1153027618821578897),(1346,59380138180693),(1347,16778715290),(1348,3800358072196287201288),(1349,801734202630529170),(1350,64874877435911),(1351,1040457422434017446),(1352,73753035317191153861034117),(1353,40134926082070),(1354,8707786537483153735837),(1355,9445795929614049476777),(1356,455615133428830169469295992983),(1358,11073396786),(1359,1148549311920652388),(1360,1076430138118160446),(1361,396356902134743065),(1362,382846103252631577),(1363,108308070072405),(1364,3579051196402905620505),(1365,118209782390937),(1366,454914145805574217),(1367,454916894853079113),(1368,3837377679278167588900),(1369,454916894383218717),(1371,807172572689278726433300611094),(1372,797228950245154852),(1373,3579096243397449687062),(1374,7969961829224420925593),(1375,486445391383535689),(1376,414379550068875332),(1377,130300315967573),(1378,31435318297265438485454865),(1379,968375087236694163),(1380,1103508359388889140),(1381,1099008066954502308),(1382,9003042556543501631629),(1383,1031430429688086697),(1384,50583374045209),(1385,1107986675685277843),(1386,138001058816147),(1388,8707786535833684967581),(1389,531485236082286662),(1390,396364599655661593),(1391,436889298781052953),(1392,1153051260939010159),(1393,3579082729849251667993),(1394,1416241615949024695872086655212401595296907270),(1395,463926292795432998),(1397,752158315597078536),(1398,6612357716075587688611270137028643),(1400,414379549934395428),(1401,9003042556540749619285),(1402,55529028624425),(1403,1582191373794443236556237485244420),(1404,67626139844693),(1405,9445746397716005183689),(1406,53332220223570),(1407,8523364146487770816665),(1408,9372044968920748466302),(1409,454911946580967497),(1410,55531176370249),(1411,131403183644834),(1412,137450900267171),(1413,1130504673822130342),(1414,83019033739289),(1415,130298302627925),(1417,1053962173935091798),(1418,8523710556),(1419,139650862661685),(1420,31435650374687562276347921),(1421,30240126844950),(1423,15053020595190753755202),(1424,134705677983913),(1425,125357748199465),(1426,396347005456244744),(1427,70125113957525223174881433),(1428,396364599655604232),(1429,69826907979838),(1430,137451235827885),(1432,887299847174111366),(1433,46731391868936),(1436,1044961020786016365),(1437,105563384447029),(1438,292183169190877664491053064261),(1439,4353827965997123420182),(1440,553993337607725124),(1441,1031430429688012966),(1443,14832853170),(1444,126454307012661),(1445,977387233823948953),(1446,8560284664479895593158),(1448,1062975419295539364),(1449,123155503587413),(1450,74357129233564152391721113),(1451,3726656682439263952933),(1452,1157531217576067100),(1453,53803545423019710465933458),(1454,140754602934447),(1455,121510666272797),(1456,35666780062882019517325337),(1458,140750441807905),(1459,14698340511),(1460,9445881510651823202480),(1461,463904850171043881),(1462,292185285143130405016711774231),(1463,8781695141208057897161),(1464,12349530247),(1465,311984466314865308045613858822),(1467,14698340509),(1469,120408536825988),(1470,8523395679932774949014),(1471,54432000311381),(1472,109961364119641),(1473,1148555359034204353),(1474,968375087236792479),(1476,1044961020786090153),(1477,8191327264457341984921),(1478,609133602644441523643977244680),(1479,1582186419313723367543556622385158),(1480,29620711947609596695445539),(1481,123158724812885),(1482,8052344420216445943558727883071494),(1483,140203706269911),(1484,7969885235041178214486),(1485,9408902454662783312048),(1486,999920078253867165),(1487,16443130010),(1488,123708011552928),(1489,7969961814379738636420),(1490,135252212498582),(1491,1053967671761666148),(1493,414377898519330841),(1494,117657945448533),(1495,8634085144973324542048),(1496,106115086336028),(1499,73753035317191153793925252),(1500,414379549934559237),(1501,1582191373794258791633498526580740),(1502,1004356049392304160),(1503,16778698906),(1504,963859391236481110),(1505,128657491853484),(1506,999917878961684551),(1507,1098979476296278179),(1509,1053962173263904832),(1510,1053962173263806516),(1511,50583441154067),(1513,3837107435809445978117),(1514,14623090145007869045209964046367006724),(1515,436897545118228497),(1516,2576128492272046993798200480104454),(1517,3837377679278167629860),(1519,463926291654434857),(1520,70124191570778093303955589),(1521,3763460089245669244944),(1522,14462634679850527547410),(1523,463926292661215268),(1524,123155570753564),(1525,436895898602283033),(1526,1053962173263822902),(1528,1035927430366019612),(1529,40877493286893997108255926470918217736),(1530,262470492148165809933201719312),(1531,125907034874025),(1532,999917878961954963),(1533,40878466961410817424006821977403351122),(1534,5905784839),(1535,436896998315237401),(1536,609121814252091692985545334792),(1537,69521130293725219243925529),(1538,69521499733012600479522841),(1539,9003074084491283243209),(1540,53332421574741),(1541,98966449619076),(1542,8117288055794293727372),(1543,1053962173263708200),(1544,1031423830738141212),(1546,136127570000526976178834296865758493327364),(1547,25692736069540179337207812),(1549,427890345259556889),(1552,172883715516359266756832274683508545830942),(1555,58156300983702769641168045028365811742),(1556,1144013822027309182),(1558,973052910733338980513516994626),(1559,3837233542096906035205),(1560,490942942824538189),(1561,53332220174368),(1563,1144045712696983723),(1565,48380659310599),(1566,4353900032386247475235),(1567,4685909893919766388768),(1568,3837251552646923583513),(1569,1008905833407086688),(1570,99516675235864),(1571,468400752277372933),(1572,1053962173263577112),(1573,3579082729849251667985),(1576,117660629778485),(1577,1098984424232886436),(1578,486445941138989091),(1579,118479416146543790589607942),(1580,100067638698036),(1582,9445746397716005068960),(1583,396339309143334929),(1585,1107991623487627430),(1586,1148524020133961894),(1589,436897544312922134),(1590,468400752277348360),(1591,3837377657284981891077),(1592,2576168112700570624422408457125954),(1593,807172572763133262769930436646),(1594,247607957051727731906119254020),(1595,19607695129203419520865495694713159684),(1596,1153027619761332384),(1597,9408938480160462266546),(1598,564532698138107373520033136656),(1600,9003074084491283210404),(1601,73752924623181821686513749),(1602,6571748327399539154355085660913689),(1603,100063477383175),(1604,50583441154115),(1605,99517815881782),(1606,53332488683599),(1608,125906229436444),(1609,31435318297265438485454873),(1610,1008905833205727260),(1611,13422501913),(1612,31435318265738591692202009),(1613,3579064697305511960584),(1614,4686022498755132506159),(1616,396343706921345032),(1617,752698978318211617057430175752),(1618,1819489437118480400),(1619,810737003167514689),(1620,869290396399902854),(1621,3837377679278167367685),(1622,1031425481885761709),(1623,17114046611),(1625,2109588495269298967992738181750792),(1626,58337054090504974547550261),(1627,250093812170447533423001124868),(1629,99517413433368),(1631,50583642505301),(1632,1031423832416919705),(1633,382846103252623385),(1634,9408668240540568117401),(1636,499956736397221924),(1637,4501537032622934736915),(1638,99516675235924),(1640,436899747295649815),(1641,48384216432659),(1642,8707732492637753811089),(1643,127008962420909),(1644,1035927430969999388),(1645,633902075020948267349203140680),(1647,53332220239957),(1649,1044961019779457187),(1650,32644834507276465109377092),(1652,609136625549358428175966994597),(1653,572024230268117079),(1654,572024229194113079),(1655,69825297129527),(1656,3837386668332997222408),(1657,14499438109751106387972),(1659,574474000999981850562608422937),(1660,396339309344661509),(1663,4353854989794112364566),(1664,38387305919409498479984711),(1665,135252279746710),(1666,1098979476296278185),(1667,16778502291),(1668,16778633379),(1669,55528894382085),(1670,8707854107422362206348),(1671,212947450041573385342862540804),(1672,140204578537635),(1673,35667370430758769427931209),(1675,205521622862499596563317391364),(1677,4685909891718998056985),(1678,572022031244836955),(1679,33249297426088779860983830),(1680,100617461989529),(1681,2576170576490284032236265043787782),(1682,4353854988144777797702),(1683,1004356049123803168),(1684,74356907868128918665347224),(1685,486445941139406916),(1686,9003056068993060765860),(1687,6161744005855139651654),(1688,436900846807261209),(1689,99511439687704),(1691,12081004609),(1692,119687567288492211101597762),(1693,1098977826223366228),(1694,973056536625205464232729034756),(1697,1582191373794627758048966672064521),(1698,436900846605959193),(1701,88516591820808),(1702,436900846807162889),(1703,140754603163879),(1704,88516591820822),(1705,13423386765),(1706,1040457421427155113),(1707,69823915659915026832359586),(1708,125356405981249),(1710,8560158544446459527332),(1711,129208120172745),(1713,4353900032388126613551),(1714,980477830959744093445263982598),(1715,572022030170857527),(1716,207996898847158477818741964804),(1717,3984965149813753159748),(1718,140200686059696),(1719,59379802636373),(1720,1040432681274597526),(1723,454916894517534793),(1724,1026919682362613907),(1725,12080283713),(1726,47834460299289),(1727,125358017388681),(1728,7969822190145161576581),(1730,60755311621173496046141574),(1731,70125113957525223174865049),(1732,963835197349601287),(1733,8486533697737938059366),(1734,1098978926540464297),(1735,7951019038277249810684646955024390),(1738,572010484829167686),(1740,3579091737048036646929),(1741,117269383594356077916061712),(1742,1026920229701976092),(1745,436897547735506969),(1747,7785341243557791547526),(1748,69826908110910),(1750,1026920231715242012),(1751,69826908110942),(1752,105563317248024),(1754,3837377684775725506565),(1755,2150185509078721673959301611405318),(1756,3579091737048036671505),(1757,999917328065290387),(1758,70126110225834137408020616),(1759,7342335623273948921894),(1760,1107986675685253289),(1761,99516876472360),(1762,70125077104573321095487640),(1764,135252279746726),(1765,70125113998062017867710609),(1766,1040457421293019305),(1767,1112518865903722660),(1768,5071117445933276399537911514669189),(1769,1144042962843959422),(1770,9371846778646071795783),(1771,436896996301971481),(1773,126455314186407),(1775,1148555360443310255),(1776,53332153114649),(1777,6510272597),(1778,117656267997263),(1779,3837359656632313913361),(1780,729668911339962433),(1782,127005204226211),(1784,9076667379610442473622),(1785,119988322805682997972582406),(1786,67076987985997),(1787,9371972910221762240575),(1789,137453651771549),(1790,14698299549),(1791,8707642418445713186880),(1792,121508987576373),(1793,1099007517265797284),(1794,1153061708850028766),(1796,3579064689608527888401),(1797,572024230804963375),(1799,53332220223556),(1800,572010484829167638),(1801,486445941139349577),(1802,59380406591561),(1804,1148553157863170223),(1805,1153052362061488304),(1806,140204242903215),(1809,116004651466837),(1810,531454995149824019),(1812,4686004453566807679023),(1813,864790645130338368),(1814,125357211287605),(1816,126456722931765),(1817,126456723570790),(1818,274854729019128883985483579438),(1820,125355600715860),(1821,121508920295477),(1822,7248552021),(1826,9372044967270675587198),(1827,1026930677746671685),(1828,531476438982516743),(1829,963869286773473345),(1831,9224480048819228442774),(1832,7895981152509094436886),(1833,2576168112700459921436119235354674),(1834,53332153114653),(1835,7895778485578060464195),(1836,99517413433428),(1838,10469670965),(1839,4021827107815978278944),(1840,9224480048819295674536),(1844,963869836327960604),(1845,14623232151585051086842252609250861065),(1846,99516070658076),(1847,123155570753601),(1848,21103746035596512866925192324785225734),(1849,10201342041),(1850,572022030372397118),(1853,125906430894253),(1854,963869836932489302),(1855,8633995047142119637016),(1856,1008905833206194272),(1857,75566571413370964899242118),(1858,29319919509874975954878481),(1862,105565197115456),(1863,436900846807425041),(1864,38387748641263419956805654),(1865,257520848090868980952139612177),(1866,10469670977),(1874,99517077889064),(1875,99517076930588),(1877,328789163828871193),(1878,396361299577217041),(1879,85772108750980),(1881,531485236149411907),(1883,70124486763723117422739619),(1887,1035927431708196892),(1889,292187098568775835855144788006),(1894,1153052362061512813),(1895,10201079832),(1896,100617461899304),(1899,973056536625236998775969464324),(1900,968374536876777616),(1902,140200014823574),(1903,140200686059680),(1906,468429893161033796),(1907,531481937547378695),(1912,98966314688564),(1914,89070643503128)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2479892 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x373c51883230919 0x89431c834101c2 0x209448686e905ae 0x13e4655432382a6) (w 0x110a1a0c627120e 0xc8c32e83410cbe 0x2b432d8165119a 0x76460b40ad9202)) (q (w 0x4a457e883919a2 0x15c5dc80e9065e 0x150c12e885906ce 0x13e416b80e101ca) (w 0x5960b288cd120e 0x32ac3938bcf0739 0x2b43158165121a 0x13e4411890311fa))) (q (q (w 0x2b645989070a86 0x2b60568e3d120d 0x59627584890b11 0xc8e33186690019) (w 0x1c8453b83431529 0x38c417987970e46 0x196c463837f111a 0x189c07d4341863e)) (q (w 0x25d435c834101f7 0x29da1a0c25d063e 0x5b21a1c7230e42 0xc6c1b8439d83e2) (w 0x12365e38cd88887 0x12ee1118211100d 0x13ae196831119b1 0x201a27bc0e7100d)))) (q (q (q (w 0x201a28fc0e7041a 0xdf44874531843a 0x144b1455d97e2 0x1576487855d10da) (w 0x15722b1c3530b91 0x5044034595941a 0xd3c4dd80710062 0x27e22ccc70d0aba)) (q (w 0x1c454384b71b0a 0x2e144a783a903a6 0x3a438683471db2 0x212411f8249100e) (w 0x1b3c3658595061a 0xd3c0388c630b32 0x2a2a2cac70d0aba 0xc341a38cd902a6))) (q (q (w 0x318c6ed834f00e2 0x16762ca855d0e1a 0x16722d1c15301d9 0x1b2c2ca8ddb0886) (w 0x1c342ae8c630b32 0x201c10e8e608887 0x1b2c03884430282 0x15741a7870d0b32)) (q (w 0xeb4174876c8887 0x1db460245958756 0xc440345999092 0x27fc4dd80d303ce) (w 0xd3c7308ddb0d92 0x79e186855d06e2 0x10e4085851f1a41 0x2a1c1a7830d13fe))))) (q (q (q (q (w 0x261228fc1e70aba 0x26ec6c6821d01aa 0x14c4690459d869e 0x1b241a381890216) (w 0x147c12482450b3a 0x2124543837103ce 0x1574221834f061a 0xc4069880683cf)) (q (w 0x1b4c4dd83470282 0x15741a781e70d96 0x12ec46341e7861a 0x110e36f86cb065a) (w 0xa5e14c82c7052d 0x13644a084131a19 0x15544c08aa909be 0xa842cc876d12e2))) (q (q (w 0x2124463828b053e 0x1c8c1a186d30dba 0xa6643689630e3e 0xa644558d05118d) (w 0x33641ba82970752 0x37c07080d501a6 0xcb439084430026 0x1d6a14cc6df0d96)) (q (w 0x1d444b8429f87aa 0x104e2a28ae28543 0x13da0cac1950b15 0xbcc463444393ea) (w 0x3846c544bb8752 0x2b244ba888d09d6 0xba41d544eb863e 0x147e382874085d3)))) (q (q (q (w 0x25c42a28b5713b1 0x7e45ea82b70eda 0x6444aa892d1092 0x189c0f388f91956) (w 0x119c16e45318a02 0x15145f58d170576 0xf4c16a83ab0542 0x2eec2988ab104ca)) (q (w 0x211c62f8127154a 0x6441ca8955125a 0x189c2808cab0976 0x258c45581e711f2) (w 0x123411e89048543 0x12ec42482a1111a 0xa545ec42a1918e 0x24b4423874d12f2))) (q (q (w 0x37c5e384f688cf 0xa844368ca9047a 0xa8625d8849118e 0x4dc501882b13d1) (w 0x7340e1821701ce 0x212465482e5118e 0x4de15084bb03ce 0x26c172c75103a9)) (q (w 0x8344038d070146 0xa8425d8299043a 0xa2466c421d826e 0x231c172815302ce) (w 0x12ec04d80a3043a 0x1720b3c3ab026e 0x13ec2a284c507aa 0x24143b6888d12e2)))))) (q (q (q (q (q (w 0x12ec0c8884902ce 0x21b4150825d12c6 0x4de15082f9026e 0x59e3a888490b29) (w 0x1d5c2b6838d1939 0xf643df87a90ee6 0x2cc07e801f089e 0x2be42c58413080e)) (q (w 0x4b409389d91812 0x7e2a285010dea 0x59c4b88c03098e 0x23e44aa892d108e) (w 0x258c25d819103ce 0x110a0b3c13709d6 0x25d40b3886d01be 0x12242c84137826e))) (q (q (w 0x8765e7899082cf 0x1cda144c6d51c09 0x2e0c4bc42998fa2 0x2e0a150c70f0e22) (w 0x64c09342e58e3e 0x8d469e440781fa 0x104e1f98be30f8e 0x134436284ad0881)) (q (w 0x2a4c094804b0826 0x40437a8c5f080e 0x1d940ba897e880f 0x258a0bac0fd024e) (w 0x4dc1ae886d0a02 0x22ac54989408827 0x4dc1ae886d06b6 0xb546a583ae8883)))) (q (q (q (w 0x15c220833504d2 0xd7443689411332 0x104c3a8835b1156 0x110609b81e711f2) (w 0x644221cba1118d 0x15d43ca448d825a 0x12643a883af0b5a 0xa541ec44bb8a16)) (q (w 0x315c22b89cf0f82 0x2c5462f84c5197e 0x72c67c888d0a9a 0x11041ff84bb0322) (w 0x25544968849108e 0xd6c455835d10da 0xe3c1c681370826 0x79c47c82e512f2))) (q (q (w 0x15c246444192c6 0x196c58a448d9282 0x2bec35684bb8a6e 0x110c1d0848d0932) (w 0xd6c455835d10da 0x19cc595855b0ea2 0x104c15084410e6e 0x25e40f388f90dea)) (q (w 0x258a150c13705ca 0xd0c47f855b14ae 0xebc3ca814506e6 0xc3c3a888490396) (w 0x21b4150896b0202 0x4dc0f388f906ba 0xb94203888c85cb 0x211c20982a112d6))))) (q (q (q (q (w 0xd744368955125a 0x23e409b835b1156 0x150c4b142a183ce 0x101e52e896285cb) (w 0xb9615082e512e1 0x141c1728d6f12c5 0x25c409b835d10da 0x25aa172c65b0542)) (q (w 0x1c7c3a187051bae 0x28c0ea44138ab6 0x1ab434784418136 0x104c46382f3075e) (w 0x152469885910906 0x104e283888d0342 0xd7443682a112e2 0xb940f388f9026e))) (q (q (w 0x235c66c4443887e 0x10fc21e82e505e6 0x110e463844302a6 0x120c3528b650b1d) (w 0x1aa435687450ab6 0x12361d789050d0e 0x21241b981450f29 0x13462218343061e)) (q (w 0x21241498905075d 0x13442218343061e 0xa4c6fe8a768527 0x21b2149c443061e) (w 0x231a209c9710826 0xd0c20984d18b3e 0xb942218293061e 0xd7415081e711f2)))) (q (q (q (w 0xd0c2684293826e 0x1caa172c43f061e 0x258a209c7150a76 0x24b44238ebf003e) (w 0x21b40f388f912aa 0x4dc150897106ba 0x2e465987368887 0x1974233848700a2)) (q (w 0x157c2b288c70886 0x16442c584ef08a6 0xd6c455892d108e 0xa4c3a689790e22) (w 0x21b415089710a0e 0x23e409b86f506ba 0xaac3ba444383ce 0x110c0d081a90332))) (q (q (w 0xe5418f8955108e 0xd7443682a112e2 0x49472f4443826e 0xc1c62382691322) (w 0x157c32282bd01f2 0x382c39b83370672 0x211c221838d046a 0xd6c4558955125a)) (q (w 0xa4c3a689790e22 0x21b415089710a0e 0x23e409b86f506ba 0x15641a141e783ce) (w 0x52444642358db6 0x12442c88a770342 0xdcc61b86ab0906 0x25d4564823506e2))))))) (q (q (q (q (q (q (w 0x79c30b86271332 0xe8c1ad88ab063e 0x141c149874d05ca 0xd7443682a112e2) (w 0x1ca432d830f026e 0x1c441508971080e 0x1574149874d12f2 0x79e1ca8e33026f)) (q (w 0x8d63a682f30919 0x7c4145815d0561 0x4d44b14293920a 0xbcc149813711c2) (w 0xa86424890f0cd6 0x20440383431a0d 0xa8446342e580fa 0x4dc470837f111a))) (q (q (w 0x20c2150c97503ce 0x1c1c5408ca91c32 0xd5417c874d0fee 0x7c410289628687) (w 0x22344878849028e 0x4dc47088c706fe 0x37fc32d84068887 0x231c3cb8443100e)) (q (w 0x4dc470837f111a 0x243c3a689790e22 0x24145a4440783ce 0x79c487813711c2) (w 0x196c54244439092 0xbe4463829312c6 0x110442481e7121e 0x243c1b085830886)))) (q (q (q (w 0xd841d5444183ce 0x8c22083ae8887 0xbe4221886d0a0e 0x21240f3890f080e) (w 0x8e09b88e11692 0xba61d682e91209 0x1a8c11680271351 0x176447c865b1d06)) (q (w 0x172c42486c30602 0x4dc47088ab03fe 0x172c1a083210f2e 0x189c1bf888d118e) (w 0x22ac0ff81e7121e 0x4dc47082a10046 0x3ee0ff80fa804f 0x9c4a0815f12c5))) (q (q (w 0xa8401188ab03fe 0x2782011c13711c2 0x7c2013c0dd01c6 0x22841d7415b82b6) (w 0x3be077815b028a 0x1f4a0afc5450329 0xd84141419581a2 0x1c345aa41e780d6)) (q (w 0xa8607b8df0845b 0xdc2172c79705c9 0x89c2f44341862a 0x1106057840c880f) (w 0xe72221c4ed1d21 0x212417440ef81de 0x223401189710ea2 0x243c09b88e106fe))))) (q (q (q (q (w 0x119e4368963000a 0x3ba052c5010149 0x22340b4884905ca 0x243c09b88e106fe) (w 0x4d2077c86d000a 0x72c46380ef0746 0x25c4424837f111a 0x4dc47084670046)) (q (w 0x258c4368005121e 0x3be17c83ae8047 0x4c18d84b706e5 0xdd418e84b685cb) (w 0x1d0c1728b0706e2 0x8a172c71f0e82 0xdfc463888d004e 0x2f82011c13711c2))) (q (q (w 0x5a44ee402780be 0x646f189dc80bf 0x2840088007001e 0x1c3441e809f012e) (w 0xd4c1c541379042 0x119e5b8880d06ae 0x3c41c800513b9 0x27c04b8011000e)) (q (w 0x297a246c4670142 0xfbc02b840d0906 0x1d4462e44d18396 0x119c27a84d1105e) (w 0xd5440a8621107a 0x72c385802316e2 0x11476e8b770b02 0x2084246870d0086)))) (q (q (q (w 0xe5402f809f026e 0x284246834f103a 0x20845b8809f012e 0x119e1bf8804826f) (w 0x12341a7881d026e 0x44003800f16e2 0x1466641379042 0xdec40e80e51dea)) (q (w 0x1c0078de90022 0x1145d2448d8022 0x4de41081370086 0xd7440e805f145d) (w 0x2cac1c3882509ba 0x135c2ad8573109a 0x20f4420882f101a 0x139c27c84fd0a02))) (q (q (w 0x1c021800f1022 0x27c04b80470022 0x138409b86f50142 0x13461be883880bf) (w 0xe2a26ec37f1039 0x135c41e438b8386 0x6942a2855b14c2 0x10c41c81b1100a)) (q (w 0x204400c805f008e 0xc7c008800f000e 0x29845cc858a834b 0x13ae02f80470086) (w 0x6440e188050a8a 0x10c0d2835d027e 0x1c40880190082 0x3ca0d2c011001e)))))) (q (q (q (q (q (w 0x3c00381a50716 0x1e2c7058b8e8717 0x162442680b701ea 0x135c098855b0e0a) (w 0x12fc57c883d0946 0x20cc01b84eb14c2 0x48c00c86f5008e 0x17c09b80111022)) (q (w 0xe2c0798153027e 0x69400780410086 0x644088543000e 0x3ce0088007001e) (w 0x3d644d81011575 0x3c00c85431021 0x1d0a098c011000e 0x6a42c841a58e9a))) (q (q (w 0x13ae71188108717 0x3cc003800f01e1 0x2b44666880489ef 0x44003800f1bae) (w 0x13ac69444fb826e 0x11c0088007001e 0x24ca275c137065e 0x135c275870514b2)) (q (w 0x10c27b84fb107a 0x1c0078019008e 0x17c00880f31dea 0x6a474240f38262) (w 0x3cc26385148263 0x76c068820689d7 0x2eac0948e6b003a 0x6840d588290702)))) (q (q (q (w 0x1e443bc87b10ec6 0x6a401b82c10ee6 0x150c5e781991066 0x6477a881100be) (w 0xcf40088007001e 0x81e09b86f50676 0x13de4228a8f1091 0x1c007831f01e1)) (q (w 0xbe431f828089f7 0x1456022804106b6 0x21246558a8f1089 0x20cc13382391776) (w 0x14c609b80451052 0x114313862109ed 0x1b042dc8c2c89ef 0x1dd43e683f10bf2))) (q (q (w 0x8e413482bb0ece 0x20a441980371342 0xaec1344037826e 0x7e43ae8c7715ee) (w 0x212454788451956 0x205427b8531006e 0xffc4088c090a2a 0x17c02288291066)) (q (w 0x6a4275883d0dea 0x640d588250332 0x4dc07c8007001e 0x4477a8207024a) (w 0x3cc28c84fb103a 0x2684399861c806f 0x18fc31c8815108a 0x2a9c2124045826e))))) (q (q (q (q (w 0x128c5248023008a 0x11c0208043097e 0x120c2ad854300be 0x1c1471184de808b) (w 0x16442ad80450ff2 0x11c02185431a8a 0x146401b84eb107a 0x3bd402f881101e6)) (q (w 0x44003800f0032 0x1b1402f8afc806f 0x1c0078019006e 0x25c05089dd0022) (w 0x2c41334037813e 0x440d8404584ca 0x1c1bd883880bf 0xda058c011001e))) (q (q (w 0x4440280b10362 0x2d2a058c007001e 0x1fc40e180f305e6 0x1c01b88050162) (w 0x1344058c00f0022 0x81e008800f000e 0x211453e82251031 0x20f4287882f1566)) (q (w 0x151401b80f314c2 0x6410388110162 0x13740088007001e 0x14dc53040198162) (w 0x131c4908018806f 0x4477a889b0ab6 0xdc0e58751026e 0x2704402831f00be)))) (q (q (q (w 0x64003800f0022 0x2c6622880480bf 0x17c41c800506fa 0x17e008800f000e) (w 0x14340e8835d027d 0x168a020c0410086 0x20f40208007001e 0x1fc2020c01900be)) (q (w 0x2062079c3af05e6 0x4440281cb1742 0x10400c8007001e 0x359c4264041904a) (w 0x143426b855b0ae6 0x20f40208005101a 0x1bd4023804300be 0x2844ee8019026e))) (q (q (w 0x32fa020c09f012e 0x1d4400c40438a7e 0x440794047904a 0x3c00388250396) (w 0xd9200cc019008e 0x11e1d783ad05d6 0x1c007801908cd 0x1234020881d0022)) (q (w 0x3e18789aa800f 0x8a008c71f0a3d 0x17b41fd40198c5a 0x17e2f682568083) (w 0xff204bc5ed0d1d 0x16fc011409f8bda 0x3ce34180228143 0x8a09bc60b0045)))))))) (q (q (q (q (q (q (q (w 0x183401142078c22 0xfee307802284af 0x96a1fec6150045 0x17b412a425b8bda) (w 0x9662f6825884ab 0x8a233c5ed1055 0x18bc011448d8c66 0x1376385802289a3)) (q (w 0x8a275c5ed0c81 0x18c401144f78c6e 0x145631a802289f7 0x8a28fc7090045) (w 0x93401145318e06 0x15762e38022849b 0x8a2b6c6850045 0x93c01143f787ee))) (q (q (w 0x91e1238022849f 0x8a2c0c6090045 0x944011424b8496 0x165650d802284a3) (w 0x8a2ccca8f0045 0x1794011459d96d2 0x168e2f689988b3f 0x8a2dfc9a70045)) (q (w 0x1a2401145c79642 0x17965cd80228b93 0x8a304cc810045 0x23bc011460b980e) (w 0x183e5fd80228c1b 0x8a308cd4f0045 0x357c01146159596 0x18b66ab80228c47)))) (q (q (q (w 0x8a317ca690045 0x3554011463196de 0x18d666b80228c67 0x8a309c6130045) (w 0x16dc01146379bda 0x190634680228b6f 0x8a326c9eb0045 0x17b46ed465196fa)) (q (w 0x19c633880228ca7 0x8a341c5ed1245 0x2bfc01146859472 0x1a3646880228d13) (w 0x8a347ca670045 0x276c01146999446 0x1a8e4ab80228d3f 0x8a35cc9cb0045))) (q (q (w 0x35c4011434b8696 0x1b5e4fd80228d7f 0x393a372cce90045 0x268c01146eb8bda) (w 0x1c262f68e608e07 0x8a20dc5ed0835 0x33dc01145ed9b9a 0x65e0cb80228e17)) (q (w 0x8a0f4c1e90045 0xb3c011439f873e 0x146668de88047 0x162a167c37b104e) (w 0x239238ac5650f16 0xec53147319762 0xdac6e880a88ed7 0x196415a828b06da))))) (q (q (q (q (w 0x11a403e81451142 0x8721b5c00708ba 0x30f210eccab0086 0xd5c6c0436d87e2) (w 0x2a23b6cba30226 0x1c53c40a9800e 0x1cee003873a8ef7 0xb2a3bec0070f29)) (q (w 0x1c3d342cb800e 0x1e4e00387f28f17 0x20d209ac0070269 0x1c21d4795800e) (w 0x1e9e00388628877 0x111a1e1c0070785 0x1c5054447800e 0x111600384448f83))) (q (q (w 0xefa1e2c0070789 0x1c45043bf800e 0x1f560038b7a8fa3 0x18323efc0071231) (w 0x1c482460d800e 0x1fae00389168fcf 0x251a3f9c0071b4d 0x1c4a547f7800e)) (q (w 0x2036003894e900f 0x32a240ac00712a5 0x1c1a54819800e 0x20760038d848697) (w 0x21a0d3c007034d 0x1c1024087800e 0x20860038b30840b 0xca20f8c00703e1)))) (q (q (q (w 0x1c1014329800e 0xe76003839c8407 0xa4a11ac0070469 0x1c1a14293800e) (w 0xba600382e88687 0x32d20adc00702b5 0x28cc1d44007800e 0x6ec3e848258152)) (q (w 0x2a2414c3b30756 0xeb416481850182 0x20ae08789fe8183 0x18642f2482f901a) (w 0x206409f48318c2e 0x15ee2bd80a89067 0x43241ac0f30e7d 0x6ec3be410d87ee))) (q (q (w 0xe7241ec3ab1077 0x1e9c3e8829b028a 0x6405081968f4f 0x21061b08b26832f) (w 0x19f2422c5c30789 0xbe41cf467d858a 0x1f9c3c9484786aa 0x213618a82609093)) (q (w 0xd020e6c1cd0c19 0x18f4548460d96b6 0x24f45c98aac90c7 0x2c00980ec90db) (w 0x157412381e88017 0x91c28a8d5c8027 0x212417240ed841a 0x1c140f4c74d1c3a)))))) (q (q (q (q (q (w 0x21261b1828285cb 0x361a446c00512bd 0x39bc43448a18c7e 0x19945d7488d911a) (w 0x230c14981f10cda 0x22ac09a895e9157 0x2374461890b05d6 0x22340a98797192a)) (q (w 0xdfc44448b79186 0x60c50c48c7916e 0x20744364185830a 0x25bc2a688250132) (w 0x2b3c4af86cb047a 0x85c187835b1376 0x222417588c711ba 0x223448588c3116e))) (q (q (w 0x15ee38e857a90db 0x2802446c2eb1329 0x22de40c82491532 0x231e179835d1ad9) (w 0x1cac32d8a291d01 0x23744af854d0e22 0xdf448582f306fe 0x23c14c48d19186)) (q (w 0x10c6388c2102fe 0x23444348b531afa 0x18d44b78df5052a 0x257c2a688c3124a) (w 0xdfc46e86ef0e22 0x8cc3e38c72811f 0xf3410e87d70533 0x1b0402184c5052a)))) (q (q (q (w 0x271447a48d1897e 0x1f3c3748c530c8a 0x1b04468896f1886 0x131402184bf08ae) (w 0x20fc4348b531afa 0x18842a6894d124a 0x28a4740886d114e 0x1bbc047872b0cb6)) (q (w 0x23744af854d0e22 0xdf448582f306fe 0x19cc761408f9186 0x23d44b382390022) (w 0x1bc4310834f14c2 0x1d345a986110756 0x23c4b988c70e3e 0x23741be890b05e6))) (q (q (w 0x229c461854d06fe 0x2372047c95f10da 0x1e5c4558007192a 0x242c179888912be) (w 0x21a400288c3011e 0x23c5f4483f92be 0x100c5ef408f907e 0x1f3a41fc9df1512)) (q (w 0x151c2c84195832a 0x151c69c4869890a 0x17d2436cc331aca 0x3232444c47508f2) (w 0x251427c88a78a86 0x230e27884709157 0x210246bc5091925 0xbdc066484185f2))))) (q (q (q (q (w 0x240c0e5879291bb 0xdfc44048e186f6 0x220646e895911c2 0x237627c85430b11) (w 0x220644088ab011d 0x11cc2c485431289 0x186c2d048e188ee 0x235a30dc47508e6)) (q (w 0x3344ac48d78c56 0x147c1fb820691df 0x5400687e4840f 0x4445d48f5802e) (w 0x377c36c83730d0e 0x1d343f38b5d0e3e 0x23a008c7930396 0x1d3c04741cb8396))) (q (q (w 0x1d463a8808e8e9f 0x23a2c9c593011d 0x71404741c98392 0x1d2e3a5808e838b) (w 0x23a247c48f011d 0x124c04745518aa2 0x15ce2b9808e8927 0x23a2b8c571011d)) (q (w 0x15d404745778aee 0x165e2cb808e8aeb 0x23a24cc499011d 0x166c047449b8936) (w 0x127e24f808e8b37 0x23a288c511011d 0x1434047450b8a16 0x7460e8808e8a1b)))) (q (q (q (w 0x23a2a7c54f011d 0x6fc047456f8ade 0x6f60de808e837f 0x23a0dcc1b9011d) (w 0x73c04741d383a6 0x16be2d7808e839f 0x23a2d2c5a5011d 0x16ac04745a98b52)) (q (w 0x169e2d3808e8b57 0x1552047c5ad011d 0x160c2be45558b06 0x15fe2c1857e8afb) (w 0x154a250c5830941 0x160c0ea45538b06 0x14662c1851883ab 0x1d4a289c5830a25))) (q (q (w 0x18ec5c445838b06 0x1d4e3a68b5c8b5b 0x4323c9c3550759 0x18fc420410d8a1e) (w 0x21e04c80869083 0x9d2029c50500a5 0x1bf423840998df2 0x11c61ab883c84eb)) (q (w 0x22da1cfc361073d 0x1bec0bb450586c2 0x1be637e88c282ef 0x8120b8c17302e1) (w 0xe540034173872a 0x63e380818e800f 0x7a014c6f70051 0x1bfc193401f8342))))))) (q (q (q (q (q (q (w 0x14440e885ae840b 0x1df42b686ae864f 0x11d423f46ff8152 0x16c1fd483d88ee) (w 0x22ee31285a0916f 0x23e627e847508e6 0xd4c481800510c1 0x23fe186832d18a6)) (q (w 0x1ac2482c57307bd 0x1bc4444490b8932 0x332487c6190b66 0x8543f249178dde) (w 0x246648b8958842b 0x1bbc379890512b1 0x10b404980910116 0x235a482c4330862))) (q (q (w 0x2222490c47508e6 0x15cc47748898b66 0x245c3a589589247 0x249630c8888922f) (w 0x23ba496c3c70811 0x1f92477c8e10e96 0x44c34586bf01ce 0x14430850d06a6)) (q (w 0xf7c476874f1206 0x1bcc37a890512b2 0x23bc37686ef0de2 0x22c44088d511c2) (w 0x10c421680930122 0x245a35fc9450866 0x1afe4a286bf09f2 0x29b421488dd0935)))) (q (q (q (w 0x11cc32881110152 0x143c1fb894508ee 0x29b424d84288ca3 0x1bb628785750152) (w 0x18c416886511156 0x13441fb85990142 0x1f962738d248ca3 0x11d4328847f1291)) (q (w 0x251223fc94508ee 0x1a3c4814651907a 0xf7c12e8945000a 0x10c423f88610ca2) (w 0x22c0498091085a 0x332347c9190866 0x19c447a483d8dea 0x135425884b30786))) (q (q (w 0x20f44ac85c90ae6 0x91c47688ab0a16 0x147c1fb85990c9a 0x244045865107be) (w 0x10cc218842d0126 0x2184002890309a2 0x1a3c44f894508fe 0x13ec10f8d2c88ff)) (q (w 0x220446a86e90142 0x8a410a44fb88fe 0x85400c85e6842b 0x14342b983c70d16) (w 0x218429887e10812 0x20f449088ab12b2 0x28423a84730dea 0x2354374894509fa))))) (q (q (q (q (w 0x13ec44f862b1102 0x34b22e4c47f126a 0x193644088d50dd2 0x13f423a84731259) (w 0x13ec44f862b128a 0x246227dc47f126a 0x23d425a86e70e3a 0x13ec53585e10cd2)) (q (w 0xc3400c864d042a 0x1ba42e488ed09ba 0x28423f888111aa 0x12d647c894488ff) (w 0xfdc28584990841 0xfdc285842089f7 0x251423b827f0b93 0x9fe4708499091a))) (q (q (w 0x139c27c84fb07bd 0x10b404980910116 0x12344a284330862 0xf7c1fb862e89f7) (w 0x22c37786f312b2 0x10c421680930122 0x18be24686bf0866 0x142c2d7877b0b49)) (q (w 0x1c446f288f9126a 0x1ac4079856d12b2 0x251423184650d4e 0x193623f89510d7e) (w 0xfdc328c4b91291 0x251423b84750852 0x19c428586508ce3 0x11d432683e51afe)))) (q (q (q (w 0xf9623f894508ee 0xf9424684b51269 0xf9623f895111c2 0x185c24685a11269) (w 0x25444a2847508e6 0x3b342eb45a188fe 0x24d40798625079a 0x1ad4377862f12b2)) (q (w 0x11fc4a886bf128a 0x12d44a845a18b42 0x9fc49a44b588fe 0x9fe1f285a1096a) (w 0x9fc4a288a70931 0x9fc45d893484ff 0x25444a2847508e6 0x15d4165427f88fe))) (q (q (w 0x16942d786a70d62 0x10a46bf846308ca 0xfdc246849909f6 0x13e427e83df126a) (w 0x22c13f84e109ce 0x10c421680930122 0x11fc35f89450866 0x135436788fe84ff)) (q (w 0x220446a89450e1a 0x126404743df8a16 0x142c26b86bf025e 0x189c444412f87be) (w 0x1fcc10a889f12a2 0x256438284d50966 0x220446a86f1019a 0x24944a840cd84fe)))))) (q (q (q (q (q (w 0x3340974215842a 0x1bc410a40cd8a16 0x4be13f888111aa 0x23fa10ac90f04fd) (w 0x4bc10a8c7d0dd2 0x10b404980910116 0x23544a284330862 0x4be2858bf91102)) (q (w 0xf7e24d81d3011d 0x47424781bf011d 0x1c6c38e84d911ea 0x20f44ac87430dba) (w 0x4bc476850b0d7e 0xec4088880c823b 0x142c03581d1027e 0x45c34380a8827f))) (q (q (w 0x1d1408e86dd09b2 0x20f44ac87050e86 0x220446a835b027e 0x142c1ef812f11da) (w 0x8e42fd41178d7e 0x11e423a811d8c42 0x227a09fc27f0de2 0x4bc476813f022e)) (q (w 0xf961be8c10822f 0x218444088d50112 0x1692232c945000a 0x179c1ee84110aae) (w 0x39418885c318f6 0x274c14182c904b6 0x1afc374821f0c7a 0x1ac09780cd0a16)))) (q (q (q (w 0x14430889f06be 0x9fc44088d5128a 0x45c481846512b2 0x23b410a8c7d023a) (w 0x22c23c8475025e 0x10c421680930122 0x33613f86f10866 0x23b40a18cc1113d)) (q (w 0x21842868b8b0792 0x31f40208479000a 0x33449a84fd0c36 0x10b42188091128a) (w 0x2354219808b0126 0x2d0a08bc27f1102 0x235423c84751a5e 0x186c63e861f1102))) (q (q (w 0x251413f86f109fa 0x24c21684310122 0x2e2a045c4330116 0x4fc43088ed0a1a) (w 0x240c045889f1242 0x33449a8041022e 0x9fc378892304fe 0x22c3f289488117)) (q (w 0x1bc423a8477128a 0x6fc054408b84fe 0x22e455808a8123 0x22ca049c21f13c9) (w 0x32ea066c853000a 0x3940668117800a 0x4be31d8ce2823b 0x38407487971071))))) (q (q (q (q (w 0x4fe072811d019a 0x3dc05a8aeb0691 0x8560288129025a 0x2be414a8df50439) (w 0x22c31385010a86 0x5d41028128843b 0xe220bac08b0202 0x13046b584a908b2)) (q (w 0x22c31388b5102e 0x1b0c19985f884ff 0xc46238846a8507 0x9521a4c24d0d71) (w 0x22c4de43c983ca 0x10b60458af68823 0x1d8a218c08b17a9 0x22c3e944338116))) (q (q (w 0x1196045877288b3 0x1dd204ac08b0129 0x22c3bc44718116 0x11d6045876688e7) (w 0x1f5a23bc08b163d 0x22c3b044798116 0x123e045875688ff 0x1f3a21bc08b086d)) (q (w 0x22c4e744b58116 0x155e0458c5689f7 0x31da2d0c08b1829 0x22c0d9461b8116) (w 0x18be0458b728367 0x1d72326c08b1a2d 0x22c6c746518116 0x1a3e0458db68ce3)))) (q (q (q (w 0x350a35ac08b0eed 0x22c5c746b98116 0xe4604583908d7f 0x32da0cdc08b0335) (w 0x22c69147578116 0x1d860458e6a8ebb 0x278a053c08b014d 0x22c4c847638116)) (q (w 0xe2604583888ecf 0x8123b9c08b17e9 0x22c15242058116 0x7e045801e854b) (w 0x6523bac08b11a1 0x2bc0d9408b8116 0x1dde3e18458832b 0x14c441a43d787ae))) (q (q (w 0x74c17e83ae8ef3 0x1f3e3e587ee8ef7 0x1d440e981bf0dfd 0x10a45a68d7e8dff) (w 0xfdc37f85c90b5e 0x1f4e24c848d0a16 0xe923ebc52f0afd 0x1db61ab81d10eda)) (q (w 0xfdc26b82510dd9 0x94628881130b32 0x135e39087231229 0x19ea376c4f512b9) (w 0x13741a447e18ffa 0x1a6034827c8693 0x1f9638285730e85 0x24523f9c63f1215))))))))) (q (q (q (q (q (q (q (q (w 0x221241ac66d0cca 0xeba41ec37f0022 0xa4c72e48618396 0x22fc179866b075e) (w 0x39c4fa88109103 0x2a8a444c35d01be 0x142419582d516ca 0x24e411c888910ca)) (q (w 0xcf2440c88111b2 0x1a3c18486c7019e 0x15e44b287110cea 0x20d462a85d70a36) (w 0x22fc17986a90cb6 0x1bc441b861d0ce6 0x13ac49c82390c42 0x22044b085b304ba))) (q (q (w 0x220624c84288af3 0x257424c856f0b49 0x138427a8c970a0e 0x396406a84b6913f) (w 0x3a46578810914f 0x22ee72c8e949157 0x74c05448d1920e 0xa2c4d281d3837e)) (q (w 0x34c246ac8a706ea 0xecc1ae88651ce6 0x221446a857f030e 0x3c1b987231cb2) (w 0x3e453855b061e 0x2342453c78b0d59 0x67c4db400f801e 0x24e20cfcd3b10ca)))) (q (q (q (w 0x25841f7899d0c72 0x8e4310861d0bf6 0x1b24378819f1146 0x4044da419f91e2) (w 0x2194468c2390c42 0x1de444688c71146 0x1c1c47887450ce6 0x1c7c3a1870512ba)) (q (w 0x22ac44248d5801e 0x257446a8907033e 0x1d1438387050ce6 0x1de43a182891a12) (w 0x1f420cfc00f0e3e 0xd3c1d983ab030a 0x23561ae88289157 0x229c339861d0ad9))) (q (q (w 0xa2c1b884d70926 0x229a46ec77b0152 0x30c23c85571542 0x141c0ea853d0156) (w 0x1bec41b891d11ba 0xebc0c8888510ca 0x14f43b940c385e6 0x141c5eb8adf0b22)) (q (w 0xebc0618191037e 0xbcc388830f123a 0x2354432819f12ca 0x22ec48388ab11e2) (w 0xeba061ce59110a 0x30c2a488dd037e 0x23c4179830f1146 0x221445d89071156))))) (q (q (q (q (w 0x258432e89611cb2 0x22ec483865b111a 0x18d431c85788187 0x120c22986b10186) (w 0x141c277859112ba 0x228c1d781910a92 0x3964442865b111a 0x22ac47888d510ca)) (q (w 0x241c179819f12ca 0x1b844b040c39176 0x6fc05488dd0516 0xebc06185798ef6) (w 0xc3c32d888d1146 0x241c17988ab11e2 0x15242bc40c39176 0x223445183af0e56))) (q (q (w 0x22ac4788711061e 0x259445d890705e6 0x30c72c8885033e 0x257428585a48af3) (w 0x49c49c81010932 0x15240ab889f1546 0x2594388872b0a6e 0x55c4ca88a282af)) (q (w 0x22140618579106a 0x235443282f31cb2 0x22ec48388ab11e2 0x349a007c00f033e) (w 0xbbc54b40c38906 0x1454177827a82af 0x67e10b8351049a 0xdd44dd89f7052d)))) (q (q (q (w 0x28cc0c186cb0e42 0xc3c1d583ad101a 0x1584014429786b6 0x1174047402989e2) (w 0x3c45f43518b52 0x15e61868cc4801f 0xf7c3a98091011d 0x23a048c4990ae6)) (q (w 0x1de21efc1bf0aea 0x6143be46e18ae2 0xd3c0c2cc790756 0x1d14144869a8df7) (w 0x24628580908513 0x116e2f0845b0d4d 0x344a34dc1c90151 0x42c381477b8c3e))) (q (q (w 0x20f452946858d0a 0x20f672c88be8e07 0x3912446c37d110a 0x1534262489f8dd2) (w 0x2594072888f1157 0x13f444f8977079a 0x1504464489f92ca 0x1fa44fc89f1286)) (q (w 0x1cf40be82c314b6 0x139459f8ae70bea 0x1fe1f785b3079a 0x72c39ec7510765) (w 0x13142a188c91177 0x21bc002891106b6 0x2356455888f113e 0x14488835b1601)))))) (q (q (q (q (q (w 0x372a46ec89f10de 0x85c11e88250c7e 0x24441ad88c913ce 0x1b4444f886f000a) (w 0x1d4246ec8dd0d96 0x250a470cd6f0a86 0x235646a83cd11ba 0x25da46ecdd7003d)) (q (w 0x24441ad88d51386 0x140444f886f000a 0x227e4b2889f10de 0x259210fc21f1c05) (w 0xf4421c48d5800a 0x5a44b243d1950e 0x24441ce81ad11c6 0x199410141ad8f2e))) (q (q (w 0x16062c086aa8407 0x23b60e285110b5d 0x2f1c3fc48ef8932 0x2f4a47ac0df01ce) (w 0xdac3fc48f98402 0x5246e98797028e 0xe540b581ac86d7 0x31c054416b86d6)) (q (w 0x9415a828b08be 0x5143fc80310cb2 0x1e5c040816d028e 0xdae3ea8372835b) (w 0x1c8c0a4839d00fa 0x1e9c0ad81ad1ba6 0x1f4101415b82d6 0x10fc22481a30ff2)))) (q (q (q (w 0xad20adc79702b6 0x1d9a03ac2f100ea 0x1aec2eb8db507a6 0x5ae14a8c550e56) (w 0x1d5c0fc83071721 0x130c6da41a38eb6 0xafc19c41ad87aa 0x68c0f08231050e)) (q (w 0x10dc22c87670f3e 0x5ae14a816b0cbe 0xce407c82310eb1 0xdb20d1ccf31dae) (w 0x3f4219842d0f92 0x7f450741e18202 0x23240ad888e8407 0x4a215fc37f050f))) (q (q (w 0xa9a0cac127032a 0x139c1ca854313ce 0xbe43a883aa86db 0xb64678439d86aa) (w 0x11262b08e8e887f 0x1d4422fc1d10761 0x92c40c83a88987 0xd8417c851507f6)) (q (w 0x112474946598ce6 0x1014651479f8ac2 0x1afc232858f0f42 0x1964438862b0f3e) (w 0x230c26684cf066a 0xfe42788123072a 0x382c40783ff098e 0xe3c67586ef0ac2))))) (q (q (q (q (w 0x37cc1c04659946a 0x328c027875b03c6 0x196433d86c10c96 0x1e84400875d19d6) (w 0x25421984510f62 0x1e7c35f847308ca 0x40c1988335109e 0xa9431585610202)) (q (w 0xe3c276880f10f6 0x78e1c38879071a 0x6413582011115 0x119432887a105ba) (w 0x114643d8763101e 0x1f141ed81ff0701 0x843ad898f0f5e 0x594207826b08aa))) (q (q (w 0xfec22884890892 0x8bc11887630ce6 0x1af4256833d19d6 0x78c2678a570d8a) (w 0x1bd41c3838f071a 0x21ec152862b0ac2 0xffc1fc84ed101e 0x38d42074021898e)) (q (w 0x1d8c243858902cb 0x41408183390586 0x1acc52a87190e2e 0xa940108a3512fe) (w 0x1bd4407887b0c56 0x1f82010c56109da 0x1c5c26683f30f92 0x13b451a86b30d7a)))) (q (q (q (w 0x2dc2c441e38ac2 0x78c6a681648893 0x19cc1f683fb0c2e 0x17cc2438589045e) (w 0xce416186bd099a 0x1c5c4bf810514aa 0x28142638e570d66 0x1bd42768a350e32)) (q (w 0xc12041658ac2 0x1154207876300b2 0x63c3ae87690f36 0x16240b28465012a) (w 0x17cc1fd84870c2e 0x133411782c307da 0x1c6438b86730672 0x295408281030d7a))) (q (q (w 0x395c4bf8a350d66 0x13b426386f5140a 0x34da001cd1b0ac2 0x17c467540599822) (w 0x2db439741058d76 0x1b0408284cc82cb 0x59419e41e38ac2 0x1b1419884ce82cb)) (q (w 0x6428a88a88663 0x185c33d86450bb2 0x115605085e288a3 0x218a224c4490b15) (w 0xd6c42844878442 0x63a256c9d510b2 0x112425284bd167a 0x12e42248be2831f))))))) (q (q (q (q (q (q (w 0xcc46ca8e5309da 0x13b437a84a50a86 0xc1c6838f0ac2 0x197c57245d98e22) (w 0x192e14a8b150892 0x19661ff85d911b1 0x1914242852509f5 0x366458a858902aa)) (q (w 0x15842768549135a 0x33fc27d41558e22 0x191435f84850202 0x2c542c584490b12) (w 0xe1c2b084ed0dea 0x1216001838d071e 0x554242854311b1 0x33ac001838f071a))) (q (q (w 0x206c32c88d30e22 0x1bd46d74525919e 0xbe41d446598ac2 0x241c6bb890c8e2f) (w 0xb5e001838705ae 0x275442c82ff001d 0x160c43c80ad05ae 0xb5e00183870e5a)) (q (w 0x228c43280571651 0x8443842ff89da 0x13942a1818e8043 0x1bd41ae835b05fe) (w 0xc1c6856109da 0x150c41e418f85ae 0x131c72b8659090a 0x13b42b086f51c92)))) (q (q (q (w 0x841b688848cb3 0x8616b818f0cb2 0x131c72b81551b5d 0x55627685611c92) (w 0x12e42e984010b11 0x554010418f89da 0xc1c6838f0dea 0x17bc2f981648043)) (q (w 0xe341c78be303c6 0x2c520aac5610662 0x1624010848b08a6 0xe3422484650fb6) (w 0x158437a85251c92 0x1524001838f09da 0x4c40aa84d285af 0x1f1a1b6c5610202))) (q (q (w 0xcf42f983f30556 0xfcc3e484588803 0x132436381050c92 0x11242a3853b0802) (w 0x1494010838702aa 0x131c72b871105ae 0x13b46d780030662 0x21e2010c6f50ac2)) (q (w 0x8404c40ad815a 0x13b473688650202 0x12e204cc2d70a4a 0x13b42b080990042) (w 0x150c0c785d88043 0x76c22840998ac2 0x200412e83fb0482 0x1b041f685f30f36))))) (q (q (q (q (w 0x134c04a82ff045e 0x4c41b68b1b099e 0x19cc04c88650202 0xe341c785611b5e) (w 0x1bd42768c870006 0xe010832f0602 0x221445f879714dd 0x1e2424285430133)) (q (w 0xc1978301190e 0xdfc37a85611b5e 0x176404c41058042 0xc010837f020a) (w 0x112435f858a8007 0x41624c86a68133 0xfe451286c9026d 0x19ac35384990926))) (q (q (w 0x373a098c0a10032 0x2841fd81371336 0x21cc263813082ab 0xc3398b590006) (w 0x2bd444541318b8a 0x139c44241318262 0x59436085f1099a 0x188411c89a10e66)) (q (w 0x4c618086f50262 0x21cc43c81d1000d 0x1bd43888737070e 0x4c644281310006) (w 0x17140e8874710e5 0x4c6001813110e2 0xe543a883ad10f1 0x21d4001835d03a2)))) (q (q (q (w 0x39ec04441658262 0x18d4044418f8246 0x63c1af887113da 0x59443c838710e6) (w 0x4c609888750246 0x1d441798d51075d 0x14439810110f2 0x213c27a8003110a)) (q (w 0x1d4407741658262 0x76e24985aa81df 0xba216bc4990b5d 0x249a09ec751027a) (w 0x1df435284e5116e 0x19cc4d28861117e 0x16a42d7855b0e6a 0x1c440e58361027a))) (q (q (w 0xd9209ec75105d2 0xba409e82ff81de 0x1d440e586f5065e 0x4f626383f90006) (w 0x156c44d89a510a5 0xba41ae85170b52 0x1d4400781cb098e 0x156c2d4436d8006)) (q (w 0xdb409e43f39136 0x145c1f9885e827b 0x22e21b6c939098e 0xdb407288d3000e) (w 0x1d440e5813d1272 0xbfc174413d8006 0x4f424c88ed065e 0xbfe00181cb0ea2)))))) (q (q (q (q (q (w 0x5142468933026d 0x1b1c3be85b10be2 0x1cd4198867310c2 0x1bd425c83ed0e72) (w 0x129438880030ea2 0x156c27082ff001e 0x4f424c85ab0b5e 0x4f600187510396)) (q (w 0x16ac2d484990a2d 0x1574123820685ff 0x73c0de80a8848f 0x115c2298408837b) (w 0xcc61a5839e839f 0xd6417c85050751 0xd6413789fe8697 0x2804419426f8696))) (q (q (w 0xe7e018834a86db 0x25744b280290739 0xc640858ac7143e 0x22fa1f9c33106b2) (w 0xc41a588110416 0xd2c138893907e6 0x9c61ac836c8417 0x28b2105c63f0415)) (q (w 0xd2c1ac81e5105e 0x9b41ac83a886db 0x42c4ff834b04db 0x20641b6839f1022) (w 0x82e1ac820b13fa 0xd2c124881904d9 0x2104289839c84db 0x2034261436d84da)))) (q (q (q (w 0xe7613683591056 0x24ea1cfc2d31031 0x37521f9c96917b6 0xd0c1f98b3f1c22) (w 0x185c19886f103ea 0xd64415880d0502 0xdb413880f704da 0x83c105839d09f2)) (q (w 0x2034140863f0696 0x83e13683591056 0x83c0188cdf1011 0x9c4085839d09f2) (w 0x42e105834b06da 0x9b4085811313fd 0x4cc1d4410b86b2 0x42c13b835904de))) (q (q (w 0x1842fe410b8696 0x42c1bc890880c3 0x236c50e80888267 0x24244b681230266) (w 0x3142099ce690216 0x4ce09988db0216 0x982105c49f018d 0x4cc1ac8317048a)) (q (w 0x3b445e08e4a8267 0x42c484813304ba 0x18643ec413388fa 0x1ac2888880841f) (w 0xd1c1e484dc848b 0xfe41fe426193fe 0x9be17788a084db 0x23a122c63f0489))))) (q (q (q (q (w 0x10e449942718ab6 0x21e24e808684ef 0xa063a881d30761 0x33e0678101095d) (w 0x129427185610c1d 0xd0e07387f08663 0x21ca138c27109c9 0x2ce203cc8af00f2)) (q (w 0x1db4460434b878e 0x1afa1acc4e710a6 0x30fc70584490e2a 0x22fa1b6c55f0e32) (w 0x265a1bcc8af1c02 0x37c1a1439d81be 0x4fc1be88728687 0x4fe45f88af1166))) (q (q (w 0x4fa123c4f7048d 0x74c2d5413f8bbe 0x1fca1e4c74d0ea6 0x26fc45f43f38ea2) (w 0xd145c2860c8803 0x1b2c0a9830d0d92 0x1002204c13f18a6 0x22fc20488c1094a)) (q (w 0x8fc384824e8803 0x100443980e90fe2 0x314c36486cb068a 0x394211fc13f061a) (w 0x93e45f80f70226 0xeac1d682c70fcd 0x1f9c16683d0858f 0xe9e1a08315074e)))) (q (q (q (w 0xb1c1d3877d0751 0xb1e09f83411372 0x262a1d3c1bf0ef9 0xeaa163c8af058e) (w 0x31ac43940c18182 0x20643f381d310a6 0x70c093885287a3 0x6441e882cd1516)) (q (w 0x1d42166c13f01ee 0x1b6c132895b15e6 0x97445f813f0d96 0x2314350860887a3) (w 0x18ac31386211172 0xf4616a86cb07a2 0x2034078802b1819 0xbea200c3a90216))) (q (q (w 0xf4444842fb8cae 0xea41bc822f0802 0x22bc1a380c1059a 0x1b7c3698345027e) (w 0xbec545823f058e 0x1b7c3698345068e 0x2b4a11fc23f058e 0xb3618c8c530d92)) (q (w 0xd1c17d80d906e9 0xb3416386d3068a 0x8fe09f823f0632 0x138428084f906b1) (w 0xeaa17dc8bf027e 0x1d441acc3ad074e 0x22ba1e8c13f074f 0x8fc0fa88bf04e6)))))))) (q (q (q (q (q (q (w 0x1fc2200c3d105f6 0x1c3403881410062 0x302204c2fb047e 0x158446484398e9a) (w 0xf4445f813f14ae 0x318c07b84091182 0x110c4644451827e 0x22fc25286f30e0e)) (q (w 0x110c22884008887 0x3dc20488c107a2 0x7d413988be8803 0xf44221c2fb047e) (w 0x11445f5807888a3 0x8fc20089ff03ca 0x230425283d105f6 0x2b9203cc8bf0812))) (q (q (w 0x11240af8675089e 0x78c2fb84bd0b12 0x8bc26e82b70c42 0x1bcc4ff8df104c2) (w 0x15142b0810b094a 0x78e072887282bf 0x22d440b824f02be 0xffc17d823f117e)) (q (w 0x224420488c107a2 0x4fc03c88530216 0x1c1c0f4415f861a 0x57e09f815f1192) (w 0x57c0a080310455 0xbec11f813f0216 0x796383807910a6 0x3dc36f86d31be1)))) (q (q (q (w 0x23242b08a57058e 0x1e4429815f03ca 0x4fc1e884091182 0xa44604079917e) (w 0x1e445c84dd0e1a 0x31020f2cd0302bf 0x2f9c462422b8c56 0x8ac448824d0442)) (q (w 0x384446080710fe2 0x1e445c81f5117e 0x8fc0a081e501ee 0x57c6e4822f05f6) (w 0x1e4127885280f3 0x10e450f407983ca 0x110c457830d18c6 0x4fc03c88c90e0e))) (q (q (w 0x1df4430407987a2 0x26e46b781418a86 0xd3c457837f10e6 0x22fc17d8079027e) (w 0x21cc4dc814082bf 0x4fc1a788af06fe 0xeba0a0c8bf00f2 0x32140c881e58efa)) (q (w 0x7dc22b87550f7e 0x2eac5e784c503fa 0x205c4dc815f0282 0x172c1aa8891116a) (w 0x214c17d837f10e6 0x22fc1a788af06ae 0x320a0a0c13f00f2 0x57e3948bab03ea))))) (q (q (q (q (w 0x2b340b681450ef9 0xdfc439837903ea 0x1e409f834f115e 0x3aac2ac88b8847f) (w 0x72c43082d5047e 0x1c845e1815f14ba 0x50436d86cb0e1e 0x22441bf887316ee)) (q (w 0x22bc1ab885306aa 0xbec03c813f069e 0x189c2254141917e 0x22440a088c5148a) (w 0x22bc1ab885306aa 0x22fc03c813f069e 0x37cc2de8cca8283 0x57e17b832103ee))) (q (q (w 0xbec09f88e10281 0x2e545d5423f917e 0x1dbc00c424f8e52 0x1c5439b85eb0866) (w 0x383c2a188c9078e 0x19143a8874d17ae 0x50417b87130c8e 0x214c11f824f0cb6)) (q (w 0x22441a788af06ae 0xbec03c813f06aa 0x98640b88b5117e 0x17aa163c54b1861) (w 0x256c1e382610c2e 0x1d441398e0f03ea 0x196c12782c708b2 0x214c0a08043047e)))) (q (q (q (w 0xd3c1ab8891115e 0x22fc17d807906aa 0x1e645a8817027e 0x18ec00c89c51121) (w 0x283c0fa85eb0c2e 0x196c03c88b10dea 0x197446286450c8e 0x124c2bd8bc2827f)) (q (w 0xf243a9849f0283 0x224211fc7050ae6 0x17ac34c80930c42 0x93e46286e90c2e) (w 0x1a62049c09316a1 0x24c44889c50032 0x4fc45786e9049e 0x1e4458865b0dea))) (q (q (w 0x197446286450c8e 0x1cdc1c7856a8127 0x3d4530424f8e6a 0x22c445c83f10932) (w 0x19cc2fa80a500f2 0xbe43e486a90d62 0x1bd409180cd1122 0x3d62d980791162)) (q (w 0x18fc130c0a51171 0xbe4418874d01ea 0x3d609180cd1122 0x12d407a85150bc9) (w 0x48c066865b05f2 0x224416388b508b2 0x35f43ba40f59192 0x7a443985310a9a)))))) (q (q (q (q (q (w 0x33445a88170022 0x22c437a86270246 0x22d425a88c900f2 0x391a07ac0f5058e) (w 0x205c26287750fa6 0x1e445886f5116a 0x1d4446086270b96 0x16ba0f4c123019a)) (q (w 0x9fc72384990a16 0x14dc2a688730396 0x48c066875103d2 0x23043138cab0b96) (w 0xc1c2ab861a83d3 0x32ac37a821d17ae 0x5d455b421d8c4e 0x8740f48b050202))) (q (q (w 0x1f2423c86f5096a 0x22c407a82c708b2 0x3d640b88b500f2 0x17450781a10701) (w 0x383c2a183d50baa 0x22c421b87b3000a 0x22d425a80f500f2 0xfcc1304175858e)) (q (w 0x224425a89e702ea 0x1432d88b501ea 0x3d61638123019a 0x2e742d584931785) (w 0x15343a888730396 0x383c2ad84a30a6e 0x1bd439a84c1098a 0x48c06680791162)))) (q (q (q (w 0x230429b823e82eb 0x3343a689ef098a 0x5d44648e0f0246 0x1c4c3228093078e) (w 0x10c07a40938c86 0xd8422f40938126 0xdec44888b313ce 0x1d2c03c88b115ea)) (q (w 0x7441ae8ede81eb 0xc2414f84c082eb 0x78a10ec6c5060e 0x22bc0ba88b306fa) (w 0x12d4049885301ea 0x22d44648043058e 0x2244079861281eb 0x22c411782310476))) (q (q (w 0x22e43ad810700f2 0x1b1425488c10f02 0x116425a83cd07aa 0xb1c7078afd14c2) (w 0x1bd445a88170086 0x232404980791162 0x130a07ac0f50a86 0xd844f38e471c1e)) (q (w 0x172c04488b310a6 0x10c45a82c7096a 0x41a0bac0f50126 0xc57e822f0952) (w 0x279c0ba83f31082 0x8743c088530cb6 0x224459881708b2 0x22d416384b50b96))))) (q (q (q (w 0x1e445886f50086 0x5aa0bac0f50126 0x205c2a18afd0952 0x189c6558043116a) (w 0x78e03c88b10dea 0x31c453083f117bd 0x23c2d7855b0a6e 0x1bd41ff84990a22)) (q (w 0xe2210ec4590f92 0x22e47238b030952 0x78c3a881d1043a 0x5d444886271956) (w 0x12d42e580891166 0x3d43888043058e 0x1e445888b5102e 0x332a07ac09310a6))) (q (q (w 0x1ba445741758612 0xf1c18081e38bc2 0x22c437a84c10d8e 0x120c562421d80f2) (w 0x1354047847307da 0x93c286851f0fde 0x87425184a51182 0x18ac4e280a10032)) (w 0xe3439a855b102e 0x22cc0e88751071e 0x22c437a8737070e 0x21d80f2)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,69825498636343),(2,5704785945),(3,869289846576422965),(5,10940022936),(6,128657491853445),(7,17181352020),(8,17114341533),(9,140199075274854),(10,128657491853459),(11,128657491853475),(12,15638241382),(15,2028481146727829771642927361236998),(16,572010484828921908),(17,9003074083387744747622),(19,70124191570778093304029317),(20,55617339782617703767531593),(27,14831771733),(32,13423403111),(33,6107627605),(34,468396903785332753),(35,77378373718302818907193496),(41,436889297707253777),(44,8449383489011884294172),(45,100067035119783),(46,29319845709392280750858244),(47,819747502366670951),(48,70124486732196270763614341),(52,70125113921492577663877265),(54,756688309946753156),(55,900803498022609028),(56,1108003718182658195),(58,8707732492637753712773),(60,1499308),(63,20937734515468317633197828346332389382),(67,905316444572622988),(68,125352848924696),(69,2211045117289995720523604235010054),(71,9445732883617782431840),(72,9445881501855260352608),(73,774679065197715481),(74,1823983139865886726),(75,1144045712696524903),(76,16118796223202414173910427583037767686),(78,3726467505962992566307),(79,14362927207),(80,15369789542),(82,55531042054169),(83,144295842330118956928087767470562292736006),(84,11678236816),(86,864744459064385564),(88,6678451018095699132440),(96,1153027619828326551),(97,1004417622379003936),(98,1153052362330144913),(102,105564660236373),(103,119989208389033215431745559),(104,119989614136321549866778630),(118,869294245227552870),(119,106114214789216),(121,17114718310),(122,774679066405699669),(125,59380406329385),(130,9445804952208547586144),(131,688330328327437770552456183826),(132,10256777044239291965458),(133,106115154387097),(134,9076766468696171503718),(138,463924643527991334),(139,815246650846650433),(142,864790644794236993),(143,963857191877664914),(144,8449581673792694001800),(149,91813382119477),(151,1031423832081375395),(152,5756073271565195075612),(153,100616656592982),(154,6494033124647932264501),(155,9076870068534930620518),(158,8117436673480471535671),(159,882800092280348725),(160,5192928282312435096344876373114976),(161,67103352950386161659338793),(170,4827797863493787298636242756108390),(171,9445795929614049452201),(173,1144020419835306110),(175,540388671547573987928273676298781064503302),(177,14832353435),(178,702631366697082908),(179,3579082729848781930513),(180,121501739647029),(181,1315885540961315527074406171265710829753909252),(184,572022027553349663),(185,7121222428106892681269),(186,4501537032622934777875),(187,571991241227755547),(188,534852968530387177594783252633),(194,1153027619828457653),(196,117658147291287),(199,6789217065775693553729),(202,1947329218741984937039550105174022),(203,140203101831270),(205,15089873537195483340806),(207,824258249222332518),(209,7971279148033941493983188487290884),(210,1148555360443547841),(211,7416415375880193605790),(214,3837377681477190623237),(216,89070979194932),(217,237703832053155936910962720774),(220,88521357631584),(222,95668317397088),(223,106113677910112),(226,88521223381088),(228,88521223315552),(229,106113677893728),(230,7121267469051036377190),(231,4021858630813608386630),(232,106113677860960),(233,106114550341728),(234,5940563246247708852321),(235,9224480056518695936147),(237,9445732885816604360800),(238,7416487432919978786868),(240,10779734354274032176319467837779868041422905065476),(241,71335183677961895176142900),(242,140750441676958),(243,70125113998057619821199513),(244,3488824544733489644798832216973337),(245,137454725513379),(248,869289846644121754),(257,30240126869509),(258,2089338273013363050635665013391369),(259,8560307181928007909478),(261,6493974569610130817120),(263,531485236082286630),(266,4989928379747691700914454547079185),(270,176617085502224320946562799891269372023403840335847465),(271,9003069581441411489961),(277,328785315336847385),(278,8191327264458147291289),(282,77077728732925247171076184),(286,16443105453),(288,10847144907794660253730),(289,2068969203979851894350259825983492),(290,905332388095271008),(291,968384432145981542),(293,96218610196582),(294,100616656707686),(295,7099157834924654560267689219768375),(296,574473397164594660909236666464),(297,819750800968704162),(298,783718705347706983),(299,9076870068534930358374),(300,819750800968704103),(301,819750800901554279),(303,486445941139087401),(310,74357719574409956944035942),(311,7416419875081774465177),(312,5192831711501844954797100908585033),(313,53332018634788),(314,3800452665933491224649),(315,9113520335361215348888),(320,869295894964846688),(321,35667149065308140458106903),(323,139650929770524),(324,5192928281707787777645264549257254),(328,99516674637852),(329,8707732494287625265309),(330,7181475932),(331,140750441849001),(332,7950996749916597936591788721905699),(334,436895895783735321),(336,9076667379610442473495),(338,2089328376143321511229624991162374),(339,477900472245684983484025339991),(341,216058330251292),(345,737844303674773939675023573027),(351,139650929770549),(355,59929289990221),(357,131403519107230),(358,7121271975400785084563),(359,729663412841750553),(363,9445723876418057928800),(365,1004350551364132889),(367,788225053888381068),(370,140202162528428),(371,11879653534),(372,140750441873565),(379,974901),(383,77379443800614570726457440),(385,14647012061241271173124),(386,55528894308371),(389,9261373532570748764310),(392,140750441865369),(401,130307497607301),(403,77379369959587935748825184),(404,9445881521099733614736),(405,3800358068347996520473),(408,4990047234985534171455083749498965),(411,34088551759894),(415,2393542236975084184354286167466009),(416,16778715306),(417,99517346365593),(420,1071982617677865062),(421,1044961018638082117),(424,9445732883617581105248),(428,140750441873504),(437,137453651574916),(438,172883050476396106976269578853883383578630),(439,486444290798067748),(442,1392794),(443,8560118005450527997989),(452,141574247927619703263784386341938000871428),(453,3579082729849251635217),(456,19345137646807024857645062),(462,9002839869819446304808),(463,71938207503009891828899993),(466,968375087236792473),(467,12953518176),(473,1153027619828375712),(474,89070240825411),(479,108312768168068),(480,109412279795844),(481,116009349562500),(482,124805442584708),(485,55531847458889),(491,262470492258837264976979705860),(492,11953940561512800755716),(493,11953940565911115702276),(495,77379222417164391754752096),(497,1044961021390069893),(498,1031423830738346024),(499,112163609419908),(500,125357748953220),(501,15302434957),(504,179226167279687),(505,8707768532430694457440),(506,179227241136199),(507,118210990497894),(508,14362935495),(509,1071984267951915110),(510,9076870065234516426854),(515,73753182891143743201976453),(520,21762362033678585266511876),(521,7248552027),(524,74357129229057803381031049),(525,128106460422247),(526,1062946280693899397),(529,8707894637617837539461),(534,163424709612943488351884935172),(536,1785015469830959972325855796076548),(537,1783450743219552262),(539,1824016129241743426),(540,1148524020200956055),(541,112710814679172),(543,31435871632023757810442248),(544,31435318297265438485389329),(546,120407396073604),(547,129203489095812),(548,436900847076179985),(549,3837377677626752401433),(554,9003074085041038721126),(556,1783483732595408962),(557,633899053370824349284533289165),(562,1751925545827958790),(563,100067035111527),(565,1153027619761160345),(568,1765436344710070278),(569,1805968741356404742),(570,1841997538375368710),(571,1837526928123854914),(572,1769972933713297474),(573,4056937535863762914958918949142660),(575,1806001730732261442),(576,1107986675685179542),(579,9003042556543233237125),(581,1513254010118275088),(582,15638012006),(583,1751958535203815490),(585,14027432032),(586,257520848017082000808675057681),(588,14027399264),(589,114912455172192),(591,14026940512),(592,941364485729419361),(598,833265441161150488),(602,4021867644610805334082),(603,122606016749714),(605,15906611327),(609,869295894964674656),(616,128108474212454),(619,16845996116),(622,16577388646),(626,463922444504834121),(629,1049464070926041191),(631,4685909894469454659609),(635,128106594902118),(637,262470491963644309505084358662),(645,119311441666144),(646,119311441272928),(648,119310501748832),(650,15637749862),(652,119310434631777),(654,7099155351487940967603626408411166),(655,16577650790),(657,1270067323734286354),(664,17114783846),(670,4685909893919765954589),(672,905323042515001497),(679,121510732996704),(680,121509793472608),(681,121510666272865),(682,14832336993),(683,14462819345579271913478),(684,1099004218328064201),(686,15235047526),(689,9002835366218140491800),(694,16040452198),(695,122610245099616),(696,140202699612256),(697,140202699579488),(698,122609976205408),(699,140202699120736),(700,9408668240540769443993),(702,1004422578033639521),(703,1144036915529629793),(704,71335183583371458252169318),(705,141304291393633),(706,463904850170945558),(707,756693258285949060),(713,122610379333728),(714,7969961829224621981798),(715,122610378874976),(716,1031442525658071142),(717,122609573568608),(718,9445881498006969516134),(719,8707894634869326946406),(720,16617135009828138798816199331970859012),(721,109962437927015),(722,9445732885817342951520),(723,8191345279406278180960),(724,9445732885817342558304),(725,9445732885816805687392),(726,125907236135081),(727,9445723876418527690848),(731,15772000358),(735,8781442908838841098342),(738,12886179893),(739,134701919838310),(740,70125630574459423805980768),(745,50583374045252),(750,10256772556582583205911),(751,12886310965),(754,9408902454660233035878),(757,1062977070777794724),(758,1031433178601300070),(767,128106528039079),(768,633895425966095133300089233584),(769,1044961020786090148),(770,1153052360249286801),(771,77378373718302819108585624),(772,9003074083389892231270),(773,9003074083390160969830),(775,40878466949001495932560044426695204946),(776,140754603163750),(777,8781618563517892575334),(778,1099008066819752038),(781,2393487760056462351299445629517828),(782,495452590638030889),(785,129207046316134),(790,69218936178212807294337126),(791,38083524784854321131028486),(792,8781695138458540515430),(793,1031434277441839206),(794,125906229502054),(795,95119098536038),(800,77380661366798127004450918),(805,172880225866910016092428196142942741839878),(806,25087498400989216531152900),(808,163424709428498568361369796612),(809,94019519832167),(819,8449590665596907053196),(824,970583378695953333385852747782),(829,1648378493627318318),(830,1648386740300103743),(831,463901001746030614),(833,819752450236145767),(834,8449433037409784758374),(836,7933005282983690838118),(837,9076798002144061104275),(838,1044943977483362406),(839,262473817026188621641226010630),(844,9003074085041038983270),(845,783714856452989024),(846,75566940623005555088785586),(847,140754603040870),(849,1099004214770999398),(857,69826371108926),(858,4460688068079215394915491723459994948917936146),(860,163424709797464981081071755273),(863,158470228893074475671022075910),(875,100617059221606),(880,9445881521097921052768),(882,609136625364764877852272533606),(885,9224480022979698409575),(886,117653717549081),(892,463922444504809545),(893,140750441865397),(895,8560226105037402456160),(897,17113448501),(900,9224480023530461003879),(901,574464024742419781414476505113),(906,38387896309796549945917471),(907,106115221495968),(920,100059853537308),(925,574464631271698236443916009613),(926,869295894763405408),(930,140754603065566),(933,17249067104),(935,141304358510688),(936,17248559200),(937,140202632290479),(939,30529029805961730265759748),(940,14499438098204019703812),(941,14647012050793696116740),(943,14794586003383372529668),(944,1785062510947989906970636508667913),(945,180759195041015678651917811721),(946,48382739734553),(947,262470491963644302907209203716),(949,212945636025510547506212257796),(951,35667370430758769427734575),(952,3219725),(953,32039854998554296940249104),(954,1315885541293805072659735594036600373441273862),(955,1463728159052103746),(956,1153061709118423142),(957,4353927053985891147849),(958,12953460894),(960,3252503),(962,3350807),(963,3219739),(965,11879686302),(966,50033685340228),(967,3318049),(969,1153027619761234080),(970,869295345007591577),(971,11611168925),(972,3252519),(974,3219755),(979,990898032773275805),(980,3187039),(982,3219773),(986,3350845),(989,140204243271902),(990,89070240825351),(992,70125667436400930001584260),(993,3252549),(996,3252551),(997,3285319),(999,2875719),(1000,106114751766686),(1001,77379665139018312492826720),(1002,14698307716),(1003,1144036911503073377),(1007,120407396147332),(1009,3285357),(1010,1153061709118365792),(1012,900808995714924616),(1013,7932928714643804110992),(1017,9445795925764081000544),(1018,756693807639068712),(1019,97318457319579),(1023,1026909785281298532),(1025,4990007617582793217391283436707893),(1026,729668911339962396),(1027,869295894964846749),(1028,963859390498111574),(1032,89070240825428),(1034,923333042776555660),(1036,106114550341785),(1038,7416419875631530279070),(1040,108312969625746),(1042,75564984997886975089688720),(1043,810737003167514676),(1044,1153027619828375705),(1045,828762947891486873),(1050,130306759041108),(1052,864780198695960640),(1053,106114751668377),(1055,3800484182882397790244),(1056,905329639316308121),(1058,125909316288644),(1059,106115154387046),(1060,4705994452035039537439940606623880),(1062,140200082071718),(1070,729666712316706840),(1072,1153027619291373664),(1076,436897547534540832),(1078,8032096675654088038385333802631174),(1086,819744202422255670),(1089,1053962173263609884),(1092,1031430429687881812),(1094,12147392577),(1101,423386199433338905),(1103,139650124816510),(1107,9445804952206936744094),(1109,48384216432669),(1117,869295894763380832),(1118,119860459053203),(1123,1148524019999678617),(1128,4058747614810167648281),(1130,139646432976921),(1131,360328107062009881),(1134,247617327444445470081857822726),(1140,108312365498509),(1143,9445723868168767873120),(1146,76775792385398771704602750),(1148,3837377653436489867269),(1162,128657491853396),(1165,34088551882774),(1167,8412471988114417819676),(1173,9076626847213527654544),(1175,11602029752402043787644045980056605914803732529156),(1177,2023578),(1213,77380661420835825108852808),(1214,1044961021390299300),(1217,4058752127206357917737),(1222,117661167190105),(1223,15089733908562725355524),(1229,819750800968704165),(1230,1044961022799421613),(1232,463904850171019305),(1234,140750441783456),(1238,436900846807285789),(1239,105563384447004),(1240,125357748199527),(1241,9445777926758532939921),(1242,4058752127205888016406),(1245,134152768102564),(1248,5839167517),(1250,35667370430758769427669033),(1251,1004372544080232558),(1252,4685909894469522219040),(1256,3247018808627530489881),(1258,833265447134036008),(1259,1049449226176331828),(1260,53332018757661),(1267,11879653440),(1272,5839167556),(1273,70126110225834137407783044),(1274,125906430894243),(1280,869295345141883030),(1283,34088551882790),(1284,1148553160883396786),(1286,118210453495961),(1287,3691421732),(1289,8449631188646093684764),(1290,8560158544446727987336),(1295,1148519072331612310),(1296,8560118012050081652872),(1298,73753182904656193365049544),(1300,1062949029674328227),(1301,1053962173263970376),(1302,8560118009301034098824),(1304,1062977070777671843),(1305,137450900168863),(1307,98967321321512),(1309,1112518865702125732),(1311,999887088878067862),(1312,3726467505963193909283),(1313,17114218666),(1319,9076798002144061079635),(1323,51682885672982),(1326,67077457846357),(1328,6174728277),(1330,59380540940324),(1334,905319193217540233),(1335,89070979194964),(1336,14362787959),(1337,15772082349),(1341,1098984424098529433),(1342,1031430429687971993),(1343,9445602257235738886297),(1346,59380138180693),(1347,16778715290),(1348,3800358072196287201288),(1349,801734202630529170),(1350,64874877435911),(1353,40134926082070),(1358,11073396786),(1359,1148549311920652388),(1361,396356902134743065),(1362,382846103252631577),(1363,108308070072405),(1364,3579051196402905620505),(1365,118209782390937),(1366,454914145805574217),(1367,454916894853079113),(1372,797228950245154852),(1373,3579096243397449687062),(1374,7969961829224420925593),(1375,486445391383535689),(1376,414379550068875332),(1377,130300315967573),(1384,50583374045209),(1386,138001058816147),(1388,8707786535833684967581),(1389,531485236082286662),(1390,396364599655661593),(1391,436889298781052953),(1392,1153051260939010159),(1394,1416241615949024695872086655212401595296907270),(1397,752158315597078536),(1398,6612357716075587688611270137028643),(1400,414379549934395428),(1401,9003042556540749619285),(1402,55529028624425),(1404,67626139844693),(1406,53332220223570),(1409,454911946580967497),(1412,137450900267171),(1413,1130504673822130342),(1414,83019033739289),(1415,130298302627925),(1417,1053962173935091798),(1418,8523710556),(1419,139650862661685),(1420,31435650374687562276347921),(1421,30240126844950),(1425,125357748199465),(1426,396347005456244744),(1429,69826907979838),(1430,137451235827885),(1433,46731391868936),(1437,105563384447029),(1439,4353827965997123420182),(1440,553993337607725124),(1441,1031430429688012966),(1443,14832853170),(1455,121510666272797),(1456,35666780062882019517325337),(1459,14698340511),(1461,463904850171043881),(1467,14698340509),(1471,54432000311381),(1472,109961364119641),(1474,968375087236792479),(1478,609133602644441523643977244680),(1483,140203706269911),(1487,16443130010),(1489,7969961814379738636420),(1491,1053967671761666148),(1493,414377898519330841),(1494,117657945448533),(1499,73753035317191153793925252),(1500,414379549934559237),(1502,1004356049392304160),(1503,16778698906),(1505,128657491853484),(1506,999917878961684551),(1507,1098979476296278179),(1509,1053962173263904832),(1510,1053962173263806516),(1511,50583441154067),(1515,436897545118228497),(1516,2576128492272046993798200480104454),(1519,463926291654434857),(1522,14462634679850527547410),(1523,463926292661215268),(1525,436895898602283033),(1526,1053962173263822902),(1529,40877493286893997108255926470918217736),(1531,125907034874025),(1534,5905784839),(1535,436896998315237401),(1536,609121814252091692985545334792),(1540,53332421574741),(1541,98966449619076),(1543,1053962173263708200),(1544,1031423830738141212),(1549,427890345259556889),(1552,172883715516359266756832274683508545830942),(1555,58156300983702769641168045028365811742),(1556,1144013822027309182),(1559,3837233542096906035205),(1565,48380659310599),(1567,4685909893919766388768),(1571,468400752277372933),(1572,1053962173263577112),(1573,3579082729849251667985),(1577,1098984424232886436),(1578,486445941138989091),(1580,100067638698036),(1583,396339309143334929),(1585,1107991623487627430),(1586,1148524020133961894),(1590,468400752277348360),(1591,3837377657284981891077),(1592,2576168112700570624422408457125954),(1593,807172572763133262769930436646),(1594,247607957051727731906119254020),(1601,73752924623181821686513749),(1602,6571748327399539154355085660913689),(1603,100063477383175),(1604,50583441154115),(1605,99517815881782),(1608,125906229436444),(1611,13422501913),(1612,31435318265738591692202009),(1613,3579064697305511960584),(1616,396343706921345032),(1617,752698978318211617057430175752),(1618,1819489437118480400),(1619,810737003167514689),(1621,3837377679278167367685),(1622,1031425481885761709),(1625,2109588495269298967992738181750792),(1631,50583642505301),(1633,382846103252623385),(1636,499956736397221924),(1640,436899747295649815),(1641,48384216432659),(1642,8707732492637753811089),(1645,633902075020948267349203140680),(1647,53332220239957),(1650,32644834507276465109377092),(1653,572024230268117079),(1654,572024229194113079),(1655,69825297129527),(1657,14499438109751106387972),(1660,396339309344661509),(1664,38387305919409498479984711),(1665,135252279746710),(1666,1098979476296278185),(1668,16778633379),(1669,55528894382085),(1670,8707854107422362206348),(1671,212947450041573385342862540804),(1672,140204578537635),(1678,572022031244836955),(1679,33249297426088779860983830),(1684,74356907868128918665347224),(1685,486445941139406916),(1686,9003056068993060765860),(1688,436900846807261209),(1689,99511439687704),(1691,12081004609),(1694,973056536625205464232729034756),(1698,436900846605959193),(1702,436900846807162889),(1705,13423386765),(1708,125356405981249),(1710,8560158544446459527332),(1713,4353900032388126613551),(1716,207996898847158477818741964804),(1718,140200686059696),(1719,59379802636373),(1724,1026919682362613907),(1725,12080283713),(1726,47834460299289),(1732,963835197349601287),(1741,117269383594356077916061712),(1742,1026920229701976092),(1745,436897547735506969),(1748,69826908110910),(1750,1026920231715242012),(1751,69826908110942),(1752,105563317248024),(1754,3837377684775725506565),(1756,3579091737048036671505),(1757,999917328065290387),(1758,70126110225834137408020616),(1759,7342335623273948921894),(1760,1107986675685253289),(1761,99516876472360),(1762,70125077104573321095487640),(1765,70125113998062017867710609),(1771,436896996301971481),(1776,53332153114649),(1777,6510272597),(1779,3837359656632313913361),(1784,9076667379610442473622),(1785,119988322805682997972582406),(1786,67076987985997),(1787,9371972910221762240575),(1789,137453651771549),(1790,14698299549),(1793,1099007517265797284),(1796,3579064689608527888401),(1797,572024230804963375),(1799,53332220223556),(1800,572010484829167638),(1801,486445941139349577),(1802,59380406591561),(1805,1153052362061488304),(1810,531454995149824019),(1812,4686004453566807679023),(1813,864790645130338368),(1814,125357211287605),(1820,125355600715860),(1821,121508920295477),(1822,7248552021),(1827,1026930677746671685),(1828,531476438982516743),(1834,53332153114653),(1848,21103746035596512866925192324785225734),(1849,10201342041),(1850,572022030372397118),(1853,125906430894253),(1854,963869836932489302),(1855,8633995047142119637016),(1862,105565197115456),(1863,436900846807425041),(1874,99517077889064),(1875,99517076930588),(1877,328789163828871193),(1878,396361299577217041),(1879,85772108750980),(1881,531485236149411907),(1883,70124486763723117422739619),(1895,10201079832),(1903,140200686059680),(1906,468429893161033796),(1907,531481937547378695),(1912,98966314688564)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2479892 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22e424c8511011d 0x22cc3a881d1043a 0x1cd439b855b070e 0x196c03c88b10dea) (w 0x1c4c21a809310a6 0x197446286450c8e 0x18844e2421d81ea 0xb240a0423f8dea)) (q (w 0x14c435480c50d4e 0x1d2c07981970032 0x31410e88c8818b 0x197446286430cb6) (w 0x191c3228891047e 0x31603c88b101ea 0x383c1e3813f03c5 0x8fc0508019018a))) (q (q (w 0x196c03c88b11122 0x197446286450c8e 0x28c41a140c581ea 0x70c38b413f8c76) (w 0x22cc1b0837f10e6 0x31409f88af06f6 0x231404988530cb6 0x8aa049c0f50cba)) (q (w 0x8bc45c8bb703ea 0x147c05082570c62 0x93c33986750032 0x1ba4074847f0f52) (w 0xe0446287b10f56 0x4f418f88c103d2 0xba446483650e22 0x33400287510022)))) (q (q (q (w 0x14dc02188b510a6 0x153443985430a96 0x22c444886f51ade 0x394062c09300f2) (w 0x24c6b7854d10e6 0x124c2b78bc281eb 0x230428685af0b52 0x1d4400888c9027a)) (q (w 0x190c07a88af0bbe 0x21cc06281c50a6e 0x22c46b785430a9a 0x9a207ac09300f2) (w 0x218402a813d85aa 0x2dac669855707b2 0x37cc3a882390c42 0x283c2ef815f03fa))) (q (q (w 0x150c40b830115ea 0x1f0c23c854d10e6 0x22d402180f508b2 0x22443888d6f0a96) (w 0x3d604980791162 0x3d409fc0e5115d 0x35bc2a68873018a 0x4fc43940f58126)) (q (w 0x4fc00885de827f 0x21cc06280f51192 0x460498d6f0a9a 0x15342d481c510e5) (w 0x3342868d6f0a6e 0x1d2c049857305ca 0x23bc02c8e46818b 0x14dc2a689f110e6))))) (q (q (q (q (w 0x24c45980cd1ade 0x23043a5801104ba 0x1d2c53f4059818a 0x3d6008805905f2) (w 0x298429b82db05fd 0x1e445880f510a6 0x3d606288c10e96 0x1d4c429855b16c1)) (q (w 0x16407a81d303a2 0x1bd406288c1094a 0x2c5202cc0791162 0x3bc0e588730a9a) (w 0x16446480110126 0x2241f28d3680f3 0x1e445980cd000a 0x4412e80591192))) (q (q (w 0xe22008c093150a 0x1b0425480599dca 0x24e3c0810680f3 0x22ca062c4fd0021) (w 0x197c23b40cd8ea2 0x102a07ac2950e56 0xc1c3ad868f009a 0x1f24712833907ea)) (q (w 0x1cdc22c82c30cf2 0xc5ec838d0abe 0x13628186250dea 0x4209fc18b0fad) (w 0x394429414189f2 0x22bc45f80110a02 0x226002808882bf 0x3f40bb85650301)))) (q (q (q (w 0x1d6406882b2832f 0x5ec23884330f3a 0x3461808b1b140e 0x34dc439811d117d) (w 0x1f920f1c39506fa 0x1aa20f4c71f0e96 0x15f20fec9e70c7e 0x10c210ec52f0316)) (q (w 0x1140f0424f99f2 0x33cc16281f9067a 0xfc43e381a30eb2 0x8e430e8bdf1c4a) (w 0x65a0d1c6270dea 0x23ba0cbc199071e 0x16c1b8419982d2 0x3360f180cc84c3))) (q (q (w 0x3360668141117d 0x1404429819902bd 0x57e0f181410022 0x22bc0ccc35d0759) (w 0x7440af887306fe 0x504008850110a6 0x33445f81e31166 0x22e406288be8023)) (q (w 0xc6c0f540118022 0x8446d40c58e42 0xc47840219196 0x6e434d40cd92ba) (w 0x35bc1a58e0e8283 0x13e42a1827303ea 0x78e340874082bf 0x1d9a0f5c2c50edd)))))) (q (q (q (q (q (w 0x9fe25e84a9094e 0x347214fc5390979 0x3fc27d42b38abe 0xfbc13a84d30956) (w 0xedc3bb83da81ff 0x1be20f806e84eb 0x76623b81d9131d 0xb2624c848d0b91)) (q (w 0x2b9216dc4950ee5 0x109a172c4491c16 0x42019c9f30066 0x1442a42fb85e6) (w 0x1d021a5c8d90687 0x1e425e43798e3e 0x18a427f83cd1956 0x15c27f812880f3))) (q (q (w 0xf4620380108793 0x31ca1ecc6030021 0x1e0c2dd82330f96 0x192a084c1090ed6) (w 0x150c07a855f1c16 0x112423843db8dde 0x140446c43e59c16 0x1b243688df08803)) (q (w 0x189446944078226 0x6f4047440991be 0xd2e288834a883f 0x154a05bc0b70881) (w 0xa9a213c43b088a 0x28fc05442a789c6 0x110610d8010886b 0x110e433800512b9)))) (q (q (q (w 0x42228c55d0789 0x14435445f933a 0x3400a83c088fb 0x84c0084485802e) (w 0x1a6441084548427 0x11563748a3101be 0x4a2193c499064d 0x1aaa255c10109d2)) (q (w 0xfdc4b444af85fa 0xeb225cc6271646 0x20641ae84550d26 0x149c04744c98ada) (w 0x134e3a68610899b 0x33440bb81710301 0x4d20b8c565071e 0x29743d3865b0526))) (q (q (w 0x86c0f3417782d2 0x126420f41818c7a 0x107e3788ada8437 0x42271c9b30021) (w 0x2d046fa44e98cd6 0x89400844f587a6 0x13fe3028010844b 0x116a060c0c1068d)) (q (w 0x141600c845b8cd2 0x144e24c848d0dfd 0x2192292cecf10b1 0x24429cc85f09fa) (w 0x2eb443240918ea2 0x1c444e381428acb 0x1594048886f0ad7 0x24673984e10dea))))) (q (q (q (q (w 0x8fc3608afd10c9 0x1d441d745658122 0x40c3b38c4705aa 0x213c3e381cb07e2) (w 0x14fc2a6854b08f2 0x202c42d83ff16fe 0x15ee37a86c3067a 0x130420182091511)) (q (w 0x1dfc3c881070002 0x14fc2a58479091e 0x12fc1f786f50472 0x42bd885e8003) (w 0x16ec360831f10b6 0x188436182390b72 0x8fc2fd856510ca 0x188437a861d0122))) (q (q (w 0x42000c5250472 0x36c41bd809182ee 0x2154432837f109e 0x5de000823f0d76) (w 0xdfc00888bb109d 0xcbc12e83651b62 0x60bb800110aa 0x343a0bbc2d50655)) (q (w 0xc2a104c32b188e 0x25a43f287050ae6 0x17ec07b810107da 0x1b0c2d98977067a) (w 0xc2e11c86210dea 0x93a201c7df02a1 0x1cd42ad814309c2 0x1d441d7830b0322)))) (q (q (q (w 0xaec16a89690d76 0x26d408085fb0412 0x24a411f85bb1086 0x18844c182391c4a) (w 0xfc2185c90d0dea 0x141c43687c91546 0x2543d28ca2891f 0xc2c24781a9024a)) (q (w 0x3f410483970576 0x17ec2dd85b90202 0x389411f8983136a 0x1bd430e89291086) (w 0x49600082390c42 0xc2e3e68bd708e9 0x2a8a247c0951949 0xe6c5514565816a))) (q (q (w 0x3f401d8565091e 0x12c65045658576 0x1f1c3e6875908ea 0xaec07e856507e2) (w 0x188411c803b0412 0x126431c84288acb 0x2ac03684e1192e 0x1f343ac84750036)) (q (w 0x159428483f10f8e 0x16ec1f682090576 0x17ec4c1803b01fa 0x38944da8eb3047e) (w 0x8e4310825d0dea 0x260a00dc001024a 0x389411f85bb0aca 0x234400d85070bf6))))))) (q (q (q (q (q (q (w 0x26d400086f51d66 0x2582000c2390c42 0x187411f86c115fa 0x3f61df85e88037) (w 0x36bc2ad828b0869 0x335411a82bf024b 0x3dc00086f50386 0xabc3108239136a)) (q (w 0x10d600d866b05e6 0xa2c40c80071109 0x2b417982af086a 0x6c335800106fe) (w 0x115c25e88d8886b 0x1d3447182b3096a 0x20642a483af0e56 0x453e828b10ea))) (q (q (w 0x1aec30e86f51d66 0x188411f85b90d82 0x4433582f3055e 0x2f1c07e45658036) (w 0x1ba41ae80df01ce 0x8d409288e281fb 0x3f42b281c319aa 0x437a82f3055e)) (q (w 0x16c411c89b501ee 0x443358621047e 0x12f448340fd8036 0x1ba42a485e9078e) (w 0x10d407e88cd015a 0x19ac11f86c10b62 0x123a00dc01b0022 0x3f613280450576)))) (q (q (q (w 0xec07e81f50035 0x260c11c89b502f6 0x12409e401b8c42 0x49628e858e81fb) (w 0x15409287cf07e1 0x9a202ac43f0166 0x4941f88405072e 0x11cc23a87ef0f9a)) (q (w 0x8e4310839900aa 0xe0c1c3817b0076 0x8e44da86f50bf6 0x15631089830036) (w 0x9a43ad8d4d0865 0x11946cd4125988e 0x132c09282d90736 0xe0c02a82a50206))) (q (q (w 0xec0bd85bb0036 0x3acc11f85fb1306 0x8e431086f5136a 0x14ec2a384788037) (w 0x1561f887c70772 0x16342ad814312b9 0x138411f85b900aa 0x6c28184ed09f2)) (q (w 0x188421f80b30336 0xe1401f838308ea 0x140c27683f10f9a 0x188437a85fb0036) (w 0x15631089830472 0x2572059c6211305 0x40e00d84ed09f2 0x13e446c870312c9))))) (q (q (q (q (w 0x40c0a1855b0e6a 0x1aec37a801b09c2 0x241c0008889047e 0x258400d84f900aa) (w 0x15600d84f90c3a 0x17ea081c00f11b1 0x236c469812587de 0x21e44778900827b)) (q (w 0x7444d2419b82d2 0x41bf837b0336 0x188411c812500aa 0x1ac20cdc0110dea) (w 0x126431c842901fa 0x19ac0cd89390a22 0x49402a80010022 0x3f637a86210472))) (q (q (w 0x1aec2658735162d 0x1d2c33f823f0bf6 0x8e431086f50ea2 0x66c4b0423580aa) (w 0x8fc2d9823501fa 0x126431c86b081fb 0x7443a889a48337 0x154000837b1212)) (q (w 0x3f604f80fd0022 0x15411ac35d074d 0x1e2c00842a58002 0x188414485770577) (w 0x19ac5148e7c8513 0xe1c4b682890022 0x260c37482a51212 0x188411c800100aa)))) (q (q (q (w 0x24241c3896c8513 0x260c14487510e96 0x42144c0550c42 0x18744b442d98e7a) (w 0xa2607e88db0512 0x3f4152861d11bd 0xf1c2e988d885e7 0x126419384210a6e)) (q (w 0xa9409e89d70a22 0x1bd417985cb0ea2 0x15400082390c42 0x4f614480fd013e) (w 0x3f40008ef11199 0xe1c4b242a5827a 0x3c483874b0166 0x18e421083c713e2))) (q (q (w 0xa2404f80550932 0x12da179c2a5027a 0x25ec5df80e501be 0xe1c4a1874b0e3e) (w 0x15400089010166 0x1bd43108239024a 0xc9c28882f2864f 0xa2402a8001054a)) (q (w 0x15dc0b142a5827a 0xa2c0de821b0b5e 0x1c7c0088bbf06e2 0x12646fb874b061e) (w 0x237c49f890d0a22 0x4f415280b30c3a 0xcbc07e8289024a 0x411c86210dea)))))) (q (q (q (q (q (w 0x1d440f240fd80aa 0x1cd41bd891103a2 0x1aec2ad85730aea 0x143437a823f0286) (w 0x496000805501fa 0x2cc1c381e911c5 0x4f6092805501fa 0x15aa0b1c0550ea1)) (q (w 0x15407e850d0dea 0x11745e642898002 0x16a4047871b0e3a 0xa2447185730fca) (w 0x74409280fd0a1a 0x23340b1800100aa 0x50a092c125027a 0x15cc0a1413d8a1a))) (q (q (w 0x402a80fd0a1a 0x15409e80fc8287 0x222448340fd8002 0x4f64b28961070e) (w 0xdf444781170021 0x1aec39a8143024a 0x45e37a855b047e 0x24441ae89f51851)) (q (w 0x1cd44bb813d022e 0x437a823f0d76 0x50c30e80b3024a 0x11da000c0fd0ab6) (w 0x2ce25385dd0f0a 0x21844278101110d 0x1d142b985770fa2 0x3a3c65940fd8e9e)))) (q (q (q (w 0xef42fc411780a2 0x2d413441258772 0x2be35f80af016b 0x215209ec8c70021) (w 0x15d40f241438802 0xafc58b41638ea2 0xa261568010847f 0xa9616182c5140d)) (q (w 0x42145c28b0021 0x7402e417382e6 0x7613985431666 0x1c2a02eca290021) (w 0xa0a156c9d107da 0x26842c280f7178a 0xafe17880108507 0x4210bc2170021))) (q (q (w 0xbb400842c385de 0x89e113801085db 0x42111c2230021 0x86400842118422) (w 0xbbe33680108433 0x42178c6650021 0xabc00842b5856a 0xbce3378010855f)) (q (w 0x4203dc07b0021 0xac400840818102 0xbae17580108563 0x42146c28d0021) (w 0xa3c008407d80fa 0xb861708010851f 0x42171c2e30021 0xa6c00842f585ea))))) (q (q (q (q (w 0xaa615480108537 0x42151c2a30021 0x2884008407780ee 0xe0e50a8010864f) (w 0x421c2cb2d0021 0x29cc008439795b2 0x4d609a80108733 0x421cdc7950021)) (q (w 0x32b400843bd917a 0x101668280108803 0x421d9c3b30021 0x199c0084435934a) (w 0x11766848010887f 0x421f1c3e30021 0x1e5c008441d883a 0x11ce40a801088cb))) (q (q (w 0x4223ac6a30021 0x150400844cb9cf6 0x15062d680108a3b 0x4216fc2df0021) (w 0x8f400841f183e2 0x15963198010847b 0x42023c0470021 0x1c008456b8c6a)) (q (w 0x15ee2db8010800f 0x42149c2930021 0x2f1c00845898c6e 0x9e01380108b1b) (w 0x422c7c59f0021 0x4bc008459f9612 0x16b64148010825f 0x422dbc7a70021)))) (q (q (q (w 0x63c008419f833e 0x1d603a8010831f 0x422ddc8f50021 0x20d4008415782ae) (w 0x172645380108b7b 0x420adc15b0021 0x184008426f84de 0x6060c0801080c3)) (q (w 0x2082008c0fd0021 0x11f448640fd8422 0xb3e167885c88fb 0x13ba2e9c015001a) (w 0x11f44b044ef8342 0x176632d8c5488fb 0x2394478800510ad 0x39472a88048bbb))) (q (q (w 0x89457945df9022 0x29ec41c45ef878a 0x1a2460745f186fa 0x5aa2f9c6270c32) (w 0x2be402185cf02ea 0x370c6b78e0f1956 0x13e43de83b50be2 0x1ffc2f986f50a8a)) (q (w 0x143c55e887d0bde 0x204440285df1012 0x11141e083c301ca 0x1fa421d8447077e) (w 0x10ee6688108876b 0x189c1e684fd0711 0x174e00b85d2888f 0x227c2efc23f11c5)))))))) (q (q (q (q (q (q (q (w 0x78e38d81e28bdf 0xc541b981890dd5 0x217c00289388313 0x8ec11988948be3) (w 0x17ce1778c0e8467 0xaba075c02b01d5 0x371414045fd8516 0xa0617c863b06aa)) (q (w 0x18e44bb83d30ee9 0x1264164842b0c42 0x12435b83c70a16 0x12fc262896d1286) (w 0x15344e08aa5025a 0x22b428089311096 0xf4e11f88e3113e 0x56e002815b1221))) (q (q (w 0x25941e98603911e 0x1af425e896487a7 0x23e225ec72b089e 0x181631381a30472) (w 0x2fac143c2871221 0x14841e98965000a 0xf4c283853b0b16 0x1e40fc82da8a43)) (q (w 0x32142a185070c4e 0x150c2c88bcf0ece 0x11643e1896519f2 0x22b4498884b0a42) (w 0x238c1e98507113e 0x314c47d42db847e 0x1ba4112856b0036 0xa5439589770c8a)))) (q (q (q (w 0x1448885430e26 0xf4c283889f115a 0x6e4b2823f11c6 0x151c2c884530979) (w 0x6c16d83d30a0e 0xd3c26e8bf28037 0x194421988fb046e 0x22b4636875b04d2)) (q (w 0xb6e4258931113e 0x18ac16d819d0c05 0x22b45e78bb900ae 0x14dc11f88e3113e) (w 0x5bc16a89650a02 0x6c46a89110efa 0x25b428583de82df 0x12640ad888f1afa))) (q (q (w 0x1d443be816f1286 0x5be4b288d51222 0x1d444a184e90335 0x5be0b788d51222) (w 0x1b042b58d63091d 0x67416d84bf0d6e 0x244400d884b0326 0x15c2808bb9179e)) (q (w 0x67644f88ad0c56 0x238c4b2816f0c06 0x5be29b88d5047e 0x6c0c88d7d19b5) (w 0x14488875102de 0xdfc471416f8c06 0x180c2a6816f033a 0x25920b7c965000a))))) (q (q (q (q (w 0x1e466d419d82b6 0x24c4425854d1afa 0x24443a889770322 0x5bc2f788ad11aa) (w 0x67444789650036 0xb6e3a886fa833b 0x23ec4b681a30fa5 0x56c44782db1afa)) (q (w 0x140465580791286 0x212c0ce853712ca 0x1d444bb86271262 0x17bc45688d51222) (w 0xa1a0adc5df02de 0x6c0ad81ab0342 0x2f431c84a08037 0x1ab435482b508c2))) (q (q (w 0x894274874d05f6 0x2f41b389ba817b 0x15ac11280550ce6 0xcbc12e81230dd2) (w 0x2f40028d7a817b 0xdfc466415b8036 0x2f40ad80ad02df 0x642f2415b8036)) (q (w 0x68e174887e833b 0x7d41e38a3b06f1 0x68c02b822b081e 0x1aa424186391b46) (w 0x188411c86730d5a 0x1d3417d819d00aa 0x13a405e836502b6 0xcbc12e801b0246)))) (q (q (q (w 0x48c30340bd8a0e 0x1e8a0adc32f04ba 0x12c16e81e11a7a 0x99c02282650072) (w 0x8e437a81251992 0x5fc102419d8c42 0x82408084cf0b0a 0x494025826318ea)) (q (w 0x17e418386c51c4a 0x3822025c2390d86 0xc2c24783f10202 0x12c64d8269057a) (w 0x12e11c86c30bf2 0x18bc0c8855b022d 0x5ec16283af0e8a 0xe5402589a1067a))) (q (q (w 0x210a025c6730472 0x12a01fc03f17be 0x6c3a6815b063e 0xfc310805505f6) (w 0x1282025c5070dea 0x123c3578e1b0156 0xcac2758c9b057a 0x8e412e83ff00ae)) (q (w 0x12c0ce40ab8ce6 0x141c02a803f0156 0xbec00d874d072a 0x3400a87c0807f) (w 0x1c746888415082e 0x16743208e1b03c6 0x3cc3a6848d09a6 0x14c41bc404b8a62)))))) (q (q (q (q (q (w 0xfc055c0f30e9a 0x155a01fc0bd0036 0x382c1c840bd8556 0x73208bce750abe) (w 0x7c20adc39b062a 0xa4c17882ef1cfe 0x68e17d80070386 0x196c158802d055d)) (q (w 0x8fc388888514ba 0x53c3a9845d088a 0xdfc17d852f0e46 0x2064145837503a2) (w 0xe7c2ff86aa805b 0x137c28780410ada 0x1cc400188870d16 0x4fc36984611be2))) (q (q (w 0xdc423982ef047e 0x3641de80db1486 0xdd40168151063a 0x74440c81bb0516) (w 0xb61bf82fb072a 0xb406cc0071109 0x1b445cf402d86fe 0x3661bf80d881b7)) (q (w 0x271a09fc0fb10e1 0x7444241ab8e22 0x213c12e80d90322 0xb7a0ddc37f005a) (w 0x8640dd81d301d6 0x2406c802d063e 0x222c32d813e8013 0xdaa06cc37f09d2)))) (q (q (q (w 0x117406c80090fbe 0xbc417788830e46 0x2eac497400986fe 0x1c5423c83e50116) (w 0x116418182f70a0e 0x34411d867a8117 0x2543ac83911002 0xacc16283e50892)) (q (w 0x1c540458e750abe 0x123a045c2f70a0e 0x12241158eab0572 0xd5c329884c812b) (w 0x692068c71f0682 0x1bac0c48119096e 0x1c7c543870701a2 0x442808bd681a3))) (q (q (w 0x5ec317802d109e 0x19fc5b58673054a 0x223c06888770002 0x3464388395101e) (w 0x213c1b28d45074d 0x1ccc0038191005a 0xc7c43b800116d6 0x54206cc0d110e2)) (q (w 0x15640c182af1af2 0x194c441837505de 0xd3436d86cb0e46 0x3ae1cc83150dd6) (w 0xe144438de103a5 0x21fc07586d30e1a 0x6440938aa301ee 0x21c418f82fb000e))))) (q (q (q (q (w 0x2722075c50101b2 0x221c0c8854309f2 0x213c506839b03a2 0x34606880d901d6) (w 0x283c0fa8009055d 0xbac1458a0110ee 0x644280812701ee 0x3440b9802d109e)) (q (w 0x2400e81d28013 0x5cc0c8802d109e 0x221a004c0d104ba 0x156c2b9801114ae) (w 0x74c43b87530d0e 0xbec1d383af069e 0x1d3c0048875027a 0x21dc01f884e8023))) (q (q (w 0xd6c1a7835d10e2 0x223c008800910ea 0x223c01f801081a3 0x2ec03784da81b3) (w 0x9e413d80d30836 0xad420e8467100a 0x128c32d8705055e 0x2b4425f8d6f110e)) (q (w 0x21d417582170016 0x34427c85430012 0x223c008832f0246 0x3192005c0d910e2) (w 0x21dc1868a1f0872 0x2443a800b01a2 0x20ec6b6400b911e 0x213c068888f1dbe)))) (q (q (q (w 0x39c402400b8016 0x2012008c9f501be 0x39c17d80df00ba 0x1be32d800910ea) (w 0x10dc3d983950701 0x1404004887b0086 0x1bc32e865f109e 0xad4015880480df)) (q (w 0xbec2008c910626 0x2b5454340d193ea 0x1bc068888a81b3 0x1be32d800910ea) (w 0x2c3888a5d074d 0x1ed423b406f80de 0x152c29f838101a3 0xb1c23f40eb962a))) (q (q (w 0xf34302411990f6 0x464217878d0cc2 0x5941c087b10fc6 0x433a80eb0a02) (w 0x213c1ad8871101e 0x21d41a7887706ba 0xe54004800b00de 0xb0c02e400990f6)) (q (w 0x2e07380df100a 0x117407385790805 0x21d41a98bbf01be 0x196c005406f8e3e) (w 0x5d4021816a8017 0x1c9c37885b31b6a 0x320a075c6210e52 0x89407380df1426))))))) (q (q (q (q (q (q (w 0x1bc43b41198dd2 0x222c04480eb111e 0x21c443d880f0232 0x213c1bd88750016) (w 0x3ae0048879000a 0x172c04481e9111d 0x17434181f28233 0x37c40285c3051a)) (q (w 0x89426580e706a6 0xc3c00581191116 0x14427837b10ea 0x13e432d800910f2) (w 0x2e07584e7110e 0xa0c1c38b97111d 0x433986210de2 0x15cc677888e81d7))) (q (q (w 0x147443841198ab6 0x2aac43b811901d6 0x14427850d10ea 0x304209fc00910f2) (w 0x213c286811901d6 0x21fc55f888b000a 0x3ae00488790016 0x1ba4075856310ed)) (q (w 0x4fc43f8abf1116 0x2443c8005109e 0x223a075c8750016 0x213c1a9818f00de) (w 0x21d40048879000a 0x37c22e880480df 0x223c38f887501ce 0x221c03788770262)))) (q (q (q (w 0x21e4002884f01d6 0xdec0058e3d0012 0x1fca004c00910f2 0x9c054400b8586) (w 0x9e0a687df05ce 0x147c4478165110d 0x1ca4578406f8a62 0x1712075c50104be)) (q (w 0x4c64278119805a 0x974445891f01d6 0x1a6411e81d2827f 0x9cc1e3800709d2) (w 0x1428084c110f2 0x643628119109e 0xad20a6c3210012 0xbec3a884e311d2))) (q (q (w 0x213c002887902be 0x7d41ec84e90232 0x2409f8019029a 0x1d442898434827f) (w 0x1443c815f029b 0x222c098887f0012 0x4fc30b86270c56 0x4fe004856a8263)) (q (w 0xca42b884ff1105 0x3cc298874b0ef2 0x28220afc71f0af6 0x223c18780f30a62) (w 0x21e409f80090112 0xfa20b5c13110ea 0x11bc15a848d006a 0xbd424b807b0d56))))) (q (q (q (q (w 0xa2c054418385de 0x1eec1b983710316 0x15540b588830306 0x15ec38f830f02be) (w 0x224447853101e6 0x21d40048879027e 0x1e443f413f8262 0x203c09e804b109e)) (q (w 0x150c12e800910f6 0xf34707404b85f6 0x57e3da8380827b 0x1c44377871507b6) (w 0x21ec407804b111e 0xf2c2a184f9072a 0x12e0988875027e 0xd740c88aa5109d))) (q (q (w 0x5ae3a883a7075e 0x5ac43f8513075d 0x12c17d87510012 0x12e09f813110ea) (w 0x184434f871d1105 0x441148eae82d7 0xc341a783471376 0x4600486e909ba)) (q (w 0x21fc0fa822b109d 0x19a4305861508aa 0xdc429987211106 0x974117805b06ea) (w 0x62618780190dd2 0x213c11583350791 0x19cc26481f50e6e 0x166412b887f1a5a)))) (q (q (q (w 0x1bc0b288870312 0x1c44377801110ee 0x2400c86e90142 0x1d34282816a8023) (w 0x1ba4008888f01e6 0x4fc025888b0142 0x4609888750012 0x74c2b6828b0b7d)) (q (w 0xe9c1ad887502e6 0x4443882f90012 0x740c881348097 0xad405d8824803b) (w 0x85c19386cb0b8e 0x2428a830f080a 0x21c41ad865b05f2 0x74037c8750022))) (q (q (w 0xbe41ca804b14ba 0x12e388801110e2 0x1c4452e802d00dd 0xd84261804b109e) (w 0x21c417c804b109e 0x1d341bc402d8022 0xb4055888e8097 0x37c402402d8012)) (q (w 0x145400982c300c2 0x14427835f0012 0x44438802d10f2 0x4e60880888013) (w 0x440098009111d 0xb443c8005109e 0x2408c88748013 0xb443c8005109e)))))) (q (q (q (q (q (w 0x91c08687c08013 0x602008c4f700d6 0x13a430a401385d6 0xb9c03d82b4805b) (w 0x53c0a580a9077a 0xc741b883730516 0x1ee32d82ae80df 0xeba004c0091109)) (q (w 0x74c21a40ab83a6 0x224a098c7510177 0x4fe1ca836113aa 0x2200dc01b10dd) (w 0x25941ca837d023a 0x52e0e58008823b 0x1b2c2cf8c290035 0x6c1ae85bb0da2))) (q (q (w 0x6e2ef811d1222 0x46287851f0021 0x2208ec1f7141d 0x1b8400d414f838a) (w 0x5ae00288a282cb 0x156c0d2417390a2 0x1c7c75280091a62 0x1fd20c0c8510a0e)) (q (w 0x60444b41898b86 0x2bcc451417382e6 0x337c4514181864a 0x1c1445288510a0e) (w 0x7c451417382e6 0x225c2b08c53112a 0x204c44c837d1a62 0x69637485cb0a0e)))) (q (q (q (w 0x60407480e10311 0x1ba442881a50012 0x12240264181864a 0x5ae0b588968313) (w 0x3ab43b941a5869e 0xa5432f81898312 0x368c2a4853d162a 0x226475381a11a62)) (q (w 0x141c45487111026 0x6c0c081a5112a 0xb7a0b9c85102e6 0x2b444b41818432) (w 0x6ee17b8c58834b 0x1aca0e2ce3b1199 0x382c33c86bb03d6 0x2daa04ccc870132))) (q (q (w 0x5c402a80990e66 0x26618d8a6e80ab 0xe540b485b70269 0xc3c41381c30132) (w 0x26618d80e3063a 0x26441c830f194d 0x26618e80e30636 0x24020b8c4431211)) (q (w 0xf0412241cd8be2 0x3400a85d3181e 0xdfc46541e1802e 0x186431088a883c7) (w 0x7ae27e8aac83d3 0x234a0f8c5010dd9 0x215a102c8df1c26 0x82647888f31afa))))) (q (q (q (q (w 0x11a10cc3e107a1 0x22114c28b03a6 0x11940d8423b86fe 0x1c4467541b18012) (w 0x3b3c1bd81b0847f 0x34320d8c00506fa 0x98410342638102 0xe5a139c6cd0d96)) (q (w 0x147c10386e500b6 0x15746d642798cb6 0x246fe8ba704f2 0x1c4452e830f0c46) (w 0x25a44948843003e 0x2213cc8f70006 0x38400440e581ca 0xa0e24e84ae81c3))) (q (q (w 0x98a143cb770011 0x244004426387ba 0x72e0e5823a8123 0x37ec06d82190fa9) (w 0x13a405087230292 0x241318bcb0012 0x714466837f09d2 0xdfc0d2423b8af6)) (q (w 0xa4e2a484ee84c7 0x46609181a30231 0x68e285856f011d 0x16b2155c7510fa5) (w 0x2b0c03a42b386ba 0x2a2c0f687ff0446 0x318c1a38071100e 0xc5417e809b069e)))) (q (q (q (w 0xdfc04841ed8e1a 0x72e0e580068123 0x1c4404842bd9c5a 0x37cc0224091872a) (w 0x2441c9862f0f72 0x2dac0bd82c5179e 0xaf427c85430cfe 0x24a4000823903d2)) (q (w 0x38b41ca825d1086 0x244025801a808b 0x24400d8531153e 0x11671680450396) (w 0x6a025c6df1615 0x1d2c00d41cb8ae6 0xdec44688d8857b 0xb761bf88d8858b))) (q (q (w 0x207a0d8c1b10589 0xee01d803d1636 0xd3c18680c118c5 0xdf404c80088183) (w 0x46c2ba84d88133 0x15c400d411b8e1a 0x5060a0800885d3 0x4cc2f684c707f1)) (q (w 0xbde16289068267 0x1c2044c0890589 0x88421143038e1a 0x43628f810c8443) (w 0x25f2185c3571055 0x18ec10f43258c72 0xca617c83f2843f 0x75a195c6210971))))))))) (q (q (q (q (q (q (q (q (w 0x142455141d78e46 0x94626882508683 0xa7a166c34f0599 0xeec059429f894e) (w 0x86e288821a8167 0x1dea1b3c3b707ad 0x152c27a436b8dfa 0xa06085828086f3)) (q (w 0xca1cbc38d1c51 0x1bbc39a403380ce 0x1fe37e807e80cf 0x65219fc701067d) (w 0x322413f419597fa 0x3fe72480fe84ff 0x6a1cfc71f0035 0x1c1400d43bb8e0e))) (q (q (w 0xf0638d801a877b 0x6a1e4c71d0035 0x1d3400d43d18a62 0x3ce079801a87a7) (w 0x6a1ebc6810035 0x1d3c00d43db8d0e 0xfa62bb801a87cb 0x6a1f9c7450035)) (q (w 0x1d0c00d44038e82 0x105639f801a880b 0x25a00dc7490035 0x1cb42bf40978e5a) (w 0x106e3968582882f 0x220a3c1470011 0x514004415d82ba 0x5860b08008828b)))) (q (q (q (w 0x220a4c1490011 0x37400440818102 0x70e0e1800881bb 0x220e0c1c10011) (w 0x3a400441c7838e 0x38e071800881d3 0x2203ec07d0011 0x6dc004407780ee)) (q (w 0x6d60da8008836f 0x22211c54f0011 0x724004442f8aa2 0x6e60dc80088393) (w 0x542004c16d0011 0x54c041415182a6 0x5b60a985548107 0xdaa0a9c15303a9))) (q (q (w 0x75633980f30b66 0x17221b5c3db0805 0x108c2d5443785e2 0x6e405444398392) (w 0x72c272890888a7 0x38441c44558ab6 0xe7c1b9446181d2 0x7ce36d81f288cb)) (q (w 0x2a40e4849b018d 0x20e4031807d0302 0x5140a382e708ba 0x31a0c0c6cb01b6) (w 0x1d940ca447380ee 0x2bc224bc42d1236 0x63420b40a7814e 0x13cc205418d89b6))))) (q (q (q (q (w 0xa6c1ba441787de 0x1234082449b8012 0x16ac0dc82ba820b 0x1dc00444a18d62) (w 0x7ce0f9845c894f 0x20641b244af851a 0x100a25bc3ab075e 0x3cc1e984b987a2)) (q (w 0x121409b44bd873e 0xf4436d83c90782 0x1b4c36c82608993 0x1234215426189ba) (w 0xeec202442b8932 0x139c1168908899f 0x1d44188422d89c2 0xf241e08ba68623))) (q (q (w 0x134e2e98bca89a3 0xb6226cc3db07e5 0x13345af42d983a6 0x11a419380e50276) (w 0x6f434a86930d22 0xc9e58a80f28277 0x196c29b813b04b2 0x229403f889c8277)) (q (w 0x2afc47b407f9152 0x362403f800111d6 0x29c458a80f30b46 0x13842868511001e) (w 0x63c079407f8ce6 0x2fb46078bcb0002 0x14dc03f808f0a4e 0x1a4c33984690cb6)))) (q (q (q (w 0x8d427486950c9e 0x63e10b827a80ff 0x1a440de813b00fe 0x2c541ed407f8d2e) (w 0x196c29b807f0277 0x214430e80f280ff 0x8d633980050112 0x8d444b8001064d)) (q (w 0xb6400785dd08fa 0x19cc32d85370276 0x4ee03f84e90d26 0x19cc58a820f01e5) (w 0xb642ee847d0dea 0x4ec0c7822f05a2 0x1a4432d853700fe 0x133a03fc4e90d2e))) (q (q (w 0x134c293852b162a 0x1a4c234865b0a6e 0x8b46b7413b8c9e 0x2f2c2938529001e) (w 0x1a4c234865b0a6e 0x63e03f813b0c9e 0x23c29386011455 0x35ba107c4e109fa)) (q (w 0xf6c0de820f0a6e 0x11a432d800f0112 0x1a5c32786930d22 0x13a403f813b0d2a) (w 0x1fe03f82db031e 0x216409dc5011add 0x134c211800f06fa 0x1a4c234865b0a6e)))))) (q (q (q (q (q (w 0x14dc193418f8c9e 0x14b45df420f8cb6 0x8b62348b5f0a56 0x108c5f68001181d) (w 0x19cc234820f045a 0x63c1af83530c9e 0x442b407f80fe 0xf6c055418f895a)) (q (w 0x196c29b8b150157 0x1fe03f86970d26 0x217a107c35d0985 0xff2116cc9709fa) (w 0x121400b8015078a 0x13640e94235801a 0x100a12cc7510b2e 0xef420a42d98776))) (q (q (w 0xdfc21143278396 0xff608185bd06bf 0x105632d853719ca 0xaf420a83cd07f9) (w 0x23c34a83f287fb 0x257417b81d10396 0x325c27884fd10ca 0xff615e83fd09c2)) (q (w 0x10561e483c11455 0x1fc515835f11a5 0x13361fe84690c9e 0xc9c49d80371271) (w 0xaf42348415099a 0x132425c403787fa 0xdc30b89b101e6 0x25a201bc2bd08d2)))) (q (q (q (w 0xaf429b832714c2 0x11a401b84d112c2 0x2e9c1af88de87fb 0xdc1fe864f00fe) (w 0xfca01bc4e908d2 0x156c1f9435f8a4e 0x72c1f943fd8df2 0x10842c983f2882b)) (q (w 0x121400b8015077e 0x11a433186390646 0xc8e01b8499057a 0x108417d851109a5) (w 0xefc24284990d5e 0x3600b8015001a 0x7fc5e68a61001d 0x11a432d853714ca))) (q (q (w 0x34246863f181e 0xdc15e8469174e 0xfca006c2f10646 0xbc4589401787d2) (w 0xaf41af8469001a 0x5a2006c2bd082a 0x2f3428889150ba6 0x126415e84690c02)) (q (w 0x1a5c3278691006e 0x236a191c00d00fe 0x14dc0b4835f94c2 0x11a41bf810288d3) (w 0x12640e282590346 0xdc191842300fe 0x108c1be82bd001a 0x14162400d8646))))) (q (q (q (q (w 0x12ec00640379d9e 0x1fe1068eb6801b 0xd9a0d1c31511ed 0x9dc6e0420d889e) (w 0xdc212cc3150492 0xf4c20142778516 0xf4c1d842c581e6 0xbcc03a42fd85fa)) (q (w 0xc9c1fc42f3844e 0x3cc2014323826e 0xc7418d88268763 0x11a61f8841e8637) (w 0xb12242c1cb0809 0x12e61e880f30992 0x41a172c71505c9 0x1f1c3e68cf30f0a))) (q (q (w 0xbc41778bcc8977 0x13ec05c8c2e899b 0x235c20b844f04ea 0x232c140889300ae) (w 0x40446f85b90582 0x107c2fa85fb1b52 0x19c2b485671a3e 0x206c467861f07de)) (q (w 0x2e646987110dde 0xfc213ac14506e5 0x39423e42818976 0xfc61cf82768583) (w 0xb0213ac39f04e9 0x2432160c39506fa 0x20a20bc2c1074e 0x71c054444f88da)))) (q (q (q (w 0x2584519801f08db 0x210c4dd86cb047a 0xc3c160890d1252 0x258400f8d9c88fb) (w 0xc1d9847d0446 0xb0448689291086 0x61447b43b3882e 0x616160890d0766)) (q (w 0x1192060c3bb0181 0xeb417087f7061e 0x614160890d0756 0xece70d84b8830b) (w 0xf7c000877d15c1 0xf7e24c850b0556 0xb0420bc7511219 0x514054447d830a))) (q (q (w 0x123413944b986e6 0x375c00f896084e7 0x11f449488431b5a 0x26ec365845c88fb) (w 0x11f623e821108fa 0x61416083d31219 0x1ffc06a80d88977 0xc423e88f70422)) (q (w 0x8f40f687ea81b3 0x1c441868ad112d2 0x23dc160890d18a6 0x12ec4b0854308fa) (w 0x24340c2875101b2 0x8c43b340d98582 0x100c1de821c830b 0xeba0f6c39f07e6))))))) (q (q (q (q (q (q (w 0x9d43be80a9038e 0xfc223ec30f07e2 0x52c0f244bb861e 0x407944d1828a) (w 0x166c35644d98ce6 0x157c17244db875e 0x258226fc7110a76 0x15bc5d344e38a02)) (q (w 0x3417882ef0b4a 0x23dc24c850b07be 0x1d441ad88a9069e 0x24fa1efc2c1121a) (w 0xd6c45483df0682 0xb04486819101b2 0xd0456e89688683 0x1d441d7819109c6))) (q (q (w 0xbec06c834f11ee 0x123a1a0c2c1121a 0x2f43264397872e 0x59a05ecbd715fa) (w 0x141c5eb41678352 0x3641a0835b1152 0x25821efc2c1121a 0xe5c2838c2f1c1e)) (q (w 0x22a401f819707be 0x23dc37a834106b6 0xb0406c890d069e 0x237405e43df9086) (w 0x141c18f884312c2 0xd0401f892907be 0xd3c47b835b1152 0x2f6160890d01b2)))) (q (q (q (w 0xc195827912c1 0x7a44548b230c2e 0x23dc1a0835b017a 0xb0448680d9069e) (w 0xd041ad88a9007e 0x243406c834f11ee 0xf4c15940bd8582 0x243405e886b01b3)) (q (w 0x70c1d641e98582 0xb0417d890c84f3 0x37c02e87fe8567 0x1c440738a5d0cb6) (w 0xacc10781e912c2 0x2f443582c1121a 0x16842168a92817b 0xcfc02b84aa83d3))) (q (q (w 0x1d8c135420f8602 0xb060a483728567 0xa8c1ba432b8da2 0x1df2151c1490012) (w 0x79219fc3af07d2 0x2042178009028a 0x52c3918721174e 0x12e402281a283cb)) (q (w 0xbac15f82e11152 0x243405e88df075e 0x52c0f28961008b 0x2f46ac41a3921a) (w 0x237c1bd81a283cb 0x51424d41a3817a 0x68e20b81a285c3 0xd0617583550751))))) (q (q (q (q (w 0x1ea0d1c1e50345 0x2eac09d828b03ea 0x6dc435877d0152 0xe7c02281c3038e) (w 0x25842a180bd11be 0x24341e981a3121a 0x38c06e8426808b 0xdd4146829b0012)) (q (w 0x70c1d4877d028a 0x2f404888de8277 0x24340d18961008a 0x11605e88df06f6) (w 0x11405e837f11bd 0x2f61f4821a808b 0xc6426781cb023d 0x92450083450096))) (q (q (w 0x42c1dd81bf03a6 0xf943c983e506aa 0x47e32d83288097 0x68e1e9848d0765) (w 0x1620f2c39f06d5 0x16636084a91b6a 0x2a210dc0e51199 0x234a14dc4bb04ea)) (q (w 0x81218cc37b06de 0x114313831903fe 0xc661cf82d8840b 0x16c4193825304d9) (w 0xf441cf845d03ca 0x234c1e6883f0bb6 0x136419782bd06f6 0x1c9413f426d8c4e)))) (q (q (q (w 0x234c22384fd02ea 0x8040fc88cf1036 0x9b40ff85d50ba2 0x7e632f865d0dea) (w 0x232c5f380f30631 0x80615e837b11a6 0x234c27e80591605 0x7fc2ea88cf1036)) (q (w 0x189c10281f90402 0x13fc11a41f9808a 0x15ec14d825302ca 0x12ec1cf845d0632) (w 0x3cc1e882bd061e 0x127c17a86b082cb 0xc3c0b2829b09d6 0x3940fc4165857a))) (q (q (w 0x29b423980a883f3 0xfa415d85c907b6 0x12642d7808f001a 0x53c15e81f90a22) (w 0x59451b41f9935e 0x11444e8e150cb6 0x17220b2c1f9135e 0x10bc00681e107ae)) (q (w 0x23c2d783e905d2 0x59428882bd0932 0xbdc4d7814f03f2 0x78622e846082cb) (w 0xbbc5e541f9873e 0xba41ed84370b92 0x7fc22582f68403 0x59442c80450c4e)))))) (q (q (q (q (q (w 0x72425d80a8840b 0x7e446642358372 0xb3a102c20504a7 0x5c21b426d81d2) (w 0x2b041e685f10932 0xf5c1938443175a 0x108c21785d30782 0xb3a00bc2bd0a6e)) (q (w 0x129c06380d5004a 0xa6c15d8077093e 0xc3c1cf845d04ea 0x5c1bd8855046a) (w 0x11410282f7000a 0x5ac428401782ca 0x5e00b8165018f 0xfca06ac51105ad))) (q (q (w 0x23920b2c1cb09b2 0x5c0b781651556 0x2f605180bc82cb 0xf6c079809f02f1) (w 0x3424c80bd0b92 0xf1c1e689010a22 0x59448484e71582 0x5c17b854d008a)) (q (w 0x6f41ed841482cb 0x5e60e5850d0b52 0x2f42d282010379 0x2404288849901aa) (w 0x24242738ac1079a 0x1534022816502f2 0x2f615e801705ee 0x49c25f80f7149d)))) (q (q (q (w 0x240424c808f0322 0x242447e882300f2 0x2404285850114c2 0xef447e882300f2) (w 0xaf453089090396 0xf5c19340d58a9a 0x35417b41658782 0x11405e8859002e)) (q (w 0x356177846e817b 0x2f400bc37d002d 0x2f400b8896817b 0x10e422985aa802f) (w 0xbbc1ed8bcb05d2 0x126400586af05e2 0x216405289010c7e 0xbdc46681c51676))) (q (q (w 0xc3c14d40bd93ce 0x1140fc80bc82f3 0x7aa05ec2bd002e 0x142c48441bd8a9a) (w 0x2f2c1748a610b4a 0x2c00682f105de 0x1140de89010932 0xbdc05e854d002e)) (q (w 0x113c144400b857a 0x101205ec0e7055e 0xe7c20241f985d2 0x8160e583bd0403) (w 0x53c03b80650415 0xfc405440658586 0x38c18d420b84ea 0x394032837b0416))))) (q (q (q (q (w 0x196c70a406586fa 0x1dc04382b50be2 0x85c16181790392 0xdf4002837b10aa) (w 0x5c005806505ee 0x12ec098400b808a 0xf940e8846a802f 0x21e1f2843480cb)) (q (w 0x72600581798296 0x74411ac37f10a9 0x21e0e4800b010e 0x6620e4c37f1125) (w 0x31220ccc3e503a2 0x136c17482f105de 0xf9426c82fb07e6 0x2c043819910a2))) (q (q (w 0xd641ab8730810f 0x9d600583e5072a 0x9d41bf83111195 0xeba0ccc00b0332) (w 0xbec1bf82758296 0x2c1f280c110aa 0x21e043819910ae 0xc2c12a83171be1)) (q (w 0x72c0f8410f821e 0x32242ec824e8333 0x40c2a684d909b6 0x2bd40cc862707ca) (w 0x74c15b819104ea 0xf941f4877d075e 0x10dc1778bec8333 0x166c0cc83db0b92)))) (q (q (q (w 0xba43be83af03a6 0x2ea0ccc3e507d2 0xf940cc83f307b6 0xcfa05dc0450016) (w 0x7940e9419987ca 0x21c05d83bb0332 0xd7a0ccc00b07ca 0x14dc27581030a16)) (q (w 0x74c2d586b1011e 0xf6c07982ef0926 0x30413a837f179a 0x133c1e083c907e6) (w 0xbec00583e50176 0x21e043800b0332 0xf6c2e484370be5 0xfa41f281d30b36))) (q (q (w 0xbec1f283af05d2 0x2ac1f9408f8016 0xf9404382fb011e 0xc740a840878016) (w 0xe7c114837106ea 0x6fc36c81f907ca 0xf94114804706e2 0xbac1d5408f873e)) (q (w 0xa5c1b0808e8157 0x2ac1f282f904ea 0x75446d408f87ca 0x21c047800a8157) (w 0x2e043800b0096 0x129a025c3bd0909 0x6c413140879816 0x6c4466408f8016)))))))) (q (q (q (q (q (q (w 0x3a4058408f811e 0x2c61cf845d01c2 0x8e45ef81750501 0xdf405840bb8b66) (w 0x54613188cc8163 0x146c32d8c550ecd 0x15ec2468bcb0d56 0x66631388fd1046)) (q (w 0x13e44d086c515f9 0x12740c18198837f 0x60e02282bb0152 0x60c00d818b177d) (w 0x60e25d839f07a2 0x1d6c67982851481 0x19f43fe87fb06e2 0x60c0008239037e))) (q (q (w 0x6b414a83cd1202 0x383c1cf830f179e 0x13e431384d906f2 0x225c472854d02da) (w 0x2c41188fd034a 0x23c058804505ee 0x1c240798182811f 0x2f3c14a8901073e)) (q (w 0x383c1bc83d5079a 0x15341dd815106a6 0xbdc27c81a502da 0x216444b80450016) (w 0x82a047c08f0362 0x317c3b940b18382 0xa5455483790086 0x141c2a481a10b22)))) (q (q (q (w 0x23f40d282f70307 0x62e022808f0016 0x164414a820d1a55 0x1417b41998826) (w 0x8aa0c5c08f0316 0x5aa0dfc0571802 0x9b2047c08f0316 0xf441d8416b81c2)) (q (w 0x1b645de801a8317 0x13e42a1839f0162 0x6d405483db0322 0x279c46681350382) (w 0x240200dc8cd06fe 0x6c058c51d03d6 0x6e42c82f70a86 0xbdc4f3801d04a5))) (q (q (w 0x68414e41b584ba 0x97417b81b503ab 0x11ea0dac00b011e 0xabc03b807d08ce) (w 0x6d400d4077856a 0x6e047800b008a 0x1f617b8e731509 0x2a200dc1b10035)) (q (w 0xeec40c82fd021e 0x43e1ed808f86ae 0xebc202818708d9 0x6d61e9839f03ca) (w 0x1b7c1e483a50af9 0x7c61e985ac83cb 0xb120fcc1b708d9 0x304398420d873e))))) (q (q (q (q (w 0xbec0d14229872a 0x13dc0f341a381e6 0xeac175885083cf 0x10d2115c3d304f2) (w 0x94e0e1824f87a6 0x71c10542558036 0x6d402386d904db 0xbac1aa804787a6)) (q (w 0x8ac00d825510a2 0xdfc09f41b58036 0x8ae0da801b046a 0x8ac11a81f10035) (w 0x7941f941b5836a 0x23c08780a305b2 0x100c36c83f0811f 0xf4c17d84d9096e))) (q (q (w 0x78c087c39f04ba 0x6c1ab825503cb 0x4d4432422b836a 0xc5410582bf038e) (w 0x8ac42a836506fe 0x6d412e801b072a 0x8ae17d83aa836b 0x6c0da823587a6)) (q (w 0xbec0918046836b 0x71c05483db0632 0x11e1e9824f036e 0x6a0aec15d06e9) (w 0xdfc023c1b5008e 0x96c0138932849f 0x156c1aa8bcd080a 0xeac17782f107b6)))) (q (q (q (w 0x11740ab86af1a62 0x68c2c88483073e 0x93c09181430c7e 0x6d402381a10a92) (w 0x6c1e982eb0016 0xfcc1de80aa804f 0x34c42ad839f080a 0x50c022802711a6)) (q (w 0x11c12781b50246 0x224c00d83d30016 0x133c4654027849e 0x156c1cf83d3007e) (w 0x50c02380271a62 0x2c0da8123049e 0xf4c23e40278036 0x63a023c0270036))) (q (q (w 0x3040f683ab0ce6 0xe541e982fb0316 0x2c06c839f177e 0x5ca055c01b004e) (w 0x48c11a817386b6 0x2ac00d80270016 0x40c47381828317 0xfc18f83d30182)) (q (w 0x5640658522807f 0x1f743b8878700e6 0x33440cc865f0916 0x33e456f8bd7024e) (w 0x368c0d089ad0a92 0x11a039c5070c4e 0x9c055818b007e 0x2e022800b0036)))))) (q (q (q (q (q (w 0x236200dc38d0821 0xd4344402794ba 0x1864204801103ce 0x3e40294011808a) (w 0x1146388767009a 0x9a01ac00b0dde 0x9640fc40278e22 0xcbc3688272807f)) (q (w 0x2144076885c808f 0x38ac60481d8809b 0x652029c82311fa 0x4ac30940ab871a) (w 0xab2060c6730e66 0x90471240cb8a02 0x11c421987590f32 0x2a414583748257))) (q (q (w 0x10640c383a882b3 0x63426a4187903a 0x196c24181568317 0x13e40058b150b22) (w 0x2c20d81578a86 0x2abc480418d8322 0x150c0228135031a 0x63405888cc831b)) (q (w 0x36a2058c543008a 0x11e40fe85570ce6 0x196c32e81a909be 0x11458a815706f2) (w 0x150c27c800b0dde 0xabc32a809682af 0x1f4051865b03fa 0x55c472819f034e)))) (q (q (q (w 0x106c41188fd1202 0x2244f380b10a4a 0x23340f582170016 0x279c0588525003a) (w 0x2c0228089112e 0x36fc6de407d8a86 0x43428780110b66 0x8bc001882711b6)) (q (w 0x9bc4658061145a 0x147431f806b1082 0xbec00586ef008a 0x172008c10b06c2) (w 0x1fa452e80b18cb6 0x1c4446980e701be 0x2abc08c82fb0016 0x150c02281190022))) (q (q (w 0x244005401180fa 0x119c03d8a5c82af 0x61a03dc00b0e22 0x147c12584b301a6) (w 0x946ae807b009a 0x219c10b835b0706 0xc19782fb10aa 0x3d2012c63f0016)) (q (w 0x383a026c4df02be 0x206c026407b89f2 0x19741bc87110dde 0x150c644800b162a) (w 0x27207ac4f9008a 0x8bc14287670d8a 0xabc5fe8c0915fa 0x175407a82171aba))))) (q (q (q (q (w 0x32245e7807b07aa 0x7541bc865b0cba 0x11431f8025162a 0xbec2a184f90016) (w 0x3b43f4402582ae 0x196c03b80e901c2 0x85c1ad8b1503aa 0xcbc01288d310be)) (q (w 0x55c17d85430016 0x28c495885c804b 0x372c0d380630d92 0xd6c1c18c5300fe) (w 0xbec42a8857042e 0x120c1c540778c7e 0x19cc33c86ab17b2 0x32241728d01083e))) (q (q (w 0x196c32e865f1dce 0x1142d9861914ba 0x13e400587110dde 0x1b240c3407b8a86) (w 0x34c568832d11e6 0x21f41258c8b01ae 0xe0c0768d5d00c6 0x211c465821706b6)) (q (w 0x150c31f807700f6 0x135449d406385f6 0x197c172855b0ac2 0x1b243678a5d0cba) (w 0x85c0cf8c530082 0x20b448988eb0a32 0x114012806311a6 0x150c27c87110dde)))) (w 0x22403e801102ae 0x150c0228aaf0016 0x23 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,60480052191273),(1,69825498636343),(2,5704785945),(3,106113610194997),(4,990879889287643164),(5,1867902),(6,15906611296),(7,17181352020),(8,1026913630283276328),(9,1031434828539830425),(10,128657491853459),(11,106115019817056),(12,15638241382),(13,2576044302072030219539882782564356),(14,53196315114235139595763737),(15,2028481146727829771642927361236998),(16,7896026217644439642164),(17,9003074083387744747622),(19,810717759163605044),(20,55617339782617703767531593),(22,134155787862118),(25,70126110225834137407922321),(26,170621000267523278040718479068688513631294167231545348),(27,1245249),(29,12214247431),(31,58337460022476634141687836),(32,13423403111),(33,6107627605),(34,1867876),(35,9039872980549758664759),(37,1153058957989757024),(38,778599036777902429867049101248040188809303987263337889798),(41,261366934682156515628228358084029321461764),(42,1115751797212567247794416453398642507473974427537555816472),(44,2109620689267213722756573120765958),(45,100067035119783),(46,129754520223907),(47,819747502366670951),(48,8560118009301034016901),(50,869295343665135712),(51,69827176546398),(52,70125113921492577663877265),(54,756688309946753156),(55,1126029660557443219),(56,1108003718182658195),(57,3726679198235424432153),(58,1062955625938559109),(60,250091696365773243590698541062),(62,1026926274666995752),(64,13758472220),(65,918813498284212253),(67,66497561627330653042278428),(68,15301861441),(69,778599035955807758868416209728753886853790152119092822020),(71,5192774759007331752609385617875041),(72,869264553581125685),(73,982960057677358275978447749138),(74,1967594299905833838603212238823430),(75,1076488965479981159),(76,12013740097),(79,14362927207),(80,15369789542),(82,55531042054169),(83,144295842330126387288775567319994015621126),(84,11678236816),(85,21103441762304282094586866228577640470),(86,864744459064385564),(87,17281262133321416560663844531669762054),(88,99517614809197),(89,32039670540120756280557591),(90,3837107435809244585992),(91,3837319124235667644433),(92,2230337247750531322205578479751237565770268697),(93,11145265868827966477439576450467635212002252603396),(94,54710387357178022792921117),(96,4361215767762703715687613438812213),(97,1004417622379003936),(98,1925283),(99,105564391800872),(101,574442565386716862967225704473),(102,963870384339034196),(103,119989208389033215431745559),(104,1427699362033139778),(106,990906280989720716),(108,106115020038270),(109,2007194),(110,10268860444),(112,12147908636),(113,10268745756),(114,12147957788),(116,12147793948),(117,31435797935118356008173593),(118,869294245227552870),(119,106114214789216),(121,16040050790),(125,59380406329385),(126,108314043392146),(127,1315888263552598453396394824613616171721367568),(129,17180557364),(130,9445804952206466400352),(131,688330328327437770552456183826),(132,1315885541293500786991428974767345315577217028),(133,106115154387097),(134,968384431072108646),(135,7121262966548571021353),(138,463924643527991334),(139,21103969179240354066210739760404758534),(140,106113140432949),(141,7969961829223414095968),(142,30240126869539),(143,905329639315841120),(144,8449581673792694001800),(146,531481937547124774),(149,1315882812886257119900031355220661164922945540),(151,125906229469347),(152,12953436256),(153,8449509606301105332326),(154,792721501052207157),(155,9076870068534930620518),(157,869295893420711964),(158,454916894584643657),(159,869296443176157224),(160,95668316930076),(161,98966247776308),(162,10671579164),(163,10403078172),(164,14698111004),(165,106113677393948),(166,110513871437920),(167,88520954478620),(168,864790095776718912),(169,5940563244048148340765),(170,4827797863493787298636242756108390),(171,1026926824422809653),(172,10604462224),(173,106115154255974),(174,93469294043164),(176,10403029020),(177,1004420927356928096),(178,1153050711652548704),(179,3579082729848781873169),(180,121501739647029),(181,815240603196989468),(182,14831853597),(183,105565196386333),(184,117660630319190),(185,7121276477898954121256),(186,4501537032622934777875),(187,6530611312989726621721),(188,106111328583708),(192,74054122907297711821160476),(193,30528955996461941276254233),(194,17614096549201299243041559101837459460),(196,778599035681720444561025367738643384595698048976759758854),(197,609132393755537921764811071585),(203,572010482681241625),(205,9445795941158921568352),(206,274853821217828904958502928409),(210,864783493941952540),(213,122604070289518),(214,3837377681477190623237),(216,65),(217,237703832053155936910962720774),(219,106113677910044),(220,88521357131804),(221,12215287927),(222,55531042054173),(223,4989925902353135302064923253932057),(224,88520954880028),(225,106113677860892),(226,121508921245760),(227,106113677795356),(228,98967321116701),(229,122609975935072),(230,109964048924744),(231,4021858630813608386630),(232,106113677860960),(233,106114550341728),(234,436895895783710745),(235,1108019663920128147),(237,9445732885816604360800),(238,7416487432919978786868),(240,1126005472106119196),(241,100067638165533),(242,7121262966548570906653),(244,9135366581813850585921991986779881406888966930436),(246,1153052356893458529),(248,106115221364862),(249,801734203301724323),(252,106114550341660),(256,140753998954622),(257,30240126869509),(258,140751917793376),(259,8560307181928007909478),(260,963870386016403485),(261,97866199580700),(262,135252883259494),(263,26599578147826875758878745),(264,12148056227),(265,15369281699),(266,4989928379747691700914454547079185),(267,12148088997),(268,9003074083391570256005),(269,864775245390053404),(270,122609909063777),(271,1099007517064077481),(272,1062975419631083653),(273,12148056197),(274,15369412773),(275,15369281669),(276,9445602259981631406108),(277,17181450424),(278,109961364054101),(281,819747498070695971),(282,12953518206),(285,8449514114849272807488),(286,2007215),(287,69826371133527),(289,2068969203979851894350259825983492),(290,905332388095271008),(291,968384432145981542),(294,100616656707686),(296,69218936178213356043026528),(297,106113140768796),(299,9076870068534930358374),(301,819750800901554279),(303,486445941139087401),(304,135800961687654),(305,864783493941952565),(310,869292595422937116),(311,905324691513966745),(312,5192831711501844954797100908585033),(314,1153027619290873884),(315,16778674351),(321,8781713156154645291153),(323,14698340380),(324,96768433094796),(325,1433771),(326,1400995),(327,1925291),(328,99516674637852),(329,572010484828708889),(330,7181475932),(331,140750441849001),(332,7950996749916597936591788721905699),(335,436899197540278340),(336,9076667379610442473495),(337,1067474072664014876),(338,61026586763311),(339,477900472245684983484025331797),(340,15906250893),(341,8412683682045311631456),(343,129754184630436),(344,129754184630412),(345,17281444724529682606452437474557018130),(346,129754184581260),(349,1450142),(350,17248010336),(352,137453651771420),(353,1450153),(355,59929289990221),(356,968384433957421152),(357,131403519107230),(358,869295345544495251),(365,106115154485344),(366,12080283677),(367,96218610172044),(368,990889235539288092),(369,1450159),(370,1416263397510015100891965212239675438364377094),(371,11879653534),(373,12953460905),(374,11879653521),(375,1941709),(376,1941739),(377,1031437027562889349),(379,1572948),(381,1581233),(383,77379443800614570726457440),(385,118209849516179),(386,55528894308371),(401,42540367076656659825509152104693678176),(402,125907840344228),(404,1062960025931423840),(405,137455396937756),(408,4990047234985534171455083749498965),(411,34088551759894),(416,106115154387104),(417,810731501515186228),(420,1071982617677865062),(421,8006792250477536354356),(424,9445732883617581105248),(435,32039855012065095822385156),(438,172883050476396106976269578853883383578630),(443,8560118005450527997989),(450,16778715311),(452,141574247927619703263784386341938000871428),(456,19345137646807024857645062),(459,314472435651596187739407646726),(460,1925303),(461,106115154313369),(462,9002839869819446304808),(463,2056318),(467,12953518176),(474,604169449042037347019018477640),(477,16577388670),(478,16577650814),(479,108312768168068),(480,16846250110),(481,116009349562500),(482,124805442584708),(484,16846119038),(485,55531847458889),(488,16576921702),(489,17248559230),(492,127558718357668),(493,16040452222),(497,127558718431365),(498,141300197212256),(499,112163609419908),(500,122606217838688),(501,15302434957),(504,11946811518),(505,140753462083710),(506,179227241136199),(507,118210990497894),(508,14362935495),(509,1071984267951915110),(510,77380033673025536664420425),(512,125906430894258),(515,1103500119159267481),(522,1153052360919990368),(526,129754184622213),(527,60480052568134),(529,121510732496924),(533,7969898771128894931040),(534,163424709612943488351884935172),(535,121509792972828),(536,1785015469830959972325855796076548),(537,1783450743219552262),(538,17181450400),(541,88307583830246904145761579236816633587228537904054276),(543,1031444172845113484),(544,15369314469),(546,120407396073604),(547,2048733842747781322038237747789828),(548,436900847076179985),(552,124804368728166),(554,552179290609664534924084453440),(556,1783483732595408962),(557,77380255538428507475165389),(558,2048163),(559,127558718603445),(560,864790645129609244),(562,11946639486),(563,100067035111527),(564,12027772588649265938504),(570,134155787903078),(571,1837526928123854914),(572,1769972933713297474),(575,1806001730732261442),(576,1107986675685179542),(579,9003042556543233237125),(582,15638012006),(586,257520848017082000808675057681),(587,1070555559890055256762467529067794845011148804),(588,14027399264),(592,633896635297761134148405952540),(598,833265441161150488),(599,97867676287139),(602,4021867644610805334082),(604,1125997775055618076),(606,12953043046),(609,869295894964674656),(612,9261337509270549151846),(613,15369437365),(614,130306759098420),(616,1153027617881587740),(617,1053962173263904920),(619,16845996116),(620,131400095686697),(622,16577388646),(623,21103888019891378516788015862324412422),(628,1941733),(637,262470491963644309505084358662),(645,119311441666144),(646,119311441272928),(648,119310501748832),(649,905329638778912864),(650,15637749862),(652,119310434631777),(655,16577650790),(658,12886147096),(668,109961364054040),(670,4685909893919765954589),(672,15369535657),(681,121510666272865),(683,14462819345579271913478),(684,1099004218328064201),(690,125907504537702),(693,15369412710),(701,1925222),(704,71335183583371458252169318),(707,756693258285949060),(708,11342733414),(710,134152768102563),(711,1062975419295539302),(714,7969961829224621981798),(716,1031442525658071142),(721,109962437927015),(723,8191345279406278180960),(724,9445732885817342558304),(726,140750441873561),(734,15906586708),(750,105565331324982),(757,1062977070777794724),(766,129754184671396),(771,77378373718302819108585624),(772,9003074083389892231270),(775,40878466949001495932560044426695204946),(778,1099008066819752038),(781,2393487760056462351299445629517828),(782,495452590638030889),(790,69218936178212807294337126),(792,8781695138458540515430),(824,970583378695953333385852747782),(831,463901001746030614),(833,819752450236145767),(834,8449433037409784758374),(838,1044943977483362406),(846,75566940623005555088785586),(858,4460688068079215394915491723459994948917936146),(860,163424709797464981081071755273),(875,100617059221606),(882,609136625364764877852272533606),(906,38387896309796549945917471),(920,100059853537308),(925,574464631271698236443916009613),(936,17248559200),(939,30529029805961730265759748),(940,14499438098204019703812),(941,14647012050793696116740),(943,14794586003383372529668),(944,1785062510947989906970636508667913),(947,262470491963644302907209203716),(958,12953460894),(960,3252503),(967,3318049),(982,3219773),(986,3350845),(996,3252551),(1002,14698307716),(1007,120407396147332),(1018,756693807639068712),(1025,4990007617582793217391283436707893),(1028,963859390498111574),(1032,89070240825428),(1036,106114550341785),(1040,108312969625746),(1043,810737003167514676),(1052,864780198695960640),(1058,125909316288644),(1059,106115154387046),(1060,4705994452035039537439940606623880),(1070,729666712316706840),(1076,436897547534540832),(1078,8032096675654088038385333802631174),(1086,819744202422255670),(1101,423386199433338905),(1109,48384216432669),(1131,360328107062009881),(1134,247617327444445470081857822726),(1148,3837377653436489867269),(1162,128657491853396),(1165,34088551882774),(1177,2023578),(1222,117661167190105),(1229,819750800968704165),(1232,463904850171019305),(1238,436900846807285789),(1245,134152768102564),(1248,5839167517),(1259,1049449226176331828),(1260,53332018757661),(1267,11879653440),(1272,5839167556),(1274,125906430894243),(1286,118210453495961),(1287,3691421732),(1298,73753182904656193365049544),(1304,1062977070777671843),(1326,67077457846357),(1328,6174728277),(1330,59380540940324),(1334,905319193217540233),(1347,16778715290),(1350,64874877435911),(1353,40134926082070),(1358,11073396786),(1362,382846103252631577),(1363,108308070072405),(1364,3579051196402905620505),(1365,118209782390937),(1366,454914145805574217),(1372,797228950245154852),(1373,3579096243397449687062),(1384,50583374045209),(1391,436889298781052953),(1397,752158315597078536),(1398,6612357716075587688611270137028643),(1401,9003042556540749619285),(1402,55529028624425),(1404,67626139844693),(1406,53332220223570),(1414,83019033739289),(1415,130298302627925),(1418,8523710556),(1420,31435650374687562276347921),(1426,396347005456244744),(1429,69826907979838),(1433,46731391868936),(1437,105563384447029),(1439,4353827965997123420182),(1440,553993337607725124),(1441,1031430429688012966),(1443,14832853170),(1459,14698340511),(1461,463904850171043881),(1472,109961364119641),(1474,968375087236792479),(1478,609133602644441523643977244680),(1489,7969961814379738636420),(1499,73753035317191153793925252),(1510,1053962173263806516),(1511,50583441154067),(1515,436897545118228497),(1522,14462634679850527547410),(1531,125907034874025),(1534,5905784839),(1535,436896998315237401),(1540,53332421574741),(1549,427890345259556889),(1552,172883715516359266756832274683508545830942),(1555,58156300983702769641168045028365811742),(1565,48380659310599),(1567,4685909893919766388768),(1571,468400752277372933),(1573,3579082729849251667985),(1583,396339309143334929),(1591,3837377657284981891077),(1592,2576168112700570624422408457125954),(1604,50583441154115),(1605,99517815881782),(1611,13422501913),(1612,31435318265738591692202009),(1617,752698978318211617057430175752),(1621,3837377679278167367685),(1631,50583642505301),(1633,382846103252623385),(1654,572024229194113079),(1657,14499438109751106387972),(1660,396339309344661509),(1664,38387305919409498479984711),(1665,135252279746710),(1669,55528894382085),(1684,74356907868128918665347224),(1688,436900846807261209),(1689,99511439687704),(1705,13423386765),(1716,207996898847158477818741964804),(1719,59379802636373),(1726,47834460299289),(1745,436897547735506969),(1748,69826908110910),(1751,69826908110942),(1756,3579091737048036671505),(1757,999917328065290387),(1761,99516876472360),(1771,436896996301971481),(1777,6510272597),(1779,3837359656632313913361),(1785,119988322805682997972582406),(1793,1099007517265797284),(1799,53332220223556),(1800,572010484829167638),(1810,531454995149824019),(1813,864790645130338368),(1820,125355600715860),(1848,21103746035596512866925192324785225734),(1849,10201342041),(1862,105565197115456),(1875,99517076930588),(1895,10201079832)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2479892 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1d9a012c11900f9 0x137c0ba85f90466 0x197c17283d51a02 0x186452e8e0f0cba) (w 0x1c4437780450b66 0xcbc2a184f90016 0x81c02d80bc80c7 0x370c228803301ca)) (q (w 0x18c246810d07ee 0x226417d83ff0a1e 0x9444980e71026 0xc452832f00fa) (w 0x3842019c0110016 0xe7445286c90542 0xcc44a8c8b1556 0x4fc07383cb113a))) (q (q (w 0x2c02280251126 0x3a9a012c01100fa 0x74449885103aa 0xbec008802510a2) (w 0x46005808900fa 0xbdc1b0837f0275 0x15240588b14804b 0x39c06f8d331022)) (q (w 0x2c091802511b2 0x4417b82fb1146 0x107c399833a804b 0xb9422c8d01019e) (w 0x2c5414a865f09be 0x11437785b30d8e 0xce180800b0e22 0x19d407c8abb1b5d)))) (q (q (q (w 0x175c0fd83671ad2 0x14ec2a3872914ca 0x1bbc2d986190066 0x2c02283011a16) (w 0x18e14582d28067 0x5ba03bc67308d1 0x2bb4164407b86fa 0x11e43b383c70f8e)) (q (w 0x32fc26289010eae 0x197c6558079179e 0x298458a89090cba 0x23f437780450c4e) (w 0x2c28080891046 0x1aaa03cc2f70a9a 0x126431f82c9012e 0xfac145828f1212))) (q (q (w 0xad41578d7d1202 0x2c5432d89e7037a 0x85c17b854d008a 0x2242928079112e) (w 0x2c044816f0016 0x1d9c23c829880f3 0x1bbc03eca610086 0x6b45e784470016)) (q (w 0x1fe02286270a9a 0xae40ef83330485 0x9ac1338b3f0d8e 0x242402483ed094a) (w 0x1234164842b0842 0x1754288849900fe 0xe2448083c70b9e 0x208c47e8bcf088e))))) (q (q (q (q (w 0x6b432f865d00f2 0x11404486ef0c4e 0xbdc2a6800b0e22 0x3f409c89ba80ff) (w 0xb241fb810d0852 0x239405d8047091a 0x240448484991556 0x1fc27084fd09ce)) (q (w 0x1c442a68b15035a 0x208c47e82f70dde 0x1e4091800b0112 0x5bc022862704ba) (w 0x2402023c00b0112 0x12b410b81bd04de 0x5bc44b8123008a 0x2c04482f7008e))) (q (q (w 0x1d4421a404780f2 0x74403fc04700f3 0x1b4c1a6409d808e 0xdfc55688d28147) (w 0x2c62a68045045a 0xdfc58a811f1125 0x2742a6800b0162 0x16cc03e40bb808e)) (q (w 0x233c40d8bcf0a26 0x197c1bf81ad0286 0x1fc58a83ff0cba 0x27402386ef0162) (w 0x2ec313854d0016 0x1404556407f808a 0xa5c428889d0163 0x1fc02380450ea2)))) (q (q (q (w 0x1da05dc09d0a9a 0x11e435682ab0f8e 0x1d4424c8329114a 0x32246be804305f6) (w 0x2c5432d865d0cbe 0x2c02380450a02 0x1de05d83ff0a9a 0x22403b84ad074d)) (q (w 0x1de023807f0016 0x308463881931835 0x32fc058875700fa 0x2ff46be8bcf1912) (w 0x197438886ef0a02 0x2c0d68b150cbe 0x153402280770c4e 0x19cc30e848c8163))) (q (q (w 0x2ee24c86ad0d62 0x8b442f8bcf088d 0x216c40588570176 0x196c32f81ad0162) (w 0xbec3a882db162a 0x1fc03b86270a9a 0x11c022800b013a 0x11c3a8800e80ef)) (q (w 0x3e03b82dd00ee 0x11e007814b00f1 0x78203bc05d08c1 0xbbc17884d30e46) (w 0x225c07289e700ee 0x11c007800b0112 0xd8c1bb8a0e80ef 0xe1203fc8cd0bba)))))) (q (q (q (q (q (w 0x1fc18a82490146 0x2ccc093804901ee 0x140405289010c7e 0x6440a781410a4a) (w 0x3c02289e7026a 0x22402388cd112e 0x1302024c00b00ee 0x166313850100b2)) (q (w 0x84402e8ab9095d 0x3ac4668461061e 0x164007865b0baa 0x23f441185250c4e) (w 0x2c0248089008e 0x20406a4077808a 0x1174391872109a6 0x14dc07d88cd08c2))) (q (q (w 0x240424c8077162a 0x149402c83c7079a 0x23f40228049001e 0x2c04480471046) (w 0x224007821a8093 0x2cec023800b0092 0x2c0248089008e 0x1260a38810801f)) (q (w 0x26ec04083a30511 0xa3422e86cb09ae 0x40c46c82f70422 0xbda02cc8d90522) (w 0x1df2007c00f008e 0x8f425c404785c2 0x6ba03bc6d10d96 0x1e3c2af8c3f0892)))) (q (q (q (w 0x2243d887b308fe 0xe0400785430016 0x2c5432f865d0112 0x1c442a187151912) (w 0x2c377804509f2 0x61419e407f801e 0x12fc36280b3151a 0x48c04ecc891812)) (q (w 0x1c5458a865f0cba 0x2f3c31381ad0e22 0x2c377804509f2 0x23ca051c00f0a86) (w 0xa9c475807d021a 0x4f426f875710fa 0x207c073835d00ba 0x197432d80a31196))) (q (q (w 0xbec6448b150cbe 0x189c08c8bcf035a 0x2c377804509f2 0x236a03ec00f0a86) (w 0x37c40440a3941a 0x28c0738a0d00ba 0x46403e8357054e 0x150c58a865b05f6)) (q (w 0x3a03ec00b001e 0x2f3c02940118022 0x2c5432e865f1956 0x6940b784f90c4e) (w 0x2c044804500fa 0x4412e800f0a86 0x3c0ab807e80a7 0x29c09e804c80fb))))) (q (q (q (q (w 0x197c32e87110112 0x2c3778c89162a 0x3c2a1804509f2 0xa7c23c404d8022) (w 0x99c65185d50f46 0xe401e8085011a 0x1974044807d009a 0x32243138b150cbe)) (q (w 0x11427c800b0022 0x215a01cc00f0a86 0x1c5432f865d013a 0x2c545e78cab0e22) (w 0x11431386ef09f2 0x3c2a1800b0022 0x21741118074807b 0xea45c2830302a6))) (q (q (w 0x1584433803d069e 0x4f4187805d05ca 0x197432d880b10aa 0xbec6448b150cbe) (w 0x13e4022803906fe 0x2c38885430dde 0x322401c8183001e 0x3c2a1804509f2)) (q (w 0x149201cc0530022 0xe40d288fd0306 0x224007804500a6 0x46008825d0016) (w 0x1d6c1188307020d 0x2bd402240398f02 0x13669988d8807b 0x3a029c01110c9)))) (q (q (q (w 0x2bd40264025804a 0x11443288f1004a 0x70c1cd40258022 0x960298025009b) (w 0x2a4145815d0561 0x14e0db81c70efa 0xf402cc01100b1 0x10740648810807b)) (q (w 0xa5432d865f0116 0x20dc0078045162a 0x1f600587110022 0x1143ab8d690bad) (w 0x6a400d407f8022 0x3e4093891b0252 0x3c283800b00fe 0xe346f3812a8037))) (q (q (w 0x128c694880307da 0xd428c85b50d8e 0x114091801b07fe 0x257428f88370dde) (w 0xc04005800f0006 0x2caa00dc01111e2 0x2c3778da90182 0x33c3af86b4806b)) (q (w 0x4ac0d4812701f2 0x24e43638035071a 0x1ca400d86250b9a 0x7ec03e853b0a8e) (w 0x1c4428386ef0642 0x342c0cb800312ba 0x20dc00585890602 0x228c022800f11e2))))))) (q (q (q (q (q (q (w 0x228c17583950022 0x4401288f1007a 0x236407682908037 0x23c401e88a30036) (w 0x16f415a401b8022 0x24cc0fa81610292 0x10428c8d29141e 0xcc36383ff0946)) (q (w 0x1c4428386ef0602 0x3c005800312ba 0x16cc45182eb0246 0x23c401e801b008a) (w 0x1640088837004a 0xa5432f808a8037 0x2c0078711162a 0x19dc6d44033808a))) (q (q (w 0xd5401f8340806b 0x97a01ec0250246 0xfe02286270e52 0x13ec63782b911f1) (w 0x1254019865f022e 0xfc39582950e2a 0xf601e801a8067 0x1640ff83050065)) (q (w 0x20dc01e88a31c72 0xcbc1ca80110e22 0x2c37780450036 0x6e012800f0a0e) (w 0x6a012cb0d1a05 0x4417b8011123a 0x6c00880728037 0x102a019c045001e)))) (q (q (q (w 0x14f40c4403d809e 0x164432e865f1a62 0x23c473981a1162a 0x114008883710ca) (w 0x3c2a4800b0e22 0xb34408403f8036 0x196c10b805d083a 0x2c0198b151146)) (q (w 0x3c2a4801105ee 0x219401f82fb0036 0xce00882f711b2 0xcc01fc37f0035) (w 0x17406f88108067 0x152417d8b150cb6 0x39c005800f0036 0xfc00882f711b2))) (q (q (w 0x4448e400b8066 0x3e2e5800b8016 0x2f32008c56b0015 0x2a00dc3c90782) (w 0xf7400540338c7a 0x116374800a807f 0x2a02cc63b0015 0x117c005407389d2)) (q (w 0x1fe2e0800a80fb 0x2a042c5c30015 0x17a400540898bd6 0x2362f1800a8117) (w 0x2a051c5e10015 0x18e400540a587c2 0x2c62f3800a814f 0x2a059c00f13ad))))) (q (q (q (q (w 0x3c25a40bb87b2 0x3062ac800a817b 0x2a064c9f50015 0x2d0c00540cf95e6) (w 0x3561f1800a81a7 0x2a06bcbb70015 0x380c00540eb9462 0x3d6512800a81db)) (q (w 0x2a07cc5410015 0x48400540fb8442 0x40e30a800a81fb 0x2a083c5650015) (w 0x166400540198032 0x45e316800a821b 0x2a00fc00f003d 0x284005411f8c12))) (q (q (w 0x8e011800a8143 0x2a090c12f0015 0x1a140054129890e 0x4be10f800a8257) (w 0x2a09cc1550015 0xd24005413b84a2 0x54e22d800a827b 0x2a0aac4750015)) (q (w 0x84c00541578802 0x57e21f800a82bb 0x2a0b0c4cb0015 0x163c00541758336) (w 0x616112800a8307 0x2a009c0130015 0x89c00541878882 0xb6016800a8313)))) (q (q (q (w 0x2a0c6cbf70015 0x86400541338266 0x64e11d800a831f 0x7a20cac3250015) (w 0x3c46e4199801e 0x66e179800a801f 0x55a005c8450015 0x8aa0cfc34f061a)) (q (w 0x18ac64c41a387ca 0xee44898c97034f 0x61c01141ad876e 0xfdc372811e8047) (w 0x6be28f80a1091a 0x6d6050801901e9 0x28c0ae81d71041 0x6f6050848d023e))) (q (q (w 0x6f40ae87df1265 0x2840da818f023e 0x61c037411f887a 0x354c0178247088a) (w 0x61c1758183056a 0x16c17d82ae805f 0x12341fb810d0dca 0x2aa4449405b8142)) (q (w 0xdfc46c885511a6 0x1b24195805b00df 0x354c15a418f805e 0x2a7405dc0bb03ab) (w 0x47a0ebc01905f6 0xdfc195418f831e 0x47e08f818f0042 0x1b2c36981bd0369)))))) (q (q (q (q (q (w 0x14d208fc43d023e 0x5620c7c6730356 0x52415181c7036e 0x47e039811e8293) (w 0x95a0acc0db01e9 0x6244cd87df031e 0x3d405d823d02ba 0x10f4050801905f6)) (q (w 0x1c8c017805b0962 0xf9a017c6ef0a3e 0x2a202dc18300c2 0xb440888a6d01fa) (w 0x18c41fb810d0b2a 0x186050850f091a 0x1454175836100b5 0x19c401a847680b7))) (q (q (w 0xfd458c81cf0aae 0x1ebc3d687b50f92 0x1c4431580270702 0x206c469889309f2) (w 0x1bbc46c88cb119e 0x23c418081d6804f 0x5b40138169006b 0x16c01783950a36)) (q (w 0x10f426384b100c2 0x2440664027823e 0x1cc013802f8042 0x8e01181ae804f) (w 0xfc1df828f0029 0xbac0c180fb055e 0x1b2c22e8117030e 0x7540c140158046)))) (q (q (q (w 0x2452011c18705d6 0xbbc1788b150a86 0xacc132405b8cb6 0x1b941f68b19072e) (w 0x6417d80bb03ea 0x8c1ca86ef0142 0x150c38a8bcf0c56 0x206c469889309f2)) (q (w 0x1bbc46c88cb119e 0xd2030c7110046 0x9c00a80610122 0x9c02d802f0a3e) (w 0xfb40d38938802b 0x1b9408b83c71146 0x40c07580a3042e 0x11405088650032))) (q (q (w 0x9e739851f002a 0x1140508185019d 0x9e00a8027005f 0x61407383bf0115) (w 0xd7406f80c9008a 0x9e00a80a1004e 0x12c4391830f0dcd 0x297417782f1122a)) (q (w 0x5402280a10e22 0x9e013865b0a3e 0x54013802f0199 0x37c07387f4802b) (w 0xf1c70740278192 0x1c4452e865b0306 0xbdc27c81b102a2 0x5600a8011005f))))) (q (q (q (q (w 0x7dc0cc838d0c35 0x65c1018a0f17ae 0xd627c83010dde 0x22202dc0150979) (w 0x2d0452e4061807e 0xf1c32d84f90a86 0x212207ac0b1011a 0xbb409a81c1017e)) (q (w 0xdfc07a86d10416 0x2841318515030e 0x6c446682f7002a 0x95a00ac01100b6) (w 0xf4405080f30032 0x1174365802c80b7 0x35a016c11702ba 0x2fe0ae845d0d96))) (q (q (w 0x2aa07dc4230291 0x40444d80cb0ad2 0x52c07740ab89ce 0x160413e40cb802a) (w 0x1ac24c82450586 0x14767818700e6 0x3be17b8515119a 0x3bc1bd818102a9)) (q (w 0x60a065c0150196 0x5140048d530552 0x41a077c13505ce 0xd0c46640cb8196) (w 0x3cc15e832281fb 0x1322080c3d10142 0x28407982bd02a6 0x1ac2080c1010d96)))) (q (q (q (w 0x1d4424c82fb00e6 0xbc407d89148207 0x11c09a40fb85de 0x540a6410782d2) (w 0x541b283a6821b 0x10bc5e641118196 0x156c2d381178846 0x53c24c857b19da)) (q (w 0x232c1a580fd0e22 0x149208fc2f7119a 0xb448480ab1676 0xbdc08f837b11ca) (w 0x32c00a848d021a 0xf61e7803c805b 0x562055c0a1017d 0x16a41a884d1001a))) (q (q (w 0x52c050850d02c6 0xfea006c7510032 0x64050813704c2 0x1a5c372808c817f) (w 0x134413a893301b6 0x1d4400683f9017e 0x5408880a10032 0xf0a006c02d0196)) (q (w 0x2fe36e84b308ba 0x120c09c82e30d55 0x13c01e840f07da 0xf60398019079e) (w 0xc24679817d17c9 0x95c1178339066e 0x233c05088db0a3e 0x1b4c13b404f9036)))))))) (q (q (q (q (q (q (q (w 0x131c1fc81370272 0x1cdc339803d009e 0x26400c807319da 0xe1c388862b09fa) (w 0x234c07e8893000a 0x6ec05088cd1196 0x2a94292400585ee 0x309a01ec191029e)) (q (w 0x2c946f983350fda 0xc841348a931986 0x149416a8057041e 0x13f401e8b3b026a) (w 0x225c18087110c56 0x239447e88231202 0x3417b800506f6 0x32c0dd8015005a))) (q (q (w 0xaf40398104800b 0x64080400d81e6 0x13e06e8826805b 0x108c21781691229) (w 0x36006802c8133 0x8a002c015000a 0x540818b150cb6 0xdf446688d90a9a)) (q (w 0xd92011c0050a2a 0x541d3807903a2 0x141be88cd0046 0x1200ac015001a) (w 0x2ea002c01506fe 0x6417d801580e6 0x1600880048047 0xea2016c16b08c1)))) (q (q (q (w 0xa1c00240bb808e 0x2a40c480748197 0xe145438b670fbe 0x1c8c52e845d0cb6) (w 0xbc06582dd0e22 0x12406d4075800a 0x35404480a302ba 0xe6448a803f05de)) (q (w 0x222024c48d0142 0x209c054c0a50312 0x19cc39a855b1b76 0x236c0ee86310d1a) (w 0x244079c48d0142 0x1c4452e83310cb6 0x123437784dd0142 0x1403a802f0092))) (q (q (w 0xcc426680f28093 0x12416e871106fe 0x1374050848d00ea 0x28a024c6ef000a) (w 0x51c06d800908c6 0x28406a80ab1022 0x14c00c808105de 0x1241cc891505de)) (q (w 0x1d601780050196 0x7d41fa80950819 0xe043d780230f92 0x234c6f1862b00ae) (w 0xdc40d88551126 0x1bbc38885430e2a 0x211c03a80911ce6 0x8e0178049000a))))) (q (q (q (q (w 0x124011884700dd 0x3c2011c005005e 0x2415a8031028e 0x264004c081008e) (w 0x52c07d8399122a 0x11e01b88d9050e 0xe645e6842f0011 0x26143814b099a)) (q (w 0x240a58037020d 0x260118005008e 0xb7a023c0370325 0x6e40a082cb0e76) (w 0x4f428a80ef030e 0x2bac2404049849a 0x2a4c09a80f705aa 0xda43158057007a))) (q (q (w 0x11c4808049112e 0xbdc46681c50a4a 0xdc00284dd0012 0x35f407940098046) (w 0x21542a68b150cb6 0xdfc38886ef11b2 0x4c2023c009000a 0x228c54980f70dae)) (q (w 0x126423893910ca 0x224c552819100f1 0x1241bf885511a6 0x8c0028047108e) (w 0xdc004816f0012 0xc5413681068013 0x13741064023872a 0x16a023c0050012)))) (q (q (q (w 0x140d881a5049a 0x2400680470012 0x11c17b80fd06fe 0x240ad80048013) (w 0x139c2ad860e808f 0x126446d85a7094a 0x1374050834b0276 0x2ac02740498032)) (q (w 0x15ec08b80e30092 0x1c44017814f0032 0x4aa00cc2f7119a 0x2cea017c13300d6) (w 0x24023801906f6 0x66023807b000a 0x34024c1b10349 0x14004802f008e))) (q (q (w 0x44023807b0032 0x51c0cd80f0800b 0xc541c28a870972 0x1b8c03f869c8013) (w 0x52448a400d8db6 0x3b4058808d007e 0x1a2008c1870066 0x1dc22e801984b6)) (q (w 0x61c00886cb047a 0x46002803305d6 0x9a443686750725 0x1d6c02881a90f6e) (w 0xa940bd842d0eb2 0x45b5867f1c4a 0x1884101811d0472 0x182017c0050de2)))))) (q (q (q (q (q (w 0x11e0c3803305de 0x3637182c10019 0x135c00886cd0daa 0x2c542324011808e) (w 0x4a404687d50cb6 0x1da027c1870066 0xbac019823d0032 0xdca00cc005030e)) (q (w 0x14b400c804f0dc6 0x117400885370aa6 0xbc451804709ae 0x23647398865072a) (w 0x464788837123a 0x2436d86cb0181 0x441438399122a 0xc3c39182c08023))) (q (q (w 0x3140ca8914805f 0x4401782910422 0x1b5436d800c8023 0x62006c03301ea) (w 0x11c00686cb08ba 0x1df4031400d830e 0x34200cc1b703f2 0x35bc1c082c70c8a)) (q (w 0x150c27c83950a36 0x2ec0ca85528067 0x150c27c8c890066 0x17c0f78b468067) (w 0x14c00c84cd0292 0x7d40ce4019800a 0x433980190066 0xe5446588551126)))) (q (q (q (w 0x44006836507fe 0x2c3c029400d800a 0x150c0068395020e 0x28a006c01109f2) (w 0x2436d86cb0166 0xa1c2668bcd007e 0x24401140198732 0x36008800d0032)) (q (w 0x114074800b019d 0xefa008c0e1030a 0x29c07580890152 0xf1200cc18500e6) (w 0x8e070808501d2 0x3600680e10031 0x135c22e80dd1021 0x433986ab0922))) (q (q (w 0x29c39880a91146 0x4c1ca807305f6 0xce0e1839b000a 0xfe1ca81071125) (w 0xdb4023c2c70179 0x40878675162a 0xe5400387311036 0x150c27c803f0de2)) (q (w 0x150c27c8c89000a 0x48c0e180330026 0x1c026800c800f 0x1e00680e5001a) (w 0x1c006c0a70205 0x236400f88ca800f 0xdfc467881b10aa 0x9200fc007098e))))) (q (q (q (q (w 0xd5438688550342 0x7c0038e7306fe 0x49c5e7843a804b 0x684310803399f2) (w 0x50c46c88930de2 0x142a488cf10aa 0x7c197802506fe 0x7e263800707fe)) (q (w 0x1ae44d04025831a 0x8e43998679024a 0x1431086f10002 0x23c45e78108807f) (w 0x49c096803f11ce 0x55c0b9862119f2 0x6842a487110e2a 0x39cc18786f11a62))) (q (q (w 0xf4c100403f800a 0x34c42ad803f077a 0x1162026ce73098e 0x302422b86c50126) (w 0x29742628afd0c8a 0x411c8bcf15f2 0x216c42b886510a2 0x131c3788e73009a)) (q (w 0xa0a026c0050a92 0xad4041809b012e 0xbec0ca80730152 0x61400280a701da) (w 0x94026404f808a 0x67c00f800707fe 0x2b4446d401f803e 0x219a012c54906fe)))) (q (q (q (w 0x7c16e80251bc6 0x1360c68025800e 0x19cc02783d307e5 0x1447988a50002) (w 0x334530803e809f 0x13a028c19f0a92 0xdcc104821d1bae 0x1440cf830f073e)) (q (w 0x219a027c00707fe 0x1c02788651382 0x7e012801f009a 0x11a012c36103e1) (w 0x427c86751812 0x1cac46788cb11b2 0x142a4871106fe 0x2c2023c1c903ca))) (q (q (w 0x2e8c0528031014e 0x44c20383470dc6 0x4c02383570e1a 0xed2009c50f000e) (w 0x11406f80c901ce 0x4c1ff803186ba 0xdfc0104013803e 0x7c00980250043)) (q (w 0x9600381c9000e 0x940f18021021d 0xfc2010c0070026 0x64440c89ad0ac2) (w 0x236c27683150736 0x7c003802106fe 0xd740b040078026 0xffc01880068027))))))) (q (q (q (q (q (q (w 0x17f2003c00d003e 0x9ea006c1d30742 0x1cc0c382af08ce 0x16400a401f800a) (w 0x5600382eb030e 0xbec03980530751 0x19e4738402186ca 0x21540008da31a62)) (q (w 0x206c44988cb11a6 0x2e041bf8005119e 0x8600a8021000e 0x151c0578db909f5) (w 0xe3c1c686750a76 0x8e400080550e66 0x228c281830116d6 0xec49c891d11e2))) (q (q (w 0x1c1ca85a311b2 0x8409180150dee 0x232012c2dd000a 0x3fa01dc08502ba) (w 0xa446d40478cea 0x11a026c00511a6 0x8fc2b08de70cf2 0x1b4c0c5895d07de)) (q (w 0x245422680090dba 0x146443282870732 0x247401286f70082 0x24e41bf85030b46) (w 0x1400a88d9000e 0xa4506895c808f 0x1c49c804706ae 0x22012c005004a)))) (q (q (q (w 0xe640c58bcd0dba 0x1c340038041050e 0x146400a806f000a 0x1c6f188db0042) (w 0x2440124009804a 0x21a405e40098012 0x150c38a836d015e 0x8600286f70e22)) (q (w 0xe5c2198c470071 0x433c82390dee 0x12246254029800a 0x19d40108bcf0052) (w 0xc00082390cf2 0x2c5440d88cf1196 0x150c30f84f90e2a 0x1444986f70e22))) (q (q (w 0xd5c506804c8007 0x48c1ca80150006 0x2408c800711a6 0x541b24003804a) (w 0xfca004c003046a 0x7e41ed86ad0186 0x1cc17d83af0322 0xc0038b8107a6)) (q (w 0x34c42ad82008043 0xeec1bf885507a6 0x840018b810012 0x4fc2d64009800e) (w 0x861e988cb021e 0x24010837f04a5 0xf4c04740218006 0x8400283570216))))) (q (q (q (q (w 0x224a001c0030012 0x1d4413a4009802a 0x561bf82fb0006 0x74403c40098012) (w 0x9664b85388043 0xa609f82f90985 0x64400681f5037d 0x1cc3a88435062a)) (q (w 0xbec303870d0756 0x1c469800904ba 0xc3a888550286 0x6b442d403991b6) (w 0xe600a8038808f 0x1ab46be86730171 0x1c03982fb04ea 0x235c24180050ea2))) (q (q (w 0xc469885507de 0xe4263898d0012 0xe600a8005000e 0x8601c80030041) (w 0x6e00d83e50095 0x2412e83650345 0x2e3201cc0030042 0x12e0e5804b0dba)) (q (w 0x12c46d8d7d11b1 0x6c08b81da8097 0x52c1f281cb02ca 0x236428b82708037) (w 0x236c1f788d70906 0x841f2814b0036 0x215400388d30006 0x215402b804b000a)))) (q (q (q (w 0x241f2804111a6 0xe41dd8007004a 0x5400280210006 0x5612e80288013) (w 0x1408a86c107f9 0x6c20a88da8037 0x54449823909b2 0x232c00388d307ca)) (q (w 0xdfc0bc4015800a 0xc0048021002a 0xc010800900ca 0x260ea808a8007) (w 0x1c00180111271 0xa4c01f80028023 0xc4003885f0022 0x34c3fa40118006))) (q (q (w 0xad418984670056 0xbec2c68157055e 0xc022818500e6 0x560018173000a) (w 0x164073800b01ad 0x37c10b8045000e 0x54001835d004e 0x1cc17d80088017)) (q (w 0x8c0c28045000e 0x14f427d40098006 0x68461d816710d2 0x1433a86790a92) (w 0xb1c1e7809c8037 0x6c43289d9179e 0x1c02380010cea 0x15242818715162a)))))) (q (q (q (q (q (w 0x6e00286f70e22 0x2c00d8adf10ad 0xa004c0110012 0x1e2004c0090026) (w 0x1cc0018185001a 0x26004800302c2 0x54005c0170005 0x7b41b9400d8012)) (q (w 0xc1e9830f073e 0x3400086730012 0x46004800b000a 0x8a40038adf11d5) (w 0x1e004800307a6 0x3400380090015 0xa003c01110ae 0x67c003800901b2))) (q (q (w 0xb0c00e40038006 0xdfc0248035000f 0xc17b882311fa 0x164161801e8013) (w 0x10c43b080b48017 0x47433c838f092e 0x8e43108b6b0406 0x2400580c70002)) (q (w 0x14041b1837f0642 0x1774180803711fa 0x1417b852501fa 0xc0a840098006) (w 0x2c05680068017 0x502003c00306fe 0xb0c09a82af0516 0x20e2005c073030e)))) (q (q (q (w 0x29c054803b00e2 0x36001870d00e6 0x6cc09a823702ed 0xdfc5528cc3007a) (w 0x4600180051046 0xaec1c281410269 0x3405f811b0d96 0x73405380a90a16)) (q (w 0x1cc38682150022 0x18841b48009062a 0xdfc280800b018e 0xdc07e8525000e) (w 0x26002800305ee 0x10940368587010d 0x1cc24c80a70152 0xfbc05b8010801b))) (q (q (w 0xf1c00681cd154a 0x240b8809f13e2 0xdfc00580c70c42 0x140407e8007038a) (w 0x1429282f7006e 0x8c03e40078006 0xbbc075802c8013 0x114097802f09a6)) (q (w 0x36001800700b2 0x15342808aa701f1 0xc29282f7001a 0xa3421e815e801b) (w 0xb404583e71aa6 0x38401180e90032 0xc022818500e6 0xe42003c0070023))))) (q (q (q (q (w 0x17dc6d4817f046e 0x1b0433a800100ce 0x2c5425f82c7017a 0x1c2a68c5f0086) (w 0x1c4400680c70c42 0xdc28088fd1046 0x1429286f705ee 0x7400540018006)) (q (w 0x1641618009119a 0xc42c82f704ba 0x12841f482ba800f 0x1cc053849902ea) (w 0x81417f4009857a 0x73455284550322 0x4415e81c50012 0xbdc0038897034a))) (q (q (w 0xc002800110b2 0xbdc28088aa800f 0x1c42c80f9078e 0x2ffc01940098006) (w 0x6845548545001e 0x1437885010c42 0x35f410281708017 0x225c17b800b057a)) (q (w 0x208c47e80010012 0xdc001800710b2 0x40d88e8c8003 0xd4c00040078006) (w 0x1634180048013 0x2005c0df0001 0xc715400d81ce 0x341df40018002)))) (q (w 0x1c005812101f2 0xa3400281f28007 0x26ec000800900ba 0x1cc0c28045061e) (w 0xd880070006 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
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
  intro h22 h28 h30 h56 h58 h60 h62 h64 h74 h93 h95 h106 h120 h126 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479892 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3824,(R u1 Z5 1),(R u1 Z5 1)⟩,Z880,Z1819,Z2632⟩,⟨⟨Z293,Z3969,Z293,Z293⟩,Z1021,(R u101 (R u71 Z2000 71) 101),(R u120 Z2834 120)⟩,⟨⟨Z503,Z4067,Z503,Z503⟩,(R u57 Z1239 57),(R u60 Z2239 60),(R u57 Z3015 57)⟩,⟨(R Z728 u143 143),(R u30 (R (R Z1521 u22 22) u29 29) 30),Z2434,Z3425⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3906,(R u1 Z45 1),(R u1 Z45 1)⟩,Z906,Z1865,(R u60 Z2656 60)⟩,⟨⟨(R u71 Z328 71),Z3989,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1109,Z2059,(R u120 Z2900 120)⟩,⟨⟨Z543,Z4087,Z543,Z543⟩,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R u37 Z2287 37),(R u121 (R u93 Z3149 93) 121)⟩,⟨Z771,Z1649,Z2475,Z3545⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3926,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z940,(R u101 Z1895 101),(R Z2697 u124 124)⟩,⟨⟨(R u71 Z368 71),(R Z4009 u22 22),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1146 7),(R (R (R Z2141 u10 10) u58 58) u170 170),(R u57 Z2926 57)⟩,⟨⟨Z599,Z4109,Z599,Z599⟩,Z1375,Z2340,(R Z3259 u95 95)⟩,⟨Z795,(R u101 (R u65 Z1698 65) 101),(R u121 Z2519 121),Z3633⟩⟩,⟨⟨⟨Z181,Z3949,Z181,Z181⟩,Z976,(R u101 Z1935 101),(R (R Z2776 u22 22) u56 56)⟩,⟨⟨(R u74 Z472 74),Z4029,(R u74 Z472 74),(R u74 Z472 74)⟩,Z1210,Z2223,(R u121 Z2942 121)⟩,⟨⟨(R u74 Z683 74),(R Z4134 u106 106),(R u74 Z683 74),(R u74 Z683 74)⟩,Z1437,Z2388,Z3324⟩,⟨(R u1 Z828 1),Z1754,Z2588,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z889 u22 22),(R Z1839 u164 164),Z2639⟩,⟨⟨(R u7 Z305 7),Z3973,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1050,Z2029,Z2843⟩,⟨⟨Z519,Z4071,Z519,Z519⟩,(R u57 Z1251 57),(R u60 Z2243 60),(R u121 Z3039 121)⟩,⟨(R u71 Z742 71),Z1562,(R (R Z2456 u64 64) u176 176),Z3445⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3913,(R u65 Z65 65),(R u65 Z65 65)⟩,Z910,Z1869,Z2663⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3993,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1118,(R u57 Z2074 57),(R u120 Z2907 120)⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u140 140),Z4091,(R (R (R Z570 u10 10) u28 28) u140 140),(R (R (R Z570 u10 10) u28 28) u140 140)⟩,(R u74 Z1330 74),(R u101 Z2307 101),(R u62 (R u30 Z3178 30) 62)⟩,⟨Z776,(R (R Z1653 u94 94) u95 95),Z2484,Z3559⟩⟩,⟨⟨⟨Z141,Z3930,Z141,Z141⟩,Z948,(R u101 Z1901 101),(R u37 Z2712 37)⟩,⟨⟨Z387,(R Z4016 u22 22),Z387,Z387⟩,(R u71 Z1161 71),Z2185,(R u121 Z2930 121)⟩,⟨⟨(R u93 Z635 93),Z4116,(R u93 Z635 93),(R u93 Z635 93)⟩,Z1391,(R u62 Z2345 62),(R Z3263 u95 95)⟩,⟨Z799,Z1723,Z2537,Z3645⟩⟩,⟨⟨⟨Z186,Z3953,Z186,Z186⟩,(R (R Z995 u28 28) u148 148),(R u101 Z1939 101),(R u120 Z2791 120)⟩,⟨⟨(R u74 Z483 74),Z4037,(R u74 Z483 74),(R u74 Z483 74)⟩,(R u120 Z1217 120),Z2227,(R u121 Z2981 121)⟩,⟨⟨(R u74 Z691 74),Z4141,(R u74 Z691 74),(R u74 Z691 74)⟩,(R Z1446 u124 124),Z2401,Z3351⟩,⟨(R u65 Z845 65),(R Z1762 u106 106),Z2592,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3898,(R u65 Z26 65),(R u65 Z26 65)⟩,Z895,Z1845,Z2644⟩,⟨⟨(R u7 Z315 7),(R Z3980 u22 22),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u93 Z1060 93),(R u120 Z2049 120),(R u120 Z2886 120)⟩,⟨⟨Z526,Z4078,Z526,Z526⟩,(R u121 Z1270 121),Z2267,(R u62 (R u57 Z3106 57) 62)⟩,⟨Z758,(R Z1574 u29 29),(R (R Z2461 u64 64) u176 176),Z3488⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3918,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z919,(R u37 Z1879 37),Z2677⟩,⟨⟨(R u7 Z340 7),(R Z4000 u22 22),(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1126 u94 94),(R u121 Z2102 121),(R u120 Z2911 120)⟩,⟨⟨(R u74 Z575 74),Z4101,(R u74 Z575 74),(R u74 Z575 74)⟩,Z1353,(R u101 Z2320 101),Z3227⟩,⟨Z780,(R Z1657 u95 95),Z2488,Z3602⟩⟩,⟨⟨⟨Z158,Z3940,Z158,Z158⟩,Z961,(R u37 Z1907 37),(R u101 Z2732 101)⟩,⟨⟨(R (R Z410 u10 10) u137 137),Z4021,(R (R Z410 u10 10) u137 137),(R (R Z410 u10 10) u137 137)⟩,(R u71 Z1174 71),(R Z2194 u171 171),(R u121 Z2934 121)⟩,⟨⟨(R Z647 u69 69),Z4120,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1422,Z2370,(R u120 Z3310 120)⟩,⟨Z803,Z1728,Z2548,Z3663⟩⟩,⟨⟨⟨Z191,Z3960,Z191,Z191⟩,Z1000,Z1958,(R Z2804 u126 126)⟩,⟨⟨(R (R u74 Z490 74) u106 106),(R Z4041 u106 106),(R (R u74 Z490 74) u106 106),(R (R u74 Z490 74) u106 106)⟩,Z1222,(R u60 Z2231 60),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u7 Z710 7),Z4148,(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R (R u93 Z1495 93) u94 94) u95 95),Z2411,Z3373⟩,⟨(R u65 Z856 65),Z1787,Z2606,Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3902 u22 22),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z902,Z1853,(R u60 Z2649 60)⟩,⟨⟨(R u71 Z320 71),Z3985,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1103,(R u120 Z2054 120),(R u120 Z2891 120)⟩,⟨⟨Z535,Z4083,Z535,Z535⟩,(R u121 Z1277 121),(R (R Z2275 u106 106) u124 124),(R u57 Z3117 57)⟩,⟨Z765,(R u30 Z1609 30),Z2469,Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3922 u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z926,(R u101 Z1889 101),(R u120 Z2685 120)⟩,⟨⟨(R u7 Z344 7),(R Z4005 u22 22),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1135 7),Z2122,(R u57 Z2922 57)⟩,⟨⟨(R u74 Z586 74),(R Z4105 u106 106),(R u74 Z586 74),(R u74 Z586 74)⟩,(R (R Z1363 u28 28) u155 155),Z2330,(R (R Z3234 u64 64) u191 191)⟩,⟨Z788,(R u37 (R u1 Z1672 1) 37),(R u57 Z2499 57),Z3609⟩⟩,⟨⟨⟨Z162,Z3945,Z162,Z162⟩,Z968,(R u37 Z1913 37),Z2748⟩,⟨⟨(R u65 Z424 65),(R Z4025 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1199,Z2219,(R u121 Z2938 121)⟩,⟨⟨(R (R Z674 u10 10) u142 142),Z4130,(R (R Z674 u10 10) u142 142),(R (R Z674 u10 10) u142 142)⟩,Z1428,(R (R Z2381 u106 106) u126 126),Z3319⟩,⟨Z811,Z1735,(R (R Z2563 u58 58) u178 178),Z3670⟩⟩,⟨⟨⟨Z288,Z3965,Z288,Z288⟩,Z1017,(R u37 (R u7 Z1974 7) 37),Z2824⟩,⟨⟨Z496,Z4045,Z496,Z496⟩,(R u120 Z1226 120),(R u60 Z2235 60),(R u57 Z3011 57)⟩,⟨⟨(R u7 Z720 7),Z4161,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u30 Z1512 30),Z2420,Z3386⟩,⟨Z868,Z1813,(R Z2618 u179 179),Z3814⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3825,(R u1 Z6 1),(R u1 Z6 1)⟩,Z884,Z1822,Z2633⟩,⟨⟨(R Z295 u69 69),Z3970,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1022,Z2011,(R u120 Z2837 120)⟩,⟨⟨Z509,Z4068,Z509,Z509⟩,(R u57 Z1244 57),(R u60 Z2240 60),(R u121 Z3036 121)⟩,⟨(R u71 Z733 71),Z1558,Z2435,Z3427⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3909,(R u65 Z62 65),(R u65 Z62 65)⟩,Z907,Z1866,Z2657⟩,⟨⟨(R u71 Z330 71),(R Z3990 u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1112,Z2064,(R u120 Z2903 120)⟩,⟨⟨Z546,Z4088,Z546,Z546⟩,(R u74 Z1317 74),(R u37 Z2291 37),(R u121 (R u93 Z3150 93) 121)⟩,⟨Z773,Z1650,Z2480,Z3546⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3927,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z943,(R u101 Z1896 101),Z2700⟩,⟨⟨(R u71 Z369 71),(R Z4010 u22 22),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1148 7),(R (R (R Z2142 u10 10) u58 58) u170 170),(R u57 Z2927 57)⟩,⟨⟨(R (R Z625 u5 5) u29 29),Z4113,(R (R Z625 u5 5) u29 29),(R (R Z625 u5 5) u29 29)⟩,(R Z1388 u95 95),(R u62 Z2341 62),(R Z3260 u95 95)⟩,⟨Z796,(R u101 (R u65 Z1703 65) 101),(R u121 Z2523 121),Z3635⟩⟩,⟨⟨⟨Z183,Z3950,Z183,Z183⟩,Z982,(R u101 Z1936 101),(R u120 Z2780 120)⟩,⟨⟨(R u74 Z477 74),Z4033,(R u74 Z477 74),(R u74 Z477 74)⟩,(R u120 Z1212 120),Z2224,(R u121 Z2943 121)⟩,⟨⟨(R u74 Z685 74),(R Z4135 u106 106),(R u74 Z685 74),(R u74 Z685 74)⟩,(R Z1443 u124 124),Z2389,Z3325⟩,⟨(R Z833 u145 145),Z1757,Z2589,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3895,(R u65 Z22 65),(R u65 Z22 65)⟩,Z891,(R Z1842 u164 164),Z2641⟩,⟨⟨(R u7 Z306 7),Z3974,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u93 Z1051 93),(R Z2034 u56 56),Z2845⟩,⟨⟨Z522,Z4072,Z522,Z522⟩,(R Z1256 u29 29),Z2254,(R u121 Z3040 121)⟩,⟨(R u71 Z746 71),Z1563,(R (R Z2458 u64 64) u176 176),Z3469⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3914,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z911,Z1870,(R u60 Z2667 60)⟩,⟨⟨Z334,Z3994,Z334,Z334⟩,Z1121,(R u57 Z2076 57),(R u120 Z2908 120)⟩,⟨⟨(R (R Z571 u28 28) u140 140),Z4092,(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,(R u74 Z1334 74),(R u101 Z2310 101),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z777,(R (R Z1654 u94 94) u95 95),Z2485,Z3598⟩⟩,⟨⟨⟨Z155,Z3937,Z155,Z155⟩,Z950,(R u101 (R Z1904 u69 69) 101),(R u37 Z2716 37)⟩,⟨⟨(R u1 Z398 1),Z4017,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1165 71),Z2188,(R u121 Z2931 121)⟩,⟨⟨(R u93 Z637 93),Z4117,(R u93 Z637 93),(R u93 Z637 93)⟩,(R Z1392 u95 95),(R u62 Z2346 62),(R u120 Z3298 120)⟩,⟨Z800,Z1724,Z2541,Z3647⟩⟩,⟨⟨⟨Z187,Z3954,Z187,Z187⟩,(R (R Z996 u28 28) u148 148),(R u101 Z1940 101),(R u120 Z2792 120)⟩,⟨⟨(R u74 Z487 74),Z4038,(R u74 Z487 74),(R u74 Z487 74)⟩,Z1219,Z2228,(R (R (R Z2998 u106 106) u124 124) u126 126)⟩,⟨⟨(R u74 Z696 74),Z4142,(R u74 Z696 74),(R u74 Z696 74)⟩,(R u93 Z1490 93),Z2404,Z3352⟩,⟨(R u65 Z847 65),(R Z1763 u106 106),Z2593,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3899,(R u65 Z31 65),(R u65 Z31 65)⟩,Z897,Z1846,Z2645⟩,⟨⟨(R u7 Z316 7),Z3981,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u93 Z1064 93),(R u120 Z2051 120),(R u120 Z2887 120)⟩,⟨⟨Z529,Z4079,Z529,Z529⟩,(R u121 Z1271 121),(R (R Z2270 u106 106) u124 124),(R u62 (R u57 Z3110 57) 62)⟩,⟨Z759,(R Z1577 u29 29),Z2462,Z3489⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3919,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z921,(R u37 Z1880 37),(R u120 Z2679 120)⟩,⟨⟨(R u7 Z341 7),(R Z4002 u22 22),(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1127 u94 94),(R u121 Z2106 121),(R u57 Z2919 57)⟩,⟨⟨Z577,Z4102,Z577,Z577⟩,Z1355,(R u101 Z2322 101),Z3231⟩,⟨Z782,(R Z1658 u94 94),(R u57 Z2490 57),Z3603⟩⟩,⟨⟨⟨Z159,(R Z3941 u22 22),Z159,Z159⟩,Z964,(R u37 Z1908 37),(R u101 Z2736 101)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4022,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R Z1177 u95 95),(R Z2195 u171 171),(R u121 Z2935 121)⟩,⟨⟨Z652,Z4121,Z652,Z652⟩,Z1423,(R (R Z2376 u106 106) u126 126),(R (R Z3313 u124 124) u126 126)⟩,⟨Z804,Z1729,Z2557,Z3665⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),(R Z3961 u22 22),(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,Z1001,(R u37 (R u7 Z1962 7) 37),Z2806⟩,⟨⟨(R (R u74 Z491 74) u106 106),Z4042,(R (R u74 Z491 74) u106 106),(R (R u74 Z491 74) u106 106)⟩,(R u120 Z1223 120),Z2232,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u7 Z713 7),Z4152,(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R (R u93 Z1496 93) u94 94) u95 95),Z2414,Z3382⟩,⟨Z859,Z1788,Z2613,Z3757⟩⟩⟩,⟨⟨⟨⟨Z35,Z3903,Z35,Z35⟩,Z903,Z1854,Z2650⟩,⟨⟨(R u71 Z321 71),Z3986,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1105,Z2055,(R u120 Z2892 120)⟩,⟨⟨Z538,Z4084,Z538,Z538⟩,(R u121 (R u93 Z1279 93) 121),Z2276,(R u121 Z3142 121)⟩,⟨Z768,Z1614,Z2470,Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3923,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z932,(R u101 Z1890 101),(R u120 Z2686 120)⟩,⟨⟨(R u71 Z361 71),(R Z4006 u22 22),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1137 7),Z2128,(R u57 Z2923 57)⟩,⟨⟨(R u74 Z587 74),Z4106,(R u74 Z587 74),(R u74 Z587 74)⟩,(R (R Z1364 u28 28) u155 155),(R u62 Z2332 62),(R (R Z3235 u64 64) u191 191)⟩,⟨Z790,(R u37 (R u1 Z1677 1) 37),(R u57 Z2503 57),Z3610⟩⟩,⟨⟨⟨Z163,Z3946,Z163,Z163⟩,Z969,(R u101 Z1932 101),Z2753⟩,⟨⟨(R u65 Z431 65),Z4026,(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R Z1205 u22 22) u56 56),Z2220,(R u121 Z2939 121)⟩,⟨⟨(R u74 Z679 74),Z4131,(R u74 Z679 74),(R u74 Z679 74)⟩,Z1431,Z2382,Z3321⟩,⟨(R u1 Z814 1),Z1737,(R (R Z2565 u58 58) u178 178),Z3689⟩⟩,⟨⟨⟨Z289,Z3966,Z289,Z289⟩,Z1018,(R u101 (R u71 Z1988 71) 101),(R Z2829 u56 56)⟩,⟨⟨Z497,Z4049,Z497,Z497⟩,(R u120 Z1227 120),Z2236,(R u57 Z3012 57)⟩,⟨(R u7 Z722 7),(R u62 (R u30 Z1513 30) 62),Z2424,Z3388⟩,⟨Z873,Z1814,(R Z2619 u179 179),Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3854,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z885 u22 22),Z1825,Z2637⟩,⟨⟨(R u7 Z303 7),(R Z3971 u106 106),(R u7 Z303 7),(R u7 Z303 7)⟩,Z1023,Z2022,(R u120 Z2839 120)⟩,⟨⟨Z512,Z4069,Z512,Z512⟩,(R u57 Z1245 57),Z2241,(R u121 Z3037 121)⟩,⟨(R u71 Z736 71),Z1559,Z2439,Z3430⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3910,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z908,Z1867,(R u60 Z2661 60)⟩,⟨⟨(R u71 Z331 71),Z3991,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1114,(R u57 Z2067 57),(R u120 Z2904 120)⟩,⟨⟨Z551,Z4089,Z551,Z551⟩,(R u74 Z1328 74),(R Z2299 u173 173),(R u62 Z3166 62)⟩,⟨Z774,Z1651,Z2482,Z3550⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3928,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z945,(R u101 Z1898 101),(R u37 Z2703 37)⟩,⟨⟨(R u71 Z370 71),(R Z4011 u22 22),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1149 7),(R (R (R Z2143 u10 10) u58 58) u170 170),(R u57 Z2928 57)⟩,⟨⟨(R u93 Z628 93),(R Z4114 u106 106),(R u93 Z628 93),(R u93 Z628 93)⟩,(R Z1389 u95 95),Z2342,(R Z3261 u95 95)⟩,⟨Z797,(R u101 (R u65 Z1704 65) 101),(R u121 Z2525 121),Z3641⟩⟩,⟨⟨⟨Z184,(R Z3951 u106 106),Z184,Z184⟩,(R (R Z992 u28 28) u148 148),(R u101 Z1937 101),(R u120 Z2783 120)⟩,⟨⟨(R u74 Z478 74),Z4035,(R u74 Z478 74),(R u74 Z478 74)⟩,Z1213,Z2225,(R u121 Z2944 121)⟩,⟨⟨Z687,(R Z4139 u106 106),Z687,Z687⟩,(R Z1444 u124 124),Z2392,Z3327⟩,⟨(R u65 Z840 65),(R Z1759 u106 106),Z2590,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3896,(R u65 Z23 65),(R u65 Z23 65)⟩,Z892,(R Z1843 u164 164),Z2642⟩,⟨⟨(R u7 Z312 7),Z3975,(R u7 Z312 7),(R u7 Z312 7)⟩,(R u93 Z1054 93),(R Z2035 u56 56),Z2850⟩,⟨⟨Z523,Z4073,Z523,Z523⟩,(R u121 Z1265 121),Z2256,(R u121 Z3041 121)⟩,⟨(R u71 Z749 71),Z1571,(R (R Z2459 u64 64) u176 176),Z3472⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3915,(R u65 Z67 65),(R u65 Z67 65)⟩,Z914,(R u37 Z1873 37),(R u120 Z2674 120)⟩,⟨⟨(R u7 Z338 7),Z3998,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1123 u94 94),(R u57 Z2080 57),(R u120 Z2909 120)⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u140 140),Z4093,(R (R (R Z572 u10 10) u28 28) u140 140),(R (R (R Z572 u10 10) u28 28) u140 140)⟩,(R Z1336 u94 94),(R u101 Z2311 101),Z3211⟩,⟨Z778,(R (R Z1655 u94 94) u95 95),Z2486,Z3599⟩⟩,⟨⟨⟨Z156,Z3938,Z156,Z156⟩,Z952,Z1905,(R Z2722 u181 181)⟩,⟨⟨(R u1 Z401 1),Z4019,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u71 Z1167 71),(R Z2191 u171 171),(R u121 Z2932 121)⟩,⟨⟨(R u93 Z641 93),Z4118,(R u93 Z641 93),(R u93 Z641 93)⟩,(R Z1393 u95 95),(R u62 Z2348 62),(R u120 Z3299 120)⟩,⟨Z801,Z1726,Z2545,Z3651⟩⟩,⟨⟨⟨Z188,Z3955,Z188,Z188⟩,Z997,(R u101 Z1941 101),(R u120 Z2795 120)⟩,⟨⟨(R (R u74 Z488 74) u106 106),Z4039,(R (R u74 Z488 74) u106 106),(R (R u74 Z488 74) u106 106)⟩,Z1220,(R u60 Z2229 60),Z2999⟩,⟨⟨(R Z702 u94 94),Z4146,(R Z702 u94 94),(R Z702 u94 94)⟩,(R u93 Z1493 93),Z2408,Z3353⟩,⟨(R u65 Z849 65),Z1765,Z2594,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3900,(R u65 Z32 65),(R u65 Z32 65)⟩,Z899,Z1849,Z2646⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3982,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u93 Z1067 93),Z2052,(R u120 Z2888 120)⟩,⟨⟨Z531,Z4080,Z531,Z531⟩,(R u121 (R u93 Z1274 93) 121),(R (R Z2272 u106 106) u124 124),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z762,Z1606,Z2463,Z3495⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3920,(R u65 Z71 65),(R u65 Z71 65)⟩,Z922,(R u37 Z1885 37),(R u120 Z2680 120)⟩,⟨⟨(R u7 Z342 7),(R Z4003 u22 22),(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1128 u94 94),(R u121 Z2109 121),(R u57 Z2920 57)⟩,⟨⟨Z578,Z4103,Z578,Z578⟩,Z1358,Z2325,(R (R Z3232 u64 64) u191 191)⟩,⟨Z785,Z1659,(R u57 Z2493 57),Z3604⟩⟩,⟨⟨⟨Z160,Z3942,Z160,Z160⟩,Z966,(R u37 Z1910 37),(R u101 Z2742 101)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4023,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1182,Z2217,(R u121 Z2936 121)⟩,⟨⟨(R u30 Z655 30),Z4122,(R u30 Z655 30),(R u30 Z655 30)⟩,Z1425,(R (R Z2378 u106 106) u126 126),Z3317⟩,⟨Z806,Z1732,Z2560,Z3666⟩⟩,⟨⟨⟨Z285,Z3962,Z285,Z285⟩,Z1005,(R u37 (R u7 Z1971 7) 37),Z2817⟩,⟨⟨(R (R u74 Z492 74) u106 106),Z4043,(R (R u74 Z492 74) u106 106),(R (R u74 Z492 74) u106 106)⟩,(R u120 Z1224 120),(R u60 Z2233 60),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u7 Z714 7),Z4153,(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R (R u93 Z1497 93) u94 94) u95 95),Z2415,Z3384⟩,⟨Z864,Z1791,(R Z2615 u179 179),Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3904,(R u1 Z38 1),(R u1 Z38 1)⟩,Z904,Z1861,Z2651⟩,⟨⟨(R u71 Z322 71),Z3987,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1106,(R u120 Z2056 120),(R u120 Z2894 120)⟩,⟨⟨Z540,(R Z4085 u106 106),Z540,Z540⟩,(R u121 (R u93 Z1280 93) 121),(R u37 Z2278 37),(R u121 Z3143 121)⟩,⟨Z769,(R u30 Z1620 30),Z2473,Z3519⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3924,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z935,(R u101 Z1891 101),Z2689⟩,⟨⟨(R u71 Z364 71),(R Z4007 u22 22),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u7 Z1139 7),(R (R Z2138 u58 58) u170 170),(R u57 Z2924 57)⟩,⟨⟨(R u74 Z588 74),Z4107,(R u74 Z588 74),(R u74 Z588 74)⟩,(R (R Z1365 u28 28) u155 155),Z2333,(R (R Z3236 u64 64) u191 191)⟩,⟨Z791,(R u37 (R u1 Z1678 1) 37),Z2511,Z3613⟩⟩,⟨⟨⟨Z164,Z3947,Z164,Z164⟩,Z970,(R u101 Z1933 101),(R u62 Z2758 62)⟩,⟨⟨(R u74 Z467 74),Z4027,(R u74 Z467 74),(R u74 Z467 74)⟩,(R (R Z1206 u22 22) u56 56),Z2221,(R u121 Z2940 121)⟩,⟨⟨Z680,(R Z4132 u106 106),Z680,Z680⟩,Z1432,Z2383,Z3322⟩,⟨(R u1 Z823 1),Z1750,(R (R Z2566 u58 58) u178 178),Z3690⟩⟩,⟨⟨⟨Z290,Z3967,Z290,Z290⟩,Z1019,(R u101 (R u71 Z1997 71) 101),(R Z2830 u56 56)⟩,⟨⟨Z499,Z4065,Z499,Z499⟩,(R u120 Z1228 120),(R u60 Z2237 60),(R u57 Z3013 57)⟩,⟨(R u7 Z723 7),(R u62 (R u30 Z1516 30) 62),Z2430,Z3390⟩,⟨Z878,Z1817,(R Z2620 u179 179),Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z887 u22 22),Z1831,Z2638⟩,⟨⟨(R u7 Z304 7),Z3972,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R (R Z1047 u5 5) u22 22) u29 29),Z2026,(R u120 Z2841 120)⟩,⟨⟨Z515,(R Z4070 u106 106),Z515,Z515⟩,(R u57 Z1250 57),(R u60 Z2242 60),(R u121 Z3038 121)⟩,⟨(R u71 Z740 71),Z1560,Z2444,Z3443⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3912,(R u65 Z64 65),(R u65 Z64 65)⟩,Z909,Z1868,(R u60 Z2662 60)⟩,⟨⟨(R u71 Z332 71),Z3992,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1115,(R u57 Z2070 57),(R u120 Z2906 120)⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u140 140),Z4090,(R (R (R Z569 u10 10) u28 28) u140 140),(R (R (R Z569 u10 10) u28 28) u140 140)⟩,Z1329,(R u101 Z2304 101),(R u62 (R u30 Z3167 30) 62)⟩,⟨Z775,Z1652,Z2483,Z3551⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3929,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z947,(R u101 Z1899 101),(R u37 Z2706 37)⟩,⟨⟨Z386,(R Z4012 u22 22),Z386,Z386⟩,(R u71 Z1158 71),Z2170,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R u93 Z631 93),(R Z4115 u106 106),(R u93 Z631 93),(R u93 Z631 93)⟩,(R Z1390 u95 95),(R u62 Z2343 62),(R Z3262 u95 95)⟩,⟨Z798,Z1712,(R u121 Z2529 121),Z3644⟩⟩,⟨⟨⟨Z185,Z3952,Z185,Z185⟩,(R (R Z994 u28 28) u148 148),(R u101 Z1938 101),Z2786⟩,⟨⟨(R u74 Z480 74),Z4036,(R u74 Z480 74),(R u74 Z480 74)⟩,(R u120 Z1215 120),(R u60 Z2226 60),(R u121 Z2945 121)⟩,⟨⟨(R u74 Z689 74),Z4140,(R u74 Z689 74),(R u74 Z689 74)⟩,(R Z1445 u124 124),Z2394,Z3328⟩,⟨(R u65 Z843 65),(R Z1760 u106 106),Z2591,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3897,(R u65 Z25 65),(R u65 Z25 65)⟩,Z894,(R Z1844 u164 164),Z2643⟩,⟨⟨(R u7 Z314 7),Z3979,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u93 Z1058 93),Z2048,Z2858⟩,⟨⟨Z525,Z4074,Z525,Z525⟩,(R u121 (R u93 Z1268 93) 121),Z2258,Z3105⟩,⟨(R Z754 u95 95),Z1572,(R (R Z2460 u64 64) u176 176),Z3473⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3916,(R u65 Z68 65),(R u65 Z68 65)⟩,Z917,(R u37 Z1875 37),Z2676⟩,⟨⟨(R u7 Z339 7),(R Z3999 u22 22),(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1124 u94 94),Z2086,(R u120 Z2910 120)⟩,⟨⟨(R u74 Z573 74),Z4094,(R u74 Z573 74),(R u74 Z573 74)⟩,Z1341,(R u101 Z2317 101),Z3226⟩,⟨Z779,(R (R Z1656 u94 94) u95 95),Z2487,Z3601⟩⟩,⟨⟨⟨Z157,Z3939,Z157,Z157⟩,Z958,(R u37 Z1906 37),(R u101 Z2729 101)⟩,⟨⟨(R u1 Z402 1),Z4020,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u71 Z1171 71),(R Z2193 u171 171),(R u121 Z2933 121)⟩,⟨⟨(R u93 Z644 93),Z4119,(R u93 Z644 93),(R u93 Z644 93)⟩,Z1421,Z2359,Z3300⟩,⟨Z802,Z1727,Z2547,Z3661⟩⟩,⟨⟨⟨Z189,Z3959,Z189,Z189⟩,Z999,Z1957,Z2798⟩,⟨⟨(R (R u74 Z489 74) u106 106),Z4040,(R (R u74 Z489 74) u106 106),(R (R u74 Z489 74) u106 106)⟩,(R u120 Z1221 120),Z2230,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z705,Z4147,Z705,Z705⟩,(R (R (R u93 Z1494 93) u94 94) u95 95),Z2409,Z3359⟩,⟨(R u65 Z851 65),Z1773,Z2600,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3901 u22 22),(R u65 Z33 65),(R u65 Z33 65)⟩,Z901,Z1851,Z2647⟩,⟨⟨(R u71 Z319 71),Z3984,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1072 u69 69),(R u120 Z2053 120),(R u120 Z2889 120)⟩,⟨⟨Z532,Z4082,Z532,Z532⟩,(R u121 Z1276 121),(R (R Z2273 u106 106) u124 124),(R u57 Z3116 57)⟩,⟨Z764,(R u30 Z1608 30),Z2465,Z3500⟩⟩,⟨⟨⟨Z88,(R Z3921 u106 106),Z88,Z88⟩,Z924,(R u37 (R Z1888 u5 5) 37),Z2683⟩,⟨⟨(R u7 Z343 7),(R Z4004 u22 22),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1129,(R Z2112 u106 106),(R u57 Z2921 57)⟩,⟨⟨(R u74 Z583 74),Z4104,(R u74 Z583 74),(R u74 Z583 74)⟩,(R (R Z1362 u28 28) u155 155),Z2329,(R (R Z3233 u64 64) u191 191)⟩,⟨Z787,(R u37 (R u1 Z1666 1) 37),(R u57 Z2497 57),Z3608⟩⟩,⟨⟨⟨Z161,Z3943,Z161,Z161⟩,Z967,(R u37 Z1911 37),(R u101 Z2746 101)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4024,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,Z1187,Z2218,(R u121 Z2937 121)⟩,⟨⟨(R u30 Z668 30),Z4123,(R u30 Z668 30),(R u30 Z668 30)⟩,Z1426,(R (R Z2380 u106 106) u126 126),Z3318⟩,⟨Z809,Z1734,(R (R Z2562 u58 58) u178 178),Z3668⟩⟩,⟨⟨⟨Z287,Z3963,Z287,Z287⟩,Z1008,(R u37 (R u7 Z1973 7) 37),Z2821⟩,⟨⟨Z493,Z4044,Z493,Z493⟩,Z1225,Z2234,(R u57 Z3010 57)⟩,⟨⟨(R u7 Z716 7),Z4157,(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R u93 Z1498 93) u94 94),Z2418,Z3385⟩,⟨Z866,Z1799,(R Z2616 u179 179),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3905,(R u1 Z39 1),(R u1 Z39 1)⟩,Z905,Z1864,(R u60 Z2655 60)⟩,⟨⟨(R u71 Z327 71),Z3988,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1108,(R u120 Z2057 120),(R u120 Z2896 120)⟩,⟨⟨Z541,(R Z4086 u106 106),Z541,Z541⟩,Z1288,(R u37 Z2281 37),(R u121 (R u93 Z3144 93) 121)⟩,⟨Z770,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2474,Z3524⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3925,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z938,(R u101 Z1892 101),(R u120 Z2692 120)⟩,⟨⟨(R u71 Z365 71),(R (R Z4008 u22 22) u106 106),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1143 7),(R (R (R Z2140 u10 10) u58 58) u170 170),(R u57 Z2925 57)⟩,⟨⟨Z597,Z4108,Z597,Z597⟩,(R (R Z1366 u28 28) u155 155),(R u62 Z2335 62),Z3258⟩,⟨Z794,(R u101 (R u65 Z1692 65) 101),(R u121 Z2516 121),Z3632⟩⟩,⟨⟨⟨Z179,Z3948,Z179,Z179⟩,Z973,(R u101 Z1934 101),(R u62 Z2770 62)⟩,⟨⟨(R u74 Z469 74),Z4028,(R u74 Z469 74),(R u74 Z469 74)⟩,Z1209,Z2222,(R u121 Z2941 121)⟩,⟨⟨Z682,(R Z4133 u106 106),Z682,Z682⟩,Z1434,Z2385,Z3323⟩,⟨(R u1 Z825 1),Z1751,(R (R Z2567 u58 58) u178 178),Z3694⟩⟩,⟨⟨⟨Z292,Z3968,Z292,Z292⟩,Z1020,(R u101 (R u71 Z1999 71) 101),(R u120 Z2833 120)⟩,⟨⟨Z500,Z4066,Z500,Z500⟩,Z1235,Z2238,(R u57 Z3014 57)⟩,⟨(R u7 Z725 7),(R u62 (R u30 Z1519 30) 62),Z2432,Z3424⟩,⟨Z879,Z1818,Z2630,Z3823⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
