import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3375457) (lf 286725) (lf 286725)) (node (lf 11208532131) (lf 16644866148) (lf 11208532131) (lf 11208532131)) (lf 811075) (lf 13208364209366475784230)) (node (node (lf 9887797121270329483268) (lf 12886007872) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 10920688686960707141640) (lf 15906480325) (lf 61030076833839)) (node (node (lf 117110136348821) (lf 116559507521576) (lf 117110136348821) (lf 117110136348821)) (lf 106114751783081) (lf 1540282755513466902) (lf 210014909087838)) (node (node (lf 10478164982626875817996) (lf 12885450816) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 4362412057) (lf 139103322218701) (lf 3195179))) (node (node (node (lf 4630683653) (lf 3506535) (lf 4630683653) (lf 4630683653)) (lf 55528894341157) (lf 125907840344261) (lf 16711983273)) (node (node (lf 1140957193) (lf 1966215) (lf 1140957193) (lf 1140957193)) (lf 10994736874783114616866) (lf 44535388905489) (lf 811059)) (node (node (lf 100615985504407) (lf 123156845821996) (lf 100615985504407) (lf 100615985504407)) (lf 3691421747) (lf 136904298930389) (lf 3457285)) (node (node (lf 6375596055) (lf 15033172035) (lf 6375596055) (lf 6375596055)) (lf 12550840477) (lf 778271) (lf 3522871))) (node (node (node (lf 581639) (lf 3252619) (lf 581639) (lf 581639)) (lf 99517413499013) (lf 12101460473106039095304) (lf 15906726115)) (node (node (lf 3422773267) (lf 116558433779736) (lf 3422773267) (lf 3422773267)) (lf 11068532857727317475340) (lf 696403) (lf 16577781943)) (node (node (lf 119307280507017) (lf 125356405981236) (lf 119307280507017) (lf 119307280507017)) (lf 1482805) (lf 104576584825608357357961242) (lf 3326223)) (node (node (lf 35736342749209) (lf 125357748158536) (lf 35736342749209) (lf 35736342749209)) (lf 1135012671697289372) (lf 1013431976714698912) (lf 3178821))) (node (node (node (lf 92918464454789) (lf 3506559) (lf 92918464454789) (lf 92918464454789)) (lf 88859811084653856798556166) (lf 1925315) (lf 132507057873069)) (node (node (lf 46731190509573) (lf 123155772080156) (lf 46731190509573) (lf 46731190509573)) (lf 12819243183) (lf 12544182333624451366932) (lf 16980598971)) (node (node (lf 10404368998033204142098) (lf 16107618358) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 135801968320663) (lf 68725987057741) (lf 3522845)) (node (node (lf 88521223381137) (lf 2031823) (lf 88521223381137) (lf 88521223381137)) (lf 106115691372703) (lf 1876069) (lf 3391829)))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 1335429) (lf 1335429)) (node (lf 8338730055520019054755) (lf 138553901154406) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1859779) (lf 16711999717)) (node (node (lf 9961593105864873607174) (lf 1695751) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 97318121824393) (lf 15906480269) (lf 132507192090799)) (node (node (lf 7822230218758660702340) (lf 16107503656) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 97318390276241) (lf 1777753) (lf 1720442135247568958)) (node (node (lf 14832345243) (lf 13893107776) (lf 14832345243) (lf 14832345243)) (lf 11585104751532957909034) (lf 8265136760400524181660) (lf 3522861))) (node (node (node (lf 11074084997) (lf 3309933) (lf 11074084997) (lf 11074084997)) (lf 95119098552483) (lf 125908377182341) (lf 16174882985)) (node (node (lf 82209907429036952849055752) (lf 85772107743256) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 102815948431523) (lf 123709085556937) (lf 2023651)) (node (node (lf 1253401) (lf 16644407340) (lf 1253401) (lf 1253401)) (lf 3959873587) (lf 136903762026649) (lf 3383707)) (node (node (lf 12819112095) (lf 15435874371) (lf 12819112095) (lf 12819112095)) (lf 12953493677) (lf 53332690051153) (lf 3309881))) (node (node (node (lf 1630343) (lf 3375485) (lf 1630343) (lf 1630343)) (lf 6641602578041397330052) (lf 13490495625) (lf 9224444023324234498218)) (node (node (lf 14161207443) (lf 16107372568) (lf 14161207443) (lf 14161207443)) (lf 8707655931444491223180) (lf 679955) (lf 2056315)) (node (node (lf 972865490711134356) (lf 138550545711156) (lf 972865490711134356) (lf 972865490711134356)) (lf 12148056213) (lf 14967070875) (lf 3490067)) (node (node (lf 35736342732817) (lf 138551887888456) (lf 35736342732817) (lf 35736342732817)) (lf 4362592315) (lf 6913040483) (lf 3457353))) (node (node (node (lf 110511187435657) (lf 10470088732) (lf 110511187435657) (lf 110511187435657)) (lf 127005875314855) (lf 5436448837) (lf 132507057823949)) (node (node (lf 86321931657363) (lf 16644276252) (lf 86321931657363) (lf 86321931657363)) (lf 16040452263) (lf 119311307530389) (lf 2072701)) (node (node (lf 102815008776339) (lf 12482797626) (lf 102815008776339) (lf 102815008776339)) (lf 1107986125593821334) (lf 51132995575837) (lf 3359011)) (node (node (lf 106113677861009) (lf 125358553464916) (lf 106113677861009) (lf 106113677861009)) (lf 860289795624386718) (lf 1603340847750594596) (lf 3539285)))) (node (node (node (node (lf 1335443) (lf 3424613) (lf 1335443) (lf 1335443)) (lf 29140078338083) (lf 55531042054213) (lf 16175128745)) (node (node (lf 1695889) (lf 14228185172) (lf 1695889) (lf 1695889)) (lf 792726454291169416) (lf 778319) (lf 16175177905)) (node (node (lf 2080579607) (lf 100067101294636) (lf 2080579607) (lf 2080579607)) (lf 132503030833297) (lf 6510288969) (lf 3227907)) (node (node (lf 8117288054694580748428) (lf 126456722931776) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12819325099) (lf 9298167940976408625308) (lf 3424565))) (node (node (node (lf 13221601413) (lf 3309935) (lf 13221601413) (lf 13221601413)) (lf 125905692565667) (lf 6912811079) (lf 1117024664419893416)) (node (node (lf 11879456905) (lf 100065759117336) (lf 11879456905) (lf 11879456905)) (lf 837765199746654370) (lf 132505178579089) (lf 2056403)) (node (node (lf 1677910025) (lf 105565196386356) (lf 1677910025) (lf 1677910025)) (lf 12282405043) (lf 136903761928345) (lf 3178765)) (node (node (lf 12819095703) (lf 2031683) (lf 12819095703) (lf 12819095703)) (lf 16980123821) (lf 12986944728738332016672) (lf 3473723))) (node (node (node (lf 40133852209157) (lf 3473789) (lf 40133852209157) (lf 40133852209157)) (lf 8412526040113757855876) (lf 12175328519692063703106) (lf 68726792478765)) (node (node (lf 29139004465171) (lf 94568469331996) (lf 29139004465171) (lf 29139004465171)) (lf 3154468903) (lf 1744981) (lf 8389615675)) (node (node (lf 1269787) (lf 13087719478) (lf 1269787) (lf 1269787)) (lf 4228309015) (lf 68725987057755) (lf 3227927)) (node (node (lf 53330676293657) (lf 15034081376) (lf 53330676293657) (lf 53330676293657)) (lf 4228341815) (lf 6913024035) (lf 3244363))) (node (node (node (lf 7379454313395251101828) (lf 11543830572) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 6715398561535624495238) (lf 7315497029) (lf 132507057627309)) (node (node (lf 117110136283283) (lf 100066832859176) (lf 117110136283283) (lf 117110136283283)) (lf 35737416622125) (lf 990910679573217476) (lf 1711436586065690716)) (node (node (lf 981886983952621714) (lf 13893058618) (lf 981886983952621714) (lf 981886983952621714)) (lf 3691421737) (lf 123709890978005) (lf 3178789)) (node (node (lf 8264866511433774596240) (lf 138552693194836) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 4362477601) (lf 15906676933) (lf 3473751)))) (node (node (node (node (lf 1089541) (lf 3359079) (lf 1089541) (lf 1089541)) (lf 55528357437477) (lf 55531042021381) (lf 16712081637)) (node (node (lf 1695903) (lf 15301927012) (lf 1695903) (lf 1695903)) (lf 58826892337187) (lf 1827023) (lf 1007715)) (node (node (lf 3691241495) (lf 13087637548) (lf 3691241495) (lf 3691241495)) (lf 132504104607889) (lf 53332287332377) (lf 3293443)) (node (node (lf 2080595991) (lf 13423370312) (lf 2080595991) (lf 2080595991)) (lf 12953542829) (lf 794719) (lf 3408183))) (node (node (node (lf 7231862348606289805445) (lf 3424627) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125905692598437) (lf 44535120453701) (lf 7315742763)) (node (node (lf 1204243) (lf 13087473688) (lf 1204243) (lf 1204243)) (lf 59926672416811) (lf 8855446076609906966728) (lf 1728691)) (node (node (lf 84122774184073) (lf 12080242740) (lf 84122774184073) (lf 84122774184073)) (lf 12550856883) (lf 1117015867454455960) (lf 3211535)) (node (node (lf 1318945) (lf 13422420040) (lf 1318945) (lf 1318945)) (lf 16980025501) (lf 123709622460577) (lf 3375425))) (node (node (node (lf 40134926082057) (lf 3383707) (lf 40134926082057) (lf 40134926082057)) (lf 56628540153895) (lf 1925325) (lf 68726792233005)) (node (node (lf 29139004497941) (lf 105563585773596) (lf 29139004497941) (lf 29139004497941)) (lf 7449600047) (lf 46734814781461) (lf 8255266875)) (node (node (lf 50029725442067) (lf 116560447045686) (lf 50029725442067) (lf 50029725442067)) (lf 105015642841255) (lf 68725718605853) (lf 3195163)) (node (node (lf 88521357631641) (lf 15436734566) (lf 88521357631641) (lf 88521357631641)) (lf 106115691405495) (lf 15772475619) (lf 3440973))) (node (node (node (lf 42333143965709) (lf 12214919222) (lf 42333143965709) (lf 42333143965709)) (lf 2751782949) (lf 14027432133) (lf 9298240007368015970476)) (node (node (lf 99516071190661) (lf 13087604776) (lf 99516071190661) (lf 99516071190661)) (lf 35737416572945) (lf 990910679573102740) (lf 16980484317)) (node (node (lf 51129237069837) (lf 126456320278586) (lf 51129237069837) (lf 51129237069837)) (lf 3691323417) (lf 121510733455517) (lf 3309863)) (node (node (lf 2886000675) (lf 16644833376) (lf 2886000675) (lf 2886000675)) (lf 106115624206496) (lf 1612349146651181126) (lf 3391835))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3408225) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11476967587) (lf 138553766936676) (lf 11476967587) (lf 11476967587)) (lf 1614019) (lf 16040911015)) (node (node (lf 95117487743109) (lf 1105987) (lf 95117487743109) (lf 95117487743109)) (lf 97318121824421) (lf 13758931085) (lf 7449927727)) (node (node (lf 117110136283269) (lf 123156577386536) (lf 117110136283269) (lf 117110136283269)) (lf 132503030849705) (lf 1540279456575832086) (lf 210014909087806)) (node (node (lf 10478164982626875768844) (lf 13087801408) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 1405158271735988248) (lf 139103053717709) (lf 3309867))) (node (node (node (lf 4630814725) (lf 3539303) (lf 4630814725) (lf 4630814725)) (lf 55528357404677) (lf 125908377215173) (lf 15369576617)) (node (node (lf 2214731789) (lf 2031623) (lf 2214731789) (lf 2214731789)) (lf 10994736881380318601250) (lf 53331750363153) (lf 679987)) (node (node (lf 100615985488019) (lf 125355869110316) (lf 100615985488019) (lf 100615985488019)) (lf 3959857203) (lf 123709622493337) (lf 3514795)) (node (node (lf 86441664369572614550798358) (lf 15033983072) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 16980074677) (lf 123160269275294) (lf 3211577))) (node (node (node (lf 1122439) (lf 3449251) (lf 1122439) (lf 1122439)) (lf 125906229502117) (lf 14027399365) (lf 16846266603)) (node (node (lf 82814444134824463330082835) (lf 123155503644696) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11068532859376786243596) (lf 6107603027) (lf 136356019617974)) (node (node (lf 119307817394325) (lf 126455917625396) (lf 119307817394325) (lf 119307817394325)) (lf 3557072917) (lf 14967087323) (lf 3440913)) (node (node (lf 53330676293663) (lf 126457259802696) (lf 53330676293663) (lf 53330676293663)) (lf 1135009372759752860) (lf 1013431976446263456) (lf 3375433))) (node (node (node (lf 92919001325701) (lf 3539327) (lf 92919001325701) (lf 92919001325701)) (lf 96218610196643) (lf 1925339) (lf 139104127639781)) (node (node (lf 46732801187861) (lf 125354795368476) (lf 46732801187861) (lf 46732801187861)) (lf 11745452199) (lf 12544200348022960848916) (lf 16846250171)) (node (node (lf 10404369013426501148690) (lf 16644489270) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 855784546461073558) (lf 53332555702301) (lf 3440927)) (node (node (lf 106113677893785) (lf 16912449615) (lf 106113677893785) (lf 106113677893785)) (lf 105015911309487) (lf 59930162520101) (lf 3424597)))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 2031856) (lf 1351717) (lf 1351717)) (lf 1613893) (lf 15504023721)) (node (node (lf 1187975) (lf 1105999) (lf 1187975) (lf 1187975)) (lf 11879653543) (lf 1695823) (lf 132507192058031)) (node (node (lf 7822230220957683957892) (lf 16644374568) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 132503030833321) (lf 6510288981) (lf 3162371)) (node (node (lf 10537312397) (lf 116561118134336) (lf 10537312397) (lf 10537312397)) (lf 11585104751532957909018) (lf 9298167940976811344028) (lf 3457327))) (node (node (node (lf 13221568645) (lf 3211631) (lf 13221568645) (lf 13221568645)) (lf 99517145063587) (lf 8412670172896167502018) (lf 16711753897)) (node (node (lf 10805715085) (lf 92369177608216) (lf 10805715085) (lf 10805715085)) (lf 129204227498147) (lf 114912724066449) (lf 2023635)) (node (node (lf 13745439023113) (lf 138550008840236) (lf 13745439023113) (lf 13745439023113)) (lf 3691405331) (lf 136904298930377) (lf 3178761)) (node (node (lf 14966595743) (lf 15436636262) (lf 14966595743) (lf 14966595743)) (lf 12953493661) (lf 12986944728738600517712) (lf 3359035))) (node (node (node (lf 1122313) (lf 3391869) (lf 1122313) (lf 1122313)) (lf 8412526040113757855906) (lf 14564270217) (lf 1941613)) (node (node (lf 7748434236364146507923) (lf 16644243480) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3288719403) (lf 14698586323) (lf 1024123)) (node (node (lf 972861642219094152) (lf 102266795671606) (lf 972861642219094152) (lf 972861642219094152)) (lf 99517749035156) (lf 9224371956933029675162) (lf 3522835)) (node (node (lf 53328528777233) (lf 14227767375) (lf 53328528777233) (lf 53328528777233)) (lf 4362592311) (lf 7181475939) (lf 3490121))) (node (node (node (lf 110512261177481) (lf 11274616839) (lf 110512261177481) (lf 110512261177481)) (lf 100617059360931) (lf 6241787981) (lf 132507057823917)) (node (node (lf 99516071190675) (lf 138548935098396) (lf 99516071190675) (lf 99516071190675)) (lf 16040583343) (lf 121510599237829) (lf 1711436586065690716)) (node (node (lf 837756402579759250) (lf 13087752250) (lf 837756402579759250) (lf 837756402579759250)) (lf 1107989974220062870) (lf 68725718556701) (lf 3391779)) (node (node (lf 123705863905425) (lf 126458065109076) (lf 123705863905425) (lf 123705863905425)) (lf 1581121) (lf 1603336999258325028) (lf 3359063)))) (node (node (node (node (lf 1597587) (lf 3457381) (lf 1597587) (lf 1597587)) (lf 55528357404707) (lf 46734143692805) (lf 16711999689)) (node (node (lf 1302663) (lf 15033171975) (lf 1302663) (lf 1302663)) (lf 1400875) (lf 909391) (lf 132507057660081)) (node (node (lf 3691192343) (lf 102266124582956) (lf 3691192343) (lf 3691192343)) (lf 106114751733905) (lf 6510288921) (lf 3252619)) (node (node (lf 1302559) (lf 16107700288) (lf 1302559) (lf 1302559)) (lf 16845889723) (lf 1826911) (lf 3473717))) (node (node (node (lf 11074183301) (lf 3482023) (lf 11074183301) (lf 11074183301)) (lf 125906229436579) (lf 927851487757353094) (lf 1117024664285675688)) (node (node (lf 14026940553) (lf 102264782405656) (lf 14026940553) (lf 14026940553)) (lf 1053937981860438178) (lf 132506252353737) (lf 2056371)) (node (node (lf 2214797333) (lf 12080144436) (lf 2214797333) (lf 2214797333)) (lf 12550840499) (lf 1117015867454554312) (lf 3195149)) (node (node (lf 14966579351) (lf 2031811) (lf 14966579351) (lf 14966579351)) (lf 16980123805) (lf 123710025212121) (lf 3522875))) (node (node (node (lf 40134925950981) (lf 3506557) (lf 40134925950981) (lf 40134925950981)) (lf 1368103) (lf 1695949) (lf 68726792429645)) (node (node (lf 46731190509587) (lf 98966515908636) (lf 46731190509587) (lf 46731190509587)) (lf 7449468971) (lf 48933972369477) (lf 1007723)) (node (node (lf 17044376608787) (lf 109963377180726) (lf 17044376608787) (lf 17044376608787)) (lf 3691307031) (lf 53332555816989) (lf 3277079)) (node (node (lf 53330676293649) (lf 15301640271) (lf 53330676293649) (lf 53330676293649)) (lf 4228341807) (lf 15504023779) (lf 3260747))) (node (node (node (lf 7379454317793297612932) (lf 12080021511) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 8486285992611741450374) (lf 5167947789) (lf 139104127590605)) (node (node (lf 86321931657349) (lf 102265856147496) (lf 86321931657349) (lf 86321931657349)) (lf 35737416605737) (lf 990910679573217428) (lf 208915598770268)) (node (node (lf 1286173) (lf 116560715481146) (lf 1286173) (lf 1286173)) (lf 3691421721) (lf 139103322218715) (lf 3211559)) (node (node (lf 8265006124671624773776) (lf 125359358771296) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1441187619047604256) (lf 15369543845) (lf 3490135)))) (node (node (node (node (lf 872488965) (lf 3408231) (lf 872488965) (lf 872488965)) (lf 55528894308389) (lf 97926090784102505085681668) (lf 16175112393)) (node (node (lf 1695919) (lf 15435874311) (lf 1695919) (lf 1695919)) (lf 58827831877675) (lf 1958095) (lf 1007699)) (node (node (lf 84022336846697872777953286) (lf 109962706092076) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 7084346957107568115856) (lf 48933972287513) (lf 3326211)) (node (node (lf 4228112411) (lf 1695811) (lf 4228112411) (lf 4228112411)) (lf 12953542813) (lf 6510338079) (lf 3424567))) (node (node (node (lf 73735) (lf 3473779) (lf 73735) (lf 73735)) (lf 99517145063557) (lf 40136939708425) (lf 7449960491)) (node (node (lf 1543675923) (lf 109961363914776) (lf 1543675923) (lf 1543675923)) (lf 59926403964965) (lf 8265082710607389065360) (lf 1126035161941164210)) (node (node (lf 119307280507029) (lf 13893009460) (lf 119307280507029) (lf 119307280507029)) (lf 12282388643) (lf 1794139) (lf 3244303)) (node (node (lf 18144022470681) (lf 13893173320) (lf 18144022470681) (lf 18144022470681)) (lf 16979959965) (lf 1013431976714764496) (lf 3408193))) (node (node (node (lf 79790579942186610048679940) (lf 3408255) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 56628540137507) (lf 1794255) (lf 13429720636300764741676)) (node (node (lf 46731190542357) (lf 13087506460) (lf 46731190542357) (lf 46731190542357)) (lf 91277957943850287122169894) (lf 51132995510293) (lf 8255135803)) (node (node (lf 50031738724379) (lf 123157516910646) (lf 50031738724379) (lf 50031738724379)) (lf 105015642841239) (lf 53332555767885) (lf 3277083)) (node (node (lf 106113677910169) (lf 1966159) (lf 106113677910169) (lf 106113677910169)) (lf 106115691405487) (lf 15504007331) (lf 3457357))) (node (node (node (lf 24740957888517) (lf 12482723847) (lf 24740957888517) (lf 24740957888517)) (lf 22542605918217) (lf 14832771277) (lf 9298226494919463764140)) (node (node (lf 117108257235077) (lf 109962437656616) (lf 117108257235077) (lf 117108257235077)) (lf 11215841098488869093392) (lf 5973368855) (lf 139105000063196)) (node (node (lf 51129505521685) (lf 16107651130) (lf 51129505521685) (lf 51129505521685)) (lf 4362510377) (lf 123709890928845) (lf 3375401)) (node (node (lf 3422904355) (lf 138553498501216) (lf 3422904355) (lf 3422904355)) (lf 565315) (lf 1612349146651181094) (lf 3440987))))) (node (node (node (node (node (lf 1106053) (lf 3440993) (lf 1106053) (lf 1106053)) (node (lf 11476983971) (lf 16108011622) (lf 11476983971) (lf 11476983971)) (lf 1630403) (lf 9076870067985174806694)) (node (node (lf 918828892453707908) (lf 1597575) (lf 918828892453707908) (lf 918828892453707908)) (lf 92919941079177) (lf 15906611405) (lf 13503516619794991923246)) (node (node (lf 6641530511650192507012) (lf 125355600674856) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 132504104607919) (lf 1540282755513368598) (lf 210014908956734)) (node (node (lf 10805813403) (lf 109964048269376) (lf 10805813403) (lf 10805813403)) (lf 1405152774043533336) (lf 121510330736797) (lf 3440941))) (node (node (node (lf 78582687194285503361908741) (lf 3391851) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 55528894275589) (lf 125908377247941) (lf 16712081609)) (node (node (lf 5435957257) (lf 2031751) (lf 5435957257) (lf 5435957257)) (lf 96218878664867) (lf 12396576851988690042896) (lf 1666398938913718322)) (node (node (lf 711652314142883974) (lf 126455380754476) (lf 711652314142883974) (lf 711652314142883974)) (lf 3557187619) (lf 136903762026697) (lf 3522821)) (node (node (lf 10805829787) (lf 15301640259) (lf 10805829787) (lf 10805829787)) (lf 12550774941) (lf 122610177917086) (lf 3227961))) (node (node (node (lf 1237127) (lf 3187075) (lf 1237127) (lf 1237127)) (lf 125905692565637) (lf 114912455598217) (lf 15906726059)) (node (node (lf 10134659219) (lf 125354526933016) (lf 10134659219) (lf 10134659219)) (lf 15906218155) (lf 5704933395) (lf 16712130777)) (node (node (lf 720660063086346376) (lf 16107601972) (lf 720660063086346376) (lf 720660063086346376)) (lf 1387137825643986964) (lf 14832853147) (lf 3490065)) (node (node (lf 35736342732825) (lf 16107765832) (lf 35736342732825) (lf 35736342732825)) (lf 1135012671294636188) (lf 1013430876934635680) (lf 3408201))) (node (node (node (lf 110511187370117) (lf 10200743943) (lf 110511187370117) (lf 110511187370117)) (lf 100616656707747) (lf 1053962173398220994) (lf 139104127639725)) (node (node (lf 46732801122309) (lf 126454307012636) (lf 46732801122309) (lf 46732801122309)) (lf 12819226795) (lf 12544200349672429617172) (lf 16846119099)) (node (node (lf 102815008792731) (lf 138550679928886) (lf 102815008792731) (lf 102815008792731)) (lf 1107989974220161190) (lf 68725987057693) (lf 3522847)) (node (node (lf 123705863938201) (lf 16913129596) (lf 123705863938201) (lf 123705863938201)) (lf 105015911309471) (lf 59930162274341) (lf 3473749)))) (node (node (node (node (lf 1204359) (lf 3375461) (lf 1204359) (lf 1204359)) (node (lf 24741763391523) (lf 16913399932) (lf 24741763391523) (lf 24741763391523)) (lf 46734412161093) (lf 16712081639)) (node (node (lf 1302673) (lf 1695879) (lf 1302673) (lf 1302673)) (lf 11342766217) (lf 663631) (lf 1076488969238724782)) (node (node (lf 1237015) (lf 138549740404776) (lf 1237015) (lf 1237015)) (lf 106114751766673) (lf 5973385289) (lf 3187075)) (node (node (lf 121506572181645) (lf 123158187999296) (lf 121506572181645) (lf 121506572181645)) (lf 11585104749883086422042) (lf 9298167940976811278492) (lf 3309873))) (node (node (node (lf 10000375941) (lf 3244399) (lf 10000375941) (lf 10000375941)) (lf 125905424130211) (lf 7822338331541218279556) (lf 1117024664420122824)) (node (node (lf 14026940557) (lf 94568200896536) (lf 14026940557) (lf 14026940557)) (lf 102816082649251) (lf 132506252353741) (lf 2023603)) (node (node (lf 1677910037) (lf 100067638165556) (lf 1677910037) (lf 1677910037)) (lf 3959840803) (lf 123709622395033) (lf 3211529)) (node (node (lf 10671579287) (lf 1966147) (lf 10671579287) (lf 10671579287)) (lf 16980123829) (lf 106389051217826615441096736) (lf 3391803))) (node (node (node (lf 22541129293829) (lf 3416479) (lf 22541129293829) (lf 22541129293829)) (lf 8412490009117514285188) (lf 7969930299079227113608) (lf 68726792478821)) (node (node (lf 1220629) (lf 138548666662936) (lf 1220629) (lf 1220629)) (lf 3288719399) (lf 14295916691) (lf 8389615723)) (node (node (lf 972865490711134344) (lf 105565330604086) (lf 972865490711134344) (lf 972865490711134344)) (lf 1499191) (lf 1810525) (lf 3178773)) (node (node (lf 53330676293661) (lf 14228774996) (lf 53330676293661) (lf 53330676293661)) (lf 4362592303) (lf 6778806307) (lf 3162443))) (node (node (node (lf 110512261243017) (lf 11275395112) (lf 110512261243017) (lf 110512261243017)) (lf 127005875298467) (lf 7315529805) (lf 139104396091597)) (node (node (lf 117108257235091) (lf 94569274638376) (lf 117108257235091) (lf 117108257235091)) (lf 1450033) (lf 121510599237781) (lf 208915598884972)) (node (node (lf 981871590655615122) (lf 109963645616186) (lf 981871590655615122) (lf 981871590655615122)) (lf 9076653868811560468630) (lf 68725718491165) (lf 3457315)) (node (node (lf 123708011454617) (lf 16107864148) (lf 123708011454617) (lf 123708011454617)) (lf 4362592305) (lf 13134568224772871192612) (lf 3408215)))) (node (node (node (node (lf 1597603) (lf 3506533) (lf 1597603) (lf 1597603)) (lf 55528894275619) (lf 55530236715013) (lf 16711999657)) (node (node (lf 1433735) (lf 15033491552) (lf 1433735) (lf 1433735)) (lf 32438747504683) (lf 1712335) (lf 16174948529)) (node (node (lf 2080563219) (lf 105564659515436) (lf 2080563219) (lf 2080563219)) (lf 132504104607913) (lf 5973286937) (lf 3260675)) (node (node (lf 4228128799) (lf 16644571200) (lf 4228128799) (lf 4228128799)) (lf 9224227823600260169882) (lf 6510338139) (lf 3506485))) (node (node (node (lf 13221666949) (lf 3359091) (lf 13221666949) (lf 13221666949)) (lf 99517413531813) (lf 1035941177349128326) (lf 1925227)) (node (node (lf 14027202705) (lf 105563317338136) (lf 14027202705) (lf 14027202705)) (lf 1053944579064430763) (lf 123709085524113) (lf 1859795)) (node (node (lf 84628054144109948558278664) (lf 13087703092) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 12148170915) (lf 1008925627771322520) (lf 3244301)) (node (node (lf 14966841503) (lf 16912449603) (lf 14966841503) (lf 14966841503)) (lf 12148121757) (lf 123709890961569) (lf 3211583))) (node (node (node (lf 40133852274697) (lf 3539325) (lf 40133852274697) (lf 40133852274697)) (lf 56627600613411) (lf 1679555) (lf 68726792429613)) (node (node (lf 46732801122323) (lf 100066027552796) (lf 46732801122323) (lf 46732801122323)) (lf 4228243495) (lf 48933972369429) (lf 1007707)) (node (node (lf 32437673631771) (lf 12214460470) (lf 32437673631771) (lf 32437673631771)) (lf 30239992635415) (lf 68725718605909) (lf 3490073)) (node (node (lf 87045020344130017658339344) (lf 15302516836) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 4228341791) (lf 15772459235) (lf 3293515))) (node (node (node (lf 1155085) (lf 12080701492) (lf 1155085) (lf 1155085)) (lf 8486322024707295297670) (lf 7315628109) (lf 130307497500845)) (node (node (lf 99516339658901) (lf 105564391079976) (lf 99516339658901) (lf 99516339658901)) (lf 26941055115281) (lf 972894631594852500) (lf 16980599021)) (node (node (lf 15944730714125) (lf 123157785346106) (lf 15944730714125) (lf 15944730714125)) (lf 4362526761) (lf 123709890977949) (lf 3227943)) (node (node (lf 1335331) (lf 126458870415456) (lf 1335331) (lf 1335331)) (lf 12953575601) (lf 1062975421309026468) (lf 3539287)))) (node (node (node (node (lf 4630618117) (lf 3424615) (lf 4630618117) (lf 4630618117)) (lf 55528088969221) (lf 97926681079912863791333380) (lf 16175112361)) (node (node (lf 927837191354318982) (lf 15436144742) (lf 927837191354318982) (lf 927837191354318982)) (lf 58827831894059) (lf 1712209) (lf 1007667)) (node (node (lf 87421443301523) (lf 13892943916) (lf 87421443301523) (lf 87421443301523)) (lf 8855234388183685070992) (lf 53332287234073) (lf 3350935)) (node (node (lf 6375596059) (lf 14227767363) (lf 6375596059) (lf 6375596059)) (lf 16980123835) (lf 6510338079) (lf 3473719))) (node (node (node (lf 188423) (lf 3506547) (lf 188423) (lf 188423)) (lf 125906229469349) (lf 12101460473106039095364) (lf 7181459499)) (node (node (lf 1812111379) (lf 10201194520) (lf 1812111379) (lf 1812111379)) (lf 59926403964941) (lf 8855378520966094717072) (lf 16712130791)) (node (node (lf 88520954929289) (lf 116560312827956) (lf 88520954929289) (lf 88520954929289)) (lf 12282388627) (lf 6241869851) (lf 3260687)) (node (node (lf 35736342749213) (lf 116561655005256) (lf 35736342749213) (lf 35736342749213)) (lf 864793395117523100) (lf 8302034753247350751392) (lf 3522881))) (node (node (node (lf 79791760533807327459983364) (lf 3441023) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 56628540203047) (lf 1925327) (lf 132507057873125)) (node (node (lf 46732801155093) (lf 109961632350236) (lf 46732801155093) (lf 46732801155093)) (lf 11879702699) (lf 12544200349672429731908) (lf 16980599019)) (node (node (lf 50031738740763) (lf 125356540198966) (lf 50031738740763) (lf 50031738740763)) (lf 105015642742935) (lf 68725987057749) (lf 3326235)) (node (node (lf 123705863954585) (lf 1966287) (lf 123705863954585) (lf 123705863954585)) (lf 106115691405471) (lf 15772442787) (lf 3178833))) (node (node (node (lf 42334217805837) (lf 12483354682) (lf 42334217805837) (lf 42334217805837)) (lf 2751782921) (lf 15906513101) (lf 1957999)) (node (node (lf 117110136316053) (lf 11274936360) (lf 117110136316053) (lf 117110136316053)) (lf 97318524526761) (lf 6376022039) (lf 8255299679)) (node (node (lf 10477894764999764770828) (lf 16644522042) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 4362510361) (lf 139103322218709) (lf 3408169)) (node (node (lf 6644129827) (lf 126459138850916) (lf 6644129827) (lf 6644129827)) (lf 581699) (lf 1612345298024710182) (lf 3277149))))) (node (node (node (node (node (lf 1204357) (lf 3473761) (lf 1204357) (lf 1204357)) (node (lf 15235080355) (lf 16644882534) (lf 15235080355) (lf 15235080355)) (lf 1728707) (lf 16175128805)) (node (node (lf 385055) (lf 13422878792) (lf 385055) (lf 385055)) (lf 11342766245) (lf 14832738445) (lf 132507192090855)) (node (node (lf 7822122132367603810436) (lf 126455112319016) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 106114751766697) (lf 1540282755110715414) (lf 210014103650366)) (node (node (lf 10537361557) (lf 12885549120) (lf 10537361557) (lf 10537361557)) (lf 1531963) (lf 139103053717661) (lf 3457325))) (node (node (node (lf 10000343173) (lf 3539307) (lf 10000343173) (lf 10000343173)) (lf 88255274378863047984037892) (lf 125907840311429) (lf 16712081577)) (node (node (lf 5436088337) (lf 16912539772) (lf 5436088337) (lf 5436088337)) (lf 102816082665643) (lf 12396644407632502292496) (lf 2056439)) (node (node (lf 819742003734659206) (lf 16107536428) (lf 819742003734659206) (lf 819742003734659206)) (lf 3557187603) (lf 119311307448473) (lf 3547567)) (node (node (lf 10805829783) (lf 15302418532) (lf 10805829783) (lf 10805829783)) (lf 16980074653) (lf 1843297) (lf 3277113))) (node (node (node (lf 1368199) (lf 3219847) (lf 1368199) (lf 1368199)) (lf 125906229436549) (lf 14564270277) (lf 16040943787)) (node (node (lf 10403111059) (lf 126454038577176) (lf 10403111059) (lf 10403111059)) (lf 11611185293) (lf 745555) (lf 16712122584)) (node (node (lf 7969714099905612644488) (lf 16644472884) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12148170917) (lf 16846151899) (lf 3391763)) (node (node (lf 53328528777241) (lf 16644636744) (lf 53328528777241) (lf 53328528777241)) (lf 1564735) (lf 1859683) (lf 3424585))) (node (node (node (lf 92919001391241) (lf 10201653272) (lf 92919001391241) (lf 92919001391241)) (lf 100617059377319) (lf 1679437) (lf 139104396091621)) (node (node (lf 83418980732527781374738436) (lf 16107405340) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12819226791) (lf 121510599237843) (lf 1135045110511911098)) (node (node (lf 102814874558611) (lf 105565599039546) (lf 102814874558611) (lf 102814874558611)) (lf 1107989974220161174) (lf 68725718556749) (lf 3178785)) (node (node (lf 123708011454621) (lf 123159530176596) (lf 123708011454621) (lf 123708011454621)) (lf 864796144299262110) (lf 1603340847750594628) (lf 3490133)))) (node (node (node (node (lf 1335431) (lf 3391845) (lf 1335431) (lf 1335431)) (node (lf 55528088969251) (lf 16913465468) (lf 55528088969251) (lf 55528088969251)) (lf 55530505183301) (lf 16175128777)) (node (node (lf 1433745) (lf 14227767303) (lf 1433745) (lf 1433745)) (lf 11342749833) (lf 647239) (lf 16175177937)) (node (node (lf 1677910035) (lf 98967589650476) (lf 1677910035) (lf 1677910035)) (lf 132504104607917) (lf 5973385241) (lf 3195139)) (node (node (lf 14832345237) (lf 125357211287616) (lf 14832345237) (lf 14832345237)) (lf 94905178124557991190806554) (lf 9298154428528259072156) (lf 3375413))) (node (node (node (lf 11074117765) (lf 3285391) (lf 11074117765) (lf 11074117765)) (lf 99517413499043) (lf 8412634141899923931268) (lf 1080990369708572840)) (node (node (lf 10805715081) (lf 98966247473176) (lf 10805715081) (lf 10805715081)) (lf 129204361715875) (lf 123709085556881) (lf 2056419)) (node (node (lf 2214797335) (lf 102266661453876) (lf 2214797335) (lf 2214797335)) (lf 3959840787) (lf 136904298930329) (lf 3227913)) (node (node (lf 12819095707) (lf 1966275) (lf 12819095707) (lf 12819095707)) (lf 12953428125) (lf 12986944728738600517664) (lf 3440955))) (node (node (node (lf 40133315338245) (lf 3441021) (lf 40133315338245) (lf 40133315338245)) (lf 8412526040113556504708) (lf 876621) (lf 59930565189677)) (node (node (lf 15944596496403) (lf 92369446043676) (lf 15944596496403) (lf 15944596496403)) (lf 7449485359) (lf 981901281160872082) (lf 8389615707)) (node (node (lf 972865490711117960) (lf 12214362166) (lf 972865490711117960) (lf 972865490711117960)) (lf 3691405351) (lf 53332555817045) (lf 3211543)) (node (node (lf 35736342700049) (lf 15033172047) (lf 35736342700049) (lf 35736342700049)) (lf 4362592287) (lf 7181492323) (lf 3195211))) (node (node (node (lf 7379382255801213173892) (lf 11543085063) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 127005875364007) (lf 6241755205) (lf 139104396091565)) (node (node (lf 99516339626131) (lf 98967321215016) (lf 99516339626131) (lf 99516339626131)) (lf 26941189365801) (lf 121510330671253) (lf 208915598884956)) (node (node (lf 981886983952629915) (lf 12482895930) (lf 981886983952629915) (lf 981886983952629915)) (lf 4362526773) (lf 105180088500219139439820828) (lf 3522851)) (node (node (lf 123708011454609) (lf 16644735060) (lf 123708011454609) (lf 123708011454609)) (lf 4362592289) (lf 1603340847750348836) (lf 3424599)))) (node (node (node (node (lf 873787397950718084) (lf 3539301) (lf 873787397950718084) (lf 873787397950718084)) (lf 29140078370853) (lf 55531042086981) (lf 15503794345)) (node (node (lf 1433759) (lf 15301640199) (lf 1433759) (lf 1433759)) (lf 32438613270563) (lf 1695943) (lf 1085498367919390896)) (node (node (lf 3691175955) (lf 11543273516) (lf 3691175955) (lf 3691175955)) (lf 132503030800529) (lf 53332287332425) (lf 3285391)) (node (node (lf 6375612447) (lf 138551351017536) (lf 6375612447) (lf 6375612447)) (lf 12953542837) (lf 6510338139) (lf 3522869))) (node (node (node (lf 13221798021) (lf 3391859) (lf 13221798021) (lf 13221798021)) (lf 95119098552453) (lf 1646665) (lf 7449976939)) (node (node (lf 7674638256168252833928) (lf 10201096216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1417261) (lf 132506252353681) (lf 1859763)) (node (node (lf 88520954929301) (lf 109963242962996) (lf 88520954929301) (lf 88520954929301)) (lf 12148170899) (lf 1117012018828214424) (lf 3162383)) (node (node (lf 8191210140627843104918) (lf 16913031292) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 16980025517) (lf 123709890896033) (lf 3350935))) (node (node (node (lf 40134926016521) (lf 3359103) (lf 40134926016521) (lf 40134926016521)) (lf 56628003282983) (lf 1794253) (lf 59930162339885)) (node (node (lf 15944596496389) (lf 102265050841116) (lf 15944596496389) (lf 15944596496389)) (lf 7449468967) (lf 51132995624981) (lf 1007675)) (node (node (lf 32437539397651) (lf 13893025846) (lf 32437539397651) (lf 32437539397651)) (lf 11437260579116744491030) (lf 51133398294557) (lf 3522841)) (node (node (lf 87046200935750735069642768) (lf 15435874383) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 96111964126363120197550110) (lf 15369789603) (lf 3342667))) (node (node (node (lf 24740957921293) (lf 12214255623) (lf 24740957921293) (lf 24740957921293)) (lf 1384489) (lf 100344827939109294114897932) (lf 139104127393965)) (node (node (lf 117108525703317) (lf 11274838056) (lf 117108525703317) (lf 117108525703317)) (lf 35737416605713) (lf 990909030104334484) (lf 16980599005)) (node (node (lf 51129237069845) (lf 125356808634426) (lf 51129237069845) (lf 51129237069845)) (lf 4362526745) (lf 139103053766869) (lf 3260711)) (node (node (lf 2617548835) (lf 16107962464) (lf 2617548835) (lf 2617548835)) (lf 12953575585) (lf 1892455) (lf 3359067)))) (node (node (node (node (lf 2483200005) (lf 3457383) (lf 2483200005) (lf 2483200005)) (lf 29140078338053) (lf 97926681115943859833552900) (lf 16711983305)) (node (node (lf 1187857) (lf 1966087) (lf 1187857) (lf 1187857)) (lf 58827831861283) (lf 53331750395977) (lf 811091)) (node (node (lf 100615582834835) (lf 116559775957036) (lf 100615582834835) (lf 100615582834835)) (lf 1466419) (lf 123709622493385) (lf 3449251)) (node (node (lf 4228112407) (lf 14228676692) (lf 4228112407) (lf 4228112407)) (lf 12550840493) (lf 778331) (lf 3506487))) (node (node (node (lf 319495) (lf 3539315) (lf 319495) (lf 319495)) (lf 125905424130181) (lf 12101460469257547055112) (lf 109412288176133265261609002)) (node (node (lf 1812127763) (lf 13892780056) (lf 1812127763) (lf 1812127763)) (lf 11068532859376786292772) (lf 1728595) (lf 16712130743)) (node (node (lf 119307817394327) (lf 123157382692916) (lf 119307817394327) (lf 119307817394327)) (lf 12550824083) (lf 6107586587) (lf 3293455)) (node (node (lf 53328528793629) (lf 123158724870216) (lf 53328528793629) (lf 53328528793629)) (lf 1135012671697354924) (lf 1013431976714764448) (lf 3547567))) (node (node (node (lf 84122371432581) (lf 3473791) (lf 84122371432581) (lf 84122371432581)) (lf 88858040197222780681601030) (lf 1794243) (lf 139104396091627)) (node (node (lf 29139004465157) (lf 116558702215196) (lf 29139004465157) (lf 29139004465157)) (lf 11879702695) (lf 12544200349672429731860) (lf 16980599003)) (node (node (lf 50031738707987) (lf 126456051843126) (lf 50031738707987) (lf 50031738707987)) (lf 135802505322647) (lf 53332555767837) (lf 3490077)) (node (node (lf 123708011454623) (lf 2031695) (lf 123708011454623) (lf 123708011454623)) (lf 106115691372719) (lf 8634112179769926238370) (lf 3375445))) (node (node (node (lf 9887797112474236461060) (lf 12885426183) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 3288670245) (lf 14832738501) (lf 7449960551)) (node (node (lf 99516339626117) (lf 13892911144) (lf 99516339626117) (lf 99516339626117)) (lf 132503030849709) (lf 1540282755513466950) (lf 7449862207)) (node (node (lf 10478164982626875818004) (lf 138550948364346) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 3557105689) (lf 123709890928797) (lf 3522857)) (node (node (lf 87650737709102135901454371) (lf 16107995236) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 680003) (lf 1612349146650951718) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x294a216c403085901c6021807080df010c03744bd892a12f225dc495097512e624a84b8824b01140924127808a049a139c04704e509c6023827084eb011c13a44cf880e133a215c403085510be201842e8b4b10242ef4499893216922d1c4990b4510d6202843488671014219468d89361a32039c04300e51cf639e808895a7000c569874e8e1f1c3c0014b5780c20a425aac411087d2d4e1c587b38f7e1eca3d5c8590f5528fe2eb82088623216451f42ff86220bfc04e42ab855608223e7c4510d0a1f3c423882a96a3019c595814f090e00b40424b4f801a01140028043021605125a6cafb0ddd2d2e43e809d06720114023836290fb25c443e4b4988f6121434b4b478b42167c5324b45966a13723b3c767011110e62d5843909fd075604481d50ecf1cdc42287669687023c04683e89683126424a85c2967f1b2c377473d905e1cf259ec21b12452cee2cc8974861b02340f7839906192ce60b9858e966f198434b4b358d3e13642f54aab86ce0d940908aaa9667078c0f6858a966301b40a64b2f87c20f7c04e4b2d8442085c4824a8586262a12595c067016d286e22c8a1a965313042814b278caa27fa2c8c0290289162e2c884570b1521f643e809c964b0c8c1a24b23898e165427f4b21909e1baa58fc6cb0e091c2e422870b00052c7608685028e5f210439747ef84a21f0a38fc5af0e3e1fba58dc6a7163319b437d4b178da2159437747d78fae114258ac6ab09e12c4e2bb854a9623128c2204a8986d20d9c1738a8895872c0c56186ee961f0d2c586c6b909e92c2e34e86a10de22c2640985e8960f1304286841109c22a442f34b058b9e174450f4b038aba137a580c69b09bd2bfe129836894eb104453a4afd8de22bee56184de95f309945314af7886217f254cc6eb10272a644094a8b8d4e1d5e29086c68eab2a2c3aa47278e4e1d5a39cc73901112bae10483c715d5289e513834495eb13dc205843e95e71ac42e2847909e12bc629886c6894b129404487dd108a1cda577c26906c928b635986a700220314516836905ce0d9a576c4830be91f463e8845095d70a4c1c44a758b92179a41ac5c90982138453a87df10b220d20b8c0c702e12ba6071855f15c52b9e2f5869f09c12b8e28b8ae295cb104453f4ae388221392570c52f0d8d04f609e82908ffb09941b247d3884a17d238bc7fd08a21c5c3e94171835a05c2510c6af0baa288437d4adf8de21a642f44add86620da2520c1dd14810c36047830d07d20fe2557caaf0ddd2b6e35d8395099606b40b647eb8aee2b6a128c8590fd5092e125800904a11d360f4831307f1039e00180e70e1621143a64adb899613da56cc12101392b5e0f685c486070c0c04e4ad581f613d23e6c319060a0272386c70d0f9a1142569c8470e1d2b4621a861708652b3e36586ec959b0c8c1a28a3b0dd92b2e2608500814b10fc052843c95931b5c1c44ac78d3a1c12562c94704362802561c84f0fc7210c3f1416782ce29b2560c6550f0d1d7e3e784508e471c8c3af4abf84a6082255ec22905210f761ed83dc957716643824ab9830e0e5242bc6d70e53166439488570e092ade13383e306c52ad63148a0a95671ad42794ab1896614b42e24aaf94ae2122556c3d906cd2aae133809c954f14a45534aa98b922a4a553c0f702952a9652383449547120423f86fa95431b2c32a86ec953f28bc2fe4a9d8da21bba54dc30b14151e1e16187870dd92a664198850952f099419d8368952b07b4297814c9527289c2f543dd87ba0272548c81310661f92543c267150e0f7c547c6ad06d52a36132833b06c52a2e4058852951306a404e4a8787be0d8a3b0c7270ec11e1e42888330f0d2a16180809c901f21344074a83862a282a540c4cb09e51c7e38f880494ff13042704a7d8ad61bc253dc74f0eb3211c3ac4a5b81e229b23f0ca5b0fc128de51b880e860f29ec183830b132529ee48a8315124d29e611c82908f03211c3c04a778c5218ac505499f933e005a53ac4c10d4929ce298852d13f129c644889cd013929be298852713dd29b626680ca8f0b1e14408c843102125ae4b5887d002d1dde417877694d71afc3634a4b94960fca534ca571001299e35386c694cb02242288739108e1f3a2c6c4630b19298e1b2836903620492530c6ad0695297e290857d09e52026405880894bb16bc425c84b14b721344014a4b9496215a40ec84310391e8639387a094b3157c0e685ae94af216442b4a55903a210c42e4a5386620d9a528c5990b5d1e6e421879a949f2174526c8430fdd292e42c87b88f2f1c9c3cb4a498d4a1bbc41a88591091291e3f38794948b03b426684f2948715ac3774a4183d6027251fc8350d491d0618a81db07f11c76044871d0e8128f62b285ae94771e4442747e78e461f9a51cc4c109bd28de42687ba946b21344254a338a521b1a518c5c9043209642f485fb145f203440cc859103128b600b8273018a0da2515c00700220932514c18302fe01ec0ab81550e6b000c044870f108e1ce2389c18302fe02040ab87350e23000c3898710944f1e4c512c83310251ef639387bc944721343f04a218ae616042324a1f8006114438888410fa128762be86fa9437118c2c747918e3e1e4250cc96d12ee25cc20884dc88c3118400b4a178226144c2814a158aa616542d74a13884613c2508c36f128d) (q (ReplayFast.packedGroup 6 0x43c39a411594ca1f442cd8711022a2b2a5f2c6a309fd2f8e35a84f497b316fc2e28593093a13fc3f7844097332f8432a8a2510a21bb259ac5170aba1bbc42788110fc621242088ae317be2f6426e86530c9a1a8c2628b350fae2e6410e871a978f036c2b58bc717792f8632a8b6097bf10445eec5e70d3e13725edc38b017e18e61c4838b0c7205843ae87d697b3130c2aa8bc50ddd1e7e3ec879e97af24841d788e097ab234c1d7890e97a7143c53f4bd186620d2a5e7c7c90fc92f361bc838112992f2e19b8335103d2f262878a38832f056c0cb4bc7909e1f8c2724bc5909e1f8c26e4bc3898a13825e0c5cb16c12efe3448696905720ac3424bbd8da2290a167c2cf0f9d2eee2e585e6977319fc2fc4bb78d3e17f25dac7d10b9a1c42414c7810e71196e32d845110512ece26184dc9763227c4d68a64975f239c1da89268e2f23841da89208adf1c5c2b74bad87560ea44684bab83320e2a5d4c33710150e3e0cf8199071d2e762e68b9c974f09442814ba58bae17d25d1c61b0859209e4f280150016004c413483d939a20f25d0c6670df51fce36e86df133d19de5d087f28cdf19bc33b8b9e9743199c3398b9f93ba00540058013002d1fce4ff89d50cda005400587f2973b083c2f44b9b875a0ee446c4845880e102435d441d8fae1c3438d87c1065a211420e4597891a12442d841978986153c2cb8764832b06540cb870497031b5c2ce8b809733083c2e68b3506212e3e47f8b8e972f217c3ea85f8972b1db442e4b938c961bea5c8c0db0772233a5c7c00b002a004c3ed4b8d8dae0c425c5c41115532aa41a24b8984320ea44954b878b321c025c2c7e714712e0e086836897030f543824b7f8fae044438e483d801620f24cfc989133d2df64bd8b7b8c4a25b259ec21716792de61e683cf0e412dde2f588150f962dd6218843e96e717242f44b7188222dbe21f85eb16db203c3e24b6b8fca28942f54b69902e17aa5b3ca250bd12d9652b8b638dae0f2455d49a39276268a5b0c2190bd12d7e1b2836903622d76062812496b7255c00a800b0026202a5acc2e7040209ca5a5c2e704e52c4e2af84e4960b09f421f4ae781aa039450f4acd8e022ade52784fe945b10442f549b78a9e156c3eb49b38b9217f24d7c41115cd23e600588f891b7002c46d49ab852e17443a449a785ea01dc16147bf923a249c336800b0f7d1fce00987f293470054009800b0ff5267e00a801300161ffa4ccc0ff01de207a418c8c70c1a2322044c08910621a124c1c63b12d7000c3c182a092a30a6c50f47bf802600543df49358dae2aea48ccb3b0b5d23e600a801312d520f600a883c91b70054009881e91730a5439a489192ce25fc446c3ad125d221628588c290e30dd41bb88aa90d30a5c564431d811a0c7239bc07709461cda42cc6b109e5213618482fd16950aa619c82a90452099410486a906d20d9409083e3013a019c1848290867f03b408f833f028a294c033809c908f0c9419387108897112c27a406180c202da422c5cd06210cfe19f84cd023a05a406548438d6213d2420c127028920fe35c84f6907b004c419483b878e1dc62cc8b1e844f1c2c38887710fa2194c1134839801a28b241bc6d11599005e4508016905f22544174827914e209a412c8671049207e452881e901721e440547ff91021ffa3fdc8750ff520ce448899e8ff322743fc47f790d21fda3f9c8990fe51f6e43687da8f7f21c43df47b7910e1eda24bc6df156d101624b840488cb22342324435892e10d2219c497086511964428464802b0054232400b80161192009c01308c9005e4d78016905f268c00b4827936e005a412c8b9002d207e4d980169017254400b47ff9306005a3fdc935002d1fe64d580168fef236c00b47f3934e005a3edc8f9002d1efe48c80168f6f266400b445f88be005a203c407002d115622a80168807100c00b44098812005a38dc7b70e351d763db875c88a31ffc22840898ffe0222001c7ff00051c5641787148f4b21043d2477590821dd23a8c8410ea11d7e423875e8e1f211c3874733908e1cca392c8450e4907fe3df81fe83471efc0d140c38f7e030a012c7bf00491dfe3df877e8f131efc3c4476d90861db23e3c8430f8d1dae426876a8ed321343b44763909a1d8a3a2c84d0e891cee426873a8f5b21343d6473f90161cfa39bc80b0e6d1f6640587f28f97202c3e5474b90661d2a16dc83305b51d1e41987468e3320cc38c47d59066207a3e4c8330f911d9642c87648e9321643a446a590761a923c5c83d0d491dbe41f86a48edb20e4352476b906e1a9231fc8270c7d1da6412863e8a831fec2a047658fee15023b1c7f90a8111de3ec84768e971f6c23b44518faa114216dc78b05b507fe3b781fe8e931da40ff47478eda07fa3a2c76b03fd068e3b281a28e871d8c0d140c38e96030a39fc74901851cee3a380c281531d0c05447378e8a02a2044c73f01111c9639b80888e431cec04440258e4a009238cc7210049000e38c80028e2b1c54001471b8e36000a21cc511087128b60098a2c8f9f124c3e74af388022c12568c57b15e528862048a20956f132c5894405880a2b42529c339156d097e01f825e823700f408d4261807e098220ec3fb08391a162498684883f0fec20f441b87f6106a02ec03b00b9016e01d805a894f123425345df8d7e) (ReplayFast.packedGroup 6 0xdd44b3412b886e04ac4bf8a1911ae25cc4b489750fde30e43558a328fdf235c4b9896f086e286446b897312d225d4218812b12fe2cec3658a330a221aac27a840b0fde06e452e47ef829e0524025810d087e1fbc282496984ee07b451986ab12d215c44b7814f09ea00ac038808d016612642e1496f822a252c07e8371125d25a62e284f309e203ec23c8c03085d235e50c8431022a252c12c812b12fe1304286896f12ea07b44b4854d0ad62f642df88d70096053c54a80e9170706cc0934969886210dc4b44a198a5e25d4294897312df04ac4bf8437022a252c12c84310aba25a64b48c0492db28d43f649698bc2172460585fd08fb1f543f241158d7e1b1c284897b0c4e189430c860d11e625b44bb8979022a22cc519852f185630544b9411592d2259c4bd860d12f21afc30c89770c4a25b431388f30d8e142402c811512ea14844b984310822313c21f8bcf17a504564b489670d7e0454497897b0c3225dc30689790c4a189c479812b12fe17244b68331086225bc2fe881b101e2f8423e496992f6189c479896912e621ec603496f84a62e0c6184969825625fc35f897b0c4a25b43638509182622cc2978c3e9233082c5e8447d8752244a08ac47d12ce04544b9887b06fa22ca43dc6bf146511f608a89730d7e04ac4bf8a6b14661484459897510f6244c1d788d70aca071c23e487b825625fc365897b0c4e186430688f312ee1cc44bc447d8a42246208ac97b14d61424268812b12fe21ec4b4896f08fa22cc298852f12da25d4260855d0c3225dc50c87df0fca094440c87c9144a305c20885c9086229d42f58b23014a17e42fe86530c9a089410a82d702293146408884f159d313e06e80db125e0eac46b4ac3898215745614c4d898203745814a5d94ba1bba48cc12b12fe1b2c48c884b90961bba625c1c71479312617583e6988f03345e84c4584a617fa621c64d159d22364468802988302ec08d4c3f898225d42ae8b3b0d961bbc424884f10a609443f18c3d901210e426e4c3b8dd6212c2d54c398a9a159427980f711ad30de3a8811a986b0b9c0da83e69867153437746f390261bca615c61912ee28cc6154c3184b2252c12984310a22169c1bf892f12fa0cc409586bf06ca25fc1e38b3b163e293c2824c2f8aca2cfa616c6bf0ead2ffe5ff85048e6317245cc45e58ede0c443cb87df10920d1427185e50de101fe392873100fd1f863f084dc95ff0c7c57f4c238da6308a615c41112e530a626084fe984f1b545c34c25821a0532611c6d514c9308627f8c1f8d3e17e260ec0fb09ea00ac0a544438aee13ca095c44312ce25ec09588b30702189c4794c1b8d3e17b260cc80d0b9220642fc4b7b84362dca095c97b16f625ec0958c178c1a25e2573c54f0ab62b9a095c97b0886259c09589731466189c35f88f306ea252a095c97b025618644bb412b882204ac4ba851712f6189c4798c15886213046078b3b09fd303e2e48c14981310c42fc488d9446137a221c88d088622ca23ec62708f9223660285f1111a14a44b9853112da104460788f30982142421885c9181213fc60ac7ed0fe2203c3e487d50bd610fc13d85fc981304ac59d4a8b951617e2602cc0312ed2a2e410881d0fb2217427f869b170d2236535894b181e23cc1b8888c94bf157c47cc4c109be13fc448ca230fd917c64bc860d12f504ae095852f116623e4221c97b075a189c23e892e82571b1c60286bd12f2300c4bb844312e613042f888f910f625a44b7896d0a1a04ac208864b0df60ec42a689131432195c60a45f18d4e23e41d6892f0d8e14bc4598c0f08fb0dfc479444391f21484535894b0dd20fac448844306e622ca221c57d0a4207b451985c515161aac37d84f114be11f42f8844317d904ae2e484c10a1a04ac208854d0bce299e54884dc91f3259c47c8c0912f123e647c86f914ce25cc3258c0512da04ac4bb866712f504ae2868431098217242088b070bce203440a82510f96140c27f843d087e164c24e812b0b7614bc4594a6791f214842be86c70d5613c452f85f1090200d4602842e91f323e44b985210afa299c37d48f9980623e44b341ab8356126247cc8f90d8e14bc60988b2982b1f9451287c90fbe206412885c90862179c27f85f9014a18dc3418b4698270e04608c8f3181f189c4bd48f9898225dc4b8887b12d225bc35386bd0df625e42a685810ae617246028c0b11f225b43ef87e50c6a1044286843104a220643e48a250bce13fc2fc843d014a167c2d0868308da2992606c3110f1d302e26084d112da143450c4c098d7a185436388f30a5e301e1c088b2980b18944bd4c038c3225ea600c33515f12ffe3ec882097fb2b745a585de900f1f244034bbd86962c3c19b8335177924664ba850912312fee29384f4977b10a42014afb81b615ac57d8bbc97f323641da89149713268c1bd8b8e862f0b8c10282b286070c5c1814aad97122832399c33106c9066e19c8aac810305fc0c1819b01021ccc39c4b898c1a189c3128619141224344e48a030b92104406d837f070225244cb8b890bd62a445e94bf786622f442ef836904020f7c1394bf58a461ae45f9c57f01ee13ca5f8c7d50f392fbe27884f317db00d42174beb8af612b42e24ad9965e0d941b3826f15b12f063278bc097d3131c2648a1e871f0a5c1c74be786760cf420147358222))) (q (ReplayFast.packedGroup 6 0x2dec3c28d28858b277422e8453058a19ec30c89e09a530bcc10b82be9a4f0dc449d4d258c4e2782691c60d13c134866568cc70139347e1b8894498a331445bd4d1d86e2258268dc6c11a3309b41b24d1786e2258a68ac3711211344e42d870298ab31544988375125934464a48d0f86e22432686c6bf1999310606e88ca95a7039406a87d395a6310233ac44d0c2610d2118c2310cea1f4a685c77114193426481895b06ea2632683c3711285341655d895a9a07015c588458d88b216325adc5770b062d6a0a3c071028d340606e84de99ff166450c4cfd8646328267dc65504321e1a67cc2eb0d2d2ea619a8ba899ef1c1416c870099eb19542088bdc99e71e543f38bc8974717d423f8ba2999719541108cca8b0b195436586f08af316142bc8b5a99971b445928a3b0de133261e5895c980315940e685990a222862413c56b098214345a647678d7e2b82172ccad06ca082417283e68dcf2114230845f0dcd075e3b381d68ce319c4330882697ef019c0a244a58d7e2fda19fc00d067d10760078c008553003c154419f8aba1b2c377884914ae2e1c28582510982166442787e309ba214c404843915760b64565819f092600f42d785ab014e11a425243fb87f61072096c515025932ce1fd8cb298f3142c63c4735807a1cd25a3c491168d2b0e2858ac288370fec20d4c01802230025f4c3ff17d12ec64ed8bb08e6f072c39b4a89992e2a2257cc00f15f125b6286896c871f0cb41c741978db6065a4d5c32d135520e6003883897e70c2466547bf8cca1efa5eac52317e52eb6664890a8cdf2eb45ea46658cca19ba46dc9e111b510160248404886b012421a4cf18d4e1aa417282eb0c9133be102827299db170c675c543093111f62e484c10862143420885fd08fa1382674c50d086213042e484110bd6203440a82510f961f9c281843f09c2043402580cd0295339e188880c99cb03e4671c23b0695338640685ea99bf13841a1c3430bd5307629480070d7e1aac07d8063183a302c0934cdd903226ca66dc14919b302bc0384ab98d4e1ab455c4cd78ae215ec00a4cd5882a08942f54bf38d562fca60fc2511032307c2814cd3867a207a305c60b140d2d5e1898b5699a30374667c41109c133361ec833906c9332e11b8b5699930dfc4a34a63992e298a219c0490865331e19c826707c60d92662c8fb06fe24da661c94706e6258a660ccc1125a0de44774cc186e60dfc4784cbf920a25041b8895c997b189c4b0837713251d6e14a875a95f3004457c4cbb84a213fa516c5c9145932e625185b095ef172457b4cb782062f4265ac3530bf932ce2078415143d32c665185ea995f166455d869b09fd04b621884110b9204b42fe4cad86d206c41b2412d9036208451187d917a604b45944cab8d961c02654ca2f0bf1329e19485c904b60a5c10985fd0e8b1d1440d4ca58a061e2e3ec878a99471f6440a4a6994d20d5a5eec6f1109e1f8c4088bdc994308841a24c9f876222b264ec4cd19361ae41a54c9b845608ec20346f389ea13cc205854d0de6179a64cc4f509e611fc2174c97808a011c1b44c958b9210443f1881115c617ac0668c9384160d2a57cc33b15f11ff619d87fc9923133406284f6976f2edc281412f8a3204ba0d6c0c70359323e4f98c8d8c3227da645c1f904bd321e1e686830e0522360e6855f111932161e8893498f7036c63d4b9581b615ac5a64b03874604545b183c91495200e2cc8c8682671b5c5b18329172904be2cc84c1100604cc0978c85160532261f78a5c990f0744401c5130aba16bc400880304a2288c565812d179131a6634885a989b14642cc8c4d190b22445654c8389e613c4078840298f715ac63d4c818f2e2c9263fc4c101b615ac63ec65515f931ae365859918d531ee3658afc89b31bac42788110bda1364524488d911a16ba63cc59904a2295c5658351157531de4c9837d128931d636b8a1898e71664638c55f14311d563aa813498df2584636c373128931ae2b281c714b931a651a8aa098cf0ca41e88356910b2214287851313cd221644288c08eb71cf43ad8a6502c21b641c5497d87460eb44be83c9132906b60d6812498cb1f4414e872098c71764343860498c30cec136836898bf01c40a642ad855a082262ec149004e053262dcc5911ea0df44554c5986f60dfc45a4c5798aa23d41b788f098ab0dec629c3711299313e480850b120530fe47d837b130930e62b58bc89863038c06c88c0985716646094c178b3230560e68c138d962a3e2b28a5c86c72a3c1b14a8b886214442cc8a8b0d321a7c566427184e21b041394bb593c2198c33988da95db2784336865f11b512262448aec96032c043754b098b962ed21b5c31306022cbc04e812106d52b665848aa08fdf15643f7470b8d822b6220dc70b0f82106a608c1210299302e0a781a70295301e10a8710980b086c2f74c03822a25f25f8c11d02892f665db84fe979f28d451184dd0d361bc208ac11518211b3636686510dd92df60dc83f896db023c0374b3b88621412534cbf10bf928663828a690b5d25be326820f143d25b60898431165104ae2aa8a64822b04ac08a8379129525a607b84f8825704ac5be43e983620fa2095c12b1821235e2f38b6d08791b3e3678b2312da1bba3f7c6cf0ddd17c637786ed08ea15443e8412b916617c408a894b0256) (q (ReplayFast.packedGroup 6 0x2a3a6bbc33106ce0e8c1f38d69069535d63e7890c9ae703d419883671ab605126b8c55f01c628e26b7c3650d6e10126b6c1cb197106f60de81c90e4134fe2cc8c289a7b0c9c08d4c6196c625fa5a2c0f71a7d2b8e208880f1446086c5714ae78d823182571c5eb15c626bc2e585cd15cd2b8e208880f14462d1457145918d8234f4198859104d2185456e8d6b823e04ec5ed834a9ac716bc400825114ae2b2c5b1810d18060d9c1e387710746283a2c8cd3d0b2227e44ca8d6311d2073448585090b32292c6098a0e949725f41db83a31252300c1798a4b16c535a604681a9028a359e01480709acb03ac07c881e9ac734f42c88a0b0772283c4ca89f907420ed4601892916c6216c51a8aa10c0e28026afc4d10a65356e07a83a106960f9c0148d5a9aaf0ee46aac19f141d164630685908fc31664260819f11d6272450181cd0abe10443f085ae98031b2c60045919326355c4fb8531138a14a44f686090a12357c6aa83a3022a0f242c8810d1ac3166449a8a4f159516461d183b717a21b0456e85df04de09b41f3824d035216426afc6c10662325c28480eb01f204ec56e85df04da0f1c42287f70d92157c2cc8c3d1575355e29483b90c1a355a6aec8130bdd356e04680709aaf355c4fb4d59833e27226abc9ed1aab067c5064d3d9a8634f269cc8e90b3234e26a1c6110c2a282a69ecd431a79354e1bd89029aa31b2c4134d4f9a6e238a6a6c901119e34de2cc8d368f9f067c480470199ee1f3c3804d4b8c1a27da6a1cd431a9318344a24d439a8635126a3c19f132d30f6260885b10c2288c3ec8c3c9a8b18344c94d4386f6350630689089a6b04fc69a4d3f81d203cc4194d3d928e265469dc37b121534e64a389ef1a6f130469441678672047c0b34d3583c225c25edc22b0476207a5d5cbab17b534ce1a5823b193134c613483310bb608ac1724a9f80222a7a697c04b028934b621f80a500b534ae03182909a53038c4464d27893a10f256ac42915a934960f481db027e027413783629a332a4468c881e9a4707a40ed809c9a43053c66bc4f519a700ac64c4cd18cd2197446d40b5816a027255ec23f045a207a4b4cbf306122af440f45878b0e25a2649c08f03e53146285851113792fb602f814e972701a404e4b718a9a159427980f711d12d9e51a8b3e96832f1459f4405880a181259ec6630be92cbe133809c88cb002c1244425885210942328013002a100a555c0c502092a7e1368a6295230cec6694a89808a011c1b14a8594ea2a444f04a418f26192c5b34a21821a279612983c706c5278628d8cd093bb2e4c2f4499f8b06267a4ecc57d0ced27562658b8e93a32cb459e88ec8123024469049cd81222a124ddc09119ad0dae048836a8e170244385430381220c0a005c0910015004e0488012867f024419f484d81222132154c09105510056048801493370244597498981222aaa17fc09105fd25c60488a888f9b02443e649578122288249dc09114810f7604883dc813b024404e491d881613e247fc611141522fe015842e911313c401a84f28f7f15dc2c188da8cef13c42798aa317d919c636e86df11b5199601a844c893727bc4748587141d11ae2d7846b0b61125619c83688917281c22ec6271409111e20684dc835b18142e38c930bd105b621884fe818f06b41b14099899a101a048c9e1012226240b689d1013222fc29780c6813327744f0849b092a026404889890c4a26ec30689d902da2744218862711fe111c4ea8697061e247410c85c900b20de428a8957185a2dc44e6416d93ba02444c484950132126c4f08697061e247430689d90c4e23fc22389d508b605b44f2445b8b92114a0b6c16d13ba278404889890c4e23fc45f83ad06fe24ea0b6c9dd13c202444c4862711fe116c4f2845d02da199222ec9e113ba18344ec86251376189c47f844713aa28cc36389cd0a120c6a22dc44713aa27844ee849b092a026404889890c1a27642e48697061e247431388ff08a71b2c5cc431b882213042cc8431181e13fa04dc10d0a0902461f589e113ba116c22e84530c4e2e24048848b13c9024604c89dd0136024424a849b0d2e0edc18d448b93ba278431388ff06ea255c1c088bf0c4a26ec47f86cb13c21afc22389d513362224245887b15c2273459a89d08ccb1afc4ab444793c218644ee42c589ee13cc2f98037088e10ba0b6c3ad1a4d026604c89e0818f07b45a0409993ba026430c89d4813319dc13b82c50c96277422d809b0132117422985e10cca19ec30686710d7e031c19886c707460eb437a83e706ca09cc008820704021aec1a584e9099d031e35f89d90b9209dc22d845d08a624ec5bd880d0f7e300c06383d917122622063c3390dc2116c04d8099072a0e9c0b680c7002209cc1b647bf8dae0c8c188837f0d8e22fc29484c1139919c64ab8d2712ae0eb41ba89888ccb19dc4ee845b0cca19c23c2c5c908622a7c53a467188b619c4325899b11121b2c3c289d10c1a18944ec89bb0b92314449d839f075225c44c483c9159e212442a884f14ae1ef44088c87163e1c0c53a85e70cfe2734207852116822d1c0dc82f985f20fca3c2cacf1092213c52b88110c1a27645bd893b073e0ea44b88b63131119de47f8d2513b90b164ee845b0136117414982c50cca1efc33b82b51a4a23fc3258d2313b20e741d189891276) (ReplayFast.packedGroup 6 0x164436a472b92fa283a36ac5090daa29bc2cc8d5711d229644008a5716c6300c1d18d548dab281c45189b113be0cc428489c70a66166421884d101fa0d2c5ed8a6d02a22a2c33f86830daa33bc3958a0f074625f460189350dae218c43087b30fb22f941c5472b8aca361a36ac0fd06620d2c11e8a01046a24a41dc8a0f18d20b3234dc8eb1406223411e80cd0695180652b8251163e357c4e4431781f20d2a0d1c1a313290bee128881909fe1a6c34f870513ca17f20e9c1d90139068e0e182770b2214245fe894713be26c44518a0714de271c21885990346043428287ed04a2293451a880110ba2d8c601815311d20e9c50786cb159e2cfc58f8cab190e11d42a883cf03a5054e21885990a0a293442e8152834727bc2cc8591140e29bc4e38431114a26c44ef81c30a12068c50786cb182a23a4166886310b621843d98a350fb22b3c59f8505164613fc23a86a302ce300c1e48baa82cf03dc66f8a5302ce05941f2809c859b03dc2cc8b63163e0c5c60141a393de16445038a6f138e10c445189b113be070c284834d025229ec677808700b6300a043c1cd0b3210c436b83c916c60c8c50c886310c2217c2b185530f7a1ecc3ec88090faa0fcc1c5850509fe35b40aa80bf0d3e0b3202dc1cd0b3210c445189df069a04a419c81a310c6218442f87bd0f2e1f2c3ec88090faa141459184ff1ada16bc23586a30d3e13242a6805b07e60f3c61b405b8862228c4d889df04ee0d3409482cd010e2a2c33f805a859b046c3a787530ebe1cf433f82cd0c01068e19c8a0b0b3210c445189b113be09dc1a6812902a6068c1e383cf079a0d8c12986d50ea61cf46b6880110320bea36ac4310236132427f87f10faa0bee4d982118c3a28020d1c1cd0b3210c44d889df069a1c145638707195e1a6436986d50d061fd43f882510f7a1e5c3e487d510020fcc6b685af08d6153402dc4510e1a1e343bc872b05f617f402d825f019a08441a2405b869a17f4129825f06d20004355805b15e9054e0e68599086214143fa8251100228546b685af08d6054c1e78c2282a71e5c3de8705158e1c1c1f986d30d06114453287d10f1a068c0a982fb02ee0d14108821f0e21308e1e68a65184619fc5c34a7b8b3214241a6812902e60e9c60186d707922d8c191886310c21ecc3ec838b0a0a2c8c05f819902c229ec08d41d38cfe29940e98cb8862f0f1c0b381658672337c5468a8906c62cbc1b381d902ca1a9c0a28395074a018c23083169abf10c46574cdf80ce07840a24bfd83862ad46af4b2f95122cbc1b14a4b8abe073450c869b1a5128de4bc87f900c61b5c1e48145037228620e1c5910a12070c47a898d132226542988529130a262c2cc8993098210c427f8d891aa5070e66f81c3149614c429489bf13ce28dc4fd86cb17fa2f4406680f5104e23825fec1c3146e27ec3658cdf149616444fa8531137e10c429489e70d7e0cc42848bfd0ad6238438b8d351ae6043408f8b290fda28d455089f3048e08cc4174d738d7e35ca5fec20b098227d421886bf0dde299c42489f304a208cc594810d17f92d2e5a58adc946f070c4818cdf14960edc49082f30d7e0e8c60183b911c216444fa8531137e14a44f385091aee155c2b48a371afe2f4251bc9f508621afc1058a3710c21f64594810d16b3177c5ac8adc946f0f2436b88931342273c64387050e0627dc2d0867f0c3229944f981c90b9210441f98a370bd535de5258cdf0d7e070c29489e7098216444fa8531137e14246bb8d7f819a04ec56e825308fa323a6bbc9bf0d7e2f441058a6713e6091c119882f023e177c56e82e71aed299e2e4841114ce17aa525c9f90387337c2c885090386241c48585310a5223ec4808599098210c427f8a4d10ba2d8c60183a31ae9070e66f85910a12292c29885291afe26f44f58599151610c433f86831b2627c436581c3151e237a0e1c99d111e272c1d083b51806070c48f4d9387720edc46f891f039a0bcc5814d7f8a6214246bf85991b22067c50489c911d61c7e21881cd0abe1c7c69f4d918742300c5b1819f10c228244e487d9086234fa6b9c5df15ba0b9c6b94d7f8a6214241dc83a318061b5c1e4859916c621843ec8d3f1afe31c60e68c709497337c2c885091b22292c2cc8a07141e29bc36589c7151610c433f86831b262a3c6774d93914626c44ef83a1076a300c49481c387922d8c179886310b621843de8a350f961f641f98d031646070c5328561167d292e1dc8a4b19dd36466aa8cdf1b1f0ee44748a4b839a292a6c6c0cd1119337e2c8850919be24c44ca8987130221fc47a898d132214c42948985131616642608993086213fc3f68ae31aa718644c74cdf99be354c49f4d138b9e19fc3b58d1299bf16442848cdf128e250c47785310a5224dc49e8599098210c44a284ff0c32362e49e89411b1310446074d878d96166459f8a5d0d9e214c0e181d31012299424f85aa9b0b067c5044cdf8b2214241bd890b120e14c4294890911f624042cc84c10862186427f89050fda17242088a23101e337a677c8e90a52237a171c2e319dd360e67b85af0b56065405381d4986f30dc5bc4d818ea6046a6bfc8e5086223726bec03d008214125c9c0431725338e2ed8ce3081135ee360826915ba047c1988cad06ca325c1a583a3045608ec1f38d7988120bac2024a8f839a)))) (q (q (ReplayFast.packedGroup 6 0x4340908a4f0139068e35f8a970b4a05244b8833d03f9059e159805b02ce21ec3158c5082cf016c43d82b300b618ac05582b300b61afc24a8167024204343108a5d013a07840a7845d0b32033435f85a50b0e09943fe81a30fea293431383c7124e1e5c42e89ff04422b1a52ec6bf149f331c08a83c90b322d8c6b0886113d61f642c3cacb0b0d059e35f814b152e169202dc9f9132a016c15980ab11fe283c503859902ce23a45278c1482cf059c527c511162d059e5078167021a067c4f780f70b321b2c52786ab16e22cfc52e8849037209440a7850500da10c44e34a4f941e059c086819f13de03dc2cc88a517ca053c031806700da2a444e3898908620f1c2828a4f0ee12f965078167024204342cc88a503c202746638c0316c621843ec8505141610c4166c629138d059e0cf89ef114a2f8c16681670d56216c6018b71146a2a725f1c0f70296052466f806312e21ae45f384f480b7265415988ff00b52b1e5638344962f2ad44e34af58086052a2c3c505086226f2043c0fb103d016e1598ab505660d340948947010e016c58b408795ea251c04380ab0b0e102c1dd8a07138e24a42e4851108621664110809b19c1021e6288a07074e1dca02dc05b13be26c44518a07138e300c4748511010d016e13b89df1362228c50389c711d214440a9810d00b52c5e6288d38892b01140238093012a2a2424a83e695eb2bd45004773938e27bc3b98c0295eb0acc56dc61d14151a963a386a494f717543244a5986621afc2ef8365021a294e12987ba94970e7c120822f193213343734805992a20124cfc50b14b10bee424809b84a2026c17d484389962fba3ddcaf70a2210c45ff47b7833e280a159c0ab14d627e415989948b1b15dc4cf42b38f6e02ac503890b111a0cc452980fd0696363c50782b318060f2449a886310b61ef451a8a4b12520ed461788e885670cc407e8d8f141e0d2c36083a1073e23a449481cd05e61eec1f983c706ce0d9408f826f04da207c01b84f917c6210c2c682b315b51eee3dd8a351542280452fc6071415294e2cc83310d8227bc6ab88e9039a157c2858d62942b2d8c49747b793f21edc4ca49dd88d6285453247b78f6e27744858a5301fa1fe2529cc03079202ac5b1886310b61ef451a87f906620d2c6c78a0f149624a41da8b1711d1292e1798aa107e628040dc8247046605244f2c11f103d277648589dd141e22341d0839f11d224a40e68c2b0a22271c5258aa113c9292e42788111416186c5008a378b922f824f2ca0b0c3628024eec90b07461fe2446c90b0ff30dec4a347b78f6e35544f747b79a76242c6c789468f1b052405789708ef31b9400542fd8eda1eba0e1c4c90176140a0d1c22905220bf4184809c8157068c05581c30e3f189c4fb45918faa1a92055c1a30386164405581d90b3214a429885090f1a2f443bc822b046a08ec11e89eb0ff21c7c3f0811f11ca0e8c2ef81cd0abe04541e38c748f1b1afc1988c970a52142407580f501f204ec2ef8a97078e20cc42287f70d9231c23bcc5290a6214245e88235047a1c7c0e983310a6214243f083a30c4e04544ff8b6310ba239c4e2855f19291c7e1dc83a11b22045448f89e913e2156e6348b628157068c29485310d7e070c2c88509015604ec54b855b126226444c2898b0b321694218816511b1156e29485090ab6250c4f584c10b3234a447280f301d21fe22adc5290a6214242ad85a581e603a40fec627002d02ae0d181c303b2068c29481c30b22142405581fd0a5214c4284855b8ab6133e31389ed0b32130469488e68157070c2c8848b0156068c29481c303a6166408685310d7e142456587f1149a1f5442e8b6318060ce4267836504a6188431389ff0b9217f421889c4899f142408685991596293442e8b6318060f1c31383a71a1502ae0d181c301560766313899282cb038c52f40ab834614a435f81c30b221424055833d06ce0f1c0b281d9128627ac26788e483b3059435f833d06ce0f1c29485310a1207642adc937127a234c2cc871e83b314a4284862713da166452588e683a7189c4f641658d7e0cf41b48267001a074c14681448157070c0d186bf152e14a42c8850902ca076403180ab03fb250c4f58d3711c907663fd88331a6e1fda055c1650386068c35f834d028a02ac0fe8367063e045436b81b90a5214c428481290c4207642e4859916c6216c430876b0fb220241ff84c11afa165c49e89bd010e237a0fec1a919260f9a055c1c3028a05940d186bf152e14a42c88509067212541b38971078e02ac0fe87fb10661fdc267c599149507f629485310a120a1c01c86210c4e10ac22b8459099e169435d86e10fc227b20ecc9411a9e27a20b2c1c303461afc54b85290b2214240b281150dae0f240ec8943113626a44eb89eb0ff20c8c2608d610b322d8c00c8a3710c6216c2ad854f0f661dac1c583890c7a07f405f8a1e83b3068c0e186bf02ca045454b85290a6214240ec806310661edc3b9cb63086221843ec8d3e83b3070c0d186bf152e059408a8cdf0a1205140dc8d3503b21acc59783e706b20b843108627052227fc00b85c904160f2436b82370b322d8c50c885b0a9a203c4ee83be82cb337c19c8a5302ca0f9464b809c8347068c4fc41d399be074a36ac70f0ee6097a17dca5705f5068e4ca81a30662070c6b581a30386) (q (ReplayFast.packedGroup 6 0x28546a380c917ca18ac5f28a15183631440cf8be70192252426085991392278c4da83cb0d36045463086d7065235840998863187a045c08c87b30abe153c564838b0c7a05843ae89b68d3713042cc83a106661f842f0869a97df2fbc4274c1b942a0dbc5f3c05b17cd2fbe40887e3183613725f2cd55142b032461b81d3142a03240ec8c36942b142c5f283cb019230dc50a836f0c4e30544a24a1597ca032461b862706de239c1dc862b11a624dc1d38a1510c21f6469f843117dd31e61b78be498e3018c00b4c3793de26545f28a11077223a41d18c030a161b5c2af81cd079633fa508ca1117c930ce60186d719fd2f0e06a8bc28e0f124c2488706982b166461b4c0b8c3225825f2c05b01923054527c62712c1217e605812702952016115823b10150326064898d1206016c61142cb90c2217c3ec87d517b1032640282cb0192293c5f28c93126203f427a8c3313261b1c3568625189f06941a54c33910217cc5de4bd98a2210c45ec4be58d560b2c52786c6955f102c32585ee85972654064c8050192016c62b88ef01fa23c41658be5149e24341e5877110b628d436586ef0a9a13cc35586c68b0f212437740c9859620145f28a4f00b60dd462a896501fa032446a858706ea3154267839f122216644b2856518a630bc288884f12a6204436386ab0d7a13d44af8423146e33222c3c5650d962abc68240c980b6259436583a1099e3414431885b0f7a28d406483b5122103261d084cf0d9603f443c82f315420fcc4ae81b9177a31e42c380c9186613ca165cbe500b6313c47883cb18ae23bc1d181150b321b5c5b1832910c621843de87b310120ee446781cd07e60e241c5815505960edc47642cb8596073443588f711fa0a6c17b890913ba144431288fa989f2f9402d837518aa0e8c08a84cf07722d8c46a8863039a1ef41f982f3076e2442563c60912bd24d6563890a900b201402d894d126a0f444b3898b192631c44984935900a262c5f28935132e264c2858971173718944c2493597ca201402d894d1736324c498898b132618944c28c5112692e6e4028c93173624c2402cbe500b620144788c9518ae23bc6ba859912020f2c6278c378abe073461b8a18992b20146ba8805119e324c1dc88ee9927016c62b4c7580ca00e2402c3751009267e51a8c2e900b31d45f2805b12b2016c5278c57125a20144af860d12c120162af89610d8e1ab430c862512ba254c402899e99132cd44e14ae38a2e2b8a63ac37518e931e607a814898eb016c4ac88d50b32016c62a83b912ca15742858c538d96322458f8b6796ce216a4cfc599133d1f4e10e87d297ff096457b4a4f97fe016c5278d0898470dd44ad4a4f949e142402d8c23129a262c46c89950a6226146298931126b31d42cc855f12e230f44cb89350746259a63ac3d112ce31c61d18d4698a7314c47a4c23949e142402d8c2311e2240446783cb0abe073448585311a9a23ec477859912e228644868c378dae30aa611ca4f0a12016c6118531186e31c41ba8c1712c931c628488d519de23ac46e83cb12e130de1ba8c5512b223542cc899f1002295c5b18c2b87460452611c05b1595305602d8962949f293c5ffc52917c9161e1198586806300c42174a4f80b6293c6844bfd9a9627d2527c1730a12016c0948be50a62315c527898710fe25344c58985126216641dc89970d96157463c8c3d1002360a527c05b17ca14c42848a4f18aa0dd44ac83b917cd293e47889010796350447d8971149e24325f7cd4912852f9e0cf896497cb016c5d3c90b15972654563c37512c5297610585ea949f23ec48384311a7e293442e8b63074e04524b8c5990aba30f43b842618eea09823e9c4190bd51ad649184111235161e123880a899f0f2c1e4894a8567091c119881e83e704345d341a5993200dc27a40ab8b5210f202dc0ab14d6016a0c2c3310132054c2d2405b932a016c19882b30156161c021806300ce02640c286c104d2262456e8cad0122047c04e8d311af102660368063008603f41a5822b047a026464c41858566161c033805b066202ac35a86ab099e03ac08f80cb029206940c281f2899f133c4fc46b58566161c033805b066202ac35a80eb0ee7047c4b881488d6b0acc2c3805b13f201b4033806300860cc46288a070ee6207c13280908b0f016c19882b30156054c2c385a581fa052c1a58ce5008a08ac64d840309e9161e05582b300b627e40a984cf899e16641988bdb13de355c474834b09823632267c50b13dd0e4613287fd0bae0b941c8820882a703ac08f814a80b70acc02d815303b1068e2188129098214342088ce9087e085411287c30f8a09445118b2909fe13840d080bb0fa5054e159805b0c2a1c7c0a982b300b6059e313894482a70acc02d86bf092a02ac310815300c6019c03681670c4e0a3414781a3023e048409c809d1932331c35a86b905ca101a0d1ca9706d20cf400b416780b60acc0a9806d02ce314426741538566016c0a9862b0c4e14444e2415382ce0acc02d86bf0156068c31586270b0e0434245827711ce271444f89ad13b6054a2c3c14b152e03b40f0c0fb002d068e159805b099e059e02d82b30156059c031806700da078462881a283c301b403380630d7e125431080f717c63264146828f023e1ad435c840701220b920d1c0ab0566016c35f84950346) (ReplayFast.packedGroup 6 0x14642978a890dd20f2c1f582b7078a07940c08759029e012c0c388ef10d623dc02f87db04da09ac4838b93034630fa02fc8f710d6012c297806500be30fc04e826f120e068e0d1890503f71864484418789a20dec0fd87fb04da09ac4a18b93126e14340c341fb89a2019402f8937013a14341378943030f10c45948b3d1b1506060f283c9022a0ce41e386bf06ce048408f83650a5e03cc0c3818f0302189c3fe801683032a240fd837b06721f6c102826b072a027437186e503022e220fdc3390ff608141358395013a1b8c37289a30303126425785bc82b30174060c3eb115e316c03bc5d5119501761e5805d17ca01741e4851900ee1d9c395407791660e8c466405d96e20fb41e586cb00ba0604267887712aa253c0ac88f10182082c11e880512ba02e4550865510aa1e1c3c482bf00ee0e8446a40778d960f3c1e6856b00f601f403b8b790e22173414c81fb14ca130c52440c187960fbc4b184cf066603041a54159899e1b2c1e5851907d62b2c1d088d50ad61bbc427881102b21af44af8a37181633220acc3eb15c22b2a060c6cb0796133c1d088d50ad61bbc42a8761129e255443b83cf079a033407c80eb02fe060c405807b00fa01dc0fa8b790e2213140ac80c114ca29242e585cf158e332226ccbdb1215060602e86cb16e20fb41e783cd07960f2428c84d903021d9c397478191e60e84467472f84160d04601890b070a0e8445189df11d208f43d38a010e7a01dc56042a393be1cba0c0c34904160cc436583ed07de0f3c1e683c9078e146460183a10ece26c445189df11d215ac377884910aa213c3b087890efe204415186ab0d82281c2608a3714020acc05c811f019605440bf818101c201f403b8b790e22174418881fb057e19445a3876514c914fe2e48b608547277c198836706ca047c1298201103e091c5008cfb0caa01dc15144d98792300c1d084d911d20cc402e8b7107de14fa3acca891312019c0f5814e8e5f2a24451890b070a26243d3809f0e7914fe1a586cb0ad61bbc42a876113be228c4d88331079e0f341e380cd1aca060c0bf81f51a3601ec03e8077140e2de438e8711098a056406087d70b9e292226cc05d08771d9c28c42a384322f045ce8281057e0a8c01d882880bb017446541638d822bba02ec53f079222cc5b883a111520ccc1e588b107da0fbc1e386bf06ca094c10087a1078e0f2c45885df021a082c365856b0dde213c3f188550efe212412882b704ee0174126861f1176130428684dd0a0610ec140405d84161b2c2b586ef109e1f8c42a877f0f121d8445e88b710ca0f3c1e683c90032091c4628cfb0caa01dc15f8b790e721cbc3ac805d01a61c442e681fb09b101760bf816309c6104402e82808a7f1b2c1e488b316e20e84454856b0dde213c40888550f121d843c088ca82c714fc26281628f0315ac1e588b1117a21941a083ed07de0f3c1e683c917a203340c1807716f21ce43d28781070a2f9c46282190caa0afc5e08b9d05452f9e30f8d5111752f9626783a312c92dc61e583c916ce2dc4267839f12212dc61e48c030a320e7c3b3892896cf22cc1cf88ac8a3314645b381d912052d9e28c83eb02320e044614b3d8c3225123f0c7e1128d28561948c028fc328544574601933223a228cc3eb09a2146430081190fc223341c08a8f921a200e3138a0c8c030fac26888030a3204643004a15870226da3f0c5191aa917ee2088bef0dd514662fd85190fc20e044bec71f1205221631289f68fc327e428cc7e10bf614640e883a3110a045436b83c918e625f2508c23b0456005a4bec3b90702233c31388e6910b1f841d183b90bf6074428c88e90abe25f4619407f997a23c200dc01b00fd1f862c888850fc226de0b388ee910b0e042fd47e18b22251a3d0c5d5115517ee08c8591115e230c2fd86cd077222a44428c148ebb0bcc45646cd879230aa2fdc1191195164608c85910d990b5616a85fa8d9b22d41a08c5b18ee1a6e31389948c03067c466459186fa164408c85f198b6175631388c88b2304641be88ca83b31c7c4fc41198232032438f81d88af310c42e4876b194a206c65a454f866e03ac1a544438b921642130c5d5167907664fc8119823203240ec826086df132c2214261932a046608c80c900b6153c1b780fd04c214a451982d18d5a1aac315816084c3258c13082d1141d0d5e11e8bbc85a30f2c07e88a5193a1dc45b88b6684c3149c50786cb0a120f2c13b89df1362271c2cc8c010ee2314c474886310b621842b0855107420ed43d087b3146a1f646018929159e0ca45d586cd15920d5c28285f105a207e4218826086df0324508816706de032408c854f14221854294805b12be28cc31586ab0b3225943658955129e21dc4a9851108622a3c46a80f709e615342bc8b3f0c6a21246c383cd0c0118f64a385a586de258a2a7c119019231e42a785290c4e18ac4a280990d5a28ca04cc0fd0132169426681608a9f032402d8a1112c60f2c1d189df1362228c1dc88e9180616640e683b70dae0ca45b1892910c621843de87b310120fcc564838b05ee0bc414d81551416277428882cc82c30d2c11e8d3282670dbc4b04119819204644f7862b0232262c02d8959079628544f880c913de04cc49e877110b628d44de8c0111be0ed448f8aa10c4227a2099c1191316016c1b789588233))) (q (q (ReplayFast.packedGroup 6 0x283c58b89c702d20cc41db892912160bcc29685f71402172410c8a0b096606f40eb8435030d075e36b83a3180506f645285bb0b8616042b9893b11b62bb434486dd0d2e0b7c17082dd06ca1aa43244187896614b42c9870510c6216c3de877f101e0fcc0dc8ab10bd615cc2058499089a04840da804b06c6050e129828081531bf42fc407985ee0fca03ac07504ee017c0ac8331068201741a68a0f070a0ee43d187a711d21ddc1d18c030dae2b6c50084110b92277c4d884c10a1a10c403c834b041617ac533880d0ad2155c40c8bb90ebd01e628680cd1aca2b9423e81f50fbe097c52b8c8680eb017c0ac805d003a283c03a85191416199c4ab843709a20fac03c80f901d6050c15985f5174610b422b84ad0b7617140ee849880f30ee44748331076e24a448582f313be228c4d8843707460d2c601820b0566091c05c811f01521b5c03c40a987d61dec3dc83f30372051402580710502023c046825307ce0d8a03cc4310a1a13041a6825114ae026c2818703190e167c2d0811b0cfe1d3c3a987510ebe1cf40de80790942103402b80a50f8e02a20a1c66712ae0cc407c80eb0276050c15983a30bea2e8c2168b1b095a2b741b38c350b8101d61db8929121628042e48411043217ac406881510321f2c674850908622c1457b405f82b2017c58b805f02b22b6c02f82770d9605641a0834d003a28041c287a9030e277c4d886cb1092213c52b8811163e1c0c53a867f0ca6167c228405f803a056403a805f02d3282c30d89c680bf007402e815900ea1b2c2fb851907d610dc02f8a43066223a40f280f506960acc1198247023e0514038808f1ab609cc1b1405f886e007402e815900ea1b2c19885190b4e212442a884f04a2295c3de87e30e0e2c7c3818c870cfe26c4451890b0982143421885a10a06043402f818111d20bcc0f280f507e60d2c0a281d7048e027c038405f8ad607f402f407594021b2c0c386cb109221544278a570f7a204458f8703190e19fc4858a37125205a445189b100ea07f43298b4683fb072417c4075914626c42e485e70bd2105c13f807507e5061e5218aa1030324a40b4c3b511d1056621d805c8273033441340c1898214340b6407583922d1a02ec8cb07d601742f888ae80bb175441885190d7e1b1c29588bb11560cc42fb88c900ba186408688c50bbe0da4173825304e611f41008c4680bf13045a3850d088d017631286c70c3222ec28488c5086200d66c48b28803b0fac1e5805d006a00741e4805d18060f1c19c80c10876223402f836506c61a9c360810d00ea283c5038139162d020e1b1811f111a300c1548083046e207a09cc4c10a1a10c459487ed1446282c1d388e901c6137c572854d1742280203ac43b128d017e1e383c9180610ec4468a890a32094c132826904ce10d402f8a07138e04e41348a07086214345448267127609941298075103e018c0a2810d16521fc43ea89b3025504e6066847d02572b6c500405f92762234296806d1822053c0a6809d018a12d4332881e803b01741e583eb003a00d64968c57149e258a00ec3c900ba300c1e3815906720074446805f041600d41b283630d82047c095881f055208b4040412b8416223411b823f0103281c4948a0115421954030c81316e500d602f805d02b200741e48c03078e223419c8a890a3208041338285050624ec01a814500ea0d8440f8989005e018425b8a0a806b2a2401a405f80ba056400e83c918060f1c44684c10ff20ce454486cb079e0f341e5851900be02d4132826904ce24ec03a881f0032018c0a2814f021a0d84284852d1312020404f89b11146277c50389c716f210c44238b29194a1fb42e78a35159e1bbc23a812a816b2234601833915120d941b186a9023e048405a806300ce207c156809c816b223414883031415020e1b18121023e223460182a9109a34ac40f4081878e0a8a03ac3391512047c1b381450d56019c06581690139017e601833900e900761e48c0306720f1c54486e90a320fac35f852f003a0d9c1b2820b021a047c0908201010200cc0148759029e24ec0f2826f078a017c1228181120a2424477890719d2189461f408188c2115422f81fd171101d64468a890dd20fac01a836506c6048409d813702720a4442683c5031e2ae42e282dd016900d626080cd111a1b2c133893b006a047c07488e90ad635445a689c70a122cc201ac88d04ce24ec13284c1019a1b2c40f80f3004e00d404e8c110a122d342b588e8806b033444686e909a20fac1e2810b0612020c59584b511d235444e3401d8792045419c83c70d7e0d9c090811f021a0d9428c852f15121b2c1f783cd07d6017c01a8759030223b4477886b11fa0e9426088cf0ad6038c3778d5110aa213c61f87610fc6060c2718075081600742398081013e02741358c750fb5060612985190a5e1b2c1bd8187121e053c1d2893b11a609bc2b589430dde212440c8181167a25020c0caf7034500d61e383c9022a0ce435f836504a60d9c090811f0a3214bc54486cb0dd20fbc26883eb019a04e40c083c5021600d410282990c4e1884134862b09161b2c4e2882708fa238a14cc8cf11de15ac41386ef187e215433a8761095212d40bf809d02a20a9c1ca86e30ef10816365837b11a6209c0d1c9370c4a251202fc3c9022a0ce41e386bf06ce048408f810d06ca) (ReplayFast.packedGroup 6 0xe9c4f780c9066203f41a582a70dd2035c291815312520bcc1058a0713be228c1538c970d9609dc500805f0caa2a8467d8365109221541e38a570f7a1e243818b1f07e60afc169863b0b42028c04443a78ece0322153c6bf054d0e560fe8831119507f63658277066201441f5839502321d9c4f780fd0a460d2c10581fd0d5613d4279840b006e153411783c5140108be2e485eb10261bba0fec33101fa0d2c29186e901ae24a43988a0102a70acc08f878d02a5035e1988c9701fa0d2c29180d7045e0e9c0fe43c58566108c08f8cdb02a50e9e0478772872b1b2c02888c111960e5445483b5115a232439883a58c3223121cac6bf11921d5c46185650d96186446287310dde2d9c42483c90e510e4607c824706950106020803f0bf90d1e32985e684870e041be88ee81af090c1a3402581ae009201dc6d31a25006e01d801a81230ce404843858a1635c21b0c50b1a7d0be636082f8869f165c4ee4347868e292a012c41500490d0e2888c3c85cb0cec172411d8aa21b3a050c00d0239006e050801a864b100458441658a160592184c6c11a31024664b809085f30cec54f407f979a01fa17bc33b1a350b860f48bf68463175c1184031890600c216ec33117510ab634f84e2854f1b0450342a38ace194c37542998982104435f85c904be0914066880d14ba2f4212fc4c115ca1f7c122c43104a22c7412241f38a1a2b920ebc77504bd0606129847c82631304247849309222b32096c379125902a61bc895c80eb0ed44764051803a0e0403a890b00a2271c31480751415014600e80750702242c1be894706ee258c054833107d6282c30e8a01077223a4028834b0416184406d84110a36281c2e485eb102a1f9c57240518252134402886c104d204b2028c0db0822146c503843115ca1f7c3f282510f922ca4098843e804b01ec1118051004a2da2096c33106ca0da465680c517b60e8c1dc83e7020e0b8407fc027052102a600e80750702242c505861d00ea00745058381121618440548075003a282c4e3838101df18a448540a980ea281c507801d00ea0df44a38a010a3610441518929073e0ed46018bc711d101d600e838106fa0fac03a88ef0c4e31da03ac3eb003a0e041bb807f0d7e146436385090a5601d431386150c420cc435f8129140a27144ff843108221724096825306d22d7c0868bd11652082c65840758a320fac00e838106ee01fc35f80750d8e14ac2848331172223ec48484c10d7e183430c8907120a10c40968ae504a61f7c0f9836880eb007403a86270c56271400e80750c4e0fac1c0837700fe0cc435f8495015208f45e88391019a2834365882711ce0e8407780ff0dcd02a600e80750c4e185428d8a05141a27fc1518411124e0e7c1da8115178e239a03ac381121a35043658381120e2424312861911f62414151841111da01d41da88ce80bf09bc136893b049a00a40a7401d803a017c0548180823b24ec0a7814900ce047404e418191fe24d2054c05f0c2a017c00e860d02f5017603b805c80bf007402f80a9140e18f456d8b170302283c4b18a0103ae0e8c6018329098214342bc41818d96280420882a3030101d6260850d00e902a614c805f003a189c054813382662512054c6270152189c50286210c4e258428685190c4e14bc4ff841119d2082c1538a0d0d8e0e8c5308c03019a1b5c1948834854f27fc208850d09821b2c03a8baf05472a8432a884f102229d214cc07700bf00741f5805d04fe017c5d3427f98ae3154477405f80be09fc312817a84ff254c1ba88fa80bf0a6402f86cb0dae30ac13f405f80be1ab428685190a5e05ec30c82a3082233a4105834b019a11f441a8279069e23c2151c95d06ea241214cc95f06ea241a13fc90d06ea25920bdc96106ea242202ec8711161007602e8d4300390566031881e803b017400e8b170c4e02a631589c4803b017400e8159128e281c28684310152143400e894700ba04ac02e827702f61f7c406827e82f7172421884c1069a206452b831102f626cc64383250ea61ddc12f40a985321a6440c80a901350a663ef880d025609fe2e4841106862b92122c8190b9226cc57f831082f713041a6825101360c4459485a11a79017600e805d0876223202fcae10a31007600e805d00be05ec28c82450d822b844e3860f141509163b38a06845f0904117881e83fb14b449d8149029e04845c9418780e205120bdc17b030e1884305418787d60cc40de8a0714021b04134841106ca0da4656811f030e283c6bd83a31a6235920c3c50d098222941f586cb00ea061c4748ce30742312420241bd8c2a122a0bdc437066214641f581bd02f61d9c5038a0f0d8207f41d1834b0566047c56e824506cd07f62e986c1066203ac6b282b304da0e8c172417b837a14643b3890b1402283c1db892904320bcc1dc88e90822277c45189b1098214340bd85eb178217bc35086990cae0e8c601827f0fbe1fa43d58a570f7a2b24381870503fa0b4c5a3427f882217ac4d784dd01c2034c2ab8b08848b35a413783e682f7205c40a87bd0fce0fcc270817b09b906f60de81c9040b297c50341c98c32182450241bd8d9610ec4858a01082206f40c0c4c10a1a01d40c041bd9542195410c8d5c830f033407a882711d101d62b58bc51485017e02e801d0a32056402f8075030d01e60e48078830f)) (q (ReplayFast.packedGroup 6 0x22402f801d010630b428a80ef03ca26dc30a8903119e01d4550878116ca21220f2c94311ca27d41d083b51806156c49240ef81de185460b890281df305c4fa4083803a04a461680ef0fc214542e481f90106189c46784310b32079403a4083810623840408101123107e64fb8baf086216640f2c2fb154103be00e851501de305c0f0c627120503be60b89f6816b32740b04091820603c400b408987020072041c717127d017e02f802d8c4e00b2040c65515b1017e00e805d80a20e04480402d80a227b200ec3eb00ba02244658119003a00b4505808101062b14077805e810715f405a405f8a46017c04380fb0afa082c452894714022b14048822112161ac436e86df125213c446d830b15a20794152893a8103022450580810c360204044805d141600b456280ee8103022450581e10c3a022402e863d0102300c1e480891402078413b89c7141e282c465805d128e0fac08c801d0a46277c45189b1069a020c099837511d10206044805d1196251c1f58119003a00b410581e1140208844948a0b0616020431e41e5806210bc24082c88103148c15480870102099c66382910d5605ea040c8a50101021e0768086805b022402e8947005a169205acba10dc202d2016c08903c22ad40f0808915b60784016801d0112232c02e83eb141604642be8523148a017c04880f701f61abc35386e1103e0ef4132822905c905661358362816b15f42918a450142207c02f8ba101ee0ef436e86df0462236a050c429070d02462be8677143a132c576402d805a07843148089141500b602e8089003a0fac46581e1005a23a431e8083823215fc29180f715662fd40f28bd5114a2f8c3ac814f023e0d740318067103e02441728229077d00b601681e101122b6a040c93b014205640a7402d8112017431e80891196007402e894707d6046429181e1069a280405a8277138e283c45289df114626c404180811542282c494813306160dd460183e507c60aa449d809d067e019c25b8b2b103e00b40a74081811201744a381e1069a280405a8277138e283c36588a31362212452b87030cfa020460181f905e704cc50540818112232c00e83eb0232148c0f08a0f114a0f941f1893b013a0cfc033814d029e0d7c1ae80fb12d2207c04085db0809020e1a68089140202d40f08277138e283c365805d128e232c1f58119003a148c45289df114626c41ab8aa10dde282c494854d026617241ba8c0301060bcc1548267101a24ec2f5833f0816207c1c3c0fb09f10d5e04481e1069a280405a8277138e283c365805d128e228c4d8884914ae1c0c33e82f3180607e450382a704d235ba179c05d0112232c507881903c228044e383870672058c503808115ee094c04140b583c20d5c04488cb0796258c1e48c03078e01741f58119003a148c452839505e60e5405a8363047e27921cac265045a02d21abc3c703c20f2460180890796258c19c88cb02c6017450783eb0232007429188a501020aa404182f384ce24ec19f8357103d0786044805d1119075e01b8402803b022400e89ee839b0c8c60141918e2a36020b3c6ff0bf104ce3088a068113022431081668147109427840898266022405183eb023203240b3880302e315f431581cd0d8d04ce0b38627026627fa0a9c1d70fa104ce02e80890146054c0b386270c2a28141f58627019204cc1f581190c4e09dc44f89ad13b61b2c2d384d1069a1afc3158495138a07841798c0303f22b3c59f8c430ca615341ba88e70ade079407b8be30a7613e40b8803103210dd636581f9167e1534567865318862a8419185c90fde1f443ba8375101a33541ca8215044e2fa40ab8b530edd0e56406878f164a17ac066891c86eb1eac40c8a5707122bdc6438c8a83f30c8c2e48849109e1eac40c8a57062220441c48af7190e132466a81f90da90bce1f5811903c21254663893b067e0bcc55089270552005c1abc06301f6053a179c4310b921b2c424884f1032295c4088af70bf2321c58f82530cfe16842cf8091013e2ec4207834683c30f1c1e487fd12f60ce41b38759023e0782168c0fb17d9059e02e808902ce028a0feca6b12c1054e1f581530231073635586a70ced059e1f5887b04fd054e0b383eb0ece09fa051c08902a601440e6895906e2028a0e6c3eb0ece04620a9c05d00a224f2064c52f0231022602e87a106f622ba02fc36f0afa2bb442c8a1c80bb01441f5805d011227bc07e81190a46017c0a98a0e80bf0174028808913de0fac02f89630232148c1e580fd114a0324485835707d6046429180fd114a242c64e84f30a9a1b2c500817b029e1bbc0dc85b71092215452b87bd0e060fcc33e82ed14161a5c308848b0c96172437940c981120fac02f8aca8113017404480c907d604640e68909146614a407e82d082f701b40318c98819309dc02e83eb01920174044817b039b14a407e81858c321d5c31286ad0d56313a0bdc27700be05ea044c05100be028c1ba895880bb017402fc05107d6017c04481cd13de242c0c2852300b50736028808900be0fac0518529030a0e9a051c1d31201022602f87a11195017e028805f0112028c4f78a0f01fa0fac08c852302a715f41b788591416035e57686fa8147022413b83eb074d0226028805f1182232c4668c2d11860ee445481cd076e1d74581405f84ee01441f581fd072a) (ReplayFast.packedGroup 6 0x22d41e08627076a24c447a86bf0662040407880590c1a2d7c46c87ff1322094c10381c703ea17242188af70d76208c40d88210d921c9c3d987610f961f6409a843f1a061104591810d021e10542078cb306ce1cd434083c70726259c14e83890ed21a8c32784ff0b521c4a0c0c99307c6263c0c081850c4e24c462b8185126214bc43d8423131506061f1898f019a264c45a83a713160f041da89310d7e18341988b5f030226421d3c3a713250e8e1d188b485f7264c6a989930c4e0bec4988185132600241f783ec85f7264c17d898d0c4a26141f8898b01f60e9a1f8c2fb131a264c1f884239326189c47a821b06fe22d43068ce9132110161a287950fce07ca1f9ca9306890fc629783c087df183404442fb93260bec4c5810301f60f0449842fb85f6169c2c8893085f713442d38993030a0bec1f6c18507cf0ed445a43cd878e33fa1dac94d06f232f447a416382c630bc5508bf882c716640c288b50a3a1afc1988849109e214c1288a57102220243b88c4b078e23641b38a59076a04344c889150a02058c34f8be111e90e9e31383a6830b0f344c580fd0a5204640c2899287cb00ac42f43cd87c6046429783cd0d8d0f8e30c8992879b1ab44c783cd04160d2c06689930d7e253435e89910c4e189447a8985079f096423e43cd8d7a26442978ce9130a0f2e312899287931664282419d87aa0e2c0ce8704878b19542fd43c18d36316a1dfc6af0d621b743f9858d0ce613dc1df85f481130cc435f808916bd0efe4c98349077e1a6c47a43bf9262315462c887b13290ef61e9838905a61c0a1dcc6550da21bc442a87610f12269c514829505de0afa1d3c8f5116a1d5c35f83a386f225321d0c45708c619ea1cfc04515e90e561238233080d0e1e0d3812486fb03f4291814e86ef07ac691811886eb1fd44118c2086af33743e1434f8caa0cfe1108b728607089460342fb94d6189429a42f18a8e1262172c2550e910b3e06d8c3885930dfc48142a586420c8c4a54089811209ca121c221042e27cc3108902846311f44e2420d841a09544d541cf8922073a0f2c1f3112203020e8c363067609ca0e7c48f185101fe1bb807f12c5071619285ea835b0cb4434417182e20c942f5896f0bcd05c62aa8bb282cf0034002882482671a842f6405d8a26294200ec079003a0e044858ab500b902e628784c118f5022635f833116be025c1738b5d0bbd01e602e862b00ba00741c086251211017602e802d003a0e0402fcadb12150176016801d02ce022401689c7003a228c4d8805f0dd201744fc81d10e560e8c1db83b9180624a44748b6310c6218450587bd0fb2202403c83f305e204cc2cc851508622a2c282867f02220d3a02ec05f011200b400e812907d601740b880b9035a15f44528331038a32741a584f7047610bc3368b1b095a0a1c1b28cad060633e41f341c586620edc08180f10692207c20e82650d521a9c1048a1d0c8a1a4415a8b6d052105c6016805113dd02260168088817300b4505405d8746017a016c02d003a04a41be87e0805b0174310805d0c4e007402f805d005a05c411880b902520fac4ff89f70b3207441d18c030dae2d8c50c807f10b6153435f841d092a203c0488c9d17a213dc105840b0c2a28142e485ea82e318840b8402d805a0172051c6b10dba1b7c051405d8172017c00e81c51806090c02e838111f5017602e823103ca0e0447e886b11ee240c0e8859916c6218c43087bd0fb220241db85b108d623b425183f305e21834483843115162c8c282867f16fd017602e8c2d00fd07161d182428173017c05c801c82e314840b841c192062424290857d143a19dc336865f13a902e6094837d0d9a1f8204dc10301e2207a02fc09b00be2b6c16440b58cb219443eb409b80be00740d6805f141e026c60183c9059200744e380b913f2147445281290a72305c1be897111d2251c4f78331020202d205cc05f141e28041f5801d02520b9460183c9059201444f7837712c60df44a382a512521954550884f10220cc41e0857f0202229464e84f708160d2c10585ed0d4208ec217846704ee136405c88550f12212452b87ab13be228c4d882cf038a07040e783f1163e0afc2cf875a859f017c1648a0105ca300c02889ef003a0df44a3837712c60cc450783c90d9622944d8812907d60a9449483c10caa2a842bf8101109221544278c9d0696295c3de881109ee082c11d8b1f0e060fcc205842f0bda2dcc2cf84670b960b3a152ca9b066208d41a5810301e2207c57c82650d520a44104806f054a02341f38b5d15190b9602f809b003a06b61bb896281370b2402f8a01003a017c04d816786fa251a0a9c2210101026e04d8339069a09dc02f8a0f0d96271c4ef89b1003a04a4219839f125219545508849109e206452b8811163e1c0c2cf867d02a6281c153826916be06b20a9c5c9190e2bdc5b9867f0bce084c20781528137017c50789c706720f1c0b18a070b92007428a8431073e24a455088491032059c04d42c980be0226044890a85531c943ee84a68463145428989be83f30de44ad405f80be18840fc407f87d60ddc03f41f980be007430c81e58702242202fc01d06fa017c0448a8e80bf017c04489050c4e27fa077c8891905020e2d888070881017e02f8089003a0fac65e837711e1017e044805f11f601d631389c480bf))))) (q (q (q (ReplayFast.packedGroup 6 0xcc4008811f16960d9a1adc35b13ea0e8c61689ea87471afc36383a3003a23941d589908747142400e8991072e0eb41d4897914122494368856b074628121adc35b13d60c341d68d84874718644fe862519ea270a1adc35b075a0c321adc48b14121afc483801d13220e5c1d583a912f22394492835b072728cc463435b838e159436889d71352226c50286250c32270c4fe865504320a94378869f0b9a172c424884f0772204406785ef196616540ad8764861b00744c842e58cba19a400542ab901e28d456f429d806a265213fc3231719070614e87090d3e2ada04cc6d707162b240aa8157117100e604c827f022e00e430c89e88073240401c893d0c1a27ac1558ae113ce0eb44f887710382216a155c60d13d618944de86bf12b22ffc40d81c1901e07020e8cc5d18bd07061d483ad123e28dc4f840399202189401c80ad86e2256201cc6bf137a07043068ae114d627ac4f385090862166405683b113d619fc4f385990b9226f4480821b111e26744e5891f00720e741d9897311be1b5c19182ab01be03440e886fb0dbe1b7441e846705ca06b414b82550e8e1ec2172ca1f17d2154c0ad876d0a81074621885c90436223c4e5864b0cbe19b417d883d04aa09f429d8cb316dd02b62e4829d0dae0e744b940398bc20d04125891f13ce16644de89eb0862240444789cb0cfa19fc0e8808b03d20c641fc8b49073a1be41d986f7085625cc34b88df0b1202cc056853b055603340688145007204341ad811f108a0f240fa8cb3181d0aae19184310b92086c1a281850f1e0a5c17241d18556074418286f90d2d0746538812107c207441b342ab88f612ea0e0c9f10382247c113876713cd089e6348770838327c418781c1075e0d0446f837d13ce14bc0f68ad707f22d3c25b899a83830c3c59983f9075e0f7c1f0858b14e214bc25b8cec822f14a4519887b0c1a1aac35386190c4a089c1a980cd01f603b407e811711e2257c46a892d101625740fa85c903822594365837d12b607b45f5842f09e215344dd82a505562442152c39317c10706306895f12ba17244a9843112aa21dc4ec83b10cee256c4888b5b0a22166431a839d054a061208bc60d022e341c483411794661aac294860d0d4e1864312822710f60d4c1e084f101da03ec06686ad0d5232fc2e481c10ff624dc477843117fe206c410880f0fb2045c1e5894903da26ec5f0890f05570c34187866100e20fe454a839919e20fa208bc1f5127221cc2be83b10b0615dc49f890f002a144410c863507922c8c08b8cb30bd507062e4832105560f2c1d885830aee0dc443588fd03822e3c3ed88fb11da10c428885990c6a07d40c242ab8a9a27642bd85711a1e1b2c19085c906e221ac47e88f7171e1f6c47d863503ea0e8c12982ab07e6103c20a8be907c90aae10582ab13a10f963658a4887c7203c3b58cd5074d0f0607d842f09de2a8c23c8ad707820f2c50188e306fa27ca1e5cd1107c60f2c1b888ce87c724fc49b88ef17fe29543b843cb86e20df448143c193ea28241be88e486a7326427a800707c909fe4f6827f0c260d4a1dbca370727195454c437d8ee2267c42d435386a62514484852903fb0dc40fe435384fe24241be8353140a0eb4506877110b6203c51b861f13fd0df61d4892686a714a44fb8757185a07b43558d1d128a03f41be844909e909fe2948a3310f61aac35e862f12c22424450827f09ea17cc5de8d1e84ff03f468f422781ee078c69041d381fa052204cc27f03a614a430a82770c5628cc43d86a90d5a1aac60e86270c42122c04c8c991142258450689c5135a276c44f89ff086217244a280cd01ee03b4365832111ce005c0fa839307460d4c113882310361e5c407876b068a335410583a7041219fc32682930ed1089e19086cb0b9210c413b85f90cfe0edc26484c719660fcc1108225044e0e9c5f488110ada2c821dbc5c908621b2c2bc876b0a221fb438f850703da164c2df854d14910e9e26484c717d232cc1a343a3864217242188af714d2206c410881d022e203c3b587cb10ba335427d84c709fa1c3c384872d0cfe32cc696439384a6098c1468a691a46309217dcaf7145e2dca13fc27f03a50a765cb870884ff18543158529146621ec31386ad0d561a9c60e8621091625844e289db113e02644ec8c9913fe19dc2e48431128a27dc06680ed0b0615dc19085110b32005c5cf81f50c6a06141d88926830b08841f98345081e10543c78be91975058e19b80f102c1040635c84bf163a0da2055c6d1062100d64c98627079623d401a80ab14d609fa055c18514d60e8a01ac9850156061445a89930c32263c36285091a8a264447a810108620de44a68bd116b204340b18521006a262a0b1cd45130a1b1405588f51322061445a8379129a04045e88b59132618644c7898d02c6166452c4163931a23d40c288b5130a0de44a68619131e06c40928a2b076e058c4cb41818b3605542828a4d0e8502ae4c98619131e35144c888f512620f04218821b0a1221fc4c389810a5214bc4c5898d098210446c48ae314ce13fc3e280aa823317246548b7a8203264c5cd80cd132610dc0c08619131e0464080898b0c4e183447a89910b9214d420881851262086c103cb6b03e504660c086c70d7e04641f34101932618644c78181131a144417d80cd10fe261c4c084e90a52) (q (ReplayFast.packedGroup 6 0x26fc21885c9041617a417d880d04a213f44ad86bf0c4e113443d8a6b021a279c2848b2889fb27dc021825903c113ee35f811f089907e664781f913ce00744c6897d17fa0144365805107560ea447089210ad60eda274c56b19e907e64be84fb17fa14944df8c8d13e6142409481f900b213a435f83310862172402883970752045449086d10caa086451b83b705f62dbc406854d04a6102c128810116be13da27dc9f714d6189c0fc890280a30144274c01d131901464fd8051075a24fa1c8c3310721014602889f887270bb41fc40958dba02541c9864889c306b404c446b8d561ae424581e907be11aa267c36d054e0cec35d44a788e60fe2202c12106c5014625389e700a2129c4fd89e7191a26344f9839d022a0c8c44289bf07620ecc49088e10442038c20244a999e60d12253c4a70d7e256c38f83711205129e51988c306fe25f21a8cbc301ca0c920e0c4d1021a0d4428485290a4a148446489c513ee0444089810f12c21b1431081bd13fe129c47385c9033625ec21889db113e26b42cc84af0382094440c8b2302da17f42fc86a304a619fc1b1836908e60cc404f89450e422ec406c8303081e0fca0e0c431095e1b5c0e389db113e26b43c787c31002015439084a90cfe07041e383670bbe0c7c4a280d906060d12257c6d707a61a0c0e044a9895216b424f8bb1098e2c8c0ad87630fd912a62a985631761015602a8b10894f27fc1d983ab141a0ebc4a28927164e088417d8b7304a620341b18a5710750d4636386bf12c2044c1a883ec894b094440c8bb6894331bc1f6ca0b00722322002c00507d90dde0028376872b00141ca41d7800a075a077c00501dd12560028c9c891700146914447800a111a241c00513990dae002836a886b001421a4475800a2ef2201c00508051026002840888c300142304407800a101a22ac00508a911ce002899a88d700144c442ff800a0bfa22fc0050f990f7600283dc813b001404e41958b3a06542d7445d8ad6038c22e83450f2a1e443f3884f1601117634e86a315f90ce63638339060d10a62fb8428874717dc1d1444d8bee2d62044c5f701110c36573830c85f30be4186430986120c32223cd2506190bde17b830c85c717dc171443b98c60c3221ac70b061910ae2fb84a4884717dc41c426f84de0c32136c26d06190f3e345830c873f180c18643938d0e0c321b6c5db061909a6134830c867317dc31743078d7a0c3216ec61706190aee309830c84eb183c18642738bee09ca0b3c5f704e90426302830c812b176418640938ba60c32045c5f70d1901262fb862c808f184418640458c0e0c32021c60d0619003e2fb8630801b17dc361400591422294023834d012a024c0458043001a0124436800514e2003c43a837910ce14a407e885e801f01244368371008d001645280050c1a2272002c8a50c4a221c0028423009221b41e78046800b0334024886d001e011c084801d11020124436800d114a003c0028043008a2a541cf882f0a1210c41b08d89084504261bc81668093189c452404790f20e4c452804705ba21d443c800f10f6059c450862706fe21b2023c2dd10ea003c023816706fe229443686271141011e43c8045008e042419c800f001a00144198363078e1b5c0248043114a29ac54a8531105e221c2cc8abb0686157c1d987f68213003c00680050855012619c88a7003a220416e88750da221e402480470086003c0028045001a0db435b86b906c60f1c4528109057620cc260819f112a2a5453581670a1214ac06e8887060e1c0c33e8605061a097c45084238c322262183c85b144627841bf88990c4221b215dc879008a011c1b183c706720c8c36880431106222c0078005001a30b4417837d157616643fb886310b6218455387b3146a1f640b3838b0dda1bbc289853d08ea2eac2a6850509e614944438431113a18344504109910221e4022804706c60f1c19c887506461b4404a80930116010c0078005001a03340848a71185a20bc55d842310c6216c0b387970f6628d459283890dda0dfc10582bb10da0c1c1484109819a010c0028045001a13445618109152a2252211c00f000a00340cf837d168a1fda1b6cc9710f10b7643c800505ba325a19cc879012a024c0458047001e0014022800d10fa0ce4211836d07b210ae00e87fe884721e41c9c6bf11490c361868943140e108c1c989f50ece257c2458371120d10a6175868c8847231c186894306fe281c22e8906883f13ac277814e87e3157454e4023883e0084011834487db348c09f8a8687d30c0c3e843e5842e2a921c9ca0507da25e418689430726239419183e50916241c10d837106fe0fa44af88c7140e270c35f8a3313d6038c5528ae887df291c5924393940e00744c88393076628221c9c39313d60fb44bc86d10916241c1f289d71352226c1f48c888727122c483830d12860dc41bf839312bd0fb618689430916241c00e8991073a2824365837112be0fa41f2830d1286122c48389d71352226c4e18b3513d60dfc5038393854e0e4a1f4c625140d0f9e019814487cb27f430c8a0686b70c8c1c6430d86b60c321e0c33714b50d6e50283c1118e0e5c4bc83ad14121b441d48925075623941ad895f140e186431289fd13860f4401c83cb8ad6143467a43c1940e0d6c4af83790c4e241a1dcc3c7044d0d6e1ad8a068747) (ReplayFast.packedGroup 6 0x1c82124c13115e5081662089ee80bf0d143ca87e70709003e02f83ad128e345c007820483b312642a8400f80160eb44a386e118060c8c051820b076623a44f780e3068a1e543f3878f04a21b7436f805f04ee0ec41a886f7049207644e38385018207b42c98551095a003a0ecc2f103b20f7c16f83f9070a07b2178c6a70d6632b41b282f108e60fdc1c284ab0aa109261d6894700be08061bf88ca83b30804139419988620d820b4c4ad0a79028e005837b014618640cc890902d2028c35786f50c3217d43708c03003a1a9c0ec89930766239a0ecc40b0646038c0ec86c704921fa43cb834518b20dfc10b8c9e849314240718a7e83b30c8c36380e3019207641d883e5124d07662848b130921028e0cc86e1180605a41918341003a002c36f86dd0d5e27bc5da8671132a242c2fa840b084211e423f842703b20f444b1820507620ecc49488e9042e038c1a287950fce09244658385014509260718bd283b319c435786df176a17d421089c70816119c0b4800b0332242c4f786e118061b24098801d132a228c4d8832307660ec4474892901c6085c1a2878f0f261eac1c58389035a056c0ab829b143e01ec0298718833318743108a0a832304c419187970f660d141c58389035a087c0ad815712a105a60b483ad048505a659e8946814707b405184230215028e35986af0146048408f82f108061544299814f02d201c4104808f056905a6136835d001e117c1fc40a38d4e1acc1b3814907c20bc42998550805b00f40cc81908027025c18e400b8dbe1b74357842507d21b7436f84250d62002c009858309ee00b4051823301e21152051c249128e00740518994805b05a421b8249005a18640ec80a3002b0eb44a240138dba1b7c212800b0492004c00a801d0ffe028c1d689a280171b7c36e86b10066002c2c184f684931b7436f84250d5e09241f4c6f50be9092630e86210dba08fc1168287047a0fa43df824887d31b743df86dd0dbe109435884f70d4e1acc465881f018a0da466142498dba1b7c21286b109ee03b400b40a387d210241a0824912161b7436f84250d62232c68b87bf014613dc09d830d010d10261bf890a87d30d0430c8621039209241bf890882d305a430c861f13890dee4f7861913d9092635382490c3228cc46442498dba1b7c21286af06f6199c2fa88cb0dba1b7c21286a70d621acc1d886f7014613dc09d8033049208041b483bf92c60dc4485437b9196003c35885270dee284a1a8c01508c90b2600e8914826304c44ef41cf83be0272098c37b13720b244e5850d0592272c0e789e30d9604c2164c9df07d2124c20489b905922a2c18342c98ae222f41f48409137214444ef83bf11fa0d4416445719466277a2adc0fd0a520d4c0d28bd088130dec4ef43e987d2277c24789db081224e4535862711fa18942b88a3301fa156a2b8c95506f222f22b7c1ed0291156e35583528aaf12b428f8540839f155c0e78939003a0eb44c345578592277a226ca7303da14f20c2c44d030906060df8180877b1b5c1de419d8dae067201fc03f0da9015628e8054807304a401c4377811e0dda299c5a70a6507c62d381f08a73169c29c44bb8b4e12ea25cc5a70971154e2d385a280a3170c02845518b8201422a3c5bf00a115062dd80508a7b171402841eb83d601420f7c1ef00a107760ee805083bf077c02845358aea0142297c57300a114b62b880508a5716d402841ed83da0142291c5b700a114862dc8050896f12dc02844b5896a0142259c4b300a112b625680508a3f15ec02845198b020142283c57f00a114062d9805089fb148c02844fb8afa0142248c52f00a1123e290805083cf079c028448d8a3e0142226c40913bd110e29580508813073c164c04313b5073e4ef81cf12aa0dc420441cf88860fa44e985c913be1afc16488210fb21b1c43d8509039e272a221c9df117a0dfc204c3bf11f90fa61f489de87df0e6460143e98c32276a1dfc62713b50dee31289da86a31244247848d00b211043e18251103213fc34f82c9891e124c2fc4243803a0a720ecc6df0dba10941df410587d2196a07cc01100120412028c1d91206014415b89f901f224fc1b8837f06f6256c461898d13ee18644f9887b0c4a086c4f389bf17ae0e64071897507de07ca09ec48b04ce04f4543405180a224fc07c89f883c30a9c66640ab866a08ac1a5405b865202aa028c9f9059207844ad892113ee090c43d89e700a218644f986550c4a26fc286845d11c2130420889cf11261b2c02d839b12ea0c8c19981bd1206301467a880d102e20542aa856704fe1e5c3f3835119f90cce2e48ce716e50b264fb88c313f2189c16443178bae10220f0c9f713f20dc40f04299824207420fcc411106903e65fe897d03f203e2120c15b02fd07e60fc88c300a227dc31289bf062e279c286824112b618644f986cb05310c5e19a8009146603f429486ab069608cc64c424193ee18944df8051112626844e782410c3227ca120c50d04b210c42e48bff1b121e1423e84111036194c0e18a23101e1f4c0b840f983f2230c02882410a9e20bc07c831717a20c7c356833312b6045436889f70c4a010c30c8627146626fc4f9890313ce13042218bfe848332344f981f9118601444fb8043089a1954490823507520904481898d105e13ec611444d83f2230c4fb80430c4a))) (q (q (ReplayFast.packedGroup 6 0xc8c19f8cd5068a195c32781c307ca1c6c0d7c29703fd06364858005026103a600880970d5609c406581af06c5019e0f58067016e053c074818d0a7904de25a8136834b056c0aa842083171a8434c838a82d712dc05b413d896e14f209bc4b7009103d61f0840481d32d4429e40d7881e195c46b40758db6131c652401783da13f40a74005802e18ac002807480db2c9413f878e802f2c5c002c06d0416169c1a6827701ae043408f80e90a12005c4d888a309b210c44a38abd1402172407a89ef09fa001440f81f5045224a42cc83c90f761fb43f8880f0f921f542f4834f19aa11b42fc864f141e1a0c21383b3073a00fc6778c03064e03440ab873a800b005c03682371252006407485a70416035c0868509023e2af450080f513de13f413b84d9128e10c445189b1000a048424183c90fea1fb43d9880f069e283c1d9839d07f233bc60183c708e60c8c04f847e802f035c08f806d0c4e04dc11f822d002d04de06b80e90c4e169c2948509021a01b410589ff13da03d62188b29194628b2074c0d7086e01b410585a701ea03a42358137027a188431381a513fe33a44f6413d81ea03a406b813708d6078c0f6811f00da169c13b84d911d2251c21884370b3205944f78a0b0c3a069207ac28f00d903a6074847306b103a6036814f0066035c08f84370b4e062c118813d031608c4036814f0066033410585a70c420a1c686828301ee03d41d980e9045216640b5428381ae0484241806d0066047c21b8285046a08ac22a8282850b01b401980d7023e21ec0854283897202145954231829e189c2d3806d0066033406b811f021a082c1a682771362228c28884d9103e10c44a381f5045208b42cc83c9125228043f687f10b921eec40787d50bd233542fc86370d060614193803e8317053c06b81210906047c1ac835d06be062c31384b712d214f40c78b50831701b401980d7023e10dc2d386c7027905ae2d781e513d904f640f822d0091035e543848b0462053403680d7027a0d8c1418268827b04f406b8a0b08e60c4c0368a87091608c40a280330a422cac163818b0601035e09e806d150e122c1188145086e14cc276808701ee03b45058229045a2a5c546892914021a9c1e383e107b2089c2a9816b141e125c06b413d8a1208c4294813d092108c6036828500ce11cc1b1413d950e122c0a2862713da1afc54b85a700da00cc07488e70abe0334218859911f103a6074801680db04f42d98289028a03340a685a504a6169c118806d09220b8450589c70c3a11f45004301810a121c2cb42e1851204f42d9814d046212442d6428b938a27b423e89fe8513169409e80670512129a036c06d14e60532118ca770b661694129813d0b4e0c042da828b078e11cc03382e1029a03342998627007208c44ff428b8b66169409e828b0e9a0fe41b38b2f05121afc2998c108b6b16cc2d2813d0c4214cc146814c86030c042d245b38b4a099c2d945a58b4a120c1fa8404860321ec09e826704ca021c1808063028a16ce090835d0e9a0272180c13d1416207c08f831505c2129a09ec30102790d661fc8c1109050a2e2d9828b052204f41ac83f886d7021c4f7428b8d5a0a2c1b545b380c616cc3138a908b670cf419d8c708b632a4421a45af9282280c4bb8923164e20da2d6c4fd13dd169e0de82f28b4b0a4409e8067094d11b6238846d087907760f581dd0139101e26684068b472abc37d459d8b9227fa2cdc48d096614f22cbc457095a15440da84988b1712b421741d58b1607542d743018602122a2c5c58b0b5d16560058ba08b231b2c36b8997072e25fa2c6c29b052a10822c5c0a70b5509a60f683f883c309a40f0442d895a10b22c4c48b029d03be003801101e203bc27b848d085d160634b80470cfa10c460c8b728343068416b82a88aff13ec37d42e985d227b2270c3e102460d8a174c2e9068213822bec07117e115ee3d5847e8ae7055c0ad846689c315cc4f742ff85fe1a5a1bbc1df03de0272174c01d1315003e0078ba0815b010c2b98627120202b4270862700720f1c35f82e908be0c14090836706c60cec13942e98ae6138431389010c3227a410d86bf0c4a26f401c83c707f206e40f683770916078c628859911be304c4f88a6b027e0d9c1b186b304a60ba417d864b0d2e1bec5a484ba89c315cc27088c08a4312dc29084a68ae724f402186270c3224044f485c90ae625cc36b83a9075a247c5cc89f08ae70e5c49e44e18c4e0dfc4804493905a1a1214cc08d05310dee07e81a5029e334c58741fb819e05fa051c331054e1aea03cc4c10a1a137a005c00f0c42003c03c8035075a002c051837a80bf038c02f40a3801e2cf42708493001e072430c86e1022a028c10586a7076615cc0fd457586e222c22b9c32306fe271447380e3068a1e3c36382511192066424845718c32249a270c00f095701e401a44938c3e003e0078131803a2652082c131020911fe09884e0874f04c41d343e382620f8a04cc131013105c60988170816b04c405a44678262287a154c1310551071609881c4803704c400d432582620c920eac13103a911960988c6488a304c4659442782622fa2212c1310c71108e0988734884304c453243fb82620fea204c13108a1100e098870c87d304c43af43e582621f5a1a8c1310e390c76098873885e304c43e842df8262) (ReplayFast.packedGroup 6 0x2342077c0c7125204ac48f88ad01fe23b407786bf0d8e14c4284891b0862249c1b086191b12248a063c929115a124409a88ad1252007c4938043003a031c48a401f8256247c49588ad01fe23b44948927003e142424885310aba246c260861912461ad426e87df0fca20643e4804308622bdc533827b16a9007e494801f026b29ac488401f924e24a4495812b123e22b407f88ed0086096448b886f0c4a246c30c850d0862248c6c4847d0f0a33a40608b29003e02ec329864d041e167c233412b915a03fc476892910f6244449386250c3228cc355855b06e2243a063c39d018e244a092c5770dbe132c33b410589f619da07fc92901f3189c49340ef8086249a063c62512360f4400e89150072143426086d7065215e4057c6191245029e27e856e80d71ebc3d588111092179c23786f080c319fc14d863f0f662b22013c90b004e0a1c098890b004e0184132818d11960eb450786cb046227bc28784c1075603ba030c90b031a08a411f8131004e232c505861d128e094c45189b11402018450783b307620e7447489291806036411086d7164a1e3c4d5806b059901ee03d80f880d703641108b250f2628943ca87230f1e1eac19185c9067e0094025864f08e215cc1c6838b057a0f1c5be817c80c317241338629138e01ac083815300c101ae12988a313620ddc1fc83c708e60f6404f8c0300d623a406c83230d96172457b882310361e5c3d9876b164a0e2c56484c709920854181815508ca113c1f1406b875e24a432a822105f5018609a8928809328042e48411009500de05381cf07f1009e4858229047e04c40308947004e27bc0c68205009201ac465894707b2300c1918ab5138e146c505861d006d01ae465850f098201ac1cc8c030762283c1d78afb11d101ae1b284c11196143c0638947114626c449480af07f201ac0dc854d1a020ecc1ce87df0fd223a4601827f0f2e1d842e885cf164a060c0bf821f01f301f42b940ef972a23a2057ca0f0d960d8c0868947119631341fc8929141e232c0f388e9050a04aa035c6a70d560d8c1fc81a70df6282c007806b15da154c2a5404980c2009c4a3818d040a27bc4858131047e08a455a89c7009211cc0774037938e28042e48411009624a41d88a0f006e15ac09a404b84420fca024ca91063e02bc5ab8a0104162e2a01bc6d1138e228c4d88a010b92332c20885e517ba0fcc26184c50c9a194c082402780c2242c098823f045206344658027141e012c01b804901df0cf4037c0ff06c501261b183650d561a9c1fc81a7070e2d74003804900de0a4407784fb0afe324424082c481df069c1d981f080930d943558363018a012414884490895012600880070c460ec412740379196012c4a38ab5141e029c046809f06c6134446588a31362271c56d8a010b9203bc666836518060c7c5488bf316ae00dc494820b045a15341fc87bf093606e431a80d9068a0fcc0248795081e0f4c1ea872304821082077c6ab0a722d740928007193102be19e8a91157a2d5a053c1ef07f1012e5078947114626c41e3847307b2027c6018a0b0c520ecc4e388e9076224a4108804981b20c8c2e48221068a00942bd878e804f01844a3890b026208fc114818d1196228c0778929004e0f1c1f0847307be0f6404f8c03015e012c0f783af11d203e42a880d90a7a164c284848d0932271c2318431014e022c0878111095e0b7c56d88a31362280402485c906061a5c5208b2481f302cc53c8136809724a40258565026902be1ec8929078e1534025854d0d960f646018473078e147c29688db153a212452b8703141619f425b8b368097300c54e88571091009e0778929128e232c1b1810d015e0d9435c8a91046e0a440258027005608b427a8509046a03e409ac3af11d103e606c8282815f251c07789290732300c191836311961aac1d788e901b2041c07c80af046a13d42058135037508d629583f8826b13ac015844915b63262057c36301f2251c46588e901b20e646018323026a123427b840b01fe001c05781bb8522082c11c8aa9140103fe1c383f881f303e4062881f046e03fa09ac889155613ca053c10701b20c8c21885050fea1fc43cb87270f920d141058291009612bc220843f026a029c23481bb0551041e2898c6a81df03bc09540af80de02bc1fc40ef928e17240a9406b86c60fe41c381ef000e004412782910c5201ba030c90b026208fc114806b041608d411e84d9045624a4500810713de026c1cb83ad1806283c36b8655141603bc03086f081df28041d68a0f075623a4266854d0aca13cc27b80ef091a14842408581138d041e485813100d608f4500823512520634465850f09820eac47480db020d0a162878c7e820f0e5c1d68c03141e15ac36b8c7c80d704c4198890b047e08a40c68291050a0d2c11889ef075a283c46589990c02009c08384e1018a2a1c1b1850f09820b3c04e83c70fbe01ac05780b304a2295c4e3853702da1dc42c98050850b04c4198890b031a004420e86a904120ea41cb8285056a025c0928a86850b0024008823f121604c414886450c8e0a14546847301661a5c5054285847e242c148818d024a023455a806e8507071c3aa8c2e84e3146c274423f92162a0c098423181362f42116ca91107e00cc07f422985e6242a0f5caf710421f6440d880f10461e5c21885c90442)) (q (ReplayFast.packedGroup 6 0x18ac12989c50c4214544ff810701de123c0de86a90d5a1aac0b1857904b617240b08a11012208241d48293003e0e2432a802500c201ac213428987a21e643ce879b0f5a1f5442e81110ee20a4c077848f0c5606f435486ad0d56058c31089c502c228444ff8af7157e0242143c34d141a0eb4637427b875631b4112c8c9000a25841cd8c03044a0f441f642258736300c1d98a0d075625141d7801f119200144b083210c5608944e24279833e1242112c6d10c4227fc59381bd044210442e483330096135426b8cf4842b1244028854708f612f20ccc9930332258413c8a0b070a1f7c12885991a2a18ac0de80c11389081610285e314f906664c98279141608944ff82150c3e1f7c4e2825103320722112c993000a242410d85e104f2282c07182250fd21e5c5928c030732007c1ce850b141a2c9c22e4279941612445358a0b12c209e44ff86211a2909e64b0849103da038c13c8d150c56271420881f303ca143421887e50b261f24693805084f30c1c36342258d7e2ba457889c4842b282c13c88c9070a124413d42058fc6213c3ef8215044a1b441918a7d062219343298204850700744c9827913fe1fa43cb80d9073a300c5928221045909ee53586211a2a258213cca0b06fe18844844191941612ac11089ad113e193c32a8657141a0e7460183230766239c13c879703222c941e880e301b225840dd887b119109e650584ab0caa28341ce8c030dae0c8c1a08279060e1afc2e489610ede13041e884a084f3282c2558655141a0e746018323044209e448486c70a1209ec4e28283037614a41bf88c88507205c3f480e3135d09ee221852500be27b213cc8170fea06f4363862b0a12271451681bb091e16640e08b3a84c7177413182af0411053610a822512d503160a680c5029d04661d4801e80ef232c41888cb003a22d446483b1003e07e403b86c70c3223142e48625117614244558865116e0e742188599076622cc45483ad0dae22bc1918267098e07ac12a80d704f2193c33f811884f309e421340d7893e035a13cc00101be0612133c78b09fd089e194831083f3232400e88b51196189445d83ad115e0e7445983230dae0ecc4548043044e142424788c1186218640fc88c4844f189c53585751155083e31388aa80970c8c02541ff8cd6007a0c9c4b3032507ee0d1854300a107761e88226834712cc226419383ba0142096c0f9128d044619483d1159103e64a28043128a189c47780f9115e04440c9893d091e29ac0964193928a189c4778b3d1282068c10c81928347068c59e8941082203e4457851b128a189c47780590b922dda0c9c945003a24c400f80f9115e068c28d862711de2cf44a0819301b60e6449783790dae24b435f825e83270074337893082bf0d5c5aa411181f222bc0d1851d128a189c4778059167a25042e4801d126224cc439859906f210c449686bf02be05b459183c90d461324086811104ce066c57b892f1046208425787cb00aa10fc1a8831d082a103c1f2870f053e083c0ff415f81f2068c4a2801d126222bc31388ef06f224b435f84310a3a016459e89410b9224cc43987f50fda1fc43b0880f0f921f5402a843f15ee17e420a840f04a6095416b867f1a1a24bc13c830f08be1a4400f8193195a28dc18e84210d6625240d3870f0df6234c0af854d038e07ea13cc1a301f222bc4a2862711de2cf44a087f10faa2bdc21885c90bf219f402c851d0f92110424e87ed101e1a5c325827916e508e60dc83f9078e2aea07cc9450c4e23bc59e8941034608e407c85290a120c6c49e4267821a24cc129825504ae0da41b1833d067611cc3fd809f0032108a132c0db03e5093e42585aa84831054211423f861e007a11ec583163108e624880f8843b0e6400f40f994d603e20edc08d03b606cc0e840f9925a2514021801d1262189c47780f9129208741e8823681f3250400e893103462ffc40d880f146e03e400f83d107dd08764a081a3003a24c43638307128a189c1d8803911de007c10c8ce881f31b1c18386cb128a17240d1893310e6189c01c88ef082214342608ce917fe15e410e881b065603e211bc39d180503e6511880f01f108c636585170aba08641e2422d8762007a10fc43102da1414263811108410846327865707d1081626284c308cd07c616c82d483231b5c3d9819101be07be36b838b035a15ca0e7c4b30859052e0a48cd9029506ee05689ec834f0ecc14e418d86822eb4465417d9986232a09bc02712c504d62668126825703f4034858881ff1a7c1d34093812617d4022867881f30d1c0b840af99d614f200fc9271252007c31388ec803f0b244938929003e189448d401f924e24a407f890f008602bc00f851301f224ac218837912221afc1cb866f122615940e386d10256177c399810d04a612942c3412b815e007c28983cc81f30b2407c80ff803e03fc1bf88ec81f30eb448740ef891e1b1a057c929015e24ac164801f075a243c1bf80f911d902be49380af11da189c49440af924e24a4057892712520b2400f80ef121e010c312812b1236244428a86bf14d60eac1cb848f11a2244c48f86d101b6097a095c379003d03be1bf801e818f123c535401f81de031c494801f0256007448a8571123e04d4488891f12461664260839d12261b5c1948c8510b60d0c3b5891b0b920aea09ac55f0766) (ReplayFast.packedGroup 6 0x19fc1c7842083bb0dcc15a41db8112189c4864165811200e41074089803a00d401c8089119a0eb407c85750d7e01da09fc01d006a0ecc46e40898112045e1bf80f88113022400e80350c4a0eb44e44115875a2ab2044c01d006a0dfc02180f90512147413b85e100720e5c60181150d7e0eb419889b50b3210c4257808917a210ac125810d14a6298a044c43106621afc02c851d04ee02245af81f504a62bdc3dd88210f9610fc6818240822b007401a837f01f200e41d6828a807318643138625022e300c08a84ab03b604fc0b28a0307a2067c01c4165822e300c08a84ab03b604fc0b280f90512010c0ee89c9121a0adc1e8803882cb045c60181150956076c09f8d0f02ca04bc1e8803907e2213c3f1837111f62ba4467416584421b441e8803906e2157447d85170789045e08a84ab03b604fc1cd821d022e06ec1a6839701f22cb465f837111f6243446785170caa117208bc4ab043a045409f834d146614a402186ab0ab60d4c07c80cd06422cb41a28793144a045c2e485e90caa343a08bc37112090456255813f0252059408b83d1073a04520b2c13f095605944828371056b0eb407c4165895606ec02181db027e0eb407c837111f6166421882b502ca2cb409788ce83b712ac248813f069a04a40f6804303b609a41e38117057a12dc5a180510a7a0e6c1ce85431436163c2148b48857b12440ed826903da08c409f834d03a2049c062c00700e2031209fc13f0922189425586270086076c13483c700720b5423982bd12ba254c47880f9056e0a2216ac13f0922189425581ed0c4e076c1348231059b12dc057c0af00a10af6239895d12a60af44784231811a06c40e841db83da117c34a81db00a104fe021813f095608c431388f08463189435f800510f60b5c48288fb0f9e243415a83ad045a2cb407c413f859a045400e8035073a007401a82d505ae0b3408a821d0c4a08c41ec813e846308c44ae413f8336048422f83f9027e29aa118c9530462259216ac2d501f2007401a82cd022a087435f895d0b920e740a9896485ab007401a82cd072e0452166c625059a1aac35f86d712ba254c43b85c9086214442cc82d512b214a42ad835301f2033407d80ed0646086c1f983451016099c20784150f2e07d4213867f06e90b56288831a859b0b3407c82d509560b5e51980ac85ab0b5428b843106c20b5c6c487b685af10c428b801d0b320d8401a81651b120ecc47142d5864618944e0801d043600d46ac83b300be2372166c6c71466007429882e9006a0b341d68d58859b007401a8289056e0eb43db42c984b60954478421f84a2087a020c5c9008210c457b85f904aa18dc21342c78c320b163138904857b086c15a42b784320ad651688150f9620341288411086233a428684c10182124421e85a914cd0ac607180c2855f0aec30f859c8553189c013429f802a2422001c0030f510a3e26280d309bd0a2e4b283791199070e21884c10822172426e87df04a22064122831116522bdc1aa88b082bf104412c8bff08621e1423e881b02be362432981c31446203c029817085130464255428791760de447d40a981522312103c411040d0a0e125854e84f7282c50683ad0955019e15b806681270adc049401f85fe007a009c2b70025093615b83a084970adc5154085856e0212112c2b70cf508161dd801e83ef0adc12641e5856e0ac20f0c2b70495070615b83c28343198400f41818616007a097c3af003d01d64f68a0d033e00ee50589ed0956130401d896114d6142424888c9072e300c1d58afb11cd00ee4f68015121200ec1bc88c88077282c25584c10d96005448489ad113e12441d486c7003e0eac18388e70ad60edc4ff861f072e2714601850d06520f442b586cb169a1bbc5a0803b0042212420687ab03dd01ae24a837a802b282c25583eb00d60054464822511ce06644a28075075a283203ac06b002a23241f5822511ce06644a2800512c21ba42b5862b037a18844e289ff098214342c884110b9213743ef8397142a0c4200ac0150c4227fa00ac075128a01ac1d588e7037a036c268889f0bc2172400a8a0d0ad604bc31589c50a1e13045e4828b03ca10c420887df0fca2c1c12888190f92194c28185f9014a068421e412f802a2834097806a802b01d400a416185060e1203ac62113fe0584601806b00ea18ac4e2851b01ba10441ce8a0d0ad613943f28a2506e60e644b0801f069e07820b0c06b00ea18ac4e2851b01ba26b444f862113fe10440618a0d050607ca061c6d10ad613943f487e30f2e213c1028b2480eb01ac06e88e70c560e6c60189c500d618840de83af13fe007c2e48411009501ae03a8961037601ac6018397128a0c840de80c3119214a4519862b07320e7431086ab003e28344ff8353069e08840668a26818701ac601839718de01d60358c0303761afc002839d0736232450688e7020e03ba035c1bb00d6258400288c90d7e18ac4e28515038209dc0de862101de10c44ff83c90b3217243dd84af0fda1fc45268253101e1f243ea885d00aa17e433f8075128a0eb40618a0c80eb172421886d7135a227c1918cd5194a01d4264803f03ee2dcc2f5819108e2007c21083af07aa060447340c390761cca048c32f02ae033c26480c30fea140a035c27b11ce0ca40dd81c1113e0f4436b83ed050e0dcc4a2828918ce)))) (q (q (ReplayFast.packedGroup 6 0x47c0a5413388be09a2097c115121503de208834507e61e5434f87e7199d030e67b849280eb004c50540559902300a009c01d006a264c07b807501f20664021812f01ee015400e8035132601d407c81990086078c1d98a0d018604cc26086cb002a0a7c0c880130736300c191813f05761724673853e827f007401a899301ee01d407c81990086078c1d98a0d04f2067c05780c3042a12f422b84988267007401a8993053e0fe42398d1c818703dc00e80351326015403a80f90332010c1d98a0d033e09e40f1808d015e12d405989c5029e1044066812f018607ca03ac01d006a264c07b84d100e90326204878280ab03dc268803500aa03240998075875a01d2099c05501921244298850901ee007401a812901f2227c4e289ff03320724218859900860d841288a4d100221741d98a0d0d96157467b819503a9015607b84d1006a0154374829f00ea07f407c412b806a27fa02ac03514d6258401a829f04f6015208bc0351419045601a829e820b33ac02840f7803a00d409480ef10f60a7c4c983ed12c20f44601839700a903be01a89ec81bb127c21040d981ee010a05dc12f008502b628380428153079c021c04311d10226263842081072f4427a84cd072901de047812a80db0f1c01b4043806a239a01fc2190caa0aaa01cc0b708e500d6036803900ee020c2888599007e189c45586cb003a00d40218619118a1724229823f025e22a46178c131092295c11c408380ee00e431388ab007e1b2c036843701062304077848f00861afc4588619118a03742e483710a9a03e41528288810701dc01c8627115600fc365806d00860e9421884c10a1a22dc43284110b92057c6c488b116521afc12f8245038602ec3ef880d0ace1f4c0b84077807e01dc083808901f2020c1bf80ac8107007401a8043007e020c2e4808901f2054c0974089803a00d41d5803f00ee02242b2808300861b2c05480ad8c4e233a054c7310511022601f80830512195400e8035008601dc36586eb109e214c4088809146e02240dc81c701520c5406c40a987720fe2044c05d00ed020e021806d058e016400e80350c32269444b803f00ee166454586830cfe020c08b88e2810710c428e81c71896020c24f84a3043e200203bc01d006a00e403b80ad01de1afc30c808901520b1a044c01d006a01dc056806d086e03bc247861901ba147c296854d0c4e1afc021803f020a0a2404441058b921b2c32a83b70b0a23c45c7886b1092213c31a85150862044c1288819102226cc28285030bce0b242cf84c908a103763558b15111210bc22b84ad0aae06ac29e40c3844219543f487e50f2e28940998ca08113189c660407780da146c01f86cb003a00d430c862700ee24141bf80f9075613045ca88e280ef010c313806d0a3600fc00e8035082202241bf80dd11ee21ac0828077043a233c0618c02820b03742e48411044219541f986a31509022603684110086189c28d803f0d96007401a80f90512195453a88150f9609c404480d98756233a044c05916e901b6312806d007222ec3138cc480db00fc00e8035007222ec036810707562372036c089003a00d403681e70bc2036425f84c1015a03bc2478507020903662f0806d003a00d40f380d9015a03bc24785070d56041629e8b151112162a06cc0430b9201b403b801d006a0e6c601803f0d9600e445d810501b203e2082c01d006a0eac03640d981ba0c8c6068cfc80ef0074097803480db237401f86cb007222ec00e8035008601b424781bb00ee022630c89c080ef00fc16787df098217241888285003a00d4144821d039a03e2036c043007e189c53588fb0c32254c4e0845b051201561b880f8807f0154312803f12a600e43138286807f036401f862500aa272402185c9007222ec00e80350d7e189c07788fb03760e742608c0300ee0ecc46e811501f2086c0364077803a00d401f86bf01de06ec02a8625139200e445d80db027d015601c80550c4e01dc4868a6b051501de00e803500aa010c06c85e1007e189401c81f90d8e29ac35586a7020a08b40dd81bd145a20543f38265034d015606c803f003a00d401c848f0376015403b808902ca07e402180db0c4e23c40f9889112d906f611082b482cb2334486896501b607cc3ef825112da06f2044c077151e1afc02a801d006a00fc24781bb0a12036401c81f900860e7406d8c030dae097a03bc055003a00d401f848f037600e40b286bf011201dc466416581b2015400e8035007e123c0dd803902ca07e4021837f01b6172407c82890432081a0b2c039051501560b2801d006a00fc01c81db00aa07e20edc039119a23ac08bc37f022d05960218a8f02ca1afc00e8035007e123c0dd850901b200e40fc8627073a233c60183ab0dae03e406e825e82cb007401a803f007205940fc862703ba23c20d3c3ad076603e41b988d482cb00e4466896511d60dcc08bc3ab01f1036630c8039058a036453580a881b300fc00e803514060ecc47182c50072231424781bb0113045408b403f807e022430c8a02811300fc163801d006a00e430c88c500ab0eb408b403f811205940ed8625003a00d4313804311f607741ce81a71806233c28984310b3212bc36b886b11ee172411683ad01f20364110832301ae099c0128b250992131c3c787950f2e07ac3d582510f960dd401f83c900aa) (q (ReplayFast.packedGroup 6 0x7b4242800f00b607ec59c84fd01fa01440e9814f0d2612cc66b83f9032604d202dc00f006a283c1cb8c030da206e41a681ed12161214325854d0a5a070c12689ef138e1bc44248855109e1e243f1805b00a21a4c25b83f903a203140c9812680b71eac0078035141e14ec2318329114626c4284828f098201e402d84dd01c2102c206824901260f441058098800707b41f58035114626c40078a0f0252192c2a6896301f60f1c23983d907be1b2c25b8c03022202fc02889c70a1213f44f784c10de22bf4424884f0f561f8c4088bdf09ba280401081ff03f606b410380e301a6000c1c1411181f60f8467540fb83da003c01a8a0f090a15341348133047e0c64349812101f6150c28081fb18ba1b2c50083b70b6103ee02881b709fa06242a28b388147192c0078035014614b410380fb13dd028e01a8485001e236c0518b39119600d45d6890b006a0e040928994814719040d086430cba18d401a818d0c96153400780ad141e26c44518a01025a242c0ea821907020de44ca8963072e0cc460186d1076e1bc415380a31092215442784cd0f561e244088a63134e09d413789c7161617bc207869100da0642084c61d044a046207dc0350173283c05c81d4805709d401540958212242a015c02b043d015e02b82f50e6d00c632b856300fa103c3a5402b842a0e7460183230dae011401a8a01045a08841a084d10222258c114827706fe07844658095068a1e3c3c987ab144a00c4015836b06760db41368aeb05ed00c602280351402134409f843301f600c41b5813b061903ee26886df0472133c1b54095806a08540228a010222258c0fe822d04520dfc4658277073a300c1918221114626c406680df086600ac018853b0dbe15dc11c86fb101a205c32587ab0f12269c23f83c707aa111c1c980fa806304fc153822d073a011401a81f3012a1acc33886f7086a12c427b831903d200c434b80b7073e05041b44095854e00d411e84cf11b6025421d826f03c904fe35884cb09ce07cc37d402b806a10cc153804506de00ac09f8c9902960c24358835d047a10ec46d4111806a0dc4111404f87a21b5c3c787950f261eac5128111071606b40ca829502ae05540ad84510bde195c15c81c5041e013c39b42418e1e20aa11cc5770b461faa118c3210689088e023890a843f0eb40964215875a0774096803513de00d40228a01045a003c0fe8ae90fd21e5c0718221164a08da108c55f03f9083e18e842104222eea102c4310a2a10fa0e0c52d150103ce06c80ad09f1019603280f3029d05ce0b981c0821705cc085408582e602120b7c17302dd010e1028042840f14d402140f381e6010a0c7c18f0085078e0f1804284030e6c02141fd8766010a0c4c1890085018636c8060829b08840a6403d807a2b4a080c6ab020104fe003813e824700d41574091821e0242074c12301d106a601a8338832706a411840bf94e6064a016c0bf0059058e266816283d71b740f541fb806a334204ac65f012907ce01a8aec80ff01fc0f941b9851206e20f9c3b5132907ae3318a7a827f03b409f41e785a6260a0eec9c7006a27120edc8a3006a227a0eac8cb006a23220e6c9b1006a26b20c1c0df01a2119a0bfc035040101ee4d888a30a9a1efc0bf81830c6a01ea0d5c8110c3a280432a832907a21b5c45185c904b606ac0308b73044618a41d389c682e30ca41e8884f0f5e04641d585850222010c2b68170838729cc25981ed03f506f62b386590dd506ee22f83190af906e600e8119132906ae194876c834f0eb450740998d960e2c0ad81ad01c2034c04c871b016a269a0d2cbcb056628fc40f40af94e602ba092c3ab0085042668b812c81f70b0c15f807d0b19032607e84fd08e901de293807680ab2f04233402b854e0014015848b03d209bc21a86b70d72042456a83cf002618ca015c0fb05a2053c21a802b161901261c4838b0542056c064400f82ca0eb40d2816507660124297816503460eb401a8125045a003c0218a01025a271c4f7822101c607cc3f48055073a0592092c165006a0124297800f034e068c27e8124834f069c0b24179852e0a6c2334049806a012409840f7865a0a5c12a86a480930ecc0248042809b0ddc2918bbe809306ac32f86dd075a04b42bf803513de038c07b804d004e242c4b180470c520c844e3822d0c3a0122026c65f0dba15fc01a89ef009a280430d850d138d013632f86dd075a04b42bf803513de038c45189b10c6a086c1ce8c030dae0c8c592878f0f2a1e4c3d587e7144a06e434f85c90b9a02541498389071a0f4c1ea815b02ae06ec271856902f215cc210804d0e3106ee208841708320fea0dcc27f09a617aa07bc2370356197c36e83ad025a03dc0fc83230afe00d44f780e30df608b42a681b91402088425441b9806a18740c640f78356197c36e857f006a27bc09680e301ee280411681b9164a085c30e890a83731b7432f86fb0a9a2e143ca40f78356197c36e857f045a04b4191803513de038c110834501ee1e544e387e70346153451c41ab806a236c28c83b3001e08b41ce83ad00862804601812d04420c8c0d381ed034605a44e3850909fa27bc07180f6834f0eb40d2c12d03f200d41bf818d0552330a0cac5cb0c9e17a20c8c38907160a540d24171853607ba0b2c035026101de19880770869057e21884a4827f) (ReplayFast.packedGroup 6 0x340d14055800201440928035006204bc03582190d9619542b58585076e213c40885ef082209d44e340518002005c0f6803500aa27bc27e80fd00a2053a02ac62903ba000409280310d960f2c035405181fa12540bd401b8dae089a00bc031002e006c08381d4809f0494000403386f202aa018c01d053a0004015c3ad01c1006e03a801d053a00040358035002e006c07086550d9615943778849109e214c1288811101200ac09b80ab04322e641db85ef0d3e067c4f7807703ba166421c402b802e006c07085650d961bbc4248a57003a0a74000839700433214601401b803a0a741d68000802f000400e812505390006096801b025a008413b818d003a0a74505812d002e0004010803100561ba468b82a700fe0f640b9403180d619541108565161600ac0358c2f10aa1e5c427881110921b2c32a81db039a328406f80d114ae01ac2cc8b8719ee2e745e08240805709dc50586cb00d619540ed81cd003a0a741db804f0a9a15942b58c0313de0dfc1b888cb0156068c0f684fd01250086013817d005601ac096801700021b2c09b8321004227bc00e829d141604bc18a86e9006601ac365822103b60734617884910aa21443cb8ca101be034416e81dd00620204025ca5700d6172c2e683250b321c440618c268057000403585c902a604b2010c65501c629f451d8ca0800304b4000801b81520452000c01b01c204b400b806b0442076c0e6801d053a282c007802b073a172460186d7064600840bf804b03ba14442cc843101ae099c263804f0c9e0144000829704aa1d14020405183060612027c06b04422dec0278c81102d012e03586d70b9227bc1108a6f00962c9406680df01a2013c32b864f00a217ac406820d084e09fa028c4370816106c5fd84bf01ed013e06880df06461b5c035822116f6203440b87ab041a1e240588711134e0a5423f83d505bd012e03583230dae1724110878f0f2a1e4c3d5820d04fe1c8c51284bf0a7e2f042f5865708162fec27880cd00f606fc0e5819107a60222010c0e1003a0a741ce8c03026e0f4400e829d141604bc09683230dae01ac01585c9001e005c11081db039a18a40ee804f0462037c01086570c9e07bc3d7876d0862329c21340218dae01ac2e4806116e6203440887ab071607bc0bb840f00f9006e0708017025a0074268801b022a02dc07d401b825a005c0ed81cd003a0a74505800f0056006c11b806b0b92038c1108b2500961e3c3c984170832083413f8197144a131402a401b80d6282c007812d002e088409b832100bd005e09680f301520144096810301e609dc00e829d13de006c00b818c803709dc0c6806b15420dc4055884f102228dc505865503b6073400e829d00ca07745f08c05081e01ac32a8aa1109e204460281e3025221543bf87891092295c3d582210402300c191883717022e741de802101ce02f40c583c707f20bb422f82c301ea006c0a1406593de03640f18a6f00ca053c03485b080a304b4079805101530dfc00981d480a304b408186cb00d61954079827703b6007414e8a0b06e202ac0cf818d0402300c02881dd08223014406881710221e5c4278cfd05461bc406a80e509ae1554192827e80a302a40d18a730966070c0c7814900a2048424c4103803a0a740fe80e081f70dfc0ea40ef81de27ba079c12d01e6038414f812f00d62a844278811069e011a079c01d03fa0a72070c117141d02de01a819901dd01f603e849f08ed02c61608175071902ae4b1803512c1028e28f8168813b06640ea4017815a02a427e80d901e614f400b8479088a22fa04cc06b03ba104415685ea812f07e4466409385320f64099403389fa00ca03fc13302e604840cd40798162359a035c12b1401019e2a880030d2d00c624f803080c7004c507403981ea04ca019c26902e60f7425b8066801b12cc00781ed14e60494028809319d5001e01c80368007000c3148035001a003c24280070c96153450788db138e04b4296820713de038c3658a7d109e1f8c03c400d801e1214001800702120592003c0a30132000c242800f006a118c3218641000e00cc0be807f024a2ce403184ed09ce02ac2308337001a1aea031c003006a0264019807f062a05f431480070c8a19040d08485015a058c0428461066a08ac10482630d1e0a3401b8377016e01440da809c8067121400184630cba18a405181a100c6059400781ed024a00cc27e8b3880c715340078035141e2804096858510260d3a019c125167203f40354007800618a401a813101461a440d0865d08c6026400184850a9a003c01a8007015214ac0f68b3902fa040c24a823b19ae0a441298035141e07544b189c714021614089851502be2122003c0090132000c1fc809702ce00cc0318007052206c41f3403381320f1c00c81a10cba118c0018485001e00d40be83970065025e1e38019034219742318099000612140078035012e0f6c173800702fa00ce092823b1672040c1a5831f141e26c445181d512c6271c5008c030b92044c2188171035629a2003c00700c60a44019884080ff01fc46540bf8822143415840a3808e000a04cc00304ee00d4013409383da01442a181b303a62ce202dc1ed08e60f8425b8104800700d409880351216003c051848503da000c1a68371025a06e4092805b0a8614040fd8b3903a60a0c5c1405b869a))) (q (q (ReplayFast.packedGroup 6 0xe7411687bf1806085c19184af001619f41ba87970f6600743e18d0300862c9419180df01a211fc38783d50639010e00682550ba206ba00ec00d04a220640b6869f1811002e006800b047a01dc00e8005002e01b417180f508be1a5c25d80b3011e07a420f81e50406014a003c00d008e0d3400b83eb004604a4096807b114626c450789c7026e1b2c28884310b322a2c08e86830cfe010c1f487b5000e300c100837d182606fc1eb4007801a1b2c2cc80430862047400340438cb2158424f8c3a800f00341918a8b0cfe1a0c2cc843107d2100c3a787c100861e3c3e180071a0610fc210827d05962e02021c00d0b3210c43d5825114ae06740b68043079101ee0068017114626c450789c70d961444218859915161a0c33f80bb0aca304c127811d039606fc06e4015802a0efa023c0150129005e00b80471415008e465812d004605f2017c413005d01e604682cc80470d341bf8136802b008400a400d80460032000c317000101de2ca800080eb0324000406d83d60002035c1a5000101a604180008017002c000406587220002011c1c90001001e003802280c30b94000405f974a000202dc0a100010156159800080a70984000405197460002027c4890001012e1238000809308cc00040478c360002022c669000101062f98000807f17d400040338bae0002012c1ff0001008630e8000803b199c00040178c3e0002006ca0b008a0002003c5e100030004121822d000e26c400988b700020a2407c80250039001e00380ef008e00041218049007e01ac0008243004204640968017043600cc00686cb0aca30bc1178849109e214c1288819102220245bd86530096271c20a8599008210e2025c021007e00041218119025a005c1bf88cb001a00cc61788550f2e01ac10d85650d9608bc20588490b9208746018b2504fe033425f8bfa807f00fc023c013008e075201fc00104860124000824300420464096803300d6005c10d821d18060c8c0068c2f10aa1e5c1a280d101be213c408884914ae1b5c4518a0b04ea271c01f804b0bd209fc3268599098e1c02023c0210002090c08c812d004b0dfc00b402181560094096802106e20452010c243000208b40198a0f001a30bc4248a57008e0082021c4c9023500be029843e803b000414480f9129e0c8445b800d08020ffc1fe89b50d961dac3f68a16802f04540134007802e00340008007006a0a2407c8a0d0086004c0b081d4800f000400b8007141d005e0cf800d802e00340774017802e04540008017051203e400e829d006a0dfc04e80ba802f00bc00e829d0002005c01788cb04ee00945d6402f803a0a74000802f009308b4507402f800206e409688a3136201ac017890b0066011c601829f0c5202fc4e340478002007410e829c8067000400e80bb053900be00081b9025a007414e81ed02522b1468b821d180602ec071809d0ad62c9411f82690f2a1e4c23983e10fce289425b80af0131009600e829d00020462006c243005e004c0f684fd0002282c11f8025001a000408c8033025900fe329805e80670dc4055403180660752017c001005e06e4096402f81f60032014c0ed023e029a006c00d025d0096134847300b604f2006c11502620a7c0068115004a18a40e681db026e0774023806b000202ec08c821d18060ca4314812d030207b41fc83c709fa028c36585c9086200a4406884919aa00bc2a686f10c9a194c0188af714d2206c086876b029203fc0fa808680630ca412e825b0092109c17e402f89fa151c0da8843093100a6218806b0b920ca436580010f5620641888ac915ee17e426484c70c76097412d81e7029a114406f83f2804b000408a8017804e232c08c8cc2801b0a7c08a800f141d001e00e822d053900060358007053e00040188017007600543658a0b091e06a40918b98800f00c4365806b0caa001c2a686f1102600fa003c01702ca0094006805503ba000401a805113de011c097837901560cc4153812905f2026c5e8824b14c609bc1bb825303ee00bc01481d700b201ac10c84f909ee12fc02788170efe0a041768521000d013e018800d039a076c02a81dd009e00040b2803500a227bc0128047025e0de4055812905f2026c5e881f700320e5c601806b0caa1b2c10c805f17c22f045ce86a10ae600fc2ac8325019e043c39f8853154100fe035805503ba000400b8165006a01444f78025008e04bc0188be10d422f0400681cd03b6013c1bc80ab06620a9c09482f901362f441258a6304de094c0fb8019072e300c32a86cb0432017c02c86f1007e21243be87ab050207bc176806c80bf15b42078d5d0de10096018804f000201540ee81db02ca0034365806b0b9200940978059146e0edc40688150ab20e5c40c87cb1806083428a8431040a3024048867f08a10096027806b006201540ee85c9001a0094000803503b607340b286cb0caa09dc09b839718060ca41e8817100c220443b68b73042603fa02ac2750062005c0b2803500a227bc0008629025e1234259800d02521b2c03586550dd20edc2a6859b0a82077c1bb845f093209340e0869701362d7433e82eb146205640554051801a04a401a803100d6195437480b9009f013c0b2400d802e059401a8001119607b4028805513de13f407e81d3029e028c006837b0d720d2c03c802904d201c40d882cc801b) (ReplayFast.packedGroup 5 0x62c564815105260f040358055103e09ac5e883770032000c277803e8033002400585470aa21a5429040158012002c23983f507ee05aa007c017138d002600780130012069c0034009801e004c00680070016003c0028017003a159419886cb138e228c4d883970a22300c2cc84311516067c004824f095e19fc0778801093e128c07e8a3d17a206fc02a84210746047c0748a6d0a7605ba007c00700560064003800b001e04942b28a6b0a121b2c0ea81c70029006600381a7000e002c09288cb038e005c4e3851d0d96159400ac05d00122002008c04f0109002e005802b000d002e006800b04ee005400380170022004c0f681dd01560e5c505825918060064025834900aa06ec1348b43018a01c428484fd028a03bc086843116521e7c633401981560054008801d000e004c50581db002e0774365807501de04e40038013072e300c1a586b71796143400684c1003215ac365801f0816103401f864b00c21bc457e853b1092034c124801a803f13045a0401d824a001a00ac00f001602ac00383971806003412c859905963212008c03100170a7c010812e800f002c0098006801f005c0ee400b800e03e401a88c906fe0452004c00d08621664128881914ae2f642828a211575001e0068023008e001400381ed025a005c505800f001600540b983d904d200e40998305063209cc09082990022002427e810b030d0056006800f03da009411f826907be0f8423984b700f2007c27e808b08b2118c59c81d88017003400b89c7141610c40078a0f0d96009c1a681291362228c00580bb040227bc10b8c030a1a0c8c00a8b250f1e1e543d58251103208343e580c1165200bc016838b078e1bfc6228038802b0034191850d098202ec10b84310d960d340f68129019a039406a80150ef61f0c3ef8849007a0f1c1ef847307ea027c25b801d02da12bc13387f50fda17443d9870f0e360e2c18e815d049202d42b3840d179d0076006850d098210c436585930b42167c00e855100ce153404584dd0de218d42068425084205e43d882ef04ae0b6a01ec1ed04d200e409982ed04a604846978280803b003436586830cfe2cfc0de84db014a108200ac00d0a1a10c4128820d01822ca42d0803c801713f406c80ad0382016c0f680171416151c29e8499096e06d40d98741028d001e0068007002e271c28b812d1362228c005822d03fa08441ce80e318060c8c36b8015004e085c592878f0f2a1eac40c8197041a1f9c14784e509be1034209869f02f21c441ad8057071205540f882de80173554003c9ef001a001c023834d002e008c45189b1025a271c09b851108621664505807703fa)) (q (ReplayFast.packedGroup 4 0x164c02f8051039e1542002c00d0012001c1cb81ed003a002c002806500260cc400b8bd100aa0e8c08f81bb0d5603a40a580cb0a4205bc2a485450aa1003e0048007001603f403a84fd005201a402481d680070024003800b000600d4063803a8007003c4658a0b0a2a0034007800b069a04dc4d888a31196001c08c801d0dd20e5c60184310122000c4f780b901b615ac16788f90cb219443ef87e50b3e0bc410687c9005e1c42001c00b000e000c0258cb680070034218800700160d3409b88cb00b209dc00b80730032094c00f87c3040a102c0018349013603c4019805f00220054348801a8007002c0038bd10006133402a401f801a001c005839718060cc43d582510202000c1a4809b006608241498011002a0d8c0868c1f0a0a140c37f86a31591004600380110231006e037800a80070024003800b02322f4402a84e108be006c001851f0a5a021446d8015009a0fe200dc00b000e2f4402084f680330034005834d026e09dc00b80730012001c4658059023200643bd87c3040a102c00d8349013603c402f80450d22021400a803707f20e1c0ac401b8012001c005811917a201a410580490502101c17684f70a3e08d404280148033003421880070012002c1cb8c030f56094440c815f0bfa17fc08685c70d421a7c27f85930dfe) (ReplayFast.packedGroup 2 0x243000e0eb4001800100c5000e0008009012e001c00182e9075a000400e8aad141d000e0008009000e002c06381a68003001c0048003001e00ec00686cb0006003c00580070012004c00b801d03da0194174856b138e10c4260850d000a03340758d6506922bf447c80010c96))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h43 h56 h58 h60 h63 h64 h92 h94 h116 h122 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3758,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z840 65),(R Z4155 u60 60),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u37 (R u1 Z1678 1) 37),(R Z2620 u59 59)⟩,⟨⟨(R Z270 u5 5),Z3910,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z993 u52 52),(R u101 Z1937 101),Z2819⟩,⟨⟨Z485,Z3990,Z485,Z485⟩,Z1213,(R (R u43 Z2193 43) u59 59),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨(R Z676 u30 30),Z4065,(R Z676 u30 30),(R Z676 u30 30)⟩,(R u28 Z1411 28),Z2369,Z3519⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3791,(R u1 Z44 1),(R u1 Z44 1)⟩,Z882,Z1750,(R u116 Z2688 116)⟩,⟨⟨(R u7 Z335 7),(R Z3932 u56 56),(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1046 u5 5),Z2024,(R u57 Z2927 57)⟩,⟨⟨Z525,Z4010,Z525,Z525⟩,(R u57 Z1239 57),Z2261,Z3334⟩,⟨⟨(R u7 Z723 7),Z4089,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u94 Z1532 94),(R u63 (R u43 Z2401 43) 63),Z3579⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3854,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z907,(R Z1843 u52 52),(R u101 Z2732 101)⟩,⟨⟨(R u1 Z404 1),Z3951,(R u1 Z404 1),(R u1 Z404 1)⟩,(R Z1101 u30 30),(R u57 (R u43 Z2067 43) 57),(R u121 Z3040 121)⟩,⟨⟨Z581,Z4028,Z581,Z581⟩,Z1288,Z2299,Z3390⟩,⟨⟨Z764,Z4108,Z764,Z764⟩,(R u94 Z1550 94),(R Z2485 u128 128),Z3632⟩⟩,⟨⟨⟨Z179,Z3885,Z179,Z179⟩,Z940,(R u101 Z1899 101),Z2783⟩,⟨⟨Z458,Z3973,Z458,Z458⟩,(R u71 Z1163 71),(R Z2141 u58 58),(R u121 Z3138 121)⟩,⟨⟨(R Z621 u5 5),(R Z4046 u56 56),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1387,Z2343,Z3458⟩,⟨⟨Z795,(R Z4127 u60 60),Z795,Z795⟩,Z1585,Z2541,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z859,Z4160,Z859,Z859⟩,(R u101 (R u65 Z1704 65) 101),(R u116 Z2675 116)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3918,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1002,(R u101 Z1941 101),Z2836⟩,⟨⟨Z490,(R Z3995 u56 56),Z490,Z490⟩,Z1220,Z2223,(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨(R u94 Z688 94),Z4069,(R u94 Z688 94),(R u94 Z688 94)⟩,(R Z1469 u30 30),Z2377,Z3534⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3816,(R u65 Z64 65),(R u65 Z64 65)⟩,Z891,Z1758,(R u116 Z2692 116)⟩,⟨⟨Z360,Z3939,Z360,Z360⟩,Z1054,Z2048,(R u121 Z2936 121)⟩,⟨⟨Z546,(R Z4014 u60 60),Z546,Z546⟩,(R u57 Z1248 57),Z2265,Z3341⟩,⟨⟨(R u71 Z739 71),Z4093,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u94 Z1537 94),Z2437,Z3586⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3873,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z911,(R u116 Z1860 116),Z2748⟩,⟨⟨(R u65 Z428 65),(R Z3956 u56 56),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1125,(R u57 (R u43 Z2080 43) 57),Z3105⟩,⟨⟨(R Z595 u92 92),Z4032,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u94 Z1331 94),(R u101 Z2317 101),Z3408⟩,⟨⟨Z772,Z4112,Z772,Z772⟩,(R u63 Z1557 63),(R u57 Z2490 57),Z3656⟩⟩,⟨⟨⟨Z185,Z3898,Z185,Z185⟩,Z952,(R u37 Z1906 37),Z2791⟩,⟨⟨Z467,(R Z3977 u60 60),Z467,Z467⟩,(R u71 Z1174 71),Z2147,Z3158⟩,⟨⟨Z637,Z4051,Z637,Z637⟩,(R Z1391 u92 92),Z2347,Z3477⟩,⟨⟨Z801,Z4134,Z801,Z801⟩,(R Z1605 u127 127),(R (R Z2563 u52 52) u58 58),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3778,(R u65 Z31 65),(R u65 Z31 65)⟩,Z869,Z1726,(R u116 Z2680 116)⟩,⟨⟨(R u71 Z322 71),Z3922,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1017 u92 92),(R u37 (R u7 Z1973 7) 37),(R u116 Z2898 116)⟩,⟨⟨(R u43 Z500 43),Z4000,(R u43 Z500 43),(R u43 Z500 43)⟩,Z1224,(R u43 Z2228 43),Z3321⟩,⟨⟨Z700,Z4074,Z700,Z700⟩,(R u94 Z1475 94),Z2381,Z3566⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3824,(R u65 Z68 65),(R u65 Z68 65)⟩,Z897,(R u43 Z1773 43),(R u116 Z2698 116)⟩,⟨⟨(R u71 Z366 71),Z3943,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1070 u69 69),Z2053,(R u121 Z2940 121)⟩,⟨⟨(R u28 Z554 28),Z4019,(R u28 Z554 28),(R u28 Z554 28)⟩,(R u121 Z1265 121),Z2269,Z3372⟩,⟨⟨(R u71 Z748 71),(R Z4097 u60 60),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u94 Z1541 94),(R Z2460 u64 64),Z3594⟩⟩,⟨⟨⟨Z156,Z3877,Z156,Z156⟩,Z916,(R u37 (R Z1888 u5 5) 37),Z2762⟩,⟨⟨Z446,Z3961,Z446,Z446⟩,(R u7 Z1141 7),Z2117,(R u57 Z3112 57)⟩,⟨⟨Z599,Z4037,Z599,Z599⟩,(R u28 Z1347 28),Z2332,Z3425⟩,⟨⟨Z777,Z4119,Z777,Z777⟩,(R u63 Z1566 63),(R u57 Z2503 57),Z3665⟩⟩,⟨⟨⟨Z190,Z3902,Z190,Z190⟩,Z964,(R u37 Z1911 37),Z2795⟩,⟨⟨Z476,Z3982,Z476,Z476⟩,Z1184,(R Z2164 u122 122),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R Z651 u69 69),Z4055,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u28 Z1396 28),Z2356,Z3488⟩,⟨⟨Z806,Z4138,Z806,Z806⟩,(R u28 Z1623 28),(R u116 Z2579 116),Z3721⟩⟩⟩,⟨⟨⟨⟨Z35,Z3784,Z35,Z35⟩,Z877,Z1732,(R u116 Z2684 116)⟩,⟨⟨(R u71 Z331 71),Z3928,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1030,(R u101 (R u71 Z1999 71) 101),(R u57 Z2923 57)⟩,⟨⟨(R u43 Z512 43),Z4004,(R u43 Z512 43),(R u43 Z512 43)⟩,Z1228,Z2236,Z3325⟩,⟨⟨(R u7 Z716 7),Z4080,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u94 Z1528 94),(R u63 (R u43 Z2388 43) 63),Z3574⟩⟩,⟨⟨⟨Z87,Z3837,Z87,Z87⟩,Z903,Z1819,(R u37 Z2710 37)⟩,⟨⟨Z387,Z3947,Z387,Z387⟩,Z1080,Z2058,(R u121 Z2944 121)⟩,⟨⟨Z574,Z4023,Z574,Z574⟩,(R u121 Z1274 121),(R Z2274 u107 107),Z3384⟩,⟨⟨Z758,Z4103,Z758,Z758⟩,(R u94 Z1545 94),Z2479,Z3614⟩⟩,⟨⟨⟨Z161,Z3881,Z161,Z161⟩,Z926,(R u101 Z1892 101),Z2773⟩,⟨⟨Z452,Z3965,Z452,Z452⟩,(R u7 Z1149 7),Z2126,(R u57 Z3123 57)⟩,⟨⟨Z606,Z4041,Z606,Z606⟩,Z1378,Z2339,Z3443⟩,⟨⟨Z785,Z4123,Z785,Z785⟩,Z1580,(R u121 Z2525 121),Z3674⟩⟩,⟨⟨⟨Z262,Z3906,Z262,Z262⟩,(R u28 Z972 28),(R u101 Z1932 101),Z2803⟩,⟨⟨Z480,Z3986,Z480,Z480⟩,Z1199,(R Z2169 u122 122),(R u94 Z3204 94)⟩,⟨⟨Z661,Z4060,Z661,Z661⟩,(R u28 Z1402 28),Z2362,Z3505⟩,⟨⟨(R u1 Z823 1),(R Z4150 u60 60),(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R Z1657 u92 92) u128 128),(R (R Z2615 u52 52) u59 59),Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3759,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z843 65),Z4156,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u101 (R u65 Z1692 65) 101),(R u116 Z2627 116)⟩,⟨⟨Z285,Z3913,Z285,Z285⟩,Z997,(R u101 Z1938 101),(R u63 Z2824 63)⟩,⟨⟨Z486,Z3992,Z486,Z486⟩,Z1215,(R (R u43 Z2194 43) u59 59),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨(R Z678 u30 30),Z4066,(R Z678 u30 30),(R Z678 u30 30)⟩,(R (R u28 Z1417 28) u60 60),Z2372,Z3524⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3792,(R u1 Z45 1),(R u1 Z45 1)⟩,Z883,Z1752,(R u116 Z2689 116)⟩,⟨⟨(R u7 Z336 7),(R Z3933 u60 60),(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1049 u5 5),Z2029,(R u57 Z2928 57)⟩,⟨⟨Z531,Z4011,Z531,Z531⟩,(R u57 Z1242 57),Z2262,Z3337⟩,⟨⟨Z728,Z4090,Z728,Z728⟩,(R u94 Z1533 94),(R (R Z2433 u107 107) u127 127),Z3582⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3861,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z908,(R u116 Z1856 116),(R u101 Z2734 101)⟩,⟨⟨Z410,Z3953,Z410,Z410⟩,(R Z1102 u30 30),(R u57 Z2070 57),(R (R Z3050 u107 107) u127 127)⟩,⟨⟨Z585,Z4029,Z585,Z585⟩,(R u28 Z1302 28),(R u101 Z2304 101),Z3394⟩,⟨⟨Z768,Z4109,Z768,Z768⟩,(R u94 Z1551 94),(R Z2486 u128 128),Z3652⟩⟩,⟨⟨⟨Z181,Z3886,Z181,Z181⟩,Z944,(R u101 Z1901 101),Z2784⟩,⟨⟨Z459,Z3974,Z459,Z459⟩,(R u71 Z1167 71),(R Z2142 u58 58),(R u121 Z3149 121)⟩,⟨⟨(R Z625 u5 5),(R Z4047 u60 60),(R Z625 u5 5),(R Z625 u5 5)⟩,(R Z1388 u92 92),Z2344,Z3463⟩,⟨⟨Z796,Z4128,Z796,Z796⟩,Z1590,Z2548,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z864,(R (R Z4162 u56 56) u60 60),Z864,Z864⟩,Z1712,(R u116 Z2677 116)⟩,⟨⟨(R u71 Z319 71),Z3919,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u116 Z1003 116),Z1958,Z2839⟩,⟨⟨Z491,(R Z3996 u60 60),Z491,Z491⟩,Z1221,(R u43 Z2224 43),Z3317⟩,⟨⟨(R u94 Z695 94),Z4070,(R u94 Z695 94),(R u94 Z695 94)⟩,(R Z1470 u30 30),Z2378,Z3540⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3820,(R u65 Z65 65),(R u65 Z65 65)⟩,Z892,Z1759,(R u116 Z2693 116)⟩,⟨⟨(R u71 Z362 71),Z3940,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1056,Z2050,(R u121 Z2937 121)⟩,⟨⟨Z548,Z4015,Z548,Z548⟩,(R u57 Z1251 57),Z2266,Z3351⟩,⟨⟨(R u71 Z740 71),Z4094,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u94 Z1538 94),(R Z2456 u64 64),Z3589⟩⟩,⟨⟨⟨Z141,Z3874,Z141,Z141⟩,Z912,(R u116 Z1864 116),Z2753⟩,⟨⟨Z436,(R Z3957 u60 60),Z436,Z436⟩,(R u7 Z1132 7),(R u121 Z2096 121),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R Z596 u92 92),Z4034,(R Z596 u92 92),(R Z596 u92 92)⟩,(R (R Z1338 u92 92) u122 122),Z2325,Z3410⟩,⟨⟨Z773,Z4114,Z773,Z773⟩,(R u63 Z1560 63),(R u57 Z2493 57),Z3658⟩⟩,⟨⟨⟨Z186,Z3899,Z186,Z186⟩,Z954,(R u37 Z1907 37),Z2792⟩,⟨⟨Z469,Z3978,Z469,Z469⟩,(R u71 Z1175 71),Z2154,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z646 u69 69),Z4052,(R Z646 u69 69),(R Z646 u69 69)⟩,(R Z1392 u92 92),Z2348,Z3479⟩,⟨⟨Z802,Z4135,Z802,Z802⟩,Z1606,(R (R Z2565 u52 52) u58 58),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3780,(R u65 Z32 65),(R u65 Z32 65)⟩,Z871,Z1727,(R u116 Z2681 116)⟩,⟨⟨(R u71 Z327 71),Z3925,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1023,(R u37 (R u7 Z1974 7) 37),Z2901⟩,⟨⟨(R u43 Z503 43),Z4001,(R u43 Z503 43),(R u43 Z503 43)⟩,Z1225,(R u43 Z2230 43),Z3322⟩,⟨⟨Z705,(R Z4075 u56 56),Z705,Z705⟩,(R u94 Z1477 94),Z2382,Z3568⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3830,(R u65 Z69 65),(R u65 Z69 65)⟩,Z899,(R Z1813 u107 107),(R u116 Z2699 116)⟩,⟨⟨(R u71 Z367 71),Z3944,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1072 u69 69),Z2054,(R u121 Z2941 121)⟩,⟨⟨(R u28 Z558 28),Z4020,(R u28 Z558 28),(R u28 Z558 28)⟩,(R u121 Z1268 121),(R Z2270 u107 107),Z3373⟩,⟨⟨(R u71 Z749 71),(R Z4098 u60 60),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u94 Z1542 94),Z2462,Z3596⟩⟩,⟨⟨⟨Z157,Z3878,Z157,Z157⟩,Z917,(R u101 Z1889 101),Z2770⟩,⟨⟨Z447,Z3962,Z447,Z447⟩,(R u7 Z1145 7),Z2119,(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z600,Z4038,Z600,Z600⟩,(R u28 Z1349 28),Z2333,Z3427⟩,⟨⟨Z778,Z4120,Z778,Z778⟩,(R u63 Z1568 63),(R u121 Z2516 121),Z3666⟩⟩,⟨⟨⟨Z191,Z3903,Z191,Z191⟩,Z966,(R u37 Z1912 37),Z2796⟩,⟨⟨Z477,Z3983,Z477,Z477⟩,Z1193,(R Z2166 u122 122),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z652,Z4056,Z652,Z652⟩,(R u28 Z1397 28),Z2358,Z3500⟩,⟨⟨Z808,Z4147,Z808,Z808⟩,(R (R Z1630 u30 30) u64 64),(R u116 Z2583 116),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3786,(R u1 Z36 1),(R u1 Z36 1)⟩,Z879,Z1734,(R u116 Z2685 116)⟩,⟨⟨(R u71 Z332 71),Z3929,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1032,(R u101 (R u71 Z2000 71) 101),(R u57 Z2924 57)⟩,⟨⟨Z514,Z4005,Z514,Z514⟩,Z1229,Z2238,Z3327⟩,⟨⟨(R u7 Z719 7),Z4082,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u94 Z1529 94),(R u43 Z2389 43),Z3575⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3839,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z904,Z1822,(R u37 Z2716 37)⟩,⟨⟨(R u1 Z389 1),Z3948,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1083,Z2059,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z576,Z4024,Z576,Z576⟩,(R u121 Z1276 121),Z2276,Z3385⟩,⟨⟨Z759,Z4104,Z759,Z759⟩,(R u94 Z1546 94),(R Z2482 u128 128),Z3615⟩⟩,⟨⟨⟨Z162,Z3882,Z162,Z162⟩,Z932,(R u101 Z1895 101),(R Z2776 u56 56)⟩,⟨⟨Z453,Z3967,Z453,Z453⟩,Z1151,Z2135,(R u57 Z3124 57)⟩,⟨⟨Z609,Z4043,Z609,Z609⟩,Z1379,Z2340,Z3446⟩,⟨⟨Z790,(R Z4124 u56 56),Z790,Z790⟩,Z1581,(R u121 Z2529 121),Z3675⟩⟩,⟨⟨⟨Z264,Z3907,Z264,Z264⟩,Z973,(R u101 Z1933 101),Z2804⟩,⟨⟨Z481,Z3987,Z481,Z481⟩,(R Z1205 u56 56),(R u43 Z2174 43),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z665,(R Z4061 u56 56),Z665,Z665⟩,(R u28 Z1405 28),Z2366,Z3508⟩,⟨⟨(R u1 Z828 1),Z4151,(R u1 Z828 1),(R u1 Z828 1)⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2616 u52 52) u59 59),Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3760,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z849 65),(R Z4158 u56 56),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u101 (R u65 Z1698 65) 101),Z2646⟩,⟨⟨(R Z298 u69 69),Z3914,(R Z298 u69 69),(R Z298 u69 69)⟩,Z999,(R u101 Z1939 101),(R Z2829 u56 56)⟩,⟨⟨Z487,Z3993,Z487,Z487⟩,Z1217,(R (R u43 Z2195 43) u59 59),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨(R u94 Z681 94),Z4067,(R u94 Z681 94),(R u94 Z681 94)⟩,(R (R u28 Z1418 28) u60 60),Z2373,Z3530⟩⟩,⟨⟨⟨Z61,Z3803,Z61,Z61⟩,Z884,Z1755,(R u116 Z2690 116)⟩,⟨⟨(R u7 Z341 7),(R Z3934 u60 60),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1050,(R Z2034 u56 56),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z541 u107 107),Z4012,(R Z541 u107 107),(R Z541 u107 107)⟩,(R u57 Z1244 57),Z2263,Z3338⟩,⟨⟨(R u71 Z733 71),Z4091,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u94 Z1534 94),(R (R Z2434 u107 107) u127 127),Z3583⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3866,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z909,Z1857,(R u101 Z2736 101)⟩,⟨⟨(R u65 Z415 65),Z3954,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u94 Z1111 94),(R u57 Z2074 57),(R u116 Z3086 116)⟩,⟨⟨(R Z593 u92 92),(R Z4030 u56 56),(R Z593 u92 92),(R Z593 u92 92)⟩,(R (R Z1313 u30 30) u58 58),(R u101 Z2311 101),Z3397⟩,⟨⟨Z770,(R Z4110 u56 56),Z770,Z770⟩,(R u94 Z1552 94),(R Z2487 u128 128),Z3653⟩⟩,⟨⟨⟨Z182,Z3895,Z182,Z182⟩,Z945,(R u101 (R Z1904 u69 69) 101),Z2788⟩,⟨⟨Z460,Z3975,Z460,Z460⟩,(R u71 Z1169 71),(R Z2143 u58 58),(R u121 Z3150 121)⟩,⟨⟨Z628,Z4048,Z628,Z628⟩,(R Z1389 u92 92),Z2345,Z3467⟩,⟨⟨Z797,Z4129,Z797,Z797⟩,Z1591,Z2560,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3775,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z865,(R Z4163 u56 56),Z865,Z865⟩,Z1723,(R u116 Z2678 116)⟩,⟨⟨(R u71 Z320 71),Z3920,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u116 Z1006 116),(R u37 (R u7 Z1962 7) 37),(R Z2858 u127 127)⟩,⟨⟨Z493,Z3997,Z493,Z493⟩,Z1222,(R u43 Z2225 43),Z3318⟩,⟨⟨Z696,Z4072,Z696,Z696⟩,(R Z1472 u30 30),Z2379,Z3550⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3821,(R u65 Z66 65),(R u65 Z66 65)⟩,Z894,Z1760,(R u116 Z2694 116)⟩,⟨⟨(R u71 Z364 71),Z3941,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1060,Z2051,(R u121 Z2938 121)⟩,⟨⟨(R u28 Z549 28),Z4017,(R u28 Z549 28),(R u28 Z549 28)⟩,(R u57 Z1253 57),Z2267,Z3352⟩,⟨⟨(R u71 Z742 71),(R Z4095 u56 56),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u94 Z1539 94),Z2457,Z3591⟩⟩,⟨⟨⟨Z153,Z3875,Z153,Z153⟩,Z913,Z1866,Z2758⟩,⟨⟨Z440,Z3958,Z440,Z440⟩,(R u7 Z1135 7),(R u121 Z2100 121),(R u57 Z3110 57)⟩,⟨⟨(R Z597 u92 92),Z4035,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1341,Z2329,Z3412⟩,⟨⟨Z774,Z4115,Z774,Z774⟩,(R u63 Z1562 63),(R u57 Z2497 57),Z3661⟩⟩,⟨⟨⟨Z187,Z3900,Z187,Z187⟩,Z958,(R u37 Z1908 37),Z2793⟩,⟨⟨Z470,Z3980,Z470,Z470⟩,Z1182,Z2156,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z647 u69 69),Z4053,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1393,Z2349,Z3483⟩,⟨⟨Z803,(R Z4136 u56 56),Z803,Z803⟩,(R u28 Z1611 28),(R Z2566 u58 58),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3782,(R u65 Z33 65),(R u65 Z33 65)⟩,Z873,Z1728,(R u116 Z2682 116)⟩,⟨⟨(R u71 Z328 71),Z3926,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1025,(R u101 (R u71 Z1988 71) 101),(R u116 Z2904 116)⟩,⟨⟨(R u43 Z506 43),Z4002,(R u43 Z506 43),(R u43 Z506 43)⟩,Z1226,(R u43 Z2232 43),Z3323⟩,⟨⟨(R u7 Z713 7),(R Z4076 u60 60),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1499,(R u43 Z2383 43),Z3569⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3833,(R u65 Z70 65),(R u65 Z70 65)⟩,Z901,(R Z1817 u107 107),Z2700⟩,⟨⟨(R u71 Z370 71),Z3945,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1073 u69 69),Z2055,(R u121 Z2942 121)⟩,⟨⟨Z568,Z4021,Z568,Z568⟩,(R u121 Z1270 121),(R Z2271 u107 107),Z3375⟩,⟨⟨(R u71 Z751 71),Z4099,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u94 Z1543 94),Z2474,Z3608⟩⟩,⟨⟨⟨Z159,Z3879,Z159,Z159⟩,Z921,(R u101 Z1890 101),Z2771⟩,⟨⟨Z450,Z3963,Z450,Z450⟩,(R u7 Z1146 7),Z2121,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z602,Z4039,Z602,Z602⟩,Z1355,Z2335,Z3437⟩,⟨⟨Z779,Z4121,Z779,Z779⟩,(R u63 Z1569 63),(R u121 Z2519 121),Z3668⟩⟩,⟨⟨⟨Z247,Z3904,Z247,Z247⟩,Z969,(R u37 Z1913 37),Z2798⟩,⟨⟨Z478,Z3984,Z478,Z478⟩,Z1194,(R Z2167 u122 122),(R u94 Z3193 94)⟩,⟨⟨Z657,Z4058,Z657,Z657⟩,(R u28 Z1399 28),Z2359,Z3501⟩,⟨⟨Z811,Z4148,Z811,Z811⟩,(R u94 Z1634 94),(R Z2592 u122 122),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3787,(R u1 Z42 1),(R u1 Z42 1)⟩,Z880,Z1735,(R u116 Z2686 116)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3930,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1038,Z2011,(R u57 Z2925 57)⟩,⟨⟨Z520,Z4007,Z520,Z520⟩,Z1231,Z2241,Z3328⟩,⟨⟨(R u7 Z720 7),Z4085,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u94 Z1530 94),(R u63 Z2392 63),Z3577⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3840,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z905,(R Z1839 u52 52),(R u37 Z2719 37)⟩,⟨⟨(R u1 Z392 1),Z3949,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1086,Z2060,(R u121 Z3027 121)⟩,⟨⟨Z577,Z4025,Z577,Z577⟩,(R u121 Z1277 121),(R u37 Z2285 37),Z3386⟩,⟨⟨Z761,Z4105,Z761,Z761⟩,(R u94 Z1547 94),Z2483,Z3619⟩⟩,⟨⟨⟨Z163,Z3883,Z163,Z163⟩,Z935,(R u101 Z1896 101),Z2780⟩,⟨⟨Z456,Z3968,Z456,Z456⟩,(R u71 Z1158 71),(R Z2138 u58 58),(R u121 Z3136 121)⟩,⟨⟨Z615,Z4044,Z615,Z615⟩,Z1384,Z2341,Z3449⟩,⟨⟨Z791,(R Z4125 u56 56),Z791,Z791⟩,Z1582,(R u121 Z2532 121),Z3689⟩⟩,⟨⟨⟨Z267,Z3908,Z267,Z267⟩,(R u28 Z978 28),(R u101 Z1934 101),Z2806⟩,⟨⟨Z482,Z3988,Z482,Z482⟩,Z1209,(R u43 Z2183 43),(R u63 Z3225 63)⟩,⟨⟨(R Z673 u30 30),(R Z4062 u60 60),(R Z673 u30 30),(R Z673 u30 30)⟩,(R u28 Z1406 28),Z2367,Z3509⟩,⟨⟨(R u1 Z830 1),Z4153,(R u1 Z830 1),(R u1 Z830 1)⟩,(R u37 (R u1 Z1672 1) 37),(R (R Z2618 u52 52) u59 59),Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3761,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z853 65),(R Z4159 u60 60),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u101 (R u65 Z1703 65) 101),(R u116 Z2674 116)⟩,⟨⟨(R u7 Z314 7),Z3916,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u116 Z1000 116),(R u101 Z1940 101),Z2833⟩,⟨⟨Z488,Z3994,Z488,Z488⟩,Z1219,(R (R u43 Z2196 43) u59 59),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R u94 Z684 94),Z4068,(R u94 Z684 94),(R u94 Z684 94)⟩,Z1447,Z2374,Z3531⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3809,(R u65 Z63 65),(R u65 Z63 65)⟩,Z887,Z1757,(R u116 Z2691 116)⟩,⟨⟨(R u7 Z343 7),Z3936,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1051,(R Z2035 u56 56),(R u121 Z2935 121)⟩,⟨⟨(R Z545 u107 107),(R Z4013 u56 56),(R Z545 u107 107),(R Z545 u107 107)⟩,(R u57 Z1245 57),Z2264,Z3339⟩,⟨⟨(R u71 Z736 71),Z4092,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u94 Z1536 94),Z2435,Z3585⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3868,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z910,(R u116 Z1858 116),(R u101 Z2742 101)⟩,⟨⟨(R u65 Z424 65),Z3955,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u94 Z1119 94),(R u57 (R u43 Z2076 43) 57),(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨⟨Z594,(R Z4031 u60 60),Z594,Z594⟩,(R u94 Z1319 94),(R u101 Z2316 101),Z3403⟩,⟨⟨Z771,(R Z4111 u60 60),Z771,Z771⟩,Z1553,Z2488,Z3654⟩⟩,⟨⟨⟨Z184,Z3896,Z184,Z184⟩,Z948,Z1905,Z2790⟩,⟨⟨Z462,(R Z3976 u56 56),Z462,Z462⟩,(R u71 Z1172 71),Z2144,(R Z3155 u127 127)⟩,⟨⟨Z631,Z4050,Z631,Z631⟩,(R Z1390 u92 92),Z2346,Z3469⟩,⟨⟨Z800,Z4133,Z800,Z800⟩,(R Z1603 u127 127),(R (R Z2562 u52 52) u58 58),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3776,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z868,(R Z4165 u60 60),Z868,Z868⟩,Z1724,(R u116 Z2679 116)⟩,⟨⟨(R u71 Z321 71),Z3921,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u116 Z1012 116),(R u37 (R u7 Z1971 7) 37),(R u116 Z2897 116)⟩,⟨⟨(R u43 Z497 43),Z3999,(R u43 Z497 43),(R u43 Z497 43)⟩,Z1223,(R u43 Z2227 43),Z3319⟩,⟨⟨(R u94 Z697 94),Z4073,(R u94 Z697 94),(R u94 Z697 94)⟩,Z1473,Z2380,Z3563⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R u65 Z67 65),(R u65 Z67 65)⟩,Z895,Z1761,(R u116 Z2696 116)⟩,⟨⟨(R u71 Z365 71),Z3942,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1062,Z2052,(R u121 Z2939 121)⟩,⟨⟨(R u28 Z552 28),Z4018,(R u28 Z552 28),(R u28 Z552 28)⟩,(R u57 Z1254 57),Z2268,Z3353⟩,⟨⟨(R u71 Z745 71),(R Z4096 u56 56),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u94 Z1540 94),(R Z2458 u64 64),Z3593⟩⟩,⟨⟨⟨Z154,Z3876,Z154,Z154⟩,Z915,(R u37 Z1876 37),Z2760⟩,⟨⟨Z441,Z3960,Z441,Z441⟩,(R u7 Z1139 7),(R Z2112 u107 107),(R u57 Z3111 57)⟩,⟨⟨(R Z598 u92 92),Z4036,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u28 Z1343 28),Z2330,Z3424⟩,⟨⟨Z775,Z4118,Z775,Z775⟩,(R u63 Z1563 63),(R u57 Z2499 57),Z3663⟩⟩,⟨⟨⟨Z189,Z3901,Z189,Z189⟩,Z961,(R u37 Z1910 37),Z2794⟩,⟨⟨Z472,Z3981,Z472,Z472⟩,Z1183,Z2161,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z649 u69 69),Z4054,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u28 Z1395 28),Z2351,Z3486⟩,⟨⟨Z804,(R Z4137 u60 60),Z804,Z804⟩,(R u28 Z1612 28),(R (R Z2567 u52 52) u58 58),Z3719⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3783,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z875,Z1729,(R u116 Z2683 116)⟩,⟨⟨(R u71 Z330 71),Z3927,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1028,(R u101 (R u71 Z1997 71) 101),(R Z2909 u128 128)⟩,⟨⟨(R u43 Z509 43),Z4003,(R u43 Z509 43),(R u43 Z509 43)⟩,Z1227,Z2234,Z3324⟩,⟨⟨(R u7 Z714 7),Z4077,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u94 Z1527 94),(R u63 Z2385 63),Z3570⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3835,(R u65 Z71 65),(R u65 Z71 65)⟩,Z902,Z1818,(R u37 Z2703 37)⟩,⟨⟨Z386,Z3946,Z386,Z386⟩,Z1076,Z2057,(R u121 Z2943 121)⟩,⟨⟨Z573,Z4022,Z573,Z573⟩,(R u121 Z1271 121),(R Z2273 u107 107),Z3382⟩,⟨⟨Z754,Z4100,Z754,Z754⟩,(R u94 Z1544 94),Z2476,Z3613⟩⟩,⟨⟨⟨Z160,Z3880,Z160,Z160⟩,Z924,(R u101 Z1891 101),Z2772⟩,⟨⟨Z451,Z3964,Z451,Z451⟩,(R u7 Z1148 7),Z2124,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z605,Z4040,Z605,Z605⟩,(R Z1367 u59 59),Z2336,Z3439⟩,⟨⟨Z780,Z4122,Z780,Z780⟩,Z1574,(R u121 Z2523 121),Z3670⟩⟩,⟨⟨⟨Z261,Z3905,Z261,Z261⟩,Z970,Z1931,Z2799⟩,⟨⟨Z479,Z3985,Z479,Z479⟩,Z1196,(R Z2168 u122 122),(R u94 Z3194 94)⟩,⟨⟨Z659,Z4059,Z659,Z659⟩,(R u28 Z1400 28),Z2361,Z3503⟩,⟨⟨(R u1 Z814 1),(R Z4149 u56 56),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u94 Z1635 94),Z2594,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3789,(R u1 Z43 1),(R u1 Z43 1)⟩,Z881,Z1737,(R u116 Z2687 116)⟩,⟨⟨Z334,(R Z3931 u56 56),Z334,Z334⟩,Z1041,Z2022,(R u57 Z2926 57)⟩,⟨⟨Z522,Z4008,Z522,Z522⟩,Z1235,Z2260,Z3333⟩,⟨⟨(R u7 Z722 7),Z4086,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u94 Z1531 94),(R u63 (R u43 Z2394 43) 63),Z3578⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3841,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z906,(R Z1842 u52 52),Z2722⟩,⟨⟨(R u1 Z398 1),Z3950,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1098 u30 30),Z2064,(R u121 Z3029 121)⟩,⟨⟨Z579,Z4027,Z579,Z579⟩,(R u121 Z1280 121),(R u37 Z2294 37),Z3388⟩,⟨⟨Z762,Z4107,Z762,Z762⟩,(R u94 Z1548 94),(R Z2484 u128 128),Z3620⟩⟩,⟨⟨⟨Z178,Z3884,Z178,Z178⟩,Z938,(R u101 Z1898 101),Z2781⟩,⟨⟨Z457,Z3971,Z457,Z457⟩,(R u71 Z1161 71),(R Z2140 u58 58),(R u121 Z3137 121)⟩,⟨⟨Z618,Z4045,Z618,Z618⟩,Z1386,Z2342,Z3456⟩,⟨⟨Z794,(R Z4126 u60 60),Z794,Z794⟩,Z1584,Z2537,Z3707⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3909,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u28 Z981 28),(R u101 Z1936 101),(R u63 Z2817 63)⟩,⟨⟨Z483,Z3989,Z483,Z483⟩,Z1212,(R (R u43 Z2191 43) u59 59),(R u63 Z3231 63)⟩,⟨⟨(R Z675 u30 30),Z4063,(R Z675 u30 30),(R Z675 u30 30)⟩,(R u28 Z1408 28),Z2368,Z3515⟩,⟨⟨Z833,(R Z4154 u56 56),Z833,Z833⟩,(R u37 (R u1 Z1677 1) 37),(R (R Z2619 u52 52) u59 59),Z3756⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
