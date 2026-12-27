import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2484982 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 572024230804963390) (lf 155653) (lf 155653)) (lf 88521357631641) (lf 292768064398032928) (lf 12913288357932669026334)) (node (node (lf 148437157003280) (lf 3309861) (lf 148437157003280) (lf 148437157003280)) (lf 127005875364007) (lf 8560262138234951729288) (lf 130307766132933)) (node (node (lf 1237015) (lf 94568469331996) (lf 1237015) (lf 1237015)) (lf 12819226795) (lf 50583239802948) (lf 8389501035)) (node (node (lf 120409073868947) (lf 138553901154406) (lf 120409073868947) (lf 120409073868947)) (lf 1126004372998078618) (lf 6376087635) (lf 1007667))) (node (node (node (lf 4630814725) (lf 141304358969537) (lf 4630814725) (lf 4630814725)) (lf 8264866511433774596240) (lf 55531042086981) (lf 1843297)) (node (node (lf 10805715085) (lf 3326269) (lf 10805715085) (lf 10805715085)) (lf 1400875) (lf 7315628109) (lf 131407277777095)) (node (node (lf 118209782161559) (lf 125355869110316) (lf 118209782161559) (lf 118209782161559)) (lf 12953460911) (lf 1761367) (lf 130307900350637)) (node (lf 121506572230797) (lf 1423205655862673436) (lf 53332555816989) (lf 8523800679))) (node (node (node (lf 1188989885118226436) (lf 3260675) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 12013854883) (lf 954875284611965060) (lf 8302034753247350751392)) (node (node (lf 10134659219) (lf 3342667) (lf 10134659219) (lf 10134659219)) (lf 1053944578930204834) (lf 5436448841) (lf 66527500755017)) (node (node (lf 31338296188937) (lf 105565330604086) (lf 31338296188937) (lf 31338296188937)) (lf 12550824083) (lf 972895731106496662) (lf 8523735087)) (node (lf 3468267126628559306774) (lf 69823216672815) (lf 105181121517887267174711324) (lf 8389615707))) (node (node (node (lf 86321394720901) (lf 3178773) (lf 86321394720901) (lf 86321394720901)) (lf 15369281669) (lf 44535120437257) (lf 15504007331)) (node (node (lf 46730922074117) (lf 3285391) (lf 46730922074117) (lf 46730922074117)) (lf 1062946280693907596) (lf 5704933395) (lf 1925227)) (node (node (lf 972861642219094152) (lf 136352864600136) (lf 972861642219094152) (lf 972861642219094152)) (lf 104465887019158) (lf 136903762026697) (lf 7449944145)) (node (lf 35736342749209) (lf 140200551866543) (lf 139103053652125) (lf 2072701)))) (node (node (node (node (lf 1204357) (lf 141304358887647) (lf 1204357) (lf 1204357)) (lf 123705863954585) (lf 140750441922736) (lf 123710025195679)) (node (node (lf 11678236816) (lf 3227943) (lf 11678236816) (lf 11678236816)) (lf 15637733541) (lf 876635) (lf 8707908163813707907236)) (node (node (lf 30238650343447) (lf 109961632350236) (lf 30238650343447) (lf 30238650343447)) (lf 16040583343) (lf 50583239688212) (lf 8389501029)) (node (node (lf 981886983952621714) (lf 139654889193596) (lf 981886983952621714) (lf 981886983952621714)) (lf 4362559533) (lf 14832853203) (lf 549504032302579762))) (node (node (node (lf 13221568645) (lf 141304224555201) (lf 13221568645) (lf 13221568645)) (lf 2617548835) (lf 11953940565911115702276) (lf 53332555735073)) (node (node (lf 11879456905) (lf 3178821) (lf 11879456905) (lf 11879456905)) (lf 96218878664867) (lf 14832771277) (lf 127008828350631)) (node (node (lf 819742003801809042) (lf 1523770) (lf 819742003801809042) (lf 819742003801809042)) (lf 12953460881) (lf 531472590289027094) (lf 130307497500845)) (node (lf 990879889489084556) (lf 35738356244511) (lf 53332555767885) (lf 7986798647))) (node (node (node (lf 10268778629) (lf 3350935) (lf 10268778629) (lf 10268778629)) (lf 8338730055520019054755) (lf 56630687899719) (lf 9445746396616225063072)) (node (node (lf 10403111059) (lf 3342673) (lf 10403111059) (lf 10403111059)) (lf 7315267629) (lf 5436416017) (lf 8121032777)) (node (node (lf 252219172996694024) (lf 116560715481146) (lf 252219172996694024) (lf 252219172996694024)) (lf 34638307581975) (lf 119311441764553) (lf 13503584176538450182190)) (node (lf 14966595743) (lf 106115691405495) (lf 139103053766869) (lf 8523833403))) (node (node (node (lf 112710479126669) (lf 3326229) (lf 112710479126669) (lf 112710479126669)) (lf 30239724199971) (lf 468418346611163144) (lf 59930162520133)) (node (node (lf 86321931657363) (lf 3187075) (lf 86321931657363) (lf 86321931657363)) (lf 3288719399) (lf 14430150867) (lf 7449960491)) (node (node (lf 10404224882845128286226) (lf 125358553464916) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35737953558553) (lf 123709622395033) (lf 60480388137040)) (node (lf 35736342732825) (lf 7084410014100092207262) (lf 9298154428528259072156) (lf 141304224653533)))) (node (node (node (node (lf 1089541) (lf 1153061709118554302) (lf 1089541) (lf 1089541)) (lf 123705863938201) (lf 140750441808032) (lf 140202699612375)) (node (node (lf 5435957261) (lf 3178801) (lf 5435957261) (lf 5435957261)) (lf 15637815461) (lf 1925339) (lf 1892455)) (node (node (lf 47832447049751) (lf 126454307012636) (lf 47832447049751) (lf 47832447049751)) (lf 4362477615) (lf 121510599237829) (lf 8389500973)) (node (lf 2214830101) (lf 8389091373) (lf 16846151899) (lf 1859795))) (node (node (node (lf 11074183301) (lf 1157564759124213952) (lf 11074183301) (lf 11074183301)) (lf 6644097059) (lf 125908377215173) (lf 53332622835744)) (node (node (lf 14027202705) (lf 3211591) (lf 14027202705) (lf 14027202705)) (lf 129205167038635) (lf 15906480325) (lf 1071984270166769830)) (node (node (lf 1253401) (lf 1753174) (lf 1253401) (lf 1253401)) (lf 3691405347) (lf 122610110881991) (lf 1067481769849749676)) (node (lf 2214846487) (lf 69823350956087) (lf 53332555702301) (lf 140754200363224))) (node (node (node (lf 110511187435657) (lf 3326217) (lf 110511187435657) (lf 110511187435657)) (lf 1315075282931302404) (lf 127008023060679) (lf 6778806307)) (node (node (lf 14161240211) (lf 3277149) (lf 14161240211) (lf 14161240211)) (lf 97318390292621) (lf 123709085556881) (lf 136904835915977)) (node (node (lf 119307280507029) (lf 139650460008506) (lf 119307280507029) (lf 119307280507029)) (lf 4353683833214512447510) (lf 136904298930391) (lf 140203773452463)) (node (lf 12819095703) (lf 106115691372719) (lf 139103322218709) (lf 16980599019))) (node (node (node (lf 112711552835717) (lf 3277079) (lf 112711552835717) (lf 112711552835717)) (lf 1324114368627269666) (lf 119310502125705) (lf 486445941139456068)) (node (node (lf 117108525703317) (lf 100065759117336) (lf 117108525703317) (lf 117108525703317)) (lf 4228243495) (lf 14430134419) (lf 16846266603)) (node (node (lf 87421711769747) (lf 139652204838996) (lf 87421711769747) (lf 87421711769747)) (lf 1405189058732695606) (lf 8265118743802991411352) (lf 60480119504944)) (node (lf 53330676293661) (lf 1581121) (lf 53332690034719) (lf 139105000063196)))) (node (node (node (node (lf 4630585349) (lf 141304359002361) (lf 4630585349) (lf 4630585349)) (lf 106113677861009) (lf 42336097181701) (lf 1008928926708973726)) (node (node (lf 3288604689) (lf 3195197) (lf 3288604689) (lf 3288604689)) (lf 1044931881714614408) (lf 6241787981) (lf 4353927054535982596134)) (node (node (lf 100615582834835) (lf 1409068) (lf 100615582834835) (lf 100615582834835)) (lf 4362477585) (lf 990910679573217428) (lf 59930162339885)) (node (lf 88521223397525) (lf 8389140509) (lf 9224371956933029675162) (lf 8523817079))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (lf 11476967587) (lf 117111747289221) (lf 123709890961569)) (node (node (lf 1812111379) (lf 3162443) (lf 1812111379) (lf 1812111379)) (lf 129205167022243) (lf 15906480269) (lf 66527500755045)) (node (node (lf 31338296188951) (lf 2031736) (lf 31338296188951) (lf 31338296188951)) (lf 12550856883) (lf 118211661586583) (lf 8523735147)) (node (lf 6375596059) (lf 34638576148511) (lf 68725718556701) (lf 140754200363224))) (node (node (node (lf 1155085) (lf 3244303) (lf 1155085) (lf 1155085)) (lf 15369281699) (lf 1646665) (lf 15504023779)) (node (node (lf 46730922074131) (lf 3277151) (lf 46730922074131) (lf 46730922074131)) (lf 130303739076749) (lf 123159329734800) (lf 16712016101)) (node (node (lf 119307817394313) (lf 136352327729216) (lf 119307817394313) (lf 119307817394313)) (lf 105015642841239) (lf 136903762043033) (lf 139654017630382)) (node (lf 1318945) (lf 140200686117023) (lf 139103322218653) (lf 17114816731))) (node (node (node (lf 918828892453732493) (lf 3326235) (lf 918828892453732493) (lf 918828892453732493)) (lf 12282355879) (lf 128107668971721) (lf 130307766132963)) (node (node (lf 954848893111279762) (lf 125354526933016) (lf 954848893111279762) (lf 954848893111279762)) (lf 11879702695) (lf 51132995625029) (lf 15772442795)) (node (node (lf 120407060603027) (lf 138552827412566) (lf 120407060603027) (lf 120407060603027)) (lf 105015911211163) (lf 1794139) (lf 974931)) (node (lf 53330676293649) (lf 35738356228145) (lf 69825364451415) (lf 69827243663423))))) (node (node (node (node (node (lf 286725) (lf 572024230268092478) (lf 286725) (lf 286725)) (lf 106113677910173) (lf 141300197744817) (lf 12913288357382577635358)) (node (node (lf 1302673) (lf 3326245) (lf 1302673) (lf 1302673)) (lf 1035927981531652258) (lf 8560262142083443769480) (lf 130307497435301)) (node (node (lf 17044108140563) (lf 1277980) (lf 17044108140563) (lf 17044108140563)) (lf 16040452267) (lf 50583239802900) (lf 7315742765)) (node (node (lf 837756402579759250) (lf 139653412798566) (lf 837756402579759250) (lf 837756402579759250)) (lf 1126004372998013082) (lf 6107586587) (lf 811091))) (node (node (node (lf 9463472261) (lf 141304358772929) (lf 9463472261) (lf 9463472261)) (lf 8265006124671624773776) (lf 55531042021381) (lf 53332690051153)) (node (node (lf 11879456909) (lf 3211583) (lf 11879456909) (lf 11879456909)) (lf 58827831877675) (lf 7315496973) (lf 128108608413863)) (node (node (lf 100615985488019) (lf 126455380754476) (lf 100615985488019) (lf 100615985488019)) (lf 12953460909) (lf 52232641372183) (lf 139104127639725)) (node (lf 720662262378037388) (lf 1564735) (lf 68725718605909) (lf 8523800663))) (node (node (node (lf 84122371432581) (lf 3285391) (lf 84122371432581) (lf 84122371432581)) (lf 15235080355) (lf 1026932878649892996) (lf 9445746397716005191840)) (node (node (lf 10403094675) (lf 3178833) (lf 10403094675) (lf 10403094675)) (lf 1053944579064422562) (lf 6510223437) (lf 8121032805)) (node (node (lf 144128933447761928) (lf 109963377180726) (lf 144128933447761928) (lf 144128933447761928)) (lf 837769598262853778) (lf 999917878962077846) (lf 69826438324327)) (node (lf 10805829787) (lf 69823216672799) (lf 123709890978005) (lf 8389615675))) (node (node (node (lf 95117487743109) (lf 3195157) (lf 95117487743109) (lf 95117487743109)) (lf 125905692565637) (lf 468418346611163204) (lf 15772442787)) (node (node (lf 46731190509573) (lf 3309935) (lf 46731190509573) (lf 46731190509573)) (lf 1062944631225090188) (lf 6107619411) (lf 7449976939)) (node (node (lf 972865490711134344) (lf 138551887888456) (lf 972865490711134344) (lf 972865490711134344)) (lf 100617260679318) (lf 119311307448473) (lf 7449944113)) (node (lf 53328528793625) (lf 140200551866527) (lf 9298167940976811344076) (lf 8389615725)))) (node (node (node (node (lf 1335429) (lf 141304358887615) (lf 1335429) (lf 1335429)) (lf 123708011454623) (lf 140750441922720) (lf 140202833862871)) (node (node (lf 1187857) (lf 3309863) (lf 1187857) (lf 1187857)) (lf 11879637129) (lf 181426532859980) (lf 1044961022799544484)) (node (node (lf 47830836387863) (lf 116558702215196) (lf 47830836387863) (lf 47830836387863)) (lf 8781505959783715651750) (lf 119311307530437) (lf 7315693645)) (node (lf 1286173) (lf 4362559517) (lf 16846135515) (lf 2056419))) (node (node (node (lf 10000375941) (lf 141303956119745) (lf 10000375941) (lf 10000375941)) (lf 2885984291) (lf 117111747322053) (lf 53332622934096)) (node (node (lf 14026940553) (lf 3195205) (lf 14026940553) (lf 14026940553)) (lf 102816082665643) (lf 15906513101) (lf 1071984270166999238)) (node (node (lf 963857191877664914) (lf 1572928) (lf 963857191877664914) (lf 963857191877664914)) (lf 864788446912544912) (lf 531476438915268630) (lf 139104127393965)) (node (lf 990878240020267148) (lf 69823350956091) (lf 68725987057749) (lf 7986667575))) (node (node (node (lf 110511187370117) (lf 3178761) (lf 110511187370117) (lf 110511187370117)) (lf 1351717) (lf 179226167279687) (lf 1859683)) (node (node (lf 12013723795) (lf 3227987) (lf 12013723795) (lf 12013723795)) (lf 7315234853) (lf 6510223377) (lf 136904835916005)) (node (node (lf 252219172996677640) (lf 117660227125306) (lf 252219172996677640) (lf 252219172996677640)) (lf 2287648496959042666518) (lf 136903762043093) (lf 140203773485287)) (node (lf 10671579287) (lf 106115691405487) (lf 121510733455517) (lf 8255266875))) (node (node (node (lf 112711552868493) (lf 3162391) (lf 112711552868493) (lf 112711552868493)) (lf 56628540137507) (lf 468418346611146760) (lf 59930162520101)) (node (node (lf 117108257235091) (lf 3219847) (lf 117108257235091) (lf 117108257235091)) (lf 4228259887) (lf 14698586323) (lf 4501501009324950700074)) (node (node (lf 10404368998033204142098) (lf 126458065109076) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524816023607) (lf 136904298930329) (lf 60480388137008)) (node (lf 53328528777241) (lf 9371810785588751483038) (lf 1826911) (lf 1153060609606910172)))) (node (node (node (node (lf 872488965) (lf 1153061709118423230) (lf 872488965) (lf 872488965)) (lf 106113677893777) (lf 1613893) (lf 122610245099679)) (node (node (lf 2214731785) (lf 3211569) (lf 2214731785) (lf 2214731785)) (lf 15637717129) (lf 15705260236) (lf 61029808365639)) (node (node (lf 10256777031044749778962) (lf 136349911810076) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 35737416605713) (lf 119311307415701) (lf 7315497005)) (node (lf 6241394717) (lf 8389091357) (lf 14967070875) (lf 1859763))) (node (node (node (lf 13221666949) (lf 1157564758855778496) (lf 13221666949) (lf 13221666949)) (lf 6644129827) (lf 117111478853765) (lf 53332488618016)) (node (node (lf 7674638256168252833928) (lf 3227975) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 102816082649251) (lf 13758931085) (lf 1071983720075411622)) (node (node (lf 18143619768341) (lf 1835104) (lf 18143619768341) (lf 18143619768341)) (lf 3691405331) (lf 122610110881943) (lf 1135037413527748780)) (node (lf 4228128799) (lf 69823350956079) (lf 68725987057693) (lf 17181909224))) (node (node (node (lf 13490069641) (lf 3178765) (lf 13490069641) (lf 13490069641)) (lf 10773348923200854310916) (lf 14362935495) (lf 7181492323)) (node (node (lf 7748434236364146507923) (lf 3162463) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 130304007577771) (lf 123709085524113) (lf 16712016103)) (node (node (lf 88520954929289) (lf 109964048269376) (lf 88520954929289) (lf 88520954929289)) (lf 4353710855362368028694) (lf 123709622509721) (lf 139654017663206)) (node (lf 14966579351) (lf 106115691372703) (lf 123709890928797) (lf 16980599003))) (node (node (node (lf 112711552966797) (lf 3326231) (lf 112711552966797) (lf 112711552966797)) (lf 11745419427) (lf 119311039013061) (lf 486445941139456036)) (node (node (lf 117108257235077) (lf 102264782405656) (lf 117108257235077) (lf 117108257235077)) (lf 7449468967) (lf 14698569875) (lf 15906726059)) (node (node (lf 102815008792731) (lf 125358687682646) (lf 102815008792731) (lf 102815008792731)) (lf 1531963) (lf 9150562459341049888920) (lf 59380607877168)) (node (lf 35736342700049) (lf 4362592313) (lf 69825498701911) (lf 140754468831452)))) (node (node (node (node (lf 4630618117) (lf 141304359002337) (lf 4630618117) (lf 4630618117)) (lf 123705863905425) (lf 55531042054213) (lf 1144037465621479582)) (node (node (lf 5436088337) (lf 3244349) (lf 5436088337) (lf 5436088337)) (lf 127554490237064) (lf 7315529805) (lf 4353900032388126785574)) (node (node (lf 118207768879251) (lf 102266124582956) (lf 118207768879251) (lf 118207768879251)) (lf 11215908654132681342992) (lf 972894631594852500) (lf 68726792233005)) (node (lf 88521223397517) (lf 8388976669) (lf 1810525) (lf 8121147495))) (node (node (node (lf 40133852209157) (lf 3195139) (lf 40133852209157) (lf 40133852209157)) (lf 12013838499) (lf 125907840311429) (lf 141302345441489)) (node (node (lf 3422724115) (lf 3195211) (lf 3422724115) (lf 3422724115)) (lf 837765199746654370) (lf 8707854109071898083468) (lf 57731273498697)) (node (node (lf 18143619751945) (lf 2064508) (lf 18143619751945) (lf 18143619751945)) (lf 12282388643) (lf 122609976533143) (lf 7449960495)) (node (lf 4228112407) (lf 69823216705591) (lf 68725718491165) (lf 2056315))) (node (node (node (lf 42334217805837) (lf 3260687) (lf 42334217805837) (lf 42334217805837)) (lf 125905692565667) (lf 44535120453701) (lf 15772459235)) (node (node (lf 46731190509587) (lf 3318163) (lf 46731190509587) (lf 46731190509587)) (lf 792728653582860428) (lf 1728595) (lf 15638241481)) (node (node (lf 720660063086346376) (lf 138551351017536) (lf 720660063086346376) (lf 720660063086346376)) (lf 105015642742935) (lf 123709622493385) (lf 7449976937)) (node (lf 18144022470681) (lf 105015911309487) (lf 139103053717709) (lf 17114816699))) (node (node (node (lf 918828892453707908) (lf 3178785) (lf 918828892453707908) (lf 918828892453707908)) (lf 15503581351) (lf 8560262142083443769540) (lf 128108474425541)) (node (node (lf 954846693886673028) (lf 126454038577176) (lf 954846693886673028) (lf 954846693886673028)) (lf 12819243183) (lf 51132995624981) (lf 9224444023324234498218)) (node (node (lf 120409073885339) (lf 139652339056726) (lf 120409073885339) (lf 120409073885339)) (lf 102816351084699) (lf 6376104027) (lf 974899)) (node (lf 87045020344130017658339344) (lf 4362543153) (lf 69825364451359) (lf 69826438225983))))) (node (node (node (node (node (lf 286739) (lf 572022031244836926) (lf 286739) (lf 286739)) (lf 123705863954589) (lf 141300197744801) (lf 123710025195735)) (node (node (lf 1433745) (lf 3162407) (lf 1433745) (lf 1433745)) (lf 11879637157) (lf 8560262142083443753096) (lf 1062977070778040516)) (node (node (lf 30238247673875) (lf 100066027552796) (lf 30238247673875) (lf 30238247673875)) (lf 12819226791) (lf 46734747664404) (lf 68726792478821)) (node (node (lf 981871590655615122) (lf 138555109113976) (lf 981871590655615122) (lf 981871590655615122)) (lf 1126002723126591642) (lf 4501428942933745877018) (lf 811059))) (node (node (node (lf 10000343173) (lf 141304224751841) (lf 10000343173) (lf 10000343173)) (lf 8265006124671624741008) (lf 11953868503918762827780) (lf 53332690051105)) (node (node (lf 14026940557) (lf 3277119) (lf 14026940557) (lf 14026940557)) (lf 58827831861283) (lf 3984911095072614285324) (lf 131407143526599)) (node (node (lf 118209782145171) (lf 139649520484396) (lf 118209782145171) (lf 118209782145171)) (lf 11879686289) (lf 531476438915366982) (lf 139104127590605)) (node (lf 8117288054694580748428) (lf 35738356244535) (lf 51133398294557) (lf 8523800631))) (node (node (node (lf 9731907717) (lf 3293443) (lf 9731907717) (lf 9731907717)) (lf 12013887651) (lf 1026937276964839556) (lf 9445746397716005126304)) (node (node (lf 12013707411) (lf 3211601) (lf 12013707411) (lf 12013707411)) (lf 1417261) (lf 6510223433) (lf 7047258185)) (node (node (lf 252219172996694036) (lf 117659958689846) (lf 252219172996694036) (lf 252219172996694036)) (lf 1499191) (lf 999917328870719638) (lf 69826438324271)) (node (lf 10805829783) (lf 96111964126363120197550110) (lf 139103322218715) (lf 8523833451))) (node (node (node (lf 112709673787525) (lf 3227925) (lf 112709673787525) (lf 112709673787525)) (lf 1026915284114751620) (lf 360328107062231048) (lf 1053968771944571042)) (node (node (lf 10182728842672787832836) (lf 3342703) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1062946280693858444) (lf 5839151123) (lf 7449960547)) (node (node (lf 972865490711117960) (lf 117661971955796) (lf 972865490711117960) (lf 972865490711117960)) (lf 104465886920854) (lf 136903762026649) (lf 7449747505)) (node (lf 53330676293663) (lf 140200551833775) (lf 8265136760400524181660) (lf 8389615709)))) (node (node (node (node (lf 1335443) (lf 141304358756543) (lf 1335443) (lf 1335443)) (lf 88521223381137) (lf 1153027620231053472) (lf 123710025162911)) (node (node (lf 1140957193) (lf 3326247) (lf 1140957193) (lf 1140957193)) (lf 15637815463) (lf 1794253) (lf 1062975421309026468)) (node (node (lf 47832447000599) (lf 117658213859356) (lf 47832447000599) (lf 47832447000599)) (lf 1450033) (lf 121510330785989) (lf 7315693613)) (node (lf 18143888236565) (lf 8389140539) (lf 14832853147) (lf 2056403))) (node (node (node (lf 11074117765) (lf 1157564759124410592) (lf 11074117765) (lf 11074117765)) (lf 3422855203) (lf 125907840344261) (lf 436900847076114464)) (node (node (lf 11879587985) (lf 3227973) (lf 11879587985) (lf 11879587985)) (lf 102815948431523) (lf 14027432077) (lf 1071984270166999206)) (node (node (lf 963870386419859607) (lf 1638472) (lf 963870386419859607) (lf 963870386419859607)) (lf 1466419) (lf 122610110882003) (lf 1135037413930598604)) (node (lf 990879889489035404) (lf 35738356211759) (lf 53332555767837) (lf 2039929))) (node (node (node (lf 13490004101) (lf 3211529) (lf 13490004101) (lf 13490004101)) (lf 55528357404707) (lf 179227241021511) (lf 6913040483)) (node (node (lf 14161207443) (lf 3277139) (lf 14161207443) (lf 14161207443)) (lf 3984712917445207425036) (lf 12396644407632368042000) (lf 128108608659657)) (node (node (lf 88520954929301) (lf 123157785346106) (lf 88520954929301) (lf 88520954929301)) (lf 4353710855362368127014) (lf 119311441764505) (lf 131407411994799)) (node (lf 12819095707) (lf 106115691405471) (lf 139103053766813) (lf 8255135803))) (node (node (node (lf 95118293049477) (lf 3211543) (lf 95118293049477) (lf 95118293049477)) (lf 56628540203047) (lf 110514274869385) (lf 55531981545509)) (node (node (lf 117108525670547) (lf 94568200896536) (lf 117108525670547) (lf 117108525670547)) (lf 7449485359) (lf 14295916691) (lf 16040960235)) (node (node (lf 10404369013426501156891) (lf 136353669906516) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 66524279136281) (lf 136903761928345) (lf 495455339618631728)) (node (lf 35736342732817) (lf 9371810785588483047582) (lf 53332690034775) (lf 140754468946156)))) (node (node (node (node (lf 1409359877) (lf 1153061708313116862) (lf 1409359877) (lf 1409359877)) (lf 123705863938193) (lf 46734412161093) (lf 140202699612319)) (node (node (lf 3288473609) (lf 3326257) (lf 3288473609) (lf 3288473609)) (lf 96768164659336) (lf 1679437) (lf 61029808136231)) (node (node (lf 10256777044239291965458) (lf 138548935098396) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 4362477613) (lf 121510330671253) (lf 68726792429645)) (node (lf 6241361941) (lf 4362444829) (lf 14698569883) (lf 1728691))) (node (node (node (lf 13221798021) (lf 1157563659344150720) (lf 13221798021) (lf 13221798021)) (lf 3615787041520735256611) (lf 125907571875973) (lf 141302345490649)) (node (node (lf 1204243) (lf 3293511) (lf 1204243) (lf 1204243)) (lf 129204361715875) (lf 15906611405) (lf 1908841)) (node (node (lf 13745439023113) (lf 1867876) (lf 13745439023113) (lf 13745439023113)) (lf 3959840803) (lf 119311441649815) (lf 1957999)) (node (lf 6375612447) (lf 69823350956063) (lf 68725718556749) (lf 17181909208))) (node (node (node (lf 13490135177) (lf 3162383) (lf 13490135177) (lf 13490135177)) (lf 1315106069726666756) (lf 15436677319) (lf 6913024035)) (node (node (lf 1220629) (lf 3211615) (lf 1220629) (lf 1220629)) (lf 130303739125925) (lf 123159329734856) (lf 15638257865)) (node (node (lf 119307817394327) (lf 116561118134336) (lf 119307817394327) (lf 119307817394327)) (lf 4353710854812276670486) (lf 136903762043081) (lf 131407344877742)) (node (lf 14966841503) (lf 140200686117047) (lf 139103322218701) (lf 16980598971))) (node (node (node (lf 918820095555379332) (lf 3195163) (lf 918820095555379332) (lf 918820095555379332)) (lf 12282290339) (lf 128107132035269) (lf 468429893160960036)) (node (node (lf 117108525670533) (lf 109961363914776) (lf 117108525670533) (lf 117108525670533)) (lf 7449600047) (lf 981902380739747986) (lf 16846282987)) (node (node (lf 120407194837147) (lf 126458199326806) (lf 120407194837147) (lf 120407194837147)) (lf 4501284809600976371738) (lf 9150593986187843141784) (lf 1007735)) (node (lf 53328528744465) (lf 4362592305) (lf 53332690001951) (lf 2089087)))) (node (node (node (node (lf 2483200005) (lf 141304359002305) (lf 2483200005) (lf 2483200005)) (lf 123708011454617) (lf 46734143692805) (lf 1144037465621446814)) (node (node (lf 5436219409) (lf 3277117) (lf 5436219409) (lf 5436219409)) (lf 127555161342088) (lf 6241755205) (lf 4353927054535982366758)) (node (node (lf 100615985504407) (lf 109962706092076) (lf 100615985504407) (lf 100615985504407)) (lf 11879702701) (lf 990909030104334484) (lf 110016824868412175078228012)) (node (lf 121506840682651) (lf 1423172670513840156) (lf 53332555817045) (lf 8121147479))) (node (node (node (lf 40133852274697) (lf 3227907) (lf 40133852274697) (lf 40133852274697)) (lf 15235063971) (lf 125908377182341) (lf 141302345441441)) (node (node (lf 5570224147) (lf 3244363) (lf 5570224147) (lf 5570224147)) (lf 1053937981860438178) (lf 1712209) (lf 8121032807)) (node (node (lf 31338296188949) (lf 2080894) (lf 31338296188949) (lf 31338296188949)) (lf 12282388627) (lf 999917878962176198) (lf 8523735143)) (node (lf 6375596055) (lf 69823216705583) (lf 105180088500219139439820828) (lf 8523849851))) (node (node (node (lf 9887797112474236461060) (lf 3293455) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 11611185285) (lf 40136939708425) (lf 15369789603)) (node (node (lf 15944596496389) (lf 3342687) (lf 15944596496389) (lf 15944596496389)) (lf 1062946280693907620) (lf 5839167571) (lf 16712016073)) (node (node (lf 7969714099905612644488) (lf 116561655005256) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 855784546461073558) (lf 136904298930389) (lf 7449976913)) (node (lf 35736342749213) (lf 105015911309471) (lf 121510330736797) (lf 16846250171))) (node (node (node (lf 253969) (lf 3178789) (lf 253969) (lf 253969)) (lf 15503646887) (lf 7969930299079227113608) (lf 130307497681093)) (node (node (lf 954848892909928580) (lf 136349643374616) (lf 954848892909928580) (lf 954848892909928580)) (lf 16040468655) (lf 46734814781461) (lf 1941613)) (node (node (lf 102815008776339) (lf 138553766936676) (lf 102815008776339) (lf 102815008776339)) (lf 855786745484361882) (lf 6241869907) (lf 1007715)) (node (lf 87046200935750735069642768) (lf 4362477601) (lf 69825364418591) (lf 572024230805094494))))) (node (node (node (node (node (lf 141839281831940) (lf 141304358985951) (lf 141839281831940) (lf 141839281831940)) (lf 106113677910169) (lf 106115624206496) (lf 140202833862875)) (node (node (lf 1433759) (lf 3211559) (lf 1433759) (lf 1433759)) (lf 11208532105) (lf 745549) (lf 1062977070778040484)) (node (node (lf 47830433718291) (lf 102265050841116) (lf 47830433718291) (lf 47830433718291)) (lf 16040452263) (lf 414377900465750036) (lf 59930565189677)) (node (node (lf 981886983952629915) (lf 139654620758136) (lf 981886983952629915) (lf 981886983952629915)) (lf 9224227823600260169882) (lf 14967087323) (lf 679987))) (node (node (node (lf 11074084997) (lf 141304224751809) (lf 11074084997) (lf 11074084997)) (lf 1335331) (lf 11953940561512800755716) (lf 53332689952801)) (node (node (lf 10805715081) (lf 3350935) (lf 10805715081) (lf 10805715081)) (lf 10994520702001000833058) (lf 14027432133) (lf 131407143526567)) (node (node (lf 118209782210711) (lf 1490998) (lf 118209782210711) (lf 118209782210711)) (lf 106114751766673) (lf 531476438915366934) (lf 139104127590573)) (node (lf 990879889489084564) (lf 35738356244527) (lf 68725718605853) (lf 7986798679))) (node (node (node (lf 110510650499205) (lf 3326211) (lf 110510650499205) (lf 110510650499205)) (lf 15235113123) (lf 1630279) (lf 9445746397715736690848)) (node (node (lf 14161191059) (lf 3244369) (lf 14161191059) (lf 14161191059)) (lf 3288703013) (lf 53331750363153) (lf 66527500738633)) (node (node (lf 252215324504653832) (lf 138550679928886) (lf 252215324504653832) (lf 252215324504653832)) (lf 34638307680279) (lf 123709622509781) (lf 69826438291503)) (node (lf 12819112095) (lf 96114251527134608856825886) (lf 123709890977949) (lf 8523833435))) (node (node (node (lf 95118293082253) (lf 3277077) (lf 95118293082253) (lf 95118293082253)) (lf 1368103) (lf 468414498119122952) (lf 1876069)) (node (node (lf 10182981046450943836164) (lf 3252619) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1433647) (lf 12470404365078758055954) (lf 8255299691)) (node (node (lf 1269787) (lf 123159530176596) (lf 1269787) (lf 1269787)) (lf 855784546461073558) (lf 136904298930377) (lf 7315529777)) (node (lf 18143888220177) (lf 140200551833759) (lf 9298167940976811278492) (lf 68727664902236)))) (node (node (node (node (lf 10872832132) (lf 1153061709118554334) (lf 10872832132) (lf 10872832132)) (lf 106113677893785) (lf 1153027620231053472) (lf 140202833862815)) (node (node (lf 2214731789) (lf 3309867) (lf 2214731789) (lf 2214731789)) (lf 15637733513) (lf 1925325) (lf 1062977070777794724)) (node (node (lf 47832446984211) (lf 125354795368476) (lf 47832446984211) (lf 47832446984211)) (lf 3288719405) (lf 117112149942421) (lf 8389501005)) (node (lf 6241361947) (lf 3959791645) (lf 14967070931) (lf 2056371))) (node (node (node (lf 13221601413) (lf 1157564759124410560) (lf 13221601413) (lf 13221601413)) (lf 6644080675) (lf 112713432342661) (lf 53332622934048)) (node (node (lf 14027071633) (lf 3162439) (lf 14027071633) (lf 14027071633)) (lf 129204227498147) (lf 14832738501) (lf 1044962122311188646)) (node (node (lf 963870386419851410) (lf 1736788) (lf 963870386419851410) (lf 963870386419851410)) (lf 3959873587) (lf 119311441748167) (lf 1135037413930598572)) (node (lf 1302559) (lf 35738356211743) (lf 68725987057741) (lf 141303956185305))) (node (node (node (lf 10268844169) (lf 3227913) (lf 10268844169) (lf 10268844169)) (lf 55528357404677) (lf 179227241136199) (lf 7181475939)) (node (node (lf 12013756563) (lf 3178845) (lf 12013756563) (lf 12013756563)) (lf 97318390292645) (lf 114912724066449) (lf 15638257893)) (node (node (lf 84122774184073) (lf 125356808634426) (lf 84122774184073) (lf 84122774184073)) (lf 4353710855362368126998) (lf 123709622509769) (lf 140203773485231)) (node (lf 14966579355) (lf 140200686117051) (lf 123709890928845) (lf 17114833147))) (node (node (node (lf 112710479093893) (lf 3227927) (lf 112710479093893) (lf 112710479093893)) (lf 1324087980348203042) (lf 128107668906183) (lf 59930162274341)) (node (node (lf 86321931657349) (lf 1245208) (lf 86321931657349) (lf 86321931657349)) (lf 4228243499) (lf 14698602707) (lf 15906726115)) (node (node (lf 10404369013426501148690) (lf 138552693194836) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 66524816023577) (lf 9150593986187843240136) (lf 60480387940400)) (node (lf 53328528777233) (lf 9371806279240076607646) (lf 69825498701915) (lf 140754468946140)))) (node (node (node (node (lf 2483101701) (lf 1148555359906676926) (lf 2483101701) (lf 2483101701)) (lf 123708011454621) (lf 55530505183301) (lf 140202699579551)) (node (node (lf 5435957257) (lf 3211577) (lf 5435957257) (lf 5435957257)) (lf 127555161342116) (lf 5436448837) (lf 4353927054535982596166)) (node (node (lf 87421443301523) (lf 139648446742556) (lf 87421443301523) (lf 87421443301523)) (lf 3288702993) (lf 990910679573217476) (lf 68726792429613)) (node (lf 3394345040695296950284) (lf 8389140525) (lf 16846119067) (lf 137454121795762))) (node (node (node (lf 7231862348606289805445) (lf 3162371) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11208532131) (lf 125908377247941) (lf 141302345474265)) (node (node (lf 1543675923) (lf 3342663) (lf 1543675923) (lf 1543675923)) (lf 129205167055019) (lf 14832738445) (lf 7047274597)) (node (node (lf 18143619768329) (lf 1884262) (lf 18143619768329) (lf 18143619768329)) (lf 3959840787) (lf 122609976631447) (lf 7449960551)) (node (lf 2080595991) (lf 34638576148527) (lf 51132995575837) (lf 16712007896))) (node (node (node (lf 900803498022609028) (lf 3211535) (lf 900803498022609028) (lf 900803498022609028)) (lf 11611185315) (lf 15436792007) (lf 7181459491)) (node (node (lf 15944596496403) (lf 3244383) (lf 15944596496403) (lf 15944596496403)) (lf 130303739125901) (lf 114912656949392) (lf 136904835899593)) (node (node (lf 88520954912905) (lf 117660629778496) (lf 88520954912905) (lf 88520954912905)) (lf 105015642841255) (lf 119311441666201) (lf 139654017663150)) (node (lf 8191210140627843104918) (lf 140200686117039) (lf 123709890863261) (lf 17114816747))) (node (node (node (lf 918828891648401540) (lf 3277083) (lf 918828891648401540) (lf 918828891648401540)) (lf 15503515811) (lf 119310502109321) (lf 486445941139210276)) (node (node (lf 702645114753925252) (lf 116558433779736) (lf 702645114753925252) (lf 702645114753925252)) (lf 11879702699) (lf 1744981) (lf 16040943787)) (node (node (lf 102814874558611) (lf 136353804124246) (lf 102814874558611) (lf 102814874558611)) (lf 105015911276699) (lf 9150593986187708924056) (lf 974947)) (node (lf 53330676293657) (lf 4362592289) (lf 69825498701855) (lf 69827243663455)))) (node (node (node (node (lf 4630683653) (lf 141304358969569) (lf 4630683653) (lf 4630683653)) (lf 123708011454609) (lf 55530236715013) (lf 1144036915530088606)) (node (node (lf 9731940489) (lf 3309885) (lf 9731940489) (lf 9731940489)) (lf 127555161325704) (lf 7315497029) (lf 131407277777123)) (node (node (lf 118208171548823) (lf 116559775957036) (lf 118208171548823) (lf 118208171548823)) (lf 106114751783085) (lf 990910679573102740) (lf 139104127639781)) (node (lf 86322065875085) (lf 1423205656265441308) (lf 68725987057755) (lf 8121147447))) (node (node (node (lf 1188963496839159812) (lf 3252619) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 11476983971) (lf 1026937276964864197) (lf 9445746397716005191888)) (node (node (lf 3025491222364862709779) (lf 3260747) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 1053944579064430763) (lf 53331750395977) (lf 7047274569)) (node (node (lf 31337759285257) (lf 102266795671606) (lf 31337759285257) (lf 31337759285257)) (lf 12550824099) (lf 999917878962176150) (lf 7449927727)) (node (lf 6375858207) (lf 69823216705567) (lf 105181121531399715726917660) (lf 8389615723))) (node (node (node (lf 9887797121270329483268) (lf 3326223) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 15369347237) (lf 57729796874311) (lf 15772475619)) (node (node (lf 46731190542357) (lf 3178861) (lf 46731190542357) (lf 46731190542357)) (lf 8707655931444491223180) (lf 6107603027) (lf 1117020816129425608)) (node (node (lf 972865490711134356) (lf 125357748158536) (lf 972865490711134356) (lf 972865490711134356)) (lf 104465887019174) (lf 123709622493337) (lf 7449976881)) (node (lf 53328528793629) (lf 140200551866551) (lf 139103053717661) (lf 16846119099))) (node (node (node (lf 385055) (lf 3227941) (lf 385055) (lf 385055)) (lf 127005875298467) (lf 8560226109437932765320) (lf 125909316706469)) (node (node (lf 954848893111279748) (lf 138548666662936) (lf 954848893111279748) (lf 954848893111279748)) (lf 11745452199) (lf 51132995510293) (lf 7315742821)) (node (node (lf 120409073901723) (lf 139653278580836) (lf 120409073901723) (lf 120409073901723)) (lf 1126004372998078634) (lf 6241869851) (lf 1007699)) (node (lf 87046201075363972919820304) (lf 35737953509409) (lf 12913153249393756520478) (lf 572024230805094462))))))
set_option maxRecDepth 524288 in
private def p2484982 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa525c4c4c50ee52e1e13d87510d592b460268ad0970b040429f4b838dee0af25c0c2610d0d2dfe12b82ad05b52df6156824896f7014c14e4b7989c617b42924b778f7a20025bac067041a06b241bc8e9106e001a456c8e711592dce0ec863296e304340a34b6f80aa0a72427c8e7109d2db62b686dd00aa12125b5c6610f2d2da6224846296cf15042a184ef0c352d96191840882af029c012815700ad2d8e2ef851d0a3e13a42ba48c19182122a5b0c59b16bf1bf43f84b5d8ac229725adc5df0a312d6627485490a312d5e2e4859896ab131c2344a2b86c60d841828a2a96a71f7456c4b51883614125a7c56d0dba2d3602a84808cab1afc20e86550d361a5c1358737134d19563298655134d2d2e2d5850296931dfc2814b478212041441f4b4588362c5a5a1c4c508d52d062a887b4967f155452e4b3d821a1eac1a74b3b8db21a2a59cc4490d352cde13a89ee966b0c9c18f808891230c6c4488080966707ac3194b318da61ec242bc85701012cbe2248b2d8c9a1a5a595c1cf03112ca63958aec964f09f41af4b25904e1eca591c4ab09521fca590c4dd0a052c7e08083a306c12c762628632963704941b148bd917a122a58cc4dd0a012c5e3268670962b1f3c49e4afb8d562bec3574b1382421502588c56d0f6d2c3e20d86c50ced2c360fb814495cf03245734b0b943219d2584c41b143d2c1e2d68b0588361422581c3a306bd2c062ac87b495ff104c2844afd8f161b6c3434afb860e1d5a57cc12106c12bde186840695eb12e40d6415382a60a52579c72b0fe52bc613a835e95df10dc34648bf91a2210e2458843117d2bb603982e495d71e3421585490a2d2ba617f823f05852b9e0e5818895cb10d43454ae385620b8a560c6590d9e2b02570cac704c20a6c343868b096200a422049c38412270a56fc12106c52b7632c84510d9a1aba56dc6cf052d143e2878440959717245654ad986720f241c04ad78b1a061256ac2190652103a452c85b11c22292569c6d915a3098414d4acf83922b360568088959713ac28e4ac98cb210c4366868a958f098421e868a958b04740444ac389d6145a560c2590d0d2afe37a8796957b196c3424abb84fa1aba55cc0f30a352ade33082770d5d2ad60258433090122e605682fd011120e641c88b909152ace39e85f30ee92ac63268672955f0c64556c4cb0ee52aae22b86d508a52aa61c08593102d2a9e376875706120c0c1bf4aa5812a024c2004aa38dc61b943384aa1839e164c30d480589ba149a401c467012e118a3bac8050eea200a54fc77b0f02200254ec30705fa0a7253cc32314f12a6e3d283bb069d2a6626d853e952f2a1c0448a9582e60f741c04a8785562a1a549c321080e2a46182829c951f10c43424a8d8e7a1da2545c78b0fe1279e40e89e6951311442a248bb9176122a543c3db06fd2a163078812950720643f74a8187c20f8c0444a7f8faa1f6c4164a7d903629ee305881294f3095c14a4a77867a0d8253ac2ad070929ce07885df09d21462538c33907ba0d82424c87309162124460438f871e24a251ac3cb146929be2f9880094af0e041c281c714ad29b618e808894d70f7c1b04a6984f20d761ed835c94b31b7452c4a678f221462532c7d10fa6124a531c3d707b20222530c29d046e0a7a52fc5ab0c65297636e87b694b709e40444a598ada1ee252bc3010111295612c829a94a719643424a518e4e1a1a527c6590d1529363c687f094970f9c1b04a49896212bc3f54a4784fa0a6a522c7cf0fd5290e2288540948310c43454a3f84ea0cec1b14a3d8faa0e0251dc64d0d7219d251cc3d5102128de1d18406946b0f340444a3384f20f441b24a3184ea0cec1ae4a2f8c9a19d2516c2fb1457071c0444a29864209e414e4a2786420222512c4eb0a31288e2418481094e1112510c7910cba280c28d4a1f89ba141250ec38b1251286e22886ae90eb23ac43a4a198f06141250bc7d5142b1c9c3f64a138dae1eda508c25f0db60a62507c56301d60582506c5ad0a11282e36d829a9413097c48c4a07904a1ee2502c56d0ac625b2501c0eb001d280627680d293ff24ac49d8827127121ae474886a93fb1b643d949fb839e06124fcc54b0f6927de1dd880093eb1cfc39b89f38102122c42b89f191d622ea4f7c35f06c6074409549ed8f22142c34549eb8ba614624f4c5df0fdd279e3e787ec93cb1b2c3d949e38aca1eda4f0c4e90a81277e2d681f10c5d27763ea879693b7196436786ac93b3072c064812893af17cc31749d58bd61ff24e9c4e90a7d27462ef87f0939f13ac3cb49cd839a16624e5c6fd0fd92726274853c938f03ac2768518938b092c14f49c3843602224e0c4dd0b72140a4dfc039029126f6040804110aa23a442549bb80ce0b924dcc8b710bf0204424885e936f08fc14149b584ce0a624d9c4130a0926c617282e104720b0a4d7c5650f6926b62798796907f001c040883b11d6215a41ec007107e20f24d5c101069d26a6041808507d1269e003848b107a239c45e45e9892217a24d2c29f046e0a0a423c0071092211a4d1c17b0709224642a88e91121268610a82050111267e11c800e933b1eac0868528933717342f08492933309b439f8698932f04442fa83af132b149c3c3834e9327130c2d88632932316842f6862e931f10c428b498d86d624e24c5c36911dd) (ReplayFast.packedGroup 6 0x32bc660870b117533c606c8103028933be2f5880099db1e744024ceb98ce2462674c79f124d339e1e183c110ad33960f7863298ff1dcc63f84cb10ad338e66485030b7f23442df4ce1907620f442b873b1179337e2ce862e99bb126424b8508913f001c44f4cdb918220e442388a919b30cd460e842699af130c2d4862a91a3140c24e85048b7f210c46885be919f332442a8383119e23642ff84dd143e140c24e85be99ab064c2814cd3999217fa668c93d103a24aa667c7270fe133363e481b5077e0512665c1e1037a0512664c4df0af6140a663c4df0b3a17bc2c243bf8f9206f41df41b5836606d440041ff90f607fa662c7c90bee0efa63fc7730ed6130c63f43bd8f920ef4661c7410ffd33066578677084222ea545ca8b0d1932fe39a86ac997b1c2c45e4cbb8756200265cc3ab191131e62b38c78996f1b5c2aa87b6996b1cf43d087fc9967030c07d4cb18c621d943ba4caf8dfe193c3394cad89be16742814cab8e7232a637f876a877f0efc4004ca7882612ea652c42d0d9a1a12651c06b136132863e8871f0fe1327e208840b07a62cd2649cc930a81327622387350d55326e1d983b510893266392871f0925325e3e483ab14dd325637687549927049c30d853c9923037c2d68502991f03343cb4c8d8f9229ba645c6590d961a1a644c7c918ed321e17e8754990b16742d488c0990712f43224c81898e12fc6374c7f8e7222ea63ec6590ee61dc437e87350d0a1aac2098c7b888e118a537c7a314dd31e636887b698ef1e8439e87fe98eb2114459844c98e7193434d4c71839a07542cc4c6f8bde17dc4f94c6d83ea052a635c4e1020a02fa634c4e10a05319e39587230925318e3868b0e9013150c2a0880918c531962aa87b098c71e443554c6182022a6a62fc4c313e531762f584470a85316e22886ab18b31e4429e4c578dfa1dca62ac45108f92a662f58a9898a71fbc3f987d10fa631463958492989f107428449b99372113a626c3150ee5312662489010712241a625c4b1088131261c583951235311e3d2834c988b072c064812e9887019c16d4c418f1a146261fc85f11b930f63a5865f0df530ee19c825704ea0d8c1af811d07b6022402783250529306e07581191836056c5348c39809e022261bc323080d30d61568bf7092530ce1a08c3197ae124a617c7df0b3130b632d879691a70d044694c2b82f61f7c56c428f851e0d7a614c4b509621472613c7df11b60e02612c17307ba0df2611c33907be1f6c1bf4c21808a02ca18fc31f064e304260fc64f0f113076328878894030d045004c1b868213b408b817d01a5304651a808902e60df2470c58d0fbe23845abc33f070923ae3c6851a91d305940ad854d025d239e3ca851c91c31f7c00788db06820e1246dc181001d234e19f800e84a720dc41e887d117a1c5412946558f521952466c7ab1821232e3e98b568a1f00cc28748a78612306a450c8a7114122564538894911b229c4464883914e220a43cc8a710f121ce453887290d3229c4344851914e2142040c8db0101001e46d8006916b236c45a484191c22102273c8e709cd2226473888890ff239c43f486f91ce21ba432c8e710c922ce47388b2917723ac45d483b91d620ea455c8eb11552266475889890c723ac431485591d22152442c8e9110922be47488d290bb23a445744e79196139a42cc8cd09cd020642e808090ab2154040484590b20202003c845000d210642080069837202c60cc6ed0ead195620a8654952f0ce454b49978f56265a554c7df1551305e19c836093331ea44cc46898d9e1a225abc4eb16ad2ad62b18ab495c71c8c5714ab18d722ac2543c339150d29a619c8a6895370cbc54d4c0b87be302a4dbc2ff136d2e0e1818b82982b1cf43268698982711443554c1189ba303e0868526969b11445a6438387060202606c735102d302e3ed881690b7216c1e24a4f8d9e293a4f8c6590d0d122e24589f111a930264758021107720ec0034c07808a0a52602c6fd17fd300e39a8698980317ac40b4bff8b561f9a516c0ad145929b61928a6c97fb19741244bfb824a0d825fcc2ad06fd2fde3ee837e97eb0c940444bf389a619025f8c37905b52fbe024816297db0ca45d24beb8bd614f25f4c12706c12f9e3c788128b17162c2c3881297cb12d425b82e097c72e84409827917c31e3c1af4bdf8aa614fa5eec1210a852f6e3c8878d0df52f6619c8bd78fba0ac41bf4bd58f7a1f9a5e9c24304821e5a5e8c04f02b52f3e1918410979b17f42fc89f2979713f4280487b90f602020fdc08103f621ee42a88e910f522962288542878f0f1c42dc8a501010e0e470885a86fb0e0c3c7837c9793111c23f49518b1616341c0494d929a25442f9894a978f019c0d14bc584ba0a7a5e1c44509092f061d1840c977f07642064bbd82020d4227ec78309fa19d25ddc11b0a7d2ee612f8a4e8d13097c32c8688976f0d841af811d14b52ed65d2835e976709e41af4bb18dda124a5d7c03101f92eb62c485870a792eae080852693ab1cd44ea4ba980aa05925d3c40b082207445134ba587a60f440444ba38652289a5d0c81510261e3c37a835f04fa1d525cfc3e507ce02225cec12102c52e6e2248b8c9733013c05945e9891e17a25cbc65b0d0d2e5619c838097271dfc2804b91865202225c7c447171b13742944b8b8052)) (q (ReplayFast.packedGroup 6 0xc2474186af08a639ec2b6829b053a37d44f74e839b3609f47414e8784fa1b4c6fb86ad08a61e4c2b689ee84cb008c36987b704fa0024006833d06c60d7c0e88e871bee1ab473d865905360a7413282fb17e93a1e13e80cd1b353a164958abf873224ea066c33d06be0c244058363019a3a0c55f8756804709f40118b1b867a2c6a011c6d30f6e3a046cd827d00460a6c14e8a9d04fa3a0c357853506c60d946fac33b0672100c0078df504ba020c1954e838f26197c1af880b0ead3a0613e86d31bee1ab429a879306c539fe13088a784b2003a011c6d30f6e366c13e8e7d0a6a0d8c1b2879306761ab400788a710160c24013804500460a5c5d2875706561bdc1714e7d84fa1b4c6fb86af0f2619841b1835f001e07441848045011139ee23884529cf311243d185f30d2e1df43fe4e778f320ec44004acd83862b3273ac6d508a21ac2739c7df092539c61808305049139be27980c30b3139b65a487e69cd71414734c7830ce1399e3c286729ccb16842f7862e9cc713143154d1d8c9e3472730c32906422e940448e5f823a0d9272ec119141d396e090854d13c139662d08e578bde18aa72ac41b1615394e41b8e5191521092727c70d1235393608e81629c9705940e281609c930bb417486989c8b084c7224e47888e370a722c2030111390e04a80970ee522e651c83d5081610245f388b89b1f161c2c58d8f101d390604b80930c6138fe39c876e9c7b13144de4e3b8a961eda71cc4e90a96146271bc81f0f6138d619483211042298c2058acf102620543eb8d9b0ea938ce39c8c5e9c630a7414b8027167e015a713c54b13f22d743db88210da611547134e2f8f52043422485290f0e0d422a1c60b0a7a150c3c684f102520744409480988a22022716c1f71c5716ac3174e298f0e14a2713c4e90a9635844f08dd503a614642c3861a9c4b1ea40868b9a9c47051c710c0d901c220ea70fc3a303b2101a70ec6cb0f6d386e41089ae9c33074c0974e1790421ed270ac5f50bda27ca5f3c1c503922f9a709cddf0ce138462fc87a31c1f1cf43fe4e0d8766382e1da89f29c13147c28c84331c0f13b40074e058e821ce44f94e03804a00c414d4e01805200d414d4dff8db2097c14b4dfd898a1afc5464dfb81da37e607a800e9bef1b4c3584df5901637ce18483ea9be3099c34e4def8e122ffa193c6d90646097c14f83270d1e00a402b4ded882a118a6f5c709168937a62b58dca9bcf1afc39f87709577196455d4de58d7e11242344de38d6e1e8439e8b2c982b1adc60a4b2f8f461cf45974de18db21eda6efc77d0fcd3776373878897cf2f9c1b04ddb89e2049419e854106c609f422a4dd98fe21e2c3434dd78cba1a2c3438725088137562a0853d03a603040944dd3895e11126e8c6270ee1373e63b877d0d2d2d9e3b28c5f0f8a1ffa0eac5430a822d9c3ca81d517d137361af83a30ee9367e6458d9f0d09017642a885300b9372e36987b69b930594060812e9b8f13143184dc58a6a1aba6d9c7c51b65370e26e85249b8309840074dbf876636f618884009b7722cc65ec6ff197936e627485169b6f1cf463b87750f8a31ba6dac4c50e162a326d9c7c713e536c62f98c6f1372105c2314daf90ae22641d04dad8f061a5a6d5c0f30a3600a40b04da98b9214626d3c6dd08a936963e387fc9b4710cc55c4c5f8996317a6d0c10d167a1e1c2934d9f806a11026cec6dd0f6534a637e8d289b371b4c3d94d99901e17ac3184d978e1a1daa6cac7d31b2717243f74c5398a6246a6c8cd791b06124a6c7c3d70ea936263bf8d369a531fcc3f685cd0bc2362207fc0df160d03e607c800901fd289e6c68d29174a080c51384089b1b084c6c5c329082136263e884929b0f15743da4d85898a07c43194d838fa61fba6c0c7ed0fe61f446bc4d7f904a34d26bec999168d35ee12187b7052e0a6c2b080a900ad35e62e48d669aef07ac0a24d75895e1a3a6b9c819102135c637687ec9adf20643da4d6d8cb21aba6b5c1010bd614fa6b4c7950a31359e2ed84929acb158c28d4d63871a24a26b0c54b1391357617f8d5c97f30cfc5fc4d5f868205dc1c04d5d847e0af2581c2671605356e2258d59916622f26abc1c50251355628b8d538a32354601984428197032c0974d4f91d612bc6204d4d8f021ffa6a5cba506be0d841408ac49a930ae41244d478676351619e800e9a87042c083883e9a830cc4199883a9a7f1094455884c9a7b10c43458d3b8f22146a69cc74f102134de3d185f30ff932763d18525193a1ff269ac5510f6134ce33887830a01312e6458c4b0d1534c626581f514bd1b9637287889a5f1dcc3b589f58996130c4fa4d2d87763232695c8210f6534a65d2840a8da324b436889369a4f0ee41db8844864f0c9c4dd4d25836206f43174c1d866a307219bc33709c21e22691c64f0ce133ce197810919e534863c1869a9a3f038441e4d1d917a346e328883c99fb182c67e4cc39176339c66189f29a3316ac5ea4d178cc209fc3564d15871a24aa689c3bb0ffd34461dd83749a1f02640a54d0d89be14023a2c7450ffd342e0f18109029134262f586f7102d341e39c87fe8b7b22fc2de4d0587aa0d82681c5b51a031c3c3f34cff837606dc1ba4cfd8a9e190a67dc7370d2d33e632e800e99ef1dfc3e587cd11a2230267ac06d006d33ce1dc834e9983) (ReplayFast.packedGroup 6 0x18e40e38a631b1a3a1c6c784929d0f12d424886ed0bca203c4fc8618851f0a3c4774a0182ee2802612cac7087a309432d89698bba172c249428f90420e1c49689690db2206449d89350da624dc690892f1d0e3a9407a8ea11256358c1cb87db07be0ce41c0891917b20a3c0bd8a9704ba019c2498439006d3a964958e918732240a743c821070e24b44b486d9103224ec49a86d3126e34844978ea10f5e3a4419e84ed1d2e030474383609d2f146c28c84af08853a4640c882112763a840078cb71d0f0f7c73ecd1512510cae14b80a9065537ae13c83e506bd348635b8dea92d325a46904e37852e009c14e4d21904224aa4b4c7b7103e24cc40c838703ee24b449d84c512d2152c52f892e92d3208440c893b1d4225a46904b3786762cda6e6c325008a2f12690c819127620847508d6307321f6c19c838112060d840bb8e90996f0cec5784c25958e03d4503c7910a3911c66908528870f1b7423883870f66268e40c893c870f11c436e893b127a25541c3893292ab159c71b43879d8e23bc4aa8b5d125e16ac238893d0dba1484695892b12d2268c1c385eb1d51268e3f386fd0e221c246b18399123224d43ed8903152e097c19289ba870f1eec3e1881712520ce41af836104fa09e475687550dee0e1a4b4c3df1ac5255623886dd1d763a82238c6dd12d21ef449d8471164a3a82238c8ef0dba25a43de893b140e24cc59f89310be61f2449487bb0fea0ce45ae8b250f6e24bc49581f70c5e166c2d689030fe22a9c612808500a611c405880ad014606b40d480c301f63a1c0198ecc88e31fc436e87b30672281c4998b3f126211c4530893712aa24d43938ca119320af44d14c258dba1ecc5928339140e24cc59f89310be62a5c65b8471126e255439e89351b9a328413c8275057a30940444cb786560bec5d94b9186720d84756838092d323bc4b48ea11dc62cfc4988b9116ba24ba5c8cecf1d5d25a64b48ec69497013421a847e92d336744778ee316ba25a449786dd0f6e17cc49581f7172218bc2cd85ad1206292c290827d1dba1cd4743833d06be0d8c5168ead0182069a5c8cb3f126211c4525c93712d71cf469b49699dc61b74592896914962e44757896b196e097c5ae8e7c996f351c36e82971d2e09d4752800e92d725ac7574b918dba013414f825d12f9292e36e8b25064625f649d896b872224624b4c92906720f241af8d9d0dba2c945ae8ee3149625ac65b8be9172225f44b78ec91dc225a25c8c279172125f64be89351dc23ba619c83c916a70d7c4c0c27d126d25f619c83c906be09e413e86dd164a2604044897d06523a5a4b5cee306720f241b08ead06be09d413c827d04ce2d744778a4b06fa2d4c15e8323080e07147578eeb12d63ba40444eeb9d9e25d4770808912e63ba612f8e969d5b03247484e7d8c423ab24b5c96512d239f44b54ee786be0a740298ba49dcb39fc14d4ee39d6224ca765c33907920d841af827904ea3b2c1918329011230440e58b5305793ac636e8eb09dc31cf43848edf8d6e1daa76ec7a30ff927562288c1313aa14f276dc72705793b660268ed784c20a7a76ac4ab09b1281e2b38a069da71ef463b4ed18b5617cc3de87e70c561d7469b4ecf8be63aa2766c45708fd3aa626e8e2b027a2d2a751c4b1088925562f98e7d0e7a099c6e6491f92aa0c5448f4a4b9d5236747518a4a9d9739142034ec996ba11c44b54e7d8e7a1e8c74e44718dba1edc13e829d08e21ac40668e7c92fb1cf43d0835f06c2099c11b8ec9001e098474e897c9d93040409289791d6717cc4024ea396ba24bc3d68ea3127627fc40c882507f20c5459f893d12662464498825d04ae17cc3d184dd001e149c19e810106c609f455989369d473a8c49e882107f624aa751c7e10dba1fd475983f11d453ace5ae892f125620ac49985ab1d663b1e59f89309d8b286c49b4ea99b3a3a84410893d105624cc4c587ad13fe29742b08555125e3aa44984ec381da240a760c3bb19113afe18082bc9d7b0f242044ebb9a5624f275cc7091d693ade3d28ce710ae17dc4004eb58c9a1adc3394eb38f7a3aca754c7bd1d513ace69b875f0fcd3a9e3848bd494971b74753830d1d2e0a5c14f8a4b0f6e159c0268ea104ea09e4044800f02460cf41b083a307ba2cfc49489310f9229bc4994ea38f6e3a8c3d94eb18ace1eda753ca4b1d4e3aba74fc7a3021a3a7a757c6dd164a24ea753c6dd1d4e1eca74dc33d1d353ab649789331d5737bc49a4ea98b563aa260ac7a118293a9e3de882b16ba24bc49985ab1d4e24c4754c5f317fe1d9c3154ea78f7a32dc49a87090fcd3a9613c8e9b974a3a6a525cd9d149624f2751c5671061292e36e830d053e013414b8e9710423a8413c8a4b01113a864c5892a949709d46a282751496048c0074e9b9d36022274fc32f07760d5274ec64d0d6e1a6274dc12306c1262e4c589269d33015414f4e978dba3a56029829e9d27317c3b286ea9d23072c0954e8f8d5a11bc3594e8d81e2158c28f4e8b8c0e1f644094e89867609fc1b14df580521112132c33b001d02a614b80a90535008e13e86d30f5a366c3db802304ca3a1c6fa835f06ca1e4c19d83390d5e003c49484531cf615b45ae8c7905360a7454e812b04ba020c19583f110422b4c499893d123224d449789ff0f921c345ff4df58da61edc7438d9b04fa))) (q (q (ReplayFast.packedGroup 6 0xa431087f50262116409e892f00ca07640f181eb028207d409c8903146e1a447658bb50dfa30642ef8b630fe224d436f87d114ca1c345928919064601cc4d84c19927620b43888bcf979e24625b1c5df0fe2299421b8b63151603d407688a6976b24e436484c5151928de22c87f5126e09f47658929146e24d43678659176a2c9460c86ac946f1f2436484c50f320ef42358469082e26e42f98d370a4e138c7024065898a18843fa8065127620b431985b3144e240a032c1311272019449b827d098a11643108a370dfa2ed449a870d12320c8c319859b0fe21fcc3c78a7f0fa229941af8ba507a2328a5dac27d0d9e19646b68ac115c2114c58d800e946f1b2451b8447098a11a423186330c621da401e849d0bde29362fb8e04946f24dc13e86c9098a35b449a86310ed217dc39a87390e821acc6d8879301162ed2032c9390d92131422c8edd00ca24c209fc43d0d1a2a2c32d8d7880cb13a434884550e7a18cc3188a8d0ee217ac37e830d1d761514093859b0c4204fc48185b312761fc43dd8a6518ee0e8c65b8407001e088421c8065015e12ea09fc6910fea3b2c4948c89074632dc2038409001e391441680f5164a2d8c21e86de827b0dc449c86c9098a11640148621026213dc2bb813f126204f43488a8d08aa1bf451b8a5f0c6618c449d859b0bd6293429e4a37898a0dc449c86c900520dbc495862108b204c427b8577027e24c409e873d0ee20c340ec81eb12063b2c4948a37191104fe3cc85f3100a04e46e3413d926e09f426284590a42376c7728447089e22c46b68935083604f423585a90b3a04fc45d86ff1cd535b63678d6c9dcb11a42318039083624d43678ee49caf1f4438f87ec9b6b1ef42d7859f1c0a1ff209ec13d0c6526ce325878313661a2a6cfc79315752c96514827906422c9401382969aa30f243ea8ef0989719643558afb091e1bb46cf4b25810a015c5144abb974a2fa404443f98152015c14d43719aa21164014813115760dc435a86bf0d8a38ec49b893504fa196475489fd15c2033473f8c4a86e30dc449a83f90c9a1e8439e869904ce04c40148d511576131422c86210fea2c944978eeb01fe36d449d8903192624ac65c892906720ffc1af86390746022463b877501161f1463783110ee10ffe19c827907b60d7a1fcc371126a04c40148d51157613143d689370da63aa471d8735125e3bac3d987710ed227fc18883f906320ffc37f870b18de32c255dc4591262114c76e89370da609f46cd86b10d5e03343c989ee86e3354422c80290db20dc449884531dba2aec49b48978b361fc21b8c6d91c7624bc4fe8d51098a1eb41b889ff1276225c72b8727189a246277ac3891251395e6a884c508b200a472b8a8d126d3a063ea87f09caf37844fe86d91cad225e01489fd0db237846a884590dfa225c49b8e5784fa3a0432c8ac115c2033400748978dfa27f43d686d91c7624bc1b889ff03ee24ec6a884c50e7a18cc2cd88971232376618a8770912f097c6ec4371805227f46a884c50f5a0d1431087f50fc216ac4188d1907e21c043878371112e395c45d4ef186722b6475683609c4f173464c4dff8f2a14f26a8c131070e24b2649c827144d2c9671d84e90a961b6436984551ac2324c24685871c72354428b402982621bd41c3802912591bd649c836d124d00a622c81311d4218847788b251276249c0148dff125e389c49884530dea24d438487bd0dea24d436285f30f4a1ff439a86ab1bee192c3c882430ce2104c3f3859b0b663bd428e8ef79bf2240a77ac59b0b663a7e761851c8deb1fd432c8ac70d5e2bec355826704ee003c37a8e9f09da1e5c779c341125137fe3de8eeb0b5624d43f386fd0e222824645402982623a847788b251276116449b8edd126238ec4978eeb1a3224d437e871112320c8c12f8dff0d0e1a3c14f82430052015c04282829de31b4c49b8edd12621b643d6813113163a8431089351c4e24bc77580ff13fe240c6c68eed074628d4777cc8912513bb6204840b06423912775c7bd1bdd3b8e4988edd8d7e1cf473c4ecf801600947018033053e1a2c17c865905053b3633082770d59312e32c8c4a9d9305dc4814c738d7631ca59bc00d166d3b1e1cb892a9d7713c409285449d5f0e5c48c4ea99d021eda263c4c703f218ca752c4c70c612ce635d864d16713a1e20b841f134d38d62f98a6f0efe149231cc36303a20d7a09ec13d16090a3e14789fd126a38d475086391c6a0a3c3da8e870aba1c243d986b5070e24b449984c50ed21cd468a89290fb60f7c4084e87870e24b41478639125e1c243d986b51b362d1449b4e358c720a3c71a42a38e6e0a8c3754e359d0e38d4481841108120f5c7224e87872624a41e78e350811364e4fe89349b1f0e444944639851e27f449a86391276363c7504d718f9e204c40783091ae1363e1478d9b11de0e1c6c787b50f661ad44968937126215442a58933125e131420d846b027e364c37e8b449b271f3c3f5859b1609363e6c7828f1b361f3c409880f07ca35c26c7c387051e14844968d9b126e11243d3864d0f6a1ecc35a8e871b1e099c34d4d8f8f9e363c6c94e878bd611243d3855d1b8624ba6c9c5711b2618626c7c3e703a60d9231cc28f0c7224ea6b8cd710ea9298e19e812a93cf01840d146398f9e366c3da8e3513ce1fbc2088409096a) (ReplayFast.packedGroup 6 0x24dc4e7cdb112650cae16c87d5067e124c0bd85cd070a1fc411f82b306561cc23a6c93b0faa0cfc005800d05b23bb46c6897f0cba096436c87970d0e1c9438f8493139e1d3461a8b1101f536363ea833f001a20647918f330fda1fbc2e68d8d09253bb6333893b0faa0cfc006893d10323c8c79987ed0fde1cc42e68d8d8cc61bb43cb880f09ea14b43da432b84b21b641954b579b1a28d4776474d891a05ec2c48f1e8a5f2d5c33082770da61abc356833f001a24ec3ea87b70f2e366c792852f103227bc553874c9cf718e41ff80889c63159c2a8845296af198413b86d30d5e1ab419f8d2b0f6e3c945ab852f0f2e1f7479d8c55010a38c25abc66104ee1abc356833f08a639ec78d8a61153a08e41948c108e9b198419f878d0fe216242f0849305722d5c37d874d06fe05cc1f6477b837605121a9c78106990d2e1a9877b069529d63d1893085b30b645bf82ad05b229d419f8f3702e60df41c28a2d1ce63cfe25a81a89e7b1e143bb834c97d7378c65a844717d53cee3ee87db0ead315617e875695c3155462a4a75855a0b6412b82e285b3002c53a807305b22b8279cc27716f93cbe156800b14ea3cbc570837d00e605cc79bca6d16fd3cce3ea89e895df096c3948aee9e5f0b647978a2d05f63ccc0e68bf49e6b1ef45374f319e621002799c2ad001629d40d48b570bba124a796c7211e593cc60fb88ee85b30ab40058a75067e01cc0338493146a2a043318b570fba073454b83ed1ce20c2416c86fa9e5f0ab40058a75067e095c5bf8c4300e6124c3318b571ce207340444f2d8e52124a795cc77126d3ca638486769e4f10ac2ee85169e4b15642b684529e4720643e78f218fda12d43f74f1f834e06ac0508076988f0eec6234f1d8e4e1f4c3f84a7582f61f7c4698a7498d30364634475d8f8e17bc3fe875d0c553c6e13b86d504920a5c35683210dee1d5a78cc3cb06f93c4e2ec8f129e2f2c9434b4f15887a239a789cb150fdd3c463638f0f883639aa786c17b03513c2e2d585089e1301b41724f0790020bd43fe4f0587960adc1bf4b578fba2d5a781c2ab05b53c063ef8eff82f60e025fbc6f317ed3bf62e687ee977713c45dd4efb870621c408a487b90a222da0fec87b03f92df619f866104ae2df277cc9690a313bc627489c91baa074c74b800902513aa60538298997f099c65f4e3582f630ba708cb150b921faa661c7a5198517a604285e89af7002c6bd4d498da63aa2635c0d918d51cce3318d488e5f1cbc24787329af708f46bd4dd78f4638d24cac7ab132936863d58da0976b09845da4c358016375a5f3c7c71c212b8619f8c3495a32b445704b2f8d6e2cba1f3c3e717cd31ae1998c6a984f1f7c6134285864a0a125a2c6bb1689292e36d8a4a9db31b6c76c4ee782623a826a4c33f1a91331e3e38cc6994b19646524ee5871a24ea61ec7d7187939ce3ee8e7299f7137c2708847116e23042258cfa9dc7193435d841b0ce93b560248ad3053e0be41414ebf8f9a1e2274ace4b025d3a4e15883849ca310c428d4e498e461fb26bbc10d1aed38ce26286bf08c5376e041804f025e058a6d8cee31259191e3b38e92894f129c26b45e98eaa115426986470c7e08542f44d9f8e461fca16ac063001200d401382cf05aa0e0405984bb033a06126adc53b0a6611f2651c3cb070a08e415e4c2783020d0400680090922309c75f8384980f1afc2248c069833026c04c876e980f36b42944bb58db610d45258ed50d1d29fe13e8d6c94370ca474a46238e4e0b922d0c329180d0dc61e4833906bd0a1612e8c06827b1b5413e84510b421abc19483211b3d01962a2846f0a7d00a61b8802912720dbc3cc892b00ca24b414286230dfa04f44978a7f126a1c3438586ff12320c8c5da85f3164a24c46f189370b4309f436a85a114352ed63fe87750f761dfc3e483a3192224a42038903150e3912592c5f30bde356a53fc9390dfa0a143cc87f502621b6c59289370d7a29fc13382750d321a74325877d088e34dc3fe89310bd63aec5c0800e8c4724b414289390f321fd40988623126a2c9449b86bd14fe1da43b582670986132c34c877d0ca61ff43ff82eb18dd29fe56886db176a29fc007832906423a6a5daccb704b202a45d24ad18db62b42592c6db04fa196456e86ad166e29fc19483210eae3a6c3768e7f0d0d29fe36d8ed91a8a3b9a311c92d050a1b0c311892f0ed60c3453f893704fa1b547738aeb9c6e351a53fc6c30f321da426584c30ed60d143268e9d0d2e2ac47248267045236dc13783a311160d9445a80810202112c2fb88048b431e4c13e86d51dcd0a1639e85a1126e1e4c13e86d50509188e3cc86c309ee24b43b484c30c461ff43be87c50f8e19cc338883900423942311c6270c462c922d0c7350e7a24dc13e86d50d590a161af8bed1dcd05061428406827b1884098813d120607ac0a08a7f126a2c942cd85a10f761fc253fc6db146e2a3c3c58d790fe116866c089390f3218842cd85a10fe229fc532892915d624c42f98d37198a0ef4719863096c71b6c3424b258c5e17ac2f989310a92272422384511bc624da55ec70d061e1daa51bc431144f1b6c55e41418c421fd449d882d07360e4c48c892906463af209ec7f5027a20b4513413d8bbe1fc43c68a6515d610ac59b8dfb0a3904e6076800e80cb0dc449c836f1256)) (q (ReplayFast.packedGroup 6 0x56a677c4f70ade04845d590271fda035481a833919de40de1d58928a06b13dc5d590271fda03542b7812106c20e8c677c45519de40dc2814cef89b61dfc67785449fdb2eac27b856f024211547f6879506721514818c5eb20613fb649c84f70ade04841b1827504ce2eac22a8fed204e003c024815b03b228ac0458937125a1b0481a90378b5a240a81ac62f0c6617ac2f785f7097e151426d850108b61a6c34e86530e8e27ca813c4f70ade048481380e9206703bc132c26506c609d4007502789ee15bc22a9026a06324a465dc7c91975409e090902f0f2a0cf419d83390a8a003c7fe8aa1009201b40ad81ab0402409a817c12106c63fe47f6827502b60124007502d85621bea815c3f70c5d1a4e69b86930f1140a610081a2a04f173430d50258bea14aa811c09303f940862248908a03f20cc3f74bc782ee2f1c044501d86ce08fc1bf501b923240661ca8902a02f17340d350158be633b2809c7ff0eea1ef42f98978975724ac4998bab2023240c5bec27d072a0e2c48c892916fa0ce47b08e7b0232403e142800e97572eac49e4fb184fa3d8408c8e7f20152eae13e8fb1126217cc64b900712521dfc5d58f60a01b24c413e9009125d402e3618934a01317cc6768c9702023d844944fb184fa048458d8fd31ec23a247fe8fb1001d401e2f9827d14de1ff41d1873506be1e4c7d34fb184ba03bc0248fb105293a960f78ea4916b22d444550058c5e12642ce88baa00717cc6e150018be629bc6eb8b190c561f143e3844d092e35627ffc61b0a893abe757893a9ffb24a41c489189797178403781ac960b106c5e58b049ff710742804dab83ca18ba430cd63127520de41b886098ab1abc358865f18a9312e13e8f250da636aa365c6cb18953fe60aa8fee9fef03bc0074ff590663cca7f9c4eb1c693fc60d680370bc210fa1aec28106b93fbe1068a2a9fdb13c409280d315423aea7c4c00d1f1129d653a893c9fc705dc0694ad595aa3f8c4094ad18f2609f45688d469fd71cac1724fe98bc201a40d64fe781de010c106815c9f6709f47d98d4706c52ae621e8ab89fcb09f47304fe38c2e02227f0c27d1cc20a727efc4e90a9a05947eec04900aa3a5a7edc7d90c22205a7ecc7db1abd3f5e21e8fd584c61a327e9c27d06c93f4610c820701113f3e4cd89129f9b046c0b04cf581de33d2528c25f14a129ce2a68a729873057c0b2811f18713f2e10680889ae71f3c6b94fc981de03a40074fc786c60d947e2cfaf1a8d3f0e3a88fa692eb1f6c4ba4fc1981a1dba7dfcb9f176d295613a8a549f7b09840308036844702141114fbb808605927dcc0511f693ede02880889f6b08340b24fb3809209f41b2836315d6380c7d8ca2d02b52b463678ad09f5f01245f78161145a00c414a4fad8ab2372a7d5c12103aa3a0e3db8da78da6369a6d5c6af0d621e4c1af83091d051a8e0908e3b09d2396c6d586a31a8e2b7a4bacb75152d214e42987a10f4625d27d4c7cf1036203a7d3c6b315561ab245cc81d0f9e22e27d2c3250e5626ea62ec10118b93e8e38f868c95d709f45754fa19baa146a7cfc7d718593e763678659158e3e6e6a387969f330f7c19c836692bf1b24361895e92df13dc6bc896e9f2f3e4c3454f2789d215247934f9589e21e5a7c9c43709253e4640e89e89f1f19743cb4f8d886e1ca43474f7b8bba3dea7c5c5c9092529ae19c8a6a9f1309fc4f74f878866147a7c2c7db06721e5a2f4c5e901113e0e58a89e892cf259c2ec890a930706ec0a4485390a6260a7c0c26710d70e8c1b248538f4e25ea02fc05f022a21ac4294ef189d23bc42a0450d8f2214343464f7f8c6615ec3014f6b89d23daa5b5c7db067e2daa7bec1a3035a16340c44f798e523de27bdc0f50872147a7bcc26308761a3a7bbc95109253dd65ec84929ee739fc56d43f98d9e0fe27b8c4b10fe1371628b80330a31352613e8d490da60ce41ff8e831b890fe632c8e7f15a20fe27b7c65919422bea7b6c0ab01620a722c8c5910f2d3dae2a4898e9ed313bc71a4dc59b8a0d8a7b3c03308f93d963ea8cce9ec710c428f498592da244c2ef8984893318bc24c863092df25bc4b489149ec30ce41b14f5f8da6278a7aec82516813d6e19c837e9eb320943da4f5796c218ca7aac01913793d4e2248e329ea3104c23f4f4f86722be2672c4cb19c93d361b68b3c9e9704041b24f49908e22da440c20f186d001e003888104a13d1e02b82949e8b11242924f4380da06aa7a0c4210ce1328e65183809e6f083c2034cd58322335278dc77f19693c2620d8500846b194411a4eed820214aa76fce2110ad3aa608c83629b1b1f543f64c5998b21aca6bdc1f910bd311e12e8f08986b0cbc6234b6d8a9a27223a6c41b0ced14be199810506a10cae2e68492847b1dac323876881f724ec07d892b104e2d5a07dc93b0a5e1d343fa83f10faa0cfc07d87f10bc20cac33182b90df608f41bf40fb8faa03ec48fc8250bb21fba11ec3090eb103ee1f880fb06561c7c19f87d50cc61e5c24886fd05b230d207dc2d90faa0cfc2468f210bc220943f886fd0e4a12e425884ab186a1e5c121823d048e0dfc1c2817301f6145c3d785651af503ee1f8891f0016003436e8b6d01f606b41128a2d1d5130d60068c3516ba2cfc27a4c35986a13a448fc93507e224dc39e8edf062a247c5a2891c986b) (q (ReplayFast.packedGroup 6 0x4bc0448b3f063a3fac21f5071814e249a781c31d1e053dee2f98e629ad735ac4004f2f9e5e1e543c684eb09da003c1bf8f7b0562124a829c37f20a60e12837c49319422482836c66120d70cfc4ee5069927624c43de85f31ced419e2f9836b076239dc3c087c50f8e0d344cb87750c620bcc62f5065869e35ac5bb5063886a1a3a4a6c73d129937b64dc8deca0c31b1420d8462a0bf38146d987fea0bb1dd440087c71c09416e3ba88010e82335c6d950599962100282bcdb30f11415626e84e10225414e0e6818487db0d044d6432b8faa03a41a081771abe0e1415882ab07da068c0d38073065541461a081771d26124a827c5f716ce413617482ed1a9a0d32825c5f313bd1fde32686b91476106c21087f718ed3c5e0fc831308011fde3e287f71e2d41261d88801153e1dd43dd877f0f8a1f1c1a6901f05e6166c315862f0a02125c6bd88c0a07f288c01a84809ff71e043c283310666399c3ff86750dc63a1a5c2c32d0f2a2e141a748a588a22294080903e9e37131c78d8857069e35043c38ffaa08f0bcc1a6503f86960d3c1338781153e1ffc2f5873518b13d0e0778f4299eb012c67a503381d23a5a6bdc1e51af5405e5c987fea0233e4c28e500d805e110a7dcca3b1f713a5e1a0811b1d2d3d267a4844ca0131ef46818e04a0030d0474b43ed838e0fb27fbc84110ce03927fac4970a013c6e2638d2510ae211478d886f0002044a7f8c4211632128433b4fef82f6405a7f1c09b03f93f1e04c903e9f73106c33b8b050cea12842ce877d0c9e194479e88bd0ffe0bcc44482709f6b1cd413386b09f5f400c537844d0f8a1f1c80088b10b5222ea7d5c06d1fe13c6e41d8d4109c20d3c05b8502912f225c3174eb387620eac49f4e9789e23f8a6ebce97006a146a053c0a712793516431886c99eb10d4567c26319e9253634c877d1969029e4a680a71b9624cc053894d1f56297481640a7814e24ca0eacf1b0a4d029e4958939129a029c567893103aa04046eb41d584fa3f4c74483631f5e3512053c1d5205e0754053894d1d653e0612e800e9d6724c42f98937127626144968d631d5e01541ff82d9209a3acc7fb811d1f720222759ca3f209a3fdc0b040a7929a029c8174e0b941e37ce079800e83ab075449549858d82112470541d5930a40440ea4dd78be6149c3bf900696b71b3c73f8a46930b25340ea8acf04fa1f840c58b5b1f8e25dc080811d1d6625b44c280f104463fd453387951f4e37cc1af4b5b84fa403407885df0446299c3ca8fa70c720d7c1848089009e3ed2567c27d1223048458d8fd3147e3ebc00740a7814e03a4819467f80aa10c436d848084872e042208684844703c45ad41d58486075449b89311fde0ce448841d5959e19fc02a8243129a04840ea8163088e088c1338939126e193435c869a84473d841118364959f19fc02a894d209a40cc8238055209a24e4498892f0be64024676827504f20404677800e8cff090c4a6845503aa24e449b892d12621ae422485f31c15090e4a68f811bae090c22b893500aa1b6c52a8483090210d40078d470232058c0578a2a84872534053893500aa04840b18acf044628b433f8ed9141e090a567c0550242058c1b083650f2a351c13c853f159e3b6233fc6db00aa04840b183390faa3d3c5158a2d015e3b6414f848501fa19fc06387969baf253422a81d5126217cc6eb89389f0325348248f81126940ce0909033014d3e0602a904d0db62954007904b01de115c7c0504d823203a40b0504b9f92029a824c94d08aa0754816cdb1126d3bb608c800e9c4f3ff43ea87ef1c4e1fb2705ceed1c152c0e32f902c92231cf474e8b03156524264888edd1211075609081d4a08f03c42ef8c41203d41160dd8526a087165427a50418b36407a814c1732051029e09081d5014e0584820845484870ce409084e91ec2003c12189dca083012c6a340a7824205840af80a7145540fe04e8630a0631e5419c90310a7d337e2f78cde929b253449e4bab84ae29b414a494d9756253449b503d939e24a2111c1c704460faa4e7c38b120525364a6856d0ab2273a81dc04919de0c7412e902784f20a52809c7c90ffd25364a689329f0310d47de8bb494e33fb4538494d929a24aa705c5250efe1e0c4008f810d3533be02480ef204d29c61008088929b24e44a68bab19de29c408081211ff224dc4968931089214aa6ebcdd7126d33be2b1892e94e3253453885f319de24c2538cbab126e25345388cef1baf24b4481893108921b040f88e790e861d1c6eb8b791d4a12647054a71929a33bc2b780f11fda29c47f7c929192e24c2538ca6914e202227f6c04f041a056a677c54d125d253649c8bab126e33bc7f68557205e24c42f9894d020233b24a6c055129a404c0748fef02b5404e2ab901310c140e635c8934a027015453490131fee409e0ad8fcb84023f2a809ca3107461cf48094fed99de13dc5d584550ade048451f8fed0bd6151475d8795001e409c817cabf1205409e077902e9fdb13dc2b78cef10c23d3c1d18b77127533be49c8fed020233bc2ab9015a02a24c27fcc5f312613fb667785571fda3fe44a6c33b067a01544a68ff702b5253619c8557175608341009035126e0e8c8138cb9129940d652d8364a04f1cf43ba4fed8aae01541b182751fda3fe649885f313be240a7f6cff91f92) (ReplayFast.packedGroup 6 0x16ac1b78dcf20222d9e6d58b669f7317847dc45bf8b7e2d2202ec3190801004e009805c88cb119423586c1089d314e3f787d518a53b6e3bf8ff515431f243e287c70742094e45088c081f7407c4998ffb0002094c1d183b10756249c49483390faa0dfc1b083ff196e0e040e580c915423ab4290887301f6240c0c28ad701fe12447408edb126903ee29088731e3603ec48c8c63126940ae2d681f720962c744394f9592320c54200425392663fec80f8f950b3a16a401481f7196103ee36c87e101f63da41294f9583ee18bc58e85f310e536be0fb84011b7e0c546d742538faa32643f885e10926196c129800f06823e5280fc9331ff607dc49c836f19be3b5465883ab1252405e3ea904120230ed41d881f706de36fc317863318d22c742f984cb193621bc08a8149028a00544de4cb188020c646584f698b9a3da27fdc00111dd319636e8c649fef38143b44feb85e21a627dcc7250fe13ebe41c884a9f571f543f74a4d8ffe29344004fa39c8205227bac03905313d0e39182b105b93c362e68f0c9e371f547428339070205ec7ba4f178842142276ac5a9098618ca658cdbf0802417c2fb8cb09d2f0a0c14c4e858bc23a0e39587f096cf2d9c3ff4ce38efe1f146714e278f8e17bc4004dcf8f8e17bc81588009b531b5c3478687086a33e26a9c78d0fbe1f748084001800224f2690c0f314412ade3698ab699032e34458844c959f002c5674b4f8e7a373a594c77f11a236ca000c00112652b3e36c8ed4928b196c7d142538cb61c7c5c04001800224aa053c4eb1b5100064a28001014e094c59489a5906227e2129c945014e26940538001128a2b3c4938939131a24ec1d88399120603c43de84e9072e358c7578e9705b2003c008804904ba01b455c8037126a104c219892d0d8e39dc2f790650ffe1e1419883331ff62a8c1298670959f15344d2cacf124d251600080a7128a15947af8e83165a26948164909921224324a2c001128a240c50e83950faa246480f85c90bb6124c39188331b19251641985df01e227a43f9878d0fa61f4461484929287251476e8942934b159402a86dd169e120c21589a4965b3a0c2748b3f1ac227846f081d30c3612342e483139aa636e2000c92f12560c4c0008b2d10622962596c0a700020c4c5968de1127624b449a8dcb1a4224da596c5591653249c1d8893b1e6a24c2189c001014e3a14495892706262b3e834893886273abc4c68131127624e448185ab0626358c3c3833320660b64280800f1e36104c0248acf1269000649780011255269626c8085016226947b64a998d8a1c34538c4c5189921ce4988b3f1259000683883b1000221cc0f885ad14e2372c49b8a99167e2a9658e892c94e31564825893090e741c41d88001014e21cc6e58937120629c454ccab3126129c659f8de1125a24d45a2870d123229c465c892894e341cc16c800f04ba3faa439c3b10ab215b4792893110e6227e3dd8a6e90e724c42f9892d205a131436986cb126a106c362862b0b361fc437e87750e6a1aac32586708fef05ec2e68f42800324bc000892a86a71ae4596431396523202000d071131a0c4c3f080a7026224e459489311c4e0b141a985ad120629c449a800106620ccc19789290656004444f83a0800324c41d8834d069e040454c8c8510e6220c78b811320aa001400080b704a2141420d892d154a17ac3fb8fae954b1dd41798aa49e2f01fc2fb8aa495331f143278e7715321e221a9c98d076236ac1a9893519021e041998a9f0ffe3c6c2f781f116cd32061d8843f1b560d347d581f11cca1004640863286a726346d583b114e2412448185ef03e210045b386330ffe32041a94e279e2e389a7d7c8a5126d3c5e2cd901f0faa3ff2713c5210762263448c8f17072a04c46d58fab06663c6c71389349f570d3480b834e9e371e1c19885030a02108c7fb4e27a03620cc7134dab8bee36aa5b3c4010c660bb45b34c8185d22d9a594c3b10be6419c4cb81f920b52a966428d7b20b110fe0fc8401013a18ca189c92f125624e4838836b165241c41d8836b0626240c0f885ad13be100466f904f0c650c4e2ab892d0a4241c41d8836b0626029c0988a71126a106c7dc824b154a24a4195804901de3eac0aa843e954b1b1c20d83b106d61f2461a8cc51cee1ffc11482f315463c6c6408c8508d62a9442f432b85b20cac0074a718e4e41d42f08a6514e10c4e838898d20e20c4c594c56f08b224c41d885f31f5e400c3ba8a9f0d2a0d32189d0710aae24e41898521076204c483d8919125a24d420d8fb9049a093c59484e1016e141283dc3b1069e2a7c2f78785123224b449a8ffb0d8e106c83cc2cb0ce13fee49689350d8e3fea189d01b0a4204c40c590790626166c80f9075098f1f4c64c4313876234941899017069a1e1c19883330a02140c00f8b28862707e426384010626247280bd0170a061dfc82a87ff10e20bcc1c15017816e044c436887110c60e0c07282f3003e405a83cc3b10a422a6c1a5834f0f020cc454f87ff0bee0bcc49481310faa407c2cd8f1b125910fe12e804900da00dc21f8faa9653211c420883b10e2044c03f807d1a4a3adc3e28c8494e320cc50a443f94e210fc18e8b28a0ef097414c507590661fca7dcc6c71f7141ce278811b0f6e369c2a04feb9bc20124077806d1c9605940b08037041a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ef41168b0318f20e5c5a08b770ffe340c39a87390e82338c68b80d901c23cac5e689311afe099c13e892706960d341988b469aff39d44ed895f125a24d420d8709161e19c432880069a2f332c66489f299c707cc02e4c79875624a45a083b1074631e435e86c30d92249c49b8935125a0ce413e8a7f15ba0d9c223893102022e3263cc39707320ec41d187bd0fea05c41f8882f01f6240c48c892707ea2f6419c8f010926175c3fa8b27126e1d4c39e8cb50ee217ac25e8645040a2684536827905560c2a5a0c17112712c0e5a088ef10c203ec1cc87bd18ee1ffc1cb87351206246449b821105b23f24509859b0b8e175c3f384930dfa1f745814b4187460ec41cc80fb072e249c4308a2b867223bc481891904223c0461d8bd91f9228aa2dfc7c50f8e16fa467c7ff10021d0446745bf8efe16fa515ca130bae124a38ac5b50e2927964f2893682e305c45a08a2b01f526b63ef800f11a626b2515c4f70fea28ac49b4171968203ec0b8882513f92446796868f1b5210b41fd417181f62d044888171125924465a080fb122215446f04c559e5a1a1a488cc55122224c47128926922324c422c86911dca24a419c893b0f7a244262acb4101f631544774b41926a31e45a080fb045a37a409888250fea24dc36980cd1afe249c49883b1021a338c54d892899c7338c68b8903062a07a42004b4198f203ec4128b411d613b8637786649d6303ec7588daf125931e663c88609bd323bc6f4893698f324d463c893a9db719c469186511e7a39ee45d8e69910e09c2526c1e1149938c620d8b0f08d619c4735803b0ca203640034c7981f638c41cc8eaf126e240c63c8d9b1b9624b42a8863d0c6e106c4988a1309ba03542824e319da637de1fa8ee09bb30e6475788ef120615ac16c82111f92059450980491316003a66fcc4915e629943f78cdf0fd92bce2ea8af29b9f338c80c8d169b5f2cbc4984d1792320dcc3ea8d8d18a63c8466fc72319bd338e2ec8faa99bf17142494bc3808602ca5b3c17703512c7e4d081a8945738740b88e310d95284e16c81ad034e01b40bb800e931b23742ff498b8b8e175c1fdd0510fba124a0b8c5671425048e091817101a508b61168edb045a04c407d8387125a0fec49d88251682366c4fe8931126e2cbc49a43fb87e208b40988ee701f61fd4066822d07e23b9c1fd83391ac50fee1f8822d126e1ef409883871dce03ec1fd89351bc21544498891196ce2c7c63b422d845a244407d822d131a37a44c545079cd2141a4c6c22d19be24464c68926845b0fcc07d87f509ee23bc6e78a2b04fa08b449685690daa015414e8911023204745ad8bc30242345a5e1c0550ad22f0a488cfd3145a058a116c27d19c62444671845904fa03ec498845309ba29fc49a841b0d8e2c2406a822d0f9224a419c83ff1cf6270c6cbc04f02c9338e22c827d01f6154c498845309ba29fc49a895f08362c24116877d0f9219c4494870d06723d8473d891902320a1461d800e845b1ffc39a8fa70c961e24338867501761c34116801d000d32c618a8d96945723bc1f980fb1b5e24b42b48055196204840b182090436270c81a8a2b04f23f12658c0fb126e188427b84570e7a31dc76987c912521dd41ff8cb1197e003400580d501fa062c6714daf9b9e24dc47783f301f6116436084551bee37644988121162640c451f84f1001e36bc1b14df79b9e1b0447783f301f6154c4988dd988922d3a6e7c8ef1bb2373a5e1ca9d0eae32fc044848f1c06134c5e14d1780aa09f436a829d1f4e345c3c9800f06be380c17d8cbe9bb303ec6f489389b9f337c49c4daf84f2270c5f74cdf91de03ec2b58f59127624dc1f98ed2997f15a44e1815f02ca04747db4c558ad637825eec55317b927be26e8f4487f70fec77040cd9b3609f43698dcb0aa238c46fb8c55019a2bac4f74be788921cf435f8be70ee21dac34b849b0992194c4f94cb1938615a402a8e4d02ca058c04480c109a63d9c0074c9b81860e025b3c9370b072e6c496416f8b0613840b74aa1896200da07dc0fb126529360f9885684ab30d465f87fe81f71fd41f8800101f6373c4778ff504aa07dc66f8cb101be03640708b67000e16a427d822d045e2a843c442558fea0fc46e7893b075624a400088ef04aa405c49c48738faa0ce41c08bd90faa05ec54b8fa5092509561f887f500023fd44778dcf127603ec12a8cdf0fea0fc40008dcf127623bc07d82551fea21cc49487c91ff521ce3fa83f101f600044778ff51b9e24ec12a902b06e621cc2ce85a903ee10045508319149921ce0fb8dab00ba36ba12ac3b1124e0eac494833907460d7c13e89370e7a0d841ff87d511de0e040e58ead0112148404588731936131435f887f1bb232dc19c83610faa0e04064800f0022246412a8f1b01fe240a76dc36f1271337e0fb82c708012d9e5b38edb0c6532c60fb8cdf208216a4658504196922d9a7fdc8010bde07dc76a8cb09b9f0fc43fa800111de07dc2d587bd208224e41b78bd51b56373c3198b6707663fea827c1f71639412e0178440a08316ac820901ea0933c0424950418fc240b63fa83f1106227f27fac02911dd03ee3fa83f11fea03ec49d85ab106227f480fcea71269404627881250a7d3fd607d80011fe92d9e40085ef16cd1c5638a87e69ff71c0462f4ff591de24ec49c81f70f7a) (ReplayFast.packedGroup 6 0x353459e43bf88a2153c62c432b81a2410a116c00502621fd41f88b030f421e943cc8939124e24dc6cd80cd106106c60929000800b1fd400287a10f3206c447741ed9896372a0d8c939126e3eb453a418f9f6e11f2002c1ed160605c477a8939145608b446181ed160603ec310818f120617ec1958ffd0bb224a419787c9186a2a6c1de88010ffe3cac1338101077e17ac39a89c3126a001418c840103621bf43f8878b0f1a2f7c7d3432b960607b40b88ef511fa23b419586bd0d8623ec4e188f8865707b447985bf11e20cbc0b888fd045a2c0c46180fb0c42063c4818ef511da176461a8a9b077a32e413383bf11f6270c47c8523063210040d886fd0fe21e2c45241ed91de1fd407d8171160616fc49c83f111ea08442ec832b0d6a1af436186c91cf607b43ea89231242247465f890e9cf7176410887d5058a24dc49a892d15ae32fe7dc80551fde3c347e480ef04b209dc03b80a305310cae58188f501f6176447785fb0fea08b446185bf031e1f5431083f1197e08441954cbf862a10045af81b10e821daa47ac18f1205148e36180058102217c1c1888b11ba21c4291905504e20014114823102263fc482b48a59fc6408c3b887350d5a1acc36a844708d223d20d8c1b11fc61dca2fdc5bf124d0cae48189190bb207b619580ef142506c60d881b50f020d3a0c7c18f143906de0dc81b7153e0d3a0c8c5a50b6e417a0c7cb410b7e230c11688ef031e10040f68190831f0e5458180fb045a0c3418888a5145632fc0c780db01c6249c0ee8a9f10021dd41a6877d0ebe19cc283c229000d07760de81dd069e1c2c21087850ce1063e07d8b03072a0c3465f822d145622941fe83110a0e16dc0c7892703ba2a7c3ba81c1069a1cd439e875f0222099c49b8f0f0bf624c265fc7d51d622462283c22d160628ac1888507124e07745a4880097bb24dc2fdce75125907762fd81bd069e0d2c3c083310ffe31dc39c8e7a83232d041ca80fb0c42230c581822d080206440c981dd14562c8465f874117b932fe5908bdd0e7a32fc48c8937138624d265fcb210a0e217c82e88dd19a52f763ba87ff0ed61dc43e287c70936122c2ff450788421c2c2834a2b96ea2462452cb03062a0c4418c80fb045a249c48c8b750c42217c46e8523126e270c49a88a510021dd482e877d0ebe3d02452c621145622943e387650ffd22962f5862110be23742918937145617e449889b90aa62294830892c9457217c46e905f0bfe16dc2108b188a471cf42918c7693871b3c5ee45bf8b7e23bc4e180fb0c42230c5818171045a24e449489031ffa1f242ec8b75077a20043ff8f2b0e6a1ce413e8a2b06321d7c5f38553024240c41b14be793b624d44988fa7179a192c7a04a2b945610025bac6b50d7a1b0c5f34a2b8f920ef43ff8f2b036a1cd47f187730dfa1fc413e878b0f1e2b7c7d345bf845a03ec0b88b03118623bc4e1893914560f741ed8b75062a1004044804f0b7e1ad435e89371f62291a2dfc8ef160603ec0b888c3138624e451583dd07b60224027808b03b22dd419c86210b7e24dc13e8363020204640908b5b126224d467685fd197e32c22dfc9030bb21f543f0873d0b7e32c406a89351fde2b5a5bac7d51232240c16c8a970bb23f245ba49c39386287267dc4dd19f50b5624682d492231b5c488405d83f201727c8c6c70e992b3e1308ace85471c0c1514b4d8daa2d327c4c7cf1f2133ee3bc8cfa85ab020c16a48a58f4a22924a6c7a112992d3e3d08b4e965b152c5964013811a004a7b3c33b20393d663678fb2980f1e9c60342a38f960a8a767c2611d9d3d3e3d190029e8b0cec7c44f1d808a3ef25a6c55716991a8e2ac86a282470cf409149ef8f4e27ba54ac3391529368e2b18da29e371e9c59c4bb98d9e2ee2772c5cd1e392f4610c8bd095df1974577435d86720d7266ac4b3201916fe31085bf18ed32fe3a081fc938705c44e188ef12721af45becb7d126d2f9e49a893717bb196452849c396061f54461822d01f623bc1ca8b7d123224dc543873d169e270c3ff8775088e1dfc2f58bdd126217f466a84011b7e0c645f34bf3809e0a525f3c30d0faa246442a8857150e212c5f380d501c6036c65f883b007e24b45f98eb1926a333c12f85d50b8a3d0c2494bf38ca2106c338876708d52f9e3ea8a8703160ce45f3859b0baa1714590849312620ac42a98c39070a030c8294be78faa333c49a87f10dfa1cac39184930af2417c2db84210a0d230e1d88927206e230c5a08b03074628ae19c87d501f62c9c48189370bb21cf435e8a2b1e0232c456b8934921f41bc7dc89209203243c667890095af32643f848c38762249c5a083ab160624a40c583b507660e8c07d833911de3d3c5938931126e230c18c8be7125a0e542b48ad71231230e35e83b5076603ec31083f510aa230c39e8be70ed61dc424d84cc9653137459088d10b36169466789f3195624d22c2c1270111128e1c188d91652334c3fe85851c0a16dc66e819709461dca2c2c4df0b4a161256bc05506721f545438381138632fc72680c3030a022456b859317e5233e2df88011996233a712c4df0bfd37a66a0834e9aff08b467180fb0c4207a406f8c791b7e0434084838311b2334c400905d0b6e2d2263cc1e901be0512581cb031275148e3ba8b4f0f021f1c1a785230bfd27c636789f09607)) (q (ReplayFast.packedGroup 6 0xb4e0358a6d188e12ac6104047871a0b4c4988aa5126616ac0fb86010fc20e8c494833907323abc1c08bd9150e2fe4481817b02e605dc2498089001e38ac3198b1d0bd612f44968817085e011c57087549543019c0228a6d04ba2a845764aa585a624cc3f083a307e220d46fb495586720ed23f2c0851bd6298c81a477b83661dea3f1c6dd12a90b4e30083a30fc20e646b18eaf1846240c3ed8339150e2a5c5ec82d900ce357c78089a10926003c2eb84d1142600cc01284bb05a602ca3b7c1bb037e33b2300c7e107460fc455287ad07ee358c3ed8601126638ac2f58835102518061d183f102623a845528d630732240c49387e11d5e0b647ec800f0c420ebc1d687db07ee0fd4300877f0f7e1f043f187e50a021dbc498810d19da35ac2f584971f811dbe3058c0d0edd18066b1839912061f8475782d91fb2003c310879f00221f6c07c8dd9126213740868ced171a05140a485eb01b2370c40b860111621cd404b803d0ee21af42264dd99ac60e6448187e11d5e0b647ec800f00da1f6c30588170e6a1dbc37e8709126a098c17182e505620aac4d08755064a01b413182e3055602240b986890066068a3b7c76b0ede1af436186c9097a24dc49a892d08a2292a552caa5074a249a552c3a31252376449c8927075a0ebc1fb89330b562a943df87c11b53317c3194aa58fc23abc1cc89030fb62fe46af800f126616ac3f386fd0e1224d41318da9154937de40985eb1c59376649487db074624e44938a7b103e24c4409810d0f5617ac4024dc39c4236866a082310f11150e2a885429b0f1e746e149fb8b2627ea6bfcead14d518061c1884510ae236441e8d410c0208c43e087889ad703e41d788cd0eef122c30042318eee08c41a84a7b903e29ea6a6ca131231352668e86749a4309cc1244b298fba2ca2665c7dd1d252c7e3ef817b05b21e443ca89ad1e020e140368301163d32fe259904a98b324dc228893098970b147574bf18b46343259fc34d069e09b41358b46965b1adc5964171927203360b88b3f01992f9e2f98da082e303345ae817097bf145c5a0c42b09252cb639e8cb0819b033449c41f391ce00bc0d640cd819a1fd40ee81f31eba2cb24eed06d13b920962f58b8483e707cc412892d126224cc0fb85f31b8d20960ee882501992ca6379838496072f3482e49dd93ba0d040074825904a361a0b8c7f502e129363ee8c2c819b033449c4a2d80e62c7a490ccd50a39033649d80cd124240b24f5c7df0f2d26963ef8f929247194c34b492183ba358c1cc89211d5d23d608688f4924323c448142558f4a095248ec3f11dcd05c64978a7502e104e609c851891f71f246b58a9a819b033449d48f999aa147a066c0cd126923d67148b3c819b07740f987f507e20e341cc8929019a3abc48188f1134903361cc89311d5e240c0668927076223c479a893291e30b642ae85d311e213b4797800f01ea09740368a13035628b45f840cd826224c43fa8a750f7a03344998db1200e24da066c7bd0fea033449b8df718ed23c62e989eb0273371409c44e38202138c29348ed8a963bc2291c10d0a463ed41a541f383e624e2461ccd5088612c416f48a588621b6c439ca411a4234f23afc0f31f0d1a8e21e80f30a3d17ee01a800e89471e343ee87df1f26145a0f9c1dd03e623ba1dfc0f31f7507ce1f887f5077e00040f9893b104a26ba1dfc7f50f421e9453a89370d46249a0f9c7e11bb2358a0eec0f9125d06462ac856b14ea0002099cc670fe103ee2e583fa81f3064407c800512521f24476836f0f3203ec63b8621126e0ef43ff880119c60e2c39a88c303ba07840998a4d10be2a6c71088dd124e09f44ed8935183a137471241dd800a08b407c819111da0dbc3cc80fb12520e2c46180e10f921ffc39c873519c620041de8c77126e100418a875f0eca1d8c7fe89c3126a38c449681dd124e17ec61a893104ce39d20eec5eb04fa0efc5f34191a06e03e611687e1000a0dcc3ea80f903220dbc3cc80fb03e6230c67180d501b2038448185d9094628ac48c8a13199e26840ec893505ce2a1c49381dd0741128e1b78ce30faa0c545af840103b207847f78ad7126a1b0c6588741108a20f412686510ce50ed613e836683e70ec41d180f9045a1f5448189271abe07cc48c82d91f0221ca0f9c191045a1e6407d80f9120617643ea83a30762249c19c8f0115ae24d4361838107660ed40028131062a2d7c65887730e6a1cf449b827d06ce040475681f31cea24b463184c9049a3b7a0c8c7f516821e843d28a751272249c49b8d491b9503e611687d5000a07a406f88ed06de1e646df814b028a03e46718401062a35fc51589190322332c40087750efe1f143e38b490ebe234428288390b3600644258ccf00823c3c49a4191914a06446348efa81f30ed41d883a3000a23b41b781e901be1e640a580391b7e03ec31084f70262062c07c822d0faa249c19c83f5072a0dfc1c08a2b12320aac15882ad02ce128c045803d011224b40be817f001e124c12e842f00e200da251c7991652128a476c939119f05c43d087a5124e008e011893683bb22741c181b703ba04240e048c3800a0dbc3cc8ce301f6188411687e1119d07ce1b78145028e39ac78781f31ea9229606f810b03222c822fdc10d1e9a148c1a583311a821d0473445bf8df2091c33245238f4a) (q (ReplayFast.packedGroup 6 0x30fa02ec93b10c21f6c55f8eaf1272240c16c805d06720f7c54b8a9517b2357c780838109260b4c007405d924e004c2a18931021a1eac40484590fc624cc2d5805d119a2c842fa80e111ea0d2c6f488b110ae09b42264809957e240c7578861125a2024641893290130b643ed881f0ede20241fd800f04ba01b47818911064a02245408a84922309740368f0313420b6c17282b10e5a12ac2eb8c210c8a183c04443fb8fb605dc4c58d5f07f60f84516480985b21b6412f8c550cb6124c2eb80731ef23c0c00789a116cd1dbe30385c7163e38d22a1cabf120621843ed8eaf09ee04c42a18933190624b42aa876f064a0c740448a810c2e05cc1c0837d102e37fc15884510ea91dbe2aa86dd18ca0b6440489d90ede2444007812904ba01b462381c505b61bcc79f872c92231f6c6af8c7918a11dbe2aa82d904be24442778611185e14f4228876f00da0134781828314211dbe46988e11e0226dc3b78a809013155436e8c6505b21f6c4048ca912223144007825d00da01347818e9698a30d04628491184be2442654c4ef0c2214fa641c5ab209d31e6406880b18b5314616c817709e2332c6fb4c3f808a097401b49b393661a6a02fc36f00bd302606f89c0976b1214555847c954302245cf8751102101962a2806508a929165508a4492ab1e7c4aa814a96eb16a478b4aa194fa182c55081c71f520c241f44aa194fa182c67e89a915421912551c5d90c0e3a2c7d483e50e6a2684641876c954312ac26b48f58f5623d253dc1f701f22c5458e84c50d8a2a642cd8b5f1c6126760e383e892ab00f401d8b3e8bd30f7c1af45438fb629ec40f8d350aa2182c2a183e307c2203c35085e88edf014c508460180723d42009c0130b1703e449e43f394921c9452943a78d7a1a62169c2d303322a82181c33910c1017e300893880270fcc009805f139e240c49483030672249c0868c788607017c48183951232273c494801309ba148407c8dc3162a0e8c098837f07020ac41558ead18f232440868933124e206c4aa87551021017e00980f91b862c541fb83a315da017c49989390ede0e9c1d183f71b8603e458a830315da24cc009805f12721e743b7832d0f2613741fa83391fb20cfc493800f075a04344ce83510022052422382670b1637647148e3c8b171ad435e84898d5e24da181c01301f2370c58a83f70746162c49c876f154624cc18183a792523ff41d3879d09ba3b545fb8e2910ae35ac2448c08860703e41d18dc3162a2a8c78080130a420e040b9861912660fdc27b852101f22c541c0832b1e020dfc68488170f2e1fc437b8303048e314415e4aa39b8603e457648d981be011e2d68b208037132c319401381f2370c58a83f7074624c453e89330036004c4e789031252037c2d68339124e0eb41d78cad13be18cc30184cb187d004e1d180f91b862c544988a7d12660fdc1fa805f1272004c1b983a707520e9446c8ffc80270e8c0238dc301f22c5400d805f1272062c4988a7d12660fdc1fa892906723f6419f8927001e0eb41d780111daa2a8c714885711320e846868735102e3f6c2f5862f200a166c3748ad7002624d2551c6b50d7a1b243618937125a24d42288bb51d9e10d478e405f90323bf46b9401b874603e46e18b15126229f449983f715462dd44e7890312520e5406f85ad0702059c63c877b0296065c5068c691daa006c046805e96eb2a8c1d18dc301f22c542c5893907ee0fd45ba83a7075232a26ecc7710c62356e39a8c0099530dcc7fe80f9162a24c453e893311b33b545fb8e2911b215e47ed8ee513e61cd4654893491b303e458a893114fa24cc714885f11ba3a1424986e111b12fde1c48a2a96eb2a8c49383a31b8603e458a858b07ee0fd44948f011fb20dfc49c893114fa24cc5ba8d090fe21bf45fb876b0ee6124c39a84bd098a3a142588817125a35746ec8367001e01346ad4d098b3617843178d0909252a8e1d18dc301f22c544988a7d12660fdc1d683af1bba240c06f85ad1c49162e40c858a802703e43868cb1155e1cd442b885f102e23742f580130c5e401427f8aa29bbb0e8c0238dc301f22c541d289291e0235cc49c893114fa24cc3cf818b06fe0a841d783ad07ee0fd476a8b751c52215c42f889911ba0e8400980e11c4234346a08ddc80273b540a58cad1c56004c4f980170e060b325bac6b50d7a1b243618937125a24d42288b75193219645608b830d5535ce5d88d7291b3321446c4af595ea1fc2686c8551152217c3b58cb10ee21c0c26289f3190a109c6864ddd8e6a205c2f5862f200a13ec32b8ddc9c57052c65689bd0c06371a714c4cb1eae2aba712c14b195a277c3198603012e30fa6fbc6650f2d37661bf8f67048e14dc3cb4dc3808e24ea604c7cb0dc23a1424985cd1dca1fc449a86fd0c9e30746608d23066e30222b8cd6f0dba15c2628c6ed18a12ec640c8f231761162e40887ef0b163c845d8cbb10fd935ae70a9004981b04346764b918dee0c0c3aa4aed90363c4a46ccb1d0c5e31a43018efb11b232b2570c4df0a0523660a480e11379223e3088f68854f0204447838311b22114427814b195a191c30182a71b8e000c020464787062364656814b0c0618c46e389bd003214143bf87830c8d011e07c893d0fc2011c552c7db10c11806098828e808f0e3402385210c020e8c0988b911251) (ReplayFast.packedGroup 6 0x2cca593c41117da102a58fc33b04ea2fcc7df4b119042204a48fc91f03512c36565849295e703c40d64aed8e121b143384aa58bba10ac7464aa39bbe19ca54ac0550daa0a6a542c0550a9a048451f8e0b02c12a0e36d906294fb164c5954a7b89e2046c2a04a458822102410c8a34945b1f3c5414a1986a20d340dd8112942705340608d5694031f5c69c48a7914a1b6c56388a693f724ec1c9890293c31e7449849bb846e3e9a0eac7a303a926ae1dd88fa934b1f2468949a1807a07d40a4498b81c2313a4c1c7dd13491c163df87050fcd231e45688c680bb04c4147805c92d31964564898f158e096470349558be614aa49fc47f097a1dc2491c7371245247e72282ab1e31244636b8b10920b037c6bb48f185720dfa44bc5591bc11f8e2b28d6e8f63152c6dc476f8e1a3ad2087c4dd19da14940878f488ecb149c292811118e91abe3fe877505d636ca323c275175517c674a81608a8709ec7e14419810a0b0a1fdc1c502550e863ec85988003086c7e8800086eb06cc4c143358076106423540fb865e0e947a6405d80ba24e407d81b90fea20647c1903d10321f3c6c68f230fde1c8c7c542d39b1a1fbc2e48c6684fb1b4c13e8b270f261aba11ec4eb092504a63908b9681f724e40dc805d01f604a411e8860854f1e3c40b423d826208f2094c54b09d227e471d8de11b4e35844f08807101a049465b893b126a003c3848dc50732166c48187e705a61f0c49440fb90c204a406a893903720174098893b01f63a443ed82d905a60f8c540812d064a019c15382db04ba280400742a785620de44b4834a81f724ec09880fb074104a60dc893b066a358c49c805d0262249c07d8931025224cc4788e908253043458640fb87c6152c27482a7101a14fc09480c11c72146c25780fb1d210cd66b181b900ba1f6c74882d385b2357c19a837505a6003c509825d00da3c0c0d5837b159a0b6a1d0c7db0a9613a41cc8bf9120604e41bac2d91abe25a400782b104ba01b41be82db1e0605cc5fa433585b2357c6fc42a78a96319459887b108aa1b6447642a5867a2fea11ec7db0edd06e6009892e80bb017480d410384d620f202fc7cf06720f7c7dc8ca1209101760098eaf127220643fa8f83125d004e07c893d00be0a9c81e82a707f60174152801303ee24cc1fe8ffd103617645798d9f0fe61bf44948bf71546124a009c2a71ffa0a941a280f907f62c5402e801315da24a44998401061a0e8449a801317ee10041888ed519c603e458a8e8514f6040c3f8859b0b9a31a431784930dc21f8c70a80e10a86052402089bd109a17c445d41039daa0b1437e8723092615e408180d901c23474338867309fe001c3178633066a08ac3b2823d1a4a06e40a4837500821f2c7d7423d847a1f2c4f94103828a052c7358019008226f44268851020620ec6608cf7066a08ac67f43a18e4e3b94667825f05ba0b946848067173d0a9615380f907f62c5402e83f1054a07dc44b890512650a961538ffd031603e41fd8b1500ba004c1f8840119c60c4444b89050742249c49982a50f3e0cbc679834f069a038442b8b3f168e24dc11489c30c8e24d21d0c01308020c446718ffd058a0e8449f4905903617645224897802624a4493893110130cbc7a647e381f22c5437087231a2e225a323c6c3198213f43e68c1c854f0a9c0fb864701f20f7c1fd8b1502621dbc53e8932854f03e41fd8b150c8e0ce41ef838106e61f8c80d88090026406407c89031266037c2d6840119c62c840a283111a4a0a9a404c81b15e63a2c4098c3313f51f8e32383df067203e41fd8b1505a6004c7ca476f86720f7c6bf83808c8f191c3b781e912051dbe323837307f6017400990190fc6100440480df124e1dbc4994809802610041888ce320320e8448247e387f6206c6e7476f86320c4407c81450212043415346478c8e07dc49980f915da0fea323c0130802338c18a8311124e01740c5837307f603e457683a18f3e004c3f089330742226c44e8383021233c41a78b0d0662347a1fdcaa507f640ba2b8c5a90b3a13fc6a443fb87f621822a1cd251df50a9676a879f065e0d341748cf30102222c42288571e9a32b432389f3054a1ba4459879f069e04141a68f4d1c4220f4138814b12aa1af400c844b14321a5a237c70d1e210fee1fd893300ba24ec75782d90f5a004c27b81310a86357c169800f065a1e5419c89270f3e3d341a6834f1e6238b4498826702020c342f58b850a8a38dc23785768a8724ec2d581f700ba3abc16c801302620f7c5408927064a019c79886330a8603542b88101021a24c4800800f04ba30fc6e68c4718861a0425886f30e5915c63cf834f0f021d9c5ff45438b5618cc3b38e6c87f7017475780130ede0b641fd800f00da097478189a10a862a0454b808905a6249c3078173065a1e7c4d581d68a87097403683251376308462186f309a2124a1a5c1ab0142069a02ec05d1272206427b813106961f8c2a187b319be15c22a1c8191b3a20642a147e381f22c5440c87ed1e461f8c62487231b36124c3088d708fc72064632854381f22c546e78933125a240c1ca8919142a03fc49a434b80ba24e440c8d9d00ba03e458a893910321fbc2e6891f12662ec449681f7098a3662169c2d91abe0dfc7808381001e0aac158849302e601b40448325188e12ac2588c210332)))) (q (q (ReplayFast.packedGroup 6 0x26963d289a4915f1e9445749678ab62f7a499c5cb1fe5000604280008ebf158c3af48318ba2259a310c621106120b6310882c8adf18842b745778c4215da110c6210441089631082248bcf18842f345e58c4217922f1c6210bc515d631085749067188441948358c4220d226cc62109b1135631084d48c37188430d46198c42186230ec6210c39190632089328c8b191449946438c8624ca31fc63f1265192632489328437086c499421f843e24ca102c2051265082610489328417082c49946058c0a24ca2e3c5c7126517162e289328b87170c499421d843a24ca2a3c547126518f631e89328aa7154c499454f8a9e24ca2b4c5691265134626889328c7718ec49944d389a624ca306c60d1265183e30789328c13182449946078c0e24ca305c60b1265173e2e789328baf175c49945d58baa24ca2e9c5d3126508461088932842b085449945d98bb224ca31ac635126518de31b89328abf157c49945d18ba224ca2b5c56b1265206e40d8932905720ac4994823904624ca2a8c551126515762ae8932842f085c499481f903e24ca414c8291265156e2ad89329823021c0418c109aeb12d46ba4c838e4a320a6f8c6d51be12f7e3c687d10fa62f7a57dc25f13e1159e2b38932914b158c4524a538d562bec3768a529d1f12fc2d7863284ab0eec12a4a218862158c51046cb8d963c946524e8d90420f5420741539fa209e40a98a329d171b644f14c17838a305a52bc4511ba90d2e1a58a57034d3a260448fcb184139ee08c8a6a9ceb0cf47544e6985621c8417148c7892e109446384cc9cb71df43394e3d8e6a1aca71dc27715292b9636d8ae49b2f08646cb49d58daa275271cc6d500aa347a71bc56d14b938d615b80889a7b12bc2548484914b10c4452867f04b2098422b800f09d203ac28d491f886234f44f6851c863f19643cb42d1863e2cd41688173123d29ee2288a7a9c630c441d684009c5b15245214e2b859219da566c7d51d7a0f2456c840b06422b325efcd7917bd38a62fd8b8a9c4b1c7c51b494584b2251270ecba5176d382e3ca8fd104320f445db48a78ac6229a6ffcfd102c537e6330833b0f2d37de54284551cb537c62b189369bbf308c2df8f849bbb28d41c042cb85960b1c3b54dd98806397c5d1486b8e7a1af42248df110d5373e203838102e62e8a296c52d1fcd372e22487a717192d5601e8b549a430cfc1598d209b870ca45cc4da7801a0ab416c90528e5f0b143974d9f9746101a6cdc297052a014c36f4d9989d21e5a5f7cd4702422fba6bfc2770d6135ce2fb81b50c5d321e2a4853c96272c4c09085531ffd21ae22486c10e7a301c080886b169d319e2d5870918ce1dfc3f34b918f3205c2348c691190d16fe34885be92d31a445c8493792d224da2a1c543126d26ee4dd893693e327c449b4a95952a24da64ac69119290196348806495432a8449b427d84fa24da1f9c3f3126d27764ee893684ab095449b45238a4624da1dac3b5126d316e62d89369ae33b3449b41ed83da24da6b6c6911dc135ae6e5893694ff29fc49b49c3938624da527ca4f126d35868368936956f2adc49b49098d222422567c691159d2d6e5ad89368d971b2c49b435d86ba24da6abce89126d352e7f289369a933d1449b49db93b624da568cad1126d2bae575893690a71a444294d399fa624da69acf9d126d2ee65dc8936969b2d3449b4d1f9fc224da68bcf59126d344e7d389369a1b3d7c49b4d099ee624da5b5cb6b126d33fe7b7893687f30fe449b413d827a24da544ca89126d33f679c893693ab275449b4cf19cea24da676ce8f126d337e6b689369827304c49b4afb95f624da529ca53126d291e52389369953366c49b4ca59c3a24da64ecc9d126d322e6a589369907329449b4c7d991624da61ecc3d126d31e663e8936970f2e1c49b46898d1224da560cac1126d2b26564893695b72b6c49b4add95ba24da521ca43126d0a06140893684f709ec49b427784ee24da13fc27f126d114622889368ea31d4449b474b8e9624da352c6a5126d198633089368d431a8449b46cf8d9e24da369c6d3126d1b5636a89368d9b1b3449b49b78d2226da3aac6910ea90a0e34882828d671acc49b46b18d6224da356c6ad126d1aae35589368ea71a443a947598d221d62354c6a9126d1a7e34f89368d4f1a9c49b46658d22199232fc65f126d196632c893688af1a4422b46df8d221b7a22ac69108a9319e2d58f0898cb0c8c2064ae18b462b82256c4ad09ad31560ce837c916b113445a827098a307d47d14c4f956200843384c498d2a0d42621cc5f03ea18ca5fdc36d0212078c0a24045808a41da5fbc0c314f92e76522840b065228d228ac05502422e745198fd08a23144428a816497eb0f247ad47e5810e1f925f9c20f00aa155c0b246af898a39647bd85f30b6218c475281df1c0a1abc3b84bed9fa20554519467f8ac619fa0e5c1a7080e072c5d14bb19c0a1abc3b54b9d8aae2e72578c33f07922bc25cbca3501122e160b98a3c96cf0f2479b4b3180923b5a472c4e90a9a1462439c4310ac621ca428c85111c927de3e0859f0fcd22be3e489f68e8b1fec39c862f0c62167c62f41db8212076c0a244619c0a2af2213c5ad06da1e7c06f814b028a28346568b490c5e2cac23080970212006424b8427115222bc42a88390c060f043a24b2b8b5a) (ReplayFast.packedGroup 6 0xec41d185f30fea1eb41a38f670966132c2cd86310ee607bc37e839f03f63a04479439f90661fca0fdc6fd1d021bf4483888112361c344a780cd0fe101f600183bb12521b0c49a86c902b201f4111824b0a4223bc3fa87d50d6a19644e1868b073e1c9420986fd0e3e07ec22f8873158e3e4c2298c2711a6003c5538d7e88bf19644ae8493152a1f94613834984ee003a0fdc003078217cc26e8d8719ae2c643b2844d0b3a3d9c26588b11c7e22ea047c0c5193501f6111815900060f041e183b10be61e7c03e8d370efe1f1c3e28525011e12cc364844d116222ec24c84a11831023e63a8db308be07ea03ec79f0be6000c111815907820f0c1d886c900fa31d45bc834880fb000c1dd89290be6000c0ac82230ff21ad43b0863103de023c045862b0b361d6c3b186c307461f5434a82a100fa0dfa3f2c26115c91a563ea85f30006056435a822307760e8c3fa87ad059a240462988330d2a01f63c98c9d09ba01f234ac7d506fe3c045cb82ab121d12ce7b4862e873f196434343478be60d1c63a876516f236241a4c7391c0a317c0fdc4990c5616c40fd43478be61abc0fd8dc6844717cc086879f0a56111c1b68003030e0d4413381590a4e1dfc69b87350d621ad41e083c318a2339c44c8c750fc20eec1d886af073d061e3c383470a4d056600185f30d7a07541a4894c812324bc477892d0cfe24d2001cab3030e000c2f9845914de1f1c3e28f4f089a22c466b88ba8007000c1b5836d068a24bc477892b012205640c3c92d00060dac1b685f30f3e3cd4537877512761eec3bf852702223dec36484c50d5e371c3a0859b03f61fc47b38c5682b3148436a80550ac617c4079800f04ee198453c829b114e246412589350e1a1b0c72d8a6e8123000c048893b06da23bc07584ed06d624ac3cf85f3030e056424e892d0966147411184b1113e1fc2259c59b1ef5127602a856302c9088e53280eb09da002428c851d0ac6110c4e18ad7184e34b4494418781d613b400485df041e088c3f2851d034e158c25981791d9a110a0acc0eb09da00247e88207064209ec0c3849d0a3214743f8856302b230a422186cf053912762ed85c91002124c3e4892906823c120c3c0eb09da1e3c3e987d514ca061c6a7815501a502463cf85f316ed01f649a892f11de37c4364892c80072f9c2f9879f132a29bc3ba8a9f02221dfc3e387c50e6a0d34292826705e6111c34a86b118be1ad4315807d10aa02043b28db31096222c24e846b007e000c138407d8be61e7c53787c70eea1f144ca8111153e0d34179877f0a4a1a5462f862b0c62099c39a84470d621ad479a8d2d00fa39040f781f908d6127446088a1073d023e04780910c613da604d862a80fb01f42f98a6f1ece1dfc3e387c50a4a317c226862b116222ec25087729ecf17cc7e34bb390522eca0ffc14503fe051a6f3c3111bcd3d7e224906098fb0c8c36c825f05ba0a5c4db8c7c9ebb0d046ee817d01113d6e21089a69c472d1c71188569eb30f241af4f578ee20b243b44a418db6290278bc7f11e13123c7844bb39e2e3c4a55dcba517662aea17cc2f905053d5636187091cd53c3e0008088908f1b1c20d86711e1e19dc69187830ca2007406d8501108e16942db88c09ea304640748fed024602227a4c56b1bc12a862e887ea85032a84044878f05020d7a5adcd1702322d6a31fc5eb097a18fa7a2c215011110265d284089e83022c3d44f3f8b8a161c2778bad0a8a04842bb4f398baa1faa79bc5f312a93cae127841f0ce91ee636e85670f713c760d78ba290631f544184f17974a087c5934f138812102c1058ba290b31b0c1de8cc50f921c3419783bb115e34b41b68a9b18ee0d342f7810518fe0c5c1c1808110b2222c60e82709e1312442f24efd891a12443964efb8fb6204a5c8cb9116ed22fe105821f0111170645f85c09de3206c3f74a978fb62a5a770c05305313b7e4fb8c5e9daf09d45fe4bef8e2622ea418c8310fdd0d2e3ef817b06952be6090821d02c62fbc0288ba515f13b5627585c3131d3b360668ca11d7b3ee42494eb18bd6321e2748c869d53109474bc8ad117934fe69f8040907f0abc39182dc8217042c0e044c7889213146f285290a5600ec27285f5107d10ee39a86aa83ff024c0ff40cd8fc22c5421d87ad019a3a5a21dc4c7125610ec3ea825f1ff9131e2638a649d4310b45b14e9594fe260458d845299ff26044ed44c792722c5421d826104b2003c3ea87bb0f1e24a426386cf0db63a52263c7d51252131c60b8b150f9e1eec3c58685082612bc216892d0d921314231844719fe31dc6d88cb5077617ac75d8926982f20a460b443b962a10ec0b887e11d2f27fc4fe893888771f4c3c58c990d0e1b3c3e987d109261e2c64c868d085a2c5421d87d512521eec3c78e95925a31dc1d183bb124e32dc1b0886b001e04944984e1d8f1e387207bc18b01ed165e37e8dfc8b23134c23e458f8b1e16422cac5950b2e1e5a39fc73f061e1dc2749c5870b1e145a189c4e90625370e3668659151d321e2288c86982f17543f94b3f8cc209dc7624af392ce26162e887ee884f07ac213410f8f56043a3d4c7a9167d23ee3d288fa92ab1e844c2486b8f4221aa3b2c7ab0ec906de3d281b6926f1b3c49b47e5841e2bca3d1c7a312a90f961f287e4838f071c60b4a7b8aae29ea5efc2191b85)) (q (ReplayFast.packedGroup 6 0xa4c12b851107460f243fc88990e1a24942c8c79b0e7a164244cc97f1912253a3fccab1151a25fa288c219080d0d5e5d2835688eb0f541abccb7001d0a2672e85630db61454015828905221ad420985fb1a8e11d4215823904ae14441ab83d5196d0d5e28a82930056092c1ab82191fa238745d2830b0e6a0dfc517897f12e6253c3b1c7c91a6d0d5e24e80f100f62f7c1ab4511852608743b18e4d0a2203c4324864100f6208c30f8bdf09222e94044875306151ede22b8035006224bc2b1875f0ec6365c23e84a909b11b360158289050e1eb414987f911321edc366489985260cf408c83651a0a0e8c1e4897119122522445c3d517c6103c30c821c8ff31fe43a286cd801e00ac14387ad0d9a0a4a439c2871e6e0a4a3fcc293050e1eb401587b784c21b7a3b1c21d0abe05923a2c11901d619ea143c28712721d144964761946637fa3adc8270f691d16015829300aa145436e8b5d122215b422b903e8cf728cc7e8815a850f19ec0908a33050e3f440b18559127119ee49c867b023a1d6c5f6829317463a34429856b0aca04044988b9b0e891d6e33d84590056092c14987610eb60874705814d127237843da8dd71042209c3b1896512e6319c4bc47638ec63b8c3a247639dba25fa3b0c02b004f009c0278ba51a8e2eda3adc02b02ca00c433d811d1746046422c82930ec2003c3ad8a608ec300ac0b287b705120dc4494876119263f2412b897c8ec324a401580310cf6046407e89af104e27ea3adc00f0d9b096436f467b94663f44143816312720a1c2b2867b0ad50a1e0158287009e2e941b2467b94663f440ad802b14663f4436682930cf625943a2cedd12e11b364108e8d05221eca33dca3f052611647e4867b0b5a0354357cb21126119ee48489168cf31af439e8c770efa1a620a9c0550ad2058a015c02b164e061c0a944718652101a201c4490d821e6c238428b86b6101a015c02b080609e47e8867902c6013c14583568cf3100c13c8fd1023a0d6c6cf463b9fa2365c562815e880737640a98295009e0d5e5d28406805700ac1ab8ba50806013c14f87af12710d5e5f68357023a367a1abc35706c100ae5f682930056154c41185690abe20a433c840707462e941e4804f052a0a7c13a835b0d6a056c06a863b0d2a3f2433d895d10d625c233dc9c10cf62d3c48b469592f632244a5467b9382408233cc3570652100c5db402b8f5a2fb41ab869500562e8c1948dd9023a2aec13a828b02b615bc255c0f3140500ae149869508aa1eb45f68357080e2e941e983d5009e20b414a829f04ea0d6c36f815b019a00ac00780c70f2e19e433d8a8b01d615bc79f8b12805700cc0158c2109aa12ac2548a8a8d2b0a4c28a84570ac601545f683570d5e0c345d183291bb204747df826704ea0a340ad80d50d2a25ec4b28fc90d7a1cf4486893f0b5a2bfa34ac29307e21af43d6869510591abe28a805505261eb45f683f1080e3a6414a83d50d6a1b6c133882d0cfe1a562688cd08cff25ec60a897289a317cc4a643598b0e18621abc35909a20a540a98357080d18ee4c4896310d625e2268c35906760ce419e878f05262e8c730820707a604741468e4d02b613446958fc91be60c845d18323061a03f40198929123224e431d8391103a24ea31dc6bd15aa204c40884570c1e1cd449f856e89a32e8c1038359023a056c730828d0f26351c019868b127a39841338293182a24d21acc359051639821acc04f174a054c20342939302352c14982950092013c6a38c8a8527352c1ac804f05262bac6454359849626041ac8b5315be0e8c1ea84d104ae19844dd873514ea347c35a8b5b1dd224d449e85918ffe396c3e48e4e89a326041ac8adf16a60f5453a836302320e8c2c882191a3e1ad45ad8d4b1dd217ec0078031005a097461084bd09a21cd43b4863b12fe404c4a7463b94ea24f438687ff0f92246a268c21902ca347c36989811c72344c26884d50c762c9a268c7910952134428e856e86b30cec19e8591043219fc1ac815b0d2700c4007467f8b2208646a584068b23352c6458ba50f261e5419e833b1a7217ec08e81210112150c20381210202347c36986b51c720874107814d17da146c53a8591127a4054485895d0d5e25922c8c987122625844b689770be616b4731458594fe2d6c67f8d1715a22d4c229804f0612161229bc0551c722be465b84570b222e9224fc6db123d126e24f849b08c514b610d82090111117e02a8a850cfe115c5ad439f8926178457a43478a6e14b2168c4f703ba2c52111c7db01d2357c54083e107c608345e341fb8abe17444e341ef8ad22ea2048c17f06f901f6416840a800701f400183c107860eec1d883a30fea1eb449d892912561ef4048892d105a1b247bd859b0b66167c2d789031a6e1d1470281d91ece103463f82d10e2224620c3c3211fa1024603e893b08b2061c4978091126a1ef400183c1078634dc753859f0b5e38147b387090d8631fa0c3c7bd00060f041e185f30f3e13742d581871e9e1a4c6c384b318e90246333845900fa24ec27b80910cb21b340f78a8f0b361bf45ea409180fa24ec3de80030be614843cf845701220db408681870a56312469b41ef80fa24ec56486cd0cb210c45638bb904b2246400784ed07363a7a0acc6590d9e2b1c6bf800e80fb1e7c03e822302b2000c1e083c30776) (q (ReplayFast.packedGroup 6 0x2245cf8fbf04f232dc3ca800f009203cc7008a9d0a3a07b61ac819082a302bc49a80a11272000402781511302291c091824b12321b0c38686731962192c39a86ac82a324d4090802300020464290845702a224b478d826702462a6448c4151809e158c55a8483001e09d47b640af926a028449c81210046000408e81190a422aac0a880550ac61b540f680af077e003c19d827504f907b65cf8fbf196e1e546d1800e815f158c02a80ad015e11f420984331476003c1258b1e83232e7c1538fbe82a324b409080a1126a000408e852115321b7c48c8981024602247df87930a85048e08e8119009e0a1a050c02302421eb468685651d16278c5ae8171126a1ad4496893d0c9a13143f18de712761c2433883990ed2104c20b89030e6e03c428f851b0b361e543158fbf01163852011c0a103da008c49a8121125e38dc0c840a18246012449781ed119e24f40008ad313fa37841ad881902a224ec0508e90824724bc0f688cf127a000408c800f06763efc02781230db22952091c0010232003c0f6892f119e24f419d8fbf009e04840808cb70a42048c496856d14b21b74511880b08ae35c20f6c001023207740f683dd06b60d5c18e900e87bb07b40428001125e048449c81c703ba24f449a879d020204640138cb7001e1b0c40285eb174220d43e788170e6a32c448c828504ce3a744c04357927a0f7c7fe431d83da013c00081dd127a047419d827d8c8e17a47fe41ed800224bc49c81c703ba24f408e811901122e7c13c8cb704fa003a0e3c11d02320404090852102aa015436d8b5b14aa115c00782610162296c14d41558f3a1484229892d173629fa091c1211b9607b2050c001125e046465b800f009202840aa820d1f962edc13c87930246233c5698a5d0f6a24f449a892d1032319c49d412384f2000408c8121020232dc0078049125e24e43ce827d16b61f942c140a1925e000408e81210a4201240b280a1024602240e389390ade09f41308a0a84fb04843ce8049125e0004080852103ba24d449e8deb0f261e3c2a186b9100a17ac40b873505fa32c414a826584ba24620e3c04902422b4c792856d126a09f40c8c92d08361aec2628b688247048449780010202048c792856d04fa372c4964123850a2464090892f000204042908131127215bc3ce8005127a0d7c3c9878f0fca24d436188051ab632c2050c04902ca04844978001023a0464080852104ce09e44c0808908ae1e9c03080a1127215bc05881dd126a24f435c864d100a1a642f5873518163df2050c1210f4e15b42c14001824628c41b282790002240c7e58fc9014100060c880d5000224bc2d68b21024106460918191014328c40ad8049014100060918a310002028653b800e800307c409081231a721e9c1b28267009203cc0ad81610ac6159449689390d8200041b0878f038e40d405081c9167224d20e4c43d04c200da0e3c6c1024211243d381c9102e1cd434e40018242264469c87a7127a00042f98e79206a126475287470e8606bc4f94191824234e43d38a1d14d6071c00090348247099413c82750322048c0c58a1d203629ac1ab80090639048e481829319de37ec044800f09da048a0c8c26504ea09e40908521004e0f7448182931f963f245cf815f02b6064402a856e87bb287453582c0863b048413289810f4e09d413c800f063a012407983dd1e1e056a18ec121127a325c4944265863a39d41324357824214844e7890312522df45358c3b07ba214c00780890002306c160431d80920c741ab825d029a33bc04489cf07ba24a21abcffd203629a4677431d810a0a14677901a8617013c10d8162846f07646e3412192620484013892a8243048451f830b06e6273c7fe82372076003a185c929024229ac7b089811bee0b060ee893c8527240c7e48fec850f0a14323800e81633b640588a4a846f0cf456f84f104f23d420a6c31d204d0506287850b02c900ae0248bc4804f00ac013802b028205340908b1b0cf628fc349414d805611d43b08119029a1a4c0a684750ec204640158dc108ea365c70e8165041e076431d802b0ec204640a685fb050e08dc288829308ae05041ab8ba3053a1eb436f847d097a1364246848f001e061412e82c11116207431985ad0b562452160c3d10ea60c2c16083391bb9053628884750526115c0a08357174608dc27b802b001608e411d82590a2a053431d8d9707a237ac1858753091e111426c847c829b05041ab8ba3053a00ac12c8257050e08dc23a876102321ad427b8293049605345d7840716ce0e8c1ea88990b2224f228ac02b04b20a1c0a0835717460a7414987ad0dbd14460a0835717460a7414387ad00560a4c28882590dbe11d42888931046e08740b280d5143e104c29b4511805611d410e816500623bb43b044758282144473a84748a2300ac12c8bed02820d5c5d1829d050e0a4c3d686df0ad2101c1d183d507921a54559893c88eb003c14382930056092c130825d126a2464145c70d15610506145814085231e6c33c428b87920f541d182931dde24f2144c5c50925050601582791fa2050211bc289125e08dc5148fd100560a44018867b023a2e8c145829c846f00ac11b8e6114c10d5e1e98e5e85231d140074289852600ac35a82910d9a145436d84570f6e24bc2b18e5d051211f425e847506ae003c143802b0496) (ReplayFast.packedGroup 6 0x24f426286c91bfa1da432c873519fe1b3c4938c25000624c44ed8d9904ce234c61a892886c713147c48459127a24e449a895f0e1a37f43b487730e6a0d8c20982c70ced0d8e49c88ef1f1224f42ef83631bf614d628e86950a3d0d8e33082770dce249c19d83630d66344c29a8db88dcf19843cc800310b224c449484e920d51b9613d82948dbb177c6508b0c8d9b209c65442558f92095235dc69912551a7626487728d33062c4148217038e20c43c687d10fa6124c2ef87f3164630a425c864501da29f40d44697995a269a34ac4e90ae91a4e01e88908d031f7419f88f08bdb203c40883d90c31043e2f6810e8cbf1e2c32f87ed1e421cc20c3ca45030e2e7233ec6bd0e7a1e7c63b8781169e0d3c62e87748cf72e8c5b7467984f62dba0e0c1e307860702323c1eb163918ee2d98b32824713a452b80a7024518364148af28bd3073c30c459189d2151c28c45838ab63b5229bc6bd1a5d145637386e48a230eb4823450f86d607941d784008a1b13743618aaf06d61e7c210842309ce38c41d683110ed61dcc1798627069a0cc408744e79c2a1d9226cc99904da0eb479e44999a4a07e61d7834e803707e400d41c1821206dc2fb81c088eb089c5a3446787ea1daa22fc425003e00640a5443b802610fc692884510ca21bc82a85010a06007c05b80e48807156c49b43dd8f1a259c0668920877f176477843619fde03bc469435b90521fca1acc74b102d0d5e3b482ed11210c760ca819302890c2e7438aec860717ac3068b770746367a15fc65d067e1e5a154c9d90a7d0a9e262876905da11a4721803f10962154088902485371bf4340867d08761da2149c6711a4619343a442878d8e2c12104c76b04121da2140c7fd0ffe0f0c2ff427d819a1fba12ec0cd063d086e5fa83391c8a0bfc7ac40a193021b54050412389d215240914209813a22420f6c98115a20d7a0e4c33b1f1d071e4148984834b193439e8de30ce2116c3b441918a8e36e20aac6970d360bcc137415192d20dfa0a7c6d5167d050632e8a408247114452189c903a6186a08ec3d5162220543c787d70eaa0c1c1af41198b922b0a05ec5f3193902c605e810d09cd02be1ea8a39102a1f6430c40ad890a152422b40a98f2a13b427483fb06c1028e2488754806b00d45c540a187a62e945d18b7a80f3197c37d40238b2a1662002c4530d6500060908001000a24d403c80a30142008c18581230152099c4c087b91e3624b2011c0a30142000410d804f000a008c090892f09ba24d42b58569125a02a40ad80d516a102a602780830c8e29b410d81190246003c4c08dcd00c602a405940a1923204842908001000a24d4011892f014602840ee893d015e24e436180ac815f15ac6b78eae815b1c3429086711962192c32687351302344a051c079000a008c0ee893d126a00047df8b9f0f1e0cf419d88111026003c307804901120a0413c82fd052a092c12e876f123101e6002802303ba24f449789350002207c40d893912761b0c03c80a306063efa051c70902421484027832501423ca4338824b0c9a260414a40a1809e104c20d892d0ad2134c5da40798046077449e800110363aba011c02301e603ac078800f0142028c08e80788153134c36f40a38142008c07980eb001e03c4000855f02c6082403c40a1804603cc075800f0676089c0028935024214841a2803900aa013c0a7892d1f7e355c53a893d0c9a1aec224817112aa17e4639869708ce1d1c3a1841704de223446040238002157c011804f0142022408e820902bd0286011804900aa00042af80050142406c051800f09da3f72051c08714da09e419d8257055209244618d3a8143012402a855f0422174c0af851f19aa110c0d283ff091a2b9a011c0010abe0584725816502320844011800f00f3191c80d40238002157c0b282110046097480d40238002157c725816504360224108814d20350016000800500920984011892f0abe03cc55c86a302ca0724275850d0b9e174c10d84930e4201e2011c02300023d240e3893880470484002804916b61e9c00080230d6a1b6c4968449015224bc05184dd01f206bc104815b01aa27bc49180a08153157c07981608147008c36c89390db624b4090800500922d6c22486b50f4e000449784dd01f2055449e89ef124606f405080d502b6086c5cf903481432344664877680470484002804916b61e9c290845704c2000414d826704f2008c044821b061602c40ad855f125a035449786bf089226ca011c0050092098414d827916b60004041820902b603cc019892f0d1e03e464a893d0c1e0642002c02302e204842908131000a24bc22f8453125a21ac53f4023927a008c13a800f067a046473d8fbf143a0a4a011c0011e9224e449e8e75001e0cec51f82590cba02a46f58fbf0bd22ff436d804f0436048c15f86f3091e071c497855f1f3e054434640018242148400081010232047401180a1127202bc22f8453125a29fc20182671b6224f4051800f0676096432e8deb1f7e17a458f8bfd009e048c05682bf0de6123c7cf81410d190546287816481470484290804901e610f413081c9052a028c0448fbf05fa07b447340a9867609640548fbe815f0484057893d0be6028449c879d000204042938c970efe24a469b880106720e8c39e8b52815f008c000811d0232048429080af02a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2be49680af126a1b5c17f8561125e1554498856700ba24f43d681710f663b444ff40af85fe24b42aa80af0f5a017449e817112560a3c49d83e50f9224a41f38d51124d0f9e02e893d05fe24b42b0892f0ace155449885f3015e233447743e58f5a017449e8171051e27fc17f892d0aaa24c42b385f30f6632d4368428f85fe24b42b0892f0ace0174775893c8147038406c8d1c80bb017447780a3125e159408ecde10e91028e08e8819014624ac1f2828f1d5d0f9608e88191276207c02e88ef015e319c49a84dd112e24c2147c05d11de02bc1478413023a206449d881f18ce24d4051892b07ca000436c825f159e1a2c32e8399001e240c1118d6287cb047440c893b103e017447780af18ce2ee449a428f823a206449d881f0b56140208ecca900ba23bc08e89fd0e91047602e88ef015e028c49587b50aca15ac49884c513fa24bc7af8934815f24b42b682fe814720844fe805d11de386c4978821126a1d243ce856d0ab224b449884c51ebe32a202ec0a31c2e0172051c05d104227f405185511262159c496855d125e24d43bb841b09ba2c242808bf115da038406c85b51a39028e051892d00ba20846ce40a380ba20846c9805d104232a436285ed061a1edc497854b126201744108131051e09b449383e5023a3a341f380af01461862136c44916aa1e9c717810d04d609b426347b780ba20843db45ed80ba131441089fd195224d435b876d12761f3c2f689cb168a24ba3dbcc67168a24ec3e789ca8bdb152c2f6476d8e122e222f6c8210f9e272c3b687350bda1724516405d8f5a01723dac54b0ab21ec6497801311dd017602e892a8eef199c3d68777125605c449e879d00ba23ba3cec56b0e911dde49d87770ad615442ae88ef126224bc3ce85d91206037c584479d8eee15744978551126215ac47787b712762c2406a80df1206085c0d687ef0fe612e453247778cce1d8a31fc7bd0fce1da43fe859b0c7d1d8e3da86218f5a1d8c49a87b70e121d244778621125620843bb46218f6e1f843d683f100ba18823a4c7ad0f6a1d243b1c82b103e1d8a3a4c7b50f6e1f843a4879d104224ac3d888070fa621823f1c22b04a11f4e49a8d6b0c9a0bfc633892f15da104c3f083991d5e2fe44818f2f1f92146a3d8c7b50f3a208449582ff126a1edc633892f098a1c2436287491ad619343b483990ce21cd44818413102e03c4475479d926a1ed43ce87b68eef1ddc49e47638f6224aa3a4c76312761d246b7893c8e931eb40b887488f6f24ec3d6881913fe1ec60b8893c8ec724d43b1892b0f6a2084415879d927a1c243bbcd6b1bfa0bfa3bac4e917d51dbe7e481a28ec71eb40b8893d0fc2358c1cc8eaf07c22a0448182d904463f2c7e48fbb001d0a4e149876a8ea737ec481467f87c20dfa17fca5d12590aee5c182bb05fe1ab2311c64d0836108467d412389d2048a2dfc8b91279086e5d988b906720f2477487d517ea086c1af85bf0c46357424784910e3e328432d85e50ea628dc6d8893c8b7f0f2419c87d506be099c566882712722fd445c8ee9176616fc81c87530cfe134449e475387920ce43ea8ad904362fa415285950309188e667832304be188c25b833907923d0c7bb44299d2e10a234ac547139116063638f2a8a2b145445d436386c618ca2bec5810afa18aa292c5ef1b490d8e2bd863085930b241638ab0863f1674280423d8a02138426f89a6840b0bd47f541238a8e26aa076c2051e8902a61b1892d125e177c05480ed13d209f43f987d10e6103b649780ed0c1a24aa076c92b01521a5449785df06c62464091823d01da09fc4e887310bbe09fc4e886f30dde1bf418f84db0a4a2fd449345258bbe2d644f08cd1126a24a449887c90d8617cc2928cc5077a32d463a86dd862e2ab218fc27f0a3a10cc7cd892684ff1e343e887d316821472076c23d124e299407680f513a21cc437786ed0de6003c5fa833b19a224a43e48d9906761d4c13f89bb049108f621886dd01ea177c7b58ca1019a249c11e8ad718561d8c494423d819a351c11e831e8eb709640a04123925e1a542ef834502463dac3b24123923224bc34a8f89068a1d941a285df0a9229cc6dc8123082640e449a870d162d02a634a892f015224aa0c4c6f511dd02a65528f270c1a10ac3ad8189015203d4076800f0ec624a45788f270c1a1d943ad4763926233441cfc73d0ec502a6247848d0bbe14743c6839f080a02a43b2c93119a21d86001892683131d6c3068f8908562a94793848f091a177c3b0851f0a3a239c3c8878d09da0e7c4e88203080a12e40d58189154e0dfc6ae8cec8ec303d4076800f126233440018d49124d1d6e793860d0856177c4f48f830fe61e2c3c687bb1852145c07a80ed001e1d4c49880031a6e249c39a827f19d91d4e4b589308d2b24bc1b189390e9215842ae869512a51d263ad892a8e8f1cf422588b711661d1c546876b013a130c42f83c31b6d1d1e3818713164a369445e46998e261da21b1c363125d086e10d83c90672373a1b1c36312561a647c484590d2a24f449c802911de009c5398745924e1b3600189308d77002c714436388b21aec49586950d9a0d8a373cdf9124d1b365398f89127a24e4498800310e6249a34ac5df104e09f43f989e91f061f4439884b10f6236c4366436392563e2435d891906c603344e886fd1272) (ReplayFast.packedGroup 6 0xabe33182af0df525b63f78f211cae0a224b5c4330ab6174428b40db89c2036c28149658c521dca4b0c01b195e38c470a46238846188a2b8ccaf0cee2c2c33a870b0ae2194411e491f8846038458549198fa2247a2a5c4b1096a145a0b4c1691231097e12f8918858b152c48c402b8056246215dc2c505752576796891881530b14054465f858a197a0a6c14d12312556162897c8447088c48c49539d06246241fc83f1231253e7eb8918929b2a5c48c494b9cd224624a4cda7123124fe5368918926f2bec48c492597722462344c68912310116022891892472f5c48c492199fa246248fce491231246e6328918826704cc48c4917858a3c7a440c8811231245661f891892273c0c48c42d385a62462094c129123124466658918921f311c48c490d9eca2462485ca17123124264e18918920f3a1448c49019e8624623fbc7f7123123ce67a891891e32eac48c48ed978e2462475cf8d1231237e4ba891891af294448c42d985b22462468cbf912310b5616a8918850b0a1448c48cf858a328a464caef1231230e1628c2691732d9448c48b7858a3572455cc331231228661b8918913f2cd448c489997ca246244bcb7f123122561628b82911b2f6448c488b95c62462439ca871231219653c891890b3284448c406780ce2462031c06312310b5e16b8918859f0b3c48c407b858a01ea158c2b112310abe15789188e471c8c48c47218e422462398c2c50e6101b60368918855b0ab448c43238646246203bc2c500ed0af616282bc90a726c448c42e385c6246216fc2df12310b86170891880e701cc48c407180e22462035c06b12311ca639489188e571cac48c42dd85ba2462172c2e512311c9e393891884af095c48c426384c62462192c32512310d2e2e6834a90931f541bf483191ea111c291481f87463d0451a48078aa6190a401c3090ea91fe606f8b208ad728d420342b58ad62462139c66304e60ad412447c7810e081c61c44878a9a121a155c2ab1231121e27489c71b8a003a1e9c295052e015436f42db85b624620c6ca7b08a21b540a78ab5001d05a619d8cb704ea2aec1e98053175502e626f85ef0f8e121c3cc87fd0e82331c6b980af195a0c7c73184b30c5e21144558875003e063405c883d19b205a23e9c7991c1d1c7641c88df0e391f3e3e28d068a2b311409780831bb90d8e5908cad0a064154438886f0706235c30184b2816304343d7863306c6235c46a85af0b5602c428a47b789be212482a47b582c603040b247b38f22368c51047af9efe18c23d3c4cd10be23222f4caa90bd2205a3a3c64d0e7a1e946f189990a4a112c3a388b71166225465e87690ed6132c18d479d8dfa3a023bbcdbb089d1dd661a87ff04ce38f23b1c24b1dc11d26302864283db02840f6469d862e1a7238ac42117261c5236cc55b131d1b5e66789188da70ec463b414189d213b470384531cfe0502368c83304f91b2e2e887f08d7f1dcc176876886a71e6c1a946b5869e249a358c05d12720dbc477805d12720dac350c001124d097e36d825f1d3102461e680908cc304347108c808ca703141a146219dca246212dc25b123117b67288f6309d612d4249456d8cc2003a2b5c0cd1429159e53082828acb12bc69e86a108f91586388876a8abb317c3b442a38ca60a8a2acc6c91711155602e89390d6a1b0c35e89350cb22e1a2a8c5f52089152e77f8c308a37146c28c84130b36384a285cb211632007c07244c78b3e1d744fb43e78b5e3402049c4c5117627cc458844f100611a404a801901261db452f842887cb2b842458cd2851f151c3ba411d8fb62a0440b40af9e0e12cc42b405d8f5a017449e8171125604744158ca9023a02bc02e893d051e24d43b185511b5d0c9e7ea891885ff327c48c428f823a017449e87ad02e224ac41589fc823b02bc22c805d127a0a3c47782ff1b62156408e42ff85fe017414788ef015e116419384c70aca24bc3658c6712690c9e17f828f11de02bc4f289af126a319c49742ff8f5a017449e8171051e23bc057845913fe2c041f3428f80ba24f405784c50f5a05c41f28903051e24ec4ff8ca90d7e34a4546428f80ba24f414787c907ca240c17f892f026202bc22c87ad02e224ac2d58c67126a0c9c3f343f99d2a26041fc43278dfa1c441938918851f24a43d6805d127a05c449583e512062d5c4ff8ecb015e0bfc4978c67126a017449e87ad02e224ac147892687cb0bfc49780af098a2caa17fc05d127a02bc22c83e51b620bfc493850b19510bfe1f2893100ba24f4014810d1a5a0bfc494450b80ba24f43d6817113fe1ef41f289310be602bc22c8db114ea114c26387af0ffa1cd44c086b0898f329431043e58a960f944fc42ff85fe017449e80af08b20f9e6d88ca885ff017449e87ad02e20bfc4ff43e59bc2188217fc05d127a04c41a283e505fe35ac2a587a312610bfe057845900ba24f46d884551c66104c17f43e582620d14057845900ba24f422383e51b62152c6f088ec87cb017449e84470f4a02bc6b58ab70da6152c4988be70be60f0c1f383e50a16131c49a8659158e260c4698796898f13143628ea708d600f46da43e580ba0f921f3c44700ba104c1f2c3e5126a196452943e580ba24f43de8ea70ffa166c2d9873512061aac6fd8a0685ff152c2748fa0851f16ac3de83450fce1bf43888c7d1231)) (q (ReplayFast.packedGroup 6 0x10c49386e10016002412585fb04c20b1649a81b1862a1c3463186c30ee62ac433b892d097a143436a8c5908fd02ee497801311de01f407782d100da40a40ee893d0cfe3f2c6a6899b0e461c6a057c92f002616ac05787790f3233a44f088ef127a2d2c280839901aa104c6b18397120606c46118339129a0f7c3ed82d911be003c0338043058a00dc25482d4815f24bc0098d6307320e5c48188ef05b23f24057800f00da0b3c81487bf017627dc37e871a815f23bc48185ab2066088c2858931127a218c3de8d730be602ba167c92f0b561c5449a83991206004c477839711e624b474783fd0e1e156205dc399120624bc00988ef1ac60e5c16c8fc90b561ac44608869059e142c007806d205202ec036843f00fa35ec42f8633080236ac25e830d127a1f6c33f8e888177358c1cb8399120624bc2d588c110d20b3c45d88d500fe0b9c1d983f7017618aa285c8ef120602d4819850b126102ee2f580130d6216ac3f087ad07e203e441a893d0c063bec590850b07be02ec05b86b487ef0e64481892f002623bc6b1839705b23f247e584bd0c4e2e4449e8223001e01b48148089064a2f0a1d9c92f0d6216ac6b183970732240c6de82cf925e004c47782d91f9201f41d183f71e02248c319862f092612f40df80732052317c17383b3075a3f2c4768089127a249c6a6800f184612bc0218bc3059e00da398ca0906720ab476b408190aa020445488e308be0a4a33fc2ab0cfd01e615880788e5f0ce41da460b8c1624f238dc93f121d1c1e0458a351102240c2d68ce48173167405c46bb8b6a1c6c3f3463786da148a30ec4eb0abe170c28c46199e02240a304cc4502b917fe36280070cee32bc74345f1835a240a056c0ad08fd014604184d300a2120c0b187b508a204ba2e9c721129d144e09284e90b2a163c06985132021172e2e689028aab0ce44f5453b8f7a34da258c5cb120510d664c8aa0877f1e443e4877485531814154859886ef18147374361877623ea193c435064d0d66302880685ef037c49742118c1227320f9c3bb101104b60e28a130b2204b20e5c41b0842108c66d41398c9e1c1c339411d861a2efa054c2f7057901f619f8341001e01f41b081f300ba0474077835906ee084409c80a9058213dc19c876501de2fcc0e54361827224aa1acc13900fa17647d5882912550c8619084068583017449c41cb8092101c0ad81651746047c2b7407d82720474077807d06ee24aa03ec139023a14ec03e878f12560cfc1088817112a0b0203ec11d03e604e402e892b01de012403e815b02ca18dc0e542c19822367a0f9c0ef023a04e44958377081504e61088c4b0f2a0cfc0f981390f1e0efc16041f3823a03bc2aa83590bbe07ca1acc2c100ba04742aa836101de2f2c249853b04221e3c3c984b106b2205c39a8939062a1af46588771098a24d43f2892c8aab0fc443a82108a7704740778341067214c21bbc377146914c602485308273174c2af81388a6305940ad85331c3112c6540837786ee279a1bdc37b02c1084603680ef023a068c1bd902902c324fc13282da823b3f2c3a7820f10ea083c495811d13361e3c3f885311f9603bc3ca879304223ee461484b102c1084608e899b0092084410780ef06820ce43c9849302f606ac016802f159614ec3f28b3b0da2223c2b785f08a8729c4496453b8f1e04744cd87f10e6214c2258c04901de1bf43988f2300de12c401b824b127224d44978f91156224b45a685428a631e3c3fb89070925058608e8211040203bc3ca893d03ba3be42a6861d1266124c21c85dd11cd047608e85551f960adc3c787930bfe1bec13d89db0e5d04767e587930bfe1554106820f01de012413d8d130d6629cc08e86e91279047608e85310a7605822aacfcb056e1e3c3c985ff0df61bf4370849105ce08341088201041e076407783390d7624f4540811d140231542f5861911ca250c40c8723124e24ac18a8939125e15542878c4d0996401442b49439f96083435d893d15020844500820f00ba20d2397c72f0e9f01b413289128d77083c3748491040208443fa861b00ba083c19c87951b4611545b686bb10663cca35dc74f0d7521d6625892a8e9f1fd44a1800312ae25c436945ff9f960adc107830706120bf43a78c55127a17fc374c92f01f224aa35dc17112b117fe07783410d76239a0b5c32f0bfe235443a88bb02d61ba468849c189d21524728482b8422240a3dcc82b0f7126ee02787b51bb526ce0458a34936305c449549af988a0e141be81d10195081610281bf041126ae2cd85b30a3e03c60788902932b390c4de4147937a051a4c7c1f51c86052a4c4c0cd0dad1d262e28748930f10d45a648a78862229c07584ed1ac90fe653f84530a4204841fc414194fe1b3c32c8d35158e05024c1c5d3120514b6296816502be013c562497f968620a210bc21712050a6e2098c7b053525f64148aa092f719cc338824f049a394a455c34106fe0e04155818102fa0224455893f00d60b924bcc7990779236e2748e2c84bf0c8c12f47cd829e29ec00747bf8f7e1c045ff410f821e269a022c17f11b624fc02280888f971f2c60f46758efa1f347ad867492ef205c4098c950eaa3c5c40d425384a60e724bac1e313e525ce184852c83f3041c06b8144822304440fc4567907a349a14ec567053925c64bc87bd12f5) (ReplayFast.packedGroup 6 0xe8c4688061001e0d041c080c901a201a449388ab049625844988557177501a66058f851f32377c35340658b1a019420083a3070201844694065926a12f4186876700c2374c47082ad135a192c33286730daa092c77086a908fd0186041893f00c60994172401b815e24ec49782d10026077449e8a8111a200bc0448043120616b40f88633097a277c2f588ef1b0a24b400d884907020ac40be817f001e124c02580710e5610bc25d881712ee15942ab84f50f2e017e352869f08fd006e4978043120607c44c985ad003600b449a86c3015e24ec168801303ba24f454088d1005e02240d789df0bd6036c3588793065a0d0419c8977102e003c67489270e6a00447188383108a21c441e805f069a286470a86ff08cd017e48185ad1b0a24b40f889930d86277c35882670452258436a8ec5126100be057893b125e00b40ee893d126a010c48189df0bd616b406d82d10d620b9c1f0867f10e62344196834119d2249c24c8817001e1cd43a8801100363a740818844805b24bc021890313be17ac057893b05a21eb41f89019005e0aac39386d71216021401682fd05f6205c419402d85c2226416e802d00e900be057893b125e010c48189df0bd607c42d682d10d621eb480c87270dae242c034826300be17942c68589005e0b94186840107460e043c9832700c100be13185eb005e018c346868f01121e4c32c83811502074449e80651ff101a649780431206277c2f581f10b5a02bc49d82d1002623bc35887ad0e4e1b5c4858a0900be1794469895111c20e8c1568401061a0b94000890900ea0a0c04f885900c33614496405f925e0b4436b8727120607c41f884af096e1a341728659061a100441983a312ed010e49780af12760b4400988ef0f5a0fc4021805f00c201a47dc8fcb1e1a124c32d8ad70b3632643f6807d0f5a20cc08984130d1a01bc0c7880b016901be4248fd9133d01a61688fb9002623bc03e83f1010a01a4540830106121b442e68c99016a124a034c8491e020adc2494061808624bc00988ef00fa02bc49d81dd127a01bc03483e100c101be16c8223001d01a6497801303ba24f403783df124e33a41d180af127623bc03e80690106017c7e58f0d126a010c16880bb088a124c0c781a102ba05da0d0c1dd127a02d461e8735207232c20c7c37905721dba0bbc6e100be010c497801311de01f435886fd16521bcc3778177062a2a643618401001e24b43b98629044e12f426180b30362092c1278249047a099c13b828d0cda2f2434d40bb925e004c4778fcb126a02bc49d86b10bc23fa406a8fc901d232b405d86fd1e2224b418a86c30802143c65887730c5234bc39a8b2118b215b413b86b280df02bc49d892f002623bc03e81dd127a01a4041805f1f963c3449a804310923f6400782d90572266c24981ad01aa02ec037815d9f6e039654c892c817724bc49a870d15321b0c4968e6b099e329a037c06f125e02bc49d801311de3f2c02f807d1092010c0ee893d1fb2003c15c899b035a035465682d9126a1bf47518315153224b40008927169a143c29b406f925e02bc49d801311de3f2c02f807d1092010c0ee893d1fb2003c15c899b035a03546568f0d09260b640348935126213d45848a1f125a104c26780b309760c3437e86c30002249c65887730a1e27d45b5406981122a045c2405f808624bc00988ef00fa02bc49d806900be020c0b98a3d03ba2a0449e4069925e004c477807d010a077449e8a8100c321247ec82b3001d017e497801311de01f4057893b05a202240338069013e018402f838502f6068456b405f815e24ec497801311de3f2c021807d0f5a017c7e4800f057a0d2c8198c991d9a196c498859b1632104c5b1856f0f69017e057893b125e004c477807d05a21ac43d683f10cba0ae44cd8493047e1b4413e805f0fe215e44478f010696202c67489270dfa24c41d180d5062a265c59084010a6e189472386b280c302240348067125e004c477807d015e24ec35881dd126a24f40308493111e3c041a589310746035459083150e1a1b0c4b2840080c324bc0098043011201a42228935014a027c03388ef1f96016403e80af12760b4418a870d0d861dac39a8061070a02d40bb819f0dde01ba030c92f002623bc15c8fc900c102d61c286fb02ee198c007406f892224bc057893b05a2004c4778a99125a1e5c27a855702ba14e40c74061925e004c49a8043031623bc15082b9001e02d481981771262245c26e859b0a061404285801f10ce0c543868841049a0b32021c92f002623bc03e80af127603bc1a5804300de018424981dd127a2a0451e884902e638d2021c92f0b1624bc00988ef01de02bc49d80bb00fa0d2c1688043035a2b5c1068fcb126a2a0442482b709262a64361892d009610bc01b824b195e00040d88926808724bc00988ef01de02bc49d90290176002c03e82d11336010c1ef8c23147a225437c82b70bd20b3c0444043815e24ec4cd86e10b3624bc00988ef01de40a405d807d0016002416887ad124e039442488950df20adc04480430226104c01b824b059e04bc7f3856f0fca0b12167c817068e1e5a089c50109b61e5a072c92719d202bc49d899b0b3624bc00988ef01de02ec008818b0d620e8c5408043059e00dc2098509163214043c384e109320d3c0728d4502250b3e497801311de))) (q (q (ReplayFast.packedGroup 6 0x77400089270c4e05c40018a1d01e22d644984627943a0fba310c51d0a32335431043dd87de1b2c3f98c4107ba188631e85f08c3f0f8c3f7461b858e38aa30bc7d10e461b2a169c7d505a5182639184928a1715240c6850a813f0e2c1f74077880207641ca85f1034e01dc04f86088c2b33542f846118ca22d1c1a7460f84ee1cca303c60b074117a630586948b63013c26fc31106120222241c2d5070d0d0e15982a1092503ae0758aca857b002c1a140918922021c15e809088f711ec6fa8482894b236c26f8c8680b71c642d8805b082e12922f3c17b15b1104610784108bcb105c4f945e187c63eaa2ceca0911d604a4249859d0b9224322ceca0911d604a4249859d1242196456389ac8b3b24ec50488eb0252124c3de84eb0fbe05c43cc873d0ffa0e642f584b10b39177e4978397062a0e5449d876b07de1e721efc1710f5a0fc4485890d07c6174211fc6c3196108e61238239047e0d7c31c8e7107bd177627485470c1614fa2ecc55708ad175e03381a88ba733540d580331ee2110a2e6c5eb02022a222e3c0670be116760bd85988b17157c07889830a31162607888e4839b0ac4248891106fe07340c245658dfa1c4450486868a9712c45124539859e0e0a289c0f11306147a0a8c2cf02a21432287c2ad01a205ec1c2450d851a0b3c1d3401f885227cc01d801f18d90c4e274854b0625142e27488db190e295c0e984f9814e0f5227ac7350bd60e82273c3ef0fdd13862a084df83a60f5226cc73506f1133e764891086571e5c19583808097012c077816489770c0423344b780a6134c03380b2895f01cc17244ad888a1faa233c3a110060e1a153c5cb092508863d582a68317062c11044458316179221dc18b0bcd03f60c580fc80f7062c03d4185831606120c1c18b0305068e0d18902835306a448141ab8356240a0d3c1a71205085610a8902886b1764481442f8bae240a1fbc5c71205080610089028407080c481406780ce240a036c06d120503be077890281eb03d448141998332240a109c213120508361068902841f083c48143ef8bbe240a074c0e9120501ce039890287db177448143eb8bc2240a0bdc17b120506760ce8902833f067c481417582ea240a0b9c1731205066e0cd890282f305e448143e38fea20ca1f0c7f510590f7e3fa83ea87b31fd41f743d78fea20ba1eac7f50c350f3e3fa875887671fd43ab43a98fea187a1d3c81712790e86407893c870f204c49e4383902224f21bcc81512790d8e307893c8697208c49e43478e9624f2193c61512790c7e1f0893c86330f8c49e431187b224f2184c3d712790c06308893c85f7185c49e42e18ea224f216cc3cf12790b561ea893c85a3203449e42cf87be24f2162c81d12790ade410893c85671f6449e42a18fae24f2146c7db12790a262a489d285031eac33041238f4a048a13ec7a50501098e3268c4e847b0cf428942318f321ff2113c3c12099088e066896c83cb16d438a41bd8f360e9a0dbc0cd086906c63648b4282231eac08841ad8d8a1db20d0c4df063d063e00c8d3e82fb1ef43ff4177878606da0aeca2b058104be0668ad6822739dc0b841038d6224aa02fc05f02e103b63ef83ec80f31f7403c40d1867e2522065c3870de9018e031891481771e1411840b58cb6174a00dc5c5003502be4af82c0814b09845414083814a12b203ec12f0196323a03ac7ef0fda3c84391828880e31ecc453406f81da240a035c013125e25744a740698e6a300449e40658c0e24f2021c5db12a500be40d893c805b358c1cc807d1205006e4148d82801b02bc497893b001a24a400d802d002623bc0008927074a1ac4674832f069a0d3c1c58a2b005e0ba471885111ba100be0de82d10d62004c21d859b0b3a16a431286d7080224d418c838313e621c482a87ca805b006c057893b0d620034494892f002623bc000892707160e94674832f069e0b44515802d062210ec2cd86d7126a00bc1fe801311de000449383a50d6233a4197838b069e0c4421d859d1f8e335c3188dc70ece24b476d841309f22d343e584e7126100be1d2832f069a193413583fd0c621d9c75a8671189e094427f84f9110633dc3c4402d8d62004c4778001124e0e942008ce9065e0d3c1c58cd7145600b46bd802f087500b651586b1002623bc0008927074a1004021838b120633a4197834d069e0b4428884d904d21dc43b589090c5200b449a87b70a06140400f80b70cd219bc33a878880bf1e6465d404383ca0ea4200402d8dc21bfc0168934805f18a464287710dc61dca016c6211d79006e77a800d8086240c1ca80af12760194391872b092615e437e892f002623bc017801b0106010c48185ad05a2277c2f5802d03ba24f46c2892d1f6e07c44c989350d8618cc25e80db0d6200044938ce91c62017c034800d001d01a636182271242193475a8c4f000d017e009801100c634743398671000e104c1988229122a12641a880d506c50036391872b09260024006834109e6060475183a10fd21e5c4078d6d00bd0196497801311de00bc00d80830086240c2d680af12760b444ef802d03ba24f46c2892d1f6e07c44c989350d8618cc3588e811e120194249806b00d20c343b382e50002249c03088970496003c4b08ab114f624c2034c9030b5a361449681f1132624d436189df0bd6004c47786b10802) (ReplayFast.packedGroup 6 0x22fc13c8a3306be2f8419e84830c1604aa21fc33907fe05bc109847086f30d2c10b82d5081e2e8c1b1838706f21e3c150869116a50676167888c83370e8c4504199851a2344155823906fa0d040ce819b0332239c2fd82da83c3260c2af80f103c110661d18c8901411026033821307d60b5c01885f087c71bbc3768c1287bb0cfc28742d78e5612ba0d4c17b0bae06a451a82d706f90ed622886d509121aac13d86ed07650b0e21a8faa8017002c1618160875f0fb403985f0836b07fc0da8144875b1ef442f900911ba09f2046c3930119079e35e873d0ac1065e46c842682df37740b98088811b1ef41b685b901be2f54380870f03b62b842818cc31182079c43c814b02de02340cb437b86da1e7c0868350867717ac26c432d9e96052217fc2ff0406084c44f8408863f084c044421f843e362a18cc32909bd0c4e146831905f108e6146831f04710be60b983808483019c0444225924e23bc086852a83d30e7c49441c385aa0e0a072c1eb0c5d016e25f805a813f0d8c5d1406b8c160e1a012c78f065a01ac3f7802512520cb4009809f125d01ae0128929071601aa067c05d125a15d426285210f5d01ae07283f100d6009419687e1002624bc3c7813107de26244a987f100be1c8c0178493019e003c07a806d05f206ac0e1822508320582067c7950f1e031406781ab0b32069c033832704490396012833b124e0c4c120406b9dea00961968013125e1e3c19c88d3124e01ac01283b1072a03d427383ef11ce3c54017843301ca24d2035c013125e0cb4469837b03d21e3c0218339124e0b043c9802507460eb41d883af076a166c2e885c919ca2c74317899300d6124c42285eb126a1b8445983a71c2a1cd41a3844b06a50ed619c8927065a0b0401283af07620eb4009892f11a60dec0f4878f00861ac43f88fab13121bf4391802f126a124c4c986c30af22abc422885f13e622b446e8d230826117c56584c501aa35dc3d7437b8f1e010c07a83ef00da1fc40d5872302f6124a196c6b10582004c497832d0f2624ec1d28abf10c2312c19c892719d20dec2cd84b107da260c24c806b092607dc49a86e11c6218cc3848ede86f724ec1d2886118962afc0368013125e03d42f881ab03860dea1d2c8d31ac500963f082410682003c1a2891d065a2cf4498805d07e2004c4978793004a017c21e83a50bc206421d2c013125e17241f7839500d500961208341001e00441a2891d065a2cf449882c119d20d3c080834d04ce004c497878f0f2617740fb8401004a166c2ed85c907de10fc24983950f520d1c15887230df50096186831504ca0a5401a802511cd0906009892f068a24743c7832d0262002c19f8241047609141608ce912520d3c59e810112620e940fb838b08020c346b18861071220fc6bc804313120b6c249805f00ce0c041448f46874b0cb41a781010bba151c3e4882510010c4e1d2892885f303d44b785f085a701b407785f084730aac1bf41f98016380c17c8b308303261c3e641679e760d047648380824319e47e8410b80ce01b451a88d1001e0d047648ddc81f7260c2a38217013723e42f8405f9276026c0b887990d6207743d683f102160fbc090892907560e2402f83bd0f9e03ec6c087f107c61e3c3c68a6507ba162c24a807301ea3b0c477800f19c62f34498812304ae249c11c82e281f705c4090892900be17ac08583f1071232e40ee83ef0f5a1c8c3958a6509261fbc275859907c618842c58179030203d44778931001e03ec373412183ba042c1f7817107e202bc49689350f5a1f5427387f107c61bf409081811262059c2af80f11056078630a851282cf0c546558b2d02e208fc3a086b10f3223bc62684c10992059c5e6824909c638320c0c547062504863ea81dd07de1fc42738043024213ac0bd8d550c6a232a0b3c1710f321f3c18a823f189a10043a084c103c22c0a090c0430c11042e0b883f10f321ac4057892d126a07743d6839502420f8c2e88a1d0faa3a0430b80430dfa124c2bc84eb1aaa157c2a3863511de24c42cc81e903f22cbc0b38ead030236fc12487cf19c6248400780110bfe1944338841713e62f34085424987460ec4397892682430b4c50e409b824215b40b881dd12ce17442ad86b10f3224d4361809b1d02185c02186fd092613ac08c896b0826234c33886770c961e1412585551b32249c49883b1069a3d3413388ef03f6003c1568248813705c43cc86b10d86156c22c84f7062a1c34596823f0ee61cd425e83b50802076404d86410bd620043be86710ce6008446343b587460ec44938339000226041da838119e23ab22b6cef503ba05c44b385d10ab61ac43cc856d125224c41d5805f19720ef43e785eb0bf217f430f88ef19c60e2c07d89f3124e125430b849309d6152c737896b1bf2003a30fc9670ba2156c50e858f81e2029c099456d9252017c65c8eb08243077409088ef126a15b449483ab0f92017c64685eb126231dc643456d82e21ac43d683f10b1e187c2b64627892e3aa230fc17103ee187c1ca83ee8c3f15245ac8db901aa104c0a2810111b61ae432690791475163e3ea81f702e21eb41f8893113ae166c30f456d87c60b4a090c1710c4e048449880030d4104860ee85210ada048431c456d89d2368c2528c8714f6234c2b6858e8c7307740b889270762158c358867c8c4f)) (q (ReplayFast.packedGroup 6 0x544954081968e0202064c9bd1c45029e4cc8d7d01030124710884d10ae0104685404997f6051a00ac2c10222012449a80450d62003427b900b0e1a0c5447781f7189a131426584c3080208fc17a808106ea1dec0c7801500f30a4c4288040809324ac16081110092011449a86b1001a0fbc0788589062a00041c48a99125224b42b1875f0a3e3824215807900ee0e8c340407981e2158c2a58b4080a7099c1aa40499256312c022c92b00a60444024807905821a844938b15001a23bc0128043143a0b3c0ce88d110e60e0424985930b2a14340a8869f0d4e011203cc04912560444029893500ba24e436186a1162a1ec435883ef008623bc3f887ef124e00940fb86fd0e46124c27585110f2e19cc338824b08262b2c06a8753028a09d41238101033e0d9c16888ca809324ac088804900a624d41608079001a2c54021838b06d607c471886c311de24a401280a70926172427587f10a221bf4557867108262b2c08c80d517f635dc42f893111ba152406740a7804a2c543708723056224440e687ed0fe22124064859b05a2191c053892d051224c203cc38b06d607c471886c3162a04c40068043125201e432680eb1f16124c3f884eb0dfa098c33884130a2e15342b18931125a2e24224822081d707c458a84910dc21c8c15880d10fda1fc42cd8b1d125a158c053893109d2368c469800f10920b445dd40a786d607c44c889971b5101e658a8043071601e47c58b5f0d862abc0f8836b1f160e2c7188929092624842bc84871262265c4c989f31a46104c0758df3159501e603c8928809324ac0888053162a24d40248013004a07dc1b4892f07de010c0ae87f10dfa1c8c55784931c6213ac28886710ce6104c0108acb01aa1d4c23a81448093012447789350d6e014c1a280a70c410b8e036826505c60b9437b893f05f60e82221c00f057b0d04267417980da0994445404980a60d1449a862100921b0c47780a7962a0fbc3f887230dfa010c49a80f10aaa124c27580a71596104c33885110ac6174c22181790579155607885550925012658a83ef0fde268c3f88723008613dc67588fd09d617d4078851d0a3205d4502893f19aa110c02482650dca002a31cc4ef06022a220d0c41b034234cc2d4825084033c843f687ef0e460a9a0bac20102ea069a2fac4bf00f23f3c2fa855519d63a022fac0ef0aeb03a4007455582f609040d5806d11a5067e0ba819f127e0b6a26cc5751aa90556361841b098a06840d88463007a113c4dc88b3197a1afa083c155020e112a21ccd250bea20121fec4211a6501e6391807880a7014c49d4063804a0a3425f8607059e15543a9819d0702124c257843900c5014e4958111126a0ff400981f7004a1c2416087ad07320dbc3618835071a24a414684bf0626181c11c893f00a613640ce84f50eaa24b42fc89810daa1d8a029c7ad022224d40298eb90506092c6cd40538d861c2427a892d0bf21b5402989c487fb0ff449d462182220b0428dc00d12550ff64958111126a0b0447787ad106a1b0c384800d07fa0e64496838d0a3624a21fec6c30e120e340d6892907fa188231ac2e505ba019c03689b71e8d189e38489f70d86384c551870500423aa430b84c303ea078c1abc3570ee51796262870913ee1b0c3198e130e0a07d40f185e48a3712fc07885630a361e5470386070866018a310c28d09eb13146e3803789ea1da201ac06d04ca00d401b4555859e155203cc34700f1090610682408c3f05ec0d5461793ee18cc38286271c2517e64fb8aa30cee19cc2d7864f0adb3a5c22f455582f60e02002c79109d20012288c64b0f2d0836106860686bf0d7c5318364881b0b841c1409f8696144404f840c886b175c65985f0822304441a584351e2514e6191840c8a57019c2eb8bf70be114461a5828d070d10d6088834b043e137a206c21708190a861508347070504b62a3860b0bba04b432141fd86960b6448d4111822214e449d892b03fa04441cb8399004a260c1c6852a83fb23bc4958c4b127624ac1cc81110abe24ac41580f1130635a46b184d303c10446495892f002617e447786170222154c2aa8395086904462fc89350582185c495892f002623bc35086c3062a1c3400988ef005e1dcc25e81110ad20e5441584350c9104460178b15126224b43618cb10e6a0c54386877306d61e7c009841b0ada132433887850706044428883a303fa1002030c061001d185e2fc8075805e2c5403a45f990ea17e230ac0550ad237240a946098f6224aa2fcc935125624bc00988ef125e0b0449d83990bf1181e1898239011117e6384838d1252176c496802d09a720ac1898239127e022403384d3173107960f2871718d234cc55187050fce108c12687c1134d178641581e085bf2ba416f456181be1582051c6c30e123d5405186708bb7106c3638d3317e216d4128456d88362c240ca8b188ac31c247364555805e2c5430586070c8625cc1c34539962a143a295c929042b08e4189808900ce08542eb85f101ea12ba0ccc1990111144e06a85f08a1f00bc4c24503868e1bea271c4350fdd094620d86c71e2219dc3388d23003a194441c887d04a113661468538897f0a341ee44af851a0f7424ccec9001d09061898239048217c2129ce130fce1c1421087c10f86094a238c3c911420ffc45f420b964e0b541a580270416) (q (ReplayFast.packedGroup 6 0x3fc024801507e200d449a40b1872624a201ac1eb0b662c742b08626803b24d408880150092010c07f805d02621f84191801d0dea0b5414580dd1142080c1098089206a09e41af8b1b001e01b4132816105ca05343798efd009a055c3968ae7096a06aa00ec3230262007416a80dd114207641018213011240d413c810106be2c6c0a28149006a003a00ec2c10d860c8c38483f1003a24a40a180b1098a1afc2f24143897e0b64146859b0b5624bc0a18199011e3bda0ccc5f1034e01b425740b18e121b0c1298626803b249c1608ce90d861c243e1832f19e61f9c0d6801d0ab2131435f876901622684448401d85821b0c384892719d233cc3e187e7035a37bc49783e7065e27dc49681990366063c1a7814502920edc00e899483671b0c326899904c619c410487371d5106b60fa862906ad066638486c313ee17e41238caf03ea1afc4f941858ab2137c57b40ff81fe23bc02187e100920054191819912520b644508fd1040e08e415588d306820df413281851dfa0b720ccc3930085057620783a309be013c14a815d02c503fe0248015022203fc0cc88ee833f0b644504199841e24bc45080f1033a137c1d784d500ce2f7a0a1c2d90406084c0cc40ff926a010c024801507e204442d582c120161c2412940e589be102a06ec2d5196d011668e8672806b035401c80348087011449d8049002a0b1458a891900863642022c93b01ba050c160892f002a16fc08885ad0f5a005449a8189008a23bc17b81eb0ff203fc64880e5028a24c449684db0b9901163d6818919d216b458a82c50c9a1ae406d88ef124e0bdc0f587f9029603fc64881db141a32b400c8787008a04e441d838304d6300a0b2c58708cd050e0248015058a2f3c45c821909bd037606e893a82730e8c7a084de82570c8c208412182aa099c5ee40dd802a01241628b150401035e15387ee812f15346eb8fdd0f8e05945d186e51fa101e602a86d502420592024c049033e035c02481430f5a025c00a8111126a0b1458a807911de062416a898116a632dc241840d06ca1e5419e800f03a6022409585a10a6604f40188dd7125a03fc49740d78092067c0248143012e00540888935058a2c54805870d00f223bc0f589930dba13d449686d5027224bc06b8101031e249c16a8d3881af05140a480dd01ae01044bd884d0ca220ea0c7c101021a236c498413983d616b406f8b2b11b234cc0a584bd18b2180203cc2c5030e0e3a024c1110286012449d89350e2e1eb400a900b00f2043c0c4828b014f255449440798e2e0fc40d988ef072227dc36e8929051a0b64145892719d201e426281ad0ed21afc39a85e5074e16bc16385eb027225d46e34079814e1c5c36e89f707220ac415b824d049e0b1c3b984c300f201fc179852f19c101e63b984c3168e0a4c685818f00f10ade05387170dba27dc72d81390bf2091c1f388bb03c61afc42b42b18e2e1da41658247954618a42fc41e584060c7a0d9c717021f083c013839112520a3416c8321080e0c34194876b1eba05bc39a88d3074e03bc29840498286025c00a8111126a0b14805865f058a2c54273892f0e1a1eb408385bf11de249c674818900920934127810f083613d4237813b0361043e38686dd125a1b5404086bf157a130c39a82f30e76304c297810f1261012638686dd1cce3e4433b8673123e19440248abd05e60bd479e4049968e0324024834f036613fc0df862e8243392c5d181208287025c00a8939056e32a2079c00901e623a2053c5ab03c9025e0a18015022224d416087ad0d72025c477893b0e2e091c1cd83910496093412789290dba0a2c4938189014d0a2e16c828d087d029e49a86b90c9a19c4088879b0f5a00541f889991afa029c14981af03c6342c5d1828b0072116422e86df136a31ca149c3c71bd2215a145c617029216bc0c740a78d72193463380a682a316b406f80db0d2d025e58a8015058a0b0449a86b9028604440a888ef03d61c3427a809682a32c5416286b90f5a193447785bf124e06243868eb50dba098c12684e7125e2d14053414382860054088893505820544386892d127607362ac839107360c34494820f0399091e38b8ab082a30b0449a86b90f5a050c00a8111058a2c5438686df125a1314558824b0ee60c3414b829f04ce013c78d84df02a224c211fcfdd1bae0a7a0e6c2d9080d05760808052828724d4088801502ba050c0cfc39b1275054600a89350c9a0e0c1c3873505f606f45d1826707a5050e00a8027126a04440a889270d6e1c340ae80550c9a0b1458a818712520cbc0cf892f0ac60734125814308ae19c4209847d097a1da439a822109be0e0a110c027043226ea0a1cb15002a050c02a84e91b46051c1e98bd3001e046c5074147962a0b141948ba309be051a0e6c935051605420cfc79b0d6e1c3432685ad156209341278d330546188c06d84211d7e269a0a8c15100290576107810702a2067449d815d125d0676078849c82bb1c346f78ab107221f0449482c705b214dc78e840682a324e40a1c2b714b1041e10782c508160c6420840978f361934361870d03d62ac4126824f0ce2264c36e809712f610940c780d71152052c0a1885d110a0db408340978c463242022c84d11aa010430180970c5900564958015072a01120a3c2fb070d03ae24285d908fd033e548829c802b) (ReplayFast.packedGroup 6 0x1c243de80050c9a1cf47698205196900ee49a80150e122f542cd800511de24ac4968143008a151c04d892908e22484493803b02c3085c3a981578be2069c0368498813724c44778005002a0e4c0f98217124e228459b8ba50ea6171a022c143125a24ac49a8709002a2f542cd800502ae24a42388921124e00ec10b8753013500ee49a87090d8600545ea87bd000a064c0ca85bb0b4e05140a581db020a00f401d85ff008a38146618d1d04561baa0abc92d125624d400a87990e122f542cd80050726085c0ab86410bd6066c5bb4157802a1e6449a839312f21c243618bd50b36001425e80830ee617c406a8ccd112200f46874143925a24d400a87bd165e0a3c49840fb8da61a82073c3990bc102fe4778931124e0ec441840b792520eac49540a390c224aa040cbad09c214f202dc08905560df2020c27710c90016051845901020fc400a80050f7a0b048058799126a1eb438680b709ee0e445ea805b073624a40208ee9124e02fc4778189026e085c07389310a8e13a407d80d5036a0404181853e81cf005449a870d0582402c00280a30f322f5409b80410f7a0e6c04083f1021a06d40a181570f0613942c0867301ce093441b4157802a0b043cc893520161c3429485270ff61dac3b4845b0c35050e00a80050f7a0b043cc89350f9e20047a6857b0f0a0cc4199830a826f167c2d786dd098a07047fb40bf8146116404080050fc2005416087ad126a1c3410781e107c215641868a44816f028c0408015000a1ef4160900b0f3224d4386839117aa016c4978929161e3c4468180410836168c774824d049e0b1c5768d23124e269c3b98785117602dc264888719ce09c41aa40bd8746101c18681e6814704dc04080a309ee24b405e815707e2005400287bd0582402c3cc89350f5a156c1cd839111de085c4c189291dd20624493818f008206d406a851f034e104c215843302f63b247948493001e092c30740bd800a0054160900b126a1c341c888ef125200a45ea82b70562167c16387410e7a31fc77481c1124d028e49a82c1002a1e6480580050f7a04dc05f808107e21eb4386839b072223bc497892917aa168c2da80a3084613fc05e80411dd206244938161036a09341638109195603fa05fc70d017d04de040892d026e00141cd8142826f24bc04089350e1a0b0400a8799000a1ef405f821d17aa16e449680bd0ad201540a9804b0daa01e40808a23171e24c205fcbff125d02f600a8005058224d416481e681033b1c0024041802a0b0480580411269016e00a82c1201624d438681a480870db447a84470c6d01063a08abc800b005402f8041125624ec0028051008224ec00a805f125600144148043125e17447d5892905821eb41a2805b11de062409181f31261016e0028043125e17444148015043a157c0c38643125217ac45740439052116400a82c120161e6449a870d083634cc2cd8e6b108e19c406a82170efa17c40d380830c8a17ac0e7880117462f02002c459002a0b0480587990f5a24d438684c51bfa1b7435f87730ed20c3439a8739008624bc0408927004e260477480051252331405e849500b6105c1f7846309b214844dc40bd98de417470f863081030054160900b098a24d438687990ed21ce435f86dd1bfa1eb41a28003126202044778189038226e442b884508c611a420b841f18de36cc4f98d410c6218ac2be857f027604dc3c480bf1a350206021892f09d224d438680151bfa116404b80f1095635841c74043802a0b0480584c5126a1c343b487390dba1d3405c804308363c44126824f117a269c235884f01b200fa020c01500be24b40408041017a24ba0abc015058224d4805870d0e7a1934558876b033a1da205ec92b0c1a24ea020c01500be24ac49d8081008201465d98926808313dc00a805f125624b449d80810582402c3cc87ad126a1c341a2805111de062405e86d502c209341278157126204341408b8d16e21134721887b0081055e41480150582402c49a870d0a9e114432f8c1302ae1cd460b8769097a11ea0b0c0bd0582005449a892d20161e643868e5b1cce19dc33984130c96194406489311e9a0dec08683c1116a2e32064c6d50a9e11440a789d5090213c4026800e817b0b0400a893520161e64386873d0c9a2ac413189990ed61da4338824d062e125c2668d7d019223141e18de880a30d144958829125a01542b4821d030e058c49481610daa01445d34081925a02040d680150582402c3cc89350e1a24ec493821b004e24a447787c9198a0ef436e8845111202f4126824f04de305409e8c751262350c3d140bd802a0b0480589350e1a2ac433986d5027a192c3c180bd1261020649680150582000c1a281ad00be402c49a8081125e24ec49887470a15020600a82c100060d1480589350f5a1c3402186dd12621d1c05c81b3049a093c03c818911de0704230808080f32d342ab87cd006601e20d9c2c1126a1c34805801501721b740218e5b195e3304661807f1d6d06b600a81ab80be24aa0b0c015077605820cec671049e0c5c463416d8f7a2ddc3ff85eb0e6a316a0b0cc890029055e60983e31d8a0c1c1d94143841e0672088c451077622bc54d83bf0b9903fe42189a710ee05b463540dd804e249a024c3ff03c9010e2d4871907f900d645d8ce6803b0acc1808386802b010c088801d0582))))) (q (q (q (ReplayFast.packedGroup 6 0x1e6449a803b000a01b40508079198a1f2400480e101b202cc0038229183a305426e8155126204f449640b38012036407080150f9200ec16089350d8602e43cc81048143001403682c1011f1eb401d801507c20bfa036c01509ee07744958009002a0b043cc803b00da16b40f580df19ca2d244c98d73124e00ec00a82c10f3224d436180b91c0a1ffc27b81dd000a330c1e08891195501b6036801505821e6449a803b198a002449380290006269461a89310e6a1cf4090406d800a0284004801505821e6449a803b0d8613dc0ee8927005224a400181c10faa24c41ee801701aa2dd4036824b04ca395400788d30e8e24b406380c30182023c6ee8a890746022c2f5905c80db24d400a82c10f3200ec3618005002e03545ba8323001200a405c82d7120202cc24986fd0b9605ec2778c2f131e17ac5d840178faa0c8c00b806d04ca05e416b84930b96187a00bc3dd001e234c00b40b385ae240424985cb1d010286064893a80f324a419c83c901421f544468b9505f223442f3816f1d92227c00784090925005e7648ddd00ce032a004c8ef002a13dc0ee892b004e23bc00a84f703ba24ac00a82c10076249c001807900760b0400a8935001216b405c80db000a13145838017050e038c326873d0a0e06f2004c01509ee077449588ef004e005427b81dd12560054160803b124e1e6400487c9077a33144d288af077631dc39c85ef11de0054160803b000601e462f8017858224d401d86c3000a106c0d0877708c5002647780050646083c49488a1146a013c03380b3097a00541608799126a00ec36183a30f9e1c1c493800916ea32b445d884d00f2106c2358b0b002e00fa03cc015058200ec00189350d8613dc0ee8747005724c403c892c8013083c00a82c10076249c001800501ce035401580090216069c1f585cb092624a446984ce82173b24494402b841e001401d892912620c8c450810b079628d40368265184200ac61c82d708f21352085c7d507ba003a082ccaf09fa072c2b840e785821eb4064801509ee077401d800512b60f8409588fe81a3022c82f40cb8426068a064c0150f7a3aac01d40338a9e11446ea879109e20324019800e80a3269c07f817718d500ee160803b00a224ba05fc0730215014600a803b03ba014449540a18faa21ca028c051042e034405f80150f7a001445083a318ee039c050892c817f02fc0688051042e00143d681891142039c065892c81cf24d438480050bb5032e002805502a607bc2b487b503a203bc00780cb11e102fe05f801501a224d43848bd50b4616d449a80d10e1200540288217000a228423889290832094449640bf817e24d406887090d8600545ea85b50b461ef402882170076077400288ef124e0084128839d125a31840a940bf926a0344384801517aa16d42d189350e121b0c00a87bd00a200ec0ee8005124e008405f839c81a3014410b800501cd02fe3cc80be8197005449a8267182a09da05fc1f319e62a6c45789a5020a05aa010c935000a005444d889d10fe210c3278caf1a461ce437580210fc50146028803b125d014602885b902c50146068893b00a224d405f814311de037c28484230d860014068816d019624ec4148b2108b2076c498854f029617142ea8ceb14ca1fb20a5c829000a0d6c0b08ceb02961d2205fc0d1028605b405f80cb91de032c5d9893a817f05b40a188ef1276034402889350d86037c00a80d10b360d6c37e8e6b084620a422c803b03ba00140ed80bf0296246c1d181710daa010a0a5c1d9117e052c173899482e3037c00a85b70b4a03443cc83a30f9e22ec46a8cd3115e41744d9892882db05b40a188ef01be24d4284841b125905b62cd814311de037c0688935125a3c440b0c6fd06b624ea0a1c1610286058e80f801482870344002814282c3034400285b902870874073c1431275034600a803b0dd102fe0028015126a193439e89990411026e3ee80d0808b31041ee8156807700ec022809b017e39f449a8709002a1ef4002892b0d422f541cc86d30b3603c4415892102ad02fe00a81ab013708740f78055000a005449a84ab008221941338c14808b005402289b1008a00ec04d8e7d11de02fc1b7892a817f1eb400a87e107ae24d438486c30f32156c0028bd50b3618fc39a873d0daa248449580bf07321d4c4c08a670d5902fe4958927017e0ec40b6409b802a06ac022c2c107e2064c04d80e7032600ec3dc8189002a0fc44778929124e2a6c022818e81cf00ec3dc800508e206240028471126a064c384801507e200ec5ea859b11de249c022818f12420c740b0403b8076058c0d680e71255058e01d855f0bc2087402e81930162001419188a1146a013c6cb84ab12421b7c530414390522f3a01dc4f7000a005449a803b00be23bc3848bd507320e342cd8929028624b4490875302e2249c0ab806f10e6058c2a38c40832b01b40074171926a005402f870902e21b0c3cc836f07322f543de83b10226338c0be87cf0af61d042de84c1082e0cd457687850c2100ee01d892b032700140c9410b9ce6042a0c9c93b105202ae2e88d9519d61fca01dc2c10f5a00ec0c4809b926a005438487bd000a24ac2388bd51252166c1c9821711420e8c5d28c7700ce14ac4c0809b0be2151c3a98641015621920b1c2ab06ba0f6c756837c808b24d400a87990d86) (ReplayFast.packedGroup 6 0xe600085b30c8e24b4218839b1249002602f80010cb2249c37a80090d9e2b1c2cd839312520c74469810d007224c202fc5b30013000432c86cf0aca2f52003c927000e002400b8041872200f6494803b85b2027a00bc34b0262260c0968217124e0d2c0fe891b126224a41d188088013000432c800907221b3c5638929051a0b6446983810f2e0dfc0bd8e07057209647cb4009800200542188924800f0fc43de8007042e00241c880011306005c1b6879f0cb224a43678ac711a600e42298931021a148c1d183c1036a03540d38d530be205cc764817b06fe020c1d4800f057219045608259092627b46144039800219642a384a31b31005e20180008013085c4c1836d00120004498893703e625740d489288013260c2c881230ea62484494400786da000c004871117aa24c4003892d0d9204da004c009002b00044968937124a1b24262829a801324c4003c001094a12c47b540058cce00061608005002a00041cc805e800b01b44958005004e001a002c92b000e00144938017064600e400440298a9a00a201cc0150e7a001c01d80031262153427487ad000a24d43a38459134a37f436f823f12521bf401084aa8013001400380150076000c004893b126213a43cc80010056063404b84c5095635840208929007239641dd87cf014100a62558fcd001d0086156825705b9005e49a86c70d7200ec00a87610055001e495803b000a001c477800103d6005449a8e65002e1e6410d900b1252264c6628979018622840108c150e7a099c1048be10dfa1bfc3f88c5f0b3618ca010c001007600144c08b53196e0d9419e83fb024e003c142818a802f23bc0038015007600040f58005127616cc1c98bd513ae24a41b886fd12620ce41e4827515760a9403040078f5a0624003892f11de00ec0008015002e249c0e0802100521cf432389a50b3624a42cb8e80805324d435c80150076000c3a34021802a00ec4938003126200040f58e650a16402c49684c5132600843b48e050e7202ca010c0010076191c2cd8015000624d437e86ff0fe202843dd803d1985005e49d8009807600042d981628003005400489b10012005404780210126000400b80090052005404988ef007607dc1b7807917aa167c2d789350d72098c32686711bfa24d400a803b000e3aa422f874311520d4c29d885d0895005e0108093000201e40048029002a00ec010809317aa166c1c68007125e00144c08929201624843a98157002e02bc1fa8b88815f00ec00a88ef06de00a45ea85af0b3e1e647988b9102fa0bb42fb8aaf20bd005e00a88ef06de24d401d838d125207dc00380050bf224b412586d5002e092408081c5029224fc7ba4017802a1ef401d8a6f002e2e42010c009002a0084047c7e1035500860478015001200a43de8093004203ec4774093801224aa047c079004223bc00a800900521ef401d8799126a001c497892b0206249c1d88003126215340c680af17aa167c2d789ab0226104c312817d1db60bb4200402180f20024014801500761e640988ee717aa167c2d78021124e0ec40e08f31044e338c82f4021801200844a04079801200a438489348053005402f895a802f17ac0494009800a023c00b80091272209c17f4009800e24bc00a8799126a002401d808f000a402c3f083f1000e01e43e48979198a00a439e83530fa61494104870b0dfe2c9463785c1019307d458e40b39c860282014c08f000a01e41b980b30e461cac37e8017002a1e64004803b201633144bc802907e22604064803b000a00544488c7f0af2124a064c08b03ea390c5d2832c8167023c1f78017000a1fc43c787d106462d4c1e880b31749030e01d80150f320e8c5d28e2701a101e6047800500f2005e1608007125e030c00a8799126a002401d808f000a005c0648979198a1c2c37f875d188627ca061c0c30193023c004800507e2005c00a89350d8600ec3cc8005198a25e410487390e7a249c00188af0bd617bc0498c7f0d26028200bc9290faa0f743a980168187023c1f780150f3224d401d87e1000e1bf425086ff1d021704713801512520eec493408f811e0b02059c06710a5024e4988c871259023e0498005011d01261e480491141024e160893b124e0fc40048021802a00ec49a836d0382000c3de8799000e0014361870902c6131c1f38021073a0eec1de88af1da61f3c76d8625012615b2004c8ef004e23bc0048007016624ba004c8ef0012005401d82c1124e000c078820f1fbe24c2004c00711ee0b043d6800881670fbc002820f01e217c40598cd5159614743c68132816703c41f7856304fe163a050c03b098a24d423481b1089e105c6ac406d800e24ba004c03b000a00541f0812a800f005427b81dd125601b41a28009002a0b043cc893500761b0c27b81dd0172001c2d681eb01be32445068ce51692264c3c384231ae6032470287ff10b60bc417582ef19561dac0a8866f0469001e00a82c10f3224d401d86c3000a01b40508079198a1f2405c8345001200a40038b750186032426581f5131e18c40a28cbd0cd617cc43780b2819300541608799126a00ec3618cc5077a02e427b81dd000a224465589f2818724d400a82c10f3200ec3618b75198a0ef43e480b900da0d140048caf19822c2c4f98c5f10da07d44c78631028a19a42f980b3866e0452003c0150582)) (q (ReplayFast.packedGroup 6 0x3c278820111a624a41dd8cc51bda417a082c509027625fa076c9270e8a0414018819d034a095403d819d022a09bc49484ef02c603b40fc811b8166003a082c07b034a064c0ce8105001e249c3a2819d09e2095477982008233001c49741038f7a040a03dc07b1276001c3de892f02071c445ff40ff917627cc07f8ce7066209a41a6407b80f608a41244089800e069412c83230496022414b8cbf091e0b7a00ec00704b20c8c00e824a81eb1f7c2778c71040e047c309817f03ad03460d281c5069204fa044c253000e0694191824b038a110203dc00700f6092405382490e8a123446181a50112001c0ce8154811302940a7800e80f71bf44978d191275016e0bd81a90426080c51a805a806306741da401d997e0b92003c2c101ea00c4003801d032201ec229811b0ba2157c0a881fb033a069404481150342064c2fd808e81130694248800f02b209dc061823c80f7046c00381fb0abe1744066819d09d236642c48487067e1b2c08a86050b3214fc08f8182803b1d1400381f502361534274801d0206249c1b08928803b001c08d80d1058a00742af821d028206da00ec0d1003a001c1628227019a046c0ce8071034a03ec0838453031e122403d86ab09aa0c1c5ef834709be02242498327070d0076068811b0a9a13a40a58007058a089c0668071034a041c0c784d500f62f7c26f801d0542124a068c007023603442e8855f032220a410e81b70c920d6408c89bb094d034600381a502361d142a6823b01a204542e48119090e025c6b88277047b0ecc17e82968477046c2a681a5033a06840c9808f0bf612ac5dd87c709f107d608d854d09d2052c0fa4227849e001a10fc3ef046907d60ce89dc834709ec0d140e5843a0d2c10f80e4828301942e186428237017408d80f5800e03340a04023867a13a40fa81251d76008c0694093812603d429a41f5801e12c4761823d0a69046e160811b0063001c06680310a1d05de26286c9035500c6018824f125a131436480cd033a069407d81ab0186044c703800f062a080466888d3018a063c15d817704ba2b2c08a4177819a06747088503092500c60bb81f5007204542758acb040200c411d88d30ca5071e162824c835706940ce822682370b040038271023623bc0c48927032206940e3419183ea07840d580d10925046e2e880cd032209fc08d8144838f114c4988523076203340e3892a84ff13ac2a382a884e3001c1388189124e000c061819d034a03ec066800f126236641a0827584aa24a2138c163034a0674041817704df24b436484c504b9089e0d0825d019507e63ef8226800f0174003400183f200020c0ccf90001007e0c08000800b001400f4197800a065a132c59d0001098e1ef8000836f06dc00040b5816a00020e4c1c900010986398800084bf1614000425d853600020a0c141000101c603880008447088c000425b9382000212cca090001095e712800084a7097c00042518e4e0002127c9090001093615a800084971a240004249926e0002123c8eb0001090e002871c847f243400042398db2000211ac989000108ae4928000845325740004227857e0002102c75b0001080612e800083eb370c00041f3800a10a20f6ce5700010336066800083c3160c000415982b200020eec49f0001076e5ad800083a3252c00041cf8fca00020e5c945000107165988000837b229400041b39aea00020d6cea1000106ae6418000834b1b3c00041a393b600020d0c9f10001067632c800083272b04000418f87e600020c6ccdf000105e6002842682ef2b2400041719ec600020b6cadd000105ae56d800082c7293c00041619aa60002052c0a5000104a6094800082bf29340004155848600020a8c6a3000104be097800082972ae4000414991ae00020a2cf930001050e7b58000827f3424000413d946e000209bc8c9000104ce5138000825b2d8c0004127827e0002091ced900010486767800082373284000411599320002089cc790001042e6168000820b2e0400040fb958e0002073cafd0001038e42c800081b31c8400040d18e3e0002065c68b0001030e12c80008167098400040af8e520002050c7250001027e21b8000812f1a0c0004093887a0002047c6850001020e343800080f31a3c000406d8cba0002030c65b0001017e2168000807310c400040098db60002003c93b000e0022011c1cf07a90026495839712560e340044007800e005600081ed07f1001e49d800711de00e443a805f002a000449586590d9e2b1c49b895d074a008a00ac87500c20054160405f800224ac367859d10c100e601c805f07360004038892d05821c44364810e80bf00e4493806d0736000403886590d9e2b1c2c5805f1c0e114c13b8cde80db0b0400189310736017e000854d01e2083c3e3815f18722e8c08d827b1a1100e601c805f043a0d2c00086cf14120c8c14f85b1081d01860008dc31592158c390825b095617b202fc0010582097c00a4039924e000416086590d9e2b1c50489370646257456d829f04f609dc0278fd1011212ac007811702be18742a686cc800f001c49d4023856601942e184eb0045001e003892b071a21d4004c929000219643678ac7126e248400780ed12b9001e1608007001200e4000834b0cb2249c67486cf158e0e4c494828d05b2234c03583870f2e24c42f584db181d) (q (ReplayFast.packedGroup 6 0x1b743df86330c5e0b9c5ff89f71cda317c3c080e1037e1ea2015c00909260184015406d80be01e437e84b90a2639b2026c8c3009a030c08d404d800605ec4618491001201b4048800f1746013414c8283116e3c62036c17b0fbe1244004806d1a420cfc0b783291dc222dc1c24049809202fc00180090646096403d8897122639cc14182991dc201347ae800e8037006c497407b84b20024057807a80fb0184249401b80360814004875300b60fb4258849300c204f437880fb1c0e003c19e810a80cb0814004832304b2048c14b8a1b001e09e474d405b840a00e402d401b927623bc00a8003040a00e41f882c1124e1d4c12d874512621c4435e83910dba006c3f3859b00b7077428e80b31c0d006e00186bd0f361e043be877f1e9a26642a883c6802b08140048259048e04a424984b10ea60772001c05d0005001e01782228007000c003825f00aa076a003c0070c120054001400b9052033400d81150fd9000e1608003001601f402d802f00fe03340ce80ed011201941f489a9133a0d8c1d083470926171410886450c8613cc26b81cf08e6003c0618162811300bc161824f072a24aa03fc0cd01423ce2032c02f019a0e1c1508065092501f6003805b0dd101a63da80fc80b7000c005824f00a20e3c02cc8291b1a3eac2e2811480a320a406684e2808320a4126401d87360362005c01d1276002c020804b873224aa020c0030081010e1cd8252808303b445f839b03fa02c200ec00b12760e6c0038399125624bc2dc803117aa1bf400e4031924e094c04688ee803f12fc0cc82d30ae9004e1fb842f0925002e0018013003e002c01880ed00de24ac43a893b125a09641c689290d9200b41898607127e019c5cc84bd035500c600386090017000c00f834b001600c4095400b8006007c009800b0063010449d400b800600ec1a580ed00de001c48d801d0622137c05780d900ce002c24983f70869007e01880130006007c021893b1b1e085c044832304b22284114816b060a0f641fb817501d20342021c01f034a06240ce8275124d007e00180130086007c10b8ce9000e24bc493893b125a1c443648bd50b36168c2da869d0096114c02880e901de003c13b818c80a3069c0b98c4517462f442b5404b800e24bc3de81a50a42154c02c81af07862e8c400817d038a17ac39a8bbb1ae2003a021c1890006004c00f8373042e06940038ce9125e249c49d892d11de1b243888bd50b36012c29088cd008615cc2f587fb0c8212f47ab404b8d921c4434e8bd50b461ef435d821707e2012c028805900fe04240da40599c0a0eb41e0817c80a3166c06a80e109fe13ec02d85f10f1208cc32b80bb00b208bc45d8109026a0b3445880ff013a1192025c7870662016c282841d00a23504025405b81c23884028804b91aa1ce413e401f80b60072009c003003e012c003892f033a24ac43a893b002623bc1c6892909a6073c469404b8006007c076806f127600ec6c7803386960c8c29c84b709bd007e00f8031800e24bc116892a803f000c0198189003e00c4493401f803e249a019c2170ad201543da804b001e030c71d4031925224ec1f881a519d200c4053825280631ef4003892f08b223bc01981111261007e00f8003000e046410b81a5033a24ec018807d031218540a981ef010e0f3408b80ef001e234c034832a80fb24c467481a5042e1ef41f88459006623bc2b4805502a6012c3da8a9311a6145400780699e7635c2019c4dd021a30340218b8d0bfa0f0422681ff116203846d08280803f000c03481191276000c388821700660294469856900aa007c0a987b50a2a003c06180e680671ef45ea859b014a33a40ce8193025a003c2098ec9034e03540198a1f126101a6124805b84520fdc02d40378366178a001c2c1000e000c28d402b8196020c20986fd0b562e4c5ff4003924e000c03482c5019a001c0ce892f011e16b40158189034a063c01b80ed1fa2001c0ce81cf003e015403e815b01fa0314063820080fb0b14066807d0622074c1c3408f819a3c84047402b800e24bc16280cd033a0694076818f011e16b405488ef1fa200ac01bc92d02aa1b2426286fd006e18aa015c007125e03340ce8459039e007c015805516322c8420980d502c6056c061807d022e003a054c90502f1023e06681ed01ad01ee02f807880d3249c034800301da01ec0c48fd11276069400380b90e22023c2b7892d04420612047c19d034a03b47e88007125e015405c8711126216ac7368b1917fe03542098d8f0f76056c16c8c45135e101c04780a9070101a603d81890006007c003892f01da3f440d2806901730c8c12c88a10b620a7a03dc003023201ec05c8ce901da06941f8819d127601a449885ab072211646c7839b16322c8421c828d05b2104c06a871117fe1e04047811311de083c02a840702b60ca44d7816f01531bcc12280a8822734c459e810d05020f1c134835081db0b840d140b9927624c42d58b19082608aa03dc07b017201a649d892d0b560e44494828d05b21c4436484c50ed201a431540b9834a06740a78c1305c224ec1cd8d8f05b2059c0e7800e80f733a412c893b00f605dc496407b82da099c12486fd04522ffc31c87811779000e003851b01da01ec0c48927034a093c3cc8007000624c4015892f0d92131405c81ab0226030c059830f062e) (ReplayFast.packedGroup 6 0x1bf405782290ed20d0c27783010e6a0e9c29e8545080a137c2bb89d90962175a00dc003064609640008634800b0b0400d800500061e8439e85250d7a000449684c51bfa1dc401088ef006200ac06e403180061cf435e8001125a13143b882350b36398c31985f703b2026400183f1114222441d182e90521008600186fd000224b426286bd019a1f84595808f0fe2166c1f585cb1cc618cc06484930bee0414370841513e60c3c121401b8582000c002800100361af4010810312c6009c01589468043001400187a10e7a149435e800107e224ec49687bd1a0605f43df84c511761dc452f889305d6026418d401b803600140c480030f421cf4292893b124e23bc3de8d031a621efc0e08cc2800b24bc49c8021000a000c10d80cd000224b449486c10f9213146d884e9039231dc54683a30dfa0a9400780b3024d008e00184550ea600c41f684b1092601f405a8023001d00c63a9800309d211540498535001e027c6a38023024a3aec03e859301a50086002802700370f840018001127624b447784c51bfa18ec38882fe800b001400d8001058224bc493892d0e8a008400182c10d8200ae00187a10e7a14942628dfd0ee21cfc3898703062e00d46db4021800613a42a6800108aa020411a401b800a006c00180cd000224b4477864716c237f200dc0050002000c066892f125a0fbc5af8dfc80170af404d800e800b000c3d0800107e20b0449d8927125a1ef4360873d098a31dc263802107ce37f41f0877107860f0449487010e220c344488095148a06c447781890009000602e800b004e000c005802b043a15a401d801b00020142015c2c10016009c00580310006006c02682c5030e015400481070d7a071c3cd80cd125e249c49485ad054600ac02f87eb00c2111452484a901d500ae19781af07723494029802a80c3000c248816480bf000c37e81150af234bc186830f019e317c5b9840e809b0134129800300aa002439e86bd003603343a289270aae2694494818700be34f43f48445014a12442c688c311a60604467808280bf000c00d80550012033409787f116be03d45468ba3097a3a6404b80ea809b000c107801b04a61cf435e879b019a1164004805515260a74186805f0a4a1dac3b886fd0e061c4c25e87f1117603ac2cd88b108262c64280844b1b5900c600181bd0017006c018800a8093337434c404780b2249c00180438e7a2694494403b8c1a006a018c2c111de00c400d803b00860b1406681eb008e120c2f5862f0b5a24ba023c01b0076010c018892f032e249a018c8ef0006006c01d8043058a033401882d50386095c3488755081e0214043818a806300c400d803b0086062401c89271aee095c06a8acb1ace016a018c01b006224c2021c2c5011d00ee01d8043009224c447782f7008e24ba024c043009a24e400183450f420fc439e86bd0a4a012449885f3073e13445598d3703aa0bc40dd83c50f8a15745f788a2809b010c3a282c0808724e4290804300da000c3d0873d0a4a1af400d821b12521064662897905460a9465b855d001e1bf405240438076062416080030e7a006c06688ef125e249c0bc89a5001224a4021804d025e04542cd83eb014a124c46980610266020c20980c30bf614042848ec90f0e038440f83808087002400d8149046a01ec2e5807c8077006c01882c10e8a086c00181e9126100c612b8d790285006e49d804300350006004805503de0004034401d800616e43de8c770fa62f540df87010e1e037c60483e4803700ec018801d003624bc032c34b072623bc4948c0905b20a34035893080630b0400e801b00ca007400d839b125e01b4018406591de24c4604892e803b00ec0f0801b00ca173c00e40658ab608e40b8879109da073c07b401d8926007409e403b80ba24ec01d80438086006a01dc93b003600ec032892f11de16cc17b86ae80cb002400d803b00e20e6c0324071831223bc001803903d618ec4988927097a04344df80ac807724ec01d801b073601b6004832304b205a40918a1b001e0cf455d403b8036148401d82c111de24bc0bc89268077096c2a481430072006c004812101ee03041448e9308760e6c03d40338b3610d200dc05d00350086760800280370b0449d800300360fc40108033125e00ec1a283790f7a1c440f387d318ee2f5418b830f037e216c2d185b5054627ca01dc003003600cc497802108b2249c35e87111b1e00ec3de8ed30e7a079c681876907820f0c18b87a68067260c02d82050ea50086001821707e20124019832304b2249c769873d0d7a0e8c1e083bb078624a410486fd014a039c01088ab001d006e160801b00be01b449d80030b561af43888bd5021d01b6129801a80bf01c4497402b801219ea00dc01b0056029a00dc01b009300241918259052e286c13c8ba503ca228200dc02b014e24e40c4802b003624ec19180030b561e6c12c8009124e23bc494832f18d21f0c5ff86fd05ba01e44db841301c62c64785850108ee11b449880e109b6150429e81010bd60d441a784b304d6159a015c939005600de14583ff03ca0f84593402b8092006c0c4802b127602cc061804d001e234c76480370926233c3c587bb180a06b201bc0030fba0e041d18ed305b100ae026800909ee00dc49d80030b560134004892711de00ac02f806d00f207640f286fd0d7a)))) (q (q (ReplayFast.packedGroup 5 0x9436980a3124e09940048010802f312c0024011800226c43d684e902be008c09b81f909250016495800180ba0b04002801901ca006400280010696082a000c189000a005c47780191276000c493805912520cbc1a5807f019a0004496879b08aa006c1d18139069e3d3400881011262177430584410a8a119c27881cb001d006e001892700d624c4224810d044a0cec6034017800a00641a5820b00060624000800500321e6c1a58455125a23bc493801700ca24bc2f489310892043447a82250036301a00bc003124e23bc000892d0312001400c834b042e00f41c8832f0a72005c26f8139125e019c00880331315006e1d1833a8033001400c801b004e000c49d892700b2010a00dc0050032006c10e80030f7a02f463b401b843a0104001893b03363b4a00cc01900061cf4000892d11de301c086886b124d0066002801b00320084013804700390086001873d000224b43608931000a23bc00e805912521f24010892f05ee31dc11881bf0546334c66480490915008606685470ba225f42748dc50a3204541bb80f6803b008449d40198006001400d8931008224ec3de801d043a006200ec003000a010449d87bd0002115447787d3003a17ac34a892e8037014449d801b0043000c38887bd03ce31dc3e98bd5061e0c5c0df857b10be263200dc05112761ef410b80030033066c63b40058582006400285bf00020064013800505aa24ec49688ef098a18ec01b892907220964191840703b2084c0f28b1d14be05342cd892f0126015a00cc003000a006c1628001125a023c0108187125204c42628927038e1af43cd82a30e7e00ac18884df0612022c0278219005224c44dd856f1ea6379422484f700322de401f81f31096264c0ef88548053000c49382c5030e24a4197808f019a00a449785ad0c5617ac1d08467192a123c24884ac80532e8c49380f30a9a00a4061815c8057000c000892d098a0b14047879b005624c47a98de5089200645bc803103e616b406d86548063000c26286bd0936264c08e877280570b140668147070e103c2f582368043000c06686bd11de191c0f5859b0fd61bf427a401b800a24ec00d8001125a131401087110399008601085b3072618cc49481d9033d0086001832304b2083c45084df009e019c14a89b705b5006e0018001125a131449386bd000a0624477863b04da24c40108003000a0964191801b005602bc11480d9068612ea015c00305ca0b74033807312d2137c1a183828043000c4778001125a131435e87110e7e363c3b486dd13ee0b6414687350e6e0e9c2f58dc70c56078c2d789f28037000c0028001125a131435e84550036) (ReplayFast.packedGroup 4 0x157c49d8017071a0e64494898310560112004c2c1001600141ca800700060024005800503e206f400e892c8017000c00380f1000a1af40058009019a0fbc02d8b5f0a850026004893a8017002410f893a8013001c00487e1002e00140018007037a0e341cc8929005a002c6d8860704820834192806707da13545cc400b800e13a42a688e50296152c1f6800b0925002607880010095001e00286b1000a1ec40028009072e00540088007127500560048005072a005449d800500120fbc4778315004a07dc1c4840112520e8c30c812e802b00141cb80098022002400c893b005e02aa004c015003224ec1288021125a09640044021800a07c400ecb1d0b36006e11f8a1c801300e40044019800a0e6400a4009801201e200ac8ef000a0b0410f893b002a358c00280251306004410a401591de0004002805d043e20d40088015125a006449380631ac50066001800503ee371c2f586bd00220e34136892912620a3423384bf051a036417184428023004400c839500090066001801111de00140dc8cb91252098c55f401180021824000800313621af439e801109ee001465c85df1251004600086090006000410f893b0f7a00444c18c77000a1b4c05b892704c21d4c0b0815710e601ba008c003000223bc10f893b0f7a1cf429d8931000a)) (q (ReplayFast.packedGroup 2 0x34544158929003e12fc00981d1057a0652004c92f0007002c003800301e200141ca80090ba2006a005c007000603c455f80048007002c00180070012174430e855f0a3e05140db802f0a3235a408a809f03f605440078591019a001435880c304e614b41e78bdb055e0ae418a8eb300ed002e00280070012) (q (ReplayFast.packedGroup 1 0x140048003000e000401782c31de9002600080050006001c03a400380060032003c0f90011000600180090002001c49d800501f2003443a8abf04b2) (ReplayFast.packedGroup 0 0xb040028009072a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2484982 : (runProg 6 (evenMask 217) (s2484982,get4 s2484982 0) p2484982).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h30 h44 h58 h64 h84 h90 h92 h120 h122 h123 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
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
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u56 := (R (R (R Z4030 u26 26) u90 90) u120 120)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2484982 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3234 u64 64) u191 191),(R u1 Z5 1),(R u1 Z5 1)⟩,Z785,(R (R Z1631 u64 64) u160 160),(R Z2406 u39 39)⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3495,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z961,Z1868,Z2579⟩,⟨⟨Z493,Z3961,Z493,Z493⟩,(R u71 Z1169 71),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u56 Z2755 56)⟩,⟨⟨Z644,Z4160,Z644,Z644⟩,(R Z1496 u94 94),(R u37 Z2287 37),(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3297,(R u1 Z45 1),(R u1 Z45 1)⟩,Z806,Z1729,Z2435⟩,⟨⟨(R u71 Z362 71),Z3604,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1023,(R u37 Z1913 37),Z2626⟩,⟨⟨Z529,Z4011,Z529,Z529⟩,(R u84 Z1213 84),Z2170,Z2786⟩,⟨Z687,(R u30 (R Z1525 u26 26) 30),Z2333,(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z3323,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,(R u65 Z851 65),(R Z1760 u97 97),Z2483⟩,⟨⟨(R u65 Z415 65),Z3670,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1074 u69 69),(R u56 Z2023 56),Z2655⟩,⟨⟨Z563,Z4035,Z563,Z563⟩,(R u121 Z1280 121),(R Z2220 u123 123),(R u56 Z2815 56)⟩,⟨(R Z728 u143 143),Z1571,Z2354,(R u57 Z3111 57)⟩⟩,⟨⟨⟨Z284,Z3412,Z284,Z284⟩,(R u84 Z906 84),Z1831,(R u121 Z2529 121)⟩,⟨⟨Z455,Z3823,Z455,Z455⟩,(R Z1126 u94 94),(R u57 Z2074 57),Z2700⟩,⟨⟨(R Z596 u92 92),Z4111,(R Z596 u92 92),(R Z596 u92 92)⟩,(R (R Z1390 u92 92) u123 123),Z2263,(R u56 Z2865 56)⟩,⟨Z764,Z1594,Z2375,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3245,(R u65 Z21 65),(R u65 Z21 65)⟩,Z791,(R (R Z1654 u92 92) u94 94),Z2412⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3501,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R u84 Z1000 84),(R u37 Z1885 37),Z2590⟩,⟨⟨Z499,Z3968,Z499,Z499⟩,(R u71 Z1175 71),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u56 Z2764 56)⟩,⟨⟨(R Z651 u69 69),Z4167,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u30 Z1502 30),(R u101 Z2307 101),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3306,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u1 Z814 1),(R Z1737 u33 33),Z2450⟩,⟨⟨(R u71 Z366 71),Z3632,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1050,(R u101 Z1933 101),Z2636⟩,⟨⟨(R Z540 u67 67),(R (R Z4018 u26 26) u90 90),(R Z540 u67 67),(R Z540 u67 67)⟩,(R u84 Z1225 84),(R (R Z2194 u44 44) u171 171),Z2798⟩,⟨(R Z702 u94 94),Z1556,Z2340,(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3328,(R u84 Z181 84),(R u84 Z181 84)⟩,Z859,Z1773,Z2487⟩,⟨⟨(R u65 Z424 65),Z3696,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u30 Z1091 30),(R u56 Z2030 56),(R u56 Z2664 56)⟩,⟨⟨(R (R Z571 u44 44) u140 140),Z4056,(R (R Z571 u44 44) u140 140),(R (R Z571 u44 44) u140 140)⟩,Z1358,Z2251,(R Z2832 u39 39)⟩,⟨(R u71 Z740 71),Z1580,Z2361,(R u57 Z3118 57)⟩⟩,⟨⟨⟨Z288,Z3420,Z288,Z288⟩,Z928,(R (R Z1843 u44 44) u164 164),Z2547⟩,⟨⟨Z467,Z3866,Z467,Z467⟩,(R u7 Z1135 7),(R u121 Z2093 121),(R u37 Z2716 37)⟩,⟨⟨(R Z620 u5 5),Z4134,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1400,Z2267,(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨Z770,Z1600,Z2380,Z3198⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3259 u123 123),Z35,Z35⟩,Z797,(R (R Z1658 u92 92) u94 94),Z2420⟩,⟨⟨(R u7 Z338 7),Z3545,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u84 Z1009 84),(R u101 Z1901 101),Z2594⟩,⟨⟨Z512,Z3975,Z512,Z512⟩,(R u56 Z1191 56),Z2154,(R u56 Z2768 56)⟩,⟨(R u30 Z664 30),(R u30 Z1509 30),(R u101 Z2316 101),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3314 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u1 Z827 1),Z1752,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z370 71),Z3644,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1058,(R u101 Z1937 101),(R Z2645 u123 123)⟩,⟨⟨Z546,(R (R Z4026 u26 26) u90 90),Z546,Z546⟩,(R u57 Z1250 57),Z2201,(R Z2802 u120 120)⟩,⟨(R u7 Z710 7),Z1560,Z2344,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨Z185,Z3359,Z185,Z185⟩,(R (R Z885 u20 20) u26 26),Z1799,(R u57 Z2497 57)⟩,⟨⟨(R u65 Z431 65),Z3746,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1105,Z2052,Z2681⟩,⟨⟨Z576,Z4064,Z576,Z576⟩,(R Z1365 u155 155),Z2255,Z2850⟩,⟨(R u71 Z748 71),Z1584,Z2367,(R u121 Z3136 121)⟩⟩,⟨⟨⟨Z292,Z3427,Z292,Z292⟩,(R (R Z940 u3 3) u20 20),Z1853,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z479,Z3943,Z479,Z479⟩,(R u7 Z1146 7),(R u121 Z2106 121),(R u101 Z2734 101)⟩,⟨⟨Z626,Z4139,Z626,Z626⟩,(R (R Z1416 u20 20) u26 26),Z2271,(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨Z774,Z1606,Z2386,(R (R Z3209 u94 94) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3291,(R u1 Z39 1),(R u1 Z39 1)⟩,Z801,Z1725,(R Z2430 u103 103)⟩,⟨⟨(R u7 Z342 7),Z3599,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u84 Z1019 84),(R u37 Z1907 37),(R Z2616 u179 179)⟩,⟨⟨Z522,(R (R Z3999 u26 26) u90 90),Z522,Z522⟩,(R u56 Z1202 56),(R Z2166 u122 122),Z2772⟩,⟨Z679,(R u30 Z1516 30),Z2325,(R u57 Z3000 57)⟩⟩,⟨⟨⟨Z141,Z3318,Z141,Z141⟩,(R u65 Z843 65),Z1756,Z2474⟩,⟨⟨(R u1 Z392 1),Z3661,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1067,(R u101 Z1941 101),Z2649⟩,⟨⟨Z552,(R (R Z4031 u26 26) u90 90),Z552,Z552⟩,(R u121 Z1274 121),Z2211,(R u56 Z2808 56)⟩,⟨(R u7 Z720 7),Z1565,Z2348,(R (R Z3104 u92 92) u122 122)⟩⟩,⟨⟨⟨Z247,Z3385,Z247,Z247⟩,(R u84 Z894 84),Z1818,(R u121 Z2516 121)⟩,⟨⟨Z444,Z3754,Z444,Z444⟩,Z1121,(R (R Z2061 u103 103) u120 120),(R u84 Z2688 84)⟩,⟨⟨Z590,Z4076,Z590,Z590⟩,Z1379,Z2259,(R (R Z2857 u103 103) u120 120)⟩,⟨Z758,Z1589,Z2371,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3449,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u84 Z948 84),Z1861,Z2568⟩,⟨⟨(R Z489 u90 90),Z3954,(R Z489 u90 90),(R Z489 u90 90)⟩,(R u71 Z1161 71),Z2122,(R u101 Z2745 101)⟩,⟨⟨Z632,Z4145,Z632,Z632⟩,Z1487,Z2276,(R u57 Z2921 57)⟩,⟨Z778,Z1611,Z2394,Z3226⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3235 u64 64) u191 191),(R u1 Z6 1),(R u1 Z6 1)⟩,Z787,Z1641,(R Z2408 u39 39)⟩,⟨⟨(R u71 Z320 71),Z3496,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z969 u67 67),Z1869,Z2586⟩,⟨⟨Z494,(R (R Z3962 u26 26) u90 90),Z494,Z494⟩,(R u71 Z1171 71),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u56 Z2757 56)⟩,⟨⟨(R Z646 u69 69),Z4161,(R Z646 u69 69),(R Z646 u69 69)⟩,(R Z1497 u94 94),(R u37 Z2294 37),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3300,(R u65 Z62 65),(R u65 Z62 65)⟩,Z808,Z1732,Z2437⟩,⟨⟨(R u71 Z363 71),Z3608,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1032,(R u37 Z1915 37),Z2630⟩,⟨⟨Z531,Z4012,Z531,Z531⟩,(R u84 Z1219 84),Z2188,Z2788⟩,⟨(R Z699 u94 94),Z1553,Z2335,(R u57 Z3011 57)⟩⟩,⟨⟨⟨Z178,Z3324,Z178,Z178⟩,(R u65 Z853 65),(R Z1761 u97 97),Z2484⟩,⟨⟨(R u65 Z418 65),Z3689,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1075 u69 69),(R u56 Z2025 56),(R u56 Z2658 56)⟩,⟨⟨(R (R Z568 u44 44) u140 140),Z4038,(R (R Z568 u44 44) u140 140),(R (R Z568 u44 44) u140 140)⟩,(R Z1282 u90 90),(R Z2221 u123 123),Z2817⟩,⟨(R u71 Z733 71),Z1572,Z2356,(R u57 Z3112 57)⟩⟩,⟨⟨⟨Z285,Z3413,Z285,Z285⟩,Z909,(R (R Z1839 u44 44) u164 164),(R u121 Z2532 121)⟩,⟨⟨Z458,Z3824,Z458,Z458⟩,(R Z1127 u94 94),(R u57 Z2076 57),(R u37 Z2703 37)⟩,⟨⟨(R Z597 u92 92),Z4112,(R Z597 u92 92),(R Z597 u92 92)⟩,(R (R Z1391 u92 92) u123 123),Z2264,(R u56 Z2866 56)⟩,⟨Z765,Z1595,Z2376,(R u30 Z3167 30)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3246,(R u65 Z22 65),(R u65 Z22 65)⟩,Z794,(R (R Z1655 u92 92) u94 94),Z2414⟩,⟨⟨Z334,Z3505,Z334,Z334⟩,(R u84 Z1002 84),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R Z2591 u122 122)⟩,⟨⟨Z500,Z3971,Z500,Z500⟩,Z1177,Z2145,(R u56 Z2765 56)⟩,⟨Z652,(R u30 Z1503 30),(R u101 Z2310 101),(R u121 Z2939 121)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3309,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u1 Z817 1),Z1749,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z367 71),Z3633,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1051,(R u101 Z1934 101),(R Z2641 u123 123)⟩,⟨⟨(R Z541 u67 67),(R (R Z4019 u26 26) u90 90),(R Z541 u67 67),(R Z541 u67 67)⟩,(R Z1232 u120 120),(R (R Z2195 u44 44) u171 171),Z2799⟩,⟨(R Z703 u94 94),Z1557,Z2341,(R u57 Z3015 57)⟩⟩,⟨⟨⟨Z182,Z3351,Z182,Z182⟩,Z864,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2488⟩,⟨⟨(R u65 Z427 65),Z3701,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u30 Z1094 30),(R u56 Z2031 56),Z2675⟩,⟨⟨(R (R Z572 u44 44) u140 140),Z4057,(R (R Z572 u44 44) u140 140),(R (R Z572 u44 44) u140 140)⟩,(R Z1362 u155 155),Z2252,Z2843⟩,⟨(R u71 Z742 71),Z1581,Z2362,(R u57 Z3123 57)⟩⟩,⟨⟨⟨Z289,Z3422,Z289,Z289⟩,Z932,(R (R Z1844 u44 44) u164 164),Z2548⟩,⟨⟨Z470,Z3868,Z470,Z470⟩,(R u7 Z1137 7),(R u121 Z2096 121),(R Z2722 u181 181)⟩,⟨⟨(R Z621 u5 5),Z4135,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1401,Z2268,(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨Z771,Z1603,Z2382,(R Z3205 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3260 u123 123),(R u1 Z36 1),(R u1 Z36 1)⟩,Z798,Z1712,Z2421⟩,⟨⟨(R u7 Z339 7),Z3546,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u84 Z1012 84),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2606⟩,⟨⟨(R Z515 u3 3),Z3977,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1196,Z2158,(R u56 Z2769 56)⟩,⟨(R u30 Z668 30),(R u30 Z1510 30),(R u101 Z2317 101),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3315 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u1 Z830 1),Z1753,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z386,Z3645,Z386,Z386⟩,Z1060,(R u101 Z1938 101),(R Z2646 u123 123)⟩,⟨⟨Z547,(R (R Z4027 u26 26) u90 90),Z547,Z547⟩,(R u57 Z1251 57),Z2203,(R Z2805 u120 120)⟩,⟨(R u7 Z713 7),Z1562,Z2345,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3372,(R u84 Z186 84),(R u84 Z186 84)⟩,(R Z887 u20 20),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u57 Z2499 57)⟩,⟨⟨Z436,Z3750,Z436,Z436⟩,Z1106,Z2055,(R u84 Z2682 84)⟩,⟨⟨Z577,Z4067,Z577,Z577⟩,(R Z1366 u155 155),Z2256,(R (R Z2853 u103 103) u120 120)⟩,⟨(R u71 Z749 71),Z1585,Z2368,(R u121 Z3137 121)⟩⟩,⟨⟨⟨Z293,Z3430,Z293,Z293⟩,(R u84 Z944 84),Z1855,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z481,Z3944,Z481,Z481⟩,(R u7 Z1148 7),(R u121 Z2109 121),(R u101 Z2736 101)⟩,⟨⟨Z628,Z4141,Z628,Z628⟩,Z1447,Z2273,(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨Z775,(R u30 Z1607 30),Z2388,(R (R Z3210 u94 94) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3293,(R u1 Z42 1),(R u1 Z42 1)⟩,Z802,Z1726,(R Z2432 u103 103)⟩,⟨⟨(R u7 Z343 7),Z3601,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R u84 Z1020 84) u92 92),(R u37 Z1908 37),(R Z2618 u179 179)⟩,⟨⟨Z523,Z4001,Z523,Z523⟩,(R Z1203 u20 20),(R Z2167 u122 122),Z2773⟩,⟨Z680,(R u30 Z1520 30),Z2329,(R u57 Z3001 57)⟩⟩,⟨⟨⟨Z156,Z3319,Z156,Z156⟩,(R u65 Z845 65),Z1757,Z2478⟩,⟨⟨(R u1 Z395 1),Z3663,(R u1 Z395 1),(R u1 Z395 1)⟩,(R Z1070 u69 69),Z1957,Z2650⟩,⟨⟨Z557,(R (R Z4032 u26 26) u90 90),Z557,Z557⟩,(R u121 Z1276 121),Z2214,(R u56 Z2810 56)⟩,⟨(R u7 Z722 7),Z1566,Z2349,Z3105⟩⟩,⟨⟨⟨Z267,Z3386,Z267,Z267⟩,Z897,Z1819,(R u121 Z2519 121)⟩,⟨⟨Z447,Z3756,Z447,Z447⟩,(R Z1123 u94 94),Z2064,(R u84 Z2689 84)⟩,⟨⟨(R Z593 u92 92),Z4077,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1384,Z2260,(R u56 Z2860 56)⟩,⟨Z759,Z1590,Z2372,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3469,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u84 Z950 84),Z1865,Z2570⟩,⟨⟨(R Z490 u90 90),Z3955,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u71 Z1163 71),Z2124,Z2748⟩,⟨⟨Z635,Z4146,Z635,Z635⟩,Z1490,(R u37 Z2278 37),(R u57 Z2922 57)⟩,⟨Z779,(R u30 Z1617 30),Z2398,Z3231⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3236 u64 64) u191 191),(R u1 Z15 1),(R u1 Z15 1)⟩,Z788,Z1642,Z2409⟩,⟨⟨(R u71 Z321 71),Z3498,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u84 Z997 84),Z1870,(R Z2588 u122 122)⟩,⟨⟨Z496,Z3963,Z496,Z496⟩,(R u71 Z1172 71),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2758⟩,⟨⟨(R Z647 u69 69),Z4165,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1498 u94 94),(R Z2299 u173 173),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3302,(R u65 Z63 65),(R u65 Z63 65)⟩,Z809,(R Z1734 u33 33),Z2439⟩,⟨⟨(R u71 Z364 71),Z3610,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1041,(R Z1931 u166 166),Z2632⟩,⟨⟨Z535,Z4016,Z535,Z535⟩,(R u84 Z1220 84),(R (R Z2191 u44 44) u171 171),Z2796⟩,⟨Z700,Z1554,Z2336,(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3325,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u65 Z854 65),(R Z1763 u97 97),Z2485⟩,⟨⟨(R u65 Z421 65),Z3690,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1076,(R u56 Z2028 56),(R u56 Z2659 56)⟩,⟨⟨(R (R Z569 u44 44) u140 140),Z4042,(R (R Z569 u44 44) u140 140),(R (R Z569 u44 44) u140 140)⟩,Z1341,(R Z2222 u123 123),Z2821⟩,⟨(R u71 Z736 71),Z1574,Z2358,(R u57 Z3116 57)⟩⟩,⟨⟨⟨Z286,Z3415,Z286,Z286⟩,(R Z915 u90 90),(R (R Z1840 u44 44) u164 164),(R Z2537 u97 97)⟩,⟨⟨(R Z461 u26 26),Z3825,(R Z461 u26 26),(R Z461 u26 26)⟩,(R Z1128 u94 94),(R u57 Z2080 57),(R u37 Z2712 37)⟩,⟨⟨(R Z598 u92 92),Z4132,(R Z598 u92 92),(R Z598 u92 92)⟩,(R (R Z1392 u92 92) u123 123),Z2265,(R u56 Z2869 56)⟩,⟨Z768,Z1597,Z2377,(R u30 Z3168 30)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3247,(R u65 Z31 65),(R u65 Z31 65)⟩,Z795,(R Z1656 u94 94),Z2415⟩,⟨⟨(R u7 Z335 7),Z3506,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u84 Z1003 84),(R u101 Z1891 101),(R Z2592 u122 122)⟩,⟨⟨Z503,Z3972,Z503,Z503⟩,Z1182,Z2148,(R u56 Z2766 56)⟩,⟨Z653,(R u30 Z1504 30),(R u101 Z2311 101),(R u121 Z2940 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3311 u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u1 Z819 1),Z1750,(R (R Z2457 u44 44) u176 176)⟩,⟨⟨(R u71 Z368 71),Z3635,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1054,(R u101 Z1935 101),(R Z2642 u123 123)⟩,⟨⟨(R Z544 u67 67),(R (R Z4022 u26 26) u90 90),(R Z544 u67 67),(R Z544 u67 67)⟩,Z1235,Z2197,(R Z2800 u120 120)⟩,⟨(R Z704 u94 94),Z1558,Z2342,Z3052⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3352,(R u84 Z183 84),(R u84 Z183 84)⟩,Z871,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u57 Z2490 57)⟩,⟨⟨(R u65 Z428 65),Z3703,(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1099 u150 150),(R Z2033 u39 39),Z2676⟩,⟨⟨Z573,Z4058,Z573,Z573⟩,(R Z1363 u155 155),Z2253,Z2845⟩,⟨(R u71 Z745 71),Z1582,Z2365,(R u57 Z3124 57)⟩⟩,⟨⟨⟨Z290,Z3424,Z290,Z290⟩,Z935,Z1848,Z2551⟩,⟨⟨Z473,Z3941,Z473,Z473⟩,(R u7 Z1139 7),(R u121 Z2100 121),(R u101 Z2729 101)⟩,⟨⟨(R Z623 u5 5),Z4137,(R Z623 u5 5),(R Z623 u5 5)⟩,Z1404,Z2269,(R (R u56 Z2882 56) u184 184)⟩,⟨Z772,Z1604,Z2383,(R (R Z3206 u94 94) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3262 u123 123),(R u1 Z37 1),(R u1 Z37 1)⟩,Z799,Z1723,Z2424⟩,⟨⟨(R u7 Z340 7),Z3551,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R u84 Z1017 84) u92 92),Z1905,Z2613⟩,⟨⟨(R Z519 u3 3),Z3978,(R Z519 u3 3),(R Z519 u3 3)⟩,(R u56 Z1197 56),Z2161,Z2770⟩,⟨(R u30 Z671 30),(R u30 Z1514 30),(R u101 Z2320 101),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3316 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z833 u145 145),Z1754,Z2467⟩,⟨⟨Z387,Z3649,Z387,Z387⟩,Z1062,(R u101 Z1939 101),Z2647⟩,⟨⟨Z548,(R (R Z4028 u26 26) u90 90),Z548,Z548⟩,(R u57 Z1253 57),Z2205,Z2806⟩,⟨(R u7 Z714 7),Z1563,Z2346,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3382,(R u84 Z187 84),(R u84 Z187 84)⟩,(R (R Z890 u20 20) u26 26),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u57 Z2503 57)⟩,⟨⟨Z440,Z3752,Z440,Z440⟩,Z1109,(R (R Z2058 u103 103) u120 120),(R u84 Z2683 84)⟩,⟨⟨Z579,Z4070,Z579,Z579⟩,(R Z1367 u155 155),Z2257,(R (R Z2855 u103 103) u120 120)⟩,⟨(R u71 Z751 71),Z1586,Z2369,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3443,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u84 Z945 84),Z1856,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z484,Z3948,Z484,Z484⟩,(R u7 Z1149 7),(R Z2112 u97 97),(R u101 Z2740 101)⟩,⟨⟨Z629,Z4142,Z629,Z629⟩,(R Z1473 u157 157),Z2274,(R u57 Z2919 57)⟩,⟨Z776,(R u30 Z1608 30),Z2389,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3294,(R u1 Z43 1),(R u1 Z43 1)⟩,Z803,Z1727,(R Z2433 u103 103)⟩,⟨⟨(R u7 Z344 7),Z3602,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R u84 Z1021 84) u92 92),(R u37 Z1910 37),(R Z2619 u179 179)⟩,⟨⟨Z525,Z4005,Z525,Z525⟩,(R u84 Z1209 84),(R Z2168 u122 122),Z2778⟩,⟨Z682,(R u30 (R Z1521 u26 26) 30),Z2330,(R u57 Z3002 57)⟩⟩,⟨⟨⟨Z159,Z3321,Z159,Z159⟩,(R u65 Z847 65),Z1758,Z2480⟩,⟨⟨(R u1 Z402 1),Z3665,(R u1 Z402 1),(R u1 Z402 1)⟩,(R Z1072 u69 69),Z2011,(R u56 Z2652 56)⟩,⟨⟨Z558,(R (R Z4033 u26 26) u90 90),Z558,Z558⟩,(R u121 Z1277 121),(R Z2217 u123 123),(R u56 Z2811 56)⟩,⟨(R u7 Z723 7),Z1568,Z2351,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3388,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u84 Z902 84),Z1822,(R u121 Z2523 121)⟩,⟨⟨Z451,Z3757,Z451,Z451⟩,(R Z1124 u94 94),(R u57 Z2067 57),(R u84 Z2693 84)⟩,⟨⟨Z594,Z4105,Z594,Z594⟩,(R Z1388 u92 92),Z2261,(R u56 Z2862 56)⟩,⟨Z761,Z1591,Z2373,(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3488,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u84 Z952 84),Z1866,Z2573⟩,⟨⟨(R Z491 u90 90),Z3957,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u71 Z1165 71),Z2126,Z2753⟩,⟨⟨Z637,Z4156,Z637,Z637⟩,(R Z1494 u94 94),(R u37 Z2281 37),(R u57 Z2923 57)⟩,⟨Z780,(R u30 Z1620 30),Z2401,(R (R Z3232 u64 64) u191 191)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3240,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z790,(R (R Z1653 u92 92) u94 94),Z2411⟩,⟨⟨(R u71 Z330 71),Z3500,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u84 Z999 84),(R u37 Z1875 37),(R Z2589 u122 122)⟩,⟨⟨Z497,Z3964,Z497,Z497⟩,(R u71 Z1174 71),(R (R Z2142 u58 58) u170 170),Z2760⟩,⟨⟨(R Z649 u69 69),Z4166,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1499,(R u101 Z2304 101),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3303,(R u65 Z64 65),(R u65 Z64 65)⟩,Z811,(R Z1735 u33 33),Z2444⟩,⟨⟨(R u71 Z365 71),Z3613,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1044 u5 5),(R u101 Z1932 101),Z2633⟩,⟨⟨Z538,(R (R Z4017 u26 26) u90 90),Z538,Z538⟩,Z1222,(R (R Z2193 u44 44) u171 171),Z2797⟩,⟨(R Z701 u94 94),Z1555,Z2339,(R u57 Z3013 57)⟩⟩,⟨⟨⟨Z180,Z3327,Z180,Z180⟩,(R u65 Z856 65),Z1765,Z2486⟩,⟨⟨(R u65 Z422 65),Z3691,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u30 Z1087 30),Z2029,Z2661⟩,⟨⟨(R (R Z570 u44 44) u140 140),Z4048,(R (R Z570 u44 44) u140 140),(R (R Z570 u44 44) u140 140)⟩,Z1353,Z2250,Z2824⟩,⟨(R u71 Z739 71),Z1577,Z2359,(R u57 Z3117 57)⟩⟩,⟨⟨⟨Z287,Z3417,Z287,Z287⟩,Z917,(R (R Z1842 u44 44) u164 164),Z2541⟩,⟨⟨(R Z465 u26 26),Z3854,(R Z465 u26 26),(R Z465 u26 26)⟩,Z1129,(R Z2086 u33 33),(R u37 Z2714 37)⟩,⟨⟨Z599,Z4133,Z599,Z599⟩,(R Z1393 u123 123),Z2266,(R u56 Z2875 56)⟩,⟨Z769,Z1598,Z2379,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R Z3258 u123 123),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z796,(R Z1657 u92 92),Z2418⟩,⟨⟨(R u7 Z336 7),Z3524,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u84 Z1006 84),(R u101 Z1892 101),(R Z2593 u122 122)⟩,⟨⟨Z509,Z3974,Z509,Z509⟩,(R u56 Z1186 56),Z2152,(R u56 Z2767 56)⟩,⟨(R u30 Z662 30),(R u30 Z1508 30),(R u101 Z2313 101),(R u121 Z2941 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3312 u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u1 Z821 1),Z1751,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z369 71),Z3642,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1056,(R u101 Z1936 101),(R Z2644 u123 123)⟩,⟨⟨(R Z545 u67 67),(R (R Z4025 u26 26) u90 90),(R Z545 u67 67),(R Z545 u67 67)⟩,(R u57 Z1248 57),Z2198,(R Z2801 u120 120)⟩,⟨Z705,Z1559,Z2343,Z3095⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3353,(R u84 Z184 84),(R u84 Z184 84)⟩,Z883,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u57 Z2493 57)⟩,⟨⟨(R u65 Z430 65),Z3742,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1103,Z2050,(R u84 Z2677 84)⟩,⟨⟨Z574,Z4059,Z574,Z574⟩,(R Z1364 u155 155),Z2254,Z2847⟩,⟨(R u71 Z746 71),Z1583,Z2366,(R u121 Z3132 121)⟩⟩,⟨⟨⟨Z291,Z3425,Z291,Z291⟩,(R (R Z938 u3 3) u20 20),Z1852,Z2560⟩,⟨⟨Z477,(R (R Z3942 u26 26) u90 90),Z477,Z477⟩,(R u7 Z1143 7),(R u121 Z2102 121),(R u101 Z2732 101)⟩,⟨⟨(R Z625 u5 5),Z4138,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1413,Z2270,(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨Z773,Z1605,Z2385,(R (R Z3207 u94 94) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3263 u123 123),(R u1 Z38 1),(R u1 Z38 1)⟩,Z800,Z1724,Z2427⟩,⟨⟨(R u7 Z341 7),Z3582,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R u84 Z1018 84) u92 92),(R u37 Z1906 37),(R Z2615 u179 179)⟩,⟨⟨Z520,Z3979,Z520,Z520⟩,(R u56 Z1198 56),(R Z2164 u122 122),Z2771⟩,⟨(R Z674 u142 142),(R u30 Z1515 30),(R u101 Z2322 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨⟨Z87,Z3317,Z87,Z87⟩,(R u65 Z840 65),Z1755,Z2473⟩,⟨⟨(R u1 Z389 1),Z3651,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1064,(R u101 Z1940 101),(R u56 Z2648 56)⟩,⟨⟨Z551,(R (R Z4029 u26 26) u90 90),Z551,Z551⟩,(R u57 Z1254 57),Z2209,(R u56 Z2807 56)⟩,⟨(R u7 Z716 7),Z1564,Z2347,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3384,(R Z189 u67 67),(R Z189 u67 67)⟩,(R u84 Z891 84),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u57 Z2506 57)⟩,⟨⟨Z441,Z3753,Z441,Z441⟩,Z1112,(R (R Z2060 u103 103) u120 120),Z2687⟩,⟨⟨Z583,Z4071,Z583,Z583⟩,Z1378,Z2258,(R (R Z2856 u103 103) u120 120)⟩,⟨Z754,Z1588,Z2370,(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3446,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u84 Z947 84),Z1859,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R Z487 u90 90),Z3951,(R Z487 u90 90),(R Z487 u90 90)⟩,(R u71 Z1158 71),Z2117,(R u101 Z2742 101)⟩,⟨⟨Z631,Z4144,Z631,Z631⟩,Z1485,Z2275,(R u57 Z2920 57)⟩,⟨Z777,(R u30 Z1609 30),Z2392,Z3225⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3296,(R u1 Z44 1),(R u1 Z44 1)⟩,Z804,Z1728,(R Z2434 u103 103)⟩,⟨⟨(R u71 Z361 71),Z3603,(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R u84 Z1022 84) u92 92),(R u37 Z1911 37),Z2621⟩,⟨⟨Z526,Z4008,Z526,Z526⟩,Z1210,(R Z2169 u122 122),Z2784⟩,⟨Z683,(R u30 (R Z1523 u26 26) 30),Z2332,(R u57 Z3003 57)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3322,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,(R u65 Z849 65),(R Z1759 u97 97),Z2482⟩,⟨⟨(R Z410 u137 137),Z3666,(R Z410 u137 137),(R Z410 u137 137)⟩,(R Z1073 u69 69),Z2022,(R u56 Z2653 56)⟩,⟨⟨Z560,Z4034,Z560,Z560⟩,(R u121 Z1279 121),(R Z2219 u123 123),(R u56 Z2813 56)⟩,⟨(R u7 Z725 7),Z1569,Z2353,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3390,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u84 Z903 84),Z1824,(R u121 Z2525 121)⟩,⟨⟨Z453,Z3810,Z453,Z453⟩,Z1125,(R u57 Z2070 57),(R Z2694 u120 120)⟩,⟨⟨(R Z595 u92 92),Z4108,(R Z595 u92 92),(R Z595 u92 92)⟩,(R (R Z1389 u92 92) u123 123),Z2262,(R u56 Z2863 56)⟩,⟨Z762,Z1592,Z2374,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3491,(R u7 Z314 7),(R u7 Z314 7)⟩,Z958,Z1867,Z2577⟩,⟨⟨(R Z492 u90 90),Z3958,(R Z492 u90 90),(R Z492 u90 90)⟩,(R u71 Z1167 71),Z2135,(R u56 Z2754 56)⟩,⟨⟨Z641,Z4157,Z641,Z641⟩,(R Z1495 u94 94),(R u37 Z2285 37),(R u57 Z2924 57)⟩,⟨Z782,Z1623,(R Z2404 u39 39),(R (R Z3233 u64 64) u191 191)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2484982 ok2484982)
