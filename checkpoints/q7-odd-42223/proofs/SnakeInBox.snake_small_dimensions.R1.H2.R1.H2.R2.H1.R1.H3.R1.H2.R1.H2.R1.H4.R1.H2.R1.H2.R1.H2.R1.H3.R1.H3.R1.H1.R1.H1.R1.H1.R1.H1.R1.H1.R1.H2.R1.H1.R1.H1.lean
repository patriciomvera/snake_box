import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2472573 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3211583) (lf 286725) (lf 286725)) (lf 2885984291) (lf 104466222637210) (lf 1013431976714698912)) (node (node (lf 918820095555379332) (lf 3539303) (lf 918820095555379332) (lf 918820095555379332)) (lf 127005875314855) (lf 140200551833759) (lf 130857723322538)) (node (lf 10604445847) (lf 11068532857727317475340) (lf 128107668971721) (lf 2072701)) (node (lf 2214846491) (lf 3691421747) (lf 53332287234073) (lf 3277077))) (node (node (node (lf 11074084997) (lf 3375433) (lf 11074084997) (lf 11074084997)) (lf 55528894275619) (lf 139101174472885) (lf 13134568226422339960868)) (node (node (lf 3288604689) (lf 3449251) (lf 3288604689) (lf 3288604689)) (lf 10920688686960707141640) (lf 106115691389089) (lf 16980484325)) (node (lf 119307280507017) (lf 8707709976289488437388) (lf 5167947789) (lf 1720444884832075838)) (node (lf 12819095707) (lf 101716973625493) (lf 68725987057693) (lf 3359007))) (node (node (node (lf 40134926082057) (lf 3342673) (lf 40134926082057) (lf 40134926082057)) (lf 125905692565667) (lf 69823350956091) (lf 13208364209366475784230)) (node (node (lf 10109040946669330530323) (lf 3539327) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 8560118005452542083208) (lf 13758963909) (lf 17114718443)) (node (lf 50031738724379) (lf 16040452267) (lf 53331750395921) (lf 3285391)) (node (lf 35736342732817) (lf 105015777091751) (lf 69825498701915) (lf 3457321))) (node (node (node (lf 1155085) (lf 3440993) (lf 1155085) (lf 1155085)) (lf 8412526040113757855876) (lf 96114251522628260181950494) (lf 128108608430249)) (node (node (lf 12147957909) (lf 138550948364346) (lf 12147957909) (lf 12147957909)) (lf 129205167055019) (lf 40136939708425) (lf 1071986469257216176)) (node (lf 10478164980977407000588) (lf 106114751783085) (lf 1810581) (lf 3244301)) (node (lf 106113677893785) (lf 106115288703129) (lf 106389051217826615441096736) (lf 3375413)))) (node (node (node (node (lf 1089541) (lf 3375425) (lf 1089541) (lf 1089541)) (lf 3422904355) (lf 106115557187765) (lf 7181475939)) (node (node (lf 148437157003280) (lf 3244399) (lf 148437157003280) (lf 148437157003280)) (lf 127005875364007) (lf 9371806279240076607646) (lf 68726792478765)) (node (lf 10330320810210796666888) (lf 103915460059301) (lf 8560262138234951729288) (lf 208915598884956)) (node (lf 2080595991) (lf 3959873587) (lf 123709622395033) (lf 3424537))) (node (node (node (lf 13221601413) (lf 3490121) (lf 13221601413) (lf 13221601413)) (lf 29139809902597) (lf 103915996946589) (lf 127558718357668)) (node (node (lf 10805715085) (lf 3391869) (lf 10805715085) (lf 10805715085)) (lf 10920940892388331929608) (lf 869299194305118384) (lf 16980484269)) (node (lf 101715631349897) (lf 4228259887) (lf 14027432133) (lf 140203773386943)) (node (lf 14966841503) (lf 103366442524820) (lf 16980386013) (lf 3178785))) (node (node (node (lf 92918464454789) (lf 3473751) (lf 92918464454789) (lf 92918464454789)) (lf 125905692598437) (lf 69823350956079) (lf 127558852591782)) (node (node (lf 29139004465171) (lf 1277980) (lf 29139004465171) (lf 29139004465171)) (lf 32438747504683) (lf 125907571875973) (lf 17114718383)) (node (lf 10604478619) (lf 8781505959783715651750) (lf 123709085556937) (lf 3416479)) (node (lf 53328528744465) (lf 104465954168998) (lf 8523604059) (lf 3244331))) (node (node (node (lf 24740957888517) (lf 3539297) (lf 24740957888517) (lf 24740957888517)) (lf 30239724216359) (lf 140200686117051) (lf 15638012073)) (node (node (lf 12147925125) (lf 1867876) (lf 12147925125) (lf 12147925125)) (lf 1417261) (lf 48933166948361) (lf 1007715)) (node (lf 86322065875085) (lf 12953460911) (lf 120960776175764) (lf 3244303)) (node (lf 123708011454621) (lf 864792845495992472) (lf 12986944727638820388896) (lf 3506485)))) (node (node (node (node (lf 4630585349) (lf 3506497) (lf 4630585349) (lf 4630585349)) (lf 11476983971) (lf 103916399665325) (lf 1876069)) (node (node (lf 11678236816) (lf 3482023) (lf 11678236816) (lf 11678236816)) (lf 1035927981531660455) (lf 175926223028272) (lf 68726792233005)) (node (lf 10330573015638421454856) (lf 103915728511117) (lf 181426532859980) (lf 16980476124)) (node (lf 6375596055) (lf 3959840787) (lf 6376087579) (lf 3195163))) (node (node (node (lf 1122313) (lf 3244363) (lf 1122313) (lf 1122313)) (lf 55528894341157) (lf 7084401006900703232156) (lf 61029942616135)) (node (node (lf 14026940553) (lf 3506557) (lf 14026940553) (lf 14026940553)) (lf 101716168335497) (lf 869298094524989600) (lf 139104127393965)) (node (lf 7969822190145161576596) (lf 4228243495) (lf 15906480325) (lf 140203706269886)) (node (lf 35736342749213) (lf 34638307680295) (lf 139103322218653) (lf 3178789))) (node (node (node (lf 92919001391241) (lf 3244381) (lf 92919001391241) (lf 92919001391241)) (lf 99517413499013) (lf 69823216705591) (lf 57731273498665)) (node (node (lf 29139004465157) (lf 1376296) (lf 29139004465157) (lf 29139004465157)) (lf 10994736881380318601250) (lf 1026932878649892996) (lf 16040960233)) (node (lf 18143888236557) (lf 35737416622121) (lf 15101206729) (lf 3514795)) (node (lf 87046201075363972919820304) (lf 104465886920854) (lf 140202833862815) (lf 3440941))) (node (node (node (lf 9887797121270329483268) (lf 3457381) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 56628540203047) (lf 140200686117039) (lf 7315742819)) (node (node (lf 1677910035) (lf 2080894) (lf 1677910035) (lf 1677910035)) (lf 59926403964941) (lf 99135754527523827993837576) (lf 8523849851)) (node (lf 121508719730837) (lf 106114751766673) (lf 188022797303830) (lf 3457297)) (node (lf 123708011454609) (lf 1531963) (lf 123710025179345) (lf 3424567)))) (node (node (node (node (lf 4630683653) (lf 3227973) (lf 4630683653) (lf 4630683653)) (lf 29139809902627) (lf 139100906021037) (lf 13134568226422340206660)) (node (node (lf 3288473613) (lf 3473779) (lf 3288473613) (lf 3288473613)) (lf 57727112241189) (lf 175926222913568) (lf 15906726061)) (node (lf 119307280507029) (lf 8707709976289488486564) (lf 5436448837) (lf 139104060407996)) (node (lf 10805829783) (lf 169328347856916) (lf 53332555816989) (lf 3391773))) (node (node (node (lf 40134925950981) (lf 3440973) (lf 40134925950981) (lf 40134925950981)) (lf 95119098552483) (lf 1564735) (lf 13208364209916567371846)) (node (node (lf 7674638256168252833928) (lf 3408255) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 101716705222793) (lf 55530236715013) (lf 69826438291503)) (node (lf 1269787) (lf 12819243183) (lf 15906480269) (lf 3195139)) (node (lf 53330676293663) (lf 1396149973036711958) (lf 139103053652125) (lf 3326247))) (node (node (node (lf 756688309946753156) (lf 3318163) (lf 756688309946753156) (lf 756688309946753156)) (lf 8412526040113757855906) (lf 69823216672799) (lf 128108608659657)) (node (node (lf 99516339658901) (lf 1474612) (lf 99516339658901) (lf 99516339658901)) (lf 102815948431523) (lf 1638599) (lf 15906513073)) (node (lf 51129237020685) (lf 35737416572945) (lf 1008921229187940496) (lf 3178761)) (node (lf 106113677910169) (lf 106115288719529) (lf 1843297) (lf 3244337))) (node (node (node (lf 95118293082253) (lf 3408231) (lf 95118293082253) (lf 95118293082253)) (lf 100616656707747) (lf 140200551866551) (lf 109412288176133265261609002)) (node (lf 3691175955) (lf 59926403915789) (lf 110514274869385) (lf 8523833451)) (node (lf 8117414157133615939724) (lf 12953460905) (lf 1777753) (lf 3490067)) (node (lf 8265006124671624741008) (lf 11585104749883086422042) (lf 123709622460577) (lf 3359035))))) (node (node (node (node (node (lf 141839281831940) (lf 3277119) (lf 141839281831940) (lf 141839281831940)) (lf 3422855203) (lf 855787295844155546) (lf 1013431976446263456)) (node (node (lf 918828891648401540) (lf 3539307) (lf 918828891648401540) (lf 918828891648401540)) (lf 100617059360931) (lf 7084410014100092207262) (lf 1941613)) (node (lf 12215058583) (lf 11068532859376786243596) (lf 8560262142083443769540) (lf 68727732019293)) (node (lf 2214846487) (lf 3959857203) (lf 15101272265) (lf 3211543))) (node (node (node (lf 13221568645) (lf 3408201) (lf 13221568645) (lf 13221568645)) (lf 29140078370853) (lf 106115557073053) (lf 130307766132933)) (node (node (lf 5436088337) (lf 3187075) (lf 5436088337) (lf 5436088337)) (lf 10920940892388331929636) (lf 106115557171361) (lf 15906676941)) (node (lf 119309428007063) (lf 1433647) (lf 7315628109) (lf 1720444884831944766)) (node (lf 14966579355) (lf 103915996881045) (lf 68725718491165) (lf 3440927))) (node (node (node (lf 9740205143287027277828) (lf 3359063) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 125906229436579) (lf 35738356211759) (lf 130857454854342)) (node (node (lf 1220629) (lf 92369177608216) (lf 1220629) (lf 1220629)) (lf 8560118009301034123400) (lf 125907840344261) (lf 16040943791)) (node (lf 10404368998033204142098) (lf 12819226791) (lf 53331750363153) (lf 3293443)) (node (lf 53328528777233) (lf 105015777091735) (lf 8523620447) (lf 3506473))) (node (node (node (lf 15944059559941) (lf 3473761) (lf 15944059559941) (lf 15944059559941)) (lf 1368103) (lf 106115691405495) (lf 15638241481)) (node (node (lf 99516339626117) (lf 1572928) (lf 99516339626117) (lf 99516339626117)) (lf 129205167022243) (lf 44535120453641) (lf 130857723101360)) (node (lf 10478164982626875768844) (lf 11879702701) (lf 1613973) (lf 3326221)) (node (lf 123705863938201) (lf 101716973658265) (lf 12986944728738600517664) (lf 3391797)))) (node (node (node (node (lf 872488965) (lf 3408193) (lf 872488965) (lf 872488965)) (lf 87650737709102135901454371) (lf 106115557187757) (lf 6778806307)) (node (node (lf 1302673) (lf 3285391) (lf 1302673) (lf 1302673)) (lf 819750800968704162) (lf 1581121) (lf 68726792429645)) (node (lf 84628054144109948558278664) (lf 130303739125925) (lf 8560262142083443769480) (lf 1711436586065690716)) (node (lf 4228112411) (lf 3691405347) (lf 123159866572952) (lf 3473689))) (node (node (node (lf 11074183301) (lf 3539273) (lf 11074183301) (lf 11074183301)) (lf 55528894308389) (lf 139100905971885) (lf 129757741613220)) (node (node (lf 14026940557) (lf 3416479) (lf 14026940557) (lf 14026940557)) (lf 10920940892388331913224) (lf 869299194305118368) (lf 15906480301)) (node (lf 119309428072601) (lf 7449485359) (lf 14832771277) (lf 17114710238)) (node (lf 8191210140627843104918) (lf 101167217803412) (lf 15101304989) (lf 3359011))) (node (node (node (lf 110510650499205) (lf 3490135) (lf 110510650499205) (lf 110510650499205)) (lf 99517145063557) (lf 69823350956063) (lf 130857387475110)) (node (node (lf 15944596496389) (lf 102265856147496) (lf 15944596496389) (lf 15944596496389)) (lf 32438613270563) (lf 15369609413) (lf 140203773485287)) (node (lf 12483543195) (lf 1450033) (lf 14027432137) (lf 3449251)) (node (lf 53330676293657) (lf 104465954168982) (lf 6376087583) (lf 3309867))) (node (node (node (lf 42333143932933) (lf 3375461) (lf 42333143932933) (lf 42333143932933)) (lf 56628003282983) (lf 106115691372719) (lf 1049465172316979368)) (node (node (lf 1237015) (lf 138553766936676) (lf 1237015) (lf 1237015)) (lf 26941055131685) (lf 57729796874249) (lf 1007667)) (node (lf 121506572230805) (lf 106114751766697) (lf 6376071191) (lf 3260687)) (node (lf 106113677861009) (lf 833265998702641304) (lf 123710025212121) (lf 3522869)))) (node (node (node (node (lf 1409392645) (lf 3522881) (lf 1409392645) (lf 1409392645)) (lf 93469629776035) (lf 103916399665309) (lf 59930162520101)) (node (node (lf 1187857) (lf 3359091) (lf 1187857) (lf 1187857)) (lf 1035927981531652258) (lf 175926223028256) (lf 13429720636300764741676)) (node (lf 10330573015638421438472) (lf 130304812884133) (lf 1925325) (lf 16980476092)) (node (lf 6375858207) (lf 92484965266054652776169490) (lf 12765696389844770185242) (lf 3244315))) (node (node (node (lf 40133315338245) (lf 3260747) (lf 40133315338245) (lf 40133315338245)) (lf 55528357404677) (lf 9298023808194401697964) (lf 61029942616103)) (node (node (lf 11879587985) (lf 3539325) (lf 11879587985) (lf 11879587985)) (lf 128105521160359) (lf 1613893) (lf 9298226494919463764140)) (node (lf 7969822186296669536392) (lf 7449468967) (lf 13758931085) (lf 140203706269886)) (node (lf 53328528793629) (lf 34638307680279) (lf 16980353229) (lf 3211559))) (node (node (node (lf 110511187435657) (lf 3277149) (lf 110511187435657) (lf 110511187435657)) (lf 125906229502117) (lf 69823216705583) (lf 57731273269289)) (node (node (lf 10182728842672787832836) (lf 138549740404776) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 96218878664867) (lf 1630279) (lf 16040927441)) (node (lf 15944730714125) (lf 35737416605737) (lf 123709085524113) (lf 3522821)) (node (lf 88521357631641) (lf 106115288719541) (lf 17047486687) (lf 3457325))) (node (node (node (lf 9887797121271134789636) (lf 3506533) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 10846928735012546469922) (lf 140200686117023) (lf 7315742763)) (node (lf 30238650343447) (lf 26941055082509) (lf 99135754527527676485877768) (lf 8389615723)) (node (lf 6936696433977169445004) (lf 12953460909) (lf 188022394503190) (lf 3490065)) (node (lf 7084274890716363292816) (lf 11585104751532957909034) (lf 123710025179297) (lf 3473719)))) (node (node (node (node (lf 4630814725) (lf 3342661) (lf 4630814725) (lf 4630814725)) (lf 55528088969251) (lf 139100906021021) (lf 13134568226422340206628)) (node (node (lf 2214731785) (lf 3506547) (lf 2214731785) (lf 2214731785)) (lf 57727649128487) (lf 106115691421881) (lf 139104127639781)) (node (lf 88520954929289) (lf 8707655931444491223180) (lf 6241787981) (lf 2089087)) (node (lf 12819112095) (lf 1387137825643986964) (lf 68725718605853) (lf 3440925))) (node (node (node (lf 22541666230281) (lf 3178833) (lf 22541666230281) (lf 22541666230281)) (lf 99517145063587) (lf 35738356244535) (lf 13208364209916567371814)) (node (node (lf 1543675923) (lf 3441023) (lf 1543675923) (lf 1543675923)) (lf 6789194545579406164104) (lf 55530505150469) (lf 1648378493627318318)) (node (lf 17044376608787) (lf 16040468655) (lf 8707854109071898083468) (lf 3227907)) (node (lf 18143888220177) (lf 1396146124410372118) (lf 1135030266232406172) (lf 3375401))) (node (node (node (lf 900803498022609028) (lf 3342687) (lf 900803498022609028) (lf 900803498022609028)) (lf 8412490009117514285188) (lf 96111964126363120197550110) (lf 128108608659625)) (node (node (lf 10537345173) (lf 1490998) (lf 10537345173) (lf 10537345173)) (lf 129204227498147) (lf 1884359) (lf 15638077617)) (node (lf 10477894764999764770828) (lf 11215841098488869093392) (lf 1810649) (lf 3227913)) (node (lf 123705863954585) (lf 106115288719513) (lf 53332690051153) (lf 3309873))) (node (node (node (lf 112710479126669) (lf 3424615) (lf 112710479126669) (lf 112710479126669)) (lf 127004935774371) (lf 140200551866543) (lf 16040960235)) (node (lf 3691241495) (lf 11068262641749675245580) (lf 119311039013063) (lf 8523833435)) (node (lf 8117414155484147122316) (lf 11879653521) (lf 6510288969) (lf 3522835)) (node (lf 8265006124671490523280) (lf 105016045559979) (lf 1013431976714764496) (lf 3391803))))) (node (node (node (node (node (lf 1335429) (lf 3309887) (lf 1335429) (lf 1335429)) (lf 2886000675) (lf 103366643761306) (lf 1013430876934635680)) (node (node (lf 918828892453707908) (lf 3309933) (lf 918828892453707908) (lf 918828892453707908)) (lf 127005338427555) (lf 9371810785588751483038) (lf 68726792478821)) (node (lf 12215107735) (lf 97318390292645) (lf 7969930299079227113608) (lf 1711436586065690716)) (node (lf 4228128799) (lf 3557187619) (lf 15101272217) (lf 3375385))) (node (node (node (lf 10000375941) (lf 3424585) (lf 10000375941) (lf 10000375941)) (lf 24741763391493) (lf 139101174472877) (lf 129757943210180)) (node (node (lf 5436219409) (lf 3219847) (lf 5436219409) (lf 5436219409)) (lf 89464347790445215167578120) (lf 106115288670369) (lf 15906676909)) (node (lf 88520954912905) (lf 3288719403) (lf 7315496973) (lf 1720444884026638398)) (node (lf 12819095703) (lf 846777897163456660) (lf 12839366271999406604316) (lf 3490079))) (node (node (node (lf 9740205152083120300036) (lf 3408215) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 99517413531813) (lf 35738356211743) (lf 130857454854310)) (node (node (lf 15944596496403) (lf 1245208) (lf 15944596496403) (lf 15944596496403)) (lf 8560118009301034107016) (lf 15369576645) (lf 17114718439)) (node (lf 10404369013426501148690) (lf 16040452263) (lf 1513254010118275088) (lf 3326211)) (node (lf 53330676293661) (lf 105015642742935) (lf 6510338079) (lf 3522857))) (node (node (node (lf 24740957921293) (lf 3490145) (lf 24740957921293) (lf 24740957921293)) (lf 30239321546787) (lf 106115691405487) (lf 15638241449)) (node (node (lf 10537312389) (lf 1638472) (lf 10537312389) (lf 10537312389)) (lf 837765199746654370) (lf 57729259986953) (lf 130857454665904)) (node (lf 88521223397517) (lf 106114751783081) (lf 14564237461) (lf 3162383)) (node (lf 106113677893777) (lf 106115288604825) (lf 12986944728738600452128) (lf 3424565)))) (node (node (node (node (lf 1409359877) (lf 3440961) (lf 1409359877) (lf 1409359877)) (lf 11208532131) (lf 106115557187741) (lf 7181492323)) (node (node (lf 1433745) (lf 3309935) (lf 1433745) (lf 1433745)) (lf 1035923583082487970) (lf 35738356162593) (lf 68726792429613)) (node (lf 10330573015638421454868) (lf 130304812884139) (lf 8560262142083443753096) (lf 208915598770268)) (node (lf 6375596059) (lf 3691405331) (lf 6376104027) (lf 3490073))) (node (node (node (lf 13221798021) (lf 3162443) (lf 13221798021) (lf 13221798021)) (lf 55528088969221) (lf 139100905971869) (lf 1062977070777794724)) (node (node (lf 10805715081) (lf 3441021) (lf 10805715081) (lf 10805715081)) (lf 92919941079177) (lf 869299194305052832) (lf 139104127590605)) (node (lf 6789122479188201341064) (lf 4228243499) (lf 15906513101) (lf 17114710206)) (node (lf 1318945) (lf 103366241058964) (lf 139103322218701) (lf 3457315))) (node (node (node (lf 92919001325701) (lf 3539287) (lf 92919001325701) (lf 92919001325701)) (lf 125906229469349) (lf 34638576148527) (lf 1908841)) (node (node (lf 29139004497941) (lf 109962437656616) (lf 29139004497941) (lf 29139004497941)) (lf 58827831877675) (lf 13758931077) (lf 140203773452463)) (node (lf 1286173) (lf 26941189365801) (lf 15101206733) (lf 3457285)) (node (lf 53330676293649) (lf 101167352037526) (lf 8523603999) (lf 3326251))) (node (node (node (lf 42334217805837) (lf 3391845) (lf 42334217805837) (lf 42334217805837)) (lf 56628540153895) (lf 106115691372703) (lf 1925227)) (node (node (lf 17044108140563) (lf 1884262) (lf 17044108140563) (lf 17044108140563)) (lf 59926672416811) (lf 99135754527527676485877828) (lf 811059)) (node (lf 121506572230797) (lf 97318390276241) (lf 6375923735) (lf 3293455)) (node (lf 123705863905425) (lf 864792845495894168) (lf 123710025212113) (lf 3359031)))) (node (node (node (node (lf 4630618117) (lf 3547567) (lf 4630618117) (lf 4630618117)) (lf 1351717) (lf 139100906021045) (lf 59930430971941)) (node (node (lf 1140957193) (lf 3391859) (lf 1140957193) (lf 1140957193)) (lf 1384489) (lf 1441187619047604256) (lf 15906726117)) (node (lf 84122774184073) (lf 130303739076749) (lf 1917132) (lf 16980345020)) (node (lf 86441664369572614550798358) (lf 1482805) (lf 1810525) (lf 3277083))) (node (node (node (lf 22541666164741) (lf 3293515) (lf 22541666164741) (lf 22541666164741)) (lf 55528894275589) (lf 9298023808194401632412) (lf 61029808365607)) (node (node (lf 14027071633) (lf 3359103) (lf 14027071633) (lf 14027071633)) (lf 97318121808009) (lf 55530505183301) (lf 1957999)) (node (lf 7969822190145161576584) (lf 7449600047) (lf 15906611405) (lf 3162371)) (node (lf 35736342749209) (lf 34638307581975) (lf 14832738461) (lf 3227943))) (node (node (node (lf 110512261177481) (lf 3342685) (lf 110512261177481) (lf 110512261177481)) (lf 125905692565637) (lf 69823216705567) (lf 57731139051561)) (node (node (lf 10182836931262867980292) (lf 105564659515436) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 102816082665643) (lf 6912811079) (lf 15906709713)) (node (lf 51129237069845) (lf 26941055115281) (lf 14027399313) (lf 3547567)) (node (lf 106113677910173) (lf 101717107974313) (lf 15034212510) (lf 3522861))) (node (node (node (lf 86321394720901) (lf 3539301) (lf 86321394720901) (lf 86321394720901)) (lf 10847144907794660253730) (lf 105015911309487) (lf 7449960547)) (node (lf 2080579607) (lf 59926672416805) (lf 99135754527527676485861384) (lf 8389615707)) (node (lf 8117288054694580748428) (lf 11879686289) (lf 1540282755513368598) (lf 3358995)) (node (lf 8264866511433774596240) (lf 11585104751532957909018) (lf 123710025113761) (lf 3506487)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3227975) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 29140078338083) (lf 106115557138605) (lf 13134550210374361710628)) (node (node (lf 3288473609) (lf 3539315) (lf 3288473609) (lf 3288473609)) (lf 57727112241161) (lf 106115691421873) (lf 130307900350637)) (node (lf 101715631349911) (lf 8707709976289488486540) (lf 7315529805) (lf 69826438225983)) (node (lf 14966595743) (lf 1387137825643986964) (lf 68725987057741) (lf 3490077))) (node (node (node (lf 40133852274697) (lf 3211601) (lf 40133852274697) (lf 40133852274697)) (lf 125905424130211) (lf 35738356244527) (lf 13208337187768711561254)) (node (node (lf 1812111379) (lf 3473791) (lf 1812111379) (lf 1812111379)) (lf 8560118009301034123428) (lf 1459208065542299652) (lf 1648386740300103726)) (node (lf 32437673631771) (lf 11745452199) (lf 1712209) (lf 3252619)) (node (lf 35736342732825) (lf 1396149973036613654) (lf 1826911) (lf 3408169))) (node (node (node (lf 900812294115631236) (lf 3375457) (lf 900812294115631236) (lf 900812294115631236)) (lf 8412526037914533249156) (lf 96114251527134608856825886) (lf 15638257865)) (node (node (lf 99516071190661) (lf 138550679928886) (lf 99516071190661) (lf 99516071190661)) (lf 129205167038635) (lf 1646665) (lf 130857723298000)) (node (lf 10478164982626875818004) (lf 11215908654132681342992) (lf 1777861) (lf 3178765)) (node (lf 123708011454623) (lf 101717107875993) (lf 53332555800609) (lf 3195187))) (node (node (node (lf 95118293049477) (lf 3457383) (lf 95118293049477) (lf 95118293049477)) (lf 100617059377319) (lf 140200551866527) (lf 15906726059)) (node (lf 10256632915856673923090) (lf 11068532859376786292772) (lf 114912455598217) (lf 8523833403)) (node (lf 8117414157133615890572) (lf 12953460881) (lf 6510288921) (lf 3178773)) (node (lf 1335331) (lf 105015911211163) (lf 8302034753247350751392) (lf 3440955))))) (node (node (node (node (node (lf 1327236) (lf 3350935) (lf 1327236) (lf 1327236)) (lf 3422871587) (lf 104466155389082) (lf 6913040483)) (node (node (lf 385041) (lf 3211631) (lf 385041) (lf 385041)) (lf 127005875298467) (lf 9371810785588483047582) (lf 59930565189677)) (node (lf 1253401) (lf 103915728511147) (lf 8560226109437932765320) (lf 208915598884972)) (node (lf 6375612447) (lf 3557187603) (lf 14564270233) (lf 3408153))) (node (node (node (lf 11074117765) (lf 3457353) (lf 11074117765) (lf 11074117765)) (lf 55528357437477) (lf 139101174472861) (lf 129757943210148)) (node (node (lf 82209907429036952849055752) (lf 3375485) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 10920940888539839889416) (lf 7121298999747529801888) (lf 16980484301)) (node (lf 119309428007061) (lf 3288719399) (lf 100344827939109294114897932) (lf 14093884496544365527102)) (node (lf 14966579351) (lf 103366442524836) (lf 15101305037) (lf 3522847))) (node (node (node (lf 84122371432581) (lf 3424599) (lf 84122371432581) (lf 84122371432581)) (lf 95119098552453) (lf 69823350956087) (lf 1071984270166769830)) (node (node (lf 29138736029715) (lf 92369446043676) (lf 29138736029715) (lf 29138736029715)) (lf 1400875) (lf 13490495621) (lf 16040911023)) (node (lf 102815008792731) (lf 16040583343) (lf 1513262256791060496) (lf 3350935)) (node (lf 35736342700049) (lf 855785096552431766) (lf 69825498701855) (lf 3195179))) (node (node (node (lf 42333143965709) (lf 3514795) (lf 42333143965709) (lf 42333143965709)) (lf 56627600613411) (lf 106115691405471) (lf 128108474212521)) (node (node (lf 12147990677) (lf 1835104) (lf 12147990677) (lf 12147990677)) (lf 1053937981860438178) (lf 44535120437257) (lf 129757943038128)) (node (lf 121506840682651) (lf 11879702697) (lf 14832672917) (lf 3211535)) (node (lf 123705863938193) (lf 864792845495992488) (lf 12986944728738332016672) (lf 3473717)))) (node (node (node (node (lf 2483101701) (lf 3473729) (lf 2483101701) (lf 2483101701)) (lf 11476967587) (lf 139101174472891) (lf 6913024035)) (node (node (lf 1433759) (lf 3342703) (lf 1433759) (lf 1433759)) (lf 1035927981128999074) (lf 1441187619047604256) (lf 59930162339885)) (node (lf 10330573011789929414664) (lf 130303739125901) (lf 876621) (lf 139104127525053)) (node (lf 4228112407) (lf 3959840803) (lf 6241869851) (lf 3522841))) (node (node (node (lf 7231862348606289805445) (lf 3195211) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 29140078338053) (lf 139100905906333) (lf 1892455)) (node (node (lf 11879456905) (lf 3473789) (lf 11879456905) (lf 11879456905)) (lf 101716705222823) (lf 869299194036617376) (lf 130307497500845)) (node (lf 7969714099905612644488) (lf 7449468971) (lf 14832738501) (lf 17114579134)) (node (lf 18144022470681) (lf 1499191) (lf 123709890863261) (lf 3522851))) (node (node (node (lf 110511187370117) (lf 3359067) (lf 110511187370117) (lf 110511187370117)) (lf 125905424130181) (lf 34638576148511) (lf 57731273498697)) (node (node (lf 29138736029701) (lf 126455112319016) (lf 29138736029701) (lf 29138736029701)) (lf 10994736874783114616866) (lf 15369543813) (lf 1144045712696983726)) (node (lf 18143888236565) (lf 35737416622125) (lf 14027432081) (lf 3482023)) (node (lf 87046200935750735069642768) (lf 855785096552431766) (lf 12913288357932669026334) (lf 3391789))) (node (node (node (lf 9887797112474236461060) (lf 3424613) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 56628540137507) (lf 140200686117047) (lf 7449976939)) (node (node (lf 30238247673875) (lf 2064508) (lf 30238247673875) (lf 30238247673875)) (lf 59926403964965) (lf 99135164195684672269221896) (lf 203417839222834)) (node (lf 121506572181645) (lf 11879686313) (lf 188022797303878) (lf 3326223)) (node (lf 123708011454617) (lf 864792845361676440) (lf 123710025212065) (lf 3408183)))) (node (node (node (node (lf 2483200005) (lf 3178821) (lf 2483200005) (lf 2483200005)) (lf 24741763391523) (lf 103916399599773) (lf 59930162274341)) (node (node (lf 2214731789) (lf 3424627) (lf 2214731789) (lf 2214731789)) (lf 26940786663461) (lf 1441187619047604256) (lf 16980484331)) (node (lf 101715094462613) (lf 6936768500368374268044) (lf 1679437) (lf 139104060407996)) (node (lf 10805829787) (lf 169328347856932) (lf 68725987057755) (lf 3326235))) (node (node (node (lf 40133852209157) (lf 3342667) (lf 40133852209157) (lf 40133852209157)) (lf 88255274378863047984037892) (lf 9298010295745849426076) (lf 61029808136231)) (node (node (lf 14027202705) (lf 3383707) (lf 14027202705) (lf 14027202705)) (lf 128105521160357) (lf 42336097181701) (lf 69826438324327)) (node (lf 7969822190145161560200) (lf 11879702695) (lf 14832738445) (lf 3187075)) (node (lf 53328528793625) (lf 1396149973036711974) (lf 16980353181) (lf 3309863))) (node (node (node (lf 110512261243017) (lf 3277151) (lf 110512261243017) (lf 110512261243017)) (lf 125906229436549) (lf 69823216672815) (lf 15638257893)) (node (node (lf 86321931657349) (lf 1409068) (lf 86321931657349) (lf 86321931657349)) (lf 129204361732267) (lf 179227241021511) (lf 15906709681)) (node (lf 51129505521685) (lf 35737416605713) (lf 15101206673) (lf 3383707)) (node (lf 123705863954589) (lf 101717107974297) (lf 17047478430) (lf 3178801))) (node (node (node (lf 95117487743109) (lf 3359079) (lf 95117487743109) (lf 95117487743109)) (lf 10847144912193109418018) (lf 105015911309471) (lf 7449960491)) (node (lf 3691192343) (lf 59926672416781) (lf 114912455614661) (lf 8389615675)) (node (lf 8117414157133615939732) (lf 106114751733905) (lf 188022797156374) (lf 3391763)) (node (lf 8265006124671624773784) (lf 11585104751532957843482) (lf 123709890896033) (lf 3522871)))) (node (node (node (node (lf 10000343173) (lf 3342663) (lf 10000343173) (lf 10000343173)) (lf 55528357404707) (lf 106115557138589) (lf 13134568224772871192612)) (node (node (lf 5435957257) (lf 3252619) (lf 5435957257) (lf 5435957257)) (lf 26940786647049) (lf 106115691421857) (lf 139104127639725)) (node (lf 119307817394327) (lf 8707709974640019669132) (lf 7315497029) (lf 1720444884832075870)) (node (lf 10671579287) (lf 169328347742228) (lf 53332555702301) (lf 3522845))) (node (node (node (lf 40134926016521) (lf 3244369) (lf 40134926016521) (lf 40134926016521)) (lf 99517413499043) (lf 35738356244511) (lf 13208364209916567142438)) (node (node (lf 1812127763) (lf 3506559) (lf 1812127763) (lf 1812127763)) (lf 8560081976655523119240) (lf 1459221259950268420) (lf 16040943847)) (node (lf 32437539397651) (lf 12819226795) (lf 53331750395977) (lf 3260675)) (node (lf 53328528777241) (lf 11437260579116744491030) (lf 6510338139) (lf 3424553))) (node (node (node (lf 900812294652502148) (lf 3408225) (lf 900812294652502148) (lf 900812294652502148)) (lf 8412526040113556504708) (lf 96114251527134608588390430) (lf 15638257833)) (node (node (lf 10268876933) (lf 1523770) (lf 10268876933) (lf 10268876933)) (lf 129204361715875) (lf 44535120453701) (lf 130857723297968)) (node (lf 10478164982626875817996) (lf 97318524526761) (lf 1810629) (lf 3195149)) (node (lf 88521223381137) (lf 106115288703145) (lf 12986944728738600517712) (lf 3227955))) (node (node (node (lf 112711552966797) (lf 3506535) (lf 112711552966797) (lf 112711552966797)) (lf 127005338443943) (lf 140200551833775) (lf 16040943787)) (node (lf 100615985504407) (lf 11068532859376786292748) (lf 128106595131529) (lf 8255266875)) (node (lf 1302559) (lf 7084346957107568115856) (lf 5973286937) (lf 3227925)) (node (lf 2617548835) (lf 104466222637226) (lf 1013431976714764448) (lf 3522875))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23ce2cc85bf0bc5 0xeda125c24b000d 0xa0416148f58dda 0x8ec12548f78cbe) (w 0x79c0eb80908497 0x105c1fe831c91f3 0x1d9445187d691f7 0x1f8a47ec08906b6)) (q (w 0x1d1c3a248ff9156 0xdec37247458006 0x1bdc38349018aae 0x24163a587e49207) (w 0x20c2483c5a90e21 0xc288873b113e 0x22c04684829213 0x11bc23c84309217))) (q (q (w 0x243e07583b8921b 0xe62409c7551025 0xe0c1cb49118702 0x245644888709227) (w 0x1cf439d49178fce 0x1d8439ec0030e77 0x58c0ae8071027e 0x1ce445287669233)) (q (w 0x203248dc0030112 0x2c4373491d9142 0x247e332837b058a 0x2024490c8b70fd9) (w 0x9b424783b71247 0x22dc43b492586a6 0x18ec493c86b10ef 0x181c113826d0c36)))) (q (q (q (w 0x24ae1ef84a89253 0x24b6128823f000d 0x24c6070892f8756 0x22a2499c5570c01) (w 0x24de40589359156 0x124a49cc8ab1015 0xe0c1cc493b926e 0x24fe48288ac927b)) (q (w 0x25061c1870b0732 0xe5a4a1c1cb0925 0x14416149458456 0x1a94313494786f6) (w 0x1a9412986269293 0x1d2444a86ee9297 0x12424a6c879112b 0x253e1f9870705da))) (q (q (w 0xe5a4a8c2110525 0x1e405c49538462 0x255e111839692ab 0x1dba4acc5a10bc5) (w 0xafa3a3c0890e8e 0x104c1d6476f8162 0x257607383ac92b7 0x1143b288a30eb1)) (q (w 0x764257495f8112 0x224c377496186f2 0x7b404849638eae 0x259e07083aa92cb) (w 0x229a4b4c23d000d 0x1bbc3848893116e 0x1f8c45587869127 0x25b63aa87ea92d7))))) (q (q (q (q (w 0x25be1218257000d 0x14524b8c8b71011 0x228442349738d5a 0x1fc24bbc8bb12eb) (w 0x25e645d87f19142 0x178a34dc69b12e5 0x210c2b849738b86 0x157c31547578eae)) (q (w 0x21ec45088ba92f7 0x25f645b88b490f7 0xea23fbc7550fed 0x22d24bfc0e10842) (w 0x2606390897192e2 0x12622b1c5630c55 0x22ac42f49839016 0x26162f188a99152))) (q (q (w 0x1262432c86710c9 0x16dc38a4987926e 0x262e2ae86289313 0xf241e681a50201) (w 0x1d9c452882e931b 0x1e124c7c0890a22 0x4343f6c7ed116e 0x264e0d181489323)) (q (w 0xeb24cac9210f75 0x25f442e499792de 0x249621d89249333 0x12424cdc9710929) (w 0x18d4390499d9302 0x267e1bc86e48c6b 0x15a24d0c3e311a1 0x228443749a381c2)))) (q (q (q (w 0x2696262862490df 0x142a4d3c3e311b1 0x24e43cc49a98aa2 0x26ae20e83a69273) (w 0x1f1a4d6c4c50c51 0x23fc40547c7914a 0xdbc1bc88d4935f 0x1f3e45587ce91ab)) (q (w 0x1e0c3c8c8a50f21 0x26ce33d85149363 0x1c4a4dac5a102c5 0x26e621289b78d52) (w 0x26b24ddc74b10c1 0x1a6428a49bd8cc6 0x270611d83a6937f 0xb14161820d04bd))) (q (q (w 0x21b6455886c9387 0x1f4a4e2c3650121 0x271e45787d39122 0x1f9a3cfc7550f3d) (w 0x8f431449c98e9e 0x273623583c69397 0x2424e7c2790799 0x274e19c89d18336)) (q (w 0x27324eac279078d 0x119c04849cd84fa 0x276648b861c93af 0x22ba4edc3810735) (w 0x271c38349dd9122 0x83400349c78606 0x1c224efc2c3058a 0xd9c04849e18dee)))))) (q (q (q (q (q (w 0x1bc4346870693c7 0x1d263a4898293cb 0x1f8a4f3c24b0755 0x1f8e1cf87498e92) (w 0xe9a4f4c6c50e59 0xa0416049eb8856 0x14c4297871093db 0x18140ce81f293df)) (q (w 0x1a8431349f18bf6 0x1c66354871893e7 0x1a8431649f58856 0x22ac3cc49f7898a) (w 0x24e649c81628f33 0x10ac4fcc23f0759 0x27f634b851493f7 0xb024ffc4250e29))) (q (q (w 0xcfc0484a01847a 0xdbc12482c49407 0x281e20d8400940b 0x242504c2d90631) (w 0x118c1e54a0b84fa 0xb0c10682c4941b 0x2846303861c941f 0x284e23884730121)) (q (w 0x27f250ac97d114d 0x163c2f24a178d4e 0x15243024a198b22 0x287607389e69437) (w 0xb4250fc4c50ad1 0x288617d83030ce6 0x1e6a511c68d0e19 0x11ec1ff479b920a)))) (q (q (q (w 0x289e23c83ca944b 0x16dc514c41b0e29 0x1e6e3cd839e9457 0x1004202819b1405) (w 0x170c3914a03832e 0x275e23289d6945b 0x242517c2390575 0x1e72518c47b08fa)) (q (w 0x1a0c38847518ea2 0x28ce23a83fe8f3b 0x28d61c4843b07e9 0xf2a51bc82f0a21) (w 0xd0c1614a398872 0x28ce16a8a329477 0x2440a384770801 0x1c2251fca33147b))) (q (q (w 0x11441dc4a418dd6 0x1b241b386e49487 0x236411588e8948b 0x292648b8396948f) (w 0x292e37486eb0c3a 0xfca526c6eb0e45 0x19d430c4a4f8dfa 0x22c0fd46758cde)) (q (w 0x228445641f783ee 0x294649f870683f7 0x1c1a529c383073a 0x198426c4a558de2) (w 0x20b42884a5789b6 0xcec04847378e6e 0x1554048433b8166 0xdf41b48090905b))))) (q (q (q (q (w 0x13c263850894b3 0x297634a862494b7 0x1f8252fc921114d 0x191245ac8b5116e) (w 0x111c2484a618d7e 0x299610a839694c7 0x190a533c0ff0121 0x1a5c36e4a698d7e)) (q (w 0x1a843884a6b8d82 0x1b1426c864294db 0x93c267862894df 0x29ce32c89ac94e3) (w 0x34c39a88a30ef9 0x2cc048477d8006 0x200a53bc19d14eb 0x1184401c76b1116))) (q (q (w 0xf9425744618112 0x98253cc1eb06ee 0x210a12cc259000a 0x261c3834261916e) (w 0x194c15348438396 0x67c0a44a7b84da 0x1bac4ce4a7d880e 0x194413682a2933b)) (q (w 0x2a06374870694ff 0x24dc2484a838c36 0x2a1637b843b0e0e 0x2592543c26d076d) (w 0xe0c4ab496583b6 0x1c2c374861a9513 0x1d3c45688711517 0x1d2e3f287e70e96)))) (q (q (q (w 0x1e32546c91d0f11 0x1fc190478d90ce 0x14443a08832951f 0x132c315474190a6) (w 0x214e33486e69067 0x44a548c11b0575 0xf22549c1bf0082 0x21b43de4a958872)) (q (w 0x2a6616383f2952f 0x144254dc1bd0925 0x24743df48319062 0xaac54ec497123b) (w 0x2a8632b8626953f 0x1efa551c5330c55 0x247415547bf9142 0x2a9e14083c8954b))) (q (q (w 0x1f02492c3891249 0x68c0a5474f8e9e 0x2aae07383a89553 0x2a62556c439095d) (w 0xea2557c2130872 0x25ac0894ab181c2 0x1d9e3b380889567 0x1e223aac7550f1d)) (q (w 0x160454947899142 0x21c64ee88708f1f 0xd8404849dd8e0a 0x135431e4a9386e2) (w 0x2ade07b83b8956b 0x1f0255cc2791319 0x9843dd47c19392 0x2aee21483a69393))))))) (q (q (q (q (q (q (w 0x276a55ec2630799 0x3bc48d4abf8456 0xe041cb4ac181e6 0x2b164918ab69587) (w 0x2b1e21d8389091e 0x1c2c564c8710c35 0xf22565c6eb0dda 0xd0c4e84acd84fa)) (q (w 0x13ca4e8c3cd0796 0x160c2b44acf8a86 0xac41e84ad18b56 0xe041dd42b18796) (w 0x44c4b5839895a7 0x29fc54b861a95ab 0x126256bc6070ca2 0xf4256cc111151a))) (q (q (w 0x10441d64adb84c6 0x2b7e33d86e495bb 0x1442570c9230925 0xf7c1d24837906e) (w 0x2b962d0870895c7 0x162c2b44ae78dee 0x2bae409849295d3 0x162576c8770f75)) (q (w 0x496056801f024a 0x1c424e6c3d91399 0x26ec4234aef8d4e 0x98441048478bc6) (w 0x190a4ddc4ed0ade 0x227c3ad4af18d8a 0x2bce07585728eb7 0x43a57ac0570585)))) (q (q (q (w 0x227c40c4af781ee 0x228c39a80029033 0x2be637887228e6b 0xe7257dc5bf0add) (w 0x1541614afd8706 0xb641094aff86f6 0x8e416c83169603 0x2c1633f82e69607)) (q (w 0x7ee3f281fb0e11 0x18923f2c379095d 0x1b343224b078cc6 0x14405c4b0984fe) (w 0x11fc24080909617 0x27161bb89c4961b 0x29ba587c38112ad 0x1d2c1cb4a6f8cae))) (q (q (w 0x10e45434b119596 0x11b423580909627 0x2c5e0758570962b 0x1c8258cc1a50121) (w 0x14d44d94b1b8d6a 0x2c7637286e71367 0x15ba0fdc6f103f5 0x3fc5054b1f8c62)) (q (w 0xa8a505c3cb0792 0xf942584b218f82 0x2c9634c86e29647 0x6b42564b278d82) (w 0x197436286e49653 0xe043f583989657 0x1aac37147eb902a 0x25562aa8954965b))))) (q (q (q (q (w 0xafa597c381150d 0x7944aa4b31842a 0x222c3b54b3386e6 0x117440180888ed7) (w 0x200e018812e88bb 0x1c2259ac263076d 0x1b2c3964b378de2 0x1d9445187a89673)) (q (w 0x177c26f856e8f53 0x1ea63d4808889bf 0x2cee2e685c9131d 0xffa59ec6c10e59) (w 0x2d0620b8b3f85ba 0x1cf25a1c057026d 0x24fc1cf4b458012 0xc725a4c709168f))) (q (q (w 0x2125a5c5350a6e 0x2c2c09b8537004a 0x2294443402580a2 0x14de28886bb105e) (w 0x50c001873b0f25 0x20be35286de8e77 0x25525a6c2db0425 0xb641ff495580a6)) (q (w 0xdd41b18090969f 0x2d46376861a86c7 0x1fe24e9c0b313a5 0x2d4e3f087f9916e) (w 0x20543ff4b5587ea 0x22cc5abc3f50fff 0x2d6e16d831896b3 0x22e25aec26d054d)))) (q (q (q (w 0xaea5afc7fb1156 0x1ce40014b618092 0xe14114873c8e73 0x1dac0444b63870e) (w 0x2d9607b85708ed7 0x12ba5b3c6070c75 0x154c0484b6988de 0x5ae0b5814896d7)) (q (w 0x25421a0c3411609 0x11e43994951867a 0x28163328a04960b 0x296a521c3891485) (w 0x19a457f4a5b8b0e 0x25861f2896095ff 0x282a494c6511251 0x15ec26f4a0b87ba))) (q (q (w 0x1cfe39f800289bf 0x72001c7430005 0x1d4c00e47438e9a 0x1d363b48088803b) (w 0x2223a9c7650111 0x1dcc05340898eda 0x29e3b880a68ecb 0x3023b4c7770181)) (q (w 0x1dd4060476d8ef2 0x3063bd80c08ee3 0x6523b9c7a50329 0x1e8c0ca47758f42) (w 0x6563d381948eef 0x82a3bcc7ad0415 0x1ebc105477b8f56 0x1e863ee83928417)))))) (q (q (q (q (q (w 0x14421c9c7df0725 0x20e42934511906a 0x164e42785928a4f 0x1bba33cc8830cf1) (w 0x227437747a3912e 0x1e9e44d86ee8f4b 0x1dc2377c8990ddd 0x22dc3ba4771916e)) (q (w 0x1dee45b877a8eeb 0x209a2c9c8b70b25 0x224443e47ab9122 0x1d0e44887428f5b) (w 0x1de2053c891014d 0x219c41447799122 0x1f76433884a8f5f 0x1db23b2c8670ec9))) (q (q (w 0x219c3b9476d90ce 0x1f7e45587fa8ee7 0x20923b4c8ab0ed1 0x22843d147fb9142) (w 0x1f5640a87d48f47 0x723e2c8150f89 0x2054060401d902a 0x65640a81948183)) (q (w 0x1d4a105c8150415 0x22943af47539146 0x1ce645287388ebf 0x1e8240ac8a5146d) (w 0x227c40e47a1914a 0x1dfe44f877e903b 0xe4a3dac89f0f69 0x222c39f4393913e)))) (q (q (q (w 0xe42c80028e7f 0x1442044c8590111 0x201c3b1451190b2 0x1e5e40387968ec7) (w 0x1f323dcc8070f71 0x1bdc52947cd900e 0x209620b8a3e900f 0x8da413c9bf0639)) (q (w 0x1cf43d888310d16 0xe041db42378e6a 0x20a61c083b88f63 0x100a41ac1050259) (w 0x20e64eb8091028e 0x20dc3a2860b12c5 0x18244b1484b8b82 0xd841b88838909f))) (q (q (w 0x12405c43618816 0xe141c3873c9073 0xc3c185802e90b3 0x15242d3853a861f) (w 0x11e420348678982 0x220e47f87ee90fb 0x222e1c088290732 0x129c54980ff0795)) (q (w 0x2246231840b07b6 0xb6411c82790425 0x22663658680912f 0x41244dc5570dcd) (w 0x7140ae489d833e 0x1b2c321489f8b42 0xe2413483b69143 0x229611382aa9147))))) (q (q (q (q (w 0x1d9603285430ec9 0x15ca455ca8d0225 0x290a45bc7f50fba 0x2b023f6c10f0fda) (w 0xb2448d4a3784ca 0x228e22688a2947f 0x294e21c85bd0e5d 0x124251bc269146d)) (q (w 0x52c0bc4b6d86a6 0xc3e582ce96df 0x1e2a5b9c67716e3 0x8fc1d3478b8f56) (w 0x22444686ba96eb 0x202c47f895696ef 0x38e071800696f3 0xc0a5bdc9790e41))) (q (q (w 0x24a25bec35500ca 0xd415349298d6a 0xb2c307877a96ff 0x2e0e303863c9703) (w 0x207426b4b8584da 0x25dc2b74b878e9a 0x28b25c5c71f1713 0x9843c24b8d8dfa)) (q (w 0x2e4643285e2971f 0x28b25c9c2270c35 0x18725cac6fd0882 0x21b44114b9790ea) (w 0x186a5ccc4f10c3a 0x1d325cdc6070ca2 0x1f8a5cec4490896 0x1eb43f34b9f8446)))) (q (q (q (w 0x2e8e4d784929743 0xaaa3a4c7491279 0x26bc24847c18f82 0x24f42208ba2974b) (w 0x98c07583d09747 0x2ea60a58174974f 0xb345d5c7370eb9 0x2eb618182fd00de)) (q (w 0x2a6a5d7c6b50e59 0x26bc1cb4bb18882 0x2ed602088e49767 0x1c8a261c4c3160d) (w 0x11b452c4bb788aa 0x2eee12883a49773 0x19125dec7a31175 0x171c5db4bbf8d6a))) (q (q (w 0x1ea40e845c78dfa 0x6140c3872283a3 0x1bf40c88bb69783 0xd4421e8490976f) (w 0x6d421f84929787 0x2f1e1e983a8978b 0x124a5e4c44116d9 0x71c0894bcb838a)) (q (w 0x10e456d4bcd8076 0x2f461e983a6979f 0x1d9a5e9c21b0c35 0x1cb25eac45908ae) (w 0x3ac1e54bd78872 0xec0dd811297b3 0x2f761aa82aa97b7 0x1cf25efc6b50d01)))))))) (q (q (q (q (q (q (q (w 0x113c1dc4be18722 0x2f965d382a897c7 0x2f9e15581ff0551 0xaaa5f4c1b50925) (w 0x4425f5c035045a 0x71c3a64be597ca 0xedc51b83b897db 0x12c45dc84aa946f)) (q (w 0x15ca5f7c3d31773 0x182c5e94bf184c2 0x2fce0c483f497a7 0x12623a0c7410b49) (w 0x22125fac359038e 0xd72349c6930a22 0xe24543435d8fb6 0x2f865f083f2910b))) (q (q (w 0x263a5fbc66f131d 0x94c4d54bf986b2 0x2fee14386449357 0x1f1c3b34bfd8cba) (w 0xd44224849097ff 0x20c4305873c9803 0x3016360872a9807 0x2f8e1c480f317c5)) (q (w 0xa9a603c6090c31 0xcac29b4c0984ee 0x30360c083f49817 0x303e199832b0545) (w 0x30461c7860b1129 0x124a609c8870d75 0x2be2606c43f181a 0x18245c94c158b7a)))) (q (q (q (w 0x30661a98842982f 0x1136227844d0e99 0x2ada60dc7fb1159 0x11441c48b8d12f2) (w 0x4f40d7815c983b 0x9842de856e983f 0x50c3cb88369843 0x308e1f983f50ce6)) (q (w 0x2e4a612c3f5017e 0x10742584b938d1a 0x24fc4f04c2786e6 0x30ae49f83969853) (w 0x1c1a616c5c30e3d 0x1a34617c915115e 0x108c2564c319726 0x1d3c53d4c3386e6))) (q (q (w 0x30d64ab82230fce 0xaa261bc78910c1 0x261c3864c3984da 0x30ee23c8b3c930f) (w 0x2cb261ec0e115b9 0x15ba596c3750a9e 0x15c261fc87f0fba 0x2b5a620c7f50fba)) (q (w 0xe3439c4c43844e 0x3c448d4c458716 0x172c3a64c4781ea 0xb8c10945cb9062) (w 0x312e1eb83cc9893 0x299a60bc687182d 0x299e1e483cb0512 0x1c82626c3db162a))))) (q (q (q (q (w 0x32c0894c4f8dd6 0x17445b54c51806a 0x18125b5c5ff0c0a 0x1fca629c5a70a9a) (w 0x9b4543863f0f5a 0x315e1318a9498ab 0x31661228411074d 0x316e1c084470771)) (q (w 0x278a62ec0371235 0x84417349e386f6 0x3c4554c5f867a 0x3e06787e30932) (w 0x1cb2630c54b0a75 0x1c1a631c343068a 0x6e42494c65926e 0x22b2634c44518cf))) (q (q (w 0x4c0384c6b8f46 0x27ce33289f298db 0x1a552caa50931 0x218a637c24104aa) (w 0x1f7443f47ab8f56 0x31ce0df810c98e3 0x2ae263acb8f0ae5 0x90c4d64c7787aa)) (q (w 0x15c45c7810c98f3 0x31ee4b187e0971f 0xe041db8883072d 0x2fc263ec22b04da) (w 0x3dc2bf8c7f89aa 0x310e1a98c429903 0x12c2641c22b0c39 0x321e0f28c8586ee)))) (q (q (q (w 0x126261fcc3f0c71 0xe044a24c898396 0x32364d783989917 0x1792647c4d50c71) (w 0x9842b74c91838a 0x120a64ac85d1927 0x1d5c4044c9798c6 0x2e6a3abc57d1286)) (q (w 0x3343c74b9b8456 0x326619684608f1f 0x326e07b857d0ae1 0xea264ec6fb0e3d) (w 0x12d430c4c9f81b2 0x328e37d898e9943 0x2162652c1cd0931 0x1be46514ca78972))) (q (q (w 0x1d4c3ae806e9947 0x27ae12289ea9953 0x20a2646cc8d1285 0x2a4c25449919322) (w 0x31c663885749957 0xf42656c6c50c95 0x10745e84caf850e 0x2954223893a97a3)) (q (w 0x170c2e284609963 0x32d663a81109967 0x1c2265bcbf11041 0x22a42ef4cb98b2a) (w 0x21ec31f4cbb8e0a 0x1bac47f839690f7 0x8c02d4cbd9016 0x6fc4ac4cbf8c5a)))))) (q (q (q (q (q (w 0x7c01582c09983 0x124c54681109987 0x33164b68396951b 0x1c22663c97d15f1) (w 0x2d8c1cc4985930a 0x112c4c74b63873e 0xe1c39c4cc98892 0x332e3b382290432)) (q (w 0x8ac3108a4b185d 0x333642c8962985f 0x32aa667c6851061 0x32ae0f281d5162a) (w 0x30c2668c1990795 0x2d441cb4cd38c0e 0x2164063839896a3 0x33563b3874d0e72))) (q (q (w 0xe5c66bc0cf10b1 0x336e47f8cd9873e 0x6f4559cab3073d 0x13542b94cdd819a) (w 0x17142df898e99bf 0x338e64a85de99c3 0x3292672c9351089 0x7344c74ca586b2)) (q (w 0x1264634844319cf 0x6b42534ce98922 0xa5c1cb4ceb8872 0x165c4184ced876e) (w 0x33be38487070a46 0x165c678c6f50e11 0x33d62ca856899e7 0x1bd457d8ce50e11)))) (q (q (q (w 0x33de2cb870c99cb 0x15a267cc9350f79 0x2dec3d84cfb81b6 0x192432182630d6a) (w 0x1fdc676849096f7 0x33b61c0881312da 0x148c35b858d0d25 0x2be4645895719fb)) (q (w 0x23fc38387090e42 0x33b43f788b31182 0x111c37883810f62 0x1bac3834cff84da) (w 0x340e62283ba9a03 0xef2682c42912b9 0xef2683c2a9132a 0x178a684c72112f2))) (q (q (w 0x23024ccc7231332 0x72c51681110eaa 0x343662287669a17 0x18f2687c8131099) (w 0x1fdc3d683bb0dda 0x13542b9884d1092 0x246a688c0f70afe 0x2052689c26904ca)) (q (w 0x2be268ac5970b3a 0x19bc3a04d178b9a 0x2be4390858d0a46 0x24d445d8a550e12) (w 0x222c3f787f1019a 0xe0437880f7156e 0x346e0d684ae9a33 0xd6a68ec57d0221))))) (q (q (q (q (w 0x1bcc37a898f0d22 0x1d4c3eb87090e1a 0x1bcc34487069a3f 0x167441b835b1a43) (w 0x1d4c3eb8d1f0b2e 0x1f5e22184450e8e 0x124a68fc21d19a9 0x248449a88090fae)) (q (w 0xdbc36f4d238fde 0x349e50a87209a4b 0x179a694c4d50add 0x1cb204fc09f0136) (w 0x34ae362872b0352 0x1c4a696c65715e1 0x34ac4164d2f8d2e 0x1a944d2482d9656))) (q (q (w 0x34ce0ea80909a63 0xaf2547c36f151d 0x34ca69ac37907be 0x195c4a54d3383ca) (w 0x34de11586209297 0x1cf269cc6570c49 0x1bb430e4d3b8442 0x3241cc4d3d872e)) (q (w 0x8d442c87391a7f 0x1ed43a64d418442 0x2940c9874c9a87 0x351619485e90bc6) (w 0x4dc099819913c5 0x351e1ee82810586 0x352609b81990265 0x27b26a5c6c50c89)))) (q (q (q (w 0x205c25e49ed87ba 0x16fc26f48178e6a 0x1a3468083969a9b 0x168c6674d018462) (w 0x290439e87070b36 0x32406886eb070a 0x33c2667c39f072e 0x2b244f24cf18b36)) (q (w 0xf3e07f83ce9a9f 0xddc1b28b150122 0x18246014d5187ca 0x16642e085e29807) (w 0x1bcc34287068b33 0xe1c063839a9aa7 0x1a645ad439b8456 0x2a8e29c8aa29aab))) (q (q (w 0x355e19f83430425 0x356602085810225 0xe5a6adc19714e9 0x2d561c186f716aa) (w 0x170c61f86e91715 0x1a5c5c4d50af6 0x1bc45724c3f805a 0x35762d0898495cb)) (q (w 0x357e15e80af0581 0x15dc57c818b01f9 0x98437885c90b26 0x7c09a4d6192fa) (w 0x17409a401f8262 0x359614383cc9ac7 0xe245438a5f0e11 0x359e35f864a94bf))))))) (q (q (q (q (q (q (w 0x35a606780370225 0x238a0cfc19f0201 0x105421088df0882 0x35b602a82c49ad7) (w 0x1b3a6b7c93513c9 0x1b243964d718cf6 0x12a26bac4711ae7 0x25b457e4d7788c6)) (q (w 0x35ee20f8bc69af3 0x21f258bc261162d 0x10542004d7d8682 0x360620983a89aff) (w 0x26b26c1c4511719 0x93c1624d85849a 0x112435c87209b0f 0x362e10282729b13))) (q (q (w 0x1246c6c2470589 0x841614d8f86da 0x22a43864d91857a 0x159431448a98bd2) (w 0x3a400345658756 0x16840e288a89b27 0x36562ea872a9153 0x135407b8c710c71)) (q (w 0x1e9e3ee87a69b2f 0x3dc26a8d998ae6 0x367623c872c9b37 0x1c7a6cfc9270c71) (w 0x6941e44da18de2 0x170c2b74da3879a 0x12d425c89089b4b 0x36a66a98cee9b4f)))) (q (q (q (w 0x2ad632786071569 0x17a26d5c5430bcd 0x2e0a6d6c543039a 0x35bc45c4b838c9e) (w 0x12ac1b28d329adf 0x11d41e44daf8952 0x16c1604db184fa 0x196c32442c19abe)) (q (w 0x36bc6438b148cb7 0xaf411c8006990f 0x91c5b04d5f9b22 0x36be072800696c3) (w 0x1a32dc2810cb5 0x522127c23d049e 0x100405c853b02ce 0x8418483050616))) (q (q (w 0x186a182c077005a 0x432185c6070c9e 0x31d626a857f18ea 0x18726d9c6531a21) (w 0x4d26dac4b9046a 0x36de0458051020a 0x246a6dcc93f0e19 0x36ca48dc03f0072)) (q (w 0x10ec52f4db384da 0x2b843d84a5f8dee 0x3dc2be8c7295c3 0x36ee006877c98e7) (w 0x4126dec0ad00b9 0x1e2c0884dbf9a92 0x150c0e484f30f17 0x370e435861c9b83))))) (q (q (q (q (w 0x1e92532c8ff14c9 0xd46864dc58fee 0x8441464d0d8076 0x2d6e1208b5a9b8f) (w 0x280a69cc6a11a71 0x1a8c2614a038116 0x2d861b68b608987 0x2e025adc69d16b5)) (q (w 0x1aac5474b81871e 0x36163338d84951f 0x321a3b2c1c30ec9 0x108c6554c8787b2) (w 0x365e2bf8d969957 0x30d26e0c5811b81 0x170c3ab4c358702 0x351e32f8d468eaf))) (q (q (w 0x4b26e0c03d1b81 0x101a6e4c3e500a2 0x1afc3404dcb8cfa 0x2efa6e6c2dd0d32) (w 0x19544524bbf84c6 0x373e11c8b00914b 0x1cba6e8ca4d150d 0x1ea40e74dd38872)) (q (w 0x1ea61ed83ca839f 0x375611482190e79 0x12126c0c0d91b01 0x368c1e48213067e) (w 0x170c2bd8998890b 0x124a4ccc5a1038a 0x165c4c749819302 0x354c52a87090d16)))) (q (q (q (w 0x16743864dd78de2 0x20226edc68b1bb3 0x2c62663c943198e 0x12c42558339015e) (w 0x377633e83fe9633 0x1c2a6efc2b70dbd 0x378637b8afd127e 0x37826f1c6950c4d)) (q (w 0x1b7a6f0c68d0462 0xb841ff4de58c9a 0x36563608d949bcf 0x22326f3c4651bcd) (w 0xec0884de98112 0xcd438f4deb8392 0x89c4e34ded8e46 0x1b043714def8d1a))) (q (q (w 0x22b44f24df18d2a 0x21646774df3920a 0x2d561188b549beb 0x1b7a6fbc2531a09) (w 0x9da296c6e50a5a 0xe7a6fcc7390f66 0x1740974dfb92d6 0x37fe06888589bfb)) (q (w 0xe7c1cb8359173a 0x16ea700c4990926 0x29041cc45138a26 0xeda701c8ff126a) (w 0xfc5674e0588a2 0x1c4c29a8714959f 0x12444d78c8a9c0f 0x3340de87e29c13)))))) (q (q (q (q (q (w 0x383635785149c17 0x209a707c23f1a09 0x331a413c31d0d56 0xc543404e118b86) (w 0x20942438d57068e 0x275c51884050342 0x105c03f80790a2a 0x105c413431585b2)) (q (w 0x2ada18ac31505b2 0x1a7470644878702 0xb6420b84049aaf 0x384e3788a2c9c1b) (w 0xc5470681a106c5 0x9043578832862b 0x105c18a8b4e9067 0x4dc1e1889c862b))) (q (q (w 0xce404880af025e 0x17f21e1c1a113a6 0x16d429d49d38b56 0x373e13d8dce9c1b) (w 0xf224b5c96b0219 0x45e1438caf022e 0x2a0a5d2cba5073d 0x1f9c4828915115a)) (q (w 0x385e4d789109c2b 0x3866248893713c9 0x386e6d18db10121 0x2e6a70ec2311491) (w 0x1fba70fc22b1492 0x245c4894e218fbe 0xeea711c22b1736 0x2952712c38d01de)))) (q (q (q (w 0xbf2713ca63126e 0x261a714c3530446 0x186a715c1c50b42 0x25b44894e2d9492) (w 0x38c60de8ac69c5f 0x1d9a719c3d5074d 0x38d640a834f06ae 0xeda71bc4391c25)) (q (w 0xeea71cc381088e 0x1bc44b14e3b8176 0x38fe11582a69c7b 0x390637e838312c5) (w 0x178a687cd0f0add 0x33ae2e18a2d19d6 0x1c4a6bdc0e71af5 0xe247024e43881e))) (q (q (w 0x391613683bc9c0b 0x256a723c1cd0e8d 0xd4c644495b81ce 0x392e1298adc9c93) (w 0x10e021875b0e99 0xaa23adc4150751 0xf5c1d44e4d84d6 0x3946111839e9c9f)) (q (w 0xeaa729c3d70755 0x1adc34942b5856a 0x395e07585749cab 0x26764ce8b790921) (w 0x327a72cc2110515 0x3647274c9f885a 0x350e6a182769cb7 0x5226ffcdff073d))))) (q (q (q (q (w 0x7842534e5d829a 0xf845584e5f87b6 0x1cfc3c080d49563 0x1cfe57588c081ab) (w 0xaea3c0c2810c95 0x33c3a24aeb822a 0xf641e44e61818e 0x207e3a2881e9cc7)) (q (w 0x2fc272dc42d1cb5 0x170c6204e6581ee 0x39a622084929ccf 0x23bc735c71911ad) (w 0x178c28d85e69cdb 0x23242db88ee8a37 0x39c61e588da9cdf 0xe5a5d9cbb30931))) (q (q (w 0x131c28141fb83f6 0x2c405b82c29ce7 0x39de2d985149ceb 0x134273cc41911ad) (w 0x1a2c3a040238046 0x39f625985689cf7 0x39fe07284cd0ad1 0xc5c5a5802b02f9)) (q (w 0x8bc68f4b4b80fe 0x3a0626585149a3f 0x1a4a741c42f1311 0x1e7470f4e858ce6) (w 0x3a1e106828a8f3b 0x442744c19f0801 0x285c3894e8b831e 0x2dae47c8b6a9d1b)))) (q (q (q (w 0x2692747c6c90121 0x1452748c6590d36 0x152c36e4e938d3e 0x3942b44e958d4e) (w 0x131c2b44e97898e 0x1b1432e86dc9d33 0x3a76143898c9d37 0x39fa70ace15072d)) (q (w 0x3a7e0038e7f8b6a 0x3a8618a8b410a2a 0x131c0034ea391ae 0xdf42aa8b1c9d4b) (w 0x132c357862c9d4f 0x169c2c18a1a8d5f 0x3aa674086289437 0x1452755c6a30a29))) (q (q (w 0x109c6434ead8b72 0x3abe365864a990f 0x15a2758c65f0c91 0x1b143234eb38186) (w 0x295c3224eb58cbe 0x77c4124eb78c96 0x237c5e488d69d73 0x302a75dc41b085e)) (q (w 0x2f3c1504ebd8cde 0x77c09b4bcf8922 0x3b0602980909d7f 0x299a75fc0531d7d) (w 0x11c09b4a67961a 0x280613c8a009d87 0x1922762cb0d1415 0x355c3154649850e))))))))) (q (q (q (q (q (q (q (q (w 0x3b262d385149d8f 0x2552765c0b70dbd 0x33ea4aac37503be 0x28bc0034cfb8b6e) (w 0xf32517cb6106da 0x278c47b4b6187ba 0x3b3e06b80069d9b 0x1df2768c0031119)) (q (w 0x2dc2ac4ed3817a 0x3b5634a8514816f 0x1aac4df4ed78d46 0x197c69249bf91ae) (w 0x7ac0ec80909a4b 0x133c12a862a9db3 0x1c14383c89db7 0x2b2656487069dbb))) (q (q (w 0x145276fc02b000d 0xa046a84ee18a5a 0x3b8e2aa8b2a9aa3 0x3b12772c53d09d9) (w 0xb42834ee794f2 0x3b7c1d34ee98042 0x309276fc9c10752 0x77c4e84c2597e6)) (q (w 0xf42776c12b1dd7 0x28f651e828908ea 0x1a5cfc353173d 0x21626b2c0d71aca) (w 0x2f3c4ab8b9d0072 0x204c4b687c515f2 0x229c45981cd12fa 0xd4c3788709130a)))) (q (q (q (w 0x1a343768e14979f 0x48c6574eef9862 0xd4c4ce84390792 0xc5432588d70d6a) (w 0x156c0be499d850e 0x3bb451e80751de3 0x1a0c03089c6947b 0x3bb6267862b005e)) (q (w 0x3bbe11186551ddd 0x23a477680271de1 0x3bb61a982231dde 0x3bb446b807d1de1) (w 0x1c51e811f0242 0x1a4a090c6f1133a 0x19cc2cb8a3d8b3a 0xfcc4f08a550456))) (q (q (w 0x1ffc49a8bc9072e 0x230445c881312da 0x237c1c18441172a 0x161c47284d90242) (w 0x285c38b41218de2 0x4844c488ee9ddb 0x238c46888f111ce 0x4646b2412191b2)) (q (w 0x3572090c121024e 0x150c5ce41278de2 0x255c2f38a4d10b2 0x3444be88ff10ca) (w 0x1f8c404880b1022 0x7141a982230932 0x2cfc73b8e6c9acb 0x124c779c4391de3))))) (q (q (q (q (w 0x39b277ac8d711de 0x204443285e30b2a 0x170c6b24ef79dea 0x2f2c4b88b949acb) (w 0x237c77dc4411df3 0x49c6b28ef71dfb 0x23240e2858711ca 0x238c46885790242)) (q (w 0x239c47885c311b2 0x368469086ba8243 0x1f84482897d115a 0x1d344478859072e) (w 0x126422581cd0e8e 0x88c1a98c010922 0x3c066908df49dff 0x202c47f893512ae))) (q (q (w 0x1c37880091dfe 0x105c4ce88ef11ae 0x308a4cec62f0836 0x295405e85970b3a) (w 0xfd4477893d13c2 0x1ffc49a8ebb181a 0x230445c881312da 0x1bf41c18441172a)) (q (w 0x161c26c899d11be 0x26762e188d9029a 0x359446b84191df9 0x49c2c388ef11ca) (w 0x4844ce88c9038a 0x238c47888d10b86 0x4862bc88d911ce 0x6b449a8cb902f9)))) (q (q (q (w 0x1bc470984931172 0x32e608f8eea933b 0x1c7a6b2c9af1225 0x303a775cded0a6e) (w 0x247629b8c01123a 0x3ac2607c1c5024d 0x161c77ec4d90502 0x21c431041218242)) (q (w 0x3c164b788e89e07 0x22e449a8f0793ca 0x10a446f88d7172a 0xf5c5558d810756) (w 0x36447188e711e2 0x3c260908e5b11de 0x172785c0dd000d 0x66c0968f0d8042))) (q (q (w 0x266c5ca4f0f8116 0x105446b88df06a6 0xf2a4cdcd6b0856 0x256421c885d162e) (w 0x266c47786f11332 0x239407083a90b86 0x23c446883d70af2 0x238c78488c9038a)) (q (w 0x26662c3812111ce 0xa04625811913cd 0x48609083d71332 0x319a4cccdff072d) (w 0x37544cc4b178896 0x6c40e0874c9897 0x37fe1ac8b9c9ad7 0x36aa784c0bb1ba9)))))) (q (q (q (q (q (w 0x63c2b84f118386 0xa0454a8a2c9e27 0x2ffe5ff82ce952b 0xfd41fc8609087a) (w 0xeaa78ac7f912c6 0xd4c24c4f179e1e 0x170c0e28d5c9e33 0xd1c75b4d5d8de2)) (q (w 0xffc19e828c9e37 0x8441ff4f1d87a2 0xd5c24c4f1f87a2 0x3c8e21787189e43) (w 0x124278ecf1f1e39 0x30340e784410142 0x1bf41c18e691786 0x3c9635087169e3f))) (q (q (w 0x73a673cce71e31 0x3c9e248849306b2 0xf246e3c33d1b8d 0x29344ab4f2987fe) (w 0x2024405897d11fe 0x5da795c3530922 0x1c047378ebb01b6 0xfd40d68139029a)) (q (w 0x230440987ff1cd2 0x1bf42208383172a 0x3bda796ca2b11be 0x3bde38088d70832) (w 0x7141a98d0f0931 0x25c47344d0f8b86 0x3bdc797c8df172a 0x23942e184d51a1e)))) (q (q (q (w 0x7142c3857911da 0x23440908f2d1192 0xb7428a4d0f91e2 0x51c2da8363104e) (w 0x1c03e817302fa 0x2a9277bc315082e 0x165c4c781cd007e 0x3cac5e7844b0b3a)) (q (w 0x3bdc46b83530446 0x170c2bc812b0246 0x194c5c586b90d6e 0x48e06d88ed11a2) (w 0x98c2ba89c90545 0x10e41e583c901d6 0x235c1a982231e56 0x15e40918cb91dee))) (q (q (w 0x13542e188d10ca6 0x15d2091c0db11da 0x244c49e8cef1e12 0x22fc4b689350fba) (w 0x237c5ca88c11172 0x1adc60788c90246 0x194c5c585c309aa 0x234447788e50de2)) (q (w 0x23c42c3857911da 0x48e46c81211a1e 0x239a095cc7b1225 0x393a091c8e30246) (w 0x232407081c51336 0x2e245ca49c99cb6 0x2f3e2e1841311be 0x23240e28c9512b1))))) (q (q (q (q (w 0x38426a8e4f179e 0x23b4477858711ca 0x4842bc89c90b86 0x303c46349598246) (w 0x232c20a841311a6 0x170c26a8b89172a 0x161c07088cd1c9e 0x256446781230af2)) (q (w 0x23c447188e70242 0x1440ef812c8247 0x232e1308da4918f 0x233621c83dd0795) (w 0x1adc4c781cd1b55 0x234e0498a0a919f 0x6240a189b101f9 0xfd42ba8afb017e))) (q (q (w 0x230445f87ff0fba 0x1bf42208b950706 0x41c0a68a2b11be 0x3f62e18579075e) (w 0x263c65186b71859 0x3c4428d89598892 0x21742498b170b32 0x170c42682611026)) (q (w 0x170c26a856f038a 0x26c62e184d51712 0xe7410e822f0e79 0x65409d835b02aa) (w 0x14444c788310fb6 0x1c9424a86f90d72 0x25b44098723149a 0x1f6c22589588fb7)))) (q (q (q (w 0x166478885e30a36 0x15d4426826110ba 0x1f6e0e285c309aa 0x23a24accabd0c79) (w 0x193432786e10d42 0x179c1a5853d12b2 0x204c3d6885d092a 0x1ad4426884904c2)) (q (w 0x1c8c3928da50dd2 0x28e40e285c309aa 0xc9c320495987ba 0x13545c489589393) (w 0x3f446489598b86 0x239426a81230af2 0x3f609088ed0b0e 0x2e242e188cd15f1))) (q (q (w 0x48c2bc80fd11de 0x23b42c388e509aa 0x1f6a07ec5c30242 0x170c2ba89751176) (w 0x112c46747db89aa 0x36846c485230b2e 0x1bc452a8b3715f2 0x1f6c4648a2b11de)) (q (w 0x217445d8b9511be 0x21141308975126a 0x170c07e80eb0aea 0x23b42c388e509aa) (w 0xa54090857911b2 0x279a07ec8e30246 0x23361ee812181c2 0x9ca07ec0fd0246))))))) (q (q (q (q (q (q (w 0x239a091c7390f66 0x9f415d40fd81fa 0xd7c1b680908f67 0x15ca467c2390576) (w 0x3f44784a398176 0x2af66b28e6881fb 0x1d325e7c7a30ff9 0x6b44014c7b86b2)) (q (w 0xd4c1118f190556 0xe141c38dba9007 0x88c4ab82ab073e 0x2942f34c9586a6) (w 0x32e649a8ae49947 0x1c0478c8e791de9 0x23a45238a109a1f 0x16542b484b3098a))) (q (q (w 0x170c4d885e311ca 0x1a6c5834a11838a 0x147c40b469b898a 0x187406480d1070a) (w 0x181c5cd839f072e 0x239434d88e9148e 0x284646c8a110af6 0x1944472869b11d1)) (q (w 0x2692508ca110ca6 0x15ec4d84d658cc6 0x21b44328a109363 0x343c405881111fe) (w 0x284651588c9038a 0x36ae1eb88d101fa 0x16742cb8ce70d25 0x30043788b370e0e)))) (q (q (q (w 0x9540174ce7962e 0x1c094807d099e 0xa82094c3151dee 0xe1c319877d001a) (w 0x255c401839f070a 0x4a446b83530446 0x339c459896d0f8a 0x2364468810711d2)) (q (w 0x3bda094c6b71192 0x194461888d71d72 0xf5c6d081290c0e 0x18ce46486f111a2) (w 0x239432981291715 0x4a646888e9098a 0x4a430386511905 0x2cdc2ca85690966))) (q (q (w 0x18cc45c886d126a 0xf5c46c85c311a2 0x4e0098a208253 0x255c5cf838510b2) (w 0x73441288d70446 0x263c3e6809306b2 0x16742cb8cef106e 0x362459b844b0d6e)) (q (w 0x23fc49a8af91b42 0x2024405897d0f9e 0xfc446888c90252 0xf5c46c86f10b86) (w 0x291c331882e8253 0x380435a88d70696 0x25b46d08f190932 0x22cc472897d1026))))) (q (q (q (q (w 0x71457289b1114e 0x170c6d588ef0252 0xf5c46c88d101fa 0x325431885768253) (w 0x9844b687c50c63 0x339a319c8a71166 0x235c31987cd93ca 0x23446d086b71dee)) (q (w 0x18ce46488d90b86 0x131447284d50aed 0x181c328861c8aef 0x12cc2bb88e9148e) (w 0x1f7459b85950ad2 0x22e445f886d126a 0x18c446b45778b86 0x3bdc13088ff0f7e))) (q (q (w 0x18cc404880b101a 0x368446c88d11192 0x1a9437146318b86 0x235c1a58a470a7a) (w 0x3c6424c8e010bca 0x22c4409896d10ca 0x71457285a11166 0x15dc6d086b50c62)) (q (w 0x4746d585c311de 0x3f4083812901d6 0x4761eb88d911a2 0x5ac1cf8f25148d) (w 0x2d3c20288ff08ee 0xb6468784191016 0x23640618b9f11ae 0xe641ac8cca8253)))) (q (q (q (w 0x2c5c24c816b873e 0x25f4409896d1b12 0x1bc457288a71166 0x1c0e2812911de) (w 0x30c06d80df1192 0xf5c46c88d1023a 0x2f2475d8e6a823b 0x39bc5ca88c11026)) (q (w 0x110477c87011192 0x303c612463391be 0x1c1c2c7859d0bba 0x24d473483f513c2) (w 0x22e42bb88130ffe 0x23bc2e18b951182 0x110437e80fd0c66 0xf5c46c88df0706))) (q (q (w 0x36c77c88c88bbb 0x237c22085dd1007 0x47647188d1023a 0x474468875b1421) (w 0x15dc31845dd81fa 0x2344083813101d6 0x368458f8c948c63 0x9844be88ff0f7e)) (q (w 0x3c64404880b101a 0x5342e1882511ae 0x1a0c6b288e8905f 0x24d452a89e51423) (w 0x209446b8f191016 0x77c417857b11ca 0x41c0a68631035a 0x291a318c8d911a2)))))) (q (q (q (q (q (w 0x25b47008215137a 0x2b9447288b31026 0x18c446481c51362 0x2612318c8d111b2) (w 0x20be2d086f10b86 0x26c626286630a05 0x2c7e30386511725 0x179429e89b111d2)) (q (w 0x22b4458886f10ca 0x2794508870c9907 0x20bc2bd88e51906 0x232446b81c50b42) (w 0x18c41d48d810822 0x23442e185dd11de 0x47431780fd09b6 0x300458b816a8bbb))) (q (q (w 0x22cc405896d0932 0x23bc2d08ae51c06 0x232400381c50252 0x36c06f88d111b2) (w 0x4a62ee80c301c2 0x23bc09880eb0aed 0x204c7348633035a 0x237c07e8b951182)) (q (w 0x266c0e288c882d7 0x2b9c46445779cb6 0x23bc78388d70852 0x5ac1d483ab0aee) (w 0x237c5ca88b9126a 0x234446f84411006 0x263a08ec11d0252 0x380a094c51b11e6)))) (q (q (q (w 0x474471416b8b42 0x124c6ff8498823b 0x34fa2eecc011ad6 0x1774318cc4b070e) (w 0x47608e88e68c67 0x3594261c4c31da9 0x20be4d7839e9007 0xe5a508c22316da)) (q (w 0x202c47f89351e02 0x2c5e11186f11dfe 0x25b43ea8013073d 0x34843e640138002) (w 0x1d9c3e380131166 0x88c1a98f19039a 0x1ad43268bfa8027 0x23fc3df871f192a))) (q (q (w 0x2024405880d12fa 0x2c5c00480070026 0x23b4795844b0892 0x2cfc28a40138de2) (w 0x25c44ce47cd882e 0x1f475084391c26 0x235c18a8417000e 0x28ac47785c30026)) (q (w 0x53407e810707e2 0x8a4769401381b6 0xe5c49e83f50432 0x2e34460896d0ffe) (w 0x237c37e84410706 0x2364083814d0026 0xe140328a208027 0x3cac4ab8449173a))))) (q (q (q (q (w 0x23fc3e783530446 0x15ec472499d8f92 0x291c28d8e91162f 0x1be437d83971062) (w 0x170c46c8a2d149a 0x235c20c8ef31897 0x1c041f88631133a 0x202c47f880912fa)) (q (w 0x714687881110ca 0x18ca4cec5c311b2 0x22cc319c81312da 0x3cba665cae51907) (w 0x71466588ef133a 0x234446c80131192 0x1b72009c11d11da 0x1a0c474853d0cae))) (q (q (w 0x1c344f285e50d6a 0x25f449a88651b42 0x2676404880b1022 0x15a428982e714f9) (w 0xa241438007005a 0x125421c83cb0792 0x7142d08353133a 0x360420888c911ae)) (q (w 0x15dc47783ab0b86 0xb9e1eb80e10752 0x235c2148ae51191 0x2e3445c89351e0e) (w 0x23bc17388df0882 0x3841d583a90aee 0x23b4468801307ae 0x4e471811d01fa)))) (q (q (q (w 0x239a08ec4c31349 0x155428540138026 0x23fc526839685cf 0x124c404880b12fa) (w 0xe0c5de8b8c8987 0x31c2289c6fd0882 0x15de55a857b09aa 0x267626a857b0add)) (q (w 0x2ef637586e91c59 0x1f82095c3830255 0x1de43774c71999a 0x126404b81ce8ddf) (w 0x22cc22584491026 0x279434689c71c32 0x3c7a4e3c6f106a6 0x1f8448287f9101a))) (q (q (w 0x19940094ccb9226 0x29c44b489f2999b 0x27ce4748013199a 0x15ec3ed80eb12b1) (w 0xa5447688e51192 0x8c46498dc28fb7 0x15ec32784d50b86 0x23b447288d70c0e)) (q (w 0x3f467d84b31d06 0x23643ed89f311b2 0x37c00347db8026 0xf744e7813312b3) (w 0x19a41734ccd80ae 0x144e28988de85cf 0x144c6d882e70121 0x23b43038ccd01fe)))))))) (q (q (q (q (q (q (q (w 0x27cc3ed805709b6 0x144e07e801307ba 0x1f6e29e86690a15 0xaea289c51311b1) (w 0x199c28449f3847a 0x277a666c057098a 0x15c33489e314b6 0x14478d809093bf)) (q (w 0x2d8407f83dd1d9a 0xa041ee83c90502 0x144e47180130a26 0xf7409888c713a1) (w 0x277c47248c781b6 0x1f742ba84d513bf 0x36c446f8b95117e 0x170c1ee81df0122))) (q (q (w 0x339e46380ff01d6 0x10e42ba89771c25 0x15c4728a0b09aa 0xf74673813700a2) (w 0x231c07580db0b86 0x15ec4ef4ce791de 0xf7446380ff19ce 0x179402b87da93bf)) (q (w 0x22c42bd886511ca 0x71457285a1181e 0x136c2e189df1192 0x4da3edc8ef11da) (w 0x136427c82c30676 0x15a475b8eb114ae 0x2b942ca88c901b6 0x2a5445c8935166e)))) (q (q (q (w 0x1f6c1408b6101fe 0xf7407e88ef0de2 0x239c47185130026 0xe7a009c013119a) (w 0x1bdc09540fd8462 0x4e00988f089f3 0x1d9a289cbf10fc1 0x7fc3be47db9a2a)) (q (w 0x25f46e849df802e 0x14da52bc8091242 0x98c3234a9584d2 0x328a607c6b516c3) (w 0x33b44604ca38142 0x343e32988e499cf 0x2de45b64d1591da 0x207e40f84d696f3))) (q (q (w 0x384a014c02909a1 0x134622388ef19ce 0x391a673c93b166d 0x70424b4d3f8372) (w 0x9440034d8186b2 0x124a4fdc9fb1b43 0x8fc5044dab9c2e 0x36ee1368e049413)) (q (w 0x1c8a5b3c26d16cd 0x25e637e8e0512f2 0x52206ec0dd1775 0x399c41441498342) (w 0x1326264862c9777 0x370e4648e8311ad 0x236c1c0844716f2 0x18c46254dd18026))))) (q (q (q (q (w 0x202c13688ff11da 0x124c57088691182 0xe546e881c519da 0x312e00988db088e) (w 0x23426e8c01311b5 0x134446d4c4b9896 0x13460098c4b11a2 0x27ee07089fb1879)) (q (w 0x339a05bc0b70dbd 0x2622625c1c50b42 0x27ec46b4ce7885a 0x15043a349fb96da) (w 0x150635d8537111e 0xee41db80fb04d2 0x29342f2866d0df6 0x165473b8a2d0e4a))) (q (q (w 0x24844328eed12fa 0x111c4fd88091022 0x23240e2899b0b86 0x237c4fd8a5719ce) (w 0x170c67388c91df2 0x374422384d111b2 0xccc31b854093f7 0x18de4fd88d08a83)) (q (w 0x27ee6828e0f1b41 0x111c5b68a5791ae 0x339c5e588c899cf 0x111c70988c11026) (w 0x234446d88ef11b2 0x134600984d10c6e 0x101231bc419136d 0x26da0a4c3ff0292)))) (q (q (q (w 0x14cc0414ce78856 0x37fe3368e809b43 0x297c38486bb1a4d 0x1c12693c6f1088e) (w 0xc5c341802d19ea 0xb7420283c311f6 0x1c73f807d0a2a 0xc5420b80db1d42)) (q (w 0x134626888e28787 0x33d645f87dd1339 0xe5a268c4d111cd 0x2cc2700c859043a) (w 0x8bc3be4b318696 0x22d45ca4e17843a 0xf8c64f4e2d9226 0x1be41998128993f))) (q (q (w 0x219451687251e22 0x2b84404881112fa 0x50a094c1c51796 0x197c4764e47817a) (w 0x39fe10e87389cb7 0x1d9c3a68d411331 0x39ae7378e6a9a83 0x3bb24efc0bb13bd)) (q (w 0x4a2758c7011cde 0x111c5dd80fb0b86 0x23043be87ea8253 0x2e54716822f043a) (w 0x106c21788df11ae 0x23245dd80f91d62 0x111c2c388e50252 0x10be0838dd10af2)))))) (q (q (q (q (q (w 0x5d402680511b41 0xfd40d68139025e 0x230440987ff0926 0x106c46f86fd172a) (w 0x36c67d8e831dda 0x1fae38088c91cde 0x23cc2f386f90a81 0x21945168da50e4a)) (q (w 0x2024408826112fa 0x1fac0e28bcb15c2 0x170c5dd80fb01d6 0x37441c0844709a2) (w 0x277c4884541885e 0x38b23f5ce3918b6 0x106c47488df0462 0x3a0c77684c511ae))) (q (q (w 0x1c044648e6f19f6 0x167c033815e93bf 0x1d9c3c98831028a 0x7fc06887390e7a) (w 0x1bec19984c31222 0x1c9407c80fb0df2 0x1e6447f8c5b145a 0x2024405892112fa)) (q (w 0x71477c8bcb15c2 0x170c2bd88e513be 0x3744223842f0a82 0xf8c090406791b2) (w 0x232477c88de885f 0x4c46d8447193e 0x38426883e30eb6 0x1fac561406780ce)))) (q (q (q (w 0x384c460896d0fee 0x236c22388ef1896 0x19c00988d9020e 0x254a009c4d1085e) (w 0x4c47140679be6 0x150631784da8027 0x25f44b186351c71 0x167e1c084471242)) (q (w 0x167a31acb5f149d 0x4c47346f98de2 0x1c963468cb08027 0x25b424c863118f5) (w 0x4c478475b9026 0x1fae01f8d128027 0x36e24efc9d91585 0x33a25afc9530d1a))) (q (q (w 0x5125ddcc691c6a 0x51263dc15f0192 0x17043914c9f8f26 0x19bc41846fb8df6) (w 0x3686358871699f7 0x369634f82dd0631 0x1a4a6dcc031057d 0x29a6e8c22b0446)) (q (w 0x19bc039871f0bb6 0x2cdc677859d1a42 0x203c421897d126a 0xd6401d88091016) (w 0x1d845ce80cf17ea 0x1bc40e58cd9073e 0x27e04f811080e7 0x257a2edc3310c75))))) (q (q (q (q (w 0xd4c452480f801a 0x27ae1ea89ea9be7 0x32a2716c3d51dbd 0xc9c47e4ca98016) (w 0x368c4f182ba9c6b 0x3aee33288e89d73 0x1b9a769c31501c5 0x25dc5264ed58d4a)) (q (w 0xc9c1958d0892ef 0x235c76988c8949b 0x3b4e07188c89a13 0x189a779c38911bd) (w 0x309452142438486 0x3bd640489210ff2 0x25f47028bbf0e41 0x71c3b34bbf9242))) (q (q (w 0x1440f681369def 0x92c4684ef99416 0x3c0632988d09dff 0x12524d4c6691351) (w 0x98c1524f0786ae 0x3c1e0e08f069e13 0x4da78dc43302f9 0xa1c4b2825b0042)) (q (w 0x4547664f1f8512 0x3b3614083cd1b46 0x242160ccc30581 0x330e33489e31ada) (w 0x278c661827d0579 0x745cb4d6d8cd2 0x760348233006e 0x1b9437386970d9d)))) (q (q (q (w 0x3cb62d7817c972f 0x3cc60e3803d15b1 0x2e16722856d1709 0x300424981871e4d) (w 0xfcc7428a549c8b 0x1041544e858de2 0x3cce47c81789e4f 0x3cd61f9820504e9)) (q (w 0x21bc70282970c41 0x2a1445388ad1242 0x14da14bc6f10e0e 0xfd43908af90b22) (w 0x24843fc897d1146 0x2be279bc3890de2 0x22cc4be88131c8a 0x6d45f64f39914e))) (q (q (w 0x3cee045810497db 0x2b7279ec8f50c79 0x2cec2b84f3f84a2 0x1a2413482611e83) (w 0x341c79888090d22 0x1041a98b6d1c4e 0x8b439e4d0781ee 0x80c10382a69c4f)) (q (w 0x2fd460087670f42 0x2be2101c8130f8a 0x20ac46084f10ada 0xef41c58274840f) (w 0x1d3449087b5156e 0x27945268357114e 0x3dc22386f11c32 0x22b4437861c84eb))))))) (q (q (q (q (q (q (w 0x1bc40fd87090dda 0x20ae4048e448f43 0x1902023c0470171 0x16c4514464195b6) (w 0xd640c88b768b63 0x111c70487230e42 0x1f844908e3904d2 0x381c4fe4a299916)) (q (w 0x9ce3da8272949b 0x32c256dc1b51ded 0x9d63468275036a 0x235c46f8d091c95) (w 0x1f40034e0791b2 0x2e9c0884e0982fa 0x145403e8f2c974f 0xb5416e800711f2))) (q (q (w 0x1262722c31507fe 0x4e42004ef78382 0x3cc61c383989e5b 0xa272cc33d1cb1) (w 0x7ac6e440298a66 0x34c632b8d308a67 0xb9a504c4111411 0x10646d242e780aa)) (q (w 0x2d9e3288b669b4b 0x32a26e4c1a51e1d 0x11444bc4095812a 0x32a61ee8ecc92f3) (w 0x3be2766c5891df9 0x165c6724ef987ba 0x3bf60d28f1699cb 0x391200ec4b90039)))) (q (q (q (w 0x15f46854e45882e 0xc1604583049a17 0x381200ec0cb0039 0x3c3e1c486fd1e6a) (w 0xc5478bcecf1c11 0x2f0437583b89e6b 0x14127a1c1cf0306 0x313c55b4f459d82)) (q (w 0x2b72627c92112fa 0x235c6848f47848a 0x3d2e1ea8aa69e93 0x23644688b9f11ad) (w 0x3d3e14083d09e9b 0x2a1c4bc89211055 0x223a415c38904da 0x19dc78786bb0f72))) (q (q (w 0x381452787210666 0xe2449087f912fa 0x3c3e3cc81628f73 0x334a62bcc570545) (w 0x235c7828cd38ca2 0x3c1607083ab1262 0x181c30e88710e11 0x3c144624f518ca2)) (q (w 0x148c6114f058de2 0x3d4e4b783aa9847 0x19dc2e6809716ed 0x2be424a82fd065e) (w 0x25f440987d50e42 0xf2445388b30872 0x3c7c34689e51bde 0x23b4378829511d2))))) (q (q (q (q (w 0x25bc46b8353042a 0x3841d589310b0a 0x122c78288c509a2 0x1c4204bc2950e36) (w 0x24c62d48495942e 0x2dde38d848b0026 0x134638d858509a1 0x25c4628b7711dd)) (q (w 0x231446688d0812f 0xd4c70c4097812e 0x233449788d6919b 0x231407088db088e) (w 0x3d4c4744097812e 0x25e46280e1012e 0x25c07089e711a1 0x24c44774097918a))) (q (q (w 0x122c4628013012e 0x24b41d640978e36 0x181c6e28a86925f 0x263c2cd8d2696ef) (w 0x224446868b0d0a 0x248447a89629a4f 0x1c1c14b88a70536 0x30f446f83891a4e)) (q (w 0x3842b4892d0966 0x298c46688d70de2 0x124c0d88c011b02 0x19445c24297888e) (w 0x25f457c87210d76 0x229c336892110ee 0x16542d38b370a2a 0x6c4044888d052e)))) (q (q (q (w 0x111c2498d811802 0x134438d88db0026 0xf5c4d0848b07c6 0xa5e3788097118a) (w 0x237c1c48b771e6d 0x1c1c291892d187a 0x202c49a8d530e12 0x235c37882971012)) (q (w 0xf5c46d8447119a 0xa5e04b88c51342 0x16ac2148e0f1e2d 0x235c14b88c903c6) (w 0x4c22389a1119a 0x25c46283d711b6 0xa4214bc71b0916 0xb8c6248681068a))) (q (q (w 0xb6c5ef8c548523 0xa4446f84350712 0x2a8432688ed09aa 0x1c47286950486) (w 0x133c2628e81075a 0x236c070856912de 0x9a42e48536970b 0x290434883b7150e)) (q (w 0x24d457c87210e1a 0x2024405892112fa 0x2f7e378844716da 0x392c4768a5f11bd) (w 0x19b45ef88d71296 0x2e142ca85a70a2a 0x24c44778447029a 0x134438d88db0026)))))) (q (q (q (q (q (w 0x23b252fc0e10916 0x104c55088df1056 0x25bc740895d0d2a 0x297c46485ab0ad2) (w 0x24c4477829711d2 0x134422380130bb2 0xf5c1f189a111b6 0x122c04b88c501c2)) (q (w 0x66408040978e36 0x354c5148828852f 0x1f8445988c11242 0x1bc42238c8b19da) (w 0x2cec4068d8089a3 0x2be46c4868b120a 0x23045cd8d53199e 0x1bc431988751166))) (q (q (w 0x28a606f8ec29057 0x1c843458d531239 0x22cc4608a5519e2 0x297e11586f10c66) (w 0x2e161c1860718d5 0xfcc55a8d891b15 0x2f7e3fc887712fa 0x2bf430e80c31cf9)) (q (w 0x1e92624c86b0fc2 0x88411b813f16ae 0x2f7c4358db51892 0x181c67888310f6a) (w 0x1a2c6a989e50706 0x2e1459b859514aa 0x9cc41847a58de2 0x1fae01c87ea84e7)))) (q (q (q (w 0x2d5e1a9835917fd 0x1c825c2c9af1585 0x1bb41cb487b90f6 0x1ef443b88ff0c7a) (w 0xd4c11182a30f76 0x1c419851497bf 0x2ffe740856901be 0x13426c8649000d)) (q (w 0x197c6548ecd1a8e 0x1c7431c4c4991da 0x349e20b8f3499db 0x202a6c0c31511ad) (w 0x20c42488859112a 0x362e1178d2105ea 0x15c4d489ed09b5 0xc9c7a149ed8b12))) (q (q (w 0x298c24987b10142 0x371640587ef1172 0x263c01f81c11549 0x36c7224e0f99e2) (w 0x1df41cf4e7d9192 0xe141c3896d0c66 0x1e840fd88b30972 0x383a761c655166e)) (q (w 0x168c4598d5317f2 0x112422586330b36 0x235c7618e7d0caa 0x122c00988e91dde) (w 0x1bc446c88c50e36 0x25c46888e511de 0x2fe622088df0872 0x325432686491a29))))) (q (q (q (q (w 0x391400384d911ae 0x2324061877d0012 0x25b43e28633073e 0x7ec4598385070e) (w 0x1c6c2458013166e 0x234446c88ef118a 0x111c46d8439012e 0x383a64ac44111be)) (q (w 0x1adc707c69306a6 0x23b468a84d50c72 0x184447284490896 0x32542d1859b17f2) (w 0x18cc4598a551102 0x25c46c88ef11a2 0x18943248c3e9cfb 0x383a324c6571542))) (q (q (w 0x23b468a8e7d0c1a 0x112422584d90c92 0x1844472844711b6 0x32542d1859b17f2) (w 0x18cc4598a550d06 0x25c46c88ef11a2 0x2442ab89d29c1f 0x1a040a386c30bae)) (q (w 0x145434a82e3080e 0x15a426584cf000e 0x383c46481e301b6 0x237c5fc8c950b2a) (w 0x4c2c284390882 0xb8e462871b0916 0x25c46c882b14bd 0x237a415c8e50caa)))) (q (q (q (w 0x232466581e31a4e 0x3b0c46b85951056 0x231400985d91dde 0x1bc446c871b0916) (w 0x25c46888e511de 0x2db4349482b85c6 0x20c43188905101a 0x33c439085230cde)) (q (w 0x22cc4608a550e12 0x3caa52fc6f10c66 0x19b446b87410b92 0x148c26585150786) (w 0x237c52a87090ad2 0x332c79c80db0b56 0x20ac4748a5f1192 0x16142ec88d105c6))) (q (q (w 0x231438d848b0026 0x23bc378809711b2 0x20c43c18d6085c7 0x2b2c42c87390d0a) (w 0x12d425c8385070e 0x2cdc3d081fb114e 0x266467d830a8787 0x21dc4b6886f0c72)) (q (w 0x181c45388b3115a 0x234c66447838c9e 0x166c2d187831aa6 0x23bc474864f0786) (w 0x23b426a809711b2 0x111c46d83dd154e 0x239421c82e3118a 0x234e2c28ef89057)))))))))) (q (q (q (q (q (w 0x275408a86651401 0x20ac46980df000e 0xf7438d848b0026 0xb8c462844711b6) (w 0x36c77c41158872 0x111c46d81151192 0x122c00985850872 0x45617188c50e36)) (q (w 0x2cea415c0df0ad1 0x362424884930142 0x24144be880d15f2 0x1e0c6a98ccf0fc2) (w 0x13541e1859b0b46 0xebc62486f10c9e 0x231438d848b0026 0x2394477809711b2))) (q (q (w 0xf0e474811505c6 0x6443c1c1c1131d 0x1c842498d530666 0x22b43d88c5b15f2) (w 0x168c490897d101a 0x7ec3f089050b36 0xf0c46d83811586 0x1bc404b88d911d2)) (q (w 0x3c1a1e1c11511de 0x3a1459d8afd135e 0x1c846c481550cee 0x25f41fa83f315f2) (w 0x33c41c186f10ff2 0x35aa500c9e10b46 0x25b46c484931332 0x229c459897d1026)))) (q (q (q (w 0x8f457589d49333 0x2e94003834b04f2 0x234c1ee80c301be 0x27ca469c48b0026) (w 0x37c5d280070696 0x4d409b83c50186 0x11d44b2809100a2 0x122c009858508ee)) (q (w 0x28043f049f387ba 0x234c4f988df1226 0x136432d88ed1332 0x25c46c88c50e36) (w 0x45417188ef0de2 0x1e0a1e1c3c30c22 0x295419981910cde 0x316c57c87210926))) (q (q (w 0x25f440688ad0f62 0x24142cd85a31242 0xe0456181fb0fc2 0x25c46c83c311b6) (w 0xf0e08a88ef0de2 0x8f411c80291e35 0x1440038e1b090a 0x3be409b83c5009a)) (q (w 0x15a40f183dd118e 0x4c2d5858501b6 0x2b0c47f8dc4890b 0xf0c464848511b6) (w 0x4c2ec82e3022a 0x236438d848b118a 0xd6477b4115812e 0x2be40c3849285c7))))) (q (q (w 0x30041718cc9131e 0x354c6678905101a 0x83c53e83d0830f 0x37c3158007041a) (w 0x10e4220856911be 0x61c4748a5f098a 0x33c434185230b2a 0x22cc4608a550e12)) (w 0x4c2c2814d0c66 0x2364462871b0916 0x234408a88ef0de2 0x187812e))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,222653386473476),(7,26598766346968594762637317),(9,139653010686105),(14,257522057164194992526507319301),(15,7969822190145161576581),(17,1026932878649893001),(18,300845505733192607123278528083850012336273),(20,125357748953229),(33,21762361988639290457923588),(35,62870636594534725597626501),(51,4686036000204541804589),(57,419248980076570652997809128264091375468569),(68,222654191878160),(74,2804112281281264459785),(75,99514325671960),(79,7140101456227307312058351917121553),(83,128451320029296518781566984),(91,71939794175231499683070152),(96,15975105562108967944211),(106,1918614521447696187396),(110,6936804533563640979589),(113,99516675235989),(126,1387164214124453908),(138,9298059802898438848536),(139,8523251546599267180693),(142,15571132617),(144,101167217844377),(145,16322195845417702990692356),(146,92369782481033),(147,38388006895683750492110877),(148,314466089676568000065362632733),(149,549493034568818724),(164,103366643761308),(181,15385147560757058314260),(195,623977094354757029489530871832),(202,130869688240410236721250326),(207,10403119255),(231,29015916919841163728584720),(232,29016581061176261829951504),(251,1008911880453062808),(253,4686035995256739479588),(257,39553304299155932711546331799683015722781057892360),(259,71780887947921566038560228772610760712),(261,130869835760325128897200163),(283,20771398479256599329133785817098108932),(289,1062977070777671843),(293,12148088997),(295,15369314469),(300,1026919682631073957),(304,3383639),(313,262470491963590266310227189794),(314,2576175535504918424150174347886617),(328,584378731420946396319946408099),(331,10805772439),(344,855784545856962697),(346,6789217067975790723209),(352,574464631308560197744541761685),(371,972888033719558289),(386,4219248810406530747288944932692101),(389,13134568225872584187940),(391,71636086715060426458071173),(394,102815948365981),(413,131403519107230),(416,131403183644834),(430,14905257468874591666192),(432,7121285482900595490973),(433,11879686302),(457,119988027662287466500734994),(461,11363649242107258019859),(487,7010591510957521100953),(535,12148088985),(550,1783460091014864912),(558,38083524784860919274651664),(560,38083487868852574695440400),(578,5152356021560699474054613386371225),(579,1396149973036736537),(586,2072796),(609,38386863053418397889232928),(612,8707908163812029923461),(616,314474552673940237323019395113),(623,106398090135934631783505989),(636,563003833450930212),(648,222658218901580),(649,169880452644886),(653,12986944728738331992096),(659,126941195970631135958433804),(662,130857454641328),(665,7121204404911619604625),(667,4095654622005155168302),(672,1630311),(689,129757741351061),(690,8560320693825260920996),(699,31133566534280436378812438),(713,15237560095721850101786),(716,106390158035981287140098077),(719,124826276897700968265080885),(728,139103321940125),(739,1720444883153936415),(741,14610298740170369122320),(749,108202919607636519910105135),(750,14611262528082074214429),(792,1788098380413870109),(793,15975452360722832760861),(794,14130777951703012884522),(795,16980074669),(800,886422498856947903115425497158),(804,1062976521021997239),(813,1040457421293019305),(826,13134581738870691110980),(828,130568490019389275818967082),(841,4021867644610805334060),(845,16980418761),(855,1044961021390069924),(887,36875853285287710563794979),(892,124826276911211767147192373),(893,1720444883154198590),(908,139102986404013),(914,38388006913682203868504096),(922,213857293451268),(923,213862125879372),(924,216056316706820),(925,27202085455049552476389380),(926,218255339962372),(927,210560839303200),(928,3911142140323983622172),(929,128450877253388956818538501),(930,224852409729028),(931,224853215133712),(932,2398342471100536193044),(933,93394131737694472273362980),(934,217706389553168),(935,3481897),(936,3514653),(937,213858098855952),(938,3547417),(939,4685909879624369905686),(941,1072075721021270115724938166301),(943,3219725),(945,3350797),(946,1062181872851422762905601449992),(947,215507366297616),(948,15384809751750262292499),(949,220455168622608),(950,15827531609519291531283),(951,70125409069397757016703121),(952,15237235799160585879571),(953,129660762420795607546544150),(954,124825059142337090847719446),(955,126940679326662691903455254),(956,128451984121095870547787811),(957,124825206662251983023669283),(958,1254504710997364850692),(959,3252501),(960,1071983718196240553),(964,3449113),(965,12138353934861957513224),(966,3514649),(967,84628386370166254490329113),(968,3219739),(971,3350811),(972,3416349),(973,156683964022804),(974,76472675121944018016419881),(975,3547421),(976,314474552747727228462136991780),(977,231455385731122),(978,161641991138883679060557361374555763329071261677846557),(979,188574432247858),(980,869299193969320086),(981,2892105),(982,3481959),(983,3514697),(984,1396149973036736550),(985,55617340003333672759754888),(986,3252519),(988,1022576860345961826778916249640),(991,3449129),(992,11400556238304780255240),(994,3547433),(995,3219755),(998,918838790138994845),(999,3416365),(1001,3481901),(1002,3547437),(1003,7707625163716305592310036380844048),(1005,37782843009601082367393808),(1006,3514711),(1007,3416379),(1009,2398315446753187594260),(1010,869299194036560032),(1013,22064925534484117701410825),(1014,314463368523481624088825462792),(1016,3449143),(1019,3547447),(1020,3383611),(1021,3449161),(1023,3547451),(1025,1876169),(1027,4612172439626294001684),(1031,21762362033678585602113545),(1033,3547457),(1034,216061149134924),(1035,2804229396312455528452),(1036,3252549),(1038,3252551),(1039,3763460089244863840260),(1042,842273747243344016),(1043,846773498580123788),(1044,1396149973036736534),(1045,990910678431899781),(1046,1148544912062808238),(1047,176475173322772),(1048,217710416576588),(1049,125907840114851),(1050,55617303037778584380014728),(1051,224307486343244),(1052,62870636635070970534658181),(1057,37783433354953237272592409),(1059,12654903335411828588576),(1061,562167574122539872643765533257642019012612),(1063,1860053723494785074),(1065,1062963874759049385),(1068,218256615301124),(1074,3514721),(1075,1062973220876525708),(1078,3416421),(1079,3449189),(1080,3121509),(1083,3383655),(1085,314473646274736963221100937254),(1086,1148520721598988442),(1089,2548021),(1090,11437445230550361497641),(1093,279253417023684628),(1096,7121285486199130292377),(1097,563017030208028722),(1098,229256362475570),(1099,842273747243442339),(1100,1148547663124029610),(1101,1062977070509195409),(1102,12215083159),(1103,85838345315541998721253396),(1104,1148547113166889158),(1105,1396148323769245737),(1106,89464237222574612355031048),(1108,37782916796574630708518941),(1109,11843206029682604670984),(1114,3137845),(1115,170979964272662),(1125,1860056471602659398),(1126,38388006913682204338266153),(1127,55616971036922052972101768),(1130,97318120980524),(1145,12986944727089064181789),(1146,1396170314471628838),(1147,8523224525002375504008),(1148,123706736386205),(1149,584365431650461100515561529484),(1150,1807988108998335512592),(1151,3416373),(1152,1071984269763879057),(1153,208915598770235),(1154,3449141),(1155,16980476129),(1156,3911115109376611991556),(1157,864796144299327633),(1158,77076068507949713904205980),(1159,1396198901773951026),(1160,169328482099220),(1161,169328750534692),(1162,3481957),(1163,2924853),(1164,386576056485746841128533113405176614617092),(1165,22064593493088042150412297),(1166,21103746043026268981116750653016055844),(1167,8707894628271988703377),(1168,3383607),(1169,2629943),(1170,31132238197548901095252000),(1171,2941285),(1172,72237302682620305099563049),(1173,7121298999747328475305),(1174,12148121765),(1175,103366241132692),(1176,2072801),(1177,1013431976714305681),(1178,3416445),(1179,3121473),(1180,11843224044081382588428),(1181,209461327675424),(1182,169328750534676),(1183,3121461),(1184,37783433354950488090910740),(1185,1441205211435089945),(1186,1387164214124494889),(1187,8560118005452541993105),(1188,127558718169252),(1189,127008962420909),(1190,197370525270066),(1191,63144820948320800601846590331817443373),(1192,126456052408487),(1193,1387164214124494893),(1194,905318643394617489),(1195,1387137825644060713),(1196,10872889493),(1197,102816485245085),(1198,103366241058973),(1199,21762362033678585266511876),(1200,869299193029845145),(1201,227057339220018),(1202,123706736386201),(1203,101167217803417),(1204,125905424130180),(1205,11400484171913575448596),(1206,3547445),(1207,15369412773),(1208,3137857),(1209,12987079838376689074208),(1210,3449175),(1211,1544804497485185075),(1212,572008833682432038),(1213,129757741818020),(1214,3383679),(1215,1139516820946329753),(1216,4686022494354267422752),(1217,228702781046816),(1218,37783433305411993916342304),(1219,4612172457769041264672),(1220,16980082845),(1221,127558718529700),(1222,101167352037528),(1223,3911115109377417396240),(1224,217896187293811511616619069460),(1225,14966554779),(1226,2548009),(1227,125906699329684),(1229,626454788301672575493671821344),(1230,1540287703919870025),(1231,1071984268623225001),(1232,101716973527080),(1233,990910678432129177),(1234,129757943210185),(1235,101716168220724),(1236,8302007721203017785480),(1237,1031430429889437869),(1238,127558718398628),(1239,2629941),(1240,1031443075883933894),(1241,16040960221),(1242,85838345315523856779345932),(1243,16980082861),(1244,16980123821),(1245,31435539694226968511299652),(1246,15369576612),(1247,1941548),(1248,846777897163497635),(1249,4706083584322330994628697533776004),(1250,106114751733918),(1251,21104029984378900494747911226055163928),(1252,108202919603130169624502319),(1253,1044961020786057379),(1254,869295345141883030),(1255,828762948092846230),(1256,828762947555868816),(1257,8302034751047790231709),(1258,7010591510957722460310),(1259,106115691405456),(1260,11400556267445663858724),(1261,1387138925356941332),(1262,1607853794636169308),(1263,31435797993673398440861732),(1264,208915598639163),(1265,11879653534),(1266,1711437685778587693),(1267,101167217844372),(1268,17114652862),(1269,1139511323186798761),(1270,70125999477805803189338265),(1271,16980222149),(1272,557139516568430222437820596368),(1274,139102986346669),(1275,1139538264443134116),(1276,846776247359135892),(1277,12148121757),(1278,16980484300),(1279,139102986444973),(1281,103366643687583),(1282,1031425481348817032),(1283,1139515171880018074),(1284,8707705475438841536675),(1285,855784545856987280),(1286,869297544769233046),(1287,8560118009301034098824),(1288,2398355981899217051668),(1289,140200686117008),(1290,3137917),(1291,2072813),(1292,12986944727088527310875),(1293,123708817088672),(1294,101167217844381),(1295,1031445275444060308),(1296,6085460710890110692861538700902412),(1297,1711436584656273453),(1298,1148521271623278762),(1299,1148520721666203798),(1300,7969822190145161535621),(1301,16980074653),(1302,1720444884831969342),(1303,6789181034780523896968),(1304,140200551866512),(1305,846779546565206189),(1306,11585104753182225391642),(1307,767541564736506847820750389252),(1308,1540279455770124307),(1309,70124745022643749386526856),(1310,309517956961089724291509600300),(1311,146090526637718666236546646020),(1312,208915598639155),(1313,1396185707433091094),(1314,1148545462288375977),(1315,125356405497893),(1316,196266382737444),(1317,4538367472023697268772),(1318,16980484284),(1319,11585127269531094761514),(1320,169882936098924),(1321,17113538623),(1322,208915733127276),(1323,12147990572),(1324,12953460894),(1325,1044945627757355141),(1326,129208187396292),(1327,314474552599991129792194093085),(1328,129208187412646),(1329,1441221704109449264),(1330,229259247788082),(1331,9408879910273145839760),(1332,129208187412678),(1333,1148557008972873936),(1334,16980418780),(1335,140203236565192),(1336,127558718136453),(1337,127008962584740),(1338,97318457319582),(1339,122607426191521),(1340,869299193029795985),(1341,89464311009554755215458312),(1343,89464311135655545251635236),(1344,208915598770275),(1345,114861087508179586827198500),(1346,4612172442925231693872),(1347,11437445230550093021225),(1348,1387141124380270633),(1349,940942028867007175288410570788),(1350,26598766387492194846162952),(1351,7564011842069960360093),(1352,455615133428830169469295992983),(1353,106114751766686),(1354,274854729019115365489080344615),(1355,2924841),(1356,11585325460900249296946),(1357,1441187619047448601),(1358,1337604827618082848),(1359,257511175503540295367609548808),(1360,129757876101284),(1361,125907840041101),(1362,31434469602905265302405128),(1363,1040435979876753577),(1364,14966800539),(1365,103366442524829),(1366,869295894964731967),(1367,777484077004163123608587558962),(1368,106115490029721),(1369,26598323548540835505274888),(1370,1612345298226061350),(1371,1396149973036711961),(1372,828762948092846232),(1373,828761848849662109),(1374,4685765761137155276832),(1375,11363649243207575085076),(1376,16624427273292065200537604),(1377,169328482099236),(1378,1445689568937787417),(1379,2398342472200047820825),(1380,37783433354957087979618340),(1381,37782916828106975730884644),(1382,855785096552505513),(1383,812120101421584147896101838865),(1384,1013420430231576724),(1385,1396146124611698710),(1386,26598323611591230288461832),(1387,32644797613767974040444964),(1388,26598766324441800062976008),(1389,1765446791144415257),(1390,842272647731773588),(1391,1067482319874031792),(1392,2398355982999265525792),(1393,7121289988698977632404),(1394,1711437685778554909),(1395,1711436584387567645),(1396,8265132246904217993364),(1398,2941225),(1399,16980345037),(1400,140203303690438),(1401,188026622509126),(1402,70125113957525223174881433),(1403,10330573028282805157896),(1404,1720444885033271358),(1405,1540284404982284358),(1406,1387141124380196884),(1407,905324691513983121),(1408,842268249215500451),(1409,56826413396899792099238028),(1410,1148548761762881719),(1411,129757741654212),(1412,1148545463831879849),(1413,62870636635070971071570060),(1414,140200551833744),(1415,1387138925357015081),(1416,37782916828106975730901028),(1417,11437841569857289994281),(1418,106115691372688),(1419,13422567513),(1420,7121289990347640987785),(1421,1720506457818873918),(1422,127558181585072),(1423,13134644787066249257001),(1424,11400556238304780271652),(1425,7121289985950198530201),(1426,1071985917890527405),(1427,1148547111555825837),(1428,869299194305052705),(1429,1148544912532775088),(1430,130855642439825),(1431,11437445230550093045801),(1432,8560050449806849876005),(1433,7416460407477615337608),(1434,1396207697866973234),(1435,208915733127260),(1436,140203505017022),(1437,4685950428514630352912),(1438,17114685630),(1439,1058450378654703789),(1440,1058450378587480221),(1441,65289410679062857581273236),(1442,218261983870994),(1443,209460522156052),(1444,4612235508163019046932),(1445,507612242114560930430376452229),(1446,1058441031329284259),(1447,855787295844180131),(1448,107605761626497342771732516),(1449,2580789),(1450,37782658384515667086123034),(1451,262462935181057464451350151198),(1452,14056968457410037825562),(1453,8671001142324062691491),(1454,89464348038150891455676424),(1455,4612140932570844381229),(1456,1071984270166769703),(1457,1788098380413870100),(1458,1540282755513245721),(1459,13208364209366676987945),(1460,9408708773487305949344),(1461,77077323026176457953362077),(1462,1441187619047579689),(1463,66497856892333821625868428),(1464,32038231518424479794610180),(1465,33549388792942766262992900),(1466,846777897163530403),(1467,36876037982423024912449577),(1468,2398355981899552628777),(1469,574474000999981869804061909045),(1470,90673421170501635002310673),(1471,89464347758918368374235141),(1472,124825391170226766032961571),(1473,13208332683067894841382),(1474,176475307679780),(1475,3763460089245669244944),(1476,210562785673286),(1477,4685968447862754517065),(1478,1720444883153961019),(1479,3468384220218468253716),(1480,15827743316089871466528),(1481,107599010100150317097525289),(1482,1720444883153985595),(1483,76776124642991820974194862),(1484,2109620692289638907222691686940680),(1485,13134568225872584024105),(1486,1783495275789672464),(1487,2398315445104255696916),(1488,2941237),(1489,4685765761137155244052),(1491,693303852728149318016837033992),(1492,66497782988262836897218700),(1493,147891428212812),(1494,408356786708674301568382375699105685045252),(1495,17114316911),(1496,11806488200064876650521),(1497,2398315447853504561184),(1498,109953914445833),(1499,1720444880603570199),(1500,869298094525046944),(1501,792313665255936879660489957421),(1502,4538385488073688784932),(1503,1022608598670229541839668994103),(1504,1720444884831445023),(1505,1441187618846269481),(1506,1441187618846138393),(1507,869298094457921684),(1508,11806488200064876781609),(1509,1441205211435089949),(1510,84628054292737532555853841),(1511,173181269458994),(1512,869295345544568996),(1513,13134568226422339739683),(1514,1765480877145907216),(1515,17114710079),(1516,104465954168855),(1517,84628054184644544429195281),(1518,89464347776934416151093256),(1519,257522660594051107315461201958),(1520,983019296370716496260558503940),(1521,1396148323769114649),(1522,402940849268354554979701151309569871519752),(1523,10920940892388331905032),(1524,1441187619047464985),(1525,89464348029139843910148101),(1526,1783461189653897241),(1527,869298094457921696),(1528,227055057289238),(1529,94905178124557991190716439),(1530,1441187617638129681),(1531,33551713289879779272802320),(1533,1071984270166646947),(1534,1071983718397567139),(1535,8634107671771513987225),(1536,1441221704109383721),(1537,3726688208735562776580),(1538,17114685662),(1539,13134568228071808999492),(1540,49187399129987718660760320031118868488),(1541,4095654622005155168305),(1542,96725650673923516201844767),(1543,1044962120431427623),(1544,1878068121601269795),(1545,1765472083938951214),(1546,1720497661725876286),(1547,13134563722822712401961),(1548,309521886043776919736875819033),(1549,3121481),(1550,572010482949873689),(1551,85837127659277656353087508),(1552,227064117133382),(1553,427414925790647360925518050267516010463250),(1554,52174673558427725714604732584797896727),(1555,869295895300382880),(1556,169882935853115),(1557,209460522270756),(1558,1720444884832075873),(1559,37782916828106974120288297),(1560,37783433336941040000933929),(1561,869299193298288797),(1562,31132533327438582426968072),(1563,2892057),(1564,89464348038150891925479432),(1565,140203504656567),(1566,842272647731773593),(1567,13221798050),(1568,170980367073302),(1569,32644797613773472068378665),(1570,216057726263300),(1571,1697253590914048327684),(1572,8301935653711428919398),(1573,4686035998006323953693),(1574,1040437629076840592),(1575,15237582622514066415641),(1576,84628054184646193965113349),(1577,123709555318944),(1578,272378244514438206082985115689),(1579,732916120596624135659098284068),(1580,842274297536159913),(1582,180753149637104807116955320329),(1583,128654404575399),(1584,8707854107422362206348),(1585,17114194087),(1586,176480005865580),(1587,1441205211435089951),(1588,1441205211435032607),(1589,209465153175602),(1590,9887797121270665052173),(1591,15369347237),(1592,14648106473887027863556),(1593,10330613560679719968788),(1594,3800358059550829625364),(1595,824258248953847960),(1596,1044961021121700003),(1597,386607625975242043053318344109611473346572),(1598,3800484176835083935785),(1599,1860043276859023382),(1600,1860043275852242969),(1601,14056990977057039392797),(1602,7121289990348245041297),(1603,1139516820879122589),(1604,1441205211434975257),(1605,1387164214258737193),(1606,29318849481636657039089684),(1607,13208364209916567371849),(1608,106389051217826614904102941),(1609,227055460089926),(1611,77076105410446709979668638),(1612,38083487868852574494113808),(1613,1540284405183340569),(1614,1720444884026638427),(1615,14610226662232278917138),(1616,107598382910851810973032521),(1617,12986944728738331762705),(1618,1441205211434917905),(1619,14647169698224553762867),(1620,1040432130579177621),(1621,7121271975400248189085),(1622,140203236311206),(1623,1040435979809480854),(1624,4686036004053637849120),(1625,29319956290787428287234064),(1626,3246942226540660965384),(1627,180875568922646),(1628,1878070871991263261),(1629,309521886043776935682948923472),(1630,176479871082532),(1631,584377824689746734099123536009),(1632,106390084249006641569308697),(1633,7416419875631530279070),(1634,238047824592932),(1635,38388006895683748948852761),(1636,38387305887873854989656080),(1637,2576103723798526460105826016395288),(1638,8449581673792694198425),(1639,114859316620744658996461597),(1640,855785096552390815),(1641,4612235514213554298921),(1642,762587084164157736837386993668),(1643,1787958192546979861),(1644,1788098380413829145),(1645,1878219301228675097),(1646,26598766346961997491544072),(1647,1540287703315718166),(1648,3911146645022182850576),(1649,3579091739248066953286),(1650,563003285842886726),(1651,16980025517),(1652,792313665255936879660489957424),(1653,520009946601979083047069390682692925489240),(1654,886403455360491733279721439295),(1655,14611532742964030554209),(1656,208915598630941),(1657,208915598680155),(1658,1724935288642060361),(1659,1711436585126076507),(1660,3121449),(1662,314470321691835029596234555436),(1663,38388006922689403123310633),(1664,14020912673430744506413),(1665,14500536988059312504836),(1666,99517413490845),(1667,172884213692859377041890937529532678479897),(1668,842272646120177692),(1669,314473645794945954376176549896),(1670,16624611794784794387357705),(1671,109958210052137),(1672,3837386678229071609881),(1673,16624242828372074685399044),(1674,126457259827241),(1675,1720444885033009183),(1676,38388006891162556464275481),(1677,869299194036617249),(1678,10330613548035067789320),(1679,762587084164207280281914384400),(1680,208915598762029),(1681,6308138901064340297025579884216336),(1682,1071986469189820585),(1684,1540287703718494281),(1685,17114652831),(1686,140203236565190),(1687,16980467900),(1688,127008962584749),(1689,106114550341789),(1690,8560158544446459527332),(1691,107598382910851808959569961),(1692,139103724937412),(1693,14647169687227289714692),(1694,107605761608481292780216356),(1695,1842025578270933025),(1696,93091014591345406813380624),(1697,30829600855720030204313616),(1698,980554900165229994935591510048),(1699,69823435900436328175796360),(1700,7969822189595405746312),(1701,140203303690406),(1702,106398090135933532204769349),(1703,314474552895314696800511041572),(1704,8523265057399088947353),(1705,208915598762085),(1706,8670816488142069334179),(1707,15906676909),(1708,84628386370159656816549908),(1709,97318457319579),(1710,4686035998007867482141),(1711,8560118009301302583462),(1713,4381495706021261492624337459609732),(1714,15839568073),(1715,129208120033446),(1716,84628054328772927114387461),(1718,7416419880579332604062),(1719,1724948484660699181),(1720,1144045712898310318),(1721,17114316975),(1722,17114341551),(1723,7121289991998519304368),(1724,1950091077801508884),(1725,106115154485405),(1726,77077839386373590229467290),(1727,1139515171880214682),(1728,102815277228076),(1729,1720444883153936439),(1730,125907571744937),(1731,70126146975193350909526149),(1732,14093884496543895527471),(1733,4237311749177216827153734588039902794615201829),(1734,70124486732196270763475077),(1735,8560118007651766509701),(1736,8560118009301034123397),(1737,12148031637),(1738,140203504959646),(1739,272378244514564324465945534489),(1740,4501446955131822555158),(1741,302088503041446059126781526041),(1742,140203705983159),(1743,13171470721769148268614),(1744,1139531665762648237),(1745,101167352037535),(1746,9335110950025614958756),(1747,32040260867454665727688722),(1748,14611532742964030513249),(1749,2398355982999265476628),(1750,106389051208817216156344337),(1751,10872922261),(1752,842274297670394025),(1753,463910897484898329),(1754,107598235323386771469148165),(1755,65288783480757152201777297),(1756,8560081976655523119113),(1757,11437553339481406758953),(1758,900812295256481924),(1759,65288783480748355504734344),(1760,31435650307131915578294289),(1761,16978903068),(1762,8437796860905691409685980370927640),(1763,126455314186407),(1764,495233748711197223085636001940),(1765,1067482317055287450),(1766,129208119943341),(1767,1040434329870999715),(1768,32947139699608022897991717),(1769,17114579007),(1770,1787958191875989522),(1771,940872817863802708718784856080),(1772,1711436585126076493),(1773,1711436584656314445),(1774,1067482317055295675),(1775,8781713130314444120229),(1776,37782658519623655907237908),(1777,129208187396260),(1778,130857722839145),(1779,1058452027922145455),(1780,201763470950416),(1781,84628386437713650757320721),(1782,1720444884831944751),(1783,37783433323401100503883788),(1784,1148547112965374128),(1785,89464237222583958203867144),(1786,940872213290234954960546979844),(1787,125906229502109),(1788,30829600855720030204215300),(1789,154484940767252),(1790,4381495701185263034733794614706308),(1791,15369543787),(1792,14648101932350692417540),(1793,1878069770264682516),(1794,1396185707433091110),(1795,1031356203995070492),(1796,66497856833788126115897492),(1797,2398315446753187569689),(1798,8707800064226497896588),(1800,4686035998006323953689),(1801,1720444885033295934),(1802,37782916828106973113630756),(1803,16019927483509051410784274),(1804,38388006913682204338290733),(1806,1607840595865649197),(1807,3984960646211776692265),(1808,2580791),(1809,3984960646212179370025),(1810,1396146123604959251),(1811,14647169680630220079122),(1812,90673421260580225223573545),(1813,4612172460517820334109),(1814,103366375415977),(1815,238048227270692),(1816,2398342472200047796249),(1817,846777347407683748),(1818,1807979099599990407184),(1819,1720480069539831905),(1820,11437553318590417379366),(1821,11437229051169768382483),(1822,1860056473481789490),(1823,89464348029142592689324040),(1824,1860056471669530677),(1825,139104060186811),(1826,8301890619914446938260),(1827,10404368998033204142101),(1828,11806353092075116109849),(1829,1031427131153162388),(1830,89464348038147043567673352),(1831,846777347407552660),(1832,1387137825308483604),(1833,824258248618221716),(1834,314470321691835029595898871852),(1835,1540314091997560902),(1836,100067035119783),(1837,15637749862),(1838,10604470301),(1839,58337681405931214381228185),(1840,1842001386934575125),(1841,869299193969451174),(1842,1860035029313708057),(1843,1400689309610868758),(1844,1441221704109482016),(1845,1139514068139606044),(1846,120958896537644),(1847,14832074780),(1848,104465953898550),(1849,8560262142083443769477),(1850,8560230603689764896913),(1851,16980459741),(1852,139100906020908),(1853,309517956961094227341381156892),(1855,14499379557457453006852),(1856,15705350341),(1857,16979959965),(1859,819750800968704165),(1860,855787295844008087),(1861,84628054283725385901481992),(1862,2072764),(1863,140203772854416),(1864,139103724937417),(1865,139104127385773),(1866,1139541563179376841),(1867,990910678767476869),(1868,990910678767403141),(1869,1148547662855405769),(1870,1040432681274597528),(1871,118761014444189),(1872,972881985667440797),(1873,972881985667309612),(1874,13490495650),(1875,1044956623075287185),(1876,128658431582372),(1877,15906717925),(1878,139103926198429),(1879,1148547113099509926),(1880,16980082716),(1881,120960776175637),(1882,1148544911861424294),(1883,130857387237542),(1884,6789226070776797757576),(1885,15637749860),(1886,4095668132804037279793),(1887,65289410679056260041703569),(1888,905319193217540233),(1890,1148518521636069520),(1891,125907236135076),(1892,15705317597),(1893,1071986469257224337),(1895,89070979195029),(1896,201762665545732),(1897,99516675170332),(1898,1044961021591421101),(1899,1941733),(1900,106114550341785),(1901,129757741424773),(1902,1040435979876753540),(1903,103366442524841),(1904,130857589080240),(1905,1148544912062808209),(1906,99139628415845147576156228),(1907,9408708776785840775321),(1908,8560226109437932511365),(1909,945824577910286286126261682252),(1910,16980345020),(1912,76471568700152850823479340),(1913,12482699315),(1914,436943663095641942404158474184941464076316),(1916,68010047202547279460507796),(1917,572010483352559645),(1918,495233748711255771530059260052),(1919,12148056104),(1920,92366024007753),(1921,14056905430107817541668),(1924,89466672332403930195853320),(1925,99516675203221),(1926,900812295524974729),(1927,15384998906233616498700),(1928,106389051217824415410790417),(1929,1540282755513311263),(1930,562166742929010381615983158689588224147472),(1931,66497856833788126115897497),(1932,1441187617906696224),(1934,69520245237368733740368022),(1936,1441187617906622481),(1937,139102986281117),(1938,139103590645948),(1939,89464347903039054343880729),(1940,69520245237368733807599784),(1941,38386863053418397889306665),(1942,104466222637083),(1943,837739356189368352),(1944,169328347611155),(1945,68010194767487721274556556),(1949,12215050385),(1950,886458763716739087169086742566),(1951,842272647731642501),(1952,846789374177078974685460480016),(1954,534852968530387177594783252633),(1955,842272647731814548),(1956,842272647462354972),(1957,1040435979809628329),(1958,6641602578034685378580),(1959,1040435979809530006),(1960,309521885859327508243240263716),(1961,125906430894228)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2472573,get4 s2472573 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2472573 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23a400389c71b01 0x237c56884c5098e 0x61c4648ccb01b6 0x231400985d911a2) (w 0x2364477871b0916 0x351a0c3c115012e 0x16144d484db1952 0x15c38d848b0026)) (q (w 0x45608a8187118a 0x33c42d1833317ed 0x124c52a81c10362 0x22b46e287b10e42) (w 0x23fc490897d101a 0x2b0c0fd87e1120a 0x45446d84470702 0x4c2ec88ef0de2))) (q (q (w 0x236438d848b118a 0x133c4154115812e 0x37e06f8e98830f 0x4520e0c283078d) (w 0x1c6c24580131262 0x320c4644115918a 0x4c2ca85ab166e 0x23bc38d848b118a)) (q (w 0x1a171c09711b2 0x168c3494333830e 0x29543848cf10c1a 0x98c44088b30c7a) (w 0xb6446482130c66 0xccc11586f1062a 0x235c3528aa111da 0x45452382150446)))) (q (q (q (w 0x4c2c288ef05c6 0x25c46c871b0916 0x98c43d43c3918a 0xb6c34082130d6a) (w 0xf0c46f844117fe 0x2a844768d1509aa 0xb8c19988d70d4a 0x16144688a470446)) (q (w 0x231438d848b0026 0x25c46c8115042a 0xb8e47288ef0de2 0x236c44b89591df1) (w 0x4c2c28439088e 0x235c462871b0916 0x236408a88e90462 0x13400343c3812e))) (q (q (w 0x25646d88965026e 0x131e2c283dd112e 0x371448881570925 0x224c44a87e11012) (w 0x167e1c086f10b3e 0x167a3c1c105025d 0xf0c47785d90c0e 0x8c446b84c711b6)) (q (w 0x4c08a82e311d2 0x231446c871b0916 0x13645bd459f812e 0x236c47786f111b2) (w 0x23b4171865f012e 0x4c1e184c70b3e 0x235c38d848b118a 0x236408a88e90462))))) (q (q (q (q (w 0x1e921e1c2e3012e 0x121462488c90c9e 0x122c0098585075e 0x231404b88d90e36) (w 0xb8c14a88e511de 0xf0c46f844111d2 0x55c44a8dc4890b 0x124c52a87090c26)) (q (w 0x1f8440488a7127a 0x131e1c184410de2 0x236c26386f90f71 0xf0c46f8441090a) (w 0x122c00985d911d2 0x236408a88c50e36 0xa5447786f1012e 0x378c75443c385c6))) (q (q (w 0xb8c1e18665090b 0x263a171c115042a 0x1a2c050858d0656 0x298c57c87211782) (w 0x22ec52a87091aa6 0x24843f889351012 0x111c71c8ae10fde 0xafc4f6826311b6)) (q (w 0x235c02b866906de 0x23a4523823111a2 0x1c6c24588c50026 0x25c46c8115042a) (w 0x26f417188ef0de2 0x24c408a821505c6 0x1c6c24588c50026 0x313c60783bc8027)))) (q (q (q (w 0x353a04bc0f71242 0x1a3460c40a18d1a 0x12d43458c2e822b 0x31c466c42e38caa) (w 0x1edc6008c088787 0x22cc00188130f8a 0x2cdc1c283870972 0x195411581fb0f42)) (q (w 0x18241e188508007 0x1342263c7410b4a 0x16342b744d199fe 0x33c43458cc88b3f) (w 0x1e1c49a87071aa6 0x2a3456c811106b2 0x2aaa37cc1bd0de2 0x3dc3ab47a18826))) (q (q (w 0x1eac27947a5888e 0x165c42347b78bce 0x3d468547b995f6 0x150c3dc8cc9131e) (w 0x1adc35c87b70a7e 0x1bc432884d51716 0x1042be85c30396 0x20ae1308d288f73)) (q (w 0x124a423c3531549 0x20be0de80cd105e 0xd644598cf11991 0x1ef2319ce0b0c66) (w 0x2a941558bed19b6 0x216440685dc90a3 0x33643a645dd8f12 0x173435c835911fe)))))) (q (q (q (q (q (w 0x130c4c08aa51016 0x2e722e6c6f10926 0x1bc401b803d0786 0x2cec38f487b8c0e) (w 0x29546a9868b0d76 0x1f84482897d115a 0x2e740448cd9111a 0x225e224844b0de2)) (q (w 0x231e2248c4718e9 0x98443b8ced0add 0x2596089878511a7 0x354c6788387046d) (w 0x23fc49a839914aa 0x334249880b1333 0x88411a8231037a 0x434651880e937b))) (q (q (w 0x1e1c42f8c890222 0x2592407c1cb1016 0x135432788c7007a 0x1b9a4e3c57f0c0e) (w 0x111c68c49ed8d56 0x28063c2810c93e7 0x328c47e4a6398fe 0x8d4118899894fb)) (q (w 0x25b466c49998442 0x27941ab88b30e9a 0x112c2248cd49543 0x2aae072817c954b) (w 0x2bae0de80cd1b55 0x250a5bdc0cd1115 0x17725c2c447170a 0x337456a81130452)))) (q (q (q (w 0x2d8a2eec1bd019a 0x2d8e66c8dd5018e 0x204c4b68bf5173a 0x16440638c22974b) (w 0x24f452a89e1031a 0x23fc49a83f515f2 0x202440587f912fa 0x6361c184410de2)) (q (w 0x2f060de80cd1745 0x26725fbc9010121 0x183431c4bf98b86 0x26bc0394bff8cde) (w 0x35a425f84ee80e7 0x21a443087550ff6 0x206401e85430bce 0x29f2277c831131e))) (q (q (w 0x24d44328c891a42 0x230445c88bf1026 0x167427786b70e3e 0x170c26a898519ca) (w 0x147c2a344ef8396 0x22b427884f314aa 0x2d8c3f489050f5e 0x1045f687531076)) (q (w 0x2fb2430c1c7036a 0x2f040c64a7d96c6 0x2f063518624831b 0x290a277c6f109dd) (w 0xf4245bc8df116e 0x18e4131871d1cae 0x181c1308877156a 0x151a604c43909aa))))) (q (q (q (q (w 0x2f92607c7531076 0x12d46078359038e 0x1eec41084f109e6 0x10432a8c090f0a) (w 0x112c21c84d50afe 0x2322604c0130892 0x30660de89fb93f6 0x369c1034c2391ae)) (q (w 0x124c546881301e2 0x31262bf80410caa 0x1bc466980131846 0x18e435b8ab504ce) (w 0x181c26a865510ee 0x30244be8af90b92 0x239447788e90bb2 0x291c43085cc989f))) (q (q (w 0x25f46c48c4f11b2 0x15fc02086550de2 0x176460484d50026 0x173647288ef11d2) (w 0xd44430c359181d 0x125e088849701ea 0x6d40e38c01181d 0x13c427984b5092e)) (q (w 0x17343c288091042 0x19542ec84d51812 0x23a4009857f0082 0x167c664449791ca) (w 0x208c49a8d53166e 0x11242258c0f09e6 0x13c460d87068b9b 0x1732604c4b50d16)))) (q (q (q (w 0x1042bf8c0917ea 0x13ca60dc6f10caa 0x1efc3fd8be510c2 0x302460d880d0f12) (w 0x15fc02086550de2 0x1fee224844b0872 0x235c4648d091c89 0x30240e385cc90c3)) (q (w 0x19542ec86f10ff6 0x1736009857f0082 0x1aec10188b31aa5 0x15b4305871f12c6) (w 0x25f437880f1188e 0x11242258089111a 0x1aec1c9884e8407 0x15b4101871f0002))) (q (q (w 0x223443086f901e2 0x12645ce808906a6 0x4c1f886f117ea 0xe54224844b075e) (w 0x2182101c97d0872 0x15b4775839399e2 0x354c52a81110d16 0x203449a878913ca)) (q (w 0x4c37882031016 0x2292101c97d0872 0x123461189e519f2 0x17323fdc0130082) (w 0x10432a82610406 0x80e3fd80130afe 0x295434583931991 0x229c5fa89e51aa6))))))) (q (q (q (q (q (q (w 0x10e400982031012 0x225c1ac88508407 0x112410188d9148e 0x4c02088e90caa) (w 0x295430b891c8407 0x24d41038c091aa6 0x2a3440588130ada 0x15fc02086550926)) (q (w 0x172437887210026 0x24b44ae420795f2 0x25c410343939192 0x4c4668c230926) (w 0x1a1425c8c2e840f 0x1c842e4891d098e 0xb8c32a86f115f2 0xb8e2bf80410bba))) (q (q (w 0x25b42498c0114f9 0xc17188c11026 0x80c10388d9148e 0x23bc47483af092e) (w 0x239400980410bb2 0x342449683a48007 0x233446b84110df2 0x3dc4f988d90026)) (q (w 0xc1f688db088e 0x23bc083848b0afe 0x234402085d911d2 0x211a001c8e50026) (w 0x234c4534203844e 0x135462c88d713ca 0x181c1ea80130afe 0x10e47a588ed0c9e)))) (q (q (q (w 0xb8e47788e5040f 0x186410f84b504e5 0x362455a830b0d6e 0x23b2139c6070c9e) (w 0x172435a82730f02 0x25f44378af90e42 0x279445388ad10ee 0x136462c88d70d1a)) (q (w 0xa5447786f111ca 0x9ce17183d5075e 0x1264171ccd917d9 0x22cc550881312da) (w 0x112422589e50462 0x21ec11089c6892f 0x6f40668965006e 0x135432786070afe))) (q (q (w 0x15b61238006898f 0xc5428a85cd951e 0x232430bc4171682 0x125c46b8439098e) (w 0x26641cf44c78026 0x334086878711fe 0x1fc79946f9837a 0x2d04201851505aa)) (q (w 0x1be446484170b56 0x23b47a780eb033e 0x10e424b88d7098e 0x4c14a857f020e) (w 0x28611880a0898f 0x20c237cc9bd105d 0x21b466c830b0d16 0x202c2e486b711fe))))) (q (q (q (q (w 0x1bc424984c31302 0xc5420b85cc8f03 0x1e441c80068b9b 0x11dc23a80910aae) (w 0xc541b785cd0f9a 0x85454787cc8b9b 0x6b447c878108ea 0x28446b84170b9a)) (q (w 0x1be446486070c9e 0x1e060098295098e 0xd3c550897d1a2d 0x27941188e19114e) (w 0x191c36388f88ff7 0x235c140865f0b9a 0x23243c088ed0ff6 0x239426c84c70df2))) (q (q (w 0x9cc46c829511de 0x9ce00188e90026 0x1a34185821512b9 0x9d44f288ad10de) (w 0x1c940de88c90826 0xdbc50442758026 0x3a465880070d06 0x9142088c23075a)) (q (w 0x23bc474827511ae 0x9d600988db052a 0x236c13a89f311b1 0x2394009800304e6) (w 0x3122001c5d911de 0x354c59b858d1822 0x202c4be893515f2 0x110437884931012)))) (q (q (q (w 0x9d660c82738026 0x1fe43058b5707e5 0x38543f0812b0d0a 0x244c5e28c010922) (w 0x2364523818d0706 0x195400984410de2 0x9d446b412b91d2 0x4c4748441119a)) (q (w 0xc46f88d10256 0x3bd2095c8e511de 0x1bc465884930d16 0x1a13ac3890882) (w 0x9141d580e91572 0x3b7c50e8434898f 0x41c24583d5098e 0x1736001812b0026))) (q (q (w 0xcac19286350e41 0x2f1424881c711fa 0xe0c3fd86359cd2 0x4c2e688d9031a) (w 0x237c22088e90de2 0x4ac14a88ef0006 0x2be42c88e7a8257 0x354c52a8b371762)) (q (w 0x24d440488bb07ea 0x1fbc49087f10fbe 0x2adc2e6c4410de2 0x4ac46d87818712) (w 0x176400188df0882 0xe47488ef0026 0x373428a83151d3d 0x1ee46ae88ed1192)))))) (q (q (q (q (q (w 0x23942c081070b16 0x239c378811511ae 0x4c47788e90006 0x9cc46f412b91a2) (w 0x72c47788e90256 0x4c468800311ce 0x125c751412b91ca 0x357410388c911b2)) (q (w 0x23bc47481070b16 0x239400188e70b02 0x81e21c812b0026 0x239c4778e110025) (w 0x1e82103c2070006 0x3844473427387aa 0x237c22080130006 0x212a103c8ef040e))) (q (q (w 0x8d43458685018e 0x32c46638c8d1012 0x1bc41c08493170a 0x331a3dcc4470396) (w 0x3d2446f82750b82 0x1c9462587b911b2 0x4ac10388db088e 0x23a400188e70396)) (q (w 0xbea001c8ef0026 0x1d1410b82a1040a 0x33c43488159106e 0x314452a8b371a42) (w 0x24d43c487bf0226 0x3c4405880d0f9e 0x23bc0de8ad90932 0x2394009857f0082)))) (q (q (q (w 0x25bc4ae412b86a6 0x2d3c00342078826 0x9d6725841101d2 0x235c103812b1191) (w 0x4ae001843904ea 0xd4c42886491a29 0x10426c80030446 0x4c46c88e511a2)) (q (w 0x67c0f389d08c93 0x1fc0bd817d15d2 0x105c3e68daf0996 0x232432488d7062a) (w 0x2394020857f0bba 0xfbc00184490872 0x2954341848b020e 0x2e944598b370b2a))) (q (q (w 0x234409588d90026 0x2d8468a412b91de 0x85c5f382a10c9a 0x1a4434488368543) (w 0x20dc33b82fe8997 0x132c38685a302b2 0x2b6408980f10e8a 0x5661a981bd18a2)) (q (w 0xa840ac82071191 0x2be439085c90d6a 0x1f3c49a87890f7e 0x2024405880d12fa) (w 0x23bc378835316da 0x15fc26c80410006 0x124a103c8e50026 0x392c0de80c31156))))) (q (q (q (q (w 0xc10388d71c0e 0x15fc1ca83f10082 0x2952103c8e50026 0x33c49a87450996) (w 0x202c1c283870b92 0x2db45bc8f2b1422 0xc5420b8e0885ff 0x2a3423a8bd88bbb)) (q (w 0x36bc2ee81ad11f2 0x16ac17f88d7062a 0x1042bf8e1111ce 0x236452f88c90026) (w 0x122c095820707de 0x184447788e5020e 0x4ae00988d10006 0x2cdc69085230e81))) (q (q (w 0xa840ac820794aa 0x2be439085c90d6a 0x24d43c487bf172a 0x202c406897d0f9e) (w 0x1bc41a98bc91012 0x8243a241598882 0x55441b83f707ea 0x295459b85230cde)) (q (w 0x314408985c90de2 0x24d43c48af90e42 0x203407887f912fa 0x2a6c54688091016) (w 0x110402086f1037a 0x2cea104c0130afe 0x278452a86770a46 0x22b45278af90e42)))) (q (q (q (w 0x1f8448287f912fa 0x2fd46008bed16c6 0x23640c683831cd2 0x235c10488c91bee) (w 0x1bc426c857f02b2 0x4c46880410006 0x4ac46f844111ca 0x3ac531412b91de)) (q (w 0x3a40de800713aa 0x9cc1d588c90186 0x237c21c824d07aa 0x2394009857f0882) (w 0x4ac26c865b11da 0x183c1e141598006 0x2e744638209843a 0x6f43788037007a))) (q (q (w 0x3c8446342a1819a 0x1e241c2822f101a 0xa840898ad519ba 0xa862bf81bd019a) (w 0x2a92104c6f10411 0x2e741048c470a26 0x15fc2248037007a 0x82462342ff89aa)) (q (w 0x12640888357173a 0x82622488130eaa 0x22cc59b859f040d 0x35a41044207909a) (w 0x2a92104c7550afe 0x33641e1c22f043a 0x25b410481c717da 0x112415082ff040e)))))))) (q (q (q (q (q (q (q (w 0x1262104c4d50afe 0xe64482880d11fa 0xdc01e88c7070a 0x3340de84490896) (w 0x1c7407586408543 0x98443b856f0ae6 0x44c56a87850dda 0x10e40de80cd0542)) (q (w 0x3912150c4d50afe 0xa8446483151b5e 0x13bc473820911ae 0x1844477815911b2) (w 0x11242258439052a 0x4c2bf844111be 0x136432d88ed11ca 0x132a0acc0030256))) (q (q (w 0x199416042098b2e 0xeac074800704f2 0x4c083824d07aa 0x362a150c0030256) (w 0x295467885a30dda 0x23fc49a8e030732 0x33441784931016 0x3362160c6f1037a)) (q (w 0xd3c17fc74d1a3e 0x124c24881b5038e 0xb04103881312da 0x168c72a42079c22) (w 0x380c3908a5519e2 0x2024405897d126a 0x1bc40de80cd0926 0x295467e8b368583)))) (q (q (q (w 0x25f449a8af90e42 0x13be37888091016 0x23f2289cd8911f9 0x1d04338866f1392) (w 0x295459b85230b3e 0x22f449a87dd0f5a 0x71c28988b9117e 0x13bc2498491036a)) (q (w 0x236470882070582 0x184447786f10542 0x4c2bf8159052a 0x136432d88ed09aa) (w 0x4ae47280030256 0x202404b864d1a0d 0x5662bf844716da 0x56446b82531575))) (q (q (w 0x2a3447681bd1192 0x23441f680411b66 0x23642bf81070916 0x111c07b875713e6) (w 0x56600988ef11b6 0x399404b84d511d9 0x3a0431640978afe 0x25c4538a550d06)) (q (w 0x236412686651bc6 0x111c07b875713e6 0x341446440978026 0x136404b8158840f) (w 0x236c477800311ca 0x163475e40038256 0x25e52a8b370a46 0x67c6ee8c5f07a1))))) (q (q (q (q (w 0x106c503871707fe 0x139c30e412b8b6e 0x179c0788c0309d6 0x2454086851b0b32) (w 0x1fa43f3878d10ca 0x334559839f006e 0x33455941598b86 0xd4c54e88a484a7)) (q (w 0x72c39f8b948543 0x13ae11589128583 0x13be11586550f82 0x144e0de80cd1321) (w 0x3a322ccc8cb1011 0x23222cfc003082a 0x23645238cdd0b62 0x4c020857f0b3e))) (q (q (w 0x16c600188e511a2 0x235c46481bd0541 0x172602089f5085a 0x13bc66e83531b85) (w 0x3a342e488d9148e 0x16a42d888df0882 0x234402088e90afe 0x13be00188e50026)) (q (w 0x4c0e5899b1e39 0x2e422d8c00311a2 0xa9c38b87c30b2a 0x98c1d68215142e) (w 0x16c465783d11b26 0x111c6bf88db033e 0x170c02081070872 0x72c4cd88e50afe)))) (q (q (q (w 0x16c600188d10026 0x17261a98227153d 0x1b8459f847706c5 0x236c3db86b50a7a) (w 0x19ac6d984d51716 0x1954020857f11da 0x170c47488e511a2 0x39b43548e771b9a)) (q (w 0x1c042d885c911ae 0x239447486550082 0xc00981cb1336 0x16c646884ef11ce) (w 0x110477d82a11cd5 0x1c044cd85b111be 0x2394468804111d2 0x13bc47381cb0006))) (q (q (w 0x80c73642a18026 0x232473788df0836 0x23645238cdd157a 0x13bc47381cb0542) (w 0x1c0446880410caa 0x2394009857f0006 0x92c4ad420391d2 0x1a277c8c90543)) (q (w 0xf544f380e918ee 0x4f405e8c5c8b63 0xfd4088810d0596 0x1fd43fe878d149e) (w 0x2adc1a783570fe2 0x236c1c480f7158e 0x235c46481bd0b62 0x16a474689f5085a)))))) (q (q (q (q (q (w 0x167c46f84410dfa 0x2394009857f020e 0x326a2cfc0030406 0x17267338ab712ee) (w 0x38b446d844701ee 0x2322320c5c30026 0x105421688df1df6 0x167c47386410c93)) (q (w 0x2394009857f0006 0x24c4001459f8406 0x232411881588ce3 0x15fc20c841b11ae) (w 0x56409588c88e2f 0x72c2bf82e90462 0x167c46c867111ce 0x10e400981070006))) (q (q (w 0x2394474844711b6 0x4ac77888d68257 0x72c38b87010872 0x167c46c867111ce) (w 0x4c00188e511d2 0x130e11884c28257 0x39bc6d2821502b1 0x235c736836f1cee)) (q (w 0x1c0438b812b0986 0x23a4472857f0006 0x72c2cf88d90406 0x19c447385c30026) (w 0x19c447381cb1e5e 0x324c3f0412b8026 0x218a101c5c302b3 0x150c0328f11014e)))) (q (q (q (w 0x29e0e5803d06ae 0xe7c117821d118d 0x135406681cb0406 0x29e2bf85c3014e) (w 0x135405385991795 0x236c7a6865b11da 0x235c4648129019a 0x105420c841b11b2)) (q (w 0x23942bf84d90006 0x239c00981cb0256 0x190446840a78ce2 0x1264066835311b2) (w 0x100446b813902ba 0x1e7c4098439167e 0x72c2e185e310d2 0x21a44098bcb0026))) (q (q (w 0x165473b8e6f0bc6 0x72c2e180a71e4a 0xc380867111ce 0x4ac47280130afe) (w 0x4a622082c0814f 0x4a4095c93111cd 0xc00980a711be 0x86c1678be08007)) (q (w 0x18ca053c4bd0c3a 0x80e52a8d530d16 0xb062a882e713e1 0x237a261c9af1e31) (w 0x3345a344f989f2 0x2644da459995ca 0x25b43cf84991a82 0x2b9470188b31016))))) (q (q (q (q (w 0x58a2cfc0cd0b42 0x21342b746338132 0x15f42e185c88c83 0x72c2cf45c981ee) (w 0x24ba2cfc4490896 0x232446b84291a12 0x11043e688de8ce3 0x198c63c47178872)) (q (w 0x1cfc07189968e7f 0x132400340e38826 0x1a264c24312de 0xaf4074873f84f2) (w 0x19a412587578756 0xdbc3ab47b78696 0x104c0be47578cd2 0x6f446480e70b56))) (q (q (w 0x37bc24c8061035a 0x1edc24c47b986a6 0xf5450e88c9037a 0x110446f87b911a2) (w 0x204c00186f10026 0x1ede47789e51166 0x6f41ea8a1d1191 0x1edc466849311a2)) (q (w 0x279445988130026 0x15444e947b791de 0x6b40de85bd1192 0x236c223872515f2) (w 0x2794453897d0f6e 0x23bc00185830026 0x364c4968adc8e4b 0x237c2088b4f0f6f)))) (q (q (q (w 0x27c23dcc4390882 0x1a0c3db8a0906ea 0x2cdc52a85510b2a 0x534249880b126a) (w 0x41c24586711846 0x23bc00185830026 0x19c639288d70f72 0x23b43038d89014d)) (q (w 0x1374326865d17d6 0x25f43fc86f10006 0x20343df886d1012 0x14443e588311032) (w 0x2cdc2d18d5319e2 0x4c5d8880b126a 0x2fac05347b791de 0x137430386511b12))) (q (q (w 0x25f43fc86f10006 0x20343df886d1012 0x14443e588311032 0x2cdc2d18d5319e2) (w 0x4c5d8880b126a 0x1a0428a47c191de 0x1b84183831110ce 0x295434185510f6e)) (q (w 0x1c8435a880b126a 0x23245d8880912fa 0x19c446f80130852 0x1bc439288d70f72) (w 0x422188c00311de 0x29c5db80350196 0xd6430386510e8e 0x1c84188832b1816))))))) (q (q (q (q (q (q (w 0x144441b88190f96 0x33c46a985a31062 0x21b449a8789166e 0x202c40687f912fa) (w 0x23240de8bb11012 0x1bc426e80130852 0x1ee433888df0006 0x29e477872511ae)) (q (w 0x1c09f838f1689 0x2ff419783f707e6 0x20c435a88ed0a6e 0x2be41ac8b3a8623) (w 0x168c1888d890f82 0x1c8459b8cf11aa6 0x202c3fc897d126a 0x1bc40098bb11012))) (q (q (w 0x1ee433888df0006 0xe4c477872511ae 0x29e39288d7014e 0x23441ea82450ead) (w 0x1c9446b8003014e 0x24b41d340a791d2 0x1e0446f43118822 0x122c14a83ed0622)) (q (w 0x17644778013020e 0x236c223872511ae 0x25f458d86e08623 0x20242a8866906de) (w 0x6f465884930d06 0x23441228d051192 0x29c46d84470622 0x1bc4009872511ae)))) (q (q (q (w 0x29e47788e90006 0x80a188c4970ff5 0x4c5238ba51166 0x327a101c8d911d2) (w 0x8d41c3859b10b2 0xe7c1cc816302b6 0x101a1c9c96d0f3e 0x23c7a786cf05ba)) (q (w 0x17f40f98199032e 0x1b8435a871f0b7a 0x2cdc52a85950d06 0x2641c988b31182) (w 0x1c6c24588fd0126 0x6f446f86f1020e 0xc3348551019a 0xc4446b88c906de))) (q (q (w 0x202a1c9c8d10026 0xe4c24c8e0b1332 0x23240de80cd0406 0x112c22488df1d42) (w 0xc2c184390882 0x29c46c831111ae 0x80e00988e911de 0x11d46d788f90bb9)) (q (w 0xe4e2d58ea1062a 0x6b44be8c150bf9 0x237c2758abd0fc2 0x23242a885ab0726) (w 0xc2c18a47105e 0x29c46c831111ae 0x80c00988e911de 0x6341c18634874f))))) (q (q (q (q (w 0x1be4464839311be 0x160c3788203074e 0x236418888d70006 0x4c47488ef014e) (w 0x36bc7528ad08407 0x71c71a4393862a 0x124c2488bc51c72 0xe4c46f818d0b9a)) (q (w 0xe0457584d11192 0x235c10188db088e 0x23a405388d90622 0x176447780030026) (w 0x29543418b06814f 0x29c26288ef031b 0x25bc53942038006 0x160c2a889b109b6))) (q (q (w 0xe9e05380030727 0x12641cf83570785 0xf0e00981bd019a 0x2b441fbc9cb1b5d) (w 0x234433383c31192 0x22cc409896d174a 0x29c26280130406 0x22cc0c643c38006)) (q (w 0x13144778013174a 0x3b1a0c6c003014e 0x235c46884478492 0x29c26283c3031a) (w 0xcac171418d8006 0x1c842498491042a 0x25f4409896d0c52 0x80c45388b30cc6)))) (q (q (q (w 0x29c26288ef0de2 0x29e0c680130006 0x29e05383a711b1 0x25f41398b9511bd) (w 0x279408a88a711a2 0x357446486f10026 0x15e405388e711de 0x23bc6ae88c914ae)) (q (w 0x6362bc80a711ce 0x634101c7a511b5 0x63605388e70026 0x2324171c57d1ab9) (w 0x110446f8273074f 0x239c378811511a2 0x384c00988ef014e 0x239c4f288a712fa))) (q (q (w 0xe9a139c8ef014e 0x10e422088df1d42 0x23bc00980a711ce 0x63613988d7031a) (w 0x239c0c68c4b13f5 0x9cc46b88ef014e 0x9ce12283ec831b 0x29c473818d0405)) (q (w 0x854662418d8026 0x2e7401788b310b2 0x7e4049804b1bae 0x5ec0be8009028e) (w 0x36bc260807f000e 0x165418a84170e2e 0x112c22488c911be 0x38446ae8129130a)))))) (q (q (q (q (q (w 0x41c24585790b86 0x239c0e586f10006 0x236418888d7014e 0x12e00988ef031a) (w 0x167c46f8ea11191 0x29c47384390882 0x63446c831111ae 0x3844025801311de)) (q (w 0x29c47388ef11d2 0x1a0c264404b8026 0x38c46485a10e1a 0x322440589350cc6) (w 0x237c13a88d706a6 0x29c47384390882 0x12c6c288d111de 0x4c70880130006))) (q (q (w 0x38e47780a711ce 0x72c78c822300e5 0x239c46c82e31c22 0x1ce00988ef014e) (w 0x199c53889691315 0x30b43378692831b 0x1cc45988c114aa 0x165c0c688d1174a)) (q (w 0x170c70889850b3a 0x72c37880030af2 0x184400980a711ce 0x63646c88ef0096) (w 0x29c47782e311cd 0xfdc2b442038026 0x15f42e189850b2a 0x235c03988d10cce)))) (q (q (q (w 0x237c10188c91d42 0x72c37884390882 0x23bc00980a711ce 0x634001804b098a) (w 0x29c4738e1101c6 0x1412025c8ef0026 0x24c4025407389a6 0x38e09488de814f)) (q (w 0x4a647386490095 0x16540c6c57d12e5 0x126440888651dda 0x4a471688d106a6) (w 0x239c00981bd0096 0x235c16e81488253 0x10ac38c8e7701c6 0x534025812911ae))) (q (q (w 0x1512071c8e70026 0x170c2f381298a36 0x21943a9883b0afa 0x1fa41ab834f0896) (w 0x8c41cf87e3105e 0x137420c88d70407 0x2e8c46f804b0006 0x239c00981bd019a)) (q (w 0x23a405380e311b2 0xc26e820284eb 0x239c00981bd019a 0x23a405380e311b2) (w 0xd8c10a8da48407 0x2cfc21c8477105e 0x80c46b8e6d1cee 0x3345d188df04ea))))) (q (q (q (q (w 0x6f405380e311b2 0x38e02587010026 0x2af2101c6ed0c3d 0x106c46c88df0462) (w 0x4c0e5804b085a 0x23244748eed11ce 0x12c38080e31cde 0x3c8c46b4275814e)) (q (w 0x38c4648e6f04ea 0x12c34d804b0e02 0x1e9447340038006 0xc46d8013014e) (w 0x9c41378ac08007 0x1b92009c3b70772 0x380439e404b8cd2 0xe3c1658a4e814f))) (q (q (w 0x9d6601861c81c7 0x317a171c6910e19 0xd0439643118cfe 0x16bc03d8b6e874f) (w 0x1b0447c80910a2a 0x1cbc39685d10d92 0x1cb42e88e8e8787 0x16bc49943f78e5e)) (q (w 0x355c46b441b91f2 0x112607b896a8883 0x27b2225ce031015 0x32621bac54f06ea) (w 0x2e0223ac1b5038e 0x132610b849784ce 0x134635385b90e21 0x9ce1d682730751)))) (q (q (q (w 0x1b9a28dc06512bd 0xf441f782b3055e 0xacc1f742af8796 0x1892159c3cb07a2) (w 0x1c422a7c9ef0d5a 0x16b62d6859f8d62 0x16be04e835312bd 0x14542dcc69911ad)) (q (w 0x17f61228e328b9b 0xf2231ac93b0e0d 0x1e2c278464988f2 0x19be39489008ccf) (w 0x27f2283c0550a0d 0x1452268c71109a2 0x3aec44d46718a72 0x1c2a34dc6830d1a))) (q (q (w 0x1452356c1630a4a 0x2c341fb46f99876 0x2c34366872c8e2f 0x155442947198122) (w 0x112e22584928e3f 0x35ca20dc41b0a29 0x28c2392c0911462 0x1cac39786c90836)) (q (w 0x9ac623441b980a 0x402154cbe70552 0x1ad45b34753820e 0x124123802e8eaf) (w 0x1e063c381108093 0x16ba3c5c0f71321 0xacc1ba47a5869e 0x1ede11a8d3a8567))))))))) (q (q (q (q (q (q (q (q (w 0x2daa224c4491221 0x1ad46cb47b9948a 0x2b1424947c18b7a 0x1fee48b830a8f9b) (w 0x23a4346823112a6 0x197c33288e511da 0x3aac44d483b8cd2 0xfdc360837b108f)) (q (w 0xc2c472484f8e5a 0xfdc3628aff11da 0x123a428c2630e5a 0x20241f9861b05d6) (w 0x1fbc49087df10da 0x23a4303868d0772 0x193432f866511da 0xbae37b83890876))) (q (q (w 0x1b146958b0917ed 0x19bc518485391da 0x20ec20dc41b109e 0x239c15088d90702) (w 0xeec21c88508cdf 0x1f9c49089150772 0x1a3411889530fc2 0x19bc47448518702)) (q (w 0xa8446c80f710a2 0x8bc66a466f91ce 0x19bc46b48519586 0x41c15083e911de) (w 0x19be46d88d10916 0x1f7c49a8809129d 0x2adc37b87ef1242 0x19bc46f83890876)))) (q (q (q (w 0x19be46d88ef11ae 0x2146561821d10a1 0x1a34430c2310615 0xa8615088d090c7) (w 0x10ec1c481cb0f99 0x2142150c2a111be 0x110c1ab87d7127e 0x16744c347cd888a)) (q (w 0x33bc37a84cb1212 0x8bc063873d0e8a 0x2b0c4888d21043a 0x322440588ff126a) (w 0x23fc42848678396 0xee424980f31016 0xd5c1a78d230f9a 0xa8446c838110ce))) (q (q (w 0x72c46b88db11de 0x31c05342a18cde 0x2146418866f8732 0x16742cb86eb0de6) (w 0x261c421800f11fe 0x1674428487b9016 0x3484383870d0dd6 0x8c456148518dea)) (q (w 0x13462db84d0911b 0xf5450e42a18542 0x239c332841a912f 0x240439489328837) (w 0x1c5c33283c303ce 0x225c245841b0866 0x31c73f43c391ce 0x24f44898767019e))))) (q (q (q (q (w 0x1fe4409896d181a 0x229c4598357069e 0xe0c37b87071086 0x179c27180448837) (w 0x1d5443285750222 0x229c45988b104c2 0x214438340458afa 0x1cd42e28759008a)) (q (w 0x31c10e8c4719aa 0x1161cc8397019e 0x124c6598f1308c1 0x22cc1308813043b) (w 0x72c3758707114e 0x203410e43998afa 0x1143f0890504c2 0x72c1ab834f0732))) (q (q (w 0x21ec64440458afa 0x1162be81cb008a 0x1bac41885971309 0x8760e5839719b2) (w 0x15d408884e30a89 0x118440a818f107a 0x179c2f184930b2e 0x9843c68865101a)) (q (w 0x8743f087e9120a 0xd5c1a782f519c2 0x1a44344857d0396 0xe6642c866e843b) (w 0x10ce41886f519dd 0x202c47f89350732 0x1a4410e8c89001e 0xfc42be80450d12)))) (q (q (q (w 0x23640e583af0e36 0x138e46888ef112e 0x1fe44068c0d131d 0x26143f089050b2e) (w 0xd3c17a8ce11226 0x1a241c186f706ae 0xe6467742f58d22 0x3c40588ff126a)) (q (w 0x1a242be82f51912 0x138c46f86f70836 0x225c46c83c30396 0xa8446888d711de) (w 0x85471788b2801f 0x237c3328de313c2 0x16d4473851509c6 0x225c46c85950b56))) (q (q (w 0x235c00788d111de 0x2fc4435400f8542 0xc2c26a80eb0787 0x2e42bc88e50562) (w 0x155c03d8c531436 0x1c5c37c88ed11f2 0xd2c39686c50d92 0x2fb203dc47911ce)) (q (w 0x126424882fd065a 0x336445988130faa 0xac6118868d1a02 0xbf424c84750921) (w 0x1f9c48287d3101a 0xebc38d807b0562 0x225c46c82310d1a 0x1ee47783f111ae)))))) (q (q (q (q (q (w 0x237c37b8a511225 0x2364118868d00f6 0x1ee46b88ef112e 0x1ec022c41b0089) (w 0x23a434683af0e36 0x23bc44b88d9001e 0x134415088d111ae 0x72c17a821c801f)) (q (w 0x876755824280f7 0xd2c15f8c630525 0x2024088848f0062 0x15fc26a8e650f0a) (w 0x239446d80f70c5e 0x378c427821d0872 0x29bc476824d0cca 0xa86473821d8726))) (q (q (w 0xac62c08d8511c9 0x2f2c1588a530bc5 0x22cc458881310ca 0x6f415085a10e1a) (w 0x1a0c33286268543 0x2324477824d0542 0xee421c884e8543 0x24841c088e701ee)) (q (w 0x199406689110fc2 0x219c3e68bca8563 0x3344888905101a 0x236c15088d90562) (w 0x235c00788c911de 0x2e3c37a85ce8543 0x215c39e80c51b32 0x32d2158c76b0e9a)))) (q (q (q (w 0xec413782b1007a 0x11142bf84d51a22 0x3dc38d81bd0886 0x1cb43e0872e8563) (w 0x1bcc0aa870a85eb 0x365c42686bd032a 0x14ea0cac4d50aea 0x145436889330152)) (q (w 0x155c602872b1d92 0x5fc0ca85bd0e4a 0x12cc39c88870ece 0x44430c80c5007a) (w 0x1e1443588a7021a 0x1c6c34681bd1cca 0x7415888e701ee 0x9bc13884d50c0e))) (q (q (w 0x23942bf864d1a22 0x197c33488df11da 0x65607b81bd05d6 0x123c18580311661) (w 0x1e14404886b0222 0x98c26a857f1cca 0x74158864f1a22 0x3dc34681bd0c9e)) (q (w 0xae415a42b18c0e 0x26a42818567163a 0x15442c184db0582 0x41c31782b111ca) (w 0x23240ca88e70916 0x236c473819510a6 0x2b0408841959192 0x1864158c21f09ce))))) (q (q (q (q (w 0x193c185801d1152 0x261c1a783570b02 0x21bc4598755037a 0x1a342d0870d115a) (w 0x32c2d742b58c0e 0x3dc2be8c730222 0xd3c6348755056a 0x22cc40981bd130e)) (q (w 0x232434685a10e1a 0x23bc15088e9032a 0xad646d800f11ae 0xae62de857d1981) (w 0xad447686c50e66 0x204c4328bcb0872 0x168438688b31162 0x1a3400788c9032a))) (q (q (w 0x23bc15088e911ae 0x15fc034851a832b 0x98c161834b0606 0xeec22184450062) (w 0x3dc4148109021a 0x1f9c490878d0fa6 0x8c441d87e10fd2 0xfa40668381111a)) (q (w 0x23a4346819511b2 0x232447781bd0542 0x122c08388d711b6 0x365473b4195801e) (w 0x285c3a6871102fe 0x31cc06580c50e7a 0x16042ec8e650f0a 0x3704688826f04e2)))) (q (q (q (w 0x23b447280f709aa 0x236c326865f0cd2 0x1b0405b417f9192 0x16cc73b8a1714d6) (w 0x4f43b940b7892a 0x32c2d782a18b8a 0x1fd43c68c730222 0x10ec1c4834f0772)) (q (w 0x15f407b81bd1c62 0x105446f80b709ba 0x4ac2ec88db02fe 0x2e0a05bce8d1192) (w 0x1384009810d076a 0x248443b878d007a 0x1fa400e8ad513be 0x8c430385810fc2))) (q (q (w 0x23a447688e5111a 0x1934332865f0cd2 0x5fe0668381037a 0x23a410a89f711c9) (w 0x23b4446839f18ea 0x10e43c389e911fe 0x3dc2be878b18e6 0x2dc46c80cd02fe)) (q (w 0x23240de88db0256 0x5fe71888de816f 0x235a15ac0cd18e5 0x23440ca800f016e) (w 0x278449f893c816f 0x1cb40cf8d7c832b 0x31dc21a8479144e 0x23a2175ce2d07aa))))))) (q (q (q (q (q (q (w 0x30ec6f888df1bc2 0x136a1c9c5951d92 0x211a173c2e71dc6 0x155c1bd86651be2) (w 0x138427286208763 0x9842bf8ab30ade 0xe7c3f389150fc2 0x106c17388e48837)) (q (w 0x16f41d888e90462 0x155c34d83930bf6 0x2324066871706f6 0x380c03d898285cf) (w 0x6f42be85a1008a 0xa0475a4045819a 0x8c43fd839e80f7 0x3a045e0439391d2))) (q (q (w 0x1a6c1d883928837 0x1ec476871706f6 0xb9c2c188e509b2 0x239c46480cd037a) (w 0x41c17588d9008a 0x2dc1d7871b0916 0x3c46488d711a2 0x364c4f3404591de)) (q (w 0xb9e08385b080f7 0x1b04175ce770929 0xb9c746890d0e5a 0x2dc00788d1008a) (w 0x1161228206801f 0x1b24149876f0ab1 0x1abc12186e7098a 0x1a94332862d0dbe)))) (q (q (q (w 0x2de1b782451296 0x10ec57389371795 0x90e740862a840f 0x112173c0cd1221) (w 0x2de05b821d037a 0x23b4303864f05e9 0x38c210ec43915e2 0x1cf446f87d906b6)) (q (w 0x32c062803d15ba 0x1e1408681110186 0x1354138826f1cca 0x193432f88ed1a22) (w 0x6f412280f705d2 0x15fc00788d1008a 0x98c6dc811086b7 0x193c7328d110f0a))) (q (q (w 0xe4e2bf80f709aa 0xd6c1c98af111d9 0x91446d88e509b2 0x23441b78045037a) (w 0x136c160435b801e 0x160c5938b2b1d92 0x122c083835b0aa2 0x23441b78045029a)) (q (w 0x18478742c1801e 0x364c0868b030f0e 0x237c2088add0186 0x239c2be85a1040e) (w 0x3dc02281bd0582 0x23a4122836f11b6 0x23bc00788d1016e 0x281448f8cbe808b))))) (q (q (q (q (w 0x2de12486a50cca 0x197c476860705e9 0x87621c821d0c9a 0x197c47682631a21) (w 0x91616282bb0c9a 0xfd40a185910ae1 0x16ac2ee88df0dee 0x72c47385131192)) (q (w 0xc408881ad036a 0x88439e8793048a 0x1e343ee8397042a 0x33c06388ff0fbe) (w 0x222c3f787f50186 0x2dc474821d090e 0x41c47284d90afe 0x2de1c0836f01ee))) (q (q (w 0x15442c185ab0f71 0x72c68e421d8cd2 0x334464821d11ce 0x1fd447f878d1222) (w 0x98c01883bb0fde 0xe0407b82bd058a 0x15f4407421d8cd2 0x16f457f83f711ce)) (q (w 0x110c2228dd304c6 0x248455b83bb0872 0x85456187e111fe 0x3dc05b84dd043a) (w 0xe04468800f06de 0x41c02288d907d2 0x11646d88ef0916 0x33421d80f71115)))) (q (q (q (w 0x10ac20c88d911be 0x11474188c9136e 0x131a022c00f11b6 0x185a05bc10707aa) (w 0x15f4473421d88f2 0x24c04e871715aa 0x3c174874911fa 0x91621f843d0706)) (q (w 0x23e42e880791751 0x1b2439787170b56 0x1fc0ba42c18e5a 0xbd60d1819d0a2a) (w 0x20240a187f907f1 0x322442187950ce6 0x24c47e876b131e 0x165c2ce82f50122))) (q (q (w 0x239c2be89850b2a 0x91406180c70582 0x1cbc36086c90b7a 0xe0c37b82e90e5a) (w 0x10f421c80b711b2 0x232410e88df087e 0xb0600788d1008a 0x174428a81010565)) (q (w 0x1cb439787170d82 0x163c06782368567 0x1c1c1008673017a 0xfd449e891313c2) (w 0x1fe447f893507e6 0x1bdc24988091016 0x2cb428a42378706 0x155c4998b270e52)))))) (q (q (q (q (q (w 0xdbc159871703ce 0xb0411b42b38b56 0x237c15988e70396 0x122c08388c9043a) (w 0x11405b88d905d2 0xaba10ec00f11a2 0x1be42ab86ab0ea6 0x122c08387170ba2)) (q (w 0x3302157c72f016e 0x16842be8e0310be 0x16f446f82af11ce 0x6f4066872f048a) (w 0x11405b88d9043a 0x23bc21c800f11a2 0x11e415788e6848b 0x8dc22588df0b42))) (q (q (w 0x8740de80cd05d2 0x234402280b711b2 0x2de4778245001e 0x8762d68e93120d) (w 0x2dc73b859f0a29 0x18418d4237801e 0xe7c0b1834b042a 0x204c4b6879f0932)) (q (w 0x1c442ca85e310d2 0x15f411b869f0cfe 0x10e4396872f0b7a 0x3a0c46480cd037a) (w 0x27ac46c821d11ce 0x3c4688045016e 0x202c47f893c846f 0x87447382371286)))) (q (q (q (w 0x232420c80cd11be 0x27ac74189b711b2 0x23440078045016e 0x1164b58910801f) (w 0x11e451384171d11 0x8766ab8562816f 0x21f211bc6a30dcd 0xd3c2484245874e)) (q (w 0x8bc66c42af8886 0x11145f442b38732 0xbd66f486bc8583 0xaaa1adc1851d15) (w 0xf4c1e443938456 0x6460c888288733 0x187a1d3c20d0791 0x3924374880b10da))) (q (q (w 0xec6113868d022a 0x4ca1f4c43b1109 0x1a3454143f79b7e 0x112e3328ed48833) (w 0x2e4a23ac279119d 0x348467744c78caa 0x13862e18b6489b7 0x114c1f9832f0e41)) (q (w 0x139604e8e3e89c7 0x1452273c00f1189 0x80c1cb45138982 0x22cc456896d10de) (w 0x1262101c68d13ca 0xd8418e451b838a 0xe0c4a9436185ba 0x107c073817c8a8b))))) (q (q (q (q (w 0x9b459083968ac7 0x1a4a2c8c2230702 0x1c1c384852317fe 0x15d62e185748b3f) (w 0x1722d6c5550dc9 0x31ac38545af9e76 0x177637b83890b63 0x254a30bc1bf024d)) (q (w 0x27641ce465f927e 0x19446cf8b9a8cdf 0xc1c203469b8c0e 0x183c48d43078802) (w 0x29ec22c845701f2 0x1d3c54383bb0c7a 0x1f843f3892110ee 0x194c1368381072e))) (q (q (w 0x183417a46a589aa 0x1b463298f268d5f 0x194c55a8aed054d 0x1c5e3628d9c8df3) (w 0x1a02392c6f712c5 0x9ac31f4733867e 0x1d2657983cc8e6b 0x38545de86ed1591)) (q (w 0xc0c29086208ea7 0x3dc5bd47598d1e 0x1dce11587528edf 0x1c8405d81ff16e5) (w 0x11445218e05149e 0x2dc20ffc4e3002e 0x1c8433b8201017a 0x138c00b8a4f07ea)))) (q (q (q (w 0x8c40ac839c8403 0x2ad4493830a82b3 0x384c65c88b88f27 0x1f0634689dc8f73) (w 0x35bc70947cd898e 0x1fee0f584b08fb3 0x28fa00fc01f1ac5 0xfd4527813d027e)) (q (w 0x2e24393480f8dfa 0x12a40f589d69077 0x1f0458f483d8962 0x85c11289088f83) (w 0x89651c877c842f 0x1b7a423c0c71e61 0x2a2a427c65d0d7e 0x207a428c86d126a))) (q (q (w 0x207e2b8856f01e2 0x1062429c7b719b1 0x106649a886d044e 0x82638482090e0d) (w 0x1c8242bc07d1555 0x25e3788af9012e 0x12c4255846d1389 0x21ee09e83f490cf)) (q (w 0x432442c3690951 0x3a3244bc0f3035e 0xd4c4c3489b8842 0x2d8c3a648ab8d1a) (w 0x10412948bd91fa 0xacc26d48bf8b02 0x136e1c183f88567 0x1c7a463c04d1b0d)))))))) (q (q (q (q (q (w 0x23433486e51ae2 0x335c1cf48cb8aaa 0x233e1f2883c919b 0x7844aa89d71865) (w 0x23e61be89d691a7 0x2212480c4ab0962 0x24040f28d3313ae 0xdc44eb4885881a)) (q (w 0x20c21b8c4b10956 0x161c66649078f6e 0x3b6408f89cc9237 0x10f43ed89e0823f) (w 0x26c279443d887e 0x80637e82008fb7 0x2252101c2310405 0x3fc3d4491d8c26))) (q (q (w 0x145434b87108f53 0x27e0e4809e923f 0x442493c04116b9 0xdac1f5415782ae) (w 0x1b9a497c4ad0956 0x23b2498c3790cca 0x23dc47646578cae 0xa3e317828e91ef)) (q (w 0x23b2367c62f0d9d 0x190c47646c58d8a 0x191632288ec8c87 0x23b2323c64711d9) (w 0x18bc149464b8c96 0xa36317828c8527 0x23b2499c62f12a1 0x1964476465d8cba)))) (q (q (q (w 0x19ae317866a8cb3 0x23b2330c66111d9 0x1afc47642818502 0x1b2e36588ec8d7f) (w 0x23b2366c6cd11d9 0xa1c47646c78d8e 0x9ee13d88ec850f 0x23b213fc27f11d9)) (q (w 0xa1447642898512 0x24de53988ec850b 0x23b249dcb2b11d9 0x226447648a19142) (w 0x252e5fd88ec9133 0x23b24a7cbfd11d9 0x34b44764951989a 0x257e69588ec92b7))) (q (q (w 0x23b24b2cd3911d9 0x2984476496993d2 0x20b641688ec92d7 0x23b24b8cd6711d9) (w 0x373447649739b9e 0x260669888ec92ef 0x23b24c1c62f1b8d 0x3a444764117822e)) (q (w 0x264675b88ec9317 0x23b24ccceaf11d9 0x3a6c476499b9dba 0x26be59c88ec9353) (w 0x23b24d8cd2511d9 0x299c47649b7954e 0x271e74e88ec937b 0x3ca24e4cd5111d9))))) (q (q (q (q (w 0x196c47649cb8c5e 0xa4631782908cb7 0x23b24e8c62f172d 0x2efc47649d394d2) (w 0x1c6638c88ec93ab 0x23b24eecd4b11d9 0x1c5c47649e9995a 0x213e42788ec8e2f)) (q (w 0xaca317c62f1195 0x155428342b38de2 0x133470645078cd2 0xb5418280909197) (w 0x2a4c5a5832111f6 0x14d403e814702ce 0xa2a182c4170a56 0xf844bf48ed866e))) (q (q (w 0x185e2e1861692ff 0x27ae16c83150291 0x2a4a4f6c3771615 0x27be1b8883d03b2) (w 0x38fc194809d0085 0xeec597818f14fe 0x29d2021c26d0702 0xca625583370332)) (q (w 0x1bf422986b91075 0x20ee1ed8bb888a7 0x3b9a4f8c3db16d1 0x2c5425749f388de) (w 0x26dc0288b1493eb 0x12a42358ed893ef 0x275c20049fb9076 0x10fc0d8849293fb)))) (w 0x363 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1040449),(7,140192094945305),(9,767553956484434837747664027652),(14,257522057164194992526507319301),(15,534850550051423522048869318800),(17,1026932878649893001),(18,300845505733192607123278528083850012336273),(20,125357748953229),(33,3457018417376734261557510067379293882989871108),(34,26598397412078324008796180),(35,62870636594534725597626501),(36,59243748495756043683463301),(37,1071971074013790377),(51,4686036000204541804589),(57,7969930299079092404295),(61,101167217844386),(68,222654191878160),(74,2804112281281264459785),(75,115466435870718984442069041),(79,871594416043372474616028250129),(80,38388006927212796845662253),(83,14648101932350692278276),(91,77075920911479125621055640),(96,15975105562108967944211),(106,1918614521447696187396),(110,6936804533563640979589),(111,990910678767444101),(113,11585127269531094720547),(126,1387164214124453908),(138,309521885785522502704942096409),(139,7010586996361904955494),(142,15571132617),(143,8006756223334684565657),(144,101167217844377),(145,16322195845417702990692356),(146,92369782481033),(147,38388006895683750492110877),(148,7140240105511707274676081808113680),(149,2072672),(164,103366643761308),(171,693274532771876569179268227080),(172,250092300939349997402439655444),(181,15385147560757058314260),(191,6862481559635523510297),(195,1031445275443667077),(198,12987079838376688615449),(200,11437409201753074081823),(202,563000534916046868),(207,10403119255),(216,1441187618846138397),(224,7010591510958125113494),(231,29015916919841163728584720),(232,29016581061176261829951504),(251,1008911880453062808),(253,4686035995256739479588),(255,520003635141889980896458654368687911641109),(256,7748657933325291755529971681239061),(257,4686036000205548462125),(259,4612122903329330618397),(260,15054254600733059719213),(261,130869835760325128897200163),(267,32039854976019254292553746),(270,125905692557461),(274,846777585821928937974285901828),(283,1044961021591658672),(289,129758077427876),(290,77076031605454366693408922),(293,12148088997),(295,15369314469),(297,26598323548540835773751304),(300,1026919682631073957),(304,3383639),(313,58035376137028564772126868),(314,7220795340956863731536012347850756),(317,92919941062758),(319,96218610196582),(320,100616656707686),(322,96218475946086),(323,100616522457190),(324,100617059360870),(326,783718705347706983),(327,819747502366670951),(328,584378729834503880285938278503),(329,819750800901554279),(331,10805772439),(336,1062181872445643925733201125398),(340,49183545469670823786534280604147580932),(343,1441187618577834029),(344,209530101438186946031186304655764526801279540344782852),(345,940927521831035333375305293849),(346,10330613560681330614297),(348,12987512199334414491673),(352,1441187618577702937),(369,1711436584052170797),(371,1387138925356883993),(373,2072810),(378,4649079464410648657936),(383,93089243672388583548985360),(386,547231461933678811951114969221),(387,855786745417277594),(389,13134568225872584187940),(391,71636086715060426458071173),(392,131403183644839),(394,102815948365981),(404,58337681405931764204232855),(409,1031445275443740825),(413,131403519107230),(416,131403183644834),(429,10330573032681254363144),(430,14905257468874591666192),(432,584378730055891841214181515404),(433,11879686302),(440,7121289991998519222432),(442,127557107556497),(457,89464348029142593159110664),(460,869299193969549478),(461,11363649242107258019859),(467,855785096552423587),(472,309515538777264968922904731673),(481,196268731711510),(487,7010591510957521100953),(500,11437445232199628939305),(507,7969822202239789465736),(524,15385147564608570368041),(525,128658431582413),(535,12148088985),(537,14611532742962956738636),(542,940872212699898594613680103440),(544,15906676780),(547,125907236135081),(548,3246874684091592286228),(549,1031438675689709737),(550,1783460091014864912),(553,38387195225430408647106607),(558,38083524784860919274651664),(560,38083487868852574695440400),(570,55617339989819574940057736),(578,15571132580),(579,1396149973036736537),(586,2072796),(587,124825391170226766234288163),(609,1391648022005620768),(611,107599010086637867270250537),(612,15237474508084322050083),(613,1837537374759501869),(616,2072733),(621,11585104749883287748634),(623,106398090135934631783505989),(624,12618144956902229336089),(625,115464000900499602628034607),(626,732891939054736123709190619153),(627,140197933621288),(629,1387164214527172649),(631,102816485285916),(636,837738256744751140),(643,905332389907341457),(648,222658218901580),(649,15705120965),(653,1441205211434975261),(659,126941195970631135958433804),(662,130857454641328),(665,7121204404911619604625),(667,4095654622005155168302),(672,1630311),(674,1387164214527172653),(679,139103792046285),(689,8117436686676826235020),(690,8560320693825260920996),(694,95119098552482),(698,12618144956902229458966),(699,31133566534280436378812438),(712,31435871586986662495100969),(713,15237560095721850101786),(716,38388006895661207014055961),(719,63145591211943497157172616468714012716),(726,1071984268153323665),(727,7379517376985113370756),(728,4612235516962132426802),(732,15906725932),(739,1720444883153936415),(740,572010483151200281),(741,14610298740170369122320),(742,15906471980),(749,108202919607636519910105135),(750,4612172461069388177463),(766,846777347407716521),(779,4686035998007867187225),(791,9371851309737919520871),(792,1788098380413870109),(793,85837127614242209835155473),(794,4612235516959917588512),(795,16980074669),(800,237500820553798),(801,130857454583910),(802,130857454321766),(803,1071984267951915110),(804,1148520721666203814),(805,130855172620390),(811,15638241382),(812,128108474212454),(813,1031433178601300070),(814,15638012006),(815,1715926986922541101),(816,128106594902118),(819,2109588498292167009418566680363016),(821,1049464070926041191),(823,257522057164172478927826354196),(824,15906717837),(826,13134581738870691110980),(828,130568490019389275818967082),(841,4021867644610805334060),(845,33249445000048515221987369),(850,38387195130836673389469732),(854,7708018837113382139980744094883860),(855,38085258958970373055692816),(863,16040943718),(866,17114718310),(867,16040452198),(869,140203773485158),(870,140203772993638),(871,1144045712696524903),(872,89464311009550906924777497),(887,36875853285287710563794979),(892,31133566426164905914957832),(893,1720444883154198590),(907,140200283398246),(908,1148518520897798246),(911,1062960024790573201),(914,1860055372157902898),(921,1071986469458403503),(922,108202919607636518030925865),(923,213862125879372),(924,216056316706820),(925,27202085455049552476389380),(926,218255339962372),(927,100616656707716),(928,3911142140323983622172),(929,128450877253388956818538501),(930,224852409729028),(931,224853215133712),(932,12618401709365224210502),(933,93394131737694472273362980),(934,217706389553168),(935,3481897),(936,3514653),(937,4612172464368526991396),(938,3547417),(939,13208945173718607781929),(940,881503981245039526144649830436),(941,1072075721021270115724938166301),(943,3219725),(945,3350797),(946,1062181872851422762905601449992),(947,215507366297616),(948,15384809751750262292499),(949,220455168622608),(950,15827531609519291531283),(951,279253417023741977),(952,15237235799160585879571),(953,4612172464368526991401),(954,124825059142337090847719446),(955,126940679326662691903455254),(956,128451984121095870547787811),(957,124825206662251983023669283),(958,1254504710997364850692),(959,3252501),(960,15348087403687419494408),(961,65288709594695617777664136),(964,3449113),(965,26598655675514100539138068),(966,3514649),(967,84628386370166254490329113),(968,3219739),(969,3984960646213118771236),(971,3350811),(972,3416349),(973,156683964022804),(974,76472675121944018016419881),(975,3547421),(976,102816686710941),(977,231455385731122),(978,21763063050494030152540164),(979,188574432247858),(980,869299193969369241),(981,2892105),(982,3481959),(983,3514697),(984,1396149973036736550),(985,55617340003333672759754888),(986,3252519),(987,1787984580960362514),(988,572025878662856733),(991,3449129),(992,37783433332437439970910249),(994,3547433),(995,3219755),(998,309521885785527021149855522857),(999,3416365),(1001,3481901),(1002,3547437),(1003,7707625163716305592310036380844048),(1004,4686036000207494692909),(1005,812120101089506725772310880273),(1006,3514711),(1007,3416379),(1009,2398315446753187594260),(1010,869299194036560032),(1013,22064925534484117701410825),(1014,314463368523481624088825462792),(1016,3449143),(1019,3547447),(1020,3383611),(1021,7121289990348714746001),(1023,3547451),(1025,1876169),(1027,4612172439626294001684),(1031,52174774854100010145721826332565962756),(1033,3547457),(1034,216061149134924),(1035,2804229396312455528452),(1036,3252549),(1038,3252551),(1039,846781817947984523284260790276),(1042,842273747243344016),(1043,846773498580123788),(1044,1396149973036736534),(1045,1860043277261799497),(1046,1148528417710653542),(1047,2398355981898612973593),(1048,217710416576588),(1049,125907840114851),(1050,55617303037778584380014728),(1051,224307486343244),(1052,62870636635070970534658181),(1053,869298094457749657),(1054,7121289991998519247001),(1057,37783433354953237272592409),(1059,169328347652115),(1061,562167574122539872643765533257642019012612),(1063,1062978718166024294),(1064,126035128867289459990429732),(1065,14648101958739508273170),(1067,8117414164280642871429),(1068,218256615301124),(1072,107598382906348209667743789),(1073,107599010095646715792498733),(1074,3514721),(1075,7121289990349184639136),(1078,3416421),(1079,3449189),(1080,3121509),(1083,3383655),(1085,94905178124557991190716445),(1086,1148520721598988442),(1089,2548021),(1090,106115422945437),(1093,279253417023684628),(1094,1387164214258737197),(1096,7121285486199130292377),(1097,563017030208028722),(1098,229256362475570),(1099,84628054247696038992486420),(1100,1148547663123529830),(1101,16980123829),(1102,12215083159),(1103,85838345315541998721253396),(1104,1148547113166618726),(1105,1396148323769245737),(1106,89464237222574612355031048),(1108,37782916796574630708518941),(1109,37782658519626953905217568),(1114,3137845),(1115,6862760800955838947350),(1118,762587084274892252172089761808),(1119,240182432473111279504160170009),(1123,70126146975193350909665413),(1125,8707800064223880511621),(1126,14648101932351095078937),(1127,7121289991997982318745),(1129,7416460415175270572185),(1130,97318120980524),(1142,819752450236145826),(1145,12986944727089064181789),(1146,1396170314471628838),(1147,6789226074625289551974),(1148,106115691405489),(1149,584365431650461100515561529484),(1150,1807988108998335512592),(1151,3416373),(1152,869298094726381728),(1153,208915598770235),(1154,3449141),(1155,32040260867456313921413138),(1156,3911115109376611991556),(1157,864796144299327633),(1158,77076068507949713904205980),(1159,1396198901773951026),(1160,169328482099220),(1161,169328750534692),(1162,3481957),(1163,2924853),(1164,386576056485746841128533113405176614617092),(1165,1031434828875374745),(1166,15385134056558467366949),(1167,16980345036),(1168,3383607),(1169,2629943),(1170,31132238197548901095252000),(1171,732891939128613175295111102489),(1172,72237302682620305099563049),(1173,7121298999747328475305),(1174,12148121765),(1175,477902286077384006811490975896),(1176,1062975420101042345),(1177,100067035111527),(1178,3416445),(1179,125907571605606),(1180,11843224044081382588428),(1181,1148532267679088742),(1182,169328750534676),(1183,3121461),(1184,37783433354950488090910740),(1185,1441205211435089945),(1186,1387164214124494889),(1187,8560118005452541993105),(1188,127558718169252),(1189,1071984266945257574),(1190,197370525270066),(1191,1071967224515027046),(1192,869295343665283174),(1193,1387164214124494893),(1194,905318643394617489),(1195,1387137825644060713),(1196,10872889493),(1197,140203102093414),(1198,103366241058973),(1199,17114062950),(1200,869299193029845145),(1201,227057339220018),(1202,139103590449254),(1203,101167217803417),(1204,17114316902),(1205,129208186880102),(1206,3547445),(1207,15369412773),(1208,129205905178726),(1209,842268249416818790),(1210,3449175),(1211,129205167038566),(1212,572008833682432038),(1213,129757741818020),(1214,3383679),(1215,139101174407321),(1216,125907571679334),(1217,94019519832167),(1218,37783433305411993916342304),(1219,4612172457769041264672),(1220,16980082845),(1221,139103590490214),(1222,101167352037528),(1223,3911115109377417396240),(1224,130853226463334),(1225,14966554779),(1226,2548009),(1227,125906699329684),(1228,1148547110884655206),(1229,855785096552153190),(1230,1540287703919870025),(1231,1071984268623225001),(1232,101716973527080),(1233,990910678432129177),(1234,129757943210185),(1235,101716168220724),(1236,1148547661311844454),(1237,1031430429889437869),(1238,127558718398628),(1239,140203504681062),(1240,1071986465297473638),(1241,16040960221),(1242,85838345315523856779345932),(1243,855785096552456294),(1244,16980123821),(1245,31435539694226968511299652),(1246,9408668240538890272870),(1247,1941548),(1248,846777897163497635),(1249,4706083584322330994628697533776004),(1250,106114751733918),(1251,828762947690102886),(1252,7121267468501817434214),(1253,57430913249740898260287591),(1254,869295345141883030),(1255,828762948092846230),(1256,76776124642979724198789223),(1257,129208187142246),(1258,1022608594833284245514829127735),(1259,106115691405456),(1260,11400556267445663858724),(1261,1387138925356941332),(1262,140203303157862),(1263,31435797993673398440861732),(1264,208915598639163),(1265,11879653534),(1266,1711437685778587693),(1267,101167217844372),(1268,140201021456486),(1269,103366643785891),(1270,62871263824369477196325004),(1271,7121289991998519222425),(1272,9408708772937080242329),(1273,1148524020133863577),(1274,7121271975400449507472),(1275,58337460022476633604694118),(1276,846776247359135892),(1277,7121289990349184696473),(1278,869298094726135952),(1279,139102986444973),(1280,15200513451097743081492),(1281,103366643687583),(1285,855784545856987280),(1286,869297544769233046),(1287,8560118009301034098824),(1289,140200686117008),(1290,3137917),(1291,2072813),(1292,12986944727088527310875),(1295,1031445275444060308),(1296,6085460710890110692861538700902412),(1297,1711436584656273453),(1298,1148521271623278762),(1299,1148520721666203798),(1300,7969822190145161535621),(1301,16980074653),(1302,1720444884831969342),(1303,6789181034780523896968),(1305,846779546565206189),(1306,11585104753182225391642),(1307,767541564736506847820750389252),(1308,1540279455770124307),(1309,70124745022643749386526856),(1310,309517956961089724291509600300),(1312,208915598639155),(1313,1396185707433091094),(1315,125356405497893),(1316,196266382737444),(1317,4538367472023697268772),(1318,16980484284),(1319,11585127269531094761514),(1322,208915733127276),(1324,12953460894),(1325,1044945627757355141),(1326,129208187396292),(1330,229259247788082),(1334,16980418780),(1336,127558718136453),(1339,122607426191521),(1340,869299193029795985),(1341,89464311009554755215458312),(1343,89464311135655545251635236),(1344,208915598770275),(1346,4612172442925231693872),(1347,11437445230550093021225),(1348,1387141124380270633),(1352,455615133428830169469295992983),(1353,106114751766686),(1354,274854729019115365489080344615),(1355,2924841),(1356,11585325460900249296946),(1357,1441187619047448601),(1361,125907840041101),(1364,14966800539),(1366,869295894964731967),(1367,777484077004163123608587558962),(1368,106115490029721),(1369,26598323548540835505274888),(1370,1612345298226061350),(1371,1396149973036711961),(1372,828762948092846232),(1375,11363649243207575085076),(1377,169328482099236),(1379,2398342472200047820825),(1381,37782916828106975730884644),(1382,855785096552505513),(1383,812120101421584147896101838865),(1385,1396146124611698710),(1386,26598323611591230288461832),(1387,32644797613767974040444964),(1389,1765446791144415257),(1390,842272647731773588),(1391,1067482319874031792),(1392,2398355982999265525792),(1393,7121289988698977632404),(1394,1711437685778554909),(1395,1711436584387567645),(1398,2941225),(1399,16980345037),(1402,70125113957525223174881433),(1403,10330573028282805157896),(1405,1540284404982284358),(1406,1387141124380196884),(1407,905324691513983121),(1408,842268249215500451),(1409,56826413396899792099238028),(1410,1148548761762881719),(1413,62870636635070971071570060),(1414,140200551833744),(1415,1387138925357015081),(1416,37782916828106975730901028),(1417,11437841569857289994281),(1418,106115691372688),(1419,13422567513),(1420,7121289990347640987785),(1422,127558181585072),(1423,13134644787066249257001),(1425,7121289985950198530201),(1426,1071985917890527405),(1427,1148547111555825837),(1428,869299194305052705),(1430,130855642439825),(1431,11437445230550093045801),(1433,7416460407477615337608),(1434,1396207697866973234),(1435,208915733127260),(1438,17114685630),(1439,1058450378654703789),(1440,1058450378587480221),(1441,65289410679062857581273236),(1444,4612235508163019046932),(1446,1058441031329284259),(1447,855787295844180131),(1448,107605761626497342771732516),(1449,2580789),(1450,37782658384515667086123034),(1452,14056968457410037825562),(1453,8671001142324062691491),(1455,4612140932570844381229),(1459,13208364209366676987945),(1460,9408708773487305949344),(1462,1441187619047579689),(1464,32038231518424479794610180),(1465,33549388792942766262992900),(1466,846777897163530403),(1467,36876037982423024912449577),(1468,2398355981899552628777),(1470,90673421170501635002310673),(1471,89464347758918368374235141),(1472,124825391170226766032961571),(1475,3763460089245669244944),(1477,4685968447862754517065),(1478,1720444883153961019),(1479,3468384220218468253716),(1481,107599010100150317097525289),(1484,2109620692289638907222691686940680),(1485,13134568225872584024105),(1487,2398315445104255696916),(1488,2941237),(1491,693303852728149318016837033992),(1493,147891428212812),(1494,408356786708674301568382375699105685045252),(1495,17114316911),(1497,2398315447853504561184),(1498,109953914445833),(1501,792313665255936879660489957421),(1505,1441187618846269481),(1506,1441187618846138393),(1507,869298094457921684),(1509,1441205211435089949),(1510,84628054292737532555853841),(1511,173181269458994),(1512,869295345544568996),(1513,13134568226422339739683),(1514,1765480877145907216),(1515,17114710079),(1517,84628054184644544429195281),(1518,89464347776934416151093256),(1519,257522660594051107315461201958),(1521,1396148323769114649),(1526,1783461189653897241),(1527,869298094457921696),(1528,227055057289238),(1529,94905178124557991190716439),(1530,1441187617638129681),(1532,1540300898462081097),(1537,3726688208735562776580),(1538,17114685662),(1539,13134568228071808999492),(1542,96725650673923516201844767),(1543,3542139695506580029456),(1545,1765472083938951214),(1547,13134563722822712401961),(1550,572010482949873689),(1551,85837127659277656353087508),(1552,227064117133382),(1554,52174673558427725714604732584797896727),(1555,869295895300382880),(1556,169882935853115),(1557,209460522270756),(1558,1720444884832075873),(1560,37783433336941040000933929),(1561,869299193298288797),(1562,31132533327438582426968072),(1563,2892057),(1564,89464348038150891925479432),(1566,842272647731773593),(1567,13221798050),(1568,170980367073302),(1569,32644797613773472068378665),(1570,216057726263300),(1571,1697253590914048327684),(1578,272378244514438206082985115689),(1579,732916120596624135659098284068),(1583,128654404575399),(1584,8707854107422362206348),(1585,17114194087),(1586,176480005865580),(1587,1441205211435089951),(1588,1441205211435032607),(1590,9887797121270665052173),(1591,15369347237),(1593,10330613560679719968788),(1595,824258248953847960),(1596,1044961021121700003),(1597,386607625975242043053318344109611473346572),(1598,3800484176835083935785),(1599,1860043276859023382),(1600,1860043275852242969),(1602,7121289990348245041297),(1603,1139516820879122589),(1604,1441205211434975257),(1605,1387164214258737193),(1607,13208364209916567371849),(1608,106389051217826614904102941),(1611,77076105410446709979668638),(1614,1720444884026638427),(1616,107598382910851810973032521),(1618,1441205211434917905),(1619,14647169698224553762867),(1621,7121271975400248189085),(1627,180875568922646),(1629,309521886043776935682948923472),(1630,176479871082532),(1632,106390084249006641569308697),(1633,7416419875631530279070),(1639,114859316620744658996461597),(1640,855785096552390815),(1641,4612235514213554298921),(1642,762587084164157736837386993668),(1644,1788098380413829145),(1646,26598766346961997491544072),(1647,1540287703315718166),(1649,3579091739248066953286),(1650,563003285842886726),(1651,16980025517),(1652,792313665255936879660489957424),(1653,520009946601979083047069390682692925489240),(1656,208915598630941),(1657,208915598680155),(1658,1724935288642060361),(1659,1711436585126076507),(1664,14020912673430744506413),(1665,14500536988059312504836),(1670,16624611794784794387357705),(1671,109958210052137),(1672,3837386678229071609881),(1673,16624242828372074685399044),(1677,869299194036617249),(1680,208915598762029),(1687,16980467900),(1689,106114550341789),(1690,8560158544446459527332),(1691,107598382910851808959569961),(1694,107605761608481292780216356),(1695,1842025578270933025),(1697,30829600855720030204313616),(1698,980554900165229994935591510048),(1700,7969822189595405746312),(1702,106398090135933532204769349),(1705,208915598762085),(1706,8670816488142069334179),(1708,84628386370159656816549908),(1709,97318457319579),(1711,8560118009301302583462),(1714,15839568073),(1718,7416419880579332604062),(1722,17114341551),(1723,7121289991998519304368),(1724,1950091077801508884),(1725,106115154485405),(1728,102815277228076),(1729,1720444883153936439),(1734,70124486732196270763475077),(1735,8560118007651766509701),(1736,8560118009301034123397),(1737,12148031637),(1739,272378244514564324465945534489),(1741,302088503041446059126781526041),(1742,140203705983159),(1744,1139531665762648237),(1745,101167352037535),(1747,32040260867454665727688722),(1748,14611532742964030513249),(1750,106389051208817216156344337),(1751,10872922261),(1752,842274297670394025),(1753,463910897484898329),(1754,107598235323386771469148165),(1755,65288783480757152201777297),(1757,11437553339481406758953),(1758,900812295256481924),(1764,495233748711197223085636001940),(1765,1067482317055287450),(1768,32947139699608022897991717),(1772,1711436585126076493),(1773,1711436584656314445),(1774,1067482317055295675),(1775,8781713130314444120229),(1776,37782658519623655907237908),(1777,129208187396260),(1778,130857722839145),(1779,1058452027922145455),(1781,84628386437713650757320721),(1782,1720444884831944751),(1783,37783433323401100503883788),(1785,89464237222583958203867144),(1786,940872213290234954960546979844),(1788,30829600855720030204215300),(1789,154484940767252),(1790,4381495701185263034733794614706308),(1791,15369543787),(1793,1878069770264682516),(1794,1396185707433091110),(1801,1720444885033295934),(1803,16019927483509051410784274),(1806,1607840595865649197),(1807,3984960646211776692265),(1808,2580791),(1809,3984960646212179370025),(1810,1396146123604959251),(1811,14647169680630220079122),(1812,90673421260580225223573545),(1813,4612172460517820334109),(1815,238048227270692),(1816,2398342472200047796249),(1819,1720480069539831905),(1821,11437229051169768382483),(1822,1860056473481789490),(1823,89464348029142592689324040),(1824,1860056471669530677),(1825,139104060186811),(1827,10404368998033204142101),(1828,11806353092075116109849),(1830,89464348038147043567673352),(1831,846777347407552660),(1832,1387137825308483604),(1833,824258248618221716),(1836,100067035119783),(1837,15637749862),(1838,10604470301),(1839,58337681405931214381228185),(1840,1842001386934575125),(1841,869299193969451174),(1842,1860035029313708057),(1843,1400689309610868758),(1847,14832074780),(1848,104465953898550),(1849,8560262142083443769477),(1850,8560230603689764896913),(1851,16980459741),(1852,139100906020908),(1856,15705350341),(1859,819750800968704165),(1862,2072764),(1866,1139541563179376841),(1867,990910678767476869),(1875,1044956623075287185),(1878,139103926198429),(1880,16980082716),(1881,120960776175637),(1884,6789226070776797757576),(1887,65289410679056260041703569),(1888,905319193217540233),(1890,1148518521636069520),(1891,125907236135076),(1893,1071986469257224337),(1895,89070979195029),(1896,201762665545732),(1897,99516675170332),(1899,1941733),(1900,106114550341785),(1901,129757741424773),(1904,130857589080240),(1906,99139628415845147576156228),(1908,8560226109437932511365),(1909,945824577910286286126261682252),(1910,16980345020),(1913,12482699315),(1918,495233748711255771530059260052),(1919,12148056104),(1920,92366024007753),(1921,14056905430107817541668),(1924,89466672332403930195853320),(1925,99516675203221),(1926,900812295524974729),(1930,562166742929010381615983158689588224147472),(1931,66497856833788126115897497),(1932,1441187617906696224),(1942,104466222637083),(1949,12215050385),(1950,886458763716739087169086742566),(1951,842272647731642501),(1952,846789374177078974685460480016),(1954,534852968530387177594783252633),(1955,842272647731814548),(1960,309521885859327508243240263716),(1961,125906430894228)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2472573 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b640f5846b1415 0x14458a8a0a88d7 0x203e071880e940b 0xde434b86bf0dbd) (w 0x29347214a079cb6 0x282e35f86809413 0x191a32cc6591349 0x76452c46479cb6)) (q (w 0x1ef24fdc9fb134b 0x9843a44a118832 0x7e07f801e8e93 0x112250dc3e515e9) (w 0x150448d4a1d819a 0x14bc295850c9237 0x2bfc58a89b68a57 0x289a4dbc28107b2))) (q (q (w 0x14320cfc87d033e 0x7ac4a8487d8b0e 0x28fe1f081209463 0x20b2522c4090751) (w 0x20b66ba895f14b2 0x1c92526c65d09b1 0x126c1d647258712 0x396c69a4a518756)) (q (w 0xeaa11dc23b04f6 0xf541d5427b87a6 0x295e0288ec494a7 0x278252fced10d79) (w 0x5cc2ca813916b2 0x29861c186f702fa 0x24843fc897d03fd 0x27840ca81fb114e)))) (q (q (q (w 0x24aa0ffc3830dee 0x23da495c36b083a 0x2a444e648f793ee 0x3b124fbced904fa) (w 0x11e44e54a6386da 0x3761f080dc9397 0x26a2533c0e91e7d 0x8ac1294a698a96)) (q (w 0x27be20589ee84a7 0x2752483c9070d25 0x16742f449d588a2 0x3345a445e98a7e) (w 0xde450d4a6b8b42 0x322c5d08b6694df 0x29d626c895a94e7 0x233e2078379119d))) (q (q (w 0x239a2c1c58311cd 0x16a447341e983d2 0x16162c288e68b53 0x239a2f5c5eb11cd) (w 0x78c47341e783ce 0x16ae2d588e683c7 0x239a2a4c54911cd 0x153447345a78b4e)) (q (w 0x17462e888e68a9b 0x239a2f6c5ed11cd 0x154447345ef8bde 0x154e2a988e68aa3) (w 0x239a2fac5f511cd 0x17e447345578aae 0x17de2fb88e68bf3 0x239a2f8c5f111cd))))) (q (q (q (q (w 0x17cc47345898b12 0x7be0f788e68be7 0x239a0eec1dd11cd 0x75c47341db83b6) (w 0x7c60f888e683af 0x239a0f6c1ed11cd 0x17ec47346058c0a 0x17fe2ff88e68bf7)) (q (w 0x239a300c60111cd 0x17642e946038c06 0x17562ec85d48ba7 0x15620fbc5d903ed) (w 0x17642c545598bb2 0x16ee2ec85ba8b17 0x7d20fcc5d903f1 0x161c06f41f58bb2))) (q (q (w 0x17661ec886681bf 0x33420f5c1eb13d9 0x19a453748678336 0x91623c824491cf) (w 0x23da4f6c3db13f5 0xf944fb48f787ca 0x249e329892693ef 0x1b92271c6fd09c5)) (q (w 0x24452c89fb8d8e 0x18140ce81f114df 0x16a438a4a7d8bf6 0x2a2e2a886e69507) (w 0x2a362a685a70bf5 0x18140d38a591639 0x3841f081ef0262 0x1afc28a4a8f8aa2)))) (q (q (q (w 0x2a762d386049523 0x1cc254fc5510a05 0x180a550c4730ba2 0x242552c55303e2) (w 0x11b45494aa783ba 0x2aae65584ab0962 0x2c5241dc9ed1075 0x153430249ed83e2)) (q (w 0x2af6106828c9577 0x2b0625e88191061 0x12b2562c019021d 0x572564c1f106fa) (w 0x29ba568c13f018a 0x1544537c1f103ba 0x2ba637b87c095b3 0x2bae07083e10261))) (q (q (w 0x4dc578c05312a1 0x7e045801e95e7 0x3d4a57ac5d70c05 0x83c61f4af981c2) (w 0x378c52e86950d02 0x222435d4b078d7e 0x184c1c389628d77 0x7c44eb46138f6e)) (q (w 0xdc620583710952 0x187a0fdc5a103f5 0x241448a88ad1502 0x1b92444cac30fce) (w 0x2f439d4a8193c6 0x19cc26d83f30316 0x136e00b82191ba2 0x250239dc6691515)))))) (q (q (q (q (q (w 0x26541db49418dee 0x26561368389124e 0x17e62ab85f913e9 0x142a48bc91710c5) (w 0x7c40484a8b8aa2 0xd8c3714b0983ba 0x2c8636289b09637 0x1d5e3d687570dc5)) (q (w 0x190a595c43f18cd 0x5044844b3189b2 0x1fe44074b39827e 0x2c540f885d89677) (w 0x2d1e0d185d4968b 0x12a42558a031389 0x2bb455a4b4987be 0x4a5a5c2a315db))) (q (q (w 0xdec3174b578126 0x2d664eb83fe8c5f 0x2fbc6bb886714b1 0x3762433c3d30812) (w 0x248c5b64b5d8996 0x2b82491c43b07d2 0x174458d4ae18876 0x2c325b0c6c1180a)) (q (w 0x29fa5b1c72d0aae 0x1422272c2f509ca 0x1c425b2c50b0a52 0x69c0974b6b8b52) (w 0x6c00c839e96df 0x19a42a8850c8037 0x9361268de296f7 0x1d4a5c1c439165d)))) (q (q (q (w 0x8b45bf4b858462 0x1d2e3a58c8a96ff 0x11725c4ced9026d 0x225c08780450136) (w 0x33448887e90f1a 0x249a022c3b50662 0x26e1138b1f152e 0x10ca198c68d1709)) (q (w 0x24d41cb8d3d194e 0x1d4c34288ff10da 0xde45a284a8876b 0xd6461c489787b2) (w 0xfc1ac8392924f 0x2d160f784ae952f 0x2e1602b8587026d 0x15c2504c40f1411))) (q (q (w 0x14d428a43b38766 0xd961b28ed89723 0x1b725cac0f90ae1 0x16245a14b978aa2) (w 0x2e762eb86009687 0x15443024ba18aae 0x29625d2c5831747 0x12ac25881770342)) (q (w 0x1d320d0c3e101b2 0x10c25d4c357069e 0x76c048443185d2 0x14742764bb183da) (w 0x1444fa44ed8a3e 0x27d61ee82bb13ee 0x27da47bc9c911ed 0x29e4048436586ca))))) (q (q (q (q (w 0x13409680ff078a 0x9f413c8959000e 0xf3a4e4c36507ba 0xf744fa89c5093a) (w 0xd964e483650bb2 0xab40288b15078d 0x2562156c36507ba 0x3b64156812d139e)) (q (w 0x2d12156c3dd139a 0x17661ee80ff138a 0x28bc30281710049 0x17641e288970aae) (w 0x4dc15680ff138a 0xe1c091417187ba 0x36d431c86b902b2 0x181c2bb886d0f5a))) (q (q (w 0x23a432688451092 0x283c2e1857511ae 0x23640fe8239047a 0x3bfc00388f109aa) (w 0xf741d782950af6 0xab407f89c501d6 0x23dc1b2802b0186 0xab407f89c513e2)) (q (w 0x5c4015c3dd026e 0x2c5401585d882b3 0x281423582ad02b2 0xe0c049880e8057) (w 0x232446f8439162a 0x23bc64388cf095e 0x21143ff886d10c6 0x27141ee8575109a)))) (q (q (q (w 0x236426a811f01fe 0x23a42c282951dfe 0xab40758579049e 0x235c004802b11ee) (w 0x23c20acc365048e 0x1da20acc15913e6 0x237c1c380c9027e 0x321c46781231192)) (q (w 0x36d431c88ef0d72 0x212443687ad10c6 0x170c2ba8577108a 0x8e446b89f111e2) (w 0x16140ac800703fa 0x93c47486070c9e 0x47c77f84d511b2 0x3fc4e2802b0af2))) (q (q (w 0xebc14a82ad01d6 0x239a015c36511ee 0x11ac5c2411f841a 0x48e01588e507ba) (w 0x2394091811f12b1 0x1f82015c3650056 0x161409b411f9c82 0x94302412383de)) (q (w 0x56623683ce804b 0x18120b8c0271071 0x1346c642398aae 0xab62c28134847b) (w 0x80648982011279 0x385a1afc35f0f65 0x199446343659472 0x11ae2c28568879f))))))) (q (q (q (q (q (q (w 0x4d22bbc5570171 0x1ba41fa413583da 0x4f44c745d98dda 0xb466147698282) (w 0x162454545078a0e 0x5bc30247b380ae 0x14405c8137004a 0x1dc2bb402583da)) (q (w 0x22c23a800706da 0x12cc772416f87ba 0x1c03b80490172 0x22c23a836d0232) (w 0xd7a024c57907ba 0x46604884750ada 0x5bc15683dd01fe 0x76c08c416f87ba))) (q (q (w 0x4661ee816f03da 0x66c77e85870261 0xf5c07f80e10796 0x244760813482df) (w 0x15a209ac3c50686 0x136432541db987e 0x1b141afc65d055b 0x28bc762447593ba)) (q (w 0x1404514456d84f2 0xdb403b8d8f1616 0xc4788ec507ba 0x1221b6c02b11c6) (w 0x256409680eb196e 0x363c326804d1452 0x4642bd84d507ba 0xc4788ec5009a)))) (q (q (q (w 0xa04472802b11c6 0x23c41ee8ec5145e 0x13401588e30006 0x126003836d000e) (w 0x23c41ee8a570ad9 0x46601588e30006 0x2c9c28a40498092 0x2d403b802f099a)) (q (w 0x298c02682471d8a 0x238c00188f112b2 0x1c02481190056 0x1922024c8d10232) (w 0xc47883dd0e7e 0x3ba203bc02b11c6 0x15ec2b941198aaa 0x2ad443f87dd09aa))) (q (q (w 0x2e403a8992825b 0x155c0f6872f048a 0x23a203ac8f108f2 0x239403a812d079e) (w 0x1341bd85410a0e 0x3fc13182790502 0x192403b8ec501d6 0x23c41ee8a271b62)) (q (w 0x1d601588e30006 0x1441bd824f0589 0xc47883dd1d8a 0x1de332802b11c6) (w 0xdec2ab85850049 0x19a43d940259d8a 0xf744a38ec4825b 0xac471800311e2))))) (q (q (q (q (w 0x23c41ee802483db 0x9601588e30006 0x91626a83c310c1 0x1c442db890d1d19) (w 0x914341868d11de 0x3ac75c8eff11b2 0x3b141e683c900a2 0x15ec03b88e911ae)) (q (w 0xc4788049004a 0x23441ee802b11c6 0x82e165820a848b 0x1a1c51c88370e8a) (w 0x21846da839d0d1e 0x135430382310706 0x21b4440896d0c9e 0x2ad443f87dd10f2))) (q (q (w 0xf744ac89e6848f 0x2bec12388d906db 0x9e455a887f0fba 0x15ec26a824504c6) (w 0x1dc47488d711be 0x2344024802500ea 0x7b413c836c804b 0x234401288e50cd2)) (q (w 0x24408c89c280eb 0x46633489e31986 0x1d408c808b1d89 0x15c33481ed04fa) (w 0x150403b802511ca 0x238c00188f107ba 0x9602488d10056 0x941408e5b03d9)))) (q (q (q (w 0x3c478402591a2 0x196c12f40498006 0xaf46c88ab909b2 0x238c1ec89b706f2) (w 0xa0401288c50092 0xaf203ac8d11cb6 0xf546d189e31dfe 0x234472d828100ea)) (q (w 0x238c1ec8d5e80eb 0x396c03a836f0092 0x23441408025118a 0x231402488e280eb) (w 0x364c5294049804a 0x23441bc804880ef 0x23440128c768233 0x1de77f88d100ee))) (q (q (w 0x12bc25481e9086d 0xf1c14b84ae83db 0x2e72123c3d9048b 0x127c2ab84370b56) (w 0x91c2368b1508c6 0xa061748701112e 0xa04237864903d9 0x7b6174870107b2)) (q (w 0x10e423787d911e1 0xaf20f6c1ed048e 0x23a41ec8665049e 0x15f430b41ed83da) (w 0x229c4be8b8c848f 0xa0646f88f113c2 0x1c8435a85571649 0x14544f088a712fa)))))) (q (q (q (q (q (w 0x237c58a84390b4e 0x11bc47886f108c6 0x10e42ca82810b2a 0xdb6231846f11ae) (w 0x168446484231555 0xa0646b83d90502 0xdb414081f11741 0x11b458a846f08c6)) (q (w 0x940f68e630872 0x1dc46880490232 0x7459d87e083db 0x181c118864f073a) (w 0x1b9a140c0cd0706 0x23a433286a11cea 0x232421288d70502 0x2bfc6438e8d11ca))) (q (q (w 0x118c04988f111be 0xf6421c8b1508de 0x12ba140c8ef11b2 0xa04731436d83e2) (w 0x1d401288c503da 0x1dc46880490232 0xa06118866e83db 0x2ce21e1c4231191)) (q (w 0x193c05043c780da 0xdb455384ae8143 0xf0e1e188d686db 0x237a1e6c2970795) (w 0x2c54231807914c2 0x34cc6d784a70872 0x28446b82471192 0x97a1e7c60711ca)))) (q (q (q (w 0x1542aa81711666 0x129c2368b151ada 0x232202ac3d91a66 0x23bc1e78055048e) (w 0x9f41ec88971d1a 0x236447488f104f2 0x279472088a680ab 0x103421188df11ae)) (q (w 0x91c47841718c0e 0xf3e3178b1484bf 0x23c40b8825f1191 0x5c61ec83cf06da) (w 0x181c12fc94d1569 0x118c46f83830de2 0xf561318b09095e 0xf5412380a10785))) (q (q (w 0x9f41ec817111ca 0x56a050c60711e2 0xfd417884391a36 0x1a1c28f8b3907f2) (w 0x193c430801d0502 0x1f843fc83830c0e 0x1f9c48a87e90ea2 0x56e066823115fa)) (q (w 0x5740b8c069078d 0x1c44336859502c6 0x152c0df8a170a2a 0x19a41e789d106da) (w 0x2e043a8815b11ca 0x1bf457e87e10fd2 0x235c46f80cd0462 0x109c212840f1192))))) (q (q (q (q (w 0x23a402a80a111de 0x236413e826307b2 0x29c4003405591e2 0x9e446280550cca) (w 0x1d408c804903da 0x2da202ac8d1004a 0x15423783d9079a 0x23440248119004a)) (q (w 0x1ffc527402580ee 0x12635b82cd0cf2 0x2f3c1fa858f0b61 0x3bfc6c98ae280ab) (w 0x1de46883df1382 0x194050c389101d 0xd2c556406580d2 0x56e1368ad28233))) (q (q (w 0x17ea09ac5890269 0x170c2d485830aa2 0x2fd466a41ed8b7a 0x147c28e84f484f3) (w 0x7a42d58ba484fb 0xbc60f78ba48503 0x29621e3c5570c01 0x66404843cd83ba)) (q (w 0xca619484a88333 0xf3625583cd0951 0x38ea1e7ca590959 0x5c15343d5871a) (w 0x1bd441843dd801a 0x8e404844f58de6 0x140627a88948473 0x2e92283c583153d)))) (q (q (q (w 0x147e2d4851d95b2 0x1b7a2b6c58b0ad1 0x2e222c5c8d50cd2 0x16a61f080e100a6) (w 0x248413083b30775 0x16240f781368767 0x185e13f8a1a8b63 0x1cac39684730ba9)) (q (w 0x196e11886208c5f 0x2312337c02511b5 0x109c47146798b02 0xa5c0e047219312) (w 0x161c75f89508383 0xa1c4a782ac8e7f 0x4c46de81328f67 0x20e676585588267))) (q (q (w 0x1bf41fa80e31671 0x1d603a88da90c3 0x1d9a2edc3350bb5 0x32720e6c1b9039a) (w 0x1a3c40a45c18b82 0x3ec3a648978d0e 0x33407e40fb8e7a 0x233e21288d681fb)) (q (w 0xd04172833d0c89 0x1bdc1c48894867b 0x1b9419c872c8683 0xdd446b43398d92) (w 0x1c65d5807086eb 0x324234cc69916c1 0x102c46b48958b42 0x239e2bf857091ab)))))))) (q (q (q (q (q (q (q (w 0x1a6247bc5b315dd 0x235a486c6c116c6 0xd44154494786e6 0x3c439e80f50e9a) (w 0xaa41358aec8553 0x194c10d822d188e 0x354c4c7494d8082 0x1ad45eb88f49313)) (q (w 0x248443b863f0c7a 0x2f546898d029327 0x114452749b788b2 0x167417149c18712) (w 0x27265d8860285c7 0x179a051c0a30fb5 0xa4a0c2c5c5030a 0x2340588293941e))) (q (q (w 0x14b43edc5591cea 0x92446b452d8dca 0xad40668dfa8493 0x2884690843c939b) (w 0x1f9c48287d3115a 0x4006800b073e 0x1bd45ae8ce88003 0x348421e84610412)) (q (w 0x124424c81b91a7e 0xe5c48288ad0006 0x1d343e3800110b2 0x329424882230ece) (w 0x61a984990372 0x30ac39b86f50411 0x1d843ae876310b2 0x2c292868900de)))) (q (q (q (w 0x88c3e982fb05fa 0x165c2ce89088017 0x341c383851482 0x1f9c6908e51072e) (w 0x88c196800b115e 0xd4c65284910a36 0x2c3c23040018002 0x3294248896d1512)) (q (w 0xd4c40984990372 0x9b432689dc8017 0x30a4489406f84c6 0xbee5c88a1e8373) (w 0x3a02120c24111ad 0x98c76b862512d6 0x3092196c64d04da 0x240c52183878b3a))) (q (q (w 0xe04378845113c2 0x22b43f087f91242 0x1941814525920a 0x22cc3fc87d50e6f) (w 0x1144386875d914e 0x1d8e1c081fa8ec3 0x23a43e3c38100cd 0xc0c3478536939f)) (q (w 0xfd403282cd0282 0x25f43e983f30e4e 0x1f9c22886fd0ff2 0x103c4a988df0fc2) (w 0x1c8474681ed1192 0x238c14d829904d2 0x273c47783810006 0xcb4474865511ca))))) (q (q (q (q (w 0x196136806f11e2 0xbf41638ea716b1 0x1a3438588b30faa 0x193474688ef0de2) (w 0x1954472829b0532 0x10242ca832d11d2 0x1bc478800311c6 0x1c2a0f6c06511b2)) (q (w 0x238a134c6f10d1a 0x19446c80031136 0x9a229bc06f11e2 0x14dc477868d0eba) (w 0xa640f688df08a2 0x23a403788f10536 0x27520f6c595065a 0x23a413488a70de2))) (q (q (w 0x23142e482808a6f 0xc471888507c2 0x1c8429b88de8e43 0x51c1e745378b2a) (w 0x238c20f840102ce 0x10e422888df0006 0x3ab21e7c8f10a6e 0x107c1e788ef1a5e)) (q (w 0x193413681ed1192 0x1bc478800311c6 0xcb4474865511ca 0x23ba0f6c06511b2) (w 0x14e437343cf8e2a 0x51c28a8a590a96 0x290c71083f48a6f 0x1c56378838908a2)))) (q (q (q (w 0x379c37280ab0121 0x107c0be85370d7e 0x84a055c14714b2 0x2ac1fe8ed30742) (w 0x221420f814d095a 0x3b82055c14714b2 0x2ac69986c71bce 0x1c5446f814714b2)) (q (w 0xc471841f0272 0x5e433e86708157 0xdf42aa81e50dce 0xff620f89fd080a) (w 0x237c22887d90501 0x231407b80ab07fa 0x2ae474800311c6 0x107c05581e10341))) (q (q (w 0xf3c478800311c6 0x23c400188e3083e 0x91c28e40ab91b2 0x23120d0c00311c6) (w 0x238c1e781a11562 0x1d821e7c8d90006 0x68446282f10b42 0x102447788df0d1a)) (q (w 0x2ac46483cf0842 0x23a4478800311c6 0x11443ec40ab91b2 0x1940f680aa8343) (w 0xa64326826d04c6 0x1954472806f0536 0x1492032c32d11d2 0x2ae48981ff0b2e)))))) (q (q (q (q (q (w 0x7b618a8857000d 0x24b45338b01000d 0xeb218ac8d704c6 0xf3e20e80051b26) (w 0x180c25681a90911 0x15e42be85511612 0x30c46280f70fda 0xebc5ba83ad07c2)) (q (w 0xc471841d06e6 0x84c16988df11e2 0xc47183cf000e 0x235c131892d11e2) (w 0x19544728065062a 0x1bc14e832d11d2 0x10e43b788c8853b 0xdcc25884af0846))) (q (q (w 0x237a18ac00311c6 0x22ec4898e1306e2 0x2adc3f787f111fe 0x102c46f43cf8702) (w 0xf3c21c84510952 0xf3e00188e306e6 0x3ab42a880b503e9 0x12a442786e70336)) (q (w 0x23bc4ff84250d52 0x41c1f58315079e 0xc4718373075e 0x234c46f431591b2) (w 0x238c0fd88c90156 0x7ee1c088d70006 0x7ec2a88b1d05e1 0xc5446289b911de)))) (q (q (q (w 0x235c1b9829d11b2 0x23a432a88e500ca 0x23c400188e3065a 0xa64326826d052a) (w 0x1d8c055406580de 0xa661be86e080df 0x235a14ece8112c9 0x102c25643159302)) (q (w 0xb545ac432d86e6 0x1c421b9c1e51a66 0x15444e443cf8b66 0x1554029850c87fb) (w 0x178c415885c8817 0x1452212c5a1038a 0x2cb446b441b8836 0x14de2ce84da8a3b))) (q (q (w 0x178e2a8865d14dd 0x235a338c5d50e5d 0x10ac46b46a999ce 0xd14108828c8857) (w 0xa363248d9d033e 0x1df21a2c7a70add 0x235a390c3dd07aa 0x2241ae475d9292)) (q (w 0x18de31b88d686bb 0x235a3b0c3e115f1 0xf7402147a79d8e 0x213e5d88aba87bb) (w 0x1fdc3e283dd157d 0x2d9c115888112da 0x309c46b43dd84da 0xbbc17682a2910b))))) (q (q (q (q (w 0x24d43a783f30e16 0x2a1c3f787f30fbe 0xbbe37b838904da 0x235a469c35505e9) (w 0x64c0c84317862e 0xb5616a88d68323 0x30d245fc1bf117d 0x21342b949498082)) (q (w 0x4fc06280c112cb 0x26dc1de40c18722 0x2f721c8cdeb1a26 0x107446b403b8076) (w 0x10a621488d6883b 0x235a20bc41711ad 0xdbc46b44238846 0xc2618488d686df))) (q (q (w 0x235a12ac25511ad 0x8fc46b425184a2 0x104620888d6847f 0x235a189c31311ad) (w 0xba421b46ab8d56 0x10d61748434886f 0x235a47dc8fb11ad 0xc6446b43218642)) (q (w 0x96617482588633 0x235a358c6b111ad 0xc7446b407f80fe 0xc6e18d88d6863b) (w 0xb9218fc31f11ad 0xba41bf42e585d2 0x20e174808286ff 0x235a12dc2e904b5)))) (q (q (q (w 0xb6446b436b86d6 0x1f603e88d685b3 0x235a359c2e90d65 0x1a7c46b469d8d3a) (w 0xc3618688d68d3f 0x235a16dc2db11ad 0xba404242dd85ba 0xb4e16988d6810b)) (q (w 0x235a16bc2d711ad 0xba44e1407980f2 0x209641288d69303 0x235a4dbca3311ad) (w 0x2d0446b49c395ba 0x274659f88d69393 0x235a4eacb2711ad 0x2c0c46b436386c6))) (q (q (w 0x224644888d693e3 0x235a4f9ca9311ad 0x30f446b430f861e 0x26ae4d588d693eb) (w 0x235a4fbcc3311ad 0xba462f49ff98de 0x283e5e888d6940b 0x235a50dcd5511ad)) (q (w 0x2d3c46b48339066 0x28865ad88d6943f 0x235a413c82711ad 0x24b446b495592aa) (w 0x28be78b88d6925b 0x235a188c2e90621 0x111c46b40b7816e 0x17f62fe88d6888f))))))) (q (q (q (q (q (q (w 0x235a139c27311ad 0x27e446b49b99372 0x112e22588d693f3 0x235a519cb4d11ad) (w 0xc1446b436186c2 0x215e42b88d6860b 0x235a497c92f11ad 0x25dc46b49b19362)) (q (w 0x25ce4b988d692ef 0x235a521cb7511ad 0x24ac46b421d843a 0xc1e18388d69257) (w 0x235a4f5c9eb11ad 0x37446b4a5394ce 0x27be4f788d681bb 0x235a52bcb2111ad))) (q (q (w 0xdc446b4a619db6 0x1a6634c88d686e3 0x235a531cda111ad 0x3d1c46b4a679636) (w 0xba6174833c94df 0x235a11ec23d11ad 0x7b446b433d921a 0xcb619688d683db)) (q (w 0x1a1b9c37311ad 0x243652988d793d6 0x1fb2538c42b1505 0x94400347ed81ee) (w 0x1452541c9f9075a 0x12d4607451d8a3a 0x181c1a04a8b81ea 0x221c33a86bc8683)))) (q (q (q (w 0x21b439c80870c72 0x86c116894d10ee 0x2e64410882301e2 0x15fc30384f10cce) (w 0x1044486408789aa 0x168449c8bca8437 0x25bc121422d838a 0x199e0738a828487)) (q (w 0x94607482510759 0x6fc0c68c3718e5 0x19d63418bd2831b 0x1a02411c6651bc5) (w 0x2af418d488785b6 0xa4c161490d9306 0x13a42e5856e8527 0x1f741cb861d10b2))) (q (q (w 0x1a1401c896d10da 0x21fc1ac83510d16 0x1e4c37c888110f2 0x8ac3038ab51696) (w 0x2a3428a42c389aa 0x9c407c8a5e89d3 0x264c1dc863904de 0x1f8425c892110ee)) (q (w 0x1c6c118888d13be 0x172e26a83810c0e 0x2a7237cc5a70a29 0x194c64747938a9a) (w 0x142c2a0893a90b3 0xf7249cc0ad0166 0x388c46f43dd8ca2 0x3340b5494d8d06))))) (q (q (q (q (w 0x264e39e843282d7 0x181c11589d909d5 0x23fc26d891294bf 0x136e06683831016) (w 0xaaa546c9051179 0x24143a7880d0002 0x88c1a983970fce 0x20dc30689628003)) (q (w 0x27843a3859d0b2e 0x22b45958bc3194a 0xe0c3f08905101a 0x20f2306c9130dee) (w 0x2dda4b1c4ab134a 0x20f2549c4510dfa 0xe4a41ec96311f2 0x102441e48f98062))) (q (q (w 0x36a46ed84f4907b 0x22fe11188be92c7 0x24064eb81f11201 0x74254fc5c31055) (w 0x1d1c26541d184d6 0x2a9e2bf8d9a8997 0xaca555c45111bd 0x2134422896d126a)) (q (w 0x2ab61c088da8567 0x23fc49a885312c5 0x23f432f87d690a7 0x2ad622284430702) (w 0x1f8c40580c710a5 0x14523f1c1cb1912 0x211c42949c99392 0x14dc481485391fe)))) (q (q (q (w 0x1bdc489893d13c2 0xa7c3cd45378706 0x63c0c58109113e 0x1e6e01e88fc853f) (w 0x3a0247ec2d50631 0x8da312c6250d7e 0x31408642378a9a 0x290c6c94ab981e2)) (q (w 0x2c5255ec3ed0752 0x9043d34abf8172 0x2b66231832c8f4f 0x2b76113868d10a1) (w 0x28ba571ca311121 0x16e41b04a2f9b02 0x1f40b983050a2a 0x36045178ecf000e))) (q (q (w 0xc1646288df03c2 0x39321b0c1b7131d 0xdbc39d4a2f86a2 0x2bbe21c836c95db) (w 0x364a57cc0e11505 0x106a57dca6f12e6 0x258a20dc657160e 0x9b43904aff8f6e)) (q (w 0x2f1413c47219222 0x244c11482191786 0x16a604685a884f3 0xf32580c96f04f5) (w 0x19a42d649019202 0x2c1e584832c9607 0x237a585c8d50801 0x7a44644b1b89d6)))))) (q (q (q (q (q (w 0x199e33388c883d3 0x2c862c185e31745 0x1a073c0e71191 0x7145cf4b25910e) (w 0x2cae2208d64964f 0x2cb614182d30425 0x2322599c5ab1191 0x4471f4b3b9b02)) (q (w 0x2cfe17388c88023 0x15a406dc0db1191 0x263a5a0c5950b42 0xc4714b4b8a7e) (w 0x4c658c8130969b 0x1f2a0f1c1e31191 0x37b435d45118a22 0x1f2e2a8893a8d77))) (q (q (w 0x132a49dc96911e1 0x1c2c1648141027a 0x1ff445683f307ea 0x29645a244cb8dee) (w 0x2d3e21c893a9633 0x25424d6c96f1359 0x257446445a98b52 0x2d6e4eb840292bb)) (q (w 0x3192261c4c312ad 0x126626184990dd6 0x2cfa5aec0410fd9 0xb344304b3f884e) (w 0xfd4164876896c3 0x1a1c30d476987e6 0x1fe44e04b638c12 0x7bc5914b698fc2)))) (q (q (q (w 0x1b0e36187329647 0xe3c16582670ddd 0x1cce2c2884e8ddf 0xf241e582890331) (w 0x213e36386de8333 0x237c46d82e1033d 0x12cc2898a5f13be 0x181c32885410a0a)) (q (w 0x197419c42e18456 0x24474b805905c2 0xfbc5a688f103e6 0x2762170c395052a) (w 0x334282839f0966 0x193446486070a82 0x24e40f380ad0f96 0x17ec0ce82e10166))) (q (q (w 0x23c42a88583174a 0xb86462822b169a 0xce62ab81e70c09 0x12cc0438c6313d1) (w 0x23c455980c30ad2 0x15fc32a80410456 0x16e416b8898810f 0x1d3c2798df309aa)) (q (w 0x14f43f487e70f5e 0x2aec3028cd90a2a 0xc8c04381ad17da 0x174432a83390122) (w 0x15fc66e88c909b2 0xb8447280410456 0x238c5a688f109ce 0x1a0c3a94087918a))))) (q (q (q (q (w 0x1f9c3a78df314ce 0x1041158bed19b2 0x19d453342d78caa 0x44454b8df3188e) (w 0x1f9c3c6874f122a 0x15fc32a80410fd2 0x237c6ce88da8673 0x33c19c84eb1586)) (q (w 0xc8c36482d71566 0x23c427380410456 0x23142bf88e3169a 0x2dc59e8a0485af) (w 0x236c0cf84790c92 0x8ac2758ac311be 0xce413386c4833f 0x2acc0678111188e))) (q (q (w 0xa9c3f4878d0afe 0x1f9c3a782ab06a2 0xc8e02086550456 0x145402f86ab1195) (w 0xd2c03c89d50172 0x1f9c3a782ab1be6 0x17cc16b8091033e 0x337446480870be2)) (q (w 0x4ac47785d10afe 0xe5414a83ef0456 0x239432a88c50082 0x2d3447884e705c2) (w 0x6b4191408791c6 0x2a5c04388c50c02 0x239432a87e70e9e 0x2d3447884e705c2)))) (q (q (q (w 0x13544cc40b991c6 0x14f42a684f30a2a 0x18040eb80b885af 0x15fc66e88c905ae) (w 0x1fa43d7808709b2 0x1f9c3a782a704c6 0x2394020822b0caa 0x2d3447884e705c2)) (q (w 0x2322043c8c511c6 0x21c2bf819f19ba 0x8ac17088e50082 0x139c14a83ef118a) (w 0xe544718b4d11e2 0x10e40ad89ae810f 0x2e61c08ab701ee 0x367419e8de111bd))) (q (q (w 0x1f8449080b911b6 0x145406686c1073e 0x16542d585a71192 0x2314273822b010e) (w 0x23bc4718b4d11e2 0x5440e740878256 0xc0c24782c90302 0x1fe43e9880d07e6)) (q (w 0x24c3f087e7120a 0x1bdc1c1854516aa 0x1a341a98439161a 0xcf459e822b11be) (w 0x23bc47180251b3a 0x1b0404381070256 0x11d205ccb4d11e2 0x1ec463e815184c6))))))))) (q (q (q (q (q (q (q (q (w 0x1f844908b3d0872 0x2420c0c8f11916 0x1a642dc85570d86 0x4b4472864f0b96) (w 0x604468866d0a82 0x174404380b911b6 0x23c459e8439180a 0x1f2c598419f969a)) (q (w 0x17444f1819f1cb6 0x236c0c088d1180a 0x2d3447886c10172 0x6065a68b4e8173) (w 0x223446886ab14ad 0x5443d8419f9916 0x6040cf87e11242 0x2e428a8b4d11e2))) (q (q (w 0x8c448b8ac282a3 0x3e43db8500833f 0x1fdc30383810772 0x220443c896d072e) (w 0x1aac37186b50c72 0x1354327819f06de 0x31f4468812d11ca 0x145c043812b11de)) (q (w 0xe0405c85150a9a 0x73e0a885410c0e 0x299a16bc5a70e65 0x1aac16b808f0d92) (w 0x23c409588ef033e 0x14542a68087169a 0x29ca16bc1510172 0x239409688d1175e)))) (q (q (q (w 0x15040e7843905ae 0x21c5a688f102a2 0x23bc6ce84f8825b 0x236c012822b0256) (w 0x181c5a688f1025a 0x17442978f4482a3 0x1b245d883fd1576 0x2d34478858902a2)) (q (w 0x2e428a854d010e 0x3fc1e841518a82 0x1b9c1ba8363161a 0x135434d86830d1a) (w 0x36744a686dc839f 0xb0c13181cf0d6a 0x19440a888e50cd6 0x4ac47788e30c22))) (q (q (w 0x2e428a854d010e 0x4b446d8025052a 0x11aa0a8cb4d11e2 0x1c2c259859512b2) (w 0x1cc20e7c6551a6e 0x73a161c5d10902 0x29a453388e50d1a 0x1b142a6812b11de)) (q (w 0x1974205871885af 0x14c40e788e50b12 0x22b416182d70d06 0x13ac3f38905122a) (w 0x1c5c3d988df0dee 0x236c01281510d8a 0x23c405c8515025a 0x21c09588ef169a))))) (q (q (q (q (w 0xe7c06780a68173 0xcc435540a7908e 0x54619888ee825b 0x193409685cd0256) (w 0x4ac47786e30dca 0x4b605c8aa114b2 0x155c5098b3d0a29 0x4b605c812d0a9a)) (q (w 0x263a0e7c76f11b5 0x12e43a1806300d6 0x1fac5b8814101a2 0xfd40c480bf04ca) (w 0x20a43d888a3149e 0x1f843f389210ff2 0xf94468822b1916 0x232422881cf118a))) (q (q (w 0x12bc19689f711be 0x4b447886f10bea 0x1544472812b11de 0x236c1c080b9128e) (w 0x1ae5b4891280c7 0xfd416781410a21 0x2c24497412d87e6 0x28a44a842c385aa)) (q (w 0x2402167ca3107b6 0x1fc63042d78812 0xc47842e18b6a 0x61441f81288647) (w 0x135c5c3881d036e 0x27e2e18575013e 0xa62094c5870b51 0x255458a42998aaa)))) (q (q (q (w 0xce621189471cbe 0x11ae472865511d1 0x189459844e79dae 0x108c0f688de89f3) (w 0x7b63b188c90156 0x193468784e709f1 0x298227cc46b09cf 0x10246ee45018d3a)) (q (w 0x1f5422887368a23 0x229c45988df0ff2 0x89c36e870b1b96 0xd2c4a386bf0d1a) (w 0x6a43788b1d0a2a 0x23bc2ca85a70346 0x2e9457a86031192 0x178c2a882810a3e))) (q (q (w 0x38da0d1c8f10b06 0x10344538ddd12fa 0x14d42dd87050a2a 0x1a0c37887010b2a) (w 0x377421c87d88a2f 0xdcc46f452f881a 0x236452380ab03da 0x2ae464842311b6)) (q (w 0x21a449087550721 0x32c062845910ba 0x3dc0c685c91982 0x6362d085c30afa) (w 0x7b664588831c09 0x1afc505894b05d1 0x7b446d8a170a2a 0x103c46f88f111d2)))))) (q (q (q (q (q (w 0x233c47b842111b2 0xc8c471864d1d1a 0x14520f6c4f91316 0x23dc0f6826312d6) (w 0x3b5c32c41ed8c9a 0xdce6bd88c885d3 0x10860d088db048e 0x52633e852f0291)) (q (w 0x158c69984a513f5 0x1acc2a585390f42 0x237c28b84090292 0x26fc12388c90842) (w 0x6a0a4c8ef11d2 0x1c1c40f88b312da 0x19c10182b3070a 0x26fc0a482b391b2))) (q (q (w 0x137434185c30afa 0x231417488e90de2 0x23c427c832311c6 0x5260f688ef0c9a) (w 0x15f42e186f10565 0x343456242b38d1a 0x38941dd83910c3e 0x167441b87f70c12)) (q (w 0x1c1467b8747109a 0x21ac4538deb013e 0x11641d9878510ba 0x1942e480f708ae) (w 0x23241598d7b11b6 0x13743468227048e 0x238c17488e90de2 0x7b447784f90646)))) (q (q (q (w 0x27e2be88f10b86 0x165c2ce866d131d 0x177c0c285150392 0x1b8429e854b0bce) (w 0x1c8c6f68c2d0d6a 0x9844ba885d1176 0x6162be85c30de2 0x15bc26b881d12c5)) (q (w 0x170c17488e909ba 0x6164a381850afa 0x15a2159c4c105c1 0x236c2ca894b1b5e) (w 0x13dc29e8c1d0bbe 0x274c37088df09f6 0xacc28a86bf12ee 0x15f42e18cc11192))) (q (q (w 0x217c49a81848567 0x193404f89470566 0xc8c47184f911e2 0x52446281ed11de) (w 0x1ad44a788da813f 0x25f44b68c2d1916 0x1bc438388a71166 0x7ec46d41498d1a)) (q (w 0xf841ed88d9148e 0x23c419188e309f2 0xc140328978830b 0x23c419c842311b6) (w 0x41c19188e309f2 0xa6614c895083f7 0x30b464586b511b6 0x229c459897d12da))))) (q (q (q (q (w 0x19340fd88c915ca 0x23c42e1809f0de2 0x23a44df832311c6 0x7b447784f9062a) (w 0x374521800683f7 0x6140fd88d9083a 0x23bc19188e3062a 0x37627c809f03da)) (q (w 0x6840c2ca4511bd 0x3841f088e911b6 0x236a0d0c7610252 0x22cc4b68c8b1076) (w 0x27c0d088d913ca 0xc8c47181ed11de 0x7ee06e88f109f2 0x37e28b80df000d))) (q (q (w 0xa62159c3db0e7d 0x7ec159843701be 0x30b464586b511b6 0x229c459897d12da) (w 0x23a40a489e512b2 0x2364378864d05d2 0xc8c471809f0342 0x23bc06e88f109f2)) (q (w 0x154c57a409f83da 0x13e42c189510116 0x27c19188e303de 0x4740d188e881bb) (w 0x193406e80df91b6 0x13e404f832311c6 0x238c32680de81bb 0x37e27c809f0646)))) (q (q (q (w 0xf2a07ec0fd11b1 0x22cc4b680fd07a6 0x69c378868d0e16 0x23a42ca894708da) (w 0x2bd430188c911de 0x147c08e8ba5163a 0x193406f85e30502 0x160c19188e311e2)) (q (w 0x37446284f9013e 0x27e27c809f0aa2 0x23a206ec54b0a29 0x13e404f86511006) (w 0x2fbc4f683cc813f 0x108c0bb40df87a6 0x84c003411d9192 0xf8441e414992de))) (q (q (w 0x237c45589f48343 0x68e2d08207038a 0xff42e88ec10f05 0xf8447181a31762) (w 0x31e407088e90756 0x236c142820d0b0e 0x1b14326894f13ba 0x10d472741ed813e)) (q (w 0x26fc4ee88ed0e2e 0x3c2c3e585511352 0x26f461f840a83f7 0x14aa140c3d71ca6) (w 0x15a400385bb009e 0x122c0fd81a3187e 0x23a40a68701052a 0x161c14088db135a))))))) (q (q (q (q (q (q (w 0x193404f81ed1e16 0x68c41688e28347 0x81c46d409f813e 0xd444c741a391be) (w 0x24b472941ed99d2 0x5f60be88c883f7 0xeaa0fdc0e103f5 0x325c23a42819e16)) (q (w 0x23c4245896912be 0x8fc4b342858006 0x4ba140c92d0502 0x19ac362412f913a) (w 0x23c42ab8a670dce 0x27c23542998116 0x1f7c54c409f8ca2 0x2a1c36087ef0d02))) (q (q (w 0xb6c00342b38712 0x298412182b31132 0x2d3447889a10882 0x238c0fd88db0876) (w 0x237c37b828107c2 0x2be421588ef0822 0x23a45bb82848487 0xe2421d86f70486)) (q (w 0x104421588df11de 0x26841f088e315f2 0x7ee0fd88db0502 0x1242121c8390db9) (w 0xa061a984191016 0x106414087bd18ad 0xd4c235821507ae 0x23a4471892d1dfe)))) (q (q (q (w 0x28446f9428192de 0xa0446282b38082 0x23a477f846b11ca 0xa06471892d12de) (w 0x236a159c2b311c5 0xbf216dc8e3150a 0xe3c5e9877b0536 0xa6e113860b0596)) (q (w 0xb8646c891111b5 0x354c652843d0925 0x13ac48288ad101a 0x23c4362862e85d3) (w 0xc8e0668e50860b 0x22f219cc3791645 0xb7434042ff85fe 0x354c6ed8070871f))) (q (q (w 0xb54512407199e2 0xf3620988c88723 0x2322205c43916f1 0x24cc18d4413882e) (w 0xedc19381cc8637 0xede40184e6839b 0x236c46c8b0f11a1 0x10661ed83e107ca)) (q (w 0x25f43fc83830401 0x2b0c49f82688403 0x168c5b044238462 0x107c13489c11192) (w 0x114445687fd083a 0x12cc283442b8712 0x186c30f88e50c9a 0xf2a21ec6070616))))) (q (q (q (q (w 0xca61e983990652 0x5740b1866d02e1 0x23a20b8c5951cee 0x1d440b88a6d0f3a) (w 0xc8c3f087e9092e 0x4ac46280cd037e 0x32448441718706 0x33cc0f6447581a2)) (q (w 0x215c00341ed9bb6 0x125e2d98a628923 0x20345e584391679 0x23c4066893d120a) (w 0x231434f8b6b0006 0x18dc26888df1192 0x145435883ce8983 0x14521e7c1070982))) (q (q (w 0x157431544c18d56 0x13cc25b8c0e89a3 0x28bc15481b509e2 0x44c0878bcd09aa) (w 0x1364020857f12b6 0x23a41db880311ca 0x3c083848b010e 0x1ebc3c6800311e2)) (q (w 0x44e3f3874f0fd2 0x39244748b2b11c9 0x44c0e582e91ab2 0x1fa4482878d101a) (w 0xc478800f127a 0xaa66d781fd0186 0x2414089880d1911 0x237c6c083531ca2)))) (q (q (q (w 0xc478800f0552 0x44e6d781fd0186 0x227c6ed818b131d 0x1bcc37a8751115a) (w 0x2414417835906a2 0xe7c3f18a6b0fd2 0x122c4748a47010e 0x23c40078107072a)) (q (w 0xa3446d42a98006 0xa5408389691b66 0x10e423c81ce851b 0x73e40188e5051a) (w 0x237c1c1857f15a9 0x200c4728041039e 0x44c46481bd0552 0x41c1ca848b07de))) (q (q (w 0xc478800f052a 0xa7c00741138186 0x1e1c0e5800311e2 0x5ac40589431912) (w 0x38940a2889e839f 0x9b43ca8cf30ea2 0x11843b588b30fd2 0xd440e7875b05fe)) (q (w 0x1fbc644894317ea 0x23c4007816b1016 0x7b20a2c1cb0006 0x354c46d81ed98d2) (w 0x9544c188e90c92 0x2fd41a58321063a 0xa5440688ad1912 0x95600188f1001e)))))) (q (q (q (q (q (w 0x95448289cb05c1 0x3604003807d137e 0x237c0a288c9082e 0xe541f781cb173e) (w 0xc478800f052a 0x291a0a2c48b020e 0xe7c4728215126e 0xe543c489051ab2)) (q (w 0x72c00188f1001e 0x73c05b88c884ab 0xa24048809308c2 0x289c3248b05034e) (w 0x72c5cf88df11b6 0x41c14a839507de 0x32241a889430916 0x23c40078255101a))) (q (q (w 0x354c0f640b78006 0x239418a88e9039f 0x24443f4878d1ab2 0x203445680b717ea) (w 0x2e7c0a286c504aa 0xc478800f0396 0x11e46d988da816f 0x200c4728a75051a)) (q (w 0xe541f7808711d2 0x2dc0a2c295020e 0xc478800f0916 0x122c0a240b791be) (w 0x237c00188f1001e 0xa3649a8df484ab 0x126440586eb0d12 0x3c1a98e490986)))) (q (q (q (w 0xa7e0e5800311e2 0xbfe47d853b1391 0x10e44a18cbd0c69 0xbfc341830f07fe) (w 0x2b405a802f042a 0x5ec6ad8a0303f2 0x122c003807d10ae 0xe446c081cb020e)) (q (w 0x237c06688c9082e 0x44c14f800311e2 0xbe05b80cf04aa 0x5ee40589351481) (w 0xd2c10a8c891766 0x1f42dc831d063e 0x105c6c082dd000e 0x16d428a85950396))) (q (q (w 0x39240bd84c2853f 0x72c0178595053e 0x2dc06688c904aa 0xc478800f11be) (w 0x204c4b68278805f 0xc478800f1166 0xfe4723810c816f 0x19cc3ca80eb0f1a)) (q (w 0x263c3b583cb0fd2 0x122c1f788db04f2 0xe0c14a8107072a 0x3c5e18bc517ea) (w 0x2a343fe800311e2 0x2f145e184390876 0x1bdc644894317ea 0x23c400781cb0986))))) (q (q (q (q (w 0x240c67983830006 0x16542b485790b3a 0x44c01780b713c2 0x23fc26d893c82f7) (w 0x3c404880b0ff2 0x33cc37b800311e2 0x2dc4f0859d1206 0x954573817a84ab)) (q (w 0x39c20bdc02f016e 0xfd451a80eb0872 0x16942c6858f0ae2 0x22b44f089030a46) (w 0x241442a87f904c2 0xfbc13c87470fc2 0x23242d585690af2 0xa5408383950916))) (q (q (w 0x5ec37b83830226 0x3c5e18bc517ea 0x9e6017800311e2 0x15e42c18bb515a9) (w 0x6f40ca85950ad2 0xc478800f019a 0x5ec01783830226 0x291c34184d085ff)) (q (w 0x24d44898903042a 0x16ac405856911fe 0xe5417f88c904f2 0x44c00188f1001e) (w 0x21ea017c17b005e 0x168c3564113887e 0x2cf4205833c82f7 0x3a0453a8db311b6)))) (q (q (q (w 0x237c401838311ca 0x122c043814511d2 0xc478800f020e 0x8440034087805e) (w 0x266445086231132 0x21c4774145899e 0x250c12a88de810f 0xc478843908f2)) (q (w 0x23c212ac8ef010e 0x95404380030ce2 0x2724266800684f3 0x22b40f642ff9b02) (w 0x222440589050d0a 0x8ac46d88531916 0x12cc00188f1001e 0x7b64778087005e))) (q (q (w 0x7e4049827911d2 0x3a04043848b020e 0x28ca13cc8ef005e 0xc3e220890d13fe) (w 0xe0c46f86c11609 0x17540a2830f0986 0x3c14a800709b2 0xc47880870396)) (q (w 0x23bc01784c5099e 0x9b457088de828b 0x1a04261865705ba 0x1a5436083810dc2) (w 0x21c0e5800f11b6 0x2340a2800311e2 0x7e405a80a90166 0x9e4043848b020e)))))))) (q (q (q (q (q (q (q (w 0xbfc17488de8167 0x23a41d881ed04aa 0x3c0fc80930166 0xbc259800311e2) (w 0x41c0fb81cb11de 0x7b2059c0870916 0x1f8c46f8359104a 0x3c11583b105d2)) (q (w 0xbc259800311e2 0x41c0fb81cb11de 0x2cc04580870916 0x105c16e8402816b) (w 0x33c375828c828b 0x39245cf84c31016 0x3a0433681cb001e 0x23a400188f1010e))) (q (q (w 0x7b6477802f016a 0x33cc4f08a3d1205 0x7b40a288df016e 0x2d44748e810cda) (w 0x7dc059819b032e 0x21c01781070916 0x184434940b391de 0x27842ce890319e6)) (q (w 0x2d604388ef016e 0xc47882e9001d 0x2de04381cb11de 0x2dc4748dff0169) (w 0x124205ac8ef005e 0x237c20b8d81053e 0x2cc04388ef016a 0x1a2449a89928167)))) (q (q (q (w 0x33c06383850d22 0x2e7c26184991016 0x23c400783531c92 0x21c0e588ef0006) (w 0x239426282a8816b 0x3340b587870f1e 0x21c05a80b31192 0x23c400788ef005e)) (q (w 0x334593402f8006 0x3c01783cf1192 0x29b2043c00311e2 0x2ce01780870b6e) (w 0x2cc4748a2b1635 0x21c78c880b11fe 0xbc1e7800f0396 0xbc095800311e2))) (q (q (w 0xbe1978b72801f 0x268a043c03f124d 0x1a5c50540b38b0a 0x2de1ed8158816b) (w 0x112a0a2c37b0e3d 0x1994126415986de 0x66e2048b48832f 0x2cb20f6c3790e75)) (q (w 0xdec58141f78482 0x4d61e0813483f3 0xff2126c2410eb9 0xcac46942558b12) (w 0x30607880c084f3 0x2a4a146c57b0849 0x161c547429f8712 0x12637f80488553))))) (q (q (q (q (w 0x10a02ac6f500a9 0x11e447840438456 0xbfe39488f085d3 0x23c2187c6c511e1) (w 0x1b2447843158d82 0xcae23788f0863f 0x23c2197c46911e1 0x1204478433d8d9a)) (q (w 0xe4623f88f086f7 0x23c21e0c47111e1 0x11f447843cf88e6 0xff623d88f087df) (w 0x23c2205c6cb11e1 0x1cc447844178ba2 0x110639688f0884b 0x23c2225c72f11e1))) (q (q (w 0x1c6c2eb44618e56 0x11be38d86ce88d3 0x1222238c71b0ba5 0x59446444738e36) (w 0x51e0a388c882cb 0x23220b6c16d1191 0x59c464416982d2 0x11e62da88c882cf)) (q (w 0x232203fc07f1191 0x107c46440d981b2 0x109e21388c8883f 0x2322216c42d1191) (w 0x16dc464440d881a 0x7860f088c888f7 0x23220efc1df1191 0x39446441e583ca)))) (q (q (q (w 0x35e06b88c881cb 0x232203ec07d1191 0x754464407980f2 0x74e0e988c883ab) (w 0x23220f3c1e71191 0x10a446441d783ae 0x5de0bb88c88853 0x23220bac1751191)) (q (w 0x5cc464417982f2 0x2060a6808082e7 0x10da042c14d0109 0x5340f94437829a) (w 0x11f60a685ba83e7 0x10d20fac14d03e9 0x5342184435829a 0x10c6335830e829b))) (q (q (w 0x6744f18adf0a25 0x15445d286690bf6 0x1b8c21886e688ff 0x1b8a218c5830be2) (w 0xc7c2204481862a 0x12462dc8a668913 0x6aa025c9e30095 0xc8223bc477028e)) (q (w 0x102c156449980fe 0x13c06b8136855b 0x35e35a8424809f 0x118225bc5d508c1) (w 0x1092261c6b50b7a 0x165456e44cd85d2 0x135e2bf8af689a3 0x136e06d8b330ad1)))))) (q (q (q (q (q (w 0x101a273c2e90881 0x15fc27844f79cba 0x8ac3a544f989aa 0x8ac5248d3689f7) (w 0x145e26c89d28a0f 0x5e228fc65d172d 0x285c0a2417980f2 0x5161f783fd0122)) (q (w 0x16b2291c30f0c8d 0x1754095452b8cba 0x263c44b8c068a5f 0x52c0b945318ece) (w 0xf940f084b082e7 0x152e2138eb08a73 0x195c2a786bf0485 0x90e095829d0d42))) (q (q (w 0x1d9214ec7391825 0xbb413a85310066 0x5046d386210d1e 0x2d8c164813f027a) (w 0x24544e083f501c6 0x1f843f487e70ff2 0xa72019c4510dfa 0x38c39382cd0592)) (q (w 0x1bf43fc897d1382 0x150c2f0413d88a2 0xfd4050814f02aa 0x1b7a13ac4510dfa) (w 0x22e439386b5142e 0x4f442e82750fbe 0x1bf409585c30af6 0x234472d837908a2)))) (q (q (q (w 0xe7458780c901a2 0x8c4213812b0066 0x103c46f8383119e 0x25c428a413d9d1a) (w 0x4cc4cd83c511ee 0x9d61ed84d9059e 0x9d414ec55b0929 0x22fc46282950186)) (q (w 0x109c467812b00ea 0x239409e88db1d1a 0x45a167c24311d2 0x9d44ac8287155e) (w 0xe743f087f9053a 0x22fc12c88c5059e 0x4f446d8075052a 0x109c47283950256))) (q (q (w 0x90c47488cf0462 0x103c46f83830dfa 0x281c17541179d1a 0x90c08b846b11a2) (w 0x4f644d88d8822f 0x3b641f54117822e 0x1912121c4a9095a 0x145435f80b50422)) (q (w 0x84608b85b30cba 0x84417280b50a29 0x16cc74688cf081e 0x8441b4884e8423) (w 0x3a3408b865d0e1e 0x2a4212cc7110423 0x247a12cc2590d4e 0x197410882591d2a))))) (q (q (q (q (w 0x14bc2304117822e 0x45c1878441079e 0x8462b08a50822f 0xc3c22083c11d0e) (w 0x11f420f895c84b3 0x9d42a884d884eb 0x1b9408b820d0c86 0x237c21088c484eb)) (q (w 0x1a542dc88ef11d2 0x11f40b384030a2a 0x12b425485f707c2 0x59e08b86e50dbe) (w 0x11f42a885170a29 0xa2c1a18167083e 0x96472c811704ea 0x15fc5ae41678dca))) (q (q (w 0x9d647288df118a 0x10140458e5d1665 0x2b22143c40916b2 0x236046808b08e6) (w 0x23bc46f82ef11a1 0x154432e850c8517 0xb3e1958440853b 0x112a177c41f01bd)) (q (w 0x161430143c58656 0x23a43e08950880b 0x101420b8ed70de2 0x2c644a3837d0db2) (w 0x4ac4778595168a 0x11a4301440583de 0xcac58a846d0aae 0x69c575442183de)))) (q (q (q (w 0x1092239c1ef0c06 0xdb42f7847d863e 0x2a02286c32b095e 0x118422085ed0352) (w 0x159c5bd45179cb6 0x14be2c480571686 0x14c63348551133d 0x2364134887110c5)) (q (w 0x153647788e511d2 0xf061e783c10121 0x153e0f4841f0961 0x11bc14980510781) (w 0x2afc1b64347868e 0x1b5c36a8b090abb 0x13644c689d30512 0x84013829d0246))) (q (q (w 0x156c3d983ab000e 0x26cc1e985610abe 0x1043c045639722 0x239407b857f09a2) (w 0x23bc46288d111d2 0x180c0d685718256 0x236c04784690ab6 0x156e1f08b44811f)) (q (w 0x1c52047c343011e 0x237c2b880f7029e 0x2ccc09588ef118a 0x236c14388d104ea) (w 0x23c74382110ab6 0x1b5432e8e5b04b2 0x274c4b8864d0dae 0x2e4433e85b90d2a))))))) (q (q (q (q (w 0x846526808f8ac6 0x1620b3c8ed02cd 0x157c14e80598552 0x180c0b38ea7000a) (w 0x15442f185310b06 0x23c108864509b2 0x162b189b30a6a 0x3a9c30180590a15)) (q (w 0x1f3202cc5510b06 0x23a447289bf0c0e 0x23e47786f11dae 0x369a0b3c12b11dd) (w 0x38c02a861901de 0x24843fc886f0772 0x229c45684510712 0x236c204870b11be))) (q (q (w 0x1dc303864f0cda 0x239428a8025137e 0x1bc476b88c511d2 0x1654095808f02ce) (w 0x38e00285350d06 0x142ca812b011d 0x23e0718a3f11a2 0x1624301847308d1)) (q (w 0x236a071c55103de 0x1f0447440ef8516 0x234447782118de2 0x3ba12cc12b084a) (w 0x4ac12c8439162a 0x7c42e6864d05ae 0x1429a85950bde 0x96640189b30a62)))) (q (q (q (w 0x6a4234850d01dd 0x221430184af0872 0x4ac32686d704b2 0x14c42a880050b2a) (w 0x96616b85831366 0x2c242a08e7300b1 0x14c42a886e506d2 0xa7c46e40598b06)) (q (w 0x102410888eb11c2 0x145425685b911a2 0xf4c09584170352 0x4ac07785cc8423) (w 0x10e419785350b2a 0x180c10884690882 0x14c42a885350b2a 0x1b5c32685831006))) (w 0x1402c825907a6 0xef9366 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,309516445471616162499169460265),(1,1040449),(2,8744752092570995966048),(5,1072094158763418292297222430761),(7,4362510361),(8,732891939054808183502251802629),(9,767553956484434837747664027652),(13,169329421623301),(14,257522057164194992526507319301),(15,534850550051491080441796223129),(17,1026932878649893001),(18,1499176),(20,125357748953229),(21,106115154387097),(23,4095375366388906606596),(25,3445638013897389820863015728422324127861604381),(29,89464347776934416151158801),(33,421999318527433381537781990646886460227588),(34,20937125944132914095489913823607103513),(35,62870636594534725597626501),(36,2576133447054813931338046017781805),(37,1071971074013733022),(39,65289410679057909309022236),(42,37782916801079878395322418),(44,589329584551744869563859001440),(49,39549056369459228654205729996567650348),(50,57728051781671),(51,4686036000204541804589),(53,4685738737340367847460),(55,314474552489283639903881887780),(56,7707625164926411917962694180839428),(57,7969930299079092404295),(58,6845546536),(59,106115490029608),(60,79724055724060),(61,101167217844386),(62,77524495597596),(63,112709404557340),(64,918813498284212253),(65,918813498284212269),(66,918811848412078109),(67,732891939128613180793608806417),(68,222654191878160),(70,58337607609947168451846240),(71,71637009173873398717079648),(74,2804112281281264459785),(75,115466435870718984442069041),(77,309516143387771241327747211289),(79,564555367452737661563838996509),(80,6368991071057130167259431679688708),(81,99135754527523827993550865),(83,14648101932350692425753),(85,310374076316735681950522685570130874015772),(89,990899682308989024),(90,139103992889446),(91,869295344537821337),(92,105559895048245),(96,3246942241384336400403),(106,1918614521447696187396),(107,122058542399599),(108,99516071190556),(109,10268876828),(110,15705186505),(111,869298094457921632),(113,7416460411875393265760),(114,10000310300),(115,12147925020),(119,71637009178376998344720480),(125,16624427273290965353365508),(126,11364005052866367823897),(137,94905178138068790072827933),(138,309521885785522502704942096409),(139,16980123750),(140,869295893890195505),(142,66498041242677669202853916),(143,1391682110422999093),(144,101167217844377),(145,7121271958905895845984),(146,92369782481033),(147,38388006895683750492110877),(148,7416460412976784154726),(149,2072672),(150,427414925729758033690635877764886476111901),(151,65288709594693968510222472),(152,534848434578885206631527907465),(153,534850550051423518200377278596),(154,60755569916121824711876704),(158,16980123700),(162,9334957829838045782142),(163,102815008776220),(164,1031423831880024196),(166,7084401006900702191645),(168,1134964287480438829),(171,693274532771876569179268227080),(172,125908041408556),(173,11437445226701668032534),(178,88521089064988),(179,1015904),(180,85222151528476),(181,15385147560757058314265),(182,121506437898268),(183,824258248886706329),(184,5131825994627832182455144898920477),(185,56826376431345802895523868),(186,8117288053044910587932),(187,8117414157133414563868),(188,66497856775236931906011164),(189,940920268202317147510011043860),(190,8117414157133011845148),(191,6862481559635523510297),(192,12885737535),(194,869295895300177978),(195,1031445275443667077),(198,38388006895662306861228057),(200,1396168114978594847),(202,563000534916046868),(203,129207985676457),(204,7010591510957185433702),(205,869299194237984937),(207,37782732347140044107456557),(208,106115422920857),(209,6863008519278121459741),(216,1441187618846138397),(220,563000534916046884),(224,57430765657768960929833112),(230,7951472116774661223595516512051233),(231,7708107968795435946620843641348112),(232,2089325893007990769185987915644944),(233,88521357598748),(234,106113677910044),(235,88521357131804),(237,990910676351598740),(238,106113677910112),(239,88520954880028),(240,106113677860892),(241,88520954478620),(242,106113677795356),(243,88520417607708),(244,106113677393948),(245,7674714822310257369228),(246,1062960025931423840),(247,106113677860960),(248,106113677795424),(249,7084274890716094791709),(250,5940563244048148340765),(251,1031424931727171628),(252,130855373971601),(253,12147957804),(255,38388006873146508687351852),(256,124832954641551108868579372),(257,4686036000205548462125),(259,4612122903329330618397),(260,15054254600733059719213),(261,1072085694880660881898079551523),(267,32039854976019254292553746),(269,12550840364),(270,125905088454700),(274,846777585821928937974285901828),(278,37782510824075523948445708),(283,1044961021390094432),(284,8117540265619965067360),(285,869294245227552870),(286,70124486732194070666453036),(287,99516876611628),(288,125905155678252),(289,477902286077384006811692417192),(290,58337681387916815871819928),(291,572025878662586393),(292,125905424130092),(293,12148088997),(294,127558718087212),(295,15369314469),(296,103366240804908),(297,250090486259217874363533697032),(298,999909629873037408),(300,586854006704629012671556395104),(301,8412471993069535789101),(303,36876037982442817329709094),(304,3383639),(308,14020097521898190766125),(313,58035376137028563362807852),(316,38085258972453684080091166),(317,869295345544495252),(318,99135939067030405934293000),(319,96218610196582),(320,7379562421229737779325),(322,102266796032065),(324,100617059360870),(326,37782732329137191678124061),(327,819747502366670951),(328,584378729834503880285938278503),(329,574459795531526292528778248295),(331,10805772439),(332,4787213227572493344786770249383980),(333,8377516670289532498559053301358627),(334,7969898771128894931040),(335,4685936921013142347817),(336,1062181872445643925733201125398),(342,1058455874735947878),(343,1441187618577834029),(344,209530101438186946031186304655764526801279540344782852),(345,475406757854826653752119074841),(346,10330613560681330614297),(348,12987512199334414491673),(352,1441187618577702937),(353,32071479521657768019980447364644864044),(359,130854837215358),(361,96218744381484),(362,102816082649132),(363,869297544769216608),(364,102815814148140),(365,7084369448163374227504),(366,129205167022124),(368,169337005965332),(369,1711436584387715117),(370,837765199679471661),(371,1387138925356883993),(372,105015911309438),(373,2072810),(375,869295345543938076),(376,990902431893364832),(378,4649079464410648657936),(381,8744810659159710703764),(383,131406606360702),(386,106111328632929),(387,855786745417121836),(388,103915325792300),(389,13134568225872584187940),(390,130304812867628),(391,16040050790),(392,131403116503085),(393,130304812818476),(394,16040943742),(395,6936768498718703976492),(396,8707709976289287110700),(397,584362711161498060632718368812),(398,8707709976289286914092),(399,16040452222),(400,8707709976288884260908),(401,11363433064927097757721),(404,869299194305110197),(405,106115691372670),(406,869299194237812780),(407,106115691405438),(408,563007134804385837),(409,1031445275443740825),(412,869298093518168160),(413,131403519107230),(414,131403384602726),(416,15385147564058814668855),(418,4501446958431565561906),(419,325348827401290810495617364372725725077607),(429,10330573032681254363144),(430,2361403943108284235792),(431,130857521430630),(432,262472608100382505166482645008),(433,11879563308),(434,6936801983053942912728492031541269),(437,106114751733804),(438,7121298997547969658976),(439,11879653420),(440,7121285486749086908460),(441,106115154485276),(442,127557107327020),(445,105015642677374),(447,7084346957107299483693),(451,3501387157625706261008083017331778902517055511),(455,1071986469458370604),(456,105015642808446),(457,89464348029142593159110664),(460,869299193969549478),(461,11363649242107258019859),(467,855785096552423587),(472,309515538777264968922904731673),(473,124825059259447725200293910),(474,8458074321168365901028926635286564),(475,15368790057),(480,106115691053182),(481,106115556016156),(482,122058744193150),(483,999920074293911648),(486,103916399665180),(487,106115691176062),(490,1396146123604926483),(494,272377942209205329481682984984),(500,11437445232199628939305),(503,105015911112830),(507,7969822202239789465736),(510,105015911243902),(514,4807478303900491416473818295435305),(517,131407411134566),(518,106115557187612),(520,103916399665196),(521,103916398542876),(523,122606217838688),(524,1387214800518586413),(525,1876070),(526,106115557138476),(527,106115557138460),(528,7969862739586251432032),(529,38388006913697047275544621),(530,130856783429758),(531,139101174472732),(532,103915995889692),(533,69788384751757631529088998571185201156),(534,139100905971740),(535,12148088985),(536,584376615542642758377242869856),(537,14611532742962956738636),(538,9298023808194400591901),(539,9298010295745848385565),(542,107601703342800576914915364),(544,15973466238),(547,125907236102188),(548,3246874684091592286228),(549,14899724414),(550,1783460091014864912),(553,38387195225430408647106607),(558,38083524784860919274651664),(560,15973728382),(564,14966571135),(565,125357748199465),(567,1076488965479981159),(568,14966317153),(570,32039854976023651869237269),(571,67102282895142189979058204),(572,14832738332),(573,16980353052),(574,122058542801022),(575,71636972352447244456501344),(576,1062978718635786366),(578,15571132580),(579,1396149973036736537),(580,12752117886),(584,1071985917890379820),(586,2072796),(587,139101979770924),(588,71334187369106840198938652),(603,130852487938145),(608,15906717740),(609,8456626271),(611,107599010086637867270250537),(612,15237474508084322050083),(613,8518921546351104436268050149515280),(614,1071978769655718014),(616,126038670718712805889253417),(619,10330505474288394600456),(621,972885281919991836),(623,106398090135934631783505989),(624,12618144956902229336089),(625,14094726672420039966767),(626,221505006704002635444163043523211690920945782438002718),(627,130854434562174),(628,128657760387168),(629,1387164214527172649),(630,99135939067030405934293062),(631,102816485285916),(634,217711691915340),(635,855786744947392541),(636,99135754595077822269825032),(637,309517654655852345187675578409),(640,129207985283116),(643,32644834507263268620746793),(648,8744815142966383829173),(649,15705120965),(651,8781645567520584548448),(653,1441205211434975261),(654,130857588367404),(655,1071986467175972960),(657,891805646093008998),(658,6267579042080855584253392135299100),(659,126941195970631135958433804),(661,1071967224045117542),(662,4827787950300406179649483396931681),(663,66800567953581144049655904),(664,1071967225186164832),(665,7121204404911619604625),(667,63144699239007897298174868005056749596),(668,7121289985950198472732),(672,1630311),(674,1387164214527172653),(676,114912724066400),(677,16980123676),(678,623990695951058039654765527085),(679,7121271974300937355292),(680,14027399264),(681,114912455172192),(683,14026940512),(684,941364485729419361),(686,34563842851078566775195744085658894432),(690,8560320693825260920996),(694,8117468220120018092129),(699,6493974569610130817120),(705,14564270176),(706,14563876960),(708,119310501748832),(709,8781713139110066520108),(712,31435871586986662495100969),(713,15237560095721850101786),(716,38388006895661207014055961),(719,63145591211943497157172616468714012716),(723,14832738400),(727,7379517376985113370756),(728,60755643707594021924831328),(732,15906725932),(736,1720444884026663003),(739,1720444883153936415),(740,572010483151200281),(746,14966571105),(748,1414184712981143578),(749,13208337187768711503919),(750,4612172461069388177463),(753,905329638778912864),(756,106390084249003342296588320),(757,122610379333728),(758,122610379268192),(759,122610378874976),(762,122609573568608),(764,65591937322412338755010656),(765,999920078052524128),(766,846777347407683628),(767,999920078052130912),(768,999920077515260000),(769,999917878492004448),(770,990910679237263456),(774,309516143240161262140611960868),(777,124836238139504072373739557),(779,574464933872088024874136838246),(792,1788098380413870109),(793,85837127614242209835155473),(794,4612235516959917588512),(795,16980074540),(800,237500820553798),(802,130857454321766),(805,130855172620390),(813,107598382910851808959569965),(814,15638012006),(815,1715926986922541101),(816,128106594902118),(819,103366240075804),(821,1049464070926041191),(823,442408),(828,83569393999945),(841,4021867644610805334060),(850,38387195130836673389469732),(852,16980025388),(853,15906480172),(855,38085258958970373055692816),(861,980563968215816869713065853022),(863,16040943718),(865,129758144225455),(867,16040452198),(872,89464311009550906924777497),(887,302088503041315439343485354019),(892,15705284704),(893,1720444883154198590),(906,4686035977114931642390),(912,422001316263652179296626350010910594269208),(914,1860055372157902903),(921,990904629641551968),(922,108202919607636518030925865),(924,216056316706820),(926,218255339962372),(928,3911142140323983622172),(930,224852409729028),(931,224853215133712),(932,15237839367831980539974),(934,217706389553168),(935,3481897),(936,3514653),(937,4612172464368526991396),(938,3547417),(939,1052320367690568721614781210665),(940,881503981245039526144649830436),(941,1072075721021270115724938166301),(943,3219725),(944,125907034874009),(947,215507366297616),(948,52174673550995853722001449922404261904),(950,15827531609519291531283),(951,279253417023741977),(952,15237235799160585879571),(953,4612172464368526991401),(954,124825059142337090847719446),(955,126940679326662691903455254),(956,128451984121095870547787811),(958,1254504710997364850692),(959,3252501),(965,26598655675514100539138068),(966,3514649),(967,84628386370166254490329113),(968,3219739),(969,118761014427744),(971,3350811),(972,3416349),(973,180754056774254434499791364105),(975,3547421),(977,231455385731122),(978,21763063050494030152540164),(979,125907236053036),(980,869299193969369241),(981,2892105),(982,3481959),(983,3514697),(984,1396149973036736550),(985,130854165962854),(986,3252519),(987,1787984580960362514),(988,572025878662856733),(991,3449129),(992,37783433332437439970910249),(994,3547433),(995,4686036000204676046893),(998,309521885785527021149855522857),(999,3416365),(1001,3481901),(1002,3547437),(1003,7707625163716305592310036380844048),(1005,38551851406509712621966464366888673377),(1006,3514711),(1007,3416379),(1010,869299194036560032),(1013,22064925534484117701410825),(1014,38386641665464065440514056),(1016,3449143),(1019,3547447),(1020,3383611),(1021,7121289990348714746001),(1023,3547451),(1025,1876169),(1027,4612172439626294001684),(1031,6368991071057130144741433542836228),(1033,3547457),(1034,216061149134924),(1035,2804229396312455528452),(1036,3252549),(1041,129207985578148),(1043,846773498378551340),(1044,1396149973036736534),(1045,1860043277261799497),(1048,217710416576588),(1049,125907840032812),(1050,55617303037778584380014728),(1051,224307486343244),(1053,106115490046105),(1057,37783433354953237272592409),(1059,169328347652115),(1061,562167574122539872643765533257642019012612),(1064,126035128867289459990429732),(1068,13208364209366475808809),(1072,52174774963043871980353569658660691972),(1073,107599010095646715792498733),(1074,3514721),(1075,106115422937269),(1078,3416421),(1079,3449189),(1080,3121509),(1083,3383655),(1086,8560226109437798195336),(1089,2548021),(1091,1071986469458173996),(1092,37782916814578032423903268),(1093,279253417023684628),(1094,1387164214258737197),(1096,7121285486198257819692),(1097,563017030208028722),(1098,106390084249006641032732701),(1101,16980123829),(1103,85838345315541998721253396),(1105,1396148323769245737),(1106,89464237222574612355031048),(1108,37782916796574630708518941),(1114,3137845),(1115,6862760800955838947350),(1119,29319144589005041095122969),(1123,70126146975193350909665413),(1126,14648101932351095078937),(1127,139101174472748),(1130,106115557187628),(1131,103366643449900),(1139,1540282754506366998),(1145,12986944727089064181789),(1146,1396170314471628838),(1147,2072781),(1148,89465565527788645486297129),(1150,71333560175304735185993772),(1151,3416373),(1152,869298094726381664),(1153,208915598770235),(1154,3449141),(1155,269902968419188923580549472274),(1156,3911115109376611991556),(1157,864796144299327633),(1159,1396198901773951026),(1160,169328482099220),(1161,169328750534692),(1162,3481957),(1164,386576056485746841128533113405176614617092),(1165,1031434826929086567),(1166,15385134056558467366949),(1168,3383607),(1169,3800322045599231090729),(1170,31132238197548901095252000),(1172,72237302682620305099563049),(1173,869299193835233324),(1174,12148056108),(1175,477902286077384006810618495020),(1176,1062975420101042345),(1177,100067035111527),(1178,3416445),(1181,12751716454),(1182,169328750534676),(1184,4612172457768638652436),(1186,1387164214124494889),(1187,12953460780),(1188,31132533327438582426968089),(1192,869295343665283174),(1193,1387164214124494893),(1195,1387137825644060713),(1196,10872889493),(1200,869299193029845145),(1202,237500417753110),(1206,3547445),(1207,15369412773),(1209,842266049990410284),(1210,3449175),(1211,129205166456876),(1213,129757741818020),(1214,3383679),(1215,139101174407321),(1216,4706083584322330994627046051708973),(1218,37783433305411993916342304),(1219,4612172457769041264672),(1220,940872212515399634725365858320),(1222,101167352037528),(1223,3911115109377417396240),(1224,130853226463334),(1226,255037713276658311368978759705),(1227,125906699329684),(1230,1540287703919870025),(1232,101716973527080),(1234,106114751668377),(1235,101716168220724),(1237,1031430429889437740),(1240,1071986465028489260),(1241,16040960221),(1242,85838345315523856779345932),(1243,846779546565206060),(1244,16980123692),(1245,31435539694226968511299652),(1247,1941548),(1248,1414200105942573098),(1249,842272647127662636),(1250,106114751733918),(1251,828762947690102886),(1254,3578916077418632683545),(1255,8412287323487399747629),(1256,1058450378654703660),(1257,129208187142246),(1259,106115691405456),(1261,1387138925356941332),(1264,208915598639163),(1265,11879653534),(1266,1711437685778587693),(1267,101167217844372),(1269,103366643703852),(1271,869297544768987180),(1272,56826413396897592673140780),(1273,106114751643692),(1276,846776246687924268),(1278,869298094726135952),(1280,15200513451097743081492),(1284,16980123835),(1286,869297544769233046),(1287,869295345544495148),(1290,3137917),(1291,2072813),(1292,12986944727088527310875),(1293,8670816488141465346092),(1294,3246874684091592319001),(1295,855787295844098092),(1296,8671001142324062609452),(1297,1711436584656273453),(1302,1720444884831969342),(1306,11585104753182225391642),(1307,767541564736506847820750389252),(1308,1540279455770124307),(1309,70124745022643749386526856),(1311,106115020169369),(1315,125356405497893),(1317,4538367472023697268772),(1319,11585127269531094761514),(1321,102816484991020),(1322,208915733127276),(1324,12953460894),(1325,1044945627757355141),(1326,129208187396292),(1328,129757741097004),(1330,229259247788082),(1331,1071986467646193708),(1335,842272647463206956),(1336,139100368404524),(1337,4058747622506749141033),(1339,122607426191521),(1340,869299193029795985),(1341,89464311009554755215458312),(1342,70125815077932806009831520),(1343,89464311135655545251635236),(1345,103366240927788),(1347,11437445230550093021225),(1348,1387141124380270633),(1349,2048761078939802888436120127987728),(1352,16040689766),(1354,274854729019115365489080344615),(1356,11585325460900249296946),(1357,1441187619047448601),(1358,972891882479943776),(1359,15237582618668124799049),(1361,125907840041101),(1362,8191327256760424734816),(1363,36876037968918273344290841),(1364,14966800539),(1365,102263104725047),(1366,12214247475),(1368,106115490029721),(1369,26598323548540835505274888),(1370,20771236197689294323304795451035025424),(1371,1396149973036711961),(1372,10330573015638689914899),(1374,58035376137028564436582444),(1376,3911115109379162546180),(1377,169328482099236),(1378,84628054310743134770888709),(1379,2398342472200047820825),(1380,869299194304798816),(1381,37782916828106975730884644),(1382,855785096552505513),(1383,812120101421584147896101838865),(1384,85837127659278206108901395),(1385,1396146124611698710),(1386,26598323611591230288461832),(1387,32644797613767974040444964),(1388,869297544701935660),(1389,1765446791144415257),(1390,126035128849273411609141289),(1393,7121285486197787639852),(1394,1711437685778554909),(1395,1711436584387567645),(1396,37782732347150489736290345),(1397,7969862734087149789334),(1398,1062960024320213036),(1399,7121271971552024068159),(1400,7416460412974904975462),(1401,4381498184622013556914801528176742),(1405,842272647462830124),(1406,1387141124380196884),(1407,114852565004325091220430866),(1408,1031430429822328980),(1411,7121298999197102243884),(1412,106114550341728),(1413,869299194237763628),(1415,1387138925357015081),(1416,37782916828106975730901028),(1417,11437841569857289994281),(1418,106115691372688),(1419,13422567513),(1420,7121298997546761527392),(1421,1387210946589925417),(1422,127558181585072),(1423,13134644787066249257001),(1424,990902431892947040),(1426,1071986469457920044),(1427,29318849441099861742297108),(1428,869299194305052705),(1431,11437445230550093045801),(1433,14831845404),(1434,1396207697866973234),(1435,208915733127260),(1436,32039338390617948640468996),(1437,102815276302364),(1439,93096623032126379108245529),(1440,7969876229490519842909),(1442,7121298997547969486944),(1443,14966546529),(1445,262472608100405038008898928656),(1446,1572991),(1447,8456552511),(1448,107605761626497342771732516),(1449,2580789),(1451,767566651718205333346030133252),(1453,7121289991997579542672),(1455,4612140932570844381229),(1457,13134563722822712401956),(1458,8560262140434176327816),(1459,13208364209366676987945),(1462,1441187619047579689),(1463,67405584157618780838723720),(1470,90673421170501635002310673),(1471,89464348029135995418124293),(1472,124825391170226766032961571),(1473,11437841569857290018857),(1474,7416419872882147139732),(1477,4685968447862754517065),(1479,3468384220218468253716),(1481,107599010100150317097525289),(1482,1540282755513245715),(1485,13134568225872584024105),(1490,120959769247840),(1491,693303852728149318016837033992),(1492,1783461189855322142),(1494,408356786708674301568382375699105685045252),(1496,95668317397088),(1501,792313665255936879660489957421),(1505,1441187618846269481),(1507,869298094457921684),(1509,1441205211435089949),(1511,173181269458994),(1513,13134568226422339739683),(1514,1765480877145907216),(1517,84628054184644544429195281),(1519,257522660594051107315461201958),(1521,1396148323769114649),(1528,227055057289238),(1529,94905178124557991190716439),(1530,1441187617638129681),(1532,1540300898462081097),(1537,3726688208735562776580),(1542,96725650673923516201844767),(1543,3542139695506580029456),(1547,13134563722822712401961),(1550,572010482949873689),(1551,85837127659277656353087508),(1552,227064117133382),(1557,209460522270756),(1560,37783433336941040000933929),(1562,31132533327438582426968072),(1567,13221798050),(1568,170980367073302),(1569,32644797613773472068378665),(1570,216057726263300),(1578,272378244514438206082985115689),(1584,8707854107422362206348),(1588,1441205211435032607),(1590,9887797121270665052173),(1593,10330613560679719968788),(1597,386607625975242043053318344109611473346572),(1598,3800484176835083935785),(1599,1860043276859023382),(1600,1860043275852242969),(1602,7121289990348245041297),(1605,1387164214258737193),(1616,107598382910851810973032521),(1618,1441205211434917905),(1629,309521886043776935682948923472),(1632,106390084249006641569308697),(1639,114859316620744658996461597),(1641,4612235514213554298921),(1642,762587084164157736837386993668),(1647,1540287703315718166),(1649,3579091739248066953286),(1650,563003285842886726),(1652,792313665255936879660489957424),(1653,520009946601979083047069390682692925489240),(1657,208915598680155),(1658,1724935288642060361),(1659,1711436585126076507),(1664,14020912673430744506413),(1671,109958210052137),(1672,3837386678229071609881),(1680,208915598762029),(1691,107598382910851808959569961),(1697,30829600855720030204313616),(1698,980554900165229994935591510048),(1700,7969822189595405746312),(1702,106398090135933532204769349),(1705,208915598762085),(1714,15839568073),(1724,1950091077801508884),(1729,1720444883153936439),(1737,12148031637),(1739,272378244514564324465945534489),(1747,32040260867454665727688722),(1750,106389051208817216156344337),(1753,463910897484898329),(1754,107598235323386771469148165),(1755,65288783480757152201777297),(1757,11437553339481406758953),(1764,495233748711197223085636001940),(1773,1711436584656314445),(1775,8781713130314444120229),(1778,130857722839145),(1781,84628386437713650757320721),(1783,37783433323401100503883788),(1788,30829600855720030204215300),(1790,4381495701185263034733794614706308),(1793,1878069770264682516),(1794,1396185707433091110),(1801,1720444885033295934),(1806,1607840595865649197),(1807,3984960646211776692265),(1810,1396146123604959251),(1811,14647169680630220079122),(1812,90673421260580225223573545),(1813,4612172460517820334109),(1815,238048227270692),(1816,2398342472200047796249),(1822,1860056473481789490),(1823,89464348029142592689324040),(1824,1860056471669530677),(1825,139104060186811),(1828,11806353092075116109849),(1831,846777347407552660),(1832,1387137825308483604),(1833,824258248618221716),(1837,15637749862),(1838,10604470301),(1840,1842001386934575125),(1842,1860035029313708057),(1843,1400689309610868758),(1847,14832074780),(1851,16980459741),(1852,139100906020908),(1856,15705350341),(1862,2072764),(1880,16980082716),(1881,120960776175637),(1888,905319193217540233),(1896,201762665545732),(1899,1941733),(1900,106114550341785),(1904,130857589080240),(1909,945824577910286286126261682252),(1910,16980345020),(1913,12482699315),(1920,92366024007753),(1921,14056905430107817541668),(1924,89466672332403930195853320),(1926,900812295524974729),(1930,562166742929010381615983158689588224147472),(1942,104466222637083),(1949,12215050385),(1950,886458763716739087169086742566),(1952,846789374177078974685460480016),(1960,309521885859327508243240263716),(1961,125906430894228)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2472573 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa3c10685610759 0x128428a867d0692 0x14d40778b090946 0x9641e986d70a62) (w 0x1664d9800500b2 0x3be2f7847d1611 0x10e41e0801d16ad 0x248425788c50712)) (q (w 0xf7c1bc8a3f11b6 0x1c2c4688025114e 0x1654303864f0f82 0x1bdc00288e50d06) (w 0x1012106c12b11de 0x105c21188db07b6 0x14c446882550352 0x19343728a5906d2))) (q (q (w 0x23644df82311622 0x1a0c09588ef00b2 0x14d428a867b0b2a 0x22b413442118aa2) (w 0x3f43018905082e 0x8444628b330b06 0x1b943288a590bc6 0x2c44298864d11a2)) (q (w 0x26fc28a82310cf6 0x154429a86830b2a 0x4ac477805911b2 0x19ba108ced711d2) (w 0x3cf212ac9111ca2 0x1d212cc7ef10f2 0x108c2a68b110caa 0x239404788d90462)))) (q (q (q (w 0x1a0c2ca8b4d0422 0x23bc76b88e9137e 0x145c46840758256 0x2c44472864f0caa) (w 0x165405c82310422 0x145433d89bf0d06 0x23bc76b88e90a6a 0x3ba134c0750256)) (q (w 0x237c1068077093e 0xf7c1bc82d70a9e 0x3b5c47489bf11a2 0x84413488d900ea) (w 0x836197851081df 0x237c37b87cd01dd 0x144728607041a 0x4ac47785950422))) (q (q (w 0x23a429a8515137e 0x9a446c80751dae 0xa8c13182ac800b 0x1f04235822706a6) (w 0x2fc25a890881df 0x87c11980550772 0xe2421d8a350c32 0x236c32786070616)) (q (w 0x3bc46880250a2e 0x145433d866d11ca 0x1fe449080750a6a 0x21bc45987c5114e) (w 0x238c37b870b115a 0x3b5c47489bf000a 0x1a0c2ca812b11de 0x3be303872480ab))))) (q (q (q (q (w 0x2344012851711b6 0x1d429a85150cf6 0x23a437b870b114e 0x165409588ef1dae) (w 0x6f4599420d8d06 0x120c2478135118a 0x191419b84170872 0x197437284610882)) (q (w 0x154410687c106a6 0x1c2c459881300aa 0x1a0c2ca88df0dee 0x23a429a85150cf6) (w 0x1447180751dae 0x15609588ef137e 0xdfc057855f0539 0x118432283370bd6))) (q (q (w 0x310c2a8865d0dca 0x118420b804b11a2 0x3b5c47489bf0d06 0x139c46d800511c6) (w 0x145433d807500aa 0x2cd2025c5510a6a 0x2b7456582ad0fde 0x4d623582271886)) (q (w 0x9c435e80c51da1 0x34446cb8b8f04de 0x6f400e857f01ee 0x10bc3278607118a) (w 0x2ccc09a88d10a2e 0x118422085bd0872 0x139c46d804b11ca 0x236400288e300aa)))) (q (q (q (w 0x19ec474807504d2 0x26fc28a8ed70cda 0x1a0c2ca812b11de 0x8c458840058a6a) (w 0x1561c884408097 0x2144eb855703d5 0x21bc5a84075886e 0x12ec3b44135920a)) (q (w 0xbfa050c4510142 0x1430186e308d2 0x8361e683ac83d7 0x2a0a108c02902f9) (w 0x364a119c0e70852 0x3ac2134ca6f143e 0x84426d4275885a 0xa1e30b8ed88423))) (q (q (w 0x12ba145c2d507fd 0xdf4257429d8656 0xd0e18a84408553 0x9a21bfc3150d01) (w 0xf0449d42698822 0x101607f84768773 0xc7418c80270101 0x10b603c80908813)) (q (w 0x11ce20981470801 0xa2a23bc30f0849 0xfbc239428b87fa 0x9a621c826888e7) (w 0x96c7608391074d 0x662027c04f026e 0x6660ef80910722 0x13da188c3110791)))))) (q (q (q (q (q (w 0x22cc3ea82fd058e 0xdde1bb83c0874f 0x2421e4c1f11909 0xcac194447d83ca) (w 0x27f40a380908653 0x11e403f817c8947 0x12b41b484a28977 0x1b8a251c1e91592)) (q (w 0x191227bc4ad0bea 0xbfc300435f86be 0x12c41e78a588a17 0xf8420f81e10956) (w 0x7ae0f586048a1b 0x7bc2c481310b61 0x2be0578f0c8263 0x1102288ca590ff5))) (q (q (w 0xdec2ea4535865e 0x27ca2a6c44108c2 0x156e22584ad082e 0x2ccc2c280db0421) (w 0x158e1e789f28423 0xa2c04845718956 0x162617489d08aeb 0x74c04884130515)) (q (w 0x1ea452c41d383be 0x1453e41df895e 0x16362a8865d0a3e 0x28322d2c3db1689) (w 0x20ec58c843701fe 0x2b3458445a987b6 0xf122d5c32b07b2 0x14bc17843c5882e)))) (q (q (q (w 0x7c2318b188a5f 0x16b62c28437003f 0x1222295c52b0771 0xd5c3eb43fd87fa) (w 0x2034456851b1796 0x25841fe80908913 0x5f22d8c32f14f2 0x10b6239828b085a)) (q (w 0x2aa22dac14b02e9 0x105c0ba809107fa 0x18142ff80290aae 0x36c2c284db174a) (w 0x2312014c1e31666 0x16de46c8175801e 0x23622ddc8e30466 0xa42dd45cb8466))) (q (q (w 0x173618f80548b77 0x2e940eb81e70122 0xeb41d483ed0502 0xa0601480e71666) (w 0x23a423582b311c9 0x2442e688da8567 0x6b40eb81e7158e 0xf3446f82b3174a)) (q (w 0x23644628b330502 0x238c1a9802902ea 0x234409588ef0b76 0x105c2f684908053) (w 0x124428e41d7862a 0x144c2a0850483cf 0x2b40f38315061e 0x2e942fd819d03e6))))) (q (q (q (q (w 0x144c355853a815b 0x2a40f383150a2a 0x2e942a8819d03e6 0xba418884068153) (w 0x27c47441f389ce 0xa0605c88d8813f 0x248443688f51725 0x89c15187bb0f7a)) (q (w 0xea632e86448623 0x604188826306bd 0x1a341138ad7061e 0x39740f9431183f6) (w 0xf5c0b78e4f086a 0xc4446d41f381c2 0x7ec04f835303e6 0x238c01488e90502))) (q (q (w 0x12cc28341f38e02 0x7ce0f981668503 0x1af2188c4111579 0x2d9c142435f8cee) (w 0x44c3a3888f06be 0xd643ef87ad07e6 0x38c43f787f306a2 0x1bdc21d8389156e)) (q (w 0x23142db831111be 0x238c0f988e90052 0x1945c94285875e 0x21b455b83bd0dda) (w 0x3dc404880b1242 0x1a3456b8181091e 0x6f4142822706a6 0x238c0f988e9118a)))) (q (q (q (w 0xa6404842858052 0x11041bd839106c6 0xd7e4df830f0a3e 0x144c1b1c5a70ad1) (w 0x180a1f6c5830a2a 0xf440808297082e 0x239413185830aa2 0x1b4214bc8590c76)) (q (w 0x1246020857f174e 0x112c054c6f90151 0x1d543e2849111ca 0x1ad418a82971102) (w 0x124646281bd0882 0xdec048855703cd 0x160c27441e78722 0xc5417f885911ca))) (q (q (w 0x202443b81e70d6a 0x6f42488439091e 0x79c2204391918a 0x44454584f283cf) (w 0x1042bf84d509f2 0x160c05484e88923 0x1d543d784908153 0xd441ac888110fe)) (q (w 0x1944472839110b2 0x79c35a83150152 0x23a446d835f0c0e 0x238c0f988c5037a) (w 0x140ed40a98052 0xacc1d685830a3e 0x139c3d984351b26 0x2a44628701061e))))))) (q (q (q (q (q (q (w 0x7cc2db828511b6 0xa5a0edc02911c6 0x123c21c84410d6a 0x21ac43a88771026) (w 0x76c3288607163e 0xa14054835311b6 0x23a40f988c5037a 0x23ba014c02911c6)) (q (w 0xa40b340a994e2 0xc3c4d8402991a2 0x2bb400280ac83b7 0x120a056c5830aa2) (w 0x11cc2ba41e7882e 0x396c37241f38826 0x269c0904285861e 0xa447480b911b2))) (q (q (w 0x4860ba88e28173 0x39c13942978172 0x399450042738852 0x2bec53784d50186) (w 0x1e6a159c57f01ee 0x44c1f98111064a 0x1fbc3fa87df0f1a 0xe2437b843b156e)) (q (w 0x15fc15988df1c62 0x44e0de80f7052a 0x9cc08980ad11c9 0xa5c46c80a9118a) (w 0xebc05c88e30052 0x2a601482950cde 0x352056c24b0759 0x43408880bd006e)))) (q (q (q (w 0x50c2e78b94806f 0x71c3a3879110b6 0x15fc01b81b515b6 0x11fc340403781ee) (w 0x160c1f68569062a 0xb2c2c7803711ca 0x28d438582c70592 0x24d43c687dd07e6)) (q (w 0x2adc3f787f50fbe 0x237c1c486f70876 0x1a3459980e709de 0x5d446c88c511de) (w 0x238c05488e90172 0x274c77040378052 0xd2c66f830f1cb6 0x24843ee8809091e))) (q (q (w 0x1dda06ac57f0fea 0x2ea40aa86390986 0x434247870b0f5a 0x229c42489750e7a) (w 0x15cc00e87851012 0x148c26a864f1cca 0x1bb41c5838d04c6 0x35455b83bd0dd6)) (q (w 0x15fc0de80f70d1a 0x1ce401e876681ab 0x21343aa8ab90222 0x344400e826f0ae6) (w 0x111430384d50c9e 0x6f407b81810886 0x239426c80d50afe 0x29dc5d2403d918a))))) (q (q (q (q (w 0xa141fe851708c2 0x11fa06ac551061e 0xd2c0bf410d800a 0x3562a8828501aa) (w 0x144a086c5830219 0x140c08686dd062a 0x19a42a880d50a82 0x23bc01b803d0b06)) (q (w 0x2a447480b9118a 0xa54337802911c6 0x17f2014c12b0052 0x231201bc2730852) (w 0x13f4097403d83f6 0x84426d860502ee 0xa40f4858501b6 0x158c25840a99666))) (q (q (w 0x8cc05483eb125e 0x2a601481e90786 0x12b405cc3c513e5 0x7a41e180a90656) (w 0xc3c2c640a98052 0x3724057883481ab 0xe942a781310956 0x107c0f480d907c2)) (q (w 0x107c19784a2821b 0x14a427e80228227 0xf6c26d86050246 0x2ccc0f4858501b6) (w 0x2e9423583308047 0x23a446c88d111de 0x2ccc054802903d2 0xeb401680828247)))) (q (q (q (w 0x18142b485530a92 0xf3c0a5402d8b06 0x239404d81131276 0x23bc46d88c5005a) (w 0x4340bb817d11a2 0x48c20f80e70652 0x23a40f480a91666 0x2c242ad402d8052)) (q (w 0x20e20e832f0516 0x26fc4a3830f1bc9 0xa45cd80a98ee6 0x23a464587e7122a) (w 0x436468803d11b2 0xa641e080630849 0x23a4187858d0dc6 0xd72031c029128e))) (q (q (w 0x38fc0c7809d813a 0x19440ad8a7f0bb6 0x18c303826d18fa 0x1d3c08686830d0a) (w 0x1f843f3892110ee 0x122c47483af1916 0x16144688a470052 0x23bc01e88d9118a)) (q (w 0xf6c05c829c821b 0x23140f7810d11b6 0x387c05440b98052 0x23a41c088d10052) (w 0x109414c83c08153 0x18c18785830862 0x1392031c029128e 0x18c539826d0ca2)))))) (q (q (q (q (q (w 0xdc446f8be31146 0x2a43418685128e 0x1f843f389210e9e 0xe5411582e707d6) (w 0x23a4477802d0052 0x234405c83af020e 0x135c2bf815680c7 0x105c0d540a981ee)) (q (w 0x2c2409c84ad13e6 0x84c16382d307f2 0x24b41d68d930206 0x107404188df0dee) (w 0x2adc1dd843904c6 0xe2445389210ff2 0xebc07b808311be 0x20c46f8903020e))) (q (q (w 0x36cc47241038052 0xf0427b8424821b 0xc3c4df852b0532 0x1fca089c029128e) (w 0x4341dd85510eae 0x1a0c089894704da 0x237c1c480f70206 0x18c46c841d0106)) (q (w 0x23bc468802911d2 0x107419440638172 0x40e5cd893a8107 0x1f9c48a832b11d2) (w 0x291c46c80cd073e 0x234401488db0106 0x1b7c35a8858821b 0x181c46888e50cd6)))) (q (q (q (w 0x1be4302411391d2 0x1b8c18f83151612 0x24ec08985830aa2 0x21dc0868683128e) (w 0x291c066839f0fc2 0x236c195808311b2 0xb401480b900c6 0x11ac3b9406391a2)) (q (w 0xe0470f830f0b1a 0x23a434688d10052 0x188425980b28173 0x1a34113886d09a2) (w 0x12bc1e781048167 0x2baa082c1ef0696 0x4360f785851e76 0xa94086826d0771))) (q (q (w 0xc405987bd020a 0x2bac070809f026e 0xebc05c88d907c2 0x7bc47488d1044e) (w 0x2ce46285850052 0x2ba05cc32b0b51 0x3fc13d81371d82 0xe6457580e1066e)) (q (w 0xcac1ed84af0172 0x7bc2c280b311b6 0x23bc0168029118a 0x1e3405440b380c6) (w 0x1043de87c315ba 0x98c187864a8173 0x136402080b9054e 0x23a411388e508d6))))) (q (q (q (q (w 0xcbc7798ab681ff 0x154c54e41058872 0x105c58480910a2a 0x1104225833d0816) (w 0x160c06a410d8b06 0x30c206ac02901fe 0x21ac49083bb0dd6 0x181c58f826d0ca2)) (q (w 0x23a446880f701aa 0x1f9c48a810281ab 0x1a3446888d901fa 0x35446d832b11d2) (w 0xb447780630166 0x105c23b40ff8052 0xcac1e983cb0202 0x237c37b8cd30052))) (q (q (w 0x35446d80ff10ce 0x23bc03180b3020e 0xa4474802d11a2 0x18e2ab81ea805b) (w 0xa8c153844f0139 0x18c1e0409d8f62 0x1102059c1ef079e 0x296405940d58816)) (q (w 0xb343b440b3879e 0x7a41e184ac81ff 0x44e18f82ce8207 0x2b02091c72510d5) (w 0x472097c6f50de6 0x30c09c81550b2a 0x24d449e83f50e16 0x47637b88ff0fbe)))) (q (q (q (w 0x271425783e51189 0x4c40f788c48263 0xcac2d581308287 0x16141f28db68263) (w 0xf0446281f10297 0xa401684170262 0x105c01680290286 0x15fc0fc88e48263)) (q (w 0xf0417f8131005a 0x107403b41438052 0x41407b8c4082af 0xb414a81430cde) (w 0x50e01481310b7a 0x5d646a82c307fd 0x14c20bfc0f711cd 0x3bc0864181863e))) (q (q (w 0x5d446f817f11ca 0x236417387e104c2 0x27142de892b0206 0xa543378107082e) (w 0xa401681310286 0x103425640ef91d2 0x150421e417583d2 0x1142bf88e5021a)) (q (w 0x245455b83bb02ea 0x254c3f087e71242 0x66c46c83810462 0x19bc07b848b11be) (w 0x2392022c68d052a 0xa5433780f711ce 0x1f845998261174a 0x12b420f88d90a8a)))))))) (q (q (q (q (q (q (q (w 0x2714098804503d2 0xa401685bd082e 0x2ca450e410d91d2 0x26420bfc8d9086e) (w 0xd120d5c33d04fe 0x6ac30381b589aa 0x5fc1ef84af1612 0x19bc1c488e50afe)) (q (w 0x1bdc08683f1052a 0x105c4e280ef008a 0xb409881430b7a 0x2c220bfc8e90052) (w 0x271421b84ad0302 0x4220c0c3f1082e 0xaf401884ff1d66 0x1e1c1dd82630576))) (q (q (w 0x17bc0d583410fde 0x12bc12581ad1612 0x5fc2c1818107be 0x3bc0228389021a) (w 0x23a414a866f01ee 0x105c0168029138a 0xa72018c1430262 0x271401883d90b56)) (q (w 0xc60168029082e 0xa54012814b1189 0xa41e081f1005a 0x3be3b788d8808b) (w 0x2ccc084c13902ed 0x222c3ef80c307ea 0x41446c87ef0ede 0x7c421c83df0936)))) (q (q (q (w 0x237c1c486f70782 0xa5433780f7065e 0x121c4418544820b 0x4361e1854f11b2) (w 0x132c1f985a301fd 0x1bdc3f787f10fbe 0x2c412582ba81ff 0x193c65040b18c02)) (q (w 0x4c647282ad0c0e 0x1da409885831549 0x21bc453866d0ff2 0x169c265870b0a2a) (w 0xefc13180b10b2a 0x3bc20e868d01fe 0x3dc08283c9021a 0x7c437b8389008a))) (q (q (w 0xf0446f89c50126 0x19bc21c832f079e 0xa5447480290062 0xc42254029805a) (w 0x2aa40bc40298052 0xc61b58102805b 0xa6095802911dd 0x20344568ca5039d)) (q (w 0xffa022cc8b120a 0x11446d40b1879a 0x12ec28a404591b2 0x104c0e9858901df) (w 0x22bc68040ff81b6 0x38a43e887d3120a 0x13345a38407058e 0xcc43468651061e))))) (q (q (q (q (w 0x40e174802911d2 0x227c0af801900e1 0x146c1a8898f0316 0x1d444068ca51796) (w 0x1c243f489051496 0x7142d08cf3199e 0x8ac3a9868b0d0a 0x62c0c9859280e3)) (q (w 0xd44375874d1062 0x2f2c28d89450c62 0x22cc409896d194a 0x1a143458071114e) (w 0x1c62d0822b0ea6 0x101c18680dd0dc1 0x13345a38401060e 0x11ac3288977061e))) (q (q (w 0x40c07f80710c9a 0x1c6474802905d2 0x30346528bc31311 0x165c3fc880d115a) (w 0x6e43f089050b3a 0x237c1c186f709d6 0x23a446c822b00e2 0x23a402285b70052)) (q (w 0x2b02022c8e30052 0xc0c263861f002a 0x2eec40587cf10da 0x1c1c67b8ddb0dd2) (w 0x1a3411383531a42 0x10e416380b080e3 0x204c3ea8b6d05fa 0x89c46d80711166)))) (q (q (q (w 0x1c61a9868d1c56 0x1a3403882db11bd 0xa4474803d06a6 0x288a038c04511c6) (w 0xba41e685a1074e 0x2eb2058c68d06a6 0x3766a6857b1b5a 0x372027c587009d)) (q (w 0x542da88e50b2a 0x13c23587590c42 0x9843ea886f10ca 0x22b4458819900c2) (w 0x334c6f788a71166 0x237c21a86f71206 0xf41a9868d0162 0x393c0b7802911d2))) (q (q (w 0x394c10a83d711c6 0x2314022807101c2 0x7ca022c8d111de 0x350c5bf404f8126) (w 0x2f4c30d873d0c0e 0x10fc3a687c510de 0xd441ac88b3115a 0x72c42189030c6a)) (q (w 0x3c2e540718dee 0x206400a84bc8163 0x21b427a8303098e 0x261c405859d0f9e) (w 0x1a3472483b10dd2 0x2c408a8353044e 0x238c01481cb11d2 0xc440d140b1808a)))))) (q (q (q (q (q (w 0x2b2c09f8f1481bb 0x229c37b85a100e2 0x22cc40981b117ea 0x2b9c456886f17a6) (w 0x22b44378bd31c4e 0x2f0c5fa81b10e9a 0x22cc3cf8ad11026 0x1c60e585a115ce)) (q (w 0x5040af8c6d113d 0x1684342868b131e 0x1d7c57388b30f3e 0xae421241038ece) (w 0x1c43288105861e 0x6c45e184390206 0x204c4328a9b17ea 0x237c57388b31162))) (q (q (w 0x41c06e83af0436 0xa446c81cb11d2 0x1a347154071801e 0x238c058807106a6) (w 0x23bc022802911d2 0x74c216404591a2 0x6a4361848280e3 0x236c1f480d508c2)) (q (w 0xc542a6831511be 0x285c38885b30a2a 0x18dc58d87e11242 0x11401488e911b2) (w 0x2c602286a911c6 0x11406ac47b0929 0x29fc5a7848e81bb 0x1f9c482874f101a)))) (q (q (q (w 0xc5427388db111a 0x53450b87111cee 0x89c1a988d91d1a 0x37401481c511d2) (w 0x37647180b1008a 0xbaa081c04504ea 0x6a4241833f016a 0x2494187893b08c2)) (q (w 0x3a3420a88df11b6 0x45618a8460821b 0x1254098ce770baa 0x374058810d02de) (w 0x238c0148103038a 0x57a058c045118a 0xd4c71840dd9432 0xc541bd84408207))) (q (q (w 0xa424a8e770262 0x105446f810311b6 0x236413a86a91d1a 0x2c402288e3001e) (w 0x36c038404591a2 0xfbc25b40b18826 0x43624681cc8207 0x74c0f986d5008d)) (q (w 0x1f40268321057e 0x237c59d8413000e 0x2ec13188290876 0x23141b7877d07aa) (w 0xf446c82950cde 0x1362bd8dac808f 0x11c7158bcb156a 0x204c4b688651222))))) (q (q (q (q (w 0x229c45988b11242 0x85414a866f0e1a 0xf446c8221046a 0x237c20980708177) (w 0x168406d85951206 0x25b4023891080e3 0x1c445388b31242 0xa5433788c50b42)) (q (w 0x23641108235042a 0x15ac44a4071807a 0x2ad43db80a51a8a 0x38ac5e580c915a6) (w 0xafc0238263038a 0x15c33489110283 0x2484409896d10ca 0x229c45988b111ca))) (q (q (w 0x884038870d0176 0xdbc3a98215046a 0x236414a866f118a 0x13c3eb4143807a) (w 0x1fbc674810d0926 0x20541c083b51016 0x1f4003404f99e6 0x104c02782150642)) (q (w 0x1a14341866f1676 0x13e4f088df0d16 0x33a45e5804d0fad 0x136679880b10be) (w 0x380c1da822108e9 0x19bc679804f009a 0x372026c68b0d0a 0x2ad42a1804f8132)))) (q (q (q (w 0x71428d8bcb08ea 0x85411a8221008e 0x1e7c4328ac31222 0x22c4490881312da) (w 0xdbc02688a71166 0xf446c82950cde 0x1360a1868b0d0a 0x10ec04981f311bd)) (q (w 0x33a408684930fae 0x205414a880b0fde 0xe0448e83b481bb 0x184c561414b8d16) (w 0x37445388b312da 0x165c38188310296 0x19bc1c0804d0b42 0x1a1401e88d9052a))) (q (q (w 0xe3a026c1430d16 0x2c423c8515062a 0x34400a89b48297 0x292c3f48ac10ea2) (w 0x3e45694015872e 0x11d41318e030fde 0x8541108907057e 0x237c0a581c5002a)) (q (w 0xdbc4f08cf30e12 0x1a0c14a866f0702 0x19a402b868b0d0a 0x294027401591ca) (w 0x146c5e58475156a 0x8d41108047038a 0x21945618911042a 0x2484409896d0f3e))))))) (q (q (q (q (q (q (w 0x5445388b31162 0x236414a866f118a 0x50c3458685007a 0x2f44834015809a) (w 0x1f7c5618911146a 0x434249404791fe 0x11c40587ef19d2 0x2c440a88df0876)) (q (w 0x16542d085970e06 0x50c342868b002a 0xa543378381118a 0x30aa00ac03d11b2) (w 0x19bc1c0870d0176 0x11e01e88d9052a 0x23fc4568d5301b9 0x165c0388397120a))) (q (q (w 0xe04023859d0b42 0xf446c82950cde 0x8d41108140808f 0x21945618911042a) (w 0x22c4490881312da 0xdbc38688a71166 0xf446c82950cde 0x13646288e500ae)) (q (w 0x1c45a084b31111 0x11c4728587009a 0x236414a866f118a 0x26d2023c64d007a) (w 0x2640a585a118f6 0x124c21d87d711be 0x20546748797021a 0x22b46348cf3106e)))) (q (q (q (w 0x24144908751101a 0x18541cb87e10fd2 0x11c34186850d16 0x19bc46c8381002a) (w 0x5614a88c5007a 0x23a2023c5a10e19 0x238c0228029002a 0x184116401591de)) (q (w 0x270c00380c313e2 0x237c134841114a6 0x19bc1258037040e 0x3c083829511b2) (w 0x54014804506de 0x110200ac8ef11c6 0x1b8c33485591216 0x16cc73b83150dbe))) (q (q (w 0x947468e790e22 0x5450b836f052a 0x2eea00ac0450052 0x22b42ce85971aa6) (w 0xe044828b5f101a 0x279a01bc8d9111a 0x19bc01b89a101b2 0x238c02288ef052a)) (q (w 0x1364748029002a 0x13e21d86f70c69 0x13c46f83cd0159 0x13446281cb01ce) (w 0x23bc337868d006e 0xa5401488e911c6 0x13606a8015008a 0xd9c4f18a7716dd))))) (q (q (q (q (w 0x159c18a86df084a 0x187c34187110a2a 0x15042848b650966 0x15c2c38669028a) (w 0x40c22040618c0e 0x1a0c3888e77062a 0x245403088e50616 0xa543378ac30fce)) (q (w 0x278c77040618462 0x24ec1fd83ef016a 0x5340308e5b061e 0x19ba030c8d91d1a) (w 0x18414a88ef006e 0x54022802911d2 0x236400788c5009a 0xde51d8292801f))) (q (q (w 0x16cc73b85590901 0x242c1a140618e22 0x1c638880611cee 0x266007842f0089) (w 0x1e9426e8a1700e1 0x444639800d0542 0xd2c55b87f50f1a 0x237c56383890876)) (q (w 0x3a3420a857d01ee 0xa54462866f004a 0xa40228099038a 0x36007804d002a) (w 0x1b417984bd0c3d 0x9bc3bc407180d2 0x311439e82c7043e 0x4e406580c5080e)))) (q (q (q (w 0x181c038815f02c6 0x1d343b381051032 0x219454d82c10872 0x237c43788130f3e) (w 0x22bc458834f06ae 0x38ac02784891166 0x23bc34680470b42 0x71414a88c50cde)) (q (w 0x114474809909ba 0x340268029002a 0x186400e82b0809f 0x11dc303864f0616) (w 0x36b415784390b7a 0x19e454d88a91982 0x21bc432842f118a 0x22b445888130eaa))) (q (q (w 0x1a3402385a11166 0xa54472866f11de 0x23a4006804f038a 0x13400a8029008a) (w 0x54c1fc400d801e 0x14fc293400f8602 0x34471401580da 0x19a401b84ae801b)) (q (w 0xddc29c404586f2 0x7841f284270956 0xc7c2ea8424809b 0xdc14981d9009f) (w 0xac1bc8669008a 0xa4006805707ca 0x236c19581de808b 0x21d44b68b0f0832)))))) (q (q (q (q (q (w 0x29fc0c7827880e3 0x24843a7868702b6 0x31f43f087e71c3e 0x8c41c08c8b07ba) (w 0xaa43d480908133 0x2961ed832b1db2 0x2c646d80ad8226 0x137408388d10132)) (q (w 0x23a4006804511b2 0x2d620f8ab08133 0x14441e040bb801a 0x226c04c40cb879e) (w 0x168457440d5801a 0x36406a88ee81b3 0x23a446881a111be 0x26405d800d0052))) (q (q (w 0x48c46f4045808a 0x14e4477840d10c6 0x3872026c607009a 0x4c204cc8e90702) (w 0x1a0c03087110116 0x8c402280990616 0x2364014800d06f2 0x16c446f406191d2)) (q (w 0x21bc456870b0dee 0x23bc34688630b42 0x19bc1bc804d00c2 0x3401488e511a2) (w 0x13647488d9008a 0x113c01f868705e9 0x29cc61a8e1f066a 0x237c058838318fa)))) (q (q (q (w 0x23644728e8d081e 0x23a40268045001a 0x2661b484ae80c3 0x1c6477807110c5) (w 0x1a340f085a10095 0x236447288ef00e2 0x23a402680610ca2 0x116022800d0052)) (q (w 0x32c25489a50955 0x1144bf800c809b 0x3451f804480c3 0x36446f407191a2) (w 0x1c4477850d0342 0x34014804500c2 0x2734213404591d2 0x8c4462866f1d1a))) (q (q (w 0x3401488e911b2 0x67423e4061808a 0x10341fe84ad0896 0x1c9446f8071865e) (w 0x19bc4778ac30fc2 0x2364118860706f2 0x2364561866e8163 0x12a40ce833a8177)) (q (w 0x103429a844b0956 0x1b409740cb865e 0x58c30f870b00d2 0x24143a88915115a) (w 0x6fc06687e90fce 0x2ec346819f0b42 0x181c33788ef118a 0x18405888d90462))))) (q (q (q (q (w 0x23a4022800d0052 0x152c006406191a2 0x5c450488de80d3 0x3447480690462) (w 0x1a603088d9008a 0x184034865102a1 0xf02030c8e911b2 0x226c006406983ca)) (q (w 0x1a4258406d80c2 0x2c620f80698952 0x4e1c4844d0025 0x23a434686070bb9) (w 0xde405885a10cde 0x3403088d107be 0x2c603688ef0052 0x2c446f832f0335))) (q (q (w 0x2c6006806111a2 0x237c264873d0025 0x38945bf834b00e2 0x236c1368ad70076) (w 0x1944113841f0652 0x24a422040139242 0x237c197886711b6 0x21d43e2801301b2)) (q (w 0x1a340588b1f10d6 0xa447488c511de 0x1b40308045001a 0x1161f288d08027) (w 0x2e146a489c5050d 0x18602b86610b0e 0x3400983050051 0x128408483f48027)))) (q (q (q (w 0x10e4594406d8872 0x35603c81728163 0x3661e1836b0a71 0x37618789470a55) (w 0x23bc00989b90019 0x1a40f085708207 0x42620e8666820b 0x230a022c0451189)) (q (w 0xf0c082806906d6 0x4360068013008a 0xdc162831303b5 0x1fbc4878532806f) (w 0xe044a0811d0186 0x36d41378b38823b 0x1fe448a87b107ea 0xe043f087e71242))) (q (q (w 0x30c41a41238c0e 0x1a1434581231222 0x10e437b85a1023a 0xdc72d864d079e) (w 0x13425783c100a2 0xdc33488e5128e 0x251c25783c100a2 0xde4f788df009a)) (q (w 0x3b640ec849f009d 0x19bc012804d006e 0xa4474804511a2 0x231400681030026) (w 0xe4a01bc10d11b2 0x2fc0c487eb06ba 0x20a43d888e508d6 0x37437b88a307ea))))))))) (q (q (q (q (q (q (q (q (w 0x24c49087f90e9e 0x1f843f38c7d11be 0x322c21c832f0782 0x122c4748947095a) (w 0xe040818013001a 0x341e181e111b6 0x194406e404f8026 0x4c00688e908d6)) (q (w 0x9945a7812c80a3 0x1a14345809d04da 0x122c37b88a30e16 0xa42d083810456) (w 0x1d3c3f087f91242 0x322c48288ad0fce 0x3400988e90206 0xc7c1a4409d80a2))) (q (q (w 0x24ec121828f05aa 0x237c19788d5143e 0x4c0068947013a 0x27646d88d9052a) (w 0xdc00683db009e 0x412027c8c511b2 0x2fe009800d0786 0x2fc00680ad0139)) (q (w 0xde01b804f118a 0x13e1e1894700d1 0xb82034c9bf0b15 0x4e406183f516a6) (w 0x2fe03c817902fa 0x26fc18a8ddf0641 0x1e405f84790a2a 0xf0c21c83c10942)))) (q (q (q (w 0x1c446f86f70702 0x122c03440bf928e 0x156415b849880d3 0xa44df86e30dbe) (w 0x3400989470786 0x794048831f00d2 0x9405f892f03aa 0x41c08188d10cde)) (q (w 0x4c00683c3006e 0x1a6009800d009e 0x7540f281130121 0x2fe1958947095a) (w 0xf0c01b810707d6 0x1a414a8013001a 0x376072800680d3 0x4c0068069009d))) (q (q (w 0x4160b2840280d3 0xb843f4878d0569 0x43601280cd11b6 0x432089cb0b11bd) (w 0xdc0148069013a 0x24144568ae6813b 0x40c474822b073e 0x27419581130052)) (q (w 0x1fa43a8815d0272 0x4c086822b073e 0x16840df88e9001a 0x1a406681030052) (w 0x3201bc8d9006e 0x1a600980370212 0xda04ec41d1561 0xda084c013007a))))) (q (q (q (q (w 0x436006801302ae 0x1d3c0bd8b7f1231 0x1fbc3f98799126a 0xe2437b826d150e) (w 0x44c187851c8227 0x364c0fe823f1436 0x237c54180930186 0x107421c832f0782)) (q (w 0x168404188db128e 0x1a1459c4093837e 0x5740bd8b7f0e16 0x21e43cf87c5126a) (w 0xeca089c6f71102 0x14740fa411d81ee 0x2d9c35a8425033a 0x6fc2d081070226))) (q (q (w 0x286c0fe80c304da 0x287c46f41139b26 0x2a0c6c983a10226 0x12b4254808311b6) (w 0x43402880690126 0x23a401481030212 0x4c01b841d128e 0x1a4049893b001a)) (q (w 0x40c01488e900a2 0x4240068013006e 0x24b4507400d821a 0xc2a588e28027) (w 0x273c3374029801a 0x236401488ef001a 0x10040a38a588053 0x152c4774037895a)))) (q (q (q (w 0x146006800311c6 0x7841ed858715e5 0x254784406981b6 0xd2c52c8303016e) (w 0x2f42ec8439095e 0xa6c27180190efa 0x237c1c188070b8e 0x1fe4118883b081a)) (q (w 0x1f143ea88a712fa 0x7841ed81071166 0x2794456886f1a6e 0x12d4474868d001a) (w 0x239423584c71a6e 0x1a3400188e300d2 0x236c456886f163e 0x2794459896d161e))) (q (q (w 0xb4200cc8e9001a 0x14841818301069a 0x6c32a88170a1e 0xcc42a287c9070a) (w 0xe6c05380670406 0x25b43ea8019118a 0x8c400689e51166 0xa0200cc8e90d1a)) (q (w 0x161401184db155a 0x46451b401b91d2 0x24843a7803b114a 0x141c3f087e70972) (w 0x236c55683eb161e 0xa5446c868d0462 0x5d2011c8c50082 0x237c45284630696)))))) (q (q (q (q (q (w 0x387c43a83830f8a 0x1dc2033c68d163e 0x37e42c780ed018e 0x2f4c1a687411a86) (w 0xec15388a5182e 0x1f843f3874f122a 0x141c4ab84b9096a 0x1a3402580410462)) (q (w 0x5d41a588a48097 0x237c43a84630f8a 0x12c3768383098e 0x10401183af00ce) (w 0x2394235801b118a 0x640f48b33174a 0xa4006800311c6 0x236402888e90d1a))) (q (q (w 0x26042a08a5a8033 0x5200dc66900ae 0xfd44308155096a 0xc2c435886f0ff2) (w 0x1bf447486070092 0x2f3c4304015801a 0x34400a868f0d0e 0x2394327803313b6)) (q (w 0x6411883e50036 0x23a408b86070256 0xde446c83830dfa 0x114400188e311a2) (w 0x2cfa00ac00d0cde 0x19bc00a88c5023e 0x237c47481170c0e 0xc4718e8d081e)))) (q (q (q (w 0x5646c88ef001a 0x23a40068607023d 0x203c22a874c8037 0x3c39e8b7d0592) (w 0x21d43fc84c90faa 0x23a41188b9b10d6 0x3441c1800d0dfa 0x1bbc40b400f8192)) (q (w 0x3904435402389ba 0x3c34780230c3a 0x6c57e80d10192 0x3437e86070462) (w 0x21d200dc8e90ca2 0x8c45cd800f1af2 0x170c0da400f91d2 0x5400d88e50af6))) (q (q (w 0x181c46f86fd0706 0x3a340958117081e 0x23a4006800311c6 0x5647788d90032) (w 0x212c39e86bb0b81 0x23a4304860b1806 0x19ba00dc97d001a 0x5447488d90f8e)) (q (w 0x106400f4023801a 0x236c17881ef0b0a 0x25b41918b0f118a 0x21d42ca85a111be) (w 0x238c58f87c1001e 0x1bc4474868d0006 0x2b92007c295001a 0x7e00688e90cbe))))) (q (q (q (q (w 0x14c2aa84b310f9 0x254430f864d08d6 0x236c00f86ed1596 0x21bc1918b0f118a) (w 0x168445988ad12da 0x3400188e315ca 0x3c474868d0462 0x1e4c548858c803f)) (q (w 0xce2c281ef0053 0x2f543d88a950e4d 0x2df460b85bd102a 0x22ec49089150bfe) (w 0x16542cd85a30fa2 0x13ec09a87e10fce 0x23a43468231161e 0x10da024c00d0de2))) (q (q (w 0x12e41d85a908c6 0x2c842c2846b0091 0x12c46d84230b2a 0x3c38088e903de) (w 0x6400a8023003e 0x3400188e311b2 0x3cc09d87748093 0x9dc0d784590322)) (q (w 0x20c41a687b5131e 0x196c15388a51b4e 0x11ac0208bd3182e 0x166c2d18b2111ca) (w 0x22b45be870b0b2a 0x24843a787d3122a 0x3f43f087e7120a 0x3c00f8049118a)))) (q (q (q (w 0x8c400188e30046 0x23a434688d90032 0x3e00680150de2 0x238a00ac4271075) (w 0x3c0068003016a 0x238c44d800e8033 0x234200fc00d0006 0xc471800f147e)) (q (w 0x2844744023801a 0x2d8c0708185001a 0x27c5be86211596 0x3c1f08023044e) (w 0x1fe4346800311c6 0x21bc45987d5114e 0x16843788709115a 0x7c477800d11d2))) (q (q (w 0x170c26f40238032 0x1884094804991ca 0x236c113809f0f82 0x21bc43280230cde) (w 0x229c45688b104c2 0x1a3437885a10e12 0x23a400c801f11de 0x3400188e3001e)) (q (w 0xe5409e88ee8033 0xc471800f003f 0x107c03b4023801a 0x3c006800311c6) (w 0x170c08e85c88097 0x14600680650afa 0x229c130857d09c1 0xd45624053801a))))))) (q (q (q (q (q (q (w 0x206c304861f097a 0x11646f58747131e 0x15f42e480f708ae 0x1954028878510d6) (w 0xd64748227001a 0x9842be84e10019 0x20545ea85c880a3 0x1eec435803b16c6)) (q (w 0x33dc2ce803500a2 0x2f1c46d80530e0a 0x107c025822701ce 0x231400188e3001e) (w 0x1bc4474868d0032 0x32001c00d0046 0x23140118003048e 0x77423440038032))) (q (q (w 0x160c00ccba50bf6 0x342a881ed00b2 0x3201ac003001e 0x28fc007404b969a) (w 0x1740d2806280a3 0xeac0578021168a 0x384575813701c6 0x7bc1f080510b0a)) (q (w 0x12c007800d118a 0x11a41e340518006 0x7a45998ba480a7 0x1f042ca801880af) (w 0x154400686f111d2 0x12c01a88d10b06 0xa200cc0230006 0x12c2c180190bc6)))) (q (q (q (w 0x119c02940198006 0x1c5446f803713ae 0x236c0bb813901ee 0x7a420f8b3301ce) (w 0x144011800d05de 0xa600780030096 0x237c1c487a30855 0xf7c337807705ae)) (q (w 0x12c3788003052a 0x193c00e800d001e 0x64472860700a2 0x7601488e90046) (w 0x216406086b71b4d 0x13242bf84d509f2 0x219c43b87af11be 0x236c43588730b36))) (q (q (w 0x26c0208b1f0f82 0x181c327801d11a2 0x14400686f111d2 0x3c00c88e50096) (w 0x1ea00ec0230052 0x214201ac3df0476 0x213442287550152 0x21d43aa80a880a7)) (q (w 0x16602084c70f9a 0x168c25a8f030e15 0x18241a68f4080bb 0x164452803b00a6) (w 0x15fc02080b901ee 0x34378822700ba 0x2bba029c8e90d1a 0x1fe415288610696))))) (q (q (q (q (w 0x1c2c56e88a70f7a 0x1bc4113805d0082 0x219c46f868d001a 0xa24131825b0012) (w 0x271c6c9827b131a 0x14c46d83d3020e 0x11ac60b80510052 0x234401184c70dda)) (q (w 0xc025801d006a 0x23a400c88e5001e 0x1db445889e480b3 0x166c60180c501e2) (w 0x2f4c3768b3900b2 0x89c02e84c7182e 0x23a4346800d0de2 0x96c004886711be))) (q (q (w 0xf4c4e38d9304f6 0x11ac02988db020e 0x12c00e803511a2 0x644728029001e) (w 0x1572004c02300a2 0x1f14152834b0bf2 0x89c2b4800910ea 0x8461f804111d2)) (q (w 0x2c24131825b004e 0x364c13d898d0512 0x236c1e98107138e 0xd4468846b00a6) (w 0x644728029001e 0x12c00e802300a2 0x21c402c40038006 0x1a3400185950e16)))) (q (q (q (w 0x3401186f111d2 0x2673383be8007 0xf0c46a8aab0edd 0x1dba007c003001a) (w 0x2a9a00cca1d0162 0x181c1c0800d0de2 0x7646c88c511d2 0x1b2010c6bf1361)) (q (w 0x1452011c93d0186 0x237c4bb89d706ea 0x1fbc47f87df0046 0x7a421c84b1090e) (w 0x15fc00c8b330062 0x239400e8e5b001e 0xc1b7800d0de2 0x3e46c8381118a))) (q (q (w 0x55c00789bf03d9 0x3e00181670cde 0x14ba00cc5b90041 0x3200ec3e503de) (w 0x23a430383891c7a 0x17fc0d484688043 0x4b2011c585001a 0xe24138826f179e)) (q (w 0x1c2c342868b04be 0x8445380230b2a 0x10e400686f10c0e 0xe241b781ef095e) (w 0x3641f289ef11be 0x1452010c8e90006 0x19bc47280210032 0x16140f78793003a)))))) (q (q (q (q (q (w 0x3e0018167001e 0x2d3200cc1e30421 0x62007c00d001e 0x2d1200cc0030786) (w 0x1aac040401d8842 0x8fc16983170632 0x2e940038b0903e2 0x10741288057128e)) (q (w 0x3e00788d08043 0x235423189b7160d 0x9e00182328047 0x2402014c0f901f5) (w 0x60c1ae403587d6 0xc5ed8253021e 0x8ac1cf87e90f1a 0x18ca025c0cd11d2))) (q (q (w 0x14660f835d0376 0xa9c193857f0095 0xe7c3f3874f0726 0x231447280cd0082) (w 0x3c115846b0916 0xa5401a404b91d2 0xf0c01ac395001e 0xe4a029c04b0006)) (q (w 0x25f43a788ad012e 0x26543f087e7120a 0x14c46f891308a2 0x11ac006816711b6) (w 0x239402088e90456 0x1802029c00f118a 0x118c58a8557005a 0x14c016c947095a)))) (q (q (q (w 0x12c59983c303d2 0x86c46c404b8006 0x166001804b00a7 0x1e341fa814f0221) (w 0x2adc3f787f50fbe 0x1042bf80f70fda 0x16446f84510712 0x9c472801311b6)) (q (w 0xc02588d9007a 0x340b386f1001e 0xc46a8034804f 0x1dba01ac00300a6) (w 0x1452025c00d08a2 0x1437184090cfe 0x842a8808d0b4e 0x12c46c841d128e))) (q (q (w 0x231446d803511be 0x860138003001a 0x1ad409280730c71 0x1a0c25986e30ad2) (w 0x181c3288b9b0c3a 0x160c14a8b21174a 0x23e201ac5510456 0x9ac259850500a2)) (q (w 0x18e431d861d09a6 0x193432e86b50c0e 0x16540028b1d0dc6 0x122c4a38551006a) (w 0x1d443f088770b06 0x1f9c48a874f0fd2 0x23a411580cd073e 0x8c46f800f118a))))) (q (q (q (q (w 0x9c010801311b2 0x8601380570006 0xcb200ec3db0039 0x1a2c02e402393ae) (w 0x81433b812c804f 0x1ac70288a30e4e 0x155c01188df08a2 0xc2ff86050b7a)) (q (w 0x24841c0800d0de2 0x322c3f0897d0ff2 0x2e0c4bb403591d2 0x814096404b865a) (w 0x11440358e051146 0x1454342804b11be 0x9c01a85951622 0x1bc4523846b11ca))) (q (q (w 0x24841c08793001a 0x236c64587e10ff2 0x161404e88d903de 0x3c001802102ce) (w 0x4430e403591d2 0x181c328826d0086 0x245401a84dd0066 0x1f843f389210e9e)) (q (w 0x41c47488db1916 0xc04e8a4711b2 0x251c00e8021001e 0x3e01085850006) (w 0x3c59982f10031 0x3e0068b4d0042 0x4614486c70751 0x660be807d11ad)))) (q (q (q (w 0x3bb200ec9770a29 0x8623d80030786 0x129c58a846d01a9 0x1f412e4033928e) (w 0xb744f58319104e 0x237c01ac515137e 0xa54523806f128e 0x7841e180db0976)) (q (w 0x3c00688d90006 0x10c06c88d08087 0xc01e88ef11b6 0xca021c021118a) (w 0x7841ed889101b6 0x231402180030786 0x11e400e88de8067 0xc46d80ab00de))) (q (q (w 0x8ac1ca800f001a 0x41418e401d91d2 0x27cc4eb809105aa 0x10e1e181d503ca) (w 0xf0c4fc8a53000d 0x199c46c404b81ce 0x7600183c3003a 0x2ac23c89470069)) (q (w 0xc1e1800f001a 0xc03788df052a 0x8ac1ca800f001a 0x237a01ac8db11d2) (w 0x236446d804b053e 0x34474801d006a 0x2bfa00ec8ef0006 0x14941008847114e)))))))) (q (q (q (w 0x114403781ff0b2e 0x5b45ad403591be 0x16e416e831d00f2 0x251c1e1801901de) (w 0x644df80428033 0xd400ccb3b01ba 0xcc00e815711b2 0x3c00688e90006)) (q (w 0x9400ec8ef11b6 0x3c2e1800c806b 0x8ac46689448097 0x144c03f8c6080a3) (w 0x11ac00189bf0a2a 0x3bac45a805080a7 0x1bc447486851062 0x3c2ce8597001a))) (q (w 0x237c71788c080af 0x14c33689771dd6 0x4c46c822b0096 0x34378800311d2) (w 0x165c2ca801d006a 0x29c00f0b3a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,309516445471616162499169460265),(1,1867821),(2,15906611296),(4,314466089676518454971567751190),(5,1072094158763418292297222430761),(6,1867902),(7,1867872),(8,110513200947302),(9,106115154485292),(10,1139516820878991388),(12,106115421798428),(13,68626019973874115366440877122750922756),(14,1135032463376433180),(15,12953493628),(16,139103523315740),(17,869297543158300716),(18,1499176),(19,309521885896220988144657661981),(20,2029349032384151027716),(21,106115154387097),(22,544751954893163745227267473436),(23,4095375366388906606596),(24,7121298989296262676508),(25,125357277806616),(26,1135032463375269916),(27,7121298999747730997276),(29,89464347776934416151158801),(30,12147064856),(33,8707732500334132953116),(34,106115287547928),(35,1711436585126076445),(36,106398090599823535680225349),(37,1867871),(38,869298094524801150),(39,869295891608338460),(40,14648101958739508404249),(41,623990695692555912548631420956),(42,130854166061182),(43,4624698907589394345407875654164505),(48,60755643707602818353496166),(56,869297544231895068),(58,2810171597497765808160822266333699582630141981),(60,79724055724060),(64,918813498284212253),(66,918811848412078109),(67,732891939128613180793608806417),(68,222654191878160),(71,71637009173873398717079648),(76,869299194036609184),(81,99135754527523827993550865),(82,869295345074643070),(86,106115154255998),(89,7969862739584237944928),(93,169336870600740),(95,7121289989795602595868),(101,869297544768765980),(107,122058542399599),(108,869287647083069468),(109,10268876828),(110,10872856604),(111,869298094457921632),(114,10000310300),(115,12147925020),(119,8633922991196878503964),(127,6899906526420276707356),(138,15772401790),(144,12886147125),(147,38388006895683750492110877),(149,2072672),(153,534850550051423518200377278596),(164,1031423831880024196),(166,7084401006900702191645),(171,106115019145256),(172,125908041408556),(173,11437445226701668032534),(180,85222151528476),(181,15385147560757058314265),(186,7121298999197236461596),(195,1031445275443667077),(198,38388006895662306861228057),(202,563000534916046868),(203,129207985676457),(220,563000534916046884),(224,57430765657768960929833112),(232,2089325893007990769185987915644944),(235,8670974138864884252716),(238,106113677910112),(240,106113677860892),(243,552179293008115110560371032160),(244,106113677393948),(245,65289668965008935197327456),(247,106113677860960),(251,1031424931727171628),(253,12147957804),(260,15054254600733059719213),(261,1072085694880660881898079551523),(262,842272647127662620),(267,32039854976019254292553746),(270,125905088454700),(274,846777585821928937974285901828),(283,1044961021390094432),(284,8117540265619965067360),(286,70124486732194070666453036),(288,125905155678252),(289,477902286077384006811692417192),(290,58337681387916815871819928),(291,572025878662586393),(292,125905424130092),(293,12148088997),(294,127558718087212),(295,15369314469),(298,169328347815956),(300,125732122626598014443511846),(304,3383639),(314,16980025372),(317,869295345544495252),(318,99135939067030405934293000),(326,37782732329137191678124061),(328,584378729834503880285938278503),(363,869297544769216608),(364,102815814148140),(366,129205167022124),(369,1711436584387715117),(370,837765199679471661),(371,1387138925356883993),(372,105015911309438),(381,8744810659159710703764),(388,103915325792300),(394,16040943742),(396,8707709976289287110700),(397,584362711161498060632718368812),(398,8707709976289286914092),(399,16040452222),(400,8707709976288884260908),(405,106115691372670),(406,869299194237812780),(407,106115691405438),(409,1031445275443740825),(412,869298093518168160),(419,325348827401290810495617364372725725077607),(429,10330573032681254363144),(432,262472608100382505166482645008),(433,972890232608424032),(434,6936801983053942912728492031541269),(437,106114751733804),(438,7121298997547969658976),(440,7121285486749086908460),(441,106115154485276),(447,129758144053374),(451,3501387157625706261008083017331778902517055511),(475,15368790057),(480,106115691053182),(481,106115556016156),(482,869295344067788896),(490,1396146123604926483),(507,7969822202239789465736),(514,67102282895142189979082780),(518,106115557187612),(523,122606217838688),(525,1876070),(526,106115557138476),(527,106115557138460),(530,130856783429758),(531,139101174472732),(537,14611532742962956738636),(544,15973466238),(547,125907236102188),(548,3246874684091592286228),(550,1783460091014864912),(553,38387195225430408647106607),(558,38083524784860919274651664),(560,15973728382),(564,14966571135),(565,125357748199465),(567,1076488965479981159),(568,14966317153),(578,15571132580),(580,1039907415510543502591996002333),(586,2072796),(587,139101979770924),(608,15906717740),(612,15237474508084322050083),(627,130854434562174),(630,99135939067030405934293062),(636,99135754595077822269825032),(640,129207985283116),(645,72241435226220261983371360),(653,1441205211434975261),(662,4827787950300406179649483396931681),(667,63144699239007897298174868005056749596),(672,1630311),(677,16980123676),(683,14026940512),(690,8560320693825260920996),(694,8117468220120018092129),(699,6493974569610130817120),(706,14563876960),(712,31435871586986662495100969),(716,38388006895661207014055961),(719,63145591211943497157172616468714012716),(722,7121298996998213673056),(723,14832738400),(726,23020881125210968030803609652477788288901766815773),(727,7379517376985113370756),(739,1720444883153936415),(740,572010483151200281),(742,12282355838),(756,106390084249003342296588320),(764,65591937322412338755010656),(767,999920078052130912),(768,999920077515260000),(770,990910679237263456),(774,309516143240161262140611960868),(792,1788098380413870109),(800,237500820553798),(823,442408),(828,83569393999945),(841,4021867644610805334060),(850,38387195130836673389469732),(852,16980025388),(855,38085258958970373055692816),(893,1720444883154198590),(912,422001316263652179296626350010910594269208),(921,990904629641551968),(922,108202919607636518030925865),(924,216056316706820),(926,218255339962372),(930,224852409729028),(931,224853215133712),(932,15237839367831980539974),(934,217706389553168),(935,3481897),(936,3514653),(937,4612172464368526991396),(941,1072075721021270115724938166301),(944,125907034874009),(947,215507366297616),(959,3252501),(965,26598655675514100539138068),(966,3514649),(967,84628386370166254490329113),(969,118761014427744),(972,3416349),(979,125907236053036),(981,2892105),(983,3514697),(988,572025878662856733),(991,3449129),(994,3547433),(1005,38551851406509712621966464366888673377),(1007,3416379),(1010,869299194036560032),(1019,3547447),(1020,3383611),(1023,3547451),(1025,1876169),(1031,6368991071057130144741433542836228),(1033,3547457),(1034,216061149134924),(1041,129207985578148),(1045,1860043277261799497),(1048,217710416576588),(1049,125907840032812),(1051,224307486343244),(1053,106115490046105),(1074,3514721),(1083,3383655),(1091,1071986469458173996),(1096,7121285486198257819692),(1097,563017030208028722),(1115,6862760800955838947350),(1119,29319144589005041095122969),(1123,70126146975193350909665413),(1127,139101174472748),(1130,106115557187628),(1145,12986944727089064181789),(1147,2072781),(1150,71333560175304735185993772),(1151,3416373),(1154,3449141),(1156,3911115109376611991556),(1160,169328482099220),(1161,169328750534692),(1165,1031434826929086567),(1168,3383607),(1169,3800322045599231090729),(1170,31132238197548901095252000),(1176,1062975420101042345),(1177,100067035111527),(1178,3416445),(1182,169328750534676),(1187,12953460780),(1188,31132533327438582426968089),(1196,10872889493),(1200,869299193029845145),(1202,237500417753110),(1206,3547445),(1207,15369412773),(1209,842266049990410284),(1213,129757741818020),(1214,3383679),(1218,37783433305411993916342304),(1223,3911115109377417396240),(1227,125906699329684),(1230,1540287703919870025),(1237,1031430429889437740),(1244,16980123692),(1245,31435539694226968511299652),(1247,1941548),(1248,1414200105942573098),(1256,1058450378654703660),(1259,106115691405456),(1264,208915598639163),(1290,3137917),(1291,2072813),(1296,8671001142324062609452),(1302,1720444884831969342),(1308,1540279455770124307),(1319,11585127269531094761514),(1322,208915733127276),(1324,12953460894),(1326,129208187396292),(1328,129757741097004),(1330,229259247788082),(1331,1071986467646193708),(1341,89464311009554755215458312),(1347,11437445230550093021225),(1348,1387141124380270633),(1356,11585325460900249296946),(1359,15237582618668124799049),(1361,125907840041101),(1369,26598323548540835505274888),(1377,169328482099236),(1383,812120101421584147896101838865),(1386,26598323611591230288461832),(1388,869297544701935660),(1393,7121285486197787639852),(1394,1711437685778554909),(1400,7416460412974904975462),(1406,1387141124380196884),(1408,1031430429822328980),(1412,106114550341728),(1415,1387138925357015081),(1417,11437841569857289994281),(1418,106115691372688),(1419,13422567513),(1426,1071986469457920044),(1427,29318849441099861742297108),(1431,11437445230550093045801),(1433,14831845404),(1435,208915733127260),(1442,7121298997547969486944),(1445,262472608100405038008898928656),(1446,1572991),(1472,124825391170226766032961571),(1477,4685968447862754517065),(1496,95668317397088),(1501,792313665255936879660489957421),(1519,257522660594051107315461201958),(1528,227055057289238),(1529,94905178124557991190716439),(1532,1540300898462081097),(1543,3542139695506580029456),(1550,572010482949873689),(1552,227064117133382),(1562,31132533327438582426968072),(1578,272378244514438206082985115689),(1599,1860043276859023382),(1600,1860043275852242969),(1605,1387164214258737193),(1629,309521886043776935682948923472),(1642,762587084164157736837386993668),(1649,3579091739248066953286),(1650,563003285842886726),(1653,520009946601979083047069390682692925489240),(1657,208915598680155),(1658,1724935288642060361),(1671,109958210052137),(1680,208915598762029),(1714,15839568073),(1729,1720444883153936439),(1737,12148031637),(1753,463910897484898329),(1757,11437553339481406758953),(1790,4381495701185263034733794614706308),(1801,1720444885033295934),(1824,1860056471669530677),(1825,139104060186811),(1832,1387137825308483604),(1833,824258248618221716),(1840,1842001386934575125),(1847,14832074780),(1851,16980459741),(1856,15705350341),(1862,2072764),(1899,1941733),(1900,106114550341785),(1920,92366024007753),(1942,104466222637083),(1960,309521885859327508243240263716),(1961,125906430894228)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2472573 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x14c3a9804b00ad 0x4c46c822b0066 0x23a401a8003003a 0x100c0b4831c8097) (w 0x3bc4a380dd05b2 0x118c4e880430786 0xc029c3c30087 0x6e446f8003137e)) (q (w 0x4c02bc8d90456 0xd4474801d0006 0x3904006404b8096 0x23a441880510fc2) (w 0x14402188de80a3 0xcc1e186830d0a 0x23a401a804b0c0e 0x2364007859d0b2e))) (q (q (w 0x1d4c001801d0026 0x2364115804b0ca2 0xd4001801d0026 0xd4009805711d2) (w 0x23bc00e800311d2 0x760068b4d0042 0x2d340ab800f031a 0x860068003007a)) (q (w 0xffc24b82dd0a29 0x30742e488df0872 0x1074007802111de 0x236c01e800d169a) (w 0x15ec67540218006 0x25cc4ac806111ca 0xc1b5800f11aa 0x237a019c00d169a)))) (q (q (q (w 0x231446880331b06 0x219464582e7008a 0x22cc458897d12da 0x1bc42d08ae5114e) (w 0x345a6801d001e 0x26e4477403391d2 0xcc5a68003006b 0x236c006802111b2)) (q (w 0x1bc42d088928067 0x3400e800f11de 0xe0447480330c0e 0xc4dc802111b2) (w 0x8646d800d169a 0x7400785990069 0x4c46c80250456 0x23a4001800d169a))) (q (q (w 0x4476c40338042 0xf6c2c38af1026e 0x22cc4b6839d0186 0x237c1c1800f15ca) (w 0x94115801d15c6 0x345a6801311b2 0x3902008c8e90006 0x239423580270036)) (q (w 0x34445386fd0022 0x22cc4b6839d0192 0x237c1c1800f15ca 0x8ac01988c515c6) (w 0x236400e88e9004a 0x345a680210026 0x345a680350006 0x166400640118006))))) (q (q (q (q (w 0x23a4115801d001e 0x141408d83ca8037 0x3c0d685e50a7a 0x161c0068b4d07b6) (w 0x224472088de804f 0x170c3dc8439004e 0x12cc45386070a82 0x8ac2d086f11ea2)) (q (w 0x2b94458886511d2 0x6c462800f003a 0x2d3400988d9004a 0x840088003001a) (w 0x22c413088650092 0x16845728f51114e 0x8ac00e800f0de2 0x8400988d9004a))) (q (q (w 0x23a4001800d169a 0x26e45a6400f8022 0x3c477800d0006 0xa006c6110007) (w 0x26ac001400f9006 0x4e4cb80028023 0xa00dc0e7083e 0x106c001401d8ec2)) (q (w 0x9e26280028043 0xa019c6650005 0x18ac00140358c5a 0x10e3138002807b) (w 0xa022c4cf0005 0x3425f40498d46 0x14633180028097 0xa02bc2570005)))) (q (q (q (w 0x1a5400140598c52 0x186006869280bb 0xa031caa30005 0x288400140659066) (w 0x1a6740800280cf 0xa035c97b0005 0x25bc001406d9aca 0x1ce0c3800280df)) (q (w 0xa03bc3330005 0x564001407b888e 0x36006859e80fb 0xa03fc7a70005) (w 0x29740014083843a 0x24648d8002811b 0xa049c8c70005 0x12140014095832e))) (q (q (w 0x26e1278002812f 0xa04ec2fb0005 0x934001409f8482 0x29e53080028143) (w 0xa054ced70005 0x7dc00140ab8492 0x2c65808002815f 0xa05ac5650005)) (q (w 0x3d4c00140b7846e 0x2f641180028173 0xa060c9310005 0x52400140c5876e) (w 0xe280800281ab 0x37602280e50ad9 0x22c2ab837d03d5 0xc26080a68117)))))) (q (q (q (q (q (w 0xfdc2d781328007 0x24c03a40e380e6 0xde405b8339168a 0x103401b407587ca) (w 0xc003409388c6 0xda001c02700fe 0x1c41978037894a 0x1b4046809c81cb)) (q (w 0x144013858701b6 0x129c2028a58804f 0x1340f0846308e2 0x394026405187b6) (w 0x264052404d881a 0x23f2046c32b07b6 0xafa04ccb09094a 0xc6403c893300b6))) (q (q (w 0x1ec0558321008a 0xde400783c3137e 0x285467940458042 0x2ac021405b8df6) (w 0x29604d809680f7 0x24d459b838714a9 0x2446088b90ffe 0x16c378857b145a)) (q (w 0xcc052400988a2 0x6400488de80b7 0x261c0800f11ca 0x84052c2230d49) (w 0x236c468826d0012 0x3c47788d911ca 0x2fe2004c02100b6 0x239457288a704c2)))) (q (q (q (w 0x84007800911de 0x1e2a072c54b0013 0x3a3420788df08a2 0x6fc00788e50b02) (w 0x236446288db019a 0x26e2072c00901ca 0x302076c54b117e 0x285c1bc88f70fb6)) (q (w 0xf94010800f0066 0x34401f880e81df 0x1f7c3a78e5114f6 0x36ec3f787f311fe) (w 0x233c46f822308a2 0x3a341c08427081e 0x3c47288db11a2 0x2407288d901de))) (q (q (w 0xa5401240098042 0x19c28a40e58012 0x374003406780ca 0x6dc4b68cd481bb) (w 0x22cc00b82190a86 0x6540dc8ce3130a 0x19c06e859513c2 0x237c26a85c308a6)) (q (w 0x26fc4a380530786 0x23942c088ef0de2 0xebc33788c5001e 0x1e1c3c740178042) (w 0x2394337801702d6 0xebc00788ef118a 0x1d1a00bc00911b2 0x22b4153820904d6))))) (q (q (q (q (w 0x24140e481b70e9e 0x88c1cf8ab30fce 0x14fc48440538042 0x37425981fd1376) (w 0x19e01084d50ada 0x261429f854306c1 0x1adc033859519c6 0x170c5c58ce50d72)) (q (w 0x30c06380cf09aa 0x16040208f0100a6 0x2314472866f0de2 0x241d7800f11de) (w 0x19ba029c02101ca 0x14c46288e5117e 0xebc00788d9002e 0x1ffc54c40178012))) (q (q (w 0x384c03c88c1063a 0x237c21c8b150706 0x7841e18019094e 0x26fc4a386f107b6) (w 0x70c0d98b4a8033 0x16840938ce319ca 0x2e2c35c86b70032 0x3c042bd84d50b86)) (q (w 0x3c46c88ef11ca 0x103402840198042 0x14e54f802080a3 0x2b3c4c78cf50b8d) (w 0x170c26a80531042 0x845c586b70d72 0x167429f8cba80a7 0x339402940678d22)))) (q (q (q (w 0x1bc42e1806709aa 0x6cc22d40538042 0x237c02887b9024e 0x19c40a880100a6) (w 0x2e2c67286b90d6e 0x3c042bd84d50b86 0x23bc472866f0de2 0x3c24580170032)) (q (w 0x840728009075e 0x109c45f88ce802f 0x2394076866e8033 0xebc00788c511b2) (w 0x82028c0170012 0x183c10540539056 0x1d9a033c02104ce 0x324407873908aa))) (q (q (w 0x19c57e838301a2 0x1ffc0298821159e 0xe0c229864112da 0x103c46788df0446) (w 0x13542e18e8d002a 0x2394337857b1e02 0x3c028802b11b2 0x8400b8009075e)) (q (w 0xfac01980448013 0xcc03d4015809e 0x13e1e180be802f 0x1c420680370195) (w 0xc541a340378656 0xcc1bc84af0a5a 0x146010800f07ca 0x144296831f1db1))))))) (q (q (q (q (q (q (w 0x3c1f2803306f2 0x23f412140518042 0xd2029c32f11aa 0x2f401ac0a900d2) (w 0x2342038c21500cf 0x2400a805b1292 0x231400788e511b2 0x112200ac02111b6)) (q (w 0x236c00a80cd037e 0x231400788e50cf2 0x24027401591b2 0x2fcc088404f802a) (w 0x20da03dc1b706b6 0xbb4385859d0b2e 0x201422f83f3059a 0xd3403d87470112))) (q (q (w 0x1d3c456803b0556 0x1f9c48287f90f1a 0xe0c37b87e10fd2 0xdc11188df1226) (w 0x23bc004848b009e 0x343c1d788d90cf2 0x239400a80250082 0xde01088c5001e)) (q (w 0x237c0ae88d51e59 0x2b543c383830f32 0x3340df88bf0f1e 0xcac02080370b42) (w 0x231433c8015004a 0x3c47288d90012 0x2994190401591de 0xf0459780790fde)))) (q (q (q (w 0x26fc4a384ad0872 0xde01083810786 0x2e04490802902b5 0x1f8401c803f069a) (w 0x2c3c61a859111be 0x78401b804d0446 0x236c136800f11ca 0x18fa01bc021015a)) (q (w 0x267426a85bd01ae 0x84136826110ee 0x12c26a84f0809b 0x3243a2881b04fa) (w 0x3152025c02101a2 0xfcc017c02f09aa 0x113459787ef0fbe 0x229c385804b007e))) (q (q (w 0x3442d083811042 0x12e01086f70192 0x844908b130099 0x1342bd804a809b) (w 0x85410c805311be 0xe043188911072e 0x2394780803711b6 0x2b402888d1001e)) (q (w 0x2447788d9002a 0x12e0108947137e 0x12c026c04d0fc1 0x239478088db0702) (w 0x2b402888d1001e 0x8400488d9002a 0x32417b81608097 0x2e0439e870b027e))))) (q (q (q (q (w 0x63c22e874d0dee 0x1d44456815b150e 0xe401f834d1242 0x16443f087e9120a) (w 0x12c1118b0f186a 0x3c0413680370b42 0x236c028838111a2 0x23644728015015a)) (q (w 0x24007848b11de 0xc5473b40158042 0x234401983790dbe 0x3c47288d90032) (w 0x12540048a170e26 0x1345874037802a 0x3bc4688f010706 0x239446d8037118a))) (q (q (w 0x390c46f89b9001e 0x23640048015142e 0x6446240378042 0x1c4c01b8025015a) (w 0x5446c88e5142e 0x2342004c009001e 0x2c5402240159b66 0x155c01980d90062)) (q (w 0xcc03a401980fa 0x20418d40318256 0x8f405b8557057a 0x6401583e50156) (w 0x251c4df803300fa 0x161404540198042 0x142a01bc5a5162a 0x155c06086e5000a)))) (q (q (q (w 0xf943f283790782 0x302002c1ef0066 0x5d44eb85570152 0x3dc2bf88b706f2) (w 0x8400788e509aa 0xfe46d88c50012 0xb9c3f08c810041 0x231400788e5007e)) (q (w 0x239400a88d911b6 0x8446d88c5001e 0x7a41e1802c802b 0x14642a3402d9666) (w 0x13e4279803b1082 0x13243d7874f1cc2 0x2a243f087e90fce 0x7a4020809311be))) (q (q (w 0x84111857f09aa 0xa9c07a81d08077 0x1ebc3a7810f0146 0xe7c3f487e70f1a) (w 0xb4111803b1566 0x343c24584d50afe 0x3c47280250082 0x231446c80090042)) (q (w 0x303c35a8734805b 0x13cc29e85190dc6 0x6ec43b87af09f2 0x2b543f087e9035e) (w 0x2b6446f8383127a 0x33402089bf128e 0xee010857f09aa 0xa9c28c826b181d)))))) (q (q (q (q (q (w 0x1ebc3a784f909e6 0x1fa43f381af0376 0xec11182551566 0x10468784d50afe) (w 0x2400788e5004a 0x236401688c5019a 0x235404c403b8042 0xe0c10a88df06e2)) (q (w 0x26fc2bf8ad51566 0x3c47280250082 0x6b446c88c5019a 0xfe00481dd14b2) (w 0xfc111857f1565 0x94020803b035a 0x2314066800f11ca 0x54012c8d9005a))) (q (q (w 0x69c4b08dfc802b 0x181423485570352 0x1cc0f7800f0bfe 0xb62c280db1666) (w 0x3440648219005d 0x1f7c48889131382 0x36ec22887ef11fe 0xc62017c0210702)) (q (w 0x23fc16e8397042a 0x2cbc53387ef08de 0x10e423284670aae 0x237c196802311aa) (w 0x251c4688f01005e 0x3c4728019137e 0xb446d838103de 0x29446840198042)))) (q (q (q (w 0x3c47280190062 0x236400a802d11b6 0xda00cc0210012 0xb42d681ef128e) (w 0x7bc007812b1076 0x641ed802b0012 0x85404b4015802a 0x3dc5f887e10176)) (q (w 0x15fc4688033118a 0x3c4728db309aa 0x9401088db118a 0x221c0eb80768033) (w 0x1e4c28a8315084a 0x26fc0f785850166 0x18f430780288047 0xe4490887702b6))) (q (q (w 0x13543f08355069a 0x8c5878591186a 0x144688f0104da 0x8446d800f11ca) (w 0x6400a88d90012 0x5400c81ef011a 0x2600d80058012 0x19a00ac01d0009)) (q (w 0x234401980050496 0x231400788e51b66 0x6600a88db0042 0x231200dc0630109) (w 0x1400c8373048e 0x1400e8005003e 0x7e0378e52803b 0x1e1408580c30161))))) (q (q (q (q (w 0x16040df804118fe 0xdcc33788c511ca 0xf2c07583af001e 0x7400283d30656) (w 0x2b2011c0210032 0x7600c8023003a 0x15da011c00f11c9 0x37c58a849d093e)) (q (w 0x9600e80050032 0x180405a86db0bf1 0x1400c83d30bfe 0x159c01e4029803a) (w 0x9ec5848029011e 0x35403780070506 0x16f438e8a4f058e 0x18f431f86ed0ade))) (q (q (w 0x3c3fc826110ee 0x237c1d7866f0ca6 0x7400c83d305ae 0xa601084d5000a) (w 0xae00280b10031 0x941b681c1095d 0x16402486d7010a 0xac1d18d93007a)) (q (w 0xa441084f90966 0x10432983d30022 0x7400280df118a 0x19bc14a800f00be) (w 0xa60108019075e 0x1400c83d30489 0xf4c00d8010805b 0x1d22008c0050032)))) (q (q (q (w 0x6e002801907a6 0x16401286d70059 0xac1d1803d0022 0x6c41084f90966) (w 0x3c02f802904c6 0x23140208653052a 0x6406f83af0cde 0x8426a801d000a)) (q (w 0x15c074827a8023 0x2400c80050022 0x8c462857f0046 0xf2c1e281008013) (w 0x6400283d30656 0x1600a8009003a 0x39c1064009969a 0x5610782e48023))) (q (q (w 0x236200cc7210041 0x308200dc0050242 0xcc01a401d89aa 0x2344012c24b012a) (w 0x2082015c01b0053 0x1a42788115003a 0x2a4037803d0966 0x8400484d50036)) (q (w 0x23940158041018a 0x8a004c8c5001e 0x2646280090afe 0x14471401b820e) (w 0x26fc00b88d0803b 0x8bc51c80d2802f 0x98447f8ac31222 0x2eec3bf88091016)))))))) (q (q (q (q (q (q (w 0x6c6908ce50866 0xd94488402385c6 0x22cc130896d1586 0x239426a8023114e) (w 0x5c01388d90cde 0x24010801b003a 0x241403883968047 0x19bc01983810912)) (q (w 0x5c01188d911a2 0x24458b4017803a 0x84004801711a2 0x9b407f88da802f) (w 0x1ba437b863d11be 0x240628b4d001a 0x62006c0050042 0x236c00ccac30432))) (q (q (w 0x1f1429b88df01fe 0x22044b687f70ffe 0x6c0628b4d001a 0x62006c0050012) (w 0x86411240198036 0x237c306893d0452 0x1f1400c88db01fe 0x22cc490826112da)) (q (w 0x1354672800d114e 0x239447180c5169a 0x24010801b0006 0x1eac2f4400d800a) (w 0x1c24379806109da 0x662d081c5008e 0x204c3ad83510a35 0x16fc2e280191166)))) (q (q (q (w 0x340e2828d09aa 0x238c062800311ca 0x2592001c0050042 0x9ac1e8800b01d6) (w 0x239426a8bdf04c6 0x237c1c088db05d2 0x238c06280010706 0x60028021169a)) (q (w 0x161c005c05d0139 0x2364001800100da 0x1b2000c009002e 0x42bc8b170016) (w 0x241424489be8003 0xcc04d89110086 0x238c46c88d10cde 0x27c0414003800a))) (q (q (w 0x25640018b270017 0x30c06d88d911c6 0x600280090002 0x38446883e30171) (w 0x237c03780108007 0x7ec47180291246 0x3600280090042 0x23ca008c01f0011)) (q (w 0x23941ea82170af6 0x1a4417c806d02c6 0x11c15186830d12 0x1e6449a87bf10ca) (w 0x202c40688111242 0x146c2d081c51012 0x4446d826d001a 0x7ec01480c506a6))))) (q (q (q (q (w 0x8400080e111c6 0x1aa000c0050012 0xc543408e8d0612 0x2d3424a8e77142e) (w 0x36002800111de 0x340a683fb0881 0x39bc73b83150d02 0x2d347468495142e)) (q (w 0x36002800111de 0x5e00088ef04ea 0x32000c00111dd 0x4a001c0090006) (w 0x236c49288df082a 0x238c0e280030022 0x38400b80010d52 0x240028021001a))) (q (q (w 0x42c280e28003 0xe00283e70012 0x221c5d886d30c09 0x42c280af0142) (w 0x2c92006c00900ba 0xc2d38515062a 0x29c02d800f169a 0xe00280010152)) (q (w 0x1fc28a855f0019 0x29c001800700ca 0x105c11c40038152 0xb7c2af81151762) (w 0x1c01e821300d2 0x2a45a680010b0a 0x1ca003c0050012 0x42c2800700d6)))) (q (q (q (w 0xd8a003c0090152 0x42c2851500d2 0x15400a400d8012 0x3418a84e70d02) (w 0x1400180a9169a 0x164413188db000e 0x3c04001835317be 0x239426a805b11a2)) (q (w 0x8446c88e3001e 0x21c3574003800a 0x110c222863f0c7a 0x23fc12c88770e9e) (w 0x244413687e10fce 0x23945a684d511c6 0x360028021001e 0x24001800b12b1))) (q (q (w 0x30c00688d88017 0xc02d8f0111a2 0x36010800f11ca 0xdfc28a85cd0e65) (w 0x15840548007041e 0x345ef88db04c6 0x2c02d88d11e02 0x400788e509aa)) (q (w 0x256446c88e3169a 0x1401080090006 0x118416f81e68007 0xc541bf82910882) (w 0x1ac01e807700d2 0x94008858500de 0xc07080a9169a 0x2401080050002)))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h30 h56 h58 h59 h60 h64 h73 h105 h107 h109 h120 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u43 := (R (R (R Z4144 u60 60) u107 107) u124 124)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u42 := (R u106 Z2117 106)
  have good : Claims4 f s2472573 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3608,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u1 Z817 1),(R (R Z1496 u89 89) u125 125),(R Z2485 u128 128)⟩,⟨⟨(R Z295 u69 69),Z3792,(R Z295 u69 69),(R Z295 u69 69)⟩,Z952,Z1598,(R (R Z2748 u113 113) u125 125)⟩,⟨(R (R (R Z541 u67 67) u73 73) u107 107),(R Z1101 u30 30),Z1861,Z3158⟩,⟨(R u7 Z707 7),(R u57 Z1239 57),Z2241,Z3417⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3652,(R u65 Z64 65),(R u65 Z64 65)⟩,Z873,Z1539,(R Z2567 u58 58)⟩,⟨⟨(R u7 Z342 7),Z3861,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z991 u28 28),Z1638,(R u120 Z2790 120)⟩,⟨Z581,Z1128,(R u37 Z1912 37),(R (R Z3233 u59 59) u64 64)⟩,⟨(R u71 Z745 71),Z1328,Z2345,Z3460⟩⟩,⟨⟨⟨Z161,Z3696,Z161,Z161⟩,Z897,Z1557,(R Z2620 u59 59)⟩,⟨⟨(R Z410 u41 41),Z3886,(R Z410 u41 41),(R Z410 u41 41)⟩,Z1020,(R u106 Z1749 106),(R u120 Z2834 120)⟩,⟨Z609,(R u71 Z1171 71),Z2026,Z3324⟩,⟨Z772,Z1372,Z2385,Z3512⟩⟩,⟨⟨⟨Z247,Z3760,Z247,Z247⟩,Z916,Z1579,Z2683⟩,⟨⟨(R u106 Z482 106),Z4063,(R u106 Z482 106),(R u106 Z482 106)⟩,Z1064,Z1822,(R u120 Z2908 120)⟩,⟨(R Z677 u30 30),Z1210,(R u106 (R u105 Z2150 105) 106),Z3375⟩,⟨Z796,Z1432,Z2457,Z3563⟩⟩⟩,⟨⟨⟨⟨Z35,Z3614,Z35,Z35⟩,(R u1 Z828 1),Z1527,(R u57 Z2493 57)⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3821,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z961,Z1605,Z2762⟩,⟨(R Z567 u28 28),Z1107,Z1868,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨(R u7 Z716 7),(R u57 Z1248 57),Z2267,Z3434⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3658,(R u65 Z68 65),(R u65 Z68 65)⟩,Z878,Z1543,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u71 Z362 71),Z3874,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z995 u28 28),(R Z1654 u128 128),(R u120 Z2794 120)⟩,⟨Z589,(R u7 Z1137 7),(R u101 Z1932 101),Z3257⟩,⟨(R u71 Z751 71),(R (R Z1337 u89 89) u122 122),(R u106 Z2367 106),Z3469⟩⟩,⟨⟨⟨Z179,Z3721,Z179,Z179⟩,Z903,Z1562,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z446,(R (R Z3977 u60 60) u124 124),Z446,Z446⟩,Z1025,Z1754,(R u120 Z2841 120)⟩,⟨(R (R (R Z647 u69 69) u73 73) u109 109),Z1177,Z2048,Z3331⟩,⟨Z776,(R (R Z1389 u89 89) u123 123),(R u43 Z2394 43),Z3521⟩⟩,⟨⟨⟨Z264,Z3764,Z264,Z264⟩,Z922,Z1583,(R u120 Z2692 120)⟩,⟨⟨(R u106 Z486 106),(R (R Z4155 u60 60) u124 124),(R u106 Z486 106),(R u106 Z486 106)⟩,Z1076,Z1833,(R u57 Z2923 57)⟩,⟨Z683,(R u120 Z1217 120),(R (R u106 Z2169 106) u122 122),Z3385⟩,⟨Z800,(R Z1443 u124 124),(R Z2461 u64 64),Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3618,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u65 Z849 65),Z1531,Z2541⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3830,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R Z968 u67 67),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2773⟩,⟨(R Z571 u28 28),Z1116,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨(R u7 Z723 7),(R u57 Z1254 57),(R u37 Z2291 37),Z3443⟩⟩,⟨⟨⟨Z141,Z3665,Z141,Z141⟩,Z882,Z1547,Z2600⟩,⟨⟨(R u71 Z367 71),Z3878,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1004,(R Z1658 u128 128),Z2799⟩,⟨Z595,(R u7 Z1146 7),(R u101 Z1937 101),(R (R Z3262 u123 123) u128 128)⟩,⟨Z761,Z1352,Z2371,Z3488⟩⟩,⟨⟨⟨Z184,Z3745,Z184,Z184⟩,Z907,Z1566,Z2651⟩,⟨⟨Z457,(R (R Z3996 u60 60) u124 124),Z457,Z457⟩,(R Z1049 u5 5),(R Z1761 u97 97),(R u120 Z2886 120)⟩,⟨Z654,Z1187,(R u120 Z2054 120),Z3337⟩,⟨Z782,(R (R Z1393 u89 89) u123 123),Z2418,Z3530⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3780,(R Z270 u5 5),(R Z270 u5 5)⟩,Z935,Z1588,(R u37 Z2706 37)⟩,⟨⟨(R u43 Z497 43),(R (R Z4166 u60 60) u124 124),(R u43 Z497 43),(R u43 Z497 43)⟩,Z1086,Z1842,(R u57 Z3106 57)⟩,⟨Z697,Z1222,(R (R u43 (R Z2193 u41 41) 43) u59 59),Z3395⟩,⟨Z804,Z1447,Z2466,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3635,(R u1 Z44 1),(R u1 Z44 1)⟩,Z866,Z1535,(R Z2562 u58 58)⟩,⟨⟨(R u7 Z337 7),Z3839,(R u7 Z337 7),(R u7 Z337 7)⟩,Z974,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u120 Z2783 120)⟩,⟨Z576,Z1124,(R u37 Z1906 37),(R (R Z3210 u122 122) u128 128)⟩,⟨(R u71 Z736 71),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2333,Z3452⟩⟩,⟨⟨⟨Z157,Z3674,Z157,Z157⟩,Z891,Z1553,(R Z2615 u59 59)⟩,⟨⟨Z386,Z3882,Z386,Z386⟩,Z1013,Z1728,Z2824⟩,⟨Z599,(R u71 Z1163 71),(R u101 Z1941 101),Z3319⟩,⟨Z768,(R (R Z1364 u28 28) u59 59),Z2375,Z3506⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3756,(R Z188 u67 67),(R Z188 u67 67)⟩,Z912,Z1572,Z2676⟩,⟨⟨Z478,(R (R Z4031 u60 60) u124 124),Z478,Z478⟩,Z1054,(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107),(R u120 Z2901 120)⟩,⟨Z670,Z1199,(R Z2059 u103 103),Z3351⟩,⟨Z790,Z1425,Z2435,Z3547⟩⟩,⟨⟨⟨Z287,Z3786,Z287,Z287⟩,Z945,Z1592,Z2722⟩,⟨(R u43 Z509 43),Z1095,Z1848,(R u57 Z3116 57)⟩,⟨Z702,(R u120 Z1226 120),Z2223,Z3408⟩,⟨Z809,(R Z1472 u30 30),Z2479,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3610,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u1 Z819 1),(R Z1497 u125 125),(R Z2486 u128 128)⟩,⟨⟨(R Z296 u69 69),Z3809,(R Z296 u69 69),(R Z296 u69 69)⟩,Z954,Z1600,Z2753⟩,⟨(R (R (R Z543 u67 67) u73 73) u107 107),(R Z1102 u30 30),Z1865,Z3166⟩,⟨(R u7 Z710 7),(R u57 Z1242 57),(R u106 Z2260 106),Z3424⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3653,(R u65 Z65 65),(R u65 Z65 65)⟩,Z875,Z1540,Z2579⟩,⟨⟨(R u7 Z343 7),Z3866,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z992 u28 28),Z1644,(R u120 Z2791 120)⟩,⟨Z582,Z1129,(R u37 Z1913 37),(R (R Z3234 u59 59) u64 64)⟩,⟨(R u71 Z746 71),Z1331,Z2349,Z3463⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3716,(R Z163 u3 3),(R Z163 u3 3)⟩,Z899,Z1558,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z440,Z3940,Z440,Z440⟩,Z1021,Z1750,(R u120 Z2836 120)⟩,⟨(R Z621 u5 5),(R u71 Z1172 71),Z2029,Z3325⟩,⟨Z773,Z1373,(R u43 Z2388 43),Z3514⟩⟩,⟨⟨⟨Z258,Z3761,Z258,Z258⟩,Z917,Z1580,(R u120 Z2685 120)⟩,⟨⟨Z483,(R (R Z4076 u60 60) u124 124),Z483,Z483⟩,Z1067,Z1825,(R (R u120 Z2909 120) u128 128)⟩,⟨(R Z678 u30 30),(R u120 Z1212 120),(R u106 (R u105 Z2152 105) 106),Z3380⟩,⟨Z797,Z1434,(R Z2458 u64 64),Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3615,(R u1 Z36 1),(R u1 Z36 1)⟩,Z833,Z1528,(R u57 Z2497 57)⟩,⟨⟨(R u71 Z320 71),Z3823,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z964 u67 67),Z1606,Z2770⟩,⟨Z568,Z1109,Z1869,(R (R Z3183 u30 30) u58 58)⟩,⟨(R u7 Z719 7),(R u57 Z1250 57),(R (R Z2274 u107 107) u124 124),Z3436⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3660,(R u65 Z69 65),(R u65 Z69 65)⟩,Z879,Z1544,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u71 Z364 71),Z3875,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z996 u28 28),(R Z1655 u128 128),(R u120 Z2795 120)⟩,⟨Z591,(R u7 Z1139 7),(R u101 Z1933 101),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨Z754,(R (R Z1338 u89 89) u122 122),(R u106 Z2368 106),Z3477⟩⟩,⟨⟨⟨Z180,Z3722,Z180,Z180⟩,Z904,Z1563,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z451,Z3983,Z451,Z451⟩,Z1028,(R u106 Z1755 106),Z2843⟩,⟨(R (R (R Z651 u69 69) u73 73) u109 109),Z1182,(R u120 Z2049 120),Z3333⟩,⟨Z777,(R (R Z1390 u89 89) u123 123),(R u43 Z2395 43),Z3524⟩⟩,⟨⟨⟨Z265,Z3775,Z265,Z265⟩,Z924,Z1584,(R Z2697 u124 124)⟩,⟨⟨Z493,Z4156,Z493,Z493⟩,Z1077,Z1837,(R u57 Z2925 57)⟩,⟨Z685,Z1219,(R u43 Z2177 43),Z3386⟩,⟨Z801,(R Z1444 u124 124),Z2462,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3619,(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R Z859 u89 89) u113 113),Z1532,Z2548⟩,⟨⟨Z334,Z3833,Z334,Z334⟩,(R Z969 u67 67),(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z2776 u56 56)⟩,⟨(R Z572 u28 28),Z1120,(R u101 Z1892 101),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨(R u7 Z725 7),Z1256,(R Z2299 u41 41),Z3445⟩⟩,⟨⟨⟨Z154,Z3666,Z154,Z154⟩,Z883,Z1548,Z2601⟩,⟨⟨(R u71 Z368 71),Z3879,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1005,Z1712,Z2804⟩,⟨Z596,(R u7 Z1148 7),(R u101 Z1938 101),(R (R Z3263 u123 123) u125 125)⟩,⟨Z762,Z1353,(R u106 Z2372 106),Z3500⟩⟩,⟨⟨⟨Z185,Z3746,Z185,Z185⟩,Z908,Z1568,Z2657⟩,⟨⟨(R Z462 u42 42),Z3997,(R Z462 u42 42),(R Z462 u42 42)⟩,Z1050,Z1765,(R u120 Z2891 120)⟩,⟨Z657,Z1193,Z2055,Z3338⟩,⟨Z785,Z1421,(R (R (R Z2429 u103 103) u107 107) u109 109),Z3531⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3782,(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z938 u3 3),Z1589,(R u37 Z2710 37)⟩,⟨Z499,Z1088,Z1843,(R u57 Z3110 57)⟩,⟨Z699,(R u120 Z1223 120),(R (R u43 (R Z2194 u41 41) 43) u59 59),Z3397⟩,⟨Z805,(R Z1469 u30 30),Z2468,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3641,(R u1 Z45 1),(R u1 Z45 1)⟩,Z868,Z1536,(R Z2563 u58 58)⟩,⟨⟨(R u7 Z339 7),Z3840,(R u7 Z339 7),(R u7 Z339 7)⟩,Z977,Z1633,Z2784⟩,⟨Z577,Z1125,(R u37 Z1907 37),Z3211⟩,⟨(R u71 Z739 71),(R (R Z1312 u28 28) u58 58),Z2339,Z3454⟩⟩,⟨⟨⟨Z158,Z3689,Z158,Z158⟩,Z892,Z1554,(R Z2616 u59 59)⟩,⟨⟨(R u1 Z389 1),Z3883,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1017,Z1731,(R (R Z2829 u39 39) u56 56)⟩,⟨Z600,(R u71 Z1165 71),Z1957,Z3321⟩,⟨Z769,(R (R Z1365 u28 28) u59 59),(R Z2379 u109 109),Z3508⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3757,(R Z189 u67 67),(R Z189 u67 67)⟩,Z913,Z1574,Z2677⟩,⟨⟨(R u106 Z479 106),(R (R Z4047 u60 60) u124 124),(R u106 Z479 106),(R u106 Z479 106)⟩,Z1056,(R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107),(R u120 Z2904 120)⟩,⟨(R Z673 u30 30),(R Z1205 u56 56),(R u106 (R u105 Z2144 105) 106),Z3353⟩,⟨Z791,Z1426,Z2437,Z3550⟩⟩,⟨⟨⟨Z288,Z3787,Z288,Z288⟩,Z947,Z1594,(R u101 Z2729 101)⟩,⟨(R u43 Z512 43),(R Z1097 u30 30),Z1849,(R u57 Z3117 57)⟩,⟨Z703,(R u120 Z1227 120),(R u43 Z2228 43),Z3410⟩,⟨Z810,Z1475,(R Z2482 u128 128),Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3611,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u1 Z823 1),(R (R Z1498 u89 89) u125 125),(R Z2487 u128 128)⟩,⟨⟨(R Z298 u69 69),Z3816,(R Z298 u69 69),(R Z298 u69 69)⟩,Z956,Z1603,Z2758⟩,⟨(R (R (R Z545 u67 67) u73 73) u107 107),Z1103,Z1866,(R (R Z3179 u58 58) u64 64)⟩,⟨(R u7 Z713 7),(R u57 Z1244 57),(R u106 Z2262 106),Z3432⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3654,(R u65 Z66 65),(R u65 Z66 65)⟩,Z876,Z1541,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u7 Z344 7),Z3868,(R u7 Z344 7),(R u7 Z344 7)⟩,Z993,Z1649,(R u120 Z2792 120)⟩,⟨Z583,(R u7 Z1132 7),(R u37 Z1915 37),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u71 Z748 71),(R Z1335 u89 89),(R Z2351 u42 42),Z3465⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3718,(R Z164 u3 3),(R Z164 u3 3)⟩,Z901,Z1559,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z441,(R (R Z3957 u60 60) u124 124),Z441,Z441⟩,Z1022,(R u106 Z1752 106),(R u120 Z2837 120)⟩,⟨(R Z625 u5 5),(R u71 Z1174 71),(R (R Z2034 u39 39) u56 56),Z3327⟩,⟨Z774,Z1384,(R u43 Z2389 43),Z3515⟩⟩,⟨⟨⟨Z261,Z3762,Z261,Z261⟩,Z919,Z1581,(R u120 Z2686 120)⟩,⟨⟨(R u106 Z484 106),(R (R Z4111 u60 60) u124 124),(R u106 Z484 106),(R u106 Z484 106)⟩,(R Z1070 u69 69),Z1828,(R (R u120 Z2910 120) u128 128)⟩,⟨Z680,Z1213,(R u106 Z2158 106),Z3382⟩,⟨Z798,Z1437,(R Z2459 u64 64),Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3616,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u65 Z840 65),Z1529,(R u57 Z2499 57)⟩,⟨⟨(R u71 Z321 71),Z3824,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z966 u67 67),Z1614,Z2771⟩,⟨(R Z569 u28 28),Z1111,Z1870,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨(R u7 Z720 7),(R u57 Z1251 57),(R u37 Z2278 37),Z3437⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3661,(R u65 Z71 65),(R u65 Z71 65)⟩,Z880,Z1545,(R Z2593 u122 122)⟩,⟨⟨(R u71 Z365 71),Z3876,(R u71 Z365 71),(R u71 Z365 71)⟩,Z999,(R Z1656 u128 128),Z2796⟩,⟨Z593,(R u7 Z1143 7),(R u101 Z1934 101),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨Z758,(R (R Z1339 u89 89) u122 122),Z2369,Z3483⟩⟩,⟨⟨⟨Z181,Z3724,Z181,Z181⟩,Z905,Z1564,Z2647⟩,⟨⟨Z452,Z3987,Z452,Z452⟩,Z1032,(R u106 Z1756 106),Z2850⟩,⟨Z652,Z1183,(R u120 Z2051 120),Z3334⟩,⟨Z778,(R (R Z1391 u89 89) u123 123),(R u43 Z2401 43),Z3525⟩⟩,⟨⟨⟨Z267,Z3776,Z267,Z267⟩,Z926,Z1585,Z2700⟩,⟨⟨Z494,(R (R Z4159 u60 60) u124 124),Z494,Z494⟩,Z1080,Z1839,(R u57 Z2927 57)⟩,⟨Z687,Z1220,(R u43 Z2188 43),Z3388⟩,⟨Z802,(R Z1445 u124 124),Z2463,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3620,(R u1 Z42 1),(R u1 Z42 1)⟩,Z864,Z1533,Z2554⟩,⟨⟨(R u7 Z335 7),Z3835,(R u7 Z335 7),(R u7 Z335 7)⟩,Z970,(R (R Z1630 u30 30) u64 64),(R u120 Z2780 120)⟩,⟨Z574,Z1121,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u109 109),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨Z728,Z1288,Z2329,Z3446⟩⟩,⟨⟨⟨Z155,Z3668,Z155,Z155⟩,Z884,Z1550,Z2607⟩,⟨⟨(R u71 Z369 71),Z3880,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1008,Z1724,Z2806⟩,⟨Z597,(R u7 Z1149 7),(R u101 Z1939 101),Z3317⟩,⟨Z764,Z1358,(R u106 Z2373 106),Z3501⟩⟩,⟨⟨⟨Z186,Z3749,Z186,Z186⟩,Z909,Z1569,Z2663⟩,⟨⟨(R Z465 u42 42),Z4002,(R Z465 u42 42),(R Z465 u42 42)⟩,Z1051,(R u43 Z1773 43),(R u120 Z2897 120)⟩,⟨Z659,Z1194,(R u120 Z2056 120),Z3339⟩,⟨Z787,Z1422,(R (R (R Z2430 u103 103) u107 107) u109 109),Z3534⟩⟩,⟨⟨⟨Z284,Z3783,Z284,Z284⟩,(R Z940 u3 3),Z1590,(R u37 Z2712 37)⟩,⟨(R u43 Z500 43),Z1089,Z1844,(R u57 Z3111 57)⟩,⟨Z700,(R u120 Z1224 120),(R (R u43 Z2195 43) u59 59),Z3401⟩,⟨Z806,(R Z1470 u30 30),Z2470,Z3578⟩⟩⟩,⟨⟨⟨⟨Z61,Z3645,Z61,Z61⟩,Z869,Z1537,(R Z2565 u58 58)⟩,⟨⟨(R u7 Z340 7),Z3841,(R u7 Z340 7),(R u7 Z340 7)⟩,Z980,Z1634,Z2786⟩,⟨Z578,Z1126,(R u37 Z1908 37),Z3231⟩,⟨(R u71 Z740 71),(R (R Z1313 u30 30) u58 58),Z2343,Z3456⟩⟩,⟨⟨⟨Z159,Z3690,Z159,Z159⟩,Z894,Z1555,(R Z2618 u59 59)⟩,⟨⟨(R u1 Z392 1),Z3884,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1018,(R (R Z1734 u33 33) u42 42),(R (R Z2830 u39 39) u56 56)⟩,⟨Z602,(R u71 Z1167 71),Z2011,Z3322⟩,⟨Z770,(R (R Z1366 u28 28) u59 59),Z2382,Z3509⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3758,(R Z190 u67 67),(R Z190 u67 67)⟩,Z914,Z1577,(R u120 Z2679 120)⟩,⟨⟨Z480,Z4048,Z480,Z480⟩,Z1058,Z1818,(R (R u120 Z2906 120) u128 128)⟩,⟨(R Z675 u30 30),(R Z1206 u56 56),(R u106 (R u105 Z2145 105) 106),Z3372⟩,⟨Z794,Z1428,Z2448,Z3555⟩⟩,⟨⟨⟨Z290,Z3789,Z290,Z290⟩,Z948,Z1595,(R u101 Z2736 101)⟩,⟨(R Z514 u3 3),(R Z1098 u30 30),Z1857,(R u57 Z3118 57)⟩,⟨Z704,(R u120 Z1228 120),(R u43 Z2230 43),Z3412⟩,⟨Z811,Z1487,Z2483,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),Z3613,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97)⟩,(R u1 Z825 1),(R (R Z1499 u89 89) u125 125),(R u57 Z2490 57)⟩,⟨⟨(R u7 Z305 7),Z3820,(R u7 Z305 7),(R u7 Z305 7)⟩,Z958,Z1604,Z2760⟩,⟨Z546,Z1104,Z1867,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨(R u7 Z714 7),(R u57 Z1245 57),(R u106 Z2264 106),Z3433⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3656,(R u65 Z67 65),(R u65 Z67 65)⟩,Z877,Z1542,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z360,Z3873,Z360,Z360⟩,(R Z994 u28 28),Z1653,(R u120 Z2793 120)⟩,⟨Z588,(R u7 Z1135 7),Z1931,(R Z3237 u59 59)⟩,⟨(R u71 Z749 71),(R (R Z1336 u89 89) u122 122),(R u106 Z2366 106),Z3467⟩⟩,⟨⟨⟨Z178,Z3719,Z178,Z178⟩,Z902,Z1560,(R Z2643 u113 113)⟩,⟨⟨Z443,Z3960,Z443,Z443⟩,Z1023,(R u106 Z1753 106),(R u120 Z2839 120)⟩,⟨Z628,(R u71 Z1175 71),(R (R Z2035 u39 39) u56 56),Z3328⟩,⟨Z775,(R Z1388 u89 89),Z2392,Z3519⟩⟩,⟨⟨⟨Z262,Z3763,Z262,Z262⟩,Z921,Z1582,Z2689⟩,⟨⟨(R u106 Z485 106),(R (R Z4150 u60 60) u124 124),(R u106 Z485 106),(R u106 Z485 106)⟩,(R Z1072 u69 69),Z1831,(R (R u120 Z2911 120) u128 128)⟩,⟨Z682,(R u120 Z1215 120),(R u106 Z2161 106),Z3384⟩,⟨Z799,(R Z1442 u124 124),(R Z2460 u64 64),Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3617,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u65 Z843 65),Z1530,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z330 71),Z3825,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z967 u67 67),(R (R Z1627 u28 28) u30 30),Z2772⟩,⟨(R Z570 u28 28),Z1112,(R u37 Z1876 37),Z3204⟩,⟨(R u7 Z722 7),(R u57 Z1253 57),(R u37 Z2285 37),Z3439⟩⟩,⟨⟨⟨Z87,Z3663,Z87,Z87⟩,Z881,Z1546,Z2594⟩,⟨⟨(R u71 Z366 71),Z3877,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1001,(R Z1657 u128 128),Z2798⟩,⟨Z594,(R u7 Z1145 7),(R u101 Z1936 101),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨Z759,Z1341,Z2370,Z3486⟩⟩,⟨⟨⟨Z182,Z3733,Z182,Z182⟩,Z906,Z1565,Z2650⟩,⟨⟨Z454,Z3994,Z454,Z454⟩,(R Z1046 u5 5),(R u106 Z1758 106),(R Z2858 u103 103)⟩,⟨Z653,Z1184,(R u120 Z2053 120),Z3335⟩,⟨Z780,(R Z1392 u123 123),(R Z2406 u39 39),Z3528⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3778,(R Z269 u5 5),(R Z269 u5 5)⟩,Z932,Z1586,(R u37 Z2703 37)⟩,⟨⟨Z496,(R (R Z4165 u60 60) u124 124),Z496,Z496⟩,Z1083,Z1840,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨Z696,(R u120 Z1221 120),(R (R u43 (R Z2191 u41 41) 43) u59 59),Z3390⟩,⟨Z803,(R Z1446 u124 124),Z2465,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3632,(R u1 Z43 1),(R u1 Z43 1)⟩,Z865,Z1534,Z2560⟩,⟨⟨(R u7 Z336 7),Z3837,(R u7 Z336 7),(R u7 Z336 7)⟩,Z971,(R (R Z1631 u28 28) u64 64),(R u120 Z2781 120)⟩,⟨Z575,Z1123,Z1905,(R (R Z3209 u122 122) u125 125)⟩,⟨(R u71 Z733 71),(R (R (R Z1310 u28 28) u30 30) u58 58),Z2332,Z3449⟩⟩,⟨⟨⟨Z156,Z3670,Z156,Z156⟩,Z887,Z1551,Z2613⟩,⟨⟨(R u71 Z370 71),Z3881,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1011,Z1725,Z2817⟩,⟨Z598,(R u71 Z1161 71),(R u101 Z1940 101),Z3318⟩,⟨Z765,(R (R Z1363 u28 28) u59 59),(R u106 Z2374 106),Z3505⟩⟩,⟨⟨⟨Z187,Z3754,Z187,Z187⟩,Z910,Z1571,(R u120 Z2674 120)⟩,⟨⟨Z477,(R (R Z4014 u60 60) u124 124),Z477,Z477⟩,Z1053,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u120 Z2898 120)⟩,⟨Z665,Z1196,(R u120 Z2057 120),Z3341⟩,⟨Z788,Z1423,(R (R (R Z2434 u103 103) u107 107) u109 109),Z3545⟩⟩,⟨⟨⟨Z285,Z3784,Z285,Z285⟩,(R Z943 u3 3),Z1591,(R u37 Z2716 37)⟩,⟨(R u43 Z503 43),Z1092,Z1845,(R u57 Z3112 57)⟩,⟨Z701,Z1225,(R (R u43 (R Z2196 u41 41) 43) u59 59),Z3403⟩,⟨Z807,(R Z1471 u30 30),Z2476,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3651,(R u65 Z63 65),(R u65 Z63 65)⟩,Z871,Z1538,(R Z2566 u58 58)⟩,⟨⟨(R u7 Z341 7),Z3854,(R u7 Z341 7),(R u7 Z341 7)⟩,Z982,Z1635,Z2788⟩,⟨Z579,Z1127,(R u37 Z1911 37),(R (R Z3232 u59 59) u64 64)⟩,⟨(R u71 Z742 71),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2344,Z3458⟩⟩,⟨⟨⟨Z160,Z3691,Z160,Z160⟩,Z895,Z1556,(R Z2619 u59 59)⟩,⟨⟨(R u1 Z398 1),Z3885,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1019,(R (R Z1737 u33 33) u42 42),(R u120 Z2833 120)⟩,⟨Z605,(R u71 Z1169 71),Z2022,Z3323⟩,⟨Z771,(R Z1367 u59 59),(R u43 Z2383 43),Z3510⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3759,(R Z191 u67 67),(R Z191 u67 67)⟩,Z915,Z1578,(R u120 Z2680 120)⟩,⟨⟨(R u106 Z481 106),(R (R Z4062 u60 60) u124 124),(R u106 Z481 106),(R u106 Z481 106)⟩,Z1062,Z1819,(R (R u120 Z2907 120) u128 128)⟩,⟨(R Z676 u30 30),Z1209,(R u106 (R u105 Z2148 105) 106),Z3373⟩,⟨Z795,Z1431,(R Z2456 u64 64),Z3557⟩⟩,⟨⟨⟨Z293,Z3791,Z293,Z293⟩,Z950,Z1597,(R u101 Z2742 101)⟩,⟨Z525,(R Z1100 u30 30),Z1860,(R u57 Z3123 57)⟩,⟨Z705,Z1229,(R u43 Z2232 43),Z3415⟩,⟨(R u1 Z814 1),(R (R Z1495 u89 89) u125 125),(R Z2484 u128 128),Z3596⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
