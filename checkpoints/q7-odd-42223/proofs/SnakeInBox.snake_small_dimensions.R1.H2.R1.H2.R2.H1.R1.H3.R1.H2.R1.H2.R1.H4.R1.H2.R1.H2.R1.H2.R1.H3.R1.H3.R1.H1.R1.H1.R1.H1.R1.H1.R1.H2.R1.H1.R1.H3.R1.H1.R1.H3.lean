import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2471599 : Store4 := (node (node (node (node (node (lf 1327236) (lf 1810629) (lf 1327236) (lf 1327236)) (node (lf 990879889489035404) (lf 16980484331) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 26391030824968) (lf 139649252048936) (lf 26391030824968) (lf 26391030824968)) (lf 67624193450011)) (node (node (lf 9731940485) (lf 15101272265) (lf 9731940485) (lf 9731940485)) (node (lf 123705863954589) (lf 8389615675) (lf 123705863954589) (lf 123705863954589)) (node (lf 4228259887) (lf 138550948364346) (lf 4228259887) (lf 4228259887)) (lf 140200686117047)) (node (node (lf 1220629) (lf 53332689952801) (lf 1220629) (lf 1220629)) (node (lf 55528894308389) (lf 141304359002337) (lf 55528894308389) (lf 55528894308389)) (node (lf 106114751733905) (lf 138553766936676) (lf 106114751733905) (lf 106114751733905)) (lf 141300197744817)) (node (node (lf 396334361072549908) (lf 7382818854) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 1368103) (lf 3285391) (lf 1368103) (lf 1368103)) (lf 855785096552431766) (lf 5906178056))) (node (node (node (lf 13221666949) (lf 770136) (lf 13221666949) (lf 13221666949)) (node (lf 10805829783) (lf 1957999) (lf 10805829783) (lf 10805829783)) (node (lf 11745452195) (lf 109963242962996) (lf 11745452195) (lf 11745452195)) (lf 104466155389082)) (node (node (lf 918820095555379332) (lf 68725987057693) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 106113677893777) (lf 8389607516) (lf 106113677893777) (lf 106113677893777)) (node (lf 11745452199) (lf 126456722931776) (lf 11745452199) (lf 11745452199)) (lf 105015911309471)) (node (node (lf 12147957909) (lf 9445746396616225063072) (lf 12147957909) (lf 12147957909)) (node (lf 12148056227) (lf 141304291885280) (lf 12148056227) (lf 12148056227)) (lf 3557179428) (lf 1153027620231053472)) (node (node (lf 119307817394327) (lf 130857454854310) (lf 119307817394327) (lf 119307817394327)) (node (lf 127004935774371) (lf 102264782405656) (lf 127004935774371) (lf 127004935774371)) (lf 855785096552431766) (lf 1917132))) (node (node (node (lf 40134926082057) (lf 6510288969) (lf 40134926082057) (lf 40134926082057)) (node (lf 1318945) (lf 139654017663150) (lf 1318945) (lf 1318945)) (node (lf 15772115115) (lf 102266795671606) (lf 15772115115) (lf 15772115115)) (lf 69823350956087)) (node (node (lf 1433759) (lf 16980353229) (lf 1433759) (lf 1433759)) (node (lf 123705863905425) (lf 17181941980) (lf 123705863905425) (lf 123705863905425)) (node (lf 1450033) (lf 1835104) (lf 1450033) (lf 1450033)) (lf 140200551833775)) (node (node (lf 1237015) (lf 827428) (lf 1237015) (lf 1237015)) (node (lf 11342749829) (lf 3293449) (lf 11342749829) (lf 11342749829)) (lf 12349513876) (lf 13490495621)) (node (node (lf 7969822190145161576584) (lf 128108608430249) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 127005338427555) (lf 98967321215016) (lf 127005338427555) (lf 127005338427555)) (lf 106115288719513) (lf 14832738445))) (node (node (node (lf 92919001391241) (lf 5973286937) (lf 92919001391241) (lf 92919001391241)) (node (lf 53330676293661) (lf 7248412720) (lf 53330676293661) (lf 53330676293661)) (node (lf 129754184630436) (lf 138550679928886) (lf 129754184630436) (lf 129754184630436)) (lf 106115691405471)) (node (node (lf 10805715081) (lf 8523620447) (lf 10805715081) (lf 10805715081)) (node (lf 11476967587) (lf 69826371108926) (lf 11476967587) (lf 11476967587)) (node (lf 106114751783081) (lf 2080894) (lf 106114751783081) (lf 106114751783081)) (lf 4362584112)) (node (node (lf 12215107735) (lf 127558718357668) (lf 12215107735) (lf 12215107735)) (node (lf 12148056197) (lf 3309861) (lf 12148056197) (lf 12148056197)) (lf 34088551858214) (lf 1638599)) (node (node (lf 10604478619) (lf 130857723322538) (lf 10604478619) (lf 10604478619)) (node (lf 1384489) (lf 1376296) (lf 1384489) (lf 1384489)) (lf 106115288604825) (lf 123159329734856)))) (node (node (node (node (lf 10000375941) (lf 1810581) (lf 10000375941) (lf 10000375941)) (node (lf 4228128799) (lf 16980484325) (lf 4228128799) (lf 4228128799)) (node (lf 6789194545579406164104) (lf 100067638165556) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 549473243359494170)) (node (node (lf 10537279629) (lf 15101272217) (lf 10537279629) (lf 10537279629)) (node (lf 106113677910169) (lf 8523833403) (lf 106113677910169) (lf 106113677910169)) (node (lf 4228243495) (lf 1572928) (lf 4228243495) (lf 4228243495)) (lf 140200686117039)) (node (node (lf 29139004497941) (lf 436900847076180000) (lf 29139004497941) (lf 29139004497941)) (node (lf 160535408869413) (lf 141304359002305) (lf 160535408869413) (lf 160535408869413)) (node (lf 3691421747) (lf 139653278580836) (lf 3691421747) (lf 3691421747)) (lf 869299194036617376)) (node (node (lf 396334361072533512) (lf 843814) (lf 396334361072533512) (lf 396334361072533512)) (node (lf 56628540153895) (lf 3219847) (lf 56628540153895) (lf 56628540153895)) (lf 104465954168998) (lf 7969930299079227113608))) (node (node (node (lf 13221798021) (lf 6308954134) (lf 13221798021) (lf 13221798021)) (node (lf 12819112095) (lf 8523735143) (lf 12819112095) (lf 12819112095)) (node (lf 12550791339) (lf 125356405981236) (lf 12550791339) (lf 12550791339)) (lf 12550750362)) (node (node (lf 148437157003280) (lf 15101305037) (lf 148437157003280) (lf 148437157003280)) (node (lf 123705863938193) (lf 68727664902236) (lf 123705863938193) (lf 123705863938193)) (node (lf 12819226795) (lf 138551351017536) (lf 12819226795) (lf 12819226795)) (lf 140200551866551)) (node (node (lf 10537312389) (lf 1876069) (lf 10537312389) (lf 10537312389)) (node (lf 15369281699) (lf 141304291885248) (lf 15369281699) (lf 15369281699)) (lf 3557179412) (lf 9445602264933327044768)) (node (node (lf 6789122479188201341064) (lf 130857387475110) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 100617059377319) (lf 1245208) (lf 100617059377319) (lf 100617059377319)) (lf 104465886920854) (lf 14832771277))) (node (node (node (lf 1188972293469110281) (lf 794713) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 35736342732825) (lf 139654017630382) (lf 35736342732825) (lf 35736342732825)) (node (lf 15906250917) (lf 1490998) (lf 15906250917) (lf 15906250917)) (lf 96114251522628260181950494)) (node (node (lf 11678236816) (lf 14832738461) (lf 11678236816) (lf 11678236816)) (node (lf 123708011454617) (lf 16980476124) (lf 123708011454617) (lf 123708011454617)) (node (lf 4362477609) (lf 1867876) (lf 4362477609) (lf 4362477609)) (lf 140200551833759)) (node (node (lf 3691192343) (lf 7248584740) (lf 3691192343) (lf 3691192343)) (node (lf 15369314469) (lf 3211535) (lf 15369314469) (lf 15369314469)) (lf 101167217803412) (lf 15369609413)) (node (node (lf 7969822190145161560200) (lf 128108474212521) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 127005875298467) (lf 100066832859176) (lf 127005875298467) (lf 127005875298467)) (lf 101717107875993) (lf 1712209))) (node (node (node (lf 110512261243017) (lf 729113) (lf 110512261243017) (lf 110512261243017)) (node (lf 35736342700049) (lf 1007667) (lf 35736342700049) (lf 35736342700049)) (node (lf 129754184630412) (lf 139650191573046) (lf 129754184630412) (lf 129754184630412)) (lf 140200686117051)) (node (node (lf 11879587985) (lf 140202833862815) (lf 11879587985) (lf 11879587985)) (node (lf 11476983971) (lf 141304358756543) (lf 11476983971) (lf 11476983971)) (node (lf 12953460905) (lf 138551887888456) (lf 12953460905) (lf 12953460905)) (lf 4362584096)) (node (node (lf 1253401) (lf 129757741613220) (lf 1253401) (lf 1253401)) (node (lf 15369412773) (lf 3309863) (lf 15369412773) (lf 15369412773)) (lf 34088551858198) (lf 15436677319)) (node (node (lf 51129237069845) (lf 1941613) (lf 51129237069845) (lf 51129237069845)) (node (lf 26940786663461) (lf 109962437656616) (lf 26940786663461) (lf 26940786663461)) (lf 864792845495992488) (lf 114912656949392)))) (node (node (node (node (lf 11074117765) (lf 1613973) (lf 11074117765) (lf 11074117765)) (node (lf 4228112407) (lf 15906676941) (lf 4228112407) (lf 4228112407)) (node (lf 8560118009301034123400) (lf 105565196386356) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 12752216234)) (node (node (lf 10537246853) (lf 14564270233) (lf 10537246853) (lf 10537246853)) (node (lf 123708011454623) (lf 68727664902236) (lf 123708011454623) (lf 123708011454623)) (node (lf 7449468967) (lf 109964048269376) (lf 7449468967) (lf 7449468967)) (lf 140200686117023)) (node (node (lf 10537345173) (lf 436899747296051232) (lf 10537345173) (lf 10537345173)) (node (lf 11342749859) (lf 141304358772929) (lf 11342749859) (lf 11342749859)) (node (lf 3959857203) (lf 138553901154406) (lf 3959857203) (lf 3959857203)) (lf 1153027620231119024)) (node (node (lf 88520954929289) (lf 7382818854) (lf 88520954929289) (lf 88520954929289)) (node (lf 1324087980348211239) (lf 92369177608216) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 104465954168982) (lf 8560262138234951729288))) (node (node (node (lf 7231862348606289805445) (lf 720918) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12819095707) (lf 7449927727) (lf 12819095707) (lf 12819095707)) (node (lf 12550758563) (lf 138550545711156) (lf 12550758563) (lf 12550758563)) (lf 1564735)) (node (node (lf 1302673) (lf 16980386013) (lf 1302673) (lf 1302673)) (node (lf 123708011454621) (lf 8389492828) (lf 123708011454621) (lf 123708011454621)) (node (lf 12819226791) (lf 139650862661696) (lf 12819226791) (lf 12819226791)) (lf 140200551866543)) (node (node (lf 12147990677) (lf 884837) (lf 12147990677) (lf 12147990677)) (node (lf 125906229436579) (lf 141304291655872) (lf 125906229436579) (lf 125906229436579)) (lf 29140413874196) (lf 1153027619828400288)) (node (node (lf 7969822190145161576596) (lf 128108608659657) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 127005875314855) (lf 109961363914776) (lf 127005875314855) (lf 127005875314855)) (lf 101717107974313) (lf 15906513101))) (node (node (node (lf 92918464454789) (lf 6510288921) (lf 92918464454789) (lf 92918464454789)) (node (lf 53328528777241) (lf 7315529777) (lf 53328528777241) (lf 53328528777241)) (node (lf 15906152589) (lf 109963377180726) (lf 15906152589) (lf 15906152589)) (lf 106115691405495)) (node (node (lf 5435957257) (lf 16980353181) (lf 5435957257) (lf 5435957257)) (node (lf 123708011454609) (lf 2089087) (lf 123708011454609) (lf 123708011454609)) (node (lf 4362477585) (lf 1884262) (lf 4362477585) (lf 4362477585)) (lf 9371810785588483047582)) (node (node (lf 100615985504407) (lf 129757943210180) (lf 100615985504407) (lf 100615985504407)) (node (lf 99517145063557) (lf 3260687) (lf 99517145063557) (lf 99517145063557)) (lf 12148048020) (lf 13758931077)) (node (node (lf 1269787) (lf 128108541542600) (lf 1269787) (lf 1269787)) (node (lf 127005875364007) (lf 102265856147496) (lf 127005875364007) (lf 127005875364007)) (lf 106115288703129) (lf 6510223433))) (node (node (node (lf 900812294115631236) (lf 6510288921) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 53330676293657) (lf 999474) (lf 53330676293657) (lf 53330676293657)) (node (lf 129753781928076) (lf 1523770) (lf 129753781928076) (lf 129753781928076)) (lf 106115691372719)) (node (node (lf 14027202705) (lf 17047478430) (lf 14027202705) (lf 14027202705)) (node (lf 93469629776035) (lf 140754602934462) (lf 93469629776035) (lf 93469629776035)) (node (lf 11879653521) (lf 139651399532616) (lf 11879653521) (lf 11879653521)) (lf 35738289045536)) (node (node (lf 13745439023113) (lf 1892455) (lf 13745439023113) (lf 13745439023113)) (node (lf 15369281669) (lf 3277119) (lf 15369281669) (lf 15369281669)) (lf 34088551759894) (lf 1884359)) (node (node (lf 414348759850500108) (lf 8389501029) (lf 414348759850500108) (lf 414348759850500108)) (node (lf 26391030841380) (lf 125355600674856) (lf 26391030841380) (lf 26391030841380)) (lf 833265998702641304) (lf 123159329734800)))) (node (node (node (node (lf 11074183301) (lf 120960776175764) (lf 11074183301) (lf 11074183301)) (node (lf 6375858207) (lf 16980484301) (lf 6375858207) (lf 6375858207)) (node (lf 8560118009301034107016) (lf 1474612) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 12752216218)) (node (node (lf 13758603405) (lf 1810525) (lf 13758603405) (lf 13758603405)) (node (lf 88521223381137) (lf 8389607532) (lf 88521223381137) (lf 88521223381137)) (node (lf 12819243183) (lf 125357211287616) (lf 12819243183) (lf 12819243183)) (lf 105015911309487)) (node (node (lf 10268876933) (lf 8302034753247350751392) (lf 10268876933) (lf 10268876933)) (node (lf 99517145063587) (lf 141304224555201) (lf 99517145063587) (lf 99517145063587)) (node (lf 3959873587) (lf 139654889193596) (lf 3959873587) (lf 3959873587)) (lf 1153027620231119008)) (node (node (lf 101715631349911) (lf 128108608413863) (lf 101715631349911) (lf 101715631349911)) (node (lf 100616656707747) (lf 98966247473176) (lf 100616656707747) (lf 100616656707747)) (lf 101167352037526) (lf 1925325))) (node (node (node (lf 1122313) (lf 1777753) (lf 1122313) (lf 1122313)) (node (lf 12819095703) (lf 140203773485287) (lf 12819095703) (lf 12819095703)) (node (lf 15771984035) (lf 139650057355316) (lf 15771984035) (lf 15771984035)) (lf 69823350956091)) (node (node (lf 1433745) (lf 15101304989) (lf 1433745) (lf 1433745)) (node (lf 106113677861009) (lf 17181941996) (lf 106113677861009) (lf 106113677861009)) (node (lf 16040583343) (lf 1638472) (lf 16040583343) (lf 16040583343)) (lf 140200551866527)) (node (node (lf 12147925125) (lf 7248584740) (lf 12147925125) (lf 12147925125)) (node (lf 12148088997) (lf 141304157438144) (lf 12148088997) (lf 12148088997)) (lf 3557064724) (lf 15369576645)) (node (node (lf 7969822186296669536392) (lf 128108608659625) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 100617059360931) (lf 1277980) (lf 100617059360931) (lf 100617059360931)) (lf 106115288719529) (lf 15906611405))) (node (node (node (lf 92919001325701) (lf 729161) (lf 92919001325701) (lf 92919001325701)) (node (lf 35736342732817) (lf 7382630448) (lf 35736342732817) (lf 35736342732817)) (node (lf 96768433094796) (lf 125356540198966) (lf 96768433094796) (lf 96768433094796)) (lf 106115691405487)) (node (node (lf 5436219409) (lf 1826911) (lf 5436219409) (lf 5436219409)) (node (lf 11208532131) (lf 69827176546366) (lf 11208532131) (lf 11208532131)) (node (lf 12953460911) (lf 2064508) (lf 12953460911) (lf 12953460911)) (lf 1581121)) (node (node (lf 10604445847) (lf 129757943210148) (lf 10604445847) (lf 10604445847)) (node (lf 125905424130181) (lf 3195173) (lf 125905424130181) (lf 125905424130181)) (lf 30239992635415) (lf 15369543813)) (node (node (lf 102815008792731) (lf 128108541313192) (lf 102815008792731) (lf 102815008792731)) (node (lf 819750800968704162) (lf 105564391079976) (lf 819750800968704162) (lf 819750800968704162)) (lf 101716973658265) (lf 123709085524113))) (node (node (node (lf 1155085) (lf 5973286937) (lf 1155085) (lf 1155085)) (node (lf 106113677910173) (lf 8523849851) (lf 106113677910173) (lf 106113677910173)) (node (lf 129754184581260) (lf 109963645616186) (lf 129754184581260) (lf 129754184581260)) (lf 106115691372703)) (node (node (lf 7674638256168252833928) (lf 1843297) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1351717) (lf 1153061708313116862) (lf 1351717) (lf 1351717)) (node (lf 12953460881) (lf 138553498501216) (lf 12953460881) (lf 12953460881)) (lf 4362469408)) (node (node (lf 18143619768329) (lf 901223) (lf 18143619768329) (lf 18143619768329)) (node (lf 125906229436549) (lf 3318163) (lf 125906229436549) (lf 125906229436549)) (lf 105015642742935) (lf 5906235465)) (node (node (lf 990879889489084564) (lf 15906726117) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 26391030841352) (lf 138549740404776) (lf 26391030841352) (lf 26391030841352)) (lf 864792845361676440) (lf 1777813)))))
set_option maxRecDepth 65536 in
private def p2471599 : Prog := (q (q (q (q (q (q (q (q (w 0x85602982150419 0x98206ac0d50001 0x31c06a434981c6 0x3560a1814a818f) (w 0x52a1a5c1450291 0x2740dd434d828a 0x90e1148242869f 0x5521a8c2270559)) (q (w 0x37c0004353809a 0x24c0df40cd819a 0x82e11c820a81bf 0x5421aac1330379) (w 0x81412d41518092 0xd5e11a82b0840b 0x58c0b3808f00ad 0xd66066815480af))) (q (q (w 0x96212ac1cf04a9 0x4e4019435b839e 0x5860ce816086bb 0x22e093808b0065) (w 0xca0b0c0eb02c1 0x50c0a641998332 0x1240638152829b 0xa0c12b40c782ee)) (q (w 0xa0e075803282ef 0xd7e08280b7020d 0x6621b0c1cf040d 0x6bc0194197832e) (w 0xa1c0f44199835a 0xacc0d7c281035b 0x61211ac23506c7 0x34c0bb4365834e)))) (q (q (q (w 0x42e085836482ef 0xcc03b81a9030d 0xd40ef410b8216 0xa7c153403583c2) (w 0x77413881d8830f 0xd9602a80328353 0x35e06b81d704b1 0xa9a1adc26d06b5)) (q (w 0xb8416e436784fa 0x64e015819305aa 0x96a16ac0e301f9 0x39c0b142dd83a6) (w 0x196032810285c3 0x6fa031c01100c5 0x3c08043698266 0x40604981ba801f))) (q (q (w 0x58a1b5c099037d 0xb4c015436d81da 0x93613e824c8057 0xb4e09f81370065) (w 0x56a1b7c0a9032d 0x39c02b415b80a6 0xdce0a1814886e3 0x58a156c27d0559)) (q (w 0x8a4154437581d6 0x4cc1b543778542 0x5860b7816086d7 0x29e01180a70101) (w 0x45a1bcc10d0179 0xaa21bdc0c5021a 0x6cc019437d853e 0x5041ae41b18362))))) (q (q (q (q (w 0x67c0ce80328367 0x58c02a8282833b 0xb8c16b428382ca 0x996145826485af) (w 0x46a171c29f0555 0x2f20f8c1ef03e2 0x4340c2410f821e 0xee01d808a86bb)) (q (w 0xb42045c1730505 0x4440f4428385be 0xcc03b818885a3 0x9f417e4077832e) (w 0x4dc09f807685bf 0x4de00a803e80ef 0xbb21bfc1ab0309 0x2f2176c2170436))) (q (q (w 0xe0608680c501ce 0xaee12482bb048d 0x45a1c1c28f04f1 0xa2c15b43858046) (w 0xae21c3c2a3056f 0x2120c2970482 0xe1a06cc0d90192 0x51c189418f831e)) (q (w 0x2640dd4147853a 0x1860428060852f 0x6e2042c28103d1 0xa2413c42b98266) (w 0xe2600881e0870f 0xd9206fc13301bd 0x6740b1816501ea 0x10c0a540f582e2)))) (q (q (q (w 0x32c06e800082cb 0xdc60b683708717 0x86602982190419 0x93a1c6c09d037d) (w 0xa7c1b3438f8182 0xa2e145825e86cf 0x3f204ac0950485 0x9f41c740fd8182)) (q (w 0x94e13e82528487 0x6e40ac80fb0291 0xa6c15340fb8286 0x1cc044806e854f) (w 0x4d609a81be8113 0x1540b44097812e 0x4e40ce803300ab 0xe3e0bc81698282))) (q (q (w 0xc0c17382190611 0x4ac09680bc8723 0x76e13381da825b 0x41a133c29f056d) (w 0x5609e801501a2 0x58a15bc04f0001 0x822047c167011e 0x7bc04241678472)) (q (w 0x58a11cc2b1055e 0x1c20d3c0eb034e 0x1c6016801900b2 0x720fac1f503bd) (w 0x22402c40398072 0x5960a281648113 0x612157c0c506f1 0x3640aa43798336)))))) (q (q (q (q (q (w 0x7a21cac04d0727 0x53c18543978462 0x1dc0da430b84a6 0xa140f44399824e) (w 0x32606483528737 0x4b41a9c08d0065 0x43406283850316 0x4bc08a8278870b)) (q (w 0x23408581b5025a 0x7a40cb81990316 0x9e08680270046 0x62a085c27f0735) (w 0xa1416e4115821a 0xb541a2418b8196 0x4720dac2ff0632 0xca16ac0cb0216))) (q (q (w 0x3141bd813d025a 0xcac09981b4825b 0xc141218326836b 0xbf412982fe8487) (w 0x99c1aa832884a7 0xd5419542dd84a6 0xd5615c832c868b 0x634129834505ba)) (q (w 0xae412142dd8122 0xbca1a2c3450487 0xd1417882f386e6 0x2440c682dd0356) (w 0xe1408b80bf06de 0x9c16a80c90076 0x93c1a142dd821a 0xd021a1c2a5053e)))) (q (q (q (w 0x89c1a18345849e 0x7340be8045014e 0xd5c0ca8379032e 0x99e133835486df) (w 0xd1413382b90651 0x6d417f425384a6 0x93c17e41b58486 0x63412981ab036a)) (q (w 0x6ac169836e8357 0xae419341b586ae 0x63412882fd0487 0xb5413d811b00ee) (w 0xb540da810d004e 0xb7408a808d021a 0x6d6064802706ae 0x63418380c10485))) (q (q (w 0x90c0dc82f68487 0x45c0988077031a 0x43416a81b5017e 0x23409680c9004e) (w 0x452096c027022a 0xdec09e812706a6 0x7fc04041b5804e 0xb3c165822f0576)) (q (w 0x4540468033007a 0x8d401d812700ee 0xf6096810d004e 0x7dc1c8814d0625) (w 0x8bc0ff823d048e 0x8bc04080450082 0x6541bc81970592 0x45c13d80bf0356))))) (q (q (q (q (w 0xb54064803d0236 0x2340da812d021a 0x9c11a82dd022a 0x4b605f824e807b) (w 0x6ae08d811704f6 0x6e201ec03d06b9 0x1dc17b8185031a 0xdfc17941b58262)) (q (w 0x7dc0c3830083ef 0x46c08b827b017e 0xbc411a82ff021a 0x6d608681b50192) (w 0xd72074c0e9055d 0x1140534027804e 0x17c15282e7044e 0x5640ae80ff0536))) (q (q (w 0x17e1818305037a 0x3f419380fb062d 0x3f41a0405f80be 0x234019805f061a) (w 0x4c403b827b022a 0x3c40798117023a 0x43416a80e1016e 0x9c0da82350192)) (q (w 0xd740c6803d01d2 0x104119808080bf 0xc641c1814d03d2 0x2f408980bf0732) (w 0xf4064830d00be 0x9c01d8115011a 0x23611a810d06ba 0xcfc0f483870481)))) (q (q (q (w 0x15a053c22f0466 0x29c040804502fe 0x2341bf8347037a 0x3a411a80c90656) (w 0x44c03b8131031a 0x43401e805f017a 0x1161ae80270076 0x2f405f80410615)) (q (w 0xc9c13e82e280af 0x7a2046c2b9065a 0x89c119808d0706 0x1140c680570102) (w 0xb5403b81130076 0x3a401381b50192 0xf402f80bd06ba 0x89c040403b821a))) (q (q (w 0x2a41a1814d0082 0xde40ca81970636 0x11415c8322808b 0xec08d827b031a) (w 0xd7402f80bd017e 0x9c0da810d05aa 0x9ec0c3803d01d2 0x434013803b0236)) (q (w 0x244007803e808b 0x4cc14c81bd03e6 0xc3c1bc8199060a 0x9ec0c68045030e) (w 0x17c05e80bf0236 0x6d4064803b06ba 0x434013803d01d2 0x3c0d58340801f))))))) (q (q (q (q (q (q (w 0x9c16a82350076 0x69c019400f821a 0x9ec0c34027811e 0xf605d80f68077) (w 0x54201fc22706f9 0x14c106404582ea 0x12c0ea820680a7 0x17e0e981e880af)) (q (w 0xda203bc10b04ad 0x744103408d813a 0x15e1198056811f 0x29e13581a904d1) (w 0xca05dc1b10115 0x96a051c0af0146 0x412064c1d701ba 0xe3a06ec0ed071e))) (q (q (w 0x9fc12d40e981da 0x78401a801281e3 0xd608480bc8027 0xcc405ec21302cd) (w 0x73c13981e481ef 0x11c00040fd8036 0x346068800081ff 0x94207bc0f70671)) (q (w 0x31406840c18182 0x4260248392820b 0x44e1cb81ad0565 0x45619b829f0539) (w 0x40c2805705a1 0x9740ee4057801e 0x53614382b2823b 0x54614081110231)))) (q (q (q (w 0x1ca091c12304c1 0xb402c415d8032 0xf6094803c80b3 0x5da06ec16f01b9) (w 0x33c0aa412984de 0xc74151814682cf 0x75c023820682eb 0x23e023808e82ef)) (q (w 0x20202ec05d0419 0x35c00040818096 0x186041806081af 0xc4204dc09b0269) (w 0x96a09ac143028a 0x7d4197417f8216 0x35602180d4830f 0x8120cac27f04ad))) (q (q (w 0x2c407b41998216 0x3de05b81628163 0x64a044c08900dd 0x9140438037042a) (w 0xe340908377012a 0x27410e822906fa 0x514150829c806f 0x7602c801c810f)) (q (w 0x402cc0250101 0xdc14b4081801e 0x3360668198812b 0x7340e3819f0365) (w 0x67e1ae82b682c7 0x6400081b105c1 0x3f20d3c173002e 0x1a40b040fd844a))))) (q (q (q (q (w 0x36c07840698146 0x71c09d817c81e3 0x97413b41a98392 0x6b612e82748357) (w 0xcd20d8c25d0525 0x9b419a41b584d6 0x7461388334837b 0xcd20eac26f0669)) (q (w 0xa3c19a40ed81da 0x3ce079833483bb 0xcd20f2c35b0669 0x29c19a40f581ea) (w 0x37606e8334814f 0xcd20f9c36d0669 0x4a419a40e981d2 0x48e14681228253))) (q (q (w 0x6ca0f9c17303e5 0x1560bc81c100aa 0x22a0a8c10502a1 0x9520fbc019033a) (w 0x47407e41bd837a 0x74400d80dc81fb 0x376057815c8037 0x5820a9c16d02a5)) (q (w 0x19605180eb00ca 0xcc20aec2170411 0xb1c19841618442 0x2b6056833082db) (w 0xcc20e8c2c50661 0x8b419841ff8582 0x8261118330840b 0xcc2055c0ab0661)))) (q (q (q (w 0x8ac1984213845e 0x88611d8330842b 0xcc2059c0b30661 0x28419840a5814a) (w 0x2d605a83308143 0xcc2111c2490661 0x8fc0fc422b848e 0x7f611f81fc83f3)) (q (w 0x23a116c23f0599 0x5bc0b1408f844a 0x3760bc80dc82c7 0xac2032c17900c9) (w 0x5b60b6822f840a 0xca0abc15704c5 0x612052c0a5016a 0x2ac0194185832e))) (q (q (w 0x13c1b880008157 0x7bc0f4404f82a6 0x4e609c80a282a7 0x29a0cbc1430229) (w 0x53404240a781da 0x7be10282b2810b 0xa440f381f90411 0x1409b8073014e)) (q (w 0x3a400d8001000e 0x68407a80af005e 0x6e062817303e6 0x6c053c01901e9) (w 0x6c05381028037 0x6e0b980ed01d2 0x4dc0fc81ed04b5 0x1ac00080090006)))))) (q (q (q (q (q (w 0x41c073815f035a 0x70c0ce80190206 0x6c112806902e6 0x5040e0808a8007) (w 0x40a001c2090006 0x260b9805503ee 0x5cc06e836500d9 0x39c07f40198146)) (q (w 0x2407580030032 0x58c09c80648007 0x82403940038006 0x34c0d640098166) (w 0x7f200cc01b0006 0x2406e81e303d6 0x2c0038225011e 0x8f41154007823a))) (q (q (w 0x406280028013 0xc0b98019000e 0x5a41af40078036 0x660018173016e) (w 0x1c00c80d10005 0xe0418f400383ee 0x1e0018325031e 0x144107820b0411)) (q (w 0x99200cc06b00e6 0x64058802701c2 0x5c023818f063e 0x5cc15a80070002) (w 0x2ea001c003064a 0xcf40b98103027a 0x6b400a40078006 0x75c010800c802b)))) (q (q (q (w 0x405d8047002a 0xcf40b9800701ce 0xcf40d381050006 0x7640da40038006) (w 0x98c09280e4800f 0x8dc0ae400d84be 0x5e02e81e0802b 0x66036803900dd)) (q (w 0xb6a00dc0a10155 0x3600680130506 0xd82010c1650639 0x2140f7402782a6) (w 0x67c1ac4039840a 0x1461508146808f 0x73c078802704b5 0x7a2013c0db0092))) (q (q (w 0x49c08b4055842a 0x80c1b1405d8256 0x5fa034c39300cb 0x4fc08c406b8196) (w 0xbba036c10d030a 0x2b4177406f872a 0x13602682ee80e7 0xd2042c21103e9)) (q (w 0x84c177403581de 0x6c005805c8117 0x12c0128059040e 0x84c00780570002) (w 0xb9404a806e8017 0xbf416f812c8037 0x43402382b702aa 0x132012c3790336))))) (q (q (q (q (w 0x9417a839306ee 0x6e17f801b05ee 0x6e00d80bd0671 0x9e2012c05b05d9) (w 0x9fc064403d807a 0x12e1c581e4808f 0x2202bc07f05dd 0x8d4177400983fe)) (q (w 0x35c139818680b3 0xbe4043831d001e 0x27410e82ef06d2 0x934199834f006e) (w 0x52c14a82a6801f 0x2440ef8017037e 0x2c0b08081065e 0x3c1098087063a))) (q (q (w 0x30c16b802a8017 0x6fc0a780610242 0x24c02180df0202 0x93404d800b05de) (w 0x14014400b8436 0x1608d81f10232 0x532007c1ff0671 0xb403c40178462)) (q (w 0x4c40c680050312 0x44414081bf0376 0xacc0f782ef0132 0x8d400b81e90502) (w 0xbbc01082ea800b 0xcdc02d8005046a 0x32c01a40058016 0x5e10f80628017)))) (q (q (q (w 0x9a010c0cb00ed 0x32c0364027844a 0x2600482228053 0xce2015c2c30671) (w 0x66c19c402d8342 0xde0d18338806b 0xce202ec1a50671 0x74419c406183ba)) (q (w 0x1b6110833880c7 0xce203bc2bf0671 0xad41484079857a 0x20615a81b080ff) (w 0xbba043c2b50459 0x8c177408f8152 0x25604f82ee8047 0x1e2003c061000d))) (q (q (w 0xdc019409b805a 0x24c00b403380ba 0x59a01bc041009a 0x21c11c404d833e) (w 0xcdc01c81b700bb 0xb403181ca810f 0x18401e81b4813b 0x186007822e807b)) (q (w 0x1e40e4806d05a5 0xdd40524035806a 0x26a03cc02d02de 0x2740d9806d80da) (w 0x1e60b7806300f2 0xcca04dc24d0665 0x18419b409f855a 0x26c19b40a18136)))))))) (q (q (q (q (q (q (w 0x29600283068147 0xb4a01ac0630069 0x27604e806d80da 0x272053c0730391) (w 0x15a04ec1710166 0x10403a807b044e 0xa841a681830556 0x8240bc807080af)) (q (w 0x4d402b4071816a 0xc1a03ac2e705d2 0xbac08483330182 0x1bc052407b85f2) (w 0x27a054c07b0646 0x27e05480a10452 0x1ec195808d0141 0x6c178408d813e))) (q (q (w 0x16c04682f7000a 0x282002c0a100f6 0x14191805906d6 0x164051400585f2) (w 0x1f40c0829c8037 0xd2c05f811f003e 0x89c0a8831d028a 0x6fc09882810566)) (q (w 0x44c18380990376 0x33c0328154803f 0x14050801b003e 0xca002c3230146) (w 0x6e0e281cd011e 0x7e0198095038d 0x14015c02b0471 0x7c1694005866e)))) (q (q (q (w 0x1200dc01b027e 0xc32002c333049a 0x5b419b401f82da 0x19401c832a80cb) (w 0xd9c04340398136 0x2f400283330072 0xe61258005800a 0xa606480290001)) (q (w 0x1961c980cd0009 0x12014c0290009 0x76c003407b8716 0x96c12b805f007a) (w 0x1fc0da4007800a 0x73c002403d821e 0x1fe12d800480fb 0x12043c2570009))) (q (q (w 0xa14002408d83a6 0xe601c80c2811f 0x1204ac2590009 0x17c00240998316) (w 0x26e0bb800480bf 0x1204fc1950009 0xd84002406b80d6 0x28e0f280048143)) (q (w 0x12054c1990009 0x3f400240ab83aa 0x2be0de8004815b 0x12058c10b0009) (w 0x32c00240b581e2 0x8601080048177 0x1205ec0c90009 0x9c00240c18252))))) (q (q (q (q (w 0x2e0058004804f 0x12025c04b0009 0x43c0f44005808e 0x7a4047807e808f) (w 0x17c04a40c380be 0x2ae0558095813e 0x2ec00040c5820a 0x32e1b983068193)) (q (w 0x78400880ab05f1 0x46051832f004a 0x4405f80d90195 0xf2008c31305d6) (w 0x2e000800b01e6 0x26407980bb008d 0x80403d807e807b 0xcbc0128388808f))) (q (q (w 0x2f401e8000804b 0x46008803d8162 0xc1a03fc08f03d1 0xc4c08a8143008a) (w 0x65c18340458022 0x42047c011018e 0x3ec18340118212 0x64404782f90022)) (q (w 0x4618980450646 0x76405e807b0015 0xcdc01d8011015e 0x46028831c8017) (w 0x2c405e80c9000d 0x1e00580c50096 0x16002807f0179 0xa2003c03d000d)))) (q (q (q (w 0x1c0158175035e 0x2c02e80068017 0xa600381af03de 0x16417c836b0645) (w 0x2c01480610182 0x62003c03d000e 0x2e04d8089003a 0xe4009828305b1)) (q (w 0x1ac00280008027 0x1b4053400580fa 0x1a00cc063005a 0x14197401d8516) (w 0x941754029810a 0xb60488034804b 0xc4201cc0050721 0x9ec03a805702b6))) (q (q (w 0x6340198023023e 0x6a409d8105026a 0x18c00d817d006a 0xa40398039003a) (w 0xbac06a83128037 0xbe200dc0390036 0x6c03c8005004a 0x14a00dc029003a)) (q (w 0x5b4002831905da 0x8e014801b05d6 0xc8200fc029003d 0x10c0b28017005a) (w 0xac00c833b05fe 0x8c00f8079000a 0x74014801b05d6 0x63400a8076802f)))))) (q (q (q (q (w 0x85c106815702b2 0x1c40194015800e 0x2cc031813b0396 0xa2400a401982f2) (w 0x6417880e30692 0x18c00283090606 0x2fc04a4015800e 0x6ac18981430292)) (q (w 0x7400280150032 0x160038029002e 0x5c00280630139 0x160328029003a) (w 0x2d406140158646 0x5200bc0d900fa 0x1bc00cc2eb014a 0xa8409181928037))) (q (q (w 0x134008401d800e 0x4040c680d9009e 0x4600a801b0032 0x7e00a80df05f5) (w 0x7c17c803702a9 0x36400a801b0022 0xc62008c019002e 0xcec06c804f0432)) (q (w 0x6403480170022 0x5c1b482fe802f 0x24c00c80690022 0x4617580150036) (w 0xc18a401780b6 0x282001c011000e 0x2a00cc011044a 0x2e00880290412)))) (q (q (q (w 0x26c0d580210001 0x85c009401b8032 0xc1c1b980ad065e 0x4e0088007002e) (w 0x2b400182170019 0x4c0088017000e 0xa4104801a8007 0x11a006c011000e)) (q (w 0xbfc006835104f6 0xa2c00740038006 0x1c0148003045e 0x140bd800a8007) (w 0xc07c800c800b 0x98c071801c8017 0x25c113803f0552 0x6fc04180290116))) (q (q (w 0x1c00a81330372 0x2e001800b066e 0x5ac0fd80670011 0x4bc017803101ee) (w 0x2e405b82790102 0x23402f81af010e 0x1400781ab0002 0x8bc00c809b040e)) (q (w 0xc07c800b040a 0x1c00880290412 0x53c05f80a88003 0x60008041060e) (w 0x152001c0c70021 0x36400681ab013e 0xc0248029004e 0x380110002)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2471599 : (runProg 5 (evenMask 217) (s2471599,get4 s2471599 0) p2471599).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h22 h28 h30 h33 h52 h56 h58 h59 h60 h64 h73 h94 h105 h107 h109
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u7 := Z300
  have u71 := Z301
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) 60) u64 64)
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
  have u67 := (R u33 Z3913 33)
  have u86 := (R u33 (R Z4003 u22 22) 33)
  have u39 := (R u33 Z4081 33)
  have u103 := (R u33 Z4082 33)
  have u43 := (R (R u33 Z4087 33) u107 107)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2471599 := ⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),(R u106 (R u105 Z2148 105) 106),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97)⟩,⟨(R Z704 u94 94),(R u86 Z2788 86),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),Z3998,(R (R (R Z996 u28 28) u52 52) u148 148),(R (R (R Z996 u28 28) u52 52) u148 148)⟩,Z1463⟩,⟨⟨(R u86 Z285 86),(R u106 Z2260 106),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z788,(R u57 Z3112 57),Z788,Z788⟩,⟨(R u7 Z1137 7),Z4063,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z1586⟩,⟨⟨Z440,Z2444,Z440,Z440⟩,⟨Z879,Z3293,Z879,Z879⟩,⟨Z1225,Z4156,Z1225,Z1225⟩,Z1641⟩,⟨⟨(R (R Z569 u28 28) u140 140),(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,⟨Z917,Z3823,Z917,Z917⟩,(R Z1388 u89 89),(R (R (R (R Z1842 u34 34) u35 35) u52 52) u164 164)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R u43 (R (R Z2191 u35 35) u41 41) 43) u59 59) u171 171),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z736 71),Z2806,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u86 Z1050 86),Z4022,(R u86 Z1050 86),(R u86 Z1050 86)⟩,(R (R Z1497 u94 94) u125 125)⟩,⟨⟨(R Z295 u69 69),Z2345,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z798,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z798,Z798⟩,⟨(R u71 Z1167 71),Z4074,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z1591⟩,⟨⟨(R u106 Z482 106),Z2487,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u86 Z895 86),(R (R Z3311 u120 120) u124 124),(R u86 Z895 86),(R u86 Z895 86)⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z1656 u94 94)⟩,⟨⟨Z579,(R (R Z2642 u113 113) u123 123),Z579,Z579⟩,⟨Z947,Z3944,Z947,Z947⟩,(R Z1392 u123 123),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u109 109)⟩⟩,⟨⟨⟨Z161,(R u43 Z2228 43),Z161,Z161⟩,⟨Z758,(R (R Z2856 u103 103) u120 120),Z758,Z758⟩,⟨(R u86 Z1058 86),Z4034,(R u86 Z1058 86),(R u86 Z1058 86)⟩,Z1560⟩,⟨⟨(R u71 Z330 71),(R u106 Z2372 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z802,(R (R (R Z3207 u94 94) u122 122) u125 125),Z802,Z802⟩,⟨Z1182,(R u33 Z4089 33),Z1182,Z1182⟩,Z1597⟩,⟨⟨Z493,(R (R (R (R (R Z2565 u34 34) u49 49) u52 52) u58 58) u178 178),Z493,Z493⟩,⟨(R u86 Z902 86),Z3357,(R u86 Z902 86),(R u86 Z902 86)⟩,(R (R (R Z1337 u89 89) u94 94) u122 122),(R u106 Z1753 106)⟩,⟨⟨Z597,Z2683,Z597,Z597⟩,⟨Z956,Z3981,Z956,Z956⟩,Z1426,(R u101 Z1940 101)⟩⟩,⟨⟨⟨Z184,(R u43 Z2232 43),Z184,Z184⟩,⟨Z774,(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z774,Z774⟩,⟨(R (R u86 Z1124 86) u94 94),Z4048,(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,Z1582⟩,⟨⟨(R u71 Z365 71),(R u43 Z2388 43),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u65 Z843 65),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1213,(R u33 Z4101 33),Z1213,Z1213⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨⟨(R (R (R Z545 u67 67) u73 73) u107 107),(R (R Z2591 u113 113) u122 122),(R (R (R Z545 u67 67) u73 73) u107 107),(R (R (R Z545 u67 67) u73 73) u107 107)⟩,⟨(R u86 Z907 86),Z3495,(R u86 Z907 86),(R u86 Z907 86)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107)⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u109 109),(R (R Z2748 u113 113) u125 125),(R (R (R Z647 u69 69) u73 73) u109 109),(R (R (R Z647 u69 69) u73 73) u109 109)⟩,⟨Z970,(R u33 Z3985 33),Z970,Z970⟩,Z1437,(R (R Z2058 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R u106 (R u105 Z2150 105) 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z713 7),(R u86 Z2797 86),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1017,Z4017,Z1017,Z1017⟩,(R (R Z1470 u30 30) u157 157)⟩,⟨⟨(R u86 Z287 86),(R u106 Z2262 106),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z790,(R u57 Z3118 57),Z790,Z790⟩,⟨(R u7 Z1146 7),(R u33 Z4065 33),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z1588⟩,⟨⟨Z452,(R (R Z2458 u64 64) u176 176),Z452,Z452⟩,⟨(R (R (R Z887 u2 2) u17 17) u22 22),Z3294,(R (R (R Z887 u2 2) u17 17) u22 22),(R (R (R Z887 u2 2) u17 17) u22 22)⟩,⟨(R u57 Z1239 57),Z4157,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z1653 u94 94)⟩,⟨⟨(R (R Z572 u28 28) u140 140),(R (R (R (R (R Z2618 u35 35) u49 49) u52 52) u59 59) u179 179),(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,⟨Z926,Z3868,Z926,Z926⟩,(R (R Z1389 u89 89) u123 123),Z1866⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R u43 (R Z2193 u41 41) 43) u59 59) u171 171),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z739 71),(R u56 Z2811 56),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u86 Z1051 86),Z4028,(R u86 Z1051 86),(R u86 Z1051 86)⟩,(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u106 Z2366 106),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z799,(R (R (R Z3183 u30 30) u58 58) u190 190),Z799,Z799⟩,⟨(R u71 Z1169 71),Z4077,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z1592⟩,⟨⟨(R u106 Z484 106),Z2541,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u86 Z897 86),(R (R Z3312 u120 120) u124 124),(R u86 Z897 86),(R u86 Z897 86)⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z1657⟩,⟨⟨Z593,(R (R Z2646 u113 113) u123 123),Z593,Z593⟩,⟨Z948,(R u33 Z3946 33),Z948,Z948⟩,(R (R Z1393 u89 89) u123 123),(R u101 Z1933 101)⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),(R u60 (R u43 Z2229 43) 60),(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z770,(R (R Z2857 u103 103) u120 120),Z770,Z770⟩,⟨(R u86 Z1115 86),(R u33 Z4036 33),(R u86 Z1115 86),(R u86 Z1115 86)⟩,Z1579⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u106 Z2373 106),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z803,(R (R (R Z3209 u94 94) u122 122) u125 125),Z803,Z803⟩,⟨(R u56 Z1200 56),(R u33 Z4091 33),(R u56 Z1200 56),(R u56 Z1200 56)⟩,Z1598⟩,⟨⟨(R u43 Z503 43),(R (R (R (R Z2567 u34 34) u52 52) u58 58) u178 178),(R u43 Z503 43),(R u43 Z503 43)⟩,⟨(R u86 Z903 86),Z3384,(R u86 Z903 86),(R u86 Z903 86)⟩,(R (R Z1338 u89 89) u122 122),(R u106 Z1755 106)⟩,⟨⟨Z598,Z2689,Z598,Z598⟩,⟨Z958,Z3982,Z958,Z958⟩,Z1428,Z2011⟩⟩,⟨⟨⟨Z187,(R u60 (R u43 Z2233 43) 60),Z187,Z187⟩,⟨Z775,(R u57 Z2925 57),Z775,Z775⟩,⟨(R (R u86 Z1126 86) u94 94),Z4049,(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,Z1583⟩,⟨⟨(R u71 Z368 71),Z2418,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u65 Z849 65),Z3247,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u86 Z1219 86),Z4112,(R u86 Z1219 86),(R u86 Z1219 86)⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨⟨Z546,(R (R Z2592 u113 113) u122 122),Z546,Z546⟩,⟨(R u86 Z908 86),Z3505,(R u86 Z908 86),(R u86 Z908 86)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1814 u67 67) u97 97) u103 103)⟩,⟨⟨Z659,Z2753,Z659,Z659⟩,⟨Z971,Z3987,Z971,Z971⟩,(R Z1442 u124 124),(R (R Z2060 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R u106 (R u105 Z2152 105) 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z722 7),(R u86 Z2798 86),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1021,Z4019,Z1021,Z1021⟩,(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨⟨(R u86 Z290 86),(R u106 Z2264 106),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z794,(R (R (R Z3179 u58 58) u64 64) u190 190),Z794,Z794⟩,⟨(R u7 Z1148 7),Z4067,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z1589⟩,⟨⟨(R u106 Z479 106),(R (R Z2461 u64 64) u176 176),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R u86 Z891 86),Z3300,(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R u57 Z1242 57),Z4160,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z1654 u94 94)⟩,⟨⟨Z577,(R (R (R (R Z2619 u35 35) u52 52) u59 59) u179 179),Z577,Z577⟩,⟨(R (R Z938 u3 3) u17 17),Z3940,(R (R Z938 u3 3) u17 17),(R (R Z938 u3 3) u17 17)⟩,(R (R Z1390 u89 89) u123 123),Z1868⟩⟩,⟨⟨⟨Z87,(R (R (R u43 (R (R Z2194 u35 35) u41 41) 43) u59 59) u171 171),Z87,Z87⟩,⟨(R u71 Z745 71),(R u56 Z2813 56),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u86 Z1054 86),Z4032,(R u86 Z1054 86),(R u86 Z1054 86)⟩,Z1553⟩,⟨⟨(R u71 Z320 71),(R u106 Z2367 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z800,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z800,Z800⟩,⟨(R u71 Z1172 71),Z4078,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z1594⟩,⟨⟨(R u106 Z485 106),(R (R (R (R (R Z2562 u34 34) u49 49) u52 52) u58 58) u178 178),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z899,(R (R Z3315 u120 120) u124 124),Z899,Z899⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z1658 u94 94)⟩,⟨⟨Z595,Z2676,Z595,Z595⟩,⟨Z952,Z3948,Z952,Z952⟩,Z1422,(R u101 Z1934 101)⟩⟩,⟨⟨⟨Z179,(R u43 Z2230 43),Z179,Z179⟩,⟨Z771,(R u56 Z2875 56),Z771,Z771⟩,⟨(R u86 Z1121 86),Z4038,(R u86 Z1121 86),(R u86 Z1121 86)⟩,Z1580⟩,⟨⟨(R u7 Z341 7),(R u106 Z2374 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z804,Z3211,Z804,Z804⟩,⟨(R u56 Z1202 56),(R u33 Z4093 33),(R u56 Z1202 56),(R u56 Z1202 56)⟩,Z1604⟩,⟨⟨Z525,(R (R Z2588 u113 113) u122 122),Z525,Z525⟩,⟨Z904,Z3386,Z904,Z904⟩,(R (R (R Z1339 u89 89) u94 94) u122 122),(R u106 Z1756 106)⟩,⟨⟨Z599,(R (R Z2694 u120 120) u124 124),Z599,Z599⟩,⟨Z961,Z3983,Z961,Z961⟩,Z1432,(R u56 Z2028 56)⟩⟩,⟨⟨⟨(R Z190 u67 67),(R u60 Z2242 60),(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z777,(R (R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59) u185 185),Z777,Z777⟩,⟨(R (R u86 Z1127 86) u94 94),(R u33 Z4051 33),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,Z1584⟩,⟨⟨(R u71 Z370 71),(R (R (R Z2434 u103 103) u107 107) u109 109),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z859 u89 89) u113 113),(R (R Z3260 u123 123) u125 125),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R u86 Z1220 86),Z4113,(R u86 Z1220 86),(R u86 Z1220 86)⟩,(R (R (R Z1631 u28 28) u64 64) u160 160)⟩,⟨⟨Z548,Z2594,Z548,Z548⟩,⟨(R u86 Z909 86),Z3610,(R u86 Z909 86),(R u86 Z909 86)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107)⟩,⟨⟨(R (R Z676 u30 30) u142 142),(R u56 Z2764 56),(R (R Z676 u30 30) u142 142),(R (R Z676 u30 30) u142 142)⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),Z3993,(R (R (R Z992 u28 28) u52 52) u148 148),(R (R (R Z992 u28 28) u52 52) u148 148)⟩,(R Z1444 u124 124),(R (R Z2061 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),(R (R u106 Z2169 106) u122 122),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z725 7),(R u86 Z2799 86),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1022,(R u33 Z4020 33),Z1022,Z1022⟩,(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨⟨(R u86 Z293 86),Z2329,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z795,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z795,Z795⟩,⟨(R u71 Z1163 71),Z4073,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z1590⟩,⟨⟨(R u106 Z481 106),Z2483,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨Z892,Z3306,Z892,Z892⟩,⟨(R u57 Z1248 57),Z4167,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z1655 u94 94)⟩,⟨⟨Z578,Z2630,Z578,Z578⟩,⟨Z945,Z3942,Z945,Z945⟩,(R (R Z1391 u89 89) u123 123),(R u101 Z1892 101)⟩⟩,⟨⟨⟨Z141,Z2223,Z141,Z141⟩,⟨(R u71 Z748 71),Z2843,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u86 Z1056 86),Z4033,(R u86 Z1056 86),(R u86 Z1056 86)⟩,Z1557⟩,⟨⟨(R u71 Z321 71),(R u106 Z2368 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z801,(R (R (R Z3206 u94 94) u122 122) u125 125),Z801,Z801⟩,⟨(R u71 Z1175 71),(R u33 Z4079 33),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z1595⟩,⟨⟨(R u106 Z486 106),(R (R (R (R Z2563 u49 49) u52 52) u58 58) u178 178),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u86 Z901 86),(R (R Z3316 u120 120) u124 124),(R u86 Z901 86),(R u86 Z901 86)⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u106 Z1752 106)⟩,⟨⟨Z596,Z2677,Z596,Z596⟩,⟨Z954,(R u33 Z3966 33),Z954,Z954⟩,Z1425,(R u101 Z1939 101)⟩⟩,⟨⟨⟨Z181,(R u60 (R u43 Z2231 43) 60),Z181,Z181⟩,⟨Z772,(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z772,Z772⟩,⟨(R (R u86 Z1123 86) u94 94),Z4044,(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,Z1581⟩,⟨⟨(R u7 Z344 7),Z2382,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u65 Z840 65),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u86 Z1210 86),(R u33 Z4099 33),(R u86 Z1210 86),(R u86 Z1210 86)⟩,Z1606⟩,⟨⟨(R (R (R Z541 u67 67) u73 73) u107 107),(R (R Z2589 u113 113) u122 122),(R (R (R Z541 u67 67) u73 73) u107 107),(R (R (R Z541 u67 67) u73 73) u107 107)⟩,⟨Z906,Z3489,Z906,Z906⟩,Z1355,(R u106 Z1758 106)⟩,⟨⟨Z628,(R (R Z2698 u120 120) u124 124),Z628,Z628⟩,⟨(R Z964 u67 67),Z3984,(R Z964 u67 67),(R Z964 u67 67)⟩,Z1434,Z2055⟩⟩,⟨⟨⟨Z247,(R u60 Z2243 60),Z247,Z247⟩,⟨Z787,(R u57 Z3106 57),Z787,Z787⟩,⟨(R (R u86 Z1128 86) u94 94),Z4053,(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,Z1585⟩,⟨⟨Z386,Z2435,Z386,Z386⟩,⟨Z864,(R Z3262 u123 123),Z864,Z864⟩,⟨(R u86 Z1222 86),Z4151,(R u86 Z1222 86),(R u86 Z1222 86)⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨⟨Z551,(R (R (R (R (R Z2615 u35 35) u49 49) u52 52) u59 59) u179 179),Z551,Z551⟩,⟨Z910,Z3756,Z910,Z910⟩,Z1384,(R (R (R (R Z1839 u34 34) u35 35) u52 52) u164 164)⟩,⟨⟨(R Z701 u94 94),(R u86 Z2786 86),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),Z3997,(R (R (R Z995 u28 28) u52 52) u148 148),(R (R (R Z995 u28 28) u52 52) u148 148)⟩,(R Z1446 u124 124),(R u106 (R u105 Z2147 105) 106)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2471599 ok2471599)
