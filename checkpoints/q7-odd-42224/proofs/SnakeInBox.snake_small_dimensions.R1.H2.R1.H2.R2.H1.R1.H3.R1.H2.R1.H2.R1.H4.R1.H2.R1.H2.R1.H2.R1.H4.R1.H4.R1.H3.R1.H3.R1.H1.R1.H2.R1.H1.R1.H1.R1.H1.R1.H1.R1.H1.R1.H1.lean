import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2480239 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3244369) (lf 155653) (lf 155653)) (lf 12013887651) (lf 11953868503918762827780) (lf 1892455)) (node (node (lf 1140957193) (lf 1474612) (lf 1140957193) (lf 1140957193)) (lf 101716168335525) (lf 15906480325) (lf 69826438324271)) (node (node (lf 100615985504407) (lf 139654889193596) (lf 100615985504407) (lf 100615985504407)) (lf 106114751783081) (lf 9076798001593970114710) (lf 16980599019)) (node (lf 6375596055) (lf 864792845495894168) (lf 140202833862871) (lf 3244301))) (node (node (node (lf 11074084997) (lf 3342701) (lf 11074084997) (lf 11074084997)) (lf 12148056227) (lf 1630279) (lf 9076870067985174806694)) (node (node (lf 11879587985) (lf 125356540198966) (lf 11879587985) (lf 11879587985)) (lf 8560118009301034107016) (lf 114912724066449) (lf 7248412720)) (node (lf 13745371906056) (lf 12282388627) (lf 8255168603) (lf 140754468946140)) (node (lf 35736342749213) (lf 69823216672815) (lf 123710025212065) (lf 3195163))) (node (node (node (lf 9740205152083120300036) (lf 105563317338136) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 56627600613411) (lf 43985364631560) (lf 16040960235)) (node (node (lf 29138736029715) (lf 123158187999296) (lf 29138736029715) (lf 29138736029715)) (lf 129754184630412) (lf 14698602707) (lf 2056419)) (node (lf 972878685320454280) (lf 12148162724) (lf 121510733455517) (lf 141304358756543)) (node (lf 87046200935750735069642768) (lf 35738356260913) (lf 7181475939) (lf 3309863))) (node (node (node (lf 86321394720901) (lf 126454307012636) (lf 86321394720901) (lf 86321394720901)) (lf 100617059360931) (lf 876621) (lf 13429788191944845590604)) (node (node (lf 83418980732527781374738436) (lf 138552693194836) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12819226795) (lf 120960574963908) (lf 7986798647)) (node (lf 270233571774644244) (lf 9076653869361651925142) (lf 9298154428528259072156) (lf 3187075)) (node (lf 123705863905425) (lf 141300197630113) (lf 59380406698052) (lf 3350935)))) (node (node (node (node (lf 1204357) (lf 3162463) (lf 1204357) (lf 1204357)) (lf 55528088969251) (lf 125907840344261) (lf 531485236082262054)) (node (node (lf 5435957257) (lf 117659824472116) (lf 5435957257) (lf 5435957257)) (lf 101716168335497) (lf 15906480269) (lf 140203773485231)) (node (lf 118209782145171) (lf 106114751733905) (lf 123709622509769) (lf 1144052860663447770)) (node (lf 10805829783) (lf 68723839311901) (lf 140202699612319) (lf 3260687))) (node (node (node (lf 13221798021) (lf 3285391) (lf 13221798021) (lf 13221798021)) (lf 11342749829) (lf 179227241136199) (lf 128108474212521)) (node (node (lf 1543675923) (lf 1572928) (lf 1543675923) (lf 1543675923)) (lf 15772016811) (lf 114912656949392) (lf 974899)) (node (lf 101715631349911) (lf 33538661834773) (lf 14832853203) (lf 69827243663455)) (node (lf 53330676293663) (lf 11732696719070564040734) (lf 123709890961617) (lf 3211553))) (node (node (node (lf 110511187370117) (lf 125354526933016) (lf 110511187370117) (lf 110511187370117)) (lf 30239724199971) (lf 128106595147913) (lf 16040943787)) (node (node (lf 46732801122323) (lf 139650862661696) (lf 46732801122323) (lf 46732801122323)) (lf 3288719399) (lf 1744981) (lf 1859763)) (node (lf 1270064574955216914) (lf 34638307581975) (lf 123709890928797) (lf 9445881521099733975230)) (node (lf 106113677910173) (lf 35738289143856) (lf 13060772241828668530722) (lf 3211569))) (node (node (node (lf 112710479093893) (lf 100066832859176) (lf 112710479093893) (lf 112710479093893)) (lf 1035923583082487970) (lf 1925325) (lf 139104127590605)) (node (node (lf 30238247673875) (lf 126458199326806) (lf 30238247673875) (lf 30238247673875)) (lf 16040583343) (lf 52232641372183) (lf 17114783927)) (node (lf 87971467575436) (lf 106115288719541) (lf 69825498701915) (lf 3252619)) (node (lf 8265006124671624741008) (lf 1153027620231053472) (lf 59380406452260) (lf 3342661)))) (node (node (node (node (lf 1089541) (lf 3318163) (lf 1089541) (lf 1089541)) (lf 55528088969221) (lf 125907571875973) (lf 131407277777063)) (node (node (lf 2951695242168969035784) (lf 138550545711156) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 128104447385737) (lf 6510223437) (lf 139654017630382)) (node (lf 963870386419859607) (lf 3557187619) (lf 123709622493337) (lf 68727664902204)) (node (lf 12819095707) (lf 1423205656265465884) (lf 1843297) (lf 3227925))) (node (node (node (lf 40133852209157) (lf 3219847) (lf 40133852209157) (lf 40133852209157)) (lf 125905424130181) (lf 15436792007) (lf 128108407095464)) (node (node (lf 3025491222364862709779) (lf 1835104) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 11476967565) (lf 6107603027) (lf 811091)) (node (lf 119309428007063) (lf 32988906012692) (lf 14967070875) (lf 572024230805094494)) (node (lf 35736342732817) (lf 140200686117039) (lf 9445746397716005191888) (lf 3195173))) (node (node (node (lf 110512261177481) (lf 100066027552796) (lf 110512261177481) (lf 110512261177481)) (lf 10847144907794660253730) (lf 128107668971721) (lf 1941613)) (node (node (lf 29138736029701) (lf 125357748158536) (lf 29138736029701) (lf 29138736029701)) (lf 4228243495) (lf 46734747664404) (lf 1040503)) (node (lf 86871888846994) (lf 531454995955236886) (lf 139103053717709) (lf 141304359002337)) (node (lf 123708011454623) (lf 106115691389105) (lf 15772475619) (lf 3244349))) (node (node (node (lf 385041) (lf 116559507521576) (lf 385041) (lf 385041)) (lf 22542605918217) (lf 5436448837) (lf 1135037413930598604)) (node (node (lf 47832447000599) (lf 126458870415456) (lf 47832447000599) (lf 47832447000599)) (lf 4362477615) (lf 531476438915268630) (lf 2056315)) (node (lf 120957017759884) (lf 106115288719513) (lf 69825498701855) (lf 3326211)) (node (lf 6644097059) (lf 46734412161093) (lf 128108474179749) (lf 3162443)))) (node (node (node (node (lf 2483200005) (lf 3342691) (lf 2483200005) (lf 2483200005)) (lf 10773348927598900822020) (lf 125908377182341) (lf 9076870068535266394278)) (node (node (lf 14026940557) (lf 109963377180726) (lf 14026940557) (lf 14026940557)) (lf 8560118009301034123428) (lf 5436416017) (lf 7315529777)) (node (lf 13745439023113) (lf 12282405043) (lf 1008925627905638552) (lf 141304224768221)) (node (lf 14966841503) (lf 35738356211743) (lf 53332622835744) (lf 3211543))) (node (node (node (lf 40134926016521) (lf 92369177608216) (lf 40134926016521) (lf 40134926016521)) (lf 125906229436549) (lf 44535120453641) (lf 8255283307)) (node (node (lf 12013756563) (lf 2080894) (lf 12013756563) (lf 12013756563)) (lf 15906152589) (lf 12470404365078758055954) (lf 2056439)) (node (lf 972865490711134344) (lf 101716973740197) (lf 123709890978005) (lf 572022031244836926)) (node (lf 53328528744465) (lf 864796144030826654) (lf 9445746397715736690848) (lf 3326245))) (node (node (node (lf 900812294115631236) (lf 116558702215196) (lf 900812294115631236) (lf 900812294115631236)) (lf 127004935774371) (lf 8560226109437932765320) (lf 8389501029)) (node (node (lf 46731190509573) (lf 117661971955796) (lf 46731190509573) (lf 46731190509573)) (lf 11879702695) (lf 121510599237829) (lf 8523800679)) (node (lf 18143888236565) (lf 100617327796375) (lf 9298167940976811344076) (lf 141304291885280)) (node (lf 106113677893777) (lf 141300197744801) (lf 59930162520133) (lf 3211583))) (node (node (node (lf 1433745) (lf 126455112319016) (lf 1433745) (lf 1433745)) (lf 22542538801160) (lf 14832771277) (lf 7449960495)) (node (node (lf 10256777031044749778962) (lf 138553766936676) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 4362477585) (lf 8191327264458147414166) (lf 8523833451)) (node (lf 6375612447) (lf 101716973658265) (lf 12913153249393756520478) (lf 3227913)) (node (lf 12013838499) (lf 46734143692805) (lf 8707908163813707907236) (lf 3293515))))) (node (node (node (node (node (lf 286725) (lf 3342673) (lf 286725) (lf 286725)) (lf 8338730055520019054755) (lf 11953940561512800755716) (lf 61029808365639)) (node (node (lf 3288473613) (lf 105565196386356) (lf 3288473613) (lf 3288473613)) (lf 92919941079177) (lf 13758931085) (lf 69826438291503)) (node (lf 118208171548823) (lf 12953460905) (lf 123709622509781) (lf 16980599003)) (node (lf 6375858207) (lf 864792845361676440) (lf 123710025162911) (lf 3162383))) (node (node (node (lf 13221568645) (lf 3162479) (lf 13221568645) (lf 13221568645)) (lf 15369281699) (lf 56630687899719) (lf 128108608659657)) (node (node (lf 14027071633) (lf 126456051843126) (lf 14027071633) (lf 14027071633)) (lf 163830319898658) (lf 123709085556881) (lf 1007735)) (node (lf 17593863946248) (lf 819754100241744018) (lf 6376087579) (lf 139105000063196)) (node (lf 53328528793629) (lf 69823216672799) (lf 141302345490649) (lf 3244315))) (node (node (node (lf 92918464454789) (lf 109961363914776) (lf 92918464454789) (lf 92918464454789)) (lf 30239724216359) (lf 43985364615176) (lf 15906726115)) (node (node (lf 46730922074131) (lf 125357211287616) (lf 46730922074131) (lf 46730922074131)) (lf 129753781928076) (lf 14430134419) (lf 2056403)) (node (lf 1269787) (lf 12349513892) (lf 139103053766813) (lf 140204578693311)) (node (lf 87046201075363972919820312) (lf 35738356260897) (lf 6778806307) (lf 3195179))) (node (node (node (lf 10537279629) (lf 138548935098396) (lf 10537279629) (lf 10537279629)) (lf 127005875298467) (lf 876635) (lf 139104127639781)) (node (node (lf 83418980840616371454885892) (lf 139652204838996) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 16040452267) (lf 120960776315076) (lf 7986667575)) (node (lf 270233571774595084) (lf 9076626847213796245654) (lf 9298167940976408625308) (lf 3195139)) (node (lf 123708011454617) (lf 869299194036617376) (lf 59380406698020) (lf 3178821)))) (node (node (node (node (lf 1335429) (lf 3211615) (lf 1335429) (lf 1335429)) (lf 55528894275619) (lf 112713432342661) (lf 531481387455791142)) (node (node (lf 3288604689) (lf 123157382692916) (lf 3288604689) (lf 3288604689)) (lf 128105521160359) (lf 1712209) (lf 140203773452463)) (node (lf 118209782210711) (lf 864788446912512144) (lf 123709622509721) (lf 2072701)) (node (lf 12819112095) (lf 68723570810909) (lf 140202699579551) (lf 3293455))) (node (node (node (lf 882795696314450053) (lf 3309935) (lf 882795696314450053) (lf 882795696314450053)) (lf 15369314469) (lf 127008023060679) (lf 128108541542600)) (node (node (lf 1812111379) (lf 1638472) (lf 1812111379) (lf 1812111379)) (lf 15771984035) (lf 123159329734800) (lf 1007715)) (node (lf 119307817394327) (lf 29140480991253) (lf 16846135515) (lf 69827243663423)) (node (lf 18143888220177) (lf 106115691372719) (lf 141302345474265) (lf 3244321))) (node (node (node (lf 110512261111941) (lf 138548666662936) (lf 110512261111941) (lf 110512261111941)) (lf 56628540137507) (lf 119311039013061) (lf 15772442795)) (node (node (lf 15944596496389) (lf 116561655005256) (lf 15944596496389) (lf 15944596496389)) (lf 4228259887) (lf 46734814781461) (lf 1728691)) (node (lf 87421711769747) (lf 279253416822489110) (lf 139103322218701) (lf 9445881521099197104318)) (node (lf 123705863954589) (lf 35738289143840) (lf 15504023779) (lf 3326257))) (node (node (node (lf 13758603405) (lf 1376296) (lf 13758603405) (lf 13758603405)) (lf 1035927981531652258) (lf 1925339) (lf 16980484325)) (node (node (lf 47830433718291) (lf 138552827412566) (lf 47830433718291) (lf 47830433718291)) (lf 1450033) (lf 531476438915366982) (lf 16577781975)) (node (lf 120957017759898) (lf 101717107974313) (lf 53332690034719) (lf 3260675)) (node (lf 1335331) (lf 9445602264933327044768) (lf 130307497681093) (lf 3211591)))) (node (node (node (node (lf 1409359877) (lf 3342687) (lf 1409359877) (lf 1409359877)) (lf 55528894275589) (lf 125908377247941) (lf 128108608413863)) (node (node (lf 9731940489) (lf 139650057355316) (lf 9731940489) (lf 9731940489)) (lf 128105521225897) (lf 5436448785) (lf 7449976913)) (node (lf 963870386419851410) (lf 3557187603) (lf 119311307448473) (lf 8389607484)) (node (lf 14966579355) (lf 1423205656064065564) (lf 53332689952801) (lf 3277077))) (node (node (node (lf 40134925950981) (lf 3244411) (lf 40134925950981) (lf 40134925950981)) (lf 12148056197) (lf 1646665) (lf 1925227)) (node (node (lf 10403111059) (lf 1867876) (lf 10403111059) (lf 10403111059)) (lf 15906201741) (lf 5704933395) (lf 811059)) (node (lf 119309428072601) (lf 29140413874196) (lf 14698569883) (lf 572024230805094462)) (node (lf 53328528777233) (lf 140200686117023) (lf 8302034753247350751392) (lf 3227941))) (node (node (node (lf 110512261243017) (lf 1277980) (lf 110512261243017) (lf 110512261243017)) (lf 10847144912193109418018) (lf 128107132035209) (lf 7315742821)) (node (node (lf 46730922074117) (lf 126457259802696) (lf 46730922074117) (lf 46730922074117)) (lf 7449468967) (lf 5704810516) (lf 974951)) (node (lf 119857371906203) (lf 531458844581478422) (lf 121510330736797) (lf 141304359002305)) (node (lf 88521223381137) (lf 106115691389089) (lf 15504007331) (lf 3277117))) (node (node (node (lf 385055) (lf 117659019165736) (lf 385055) (lf 385055)) (lf 26940786663433) (lf 7315529805) (lf 1957999)) (node (node (lf 47832446984211) (lf 138553498501216) (lf 47832446984211) (lf 47832446984211)) (lf 35737416572945) (lf 119311441748167) (lf 8523849851)) (node (lf 1302559) (lf 101717107875993) (lf 69825364451415) (lf 3350935)) (node (lf 3615787041520735256611) (lf 55530505183301) (lf 130307497435301) (lf 3195211)))) (node (node (node (node (lf 4630683653) (lf 3178861) (lf 4630683653) (lf 4630683653)) (lf 11342749859) (lf 1026937276964864197) (lf 8781695141208057757862)) (node (node (lf 10805715081) (lf 116560447045686) (lf 10805715081) (lf 10805715081)) (lf 8560081976655523119240) (lf 6510223377) (lf 7382859856)) (node (lf 18143619751945) (lf 12148170915) (lf 1008925627905540248) (lf 141304224653533)) (node (lf 8191210140627843104918) (lf 69823350956087) (lf 6510215200) (lf 3227927))) (node (node (node (lf 40134926082057) (lf 98966247473176) (lf 40134926082057) (lf 40134926082057)) (lf 1368103) (lf 44535120437257) (lf 7449960547)) (node (node (lf 14161240211) (lf 109964048269376) (lf 14161240211) (lf 14161240211)) (lf 96768433094796) (lf 14430150867) (lf 2023651)) (node (lf 972878685320454294) (lf 101167217918116) (lf 139103322218715) (lf 141304358985951)) (node (lf 53330676293657) (lf 1144019871287591070) (lf 9445746396616225063072) (lf 3162407))) (node (node (node (lf 1155085) (lf 117658213859356) (lf 1155085) (lf 1155085)) (lf 100617059377319) (lf 8560262138234951729288) (lf 7315693645)) (node (node (lf 46732801187861) (lf 123159530176596) (lf 46732801187861) (lf 46732801187861)) (lf 12819243183) (lf 990910679573217476) (lf 8523800663)) (node (lf 33537051025429) (lf 105015642742935) (lf 8265136760400524181660) (lf 141304291655872)) (node (lf 123705863938193) (lf 106115288670369) (lf 59930162520101) (lf 3244351))) (node (node (node (lf 1433759) (lf 138549740404776) (lf 1433759) (lf 1433759)) (lf 26391030841352) (lf 15906513101) (lf 8523735143)) (node (node (lf 10256777044239291965458) (lf 139653278580836) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 11215908654132681310224) (lf 9076798002144061571222) (lf 8523833435)) (node (lf 2080595991) (lf 106115288604825) (lf 12913288357932669026334) (lf 3260681)) (node (lf 15235063971) (lf 55530236715013) (lf 1044961022799544484) (lf 3342667))))) (node (node (node (node (node (lf 286739) (lf 3227987) (lf 286739) (lf 286739)) (lf 1351717) (lf 11953940565911115702276) (lf 61029808136231)) (node (node (lf 2214731785) (lf 109963242962996) (lf 2214731785) (lf 2214731785)) (lf 101716705222823) (lf 15906611405) (lf 13503584176538450182190)) (node (lf 118209782161559) (lf 11879653521) (lf 119311441764553) (lf 17114816747)) (node (lf 3468267126628559306774) (lf 35738221977629) (lf 140202833862815) (lf 3211535))) (node (node (node (lf 11074117765) (lf 3211631) (lf 11074117765) (lf 11074117765)) (lf 125906229436579) (lf 179226167279687) (lf 128108608659625)) (node (node (lf 7674638256168252833928) (lf 138550679928886) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 163834346455083) (lf 123709085524113) (lf 974947)) (node (lf 17593863929864) (lf 1482805) (lf 549490837693284378) (lf 140754468831452)) (node (lf 35736342749209) (lf 11732417495893667069982) (lf 123710025179297) (lf 3277083))) (node (node (node (lf 110510650499205) (lf 116558433779736) (lf 110510650499205) (lf 110510650499205)) (lf 56628003282983) (lf 110514274869385) (lf 15906726059)) (node (node (lf 29139004465171) (lf 126456722931776) (lf 29139004465171) (lf 29139004465171)) (lf 129754184581260) (lf 14698569875) (lf 2056371)) (node (lf 1270031589472165906) (lf 1499191) (lf 123709890928845) (lf 9445881521099734106334)) (node (lf 87046201075363972919820304) (lf 35738356162593) (lf 7181492323) (lf 3309867))) (node (node (node (lf 112710479126669) (lf 139648446742556) (lf 112710479126669) (lf 112710479126669)) (lf 127005875364007) (lf 181426532859980) (lf 15906726117)) (node (node (lf 1237015) (lf 123159664394326) (lf 1237015) (lf 1237015)) (lf 12819226791) (lf 1761367) (lf 17114783975)) (node (lf 121506572230797) (lf 9076653869361651826838) (lf 1826911) (lf 3219847)) (node (lf 123708011454609) (lf 1153027620231119024) (lf 55531914428452) (lf 3195205)))) (node (node (node (node (lf 1335443) (lf 3244383) (lf 1335443) (lf 1335443)) (lf 29139809902597) (lf 125908377215173) (lf 531485236082032678)) (node (node (lf 5436088337) (lf 125356405981236) (lf 5436088337) (lf 5436088337)) (lf 97318121808009) (lf 53331750395977) (lf 131407344877742)) (node (lf 819742003801809042) (lf 1466419) (lf 119311441666201) (lf 68727732019261)) (node (lf 14966595743) (lf 1423172670715232284) (lf 1144037465621479582) (lf 3326223))) (node (node (node (lf 1122313) (lf 3252619) (lf 1122313) (lf 1122313)) (lf 99517145063557) (lf 14362935495) (lf 128108541542568)) (node (node (lf 3422740499) (lf 1736788) (lf 3422740499) (lf 3422740499)) (lf 129204361715875) (lf 1728595) (lf 1007699)) (node (lf 101715094462601) (lf 33538661720085) (lf 14832853147) (lf 69827243532351)) (node (lf 35736342732825) (lf 106115691372703) (lf 141302345474257) (lf 3326241))) (node (node (node (lf 92919001391241) (lf 92369446043676) (lf 92919001391241) (lf 92919001391241)) (lf 56628540203047) (lf 114912455598217) (lf 16846250155)) (node (node (lf 29139004497941) (lf 117661166649416) (lf 29139004497941) (lf 29139004497941)) (lf 7449485359) (lf 5704925252) (lf 1126035161941164210)) (node (lf 120407194837147) (lf 531458844581576742) (lf 123709890863261) (lf 9445881518900173848766)) (node (lf 106113677910169) (lf 35738289045536) (lf 15772459235) (lf 3178813))) (node (node (node (lf 918820095555379332) (lf 105564391079976) (lf 918820095555379332) (lf 918820095555379332)) (lf 1384489) (lf 15705260236) (lf 15906676941)) (node (node (lf 30238650343447) (lf 139652339056726) (lf 30238650343447) (lf 30238650343447)) (lf 35737416622121) (lf 531476438915366934) (lf 16577781943)) (node (lf 990879889489084556) (lf 101717107974297) (lf 69825498701911) (lf 3285391)) (node (lf 2617548835) (lf 1153027619828400288) (lf 130307766132933) (lf 3227975)))) (node (node (node (node (lf 2483101701) (lf 3228003) (lf 2483101701) (lf 2483101701)) (lf 10773132748219717271556) (lf 117111747289221) (lf 131407143297191)) (node (node (lf 10805715085) (lf 1490998) (lf 10805715085) (lf 10805715085)) (lf 128104984289417) (lf 6510223433) (lf 7449976881)) (node (lf 1253401) (lf 3691405347) (lf 123709622395033) (lf 8389492796)) (node (lf 12819095703) (lf 1564735) (lf 6510329936) (lf 3326229))) (node (node (node (lf 22541666230281) (lf 3277179) (lf 22541666230281) (lf 22541666230281)) (lf 15369412773) (lf 44535120453701) (lf 7449976939)) (node (node (lf 12013723795) (lf 1884262) (lf 12013723795) (lf 12013723795)) (lf 11879620749) (lf 6107619411) (lf 679987)) (node (lf 119309428007049) (lf 270245118056103956) (lf 16846119067) (lf 572024230804963390)) (node (lf 53330676293661) (lf 140200551833775) (lf 9445746397716005191840) (lf 3260709))) (node (node (node (lf 756688309946753156) (lf 105563585773596) (lf 756688309946753156) (lf 756688309946753156)) (lf 96218610196643) (lf 8560262142083443769540) (lf 8389501035)) (node (node (lf 46732801155093) (lf 138551887888456) (lf 46732801155093) (lf 46732801155093)) (lf 7449600047) (lf 119311307530437) (lf 974935)) (node (lf 119857371898002) (lf 105015777091751) (lf 139103053717661) (lf 141304358772929)) (node (lf 106113677893785) (lf 141300197744825) (lf 15772442787) (lf 3309885))) (node (node (node (lf 148437157003280) (lf 123156577386536) (lf 148437157003280) (lf 148437157003280)) (lf 26940786647049) (lf 7315497029) (lf 7449960551)) (node (node (lf 47832447049751) (lf 139653010145376) (lf 47832447049751) (lf 47832447049751)) (lf 4362477609) (lf 122610110881991) (lf 8389615723)) (node (lf 2214846487) (lf 106115288703145) (lf 69825364451359) (lf 3178761)) (node (lf 11208532131) (lf 42336097181701) (lf 1062977070778040516) (lf 3244363)))) (node (node (node (node (lf 4630814725) (lf 3195245) (lf 4630814725) (lf 4630814725)) (lf 99517145063587) (lf 954875284611965060) (lf 9076843046387410583718)) (node (node (lf 11879456905) (lf 117659958689846) (lf 11879456905) (lf 11879456905)) (lf 8560118005452542083208) (lf 12396644407632368042000) (lf 7382859824)) (node (lf 144128933447761928) (lf 12148170899) (lf 1008925627771322520) (lf 1153060609606910172)) (node (lf 1318945) (lf 69823350956079) (lf 123710025212113) (lf 3277079))) (node (node (node (lf 9740061028098951421956) (lf 100065759117336) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 25841275035683) (lf 43985364631620) (lf 8255299691)) (node (node (lf 945853788618670227) (lf 116561118134336) (lf 945853788618670227) (lf 945853788618670227)) (lf 129754184630436) (lf 14698586323) (lf 2023635)) (node (lf 972878684850667656) (lf 12349513906) (lf 123709890977949) (lf 141304358887647)) (node (lf 53330676293649) (lf 1144019320927797406) (lf 1859683) (lf 3211559))) (node (node (node (lf 1207006482650996740) (lf 123155772080156) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 127005338443943) (lf 8560262142083443769480) (lf 8389501005)) (node (node (lf 46732801122309) (lf 125358553464916) (lf 46732801122309) (lf 46732801122309)) (lf 16040468655) (lf 120960776315090) (lf 8523800631)) (node (lf 33537319477269) (lf 7010591510958326464662) (lf 9298167940976811344028) (lf 141304157438144)) (node (lf 123708011454621) (lf 141300197695665) (lf 55531981545509) (lf 3277119))) (node (node (node (lf 11678236816) (lf 139649252048936) (lf 11678236816) (lf 11678236816)) (lf 26391030824968) (lf 14027432077) (lf 7449927727)) (node (node (lf 100615582834835) (lf 138553901154406) (lf 100615582834835) (lf 100615582834835)) (lf 11879702697) (lf 9076770979996205891734) (lf 13946306041455445885018)) (node (lf 6375596059) (lf 864792845495992488) (lf 12913288357382577635358) (lf 3293449)) (node (lf 11476983971) (lf 55531042086981) (lf 1062975421309026468) (lf 3178833))))) (node (node (node (node (node (lf 141839281831940) (lf 3277139) (lf 141839281831940) (lf 141839281831940)) (lf 29139809902627) (lf 117111747322053) (lf 531485236082262086)) (node (node (lf 3288473609) (lf 116560312827956) (lf 3288473609) (lf 3288473609)) (lf 97318121824393) (lf 14832738445) (lf 140203773485287)) (node (lf 100615985488019) (lf 12953460881) (lf 119311441764505) (lf 17114816731)) (node (lf 10805829787) (lf 68723839311925) (lf 140202699612375) (lf 3244303))) (node (node (node (lf 13221601413) (lf 3244399) (lf 13221601413) (lf 13221601413)) (lf 12148088997) (lf 179227241021511) (lf 128108608430249)) (node (node (lf 1204243) (lf 139650191573046) (lf 1204243) (lf 1204243)) (lf 11745452195) (lf 123159329734856) (lf 974931)) (node (lf 88520954929289) (lf 33538661834789) (lf 14967087323) (lf 2089087)) (node (lf 53328528793625) (lf 11732696719620923834398) (lf 141302345490593) (lf 3178785))) (node (node (node (lf 92919001325701) (lf 117657945423896) (lf 92919001325701) (lf 92919001325701)) (lf 56628540153895) (lf 114912455614601) (lf 16040943843)) (node (node (lf 46731190509587) (lf 138551351017536) (lf 46731190509587) (lf 46731190509587)) (lf 1433647) (lf 981902380739747986) (lf 1859795)) (node (lf 1270064574955225115) (lf 30239992635415) (lf 139103322218709) (lf 9445881521099734106302)) (node (lf 88521357631641) (lf 35738221944865) (lf 6913024035) (lf 3178801))) (node (node (node (lf 10537246853) (lf 98967321215016) (lf 10537246853) (lf 10537246853)) (lf 819750800968704162) (lf 1794253) (lf 16980484331)) (node (node (lf 17044108140563) (lf 125358687682646) (lf 17044108140563) (lf 17044108140563)) (lf 16040452263) (lf 47834326425623) (lf 17114783959)) (node (lf 121506840682637) (lf 9076653868811560468630) (lf 53332690034775) (lf 3227907)) (node (lf 8265006124671624773776) (lf 1153027620231119008) (lf 486444291670442020) (lf 3227973)))) (node (node (node (node (lf 10872832132) (lf 3277151) (lf 10872832132) (lf 10872832132)) (lf 55528894308389) (lf 117111478853765) (lf 131407277777095)) (node (node (lf 5436219409) (lf 126455917625396) (lf 5436219409) (lf 5436219409)) (lf 101716168319113) (lf 5436448841) (lf 139654017663150)) (node (lf 963857191877664914) (lf 3691421747) (lf 123709622493385) (lf 8389607532)) (node (lf 10671579287) (lf 1423205656265465908) (lf 1144036915530088606) (lf 3178773))) (node (node (node (lf 22541666164741) (lf 3187075) (lf 22541666164741) (lf 22541666164741)) (lf 125906229469349) (lf 15436677319) (lf 128108541313192)) (node (node (lf 5570224147) (lf 1753174) (lf 5570224147) (lf 5570224147)) (lf 128654538793122) (lf 5839167571) (lf 1007667)) (node (lf 119307280507017) (lf 32988906012708) (lf 14967070931) (lf 69826438225983)) (node (lf 53328528777241) (lf 140200686117047) (lf 141302345441441) (lf 3178789))) (node (node (node (lf 110511187435657) (lf 98966515908636) (lf 110511187435657) (lf 110511187435657)) (lf 10846928735012546469922) (lf 128106595131529) (lf 9224444023324234498218)) (node (node (lf 46731190542357) (lf 123158724870216) (lf 46731190542357) (lf 46731190542357)) (lf 4228243499) (lf 5704925204) (lf 2023543)) (node (lf 120407060603027) (lf 531458844581576726) (lf 139103322218653) (lf 9408965512754617893054)) (node (lf 123705863954585) (lf 35738154827808) (lf 15369789603) (lf 3195197))) (node (node (node (lf 253969) (lf 109962437656616) (lf 253969) (lf 253969)) (lf 26940786663461) (lf 1679437) (lf 16980484301)) (node (node (lf 47830836387863) (lf 125359358771296) (lf 47830836387863) (lf 47830836387863)) (lf 3288719401) (lf 531472590289027094) (lf 16577650871)) (node (lf 120956816408716) (lf 106115288719529) (lf 53332690001951) (lf 3293443)) (node (lf 6644080675) (lf 1613893) (lf 130307766132901) (lf 3342663)))) (node (node (node (node (lf 4630585349) (lf 3309923) (lf 4630585349) (lf 4630585349)) (lf 10773348921001831055364) (lf 125907840311429) (lf 9076870068535266394310)) (node (node (lf 11879456909) (lf 105565330604086) (lf 11879456909) (lf 11879456909)) (lf 6789194545579406164104) (lf 53331750363153) (lf 7449747505)) (node (lf 18143619768341) (lf 3691405331) (lf 1008925627905638600) (lf 141304224768237)) (node (lf 14966579351) (lf 35738356211759) (lf 6510329888) (lf 3162391))) (node (node (node (lf 40133852274697) (lf 85772107743256) (lf 40133852274697) (lf 40133852274697)) (lf 15369281669) (lf 40136939708425) (lf 7315742819)) (node (node (lf 14161207443) (lf 2064508) (lf 14161207443) (lf 14161207443)) (lf 15906250893) (lf 5839151123) (lf 549504032302579762)) (node (lf 828750302635278472) (lf 32988905898004) (lf 9224371956933029675162) (lf 572024230268092478)) (node (lf 35736342700049) (lf 140200551833759) (lf 9445746397716005126304) (lf 3309861))) (node (node (node (lf 900803498022609028) (lf 109961632350236) (lf 900803498022609028) (lf 900803498022609028)) (lf 100616656707747) (lf 7969930299079227113608) (lf 68726792478821)) (node (node (lf 29139004465157) (lf 139651399532616) (lf 29139004465157) (lf 29139004465157)) (lf 11879702699) (lf 121510330785989) (lf 974903)) (node (lf 1286173) (lf 105015642841239) (lf 139103053652125) (lf 141304224555201)) (node (lf 123705863938201) (lf 141300197744817) (lf 1876069) (lf 3326269))) (node (node (node (lf 1302673) (lf 125355600674856) (lf 1302673) (lf 1302673)) (lf 26391030841380) (lf 14027432133) (lf 8523735147)) (node (node (lf 10256632915856673923090) (lf 126459138850916) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 3288670225) (lf 9076798002144061571270) (lf 8389615707)) (node (lf 4228128799) (lf 106115288703129) (lf 69825364418591) (lf 3211529)) (node (lf 11476967587) (lf 55531042054213) (lf 1062977070778040484) (lf 3260747)))) (node (node (node (node (lf 9463472261) (lf 3309933) (lf 9463472261) (lf 9463472261)) (lf 125905424130211) (lf 1026932878649892996) (lf 9076870068535266164902)) (node (node (lf 14026940553) (lf 123157516910646) (lf 14026940553) (lf 14026940553)) (lf 8560118009301034123400) (lf 123709085556937) (lf 7382630448)) (node (lf 17593863946260) (lf 12282388643) (lf 1794139) (lf 140754468946156)) (node (lf 18144022470681) (lf 69823350956063) (lf 141302345490653) (lf 3326231))) (node (node (node (lf 9740205143287027277828) (lf 1245208) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 30239321546787) (lf 40136872591368) (lf 4501501009324950700074)) (node (node (lf 15944596496403) (lf 117660629778496) (lf 15944596496403) (lf 15944596496403)) (lf 1062946280492531852) (lf 14295916691) (lf 2023603)) (node (lf 7969822190145161576584) (lf 101167217918116) (lf 139103053766869) (lf 141304358887615)) (node (lf 87045020344130017658339344) (lf 1581121) (lf 6913040483) (lf 3227943))) (node (node (node (lf 1207006483456303108) (lf 125354795368476) (lf 1207006483456303108) (lf 1207006483456303108)) (lf 127005875314855) (lf 8560262142083443753096) (lf 68726792429645)) (node (node (lf 83417800140907063963435012) (lf 126458065109076) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11745452199) (lf 118761551708356) (lf 7986798679)) (node (lf 144131132739452940) (lf 9076653869361651925158) (lf 9298167940976811278492) (lf 3162371)) (node (lf 106113677861009) (lf 141300197695649) (lf 59930162274341) (lf 3309887))) (node (node (node (lf 1187857) (lf 100067638165556) (lf 1187857) (lf 1187857)) (lf 97318121824421) (lf 14832738501) (lf 8523735087)) (node (node (lf 118207768879251) (lf 139653412798566) (lf 118207768879251) (lf 118207768879251)) (lf 12953460911) (lf 9076798002144061472918) (lf 17114833147)) (node (lf 4228112407) (lf 833265998702641304) (lf 140202833862875) (lf 3326217)) (node (lf 15235080355) (lf 55531042021381) (lf 1062977070777794724) (lf 3211601))))))
set_option maxRecDepth 524288 in
private def p2480239 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x137c3658340963f1b1c3104b1d872a0d9a58dc65105892c6619f86cb09bd2c5e0668124962b03540924b13840a0a5a588c6b906bd2c3e2578b0d87ee1342585c05308b52c262e285c712512bd60168af495ff2bfc583c6ad099d2c1607680e912752c0e1078930957b0fdc55e4b01892a110a57fc4d30e1e0fbc32885fc95fb0ccc57dc6b5099d2be62b2850095ef196455c4af5847609ea579c0f10dc60d3a578c30715df0bfc03e47c785f61f1c03a4aed835e166a575c78500e92ba62118ae78b7e181a572c20f15c703341994adf8d862b7a570c6c309c12b7e2dd847709b52b760c9815495b701ac1614ad980ea1ff4417878295af097c1af4ad5836a0f3a569c4af099d2b4611a8340959f120c2fe4acd846a0cea565c2350bf92b260678aa8958f12542cd4ac582120d8a561c2050675229e36b88a695831fd42324abf895e133255ec5bf0bc12aee08284fc95730fdc2f44ab7805a09f255ac1bb023d2a260598a889567036c5574ab18bca1ac42684aaf87ee134a556c10506c12aae1ca835e955306bc5524aa787de134a552c03b02492a8e37f88b8954307540b84a9f8da623fa54ec20506652a6e31285f6953303542684a9781aa0cca54ac2eb07c52a4e0938296952319bc3924a4d93fa1c043618a4c951f095c1af47f7882617f23b6c4650eda1fda546c06b05892a2e16f81fd055d2a260c78154950f00ec0904a858d821734497871c950710442fd4a818d56178a53fc69f087a19cc210862094fb2964118829d0bee17ec24080230839257e0e7895e94f712542204a79820a0d8a53bc5cb0dd610ac311861c929f1b844a74a758db61bcc5014a73848e09da538c24704f1297629f8a5c94df035419b4a6d890a19142364a6b80ea0ea4534c78910521f72533c6590e212996118829c94c70634530c0a100f91e3e00380e10ebe20bc3c74a5f846e088c0074a5d897a138252dc5cb081a188c2fd4a59846210642fd4a578b0210b252ac10100f9294e0ce83ca94a312f426d4a4d926a2932527c3af0e8d293620384da9497028416e807c94931c3c35686f70dea133c266846501ba100c3f8882f0fc51d863b087f108c9291e082842b09f9291633d856d0e6d290e2df85e2948320c43b14a3f85f2126c3504a3d8862189c2164a3b8de61c42488c6dd073619ec4884a39810e02141e64a378c6a18ec2f04a35832614c42c64a33895e13b2518c43f011210f2517c331145b1ad426847398b7e1b6430447378e721a8c39b4a2b8d521abc39a4a11860628424e9c1e313a5282e28a8a0a94531abc3894a27881a17d2512c67b0d35288e360872294431bbc1b049898ea6262250fc42b0a0128763f98464943716143a44a1986320cf250bc751142b1604373874894270c7c4b847978f2e1d843e683929423086c14b4a0f8aaa283625d84dc9417075c09c4a098f3e281e23287738ee61fea502c9311129280e2b6873494031b1c26e49ff893e16ea4fec7010e0611b24fdc85d10c621944fcc75113a927de1d883b300f927d612d807c93e70e1c42549f1843e0a724f7c5cb0be927b61c2833693d708841a049e9846a279e33585f693cb1b4c36a8879085621ca4f1c2210675278604383ce93bf097c14e49dd8dfe1c724edc42b0dd613f24ecc00f097e137a4ebc6150e9d275637f899093a71d5c1f649d1881a17ea4e7c257063e0d8a4e6c3af0dd21d1a4e5c5bf0bc9272618c833a938f096c4dfc9bf0756271635f836493870b6c4e0c18b00f926fe1d5835c937b0c0412d829e93770c0403e49b9843e003a4dbc4bd09b926d638f87250e0224d24d9c6c709bd26c625784d0935f1b9c27d49ad885618723d0c8310f4126ae181822706ea0a5a4d4c66b0e3d269e289813c8f8720c43e149a58d8a1c8a4d1c37906f6220a4d0c4bf0179267e28a81e3027d26761bb837910d9266e33e8675133301d42328785132f20c43f9455f88d6157a4cac3ef09bd135636384d50bf5264e2a484dc93231c7c4c7c721131b199c49a498b8aaa1c824c4c6ff0e3d261e2a384dc930b12ec27e4983863a0cf24c0c1b50b2d25fe2e586250c3125f618e897b8636003a4bcc2f512ef19ec34e49758ada165a4b9c1ad079d25c6190800e92df12ec27d496d8aaa1c8a4b5c2470c1125a62a6853d08d9259e25d84f692cb19443884963897e13724b0c4810839257e0f0807c92bb073403e495b805a048a4acc07500821e0c417877492af1b8430486b306a125563f7878d80ea1dcc3c64953839a077c03e426b83fa09aa4a8c1d103ca01f24a7c24706992536102832e92971b844884949841e0cba4a3c4af0d6d251616282c103ee0aba4a1c54508d925060dd83ca927f06d41e5493d86ea0f9249dc00700ea1d8c41887849273001c3b4c7690ecd24de1878330926b14fc499c55108d924c61878332925f14ec2a5846c925b01dc03c83b892570ff4494c00708ca1d9c41687f4924f151c38e492588d61582491c37b07d9248606d83308f8f1e0c41787c6923f089c19d491d8e0a1c1c236491b83b6072c03e491983ba0fa248bc21d045a003a48ac8ab116622b4489c3f709991d963c287870eca1da43b1879b000e08fc07b4911848e1824359834c921f1b8c07884ee921b093433e8608921703d42b78399121313b435a834e920f12442cd49058ace165a481c40d09b5) (ReplayFast.packedGroup 6 0x8ec339861a924b2924505892497032eec42949258e1613245c583e307d20dec3aa85ad0b3e1c2c26489250a2a04542198bbb10a22e04432830f0de62db4387865910be2f6442d8bef09f20394096835108ba091c311886097df1084215886117db091c33d860c94171c2c2648b8b14920f8c1bd89190b3e16b43aa8515022a10cc5eb8895117221ac18786f316da1c3c328865911661734505812d17b222bc27c8449088a17d2505c515141603941a8823b048e22d43118a7708be22bc27fc3ef157d13e627c86bd09fd2f6655f8ad301ba03241968ba897af2ef445c8bcb87162db25d2c7bd0f6320c43d84b1b8dd610ac27f4a499776214c38584c914920e5428a8b8b13ee2efc44a88b90aca0c3c1a6834f0de61ccc11d80e50e1e19cc33d8a0b0276196445a83d51166188c2e585b9088e186a577c0e50275292628a8b8b094a013c2b085270b720f540a041659152059452486a70dae2ec441e4a498e1613242ae8beb17ae2e940e48aef0e1613242ae8ba502ce0674219883f112a22c45a480d50b362bf42488205163629225d2c43317960bac181883f112a22c443580d515fa133c269801d040e12cc5a48ba5169d2f4e3b087e297972fac19283e306fe2f4c3148bca97af1c2c264855d064a0764183806317ae2f625f5cbdd17c30e5441f8895116227dc06a830f069a0d3c45c8afd09a61bcc399801d03da1c3c349867f0b3606e45824bdd8e1613242ae807903b20c1c03181690a5a1564234848512892f6e0728b87805a04e20b2c70b099222a45c58bdb02ca0c0c17f8b86974f1b5c44a4b8785d6045421988b1174e00b444a886b165e09ec5c388b30476091c5a888ae974f0bac08a843300fa225443588b1170e22bc286810302712e1e5a48ad3170e2e9c13e4b8796922afc5698b4f002e03245d38ba882cb22a438584c917162f741f1837b07d21d6444a86d702ca00b444a86d70e4e0454264870b11622d244598be1115e2fa43118b8697d321ac1878bcf116a091c1a8827b02fe2f9e17782f717c70e9c534ca6900e91e26414878897c31b5c4358b49116610cc2578ad301ba03245d382790476091c45a86e50b96188c30e8be108420d242774ba7865a2e9c38a41658e1613244548bdd17b62e2c1f1837b07d21d645f1886b112a0c3c5a488b302ca143409c80e506a208ec1238b5194ee22d20b2c70b099222c45a488b3061e157408a8157115e12bc55f8ad307de037406481650c4622d4123835116a211d4238870f0b2a1aac5f2c4e90c152d465a8856709d22c2430541658aba116422f8421086204c427586e50b9615945f2848702ca24740cd874f0d1601f25f2c55d02d214b42ac8469090a0b044a282df05c618625f1c47909552f8644a830f10d62f3c1a6834f0dca172c11d824301ea1d9430c80750ce62f7e24d82f70d3d2f765ed8bdf060627dc5ee4bdf97b61c2c2648b8b13ee1d641f6837b17bb229c1ca8bcf112a2efc187834d16922f1c11d8a7711652f6e38584c90aba2e2c183804f00c62f6605284790ab214b40b44bd783b201441bf83e297ab035441f4bd3907e225406a8931099e134c10286ad07de1c3c32885df0bfe22ca5e8c6510e1d229e36888a6979f225443588b5179b0c3c4a74bcb912a2d244594bc98daa1b5c44e4bc7916222e45e2c56d115d2f0e187834c97830e2c4294bbf872a2d7c45c4561814a121c0318560977b25a44294bbb87162cf25dcc4af01b6133a5dbc20f14852ed61c5832e9767036c49b4b7b8a122dea5d8c0d5099d2ebe4fb807d05fe0fa25d6c0d515a52eae21584f6975311d420187e50fc620c441787770ebe001c11f827704f20bdc01f4ba781920374196820716ee2e9600384750ee2100c3f087e897470e2c1984ba1841e0cca5cec0d509a52d2636b830f173a2d2449884d3099e177c5cfc6ad0e1d2e7638a8b770bbe0cba5a4c32d17322d24266870d1737176435b4b998d62132c2f24b9781fe13ea490c38b124117e611585cb0bf12e5608284fa97270d841af810113e92e46082813a971f096c1af4b8d8c8211b25c5c1d503c615725c3c50d0dd610ac5c38559171314a429384f6953f1b4454f4b8788fe11e422a4b858d9613ea5c1c3ad075601f25bdc7550dce16042dc8479094a24745bd4b8192d221324ddc30913752dfe1da83b700f92df6082813e96f727dc3a44b79809a02923a6c74d0d721d2a492c46912492dde3898b758d5a13325b9c4af09dd2dc624a86a08ac728a4197455d8ac6119c2ae4a65809629925b7c6a906612db6379871296d7039427d4b6981ca159427d4b6787ee2ac25b2c051053d2d8e514833096c312d42b384ea96bf1bcc39a4b5d80c6074c0b84b5b8dee1bd42324b59905e1d7c00347e7905a1f9a5abc0d501b606fa5aac0f102412d4e029829e96a328cc2ca859702ea125424d8403037e1f9441887a8969f1a8424a847114912d3607284ee969703a40904779905a1de25a4c4cf168f1c545a2c70f065a2a025a1c6e50ba61b324e3c36f138d2d0627e84ff0982163259fc30307c92cf606d8afb95f60cc259dc5551673138427184bb0a352cde1ba8342966b0e1c4644b338ff61192598c0cd06612cbe107827c965b19443914b2b861e0d42594c55509b92c9e25d850509b92c9629f85369647125c22049c186c60d8417289c09643)) (q (ReplayFast.packedGroup 6 0xd9a5fac5e317e71acc1994bf1973e133a5f5c2ab04052f76336866508d91da600387690f4504b60968b8094db1bbc085836094931b143a4452b8a56149c3a44a1b87162d8a30ac6c506bd16ae28584fa825b04b430a85ab1151246608284f88b57246418182ff060e29b42d58371107e03541ee854d02ae01f452486e9123a286a2d5c1dd12320c0c17f830714da055c1f387550b5601f45ee8be9820204ea536c3ad00f924660ee8a6d12320f8c3aa836f06e2055c5eec83f01aa292645c886b177a18cc5244a6d8a7a2e0c0318bdd107e035457e8205058a29b415d4bdd9706018c0ee853d06e20fb42d58169151204ea3b2c6f30e1d185609688a90eca0c1c17f830300fa2e0c0e484c90e162f741f3875914ae1ba4080836506c21b14365831f142609a40338137027605a402481930a2e1d3c30a850097170ebc1b2476591521c2c264812d0eca2f741f183e51716059c0ec81c90eb201f452b86e904b60d7c3628a1304520b1415d8a6d05c6149c3a74bdd86de0dc452b4bcf81aa0cc252bc83f01aa2f5c43547f581aa047a3b2cbdd1705111e06a8afc82cb035449b412d825a111c0b2876517011fce1bf83ec8ecb22ac0ab883f177a035457e84d3040a0fdc45985cd15fd04b609688948ac3036c5b1412d82ca22ac36b8bbb0e1613244548b8b088e05945c08bbd0a9a18cc09682eb06060bfc183886b00fa158445c8755123a27dc2c287490e9a1b9c3728673115e2fa434f843b157d158608a86f316da1c3c3b2865d115e2fac285858302061fd45fa412d8dae2e042a68bbb177a0c3c38584c917162fc41bd812d0eaa247448c8395069a2f3c11d86e50ba21a1c3a28a570c4104b636b870b09922e2c1878b8117e20dec4358bbb177a18cc29e811511721fcc3798b6d0e1e196432e88b315b62fac45787f50a162fcc1ca89190b5a167c5fa810301fe04b452f856117f30af45fbc2a900f92fd609c84f9005a108413e869908812fce1a7873301ca1a545c34bf187c60fb41ca85ab15df2bbc1a74bef895e12cc07c4b87970e09f25f5cafd099e08341038be1896612c44944adb8dae1d9417782f70d2a1cc44b4c5770ae626623b2c6d7095e2afc56983f901920cb413e8277007210dc12184ef01ea1d9403a47f38ca21c3c35686f3099a0fdc4b4866511f51dce5cc84cc8ecf108453d455d8aca1652243c4650ee61eb2223cba70e1613242ae88a902ca0c9445588b1090e0c0c17f830710d601f424a817303921654223883f17c20dfc06a83e715a61fcc3938758888f121c1758165115622a445884950d4219442ca85650e1613242ae830705fe01f40e4830310d622545a488b3022a111c3b38103033614b40a5855914be11a423f8adb055e2d5e2e785fc890f059444a8b4911661c2c264855d11520c94243883f01aa2bf426782050d5a1c3c32882c5151a018c0b385590a4e2d5c1bf8beb07c52d5e41f80d509a60fbc57e8205099e1ab438786510bfe12bc45784ad09921474385862517c210bc1f484f70dce1d62243c1650e16132445488ab116222545a488b3061e04545c58bef10d6111c1f4876709ca1d6424a8ac70e4e1b9c2ca81790aca1fcc3fa832f090e1bc4386874f0ce61a6a243c0dd11621c2c264855d02ae1c3c328865d17e6147c2ac8469090e2a344a2816914be0b1c54480bb0a02281e2108a7b00721d2a229c45300e91fd606480dd040e0cb4003871316ee1dc437b86f507e2281a3f9cafd099e083410384b30962001c2be87710fc2204a3b3c8b1115e12bc55f8ad307e20fe406487f10ace15bc5638bf316b61fd43f9882d10621d9c3d4800716ae081c5f84bf381921c3c3898655065a11943fa87f3105a20c43b387a9000e2d5c5f8c23f007209e23f8c595086a13aa223c165115621ac4588895169222cc18788a90e1613242ae8157072a2f744fb8bcf069e0d3445c8bbf030208ec37985690e662f1c38786730c6a282c2108ac70cba29ec23280390fe2111c0df4bef8e1613245c5837b07da0f8c5ee89f70eb1282e2e586eb0c41248633986208e9701d40df84538f06111e41787a682cb22a40b284470e961aa436b845312420774428474b8e962eec5058837109a03545ebcafd099e083410386ad096612c4003870f0ee2195432e8a0694172eec41b80d515fa133c26982050d5a0fbc38786510cb22fc442f474b912a0c943a5830306fe0c0c18381dd14160f9c3aa8bd7107e21ac45c863301aa29263798afd099e134c387801d040e12cc258865d1251282e187839517de1424505474b83ba0c943a5837f07da0f8c3aa85ab17de01e403b83bc8e97077429e84c90e161d2c5248bef12321d5441f88b901aa1bcc57e84d30e1e08141f786510cb222cc5f8c6290bfd2fbe1ca89f7061e0d3c072883f1172035457986f3099e22bc39984ad13b62dee33d88b494930c3c28485ab07d20e54505c83f124b2bcc457474b894a01442b044478e1613245c5844708a72f245bd88a6888f2e044928303060e0bfc1758157088e225428a870b09922e2c5de886b00fa114c45c87550e0a16142dc874b091619cc34f44538a2a045421986f316da1c3c32c8bd9115e040c2c184f9084210ac5f688b4888f145438584c917160e541eb83d100fa27dc44a8199032a16e44cf844708a60c3c5de8bcf11720d342e886f30e66) (ReplayFast.packedGroup 6 0x2bac33c8ac099b309f408d83cc99af00ec13c4cd5863a0d02669c31906d20cf22b5c56b0b2d33461028ccf86820d0c18c8380999b06dc0924ccb88e2134a664cb2d0d4120ae03a882b0d09331e3f38402998b00bc0924cc385de0b4416a82770bbe1a72660c2ef0d3e1a8416985df04ed1f5600387d4997f11d42694cbd85de00ec24a827b05a61a7a65dc02f003a09f265cc4910b2932de6478789101e2b4c2bc4cb5803a1d8c3de4cb3991e15e2658c3950eb132be47d8cad8cd61c8a655c1a50302047a654c1b9193d329e25885690a49329625784b31483290407d4ca395d631343b14ca182ee05e439a41c588a6071264fc03505ee126c0484c638d421a742488c62993b19fc3994c9b992217a41fe88149447288c2fe49218476248264cc2330685325e32d8ac0992b19ec36c87309927166434b87369923194c2e085e2991f12c426743d586c60f541b34c8d8cee194c34e4c8b8812188c2fa4c89847609941318277055e081415e82c3012e0c2a643c07b00ee0c2a642c3ed07ce0eb45784c83847603941b34c81895e31ba63fc03b165d31c663884fc98fb1084339861698f70e741cf876e98f32a240b64c778cd2198c2364c758c821a32639c1bb035a2172638c10b0b1a13da637c0cf099d31b611c8a8298d70fbc2f242dd85ba1a32634c3f70bc9319e339869c98cb125c2468c5498c719dc40a4c61884210f2501c6db14051d6636c875898bf1dbc3f6842698bb1b841238c5b8b7e182a62cc48b0d41315e62981af0f12047c2cb81610f4a03a42b4814898ab15a42b8899898a700d40dc812498a300ec13e40b1896603a40584c4f85ee09f2626c4b3099d312e3378c498cce11b2623c7cf15d5311640888ae8e7b13e427e873d0d8e185a621c491133131062b2842109f130fe36384f6987b0bd41e64c3b807629ea61cc7210e4a30de3808703186b19bc2364c31848630c2619c5650b2d30c611f8b04985f0fe42694c2d92aa10a2615c6510bc525862fd89610bed30a637286870c2d309e0c780b30225309636184dc98470bc4610c65513310a2611d835101ca04e4144813a983f1e344094c1d903a039409c47418b761d042d94c1b860a0bf403e4c0b86060dec1f14b2589f213ec375842e943b1734366483586220c4c49c4833890a1204270483180860292417c5690ada2ccc3b687870ee220b62e186b690531b2c2704823909a083c42f481d861e0d3a30dc61b0d76187a40bcb5912721ebc560865f042d20463718c0a8fc31c0c59247718fc21dc23ebc7e10fad1f2e3f087ca8f731f843dc47ad8fc21eb23cfc7e10f3d1e563f087948eff1f843bf44659022119203ac81100e9001e40880068efb20443be476b90521daa3dac8290f691dee414877a8f1720b43c544b9905a12e23dfc82d0f7d1ece41687b28f3720b43cd4791905a1e423f6c82d0fd920564188a1c8ec720c43b14809906220723f2c8310fc91f3e41887ce8f0720bc3c14807905e208a3ddc82f0f75201641788088dfb20d437e47f990661bf22e4c8170b911e2e40a85c88973201425c4787900e12e2232c7f908c901d63c580748f071e0c03a476f8f0e01d2003c76f000d1dae3b580068ee31dc40034be785ea2f9a5c9c3731725242e371890a970303545b34adf8a8a2b7a486c6e1121917e631285f8964b12f459249eb863627aa4dec36f1379278e18d89e284d70b7c13543bd877a2e0260cc4a500f9305e33d8c158b7e1822609c6a30e2530465838712981f1d542c085b4981b1bac2158616981712bc07884ec961710ac58547898f1201d2520c00714821e62602c6d11171300e1898311041a24e25ecc4b30d6d29a653483a4977f03545b74ba981e20d425adc6510ec92d262bc899788ca265c40547638ec6001a56dc057052d2a3634e869b0ff7023c3e343bd877a04b441f80d515fa133c26982050d5a1c3c32885df151a0b1415e88b300c61fea3c2c043052d0ef6454812d077a0dc41f18b5d17051d6633d8732877b22a409683bd07d20f8c1bd87590eaa225460188a7061e21ac5ae88b90de604545a489311816037406485d702e205ac03580670f0a0cbc15e8a5f016602ec387865d0caa2b6c5ec8ba9115622bc266851513b61ac445a867b12d52b6e08a843315b60164457850b02712d26102820f058a2a3415e88b30ff7019c0b5878596b61fec03e475991520ef41f1837b025a1e143ac8b5d112a2d24459817102d601ac033891d16b601f43fd82bd14be053c23685cd0d12193a3acc70b11520ef43ac83e896b705340a5846d001e297c5a7c2ab05791fee15482a708da053c00747859162194438788950d5a21ac5a484cf099a22cc06e80c9169e2f740b8816b05de0bdc0a78067001e07ac00387710ec61f8441887fb0f0a2d6c03a84910b3605e42ca494795a622ba40cc5650e9d0ef6454812d16ba27dc1de8c0d114e0e5408a8895117221ac18786f3069a0d3c4a78bbf0e6608fc0c08677180a24c406e80c91816001c2eb87710ec61f8441888190f3217244a380f8980b081415e82e1180930365ae89f718050ef65ae89f7180605ac0c883bd05c20af41158c0b917230264598c078cb21d92602c07d032205aa601c6510eca22e2600c5910eb1270e05089c297ff173c1014bfd8d66178a5fdc10906c11d7e00382170ebe20bc3d749d793ae))) (q (q (ReplayFast.packedGroup 6 0x2ccc429877102e205ac0f580631a82052c5d74d4f8966134268ec83f115a1f7c68b8d3b1a3a1ab437984cf1172033c06180d310a605c40b58853077e0c94031838d175e1f440a5893903d6350268ec3bf107e22b46b38d1d1129353632f84751a9e22ca68ecd251a9a214c0678ca9099e1c3c35884b10cb2195456088b30fce08d45538d1d0b96067c45a8d6f921a26626a6cd25064a055c1c687d30e1e196432a88b30eda08d42588d4d099d31162b28581188935b61f383ed060e27da6b5c1750302165a6b4c79f1025359e1b48c849acb0b4c16682769ac7086413c4d618b8217826afca8702ea2a926aec6b10c15342e5ac8d0a9ab7034c49c4d599582170c49c4d5788421402688c5811a211f7e68b88ad0fbe355652b88809aa703541c38b628fbf20fc4568d170fbe34ea6a8c815158632744cc4d1f81da047a3efcd1f0fbd353e26982351a99347e32a86590cba22cc11a8d4d1a3e2a9c26788b10b7a1b242e586a70eaa0cec45a88b906d219ec304824711293536067834110a60c7418d8d408fbf1f7c38a4d4b8eaa22c23efc3bf064a1c3c35186ad099e033c06180d319a6214c44a81710fbe24e43e8838c9a930bdc5614d4785da0e741e44d3b9a76345c6988d458cb222ca6a1cac10fda26642bb84249a77345c69d88ac9a83003c69fc06702e134f616a89989a7720fc45482f50d421c3c35686f50dee1334267801b08e2030c5998ac10ee21f9c6758d010076100a69cc3ff04222ac269bc2070ec534d64be83409a6712c42664d31846a333a340c6810e6534be1798d2d836e0f3a695c1a701da048a694c03b087d349e33b87329a4700ec2204d1f98a6347c0d38d229a4b19743874d2389a6323c4cc876105de32f43f18cba9a43046413c4d1f991e2f4c68e4cbb9976100a68ecaa5024a134c01784029a371ff424e4ceb8b8633aa553c651154e17f268cc5cb0c4617da68bc14310d534561d78a149a270e541e54d118a1216d2687c4c10d99287e3758a1e8287050c45b4c31869a30c41a74d0d96b209f4685c7af043134261d7836907cd33666688cd89a0f06dc3b74cf799ee048a682c02f042209f2681c1a50795340613e81ed04f533fe0d7811e99fb0b4c13d4cfb84a609ea67cc20504f933de641827a9937324464d8cf58cb62052679c0c301ce047a678c65b0ca6177c59987710966030c2684ad995b212720a1c8ad028630e2654c0350356049263cc6d51465318e0dd83ce98af1b5c43f438f95461c820a1c83f18f222a43a98757117222c4368838f01aa033c06180d31102214c669817102d6225402d814319521f7c3b18ac318ae19fc1778c6298af2b0c5828aeb0ae2069c0c24ac387460e8457547df83d608fc18a8351023209e4033820508df335400743a5847e0c541a8811904f50e3e41f8c7911521d4c45c86d10eae22c4629838f11020e9462b82ef08de1c8c328866b1166083c5fa43a5907e22a44408c53072a338456182eb05de0f8c03a837f0fbe0d141d24ced906a2b02561cac30cfe32f4168869d115609dc3288205041e1c8c45986c10e021c0c2fe840908d92b0e6708c5300ea1f7c1d28931040e0834651438f91521d5c458875311721b446478c53071e315c177846f0e462b0c5758571034e324a561c65119da19ac44a88b306320da45618c9a98af1b446478c5318c619dc33f8c570ae2069c39a859919722b1c08f81250d561ab43498b331582039c01784d10ee21f9c2018ceb8412178a631c7330d3a1bc45964c5798c61944391846f8de21c0438187330e6a11b433b846f18a90e3e45483250eae22c43a988b9191e314c1ca8ce119d60bac17783e315d60da43e78895071e315c4298ced0e4633be380870319c611b2676c2ef0ca219ac4598c9b0412084413a8b05024133ae4548753117233ac16883a104ee2254102831906d20cea675c8a9064a1d5c45887531172318c57580750ca21f3c3ef8723071e0e94380870318ae11b4672c85319c701ac0b84ce1834e32260bf811e98f320fc1df8ce1191222041c18c789997081c6514c7981aa1c9c1df875b0b22332c3288ccd0da21c8c3788c79187a1ccc39a81a519c931e666586510e461ae436282f5199a0efc1ca839b073a0e7c44a836118f203940d6811e99970bd46668ce3187a06946654c89907e33841df8c89019e333c102832505ea09dc66c827d05a20e7c01a811b15d60f3c674c7cf0725322666686d10e4e0efc17a875b0b22322461e81a51996194439186f119cf1cd43998ce58cfe32da665c6d10d421a7466586770cfe2bac65b88150df61cd2644c2f5199a0efc1ca839b073a0e7c44a878d0632200c67186510e461ae4380870308da11bc63c81ad023e2a94072849d06ce1a7c6448b7a98f3194439187030e0211b437886b90da2214c65b87310cf622d4644806b18f20d9a671c39d05ea1a8434e8ccb0cf6338a666c0351999338e1cf839b05ea31ec3c687bf1006127401d8c5104f607b41294ce1907e22e45518751116206ec17a8c3d19c6220406a811f18a6323c0bf87230ca219ac34e88b305aa083c6704ce3907e0bd40dd8c3d15460efc3918651147e1a7416a8ce3019e333c42982b902e1338e08f8c8f02fe29ac3c680f1102615f42cb4ce199362baa66fc1b30b35318e3508c6309362baa66ec277002a09ea66dc7631272) (ReplayFast.packedGroup 6 0x1ac445b84ed117222bc3a886ff1429361619786b30bc9342604783ef1a122baa6b6c20b127134261c286990bc217a435981ef0426327e19880c50ec52e060da8ac6949f036c58743278a860c9a525c39b112927de53b88ae93070d0c4c1891685830ef444041ab8b9629dc6b38c0c82bf26344568081819e24c4105830f1b3a2e041608b590ed61dd43fe87a5099e134c25883fd0bbe02040d781ab033e127466d869a8103049408f804101da02040a4815e928f021c04486a08583033c626405b916e263445686e9075e293c02d874913ee34241f4837111022bc441f858b01aa251a02dc6e9149e0ebc3a489f706de21ac02d82c1116e0da44408371107e29264c6844711590c9e2ab846c858306344fb836911020ebc5e081dd0582149c726405b8dd2293c4fb836911020c9c02d88b693ef0ebc37483e707ca29245254327841e26a4459405b864e0cb410286e9149e19cc1d787491782016c6b683e906e20dbc175830715e221ac4fb858b040e083410788b1115e22cc52b86d5115a1a746e586510e1a195432e88ab1b12103435b85bd0bf9016e102819d03aa07740e48e4b1496076441f88b106de01f443582c70d120b8c103820d057a0aec02d8489023e327c2368d850b0e22ba726c8b10aca0ebc57882c107d20f94297819d03aa07641b7807d10d61a2c45a8a57115a393470688b31156103427042c195e20fa40ec807d0d121a2c171846d116a01ac16086510cda290c4594e9b802e101272ace550e213a662158d869d2f022404285989d2b35742754e93829a14da748c30f16613a3e21184ea9d1b0c3c197461b8c3622d2745c07900ad3a26105832e98470be432e8c229d0f108c2784e85901615ea741c1b902453a06121823f127539fe10285fa9cef1b8407884231ced39f62c084f709f21b0c261810d032a1d2239ec42b0e7939ee0dd85969cf336045754e7786a21ad42774e758cae08244944e738dc203c42118b729ce303945924e6f916639b632c869c9cd70484734c0c301a61d8a733c0c3024139961cd86dd178539861878e610791398e37b87129cc30d34137832e9cbf0f241e78dad072e06f44cc4e5d85e606f41e74e5b833a04da72cc56f0ace266272bc0e506c5395635585e09ca70cdc19780d110693946575876f0ec620d406083309c9f2ff41974e4d8cb22eda524c189031a2922725c1d9039236565c18d949c9338742f04e4787ee22aa5f9c3f717e5391610785e89c87083c13b4e418ae61b6c33d87309c7f0e741cf89989c77195471d4e3d85e2308c4cc8e3b8dea1c4271cc40f1c6f12fc0074e358cfe19dc4cc4c03866e300c1984e338c6624a2718c495144938be1148067058a0aec32282ae9c5b06bc2cb4e2b8e7e0ba41dd4e2984761832713c03909323882712c67d0d3d388e05480f69c43108c2204e1f8db219ec5734db7846a36da574c6db0cf62ba270ec6ab0e1d386e119800e9c3315b42b78a6a9c2f1b1c35d8aba9c2b0fbc2f04a4994920d82709c31f0dda098c1b34e1186d60d0a707c2050681365657883e497030fdc5c0820b15321ac42588d949c1b12542cc4e0b87ee22ca704c3850795381e62a87309c0b164c34f4e038eb21aac3034e018d2e310c37c87329bff15545964dfd879a1cdc50181a90cfe19dc37d8dfb988616526fcc4f909fa2d04365819914d937de211860c9ba337442fa4de98df237a26fac8811be7083c4594df1895e13aa6f7c23b04be225436e839b14560d3239cc29f054208ec12f822b116a1ce44594ded873a0bc41e64c978ca6325a26dc4bb09b537ae33d87590e6e1be462a4de98df626626f3c835066533a66748aea9bcb039427c4de38d62181a6f0c5d10d99377e26f80230279377629f84dc9bb71bec3984dd9881e137a621c49b1885375e0788af30d6a13b26eac0cd1551374e35a86a718613746014841c9b9f108c3034dcd8ee21fa26e5c4950d3d3726381853f0e41371e2b685949b8b1ab46b84dc38bc60814107833b110136fe2a185571b7d370618483ec97e703545f94dbf8e0211b26dec423115d26364da898d187136ee1cd87589b730bd46284db7867e2c6418e831b1b5d36d62e5861c9b671b2c26e4db18a26137a6d7c419001d36b61cc8dab83520f2a6d4c351069a1dac0bf8da78f3a03e26d2c3871101368e17282e70e8d36863b18d9f8fd610926cec2130665366e36e830f07360d3a6caccf10bc12fce1078bf31b2936662128d978fda2b026cac20f0bc9364e3048607048a364a5b4c11f16d2165a6c9c955084936464828ac09b070dc40828d83133d30662da85bb0b0a30626c7c5390afe16d2065c02f019604926c6c6af0e65362e1b88b8306be0d841328a549b1312d425b89289b0f1bbc08289849b0b03bc075893a9b070dc40f1804f17060faa6c0c315062e1d8a6bfc40d136617ea6bec6e70a2216044b34d7b848e09ea6bcc6f31aef0e6c36e87349aeb0e1c4408d73868608cc1108983001d35c636d856d0e6131f636d84eb18fa1cc26b3c2e704cd35561fb8d4d8bc21ac42664d3b846a0d0a5d7c1090986276a4b9c2f512e527de3aa89f7175e1d2268ec49b1a2f06e42cd499b893612444cd4baf8b0a2eba262c4c5063a1b323efcd17115a355441f87df1a2e347469d88ad0e2a1c4c35686f30dea1bdc45c8b77099e353400d80cf0186)) (q (ReplayFast.packedGroup 6 0x22da08ec11d11562adc456820f00ba22a44da898d0eae1d4c45888b9092a32446c58dbd12620ccc44a830d0d660dc46e185e50cb60fec6764dbd82ba166a4dac11d1156083c02e88a91a1226d43ab8753116222e424a832f066e178c64880d70cb620d45608d8b8ad216524dacd09023a22ac55b88ad041e178c32889b49b0730ac4934c1d8dda362a55bc20f01b62d9a4efcb2d0bc504761078163116e294c456811d1319267e23a85da823b083c08e88b102c622dc52988ad0a2610cc02e88a90ea622e43688c91133e277c2f186b30666056e0ae890702b5294e06d8afc93bf083c08e88b102c622dc02e88a90cb610cc4cf8c910ea622e436888ad0a26056c19986af0d660c4418985e50bb6005c13e82f705de1a54703415b818a056c06b832913be1aac35885c3105e24e42928ac093bf17941f7840109be1f8c25687610df61ada4cfc20f1a120cdc19785e30bca036c06280d70622196c2edcb590fc6100208ec05d115204743ab8755116e22e432c8563871628ea08ec05d1152083c08e8163116e151c45680db15a624c445788951b0604141b882eb156e267a0b1c38b0ac504761078c39116e0e2c32c8d090bc5017602e88ad01070e1459e405d80ba0e140b18205041e082c109886b010622d4313811d107e014c2ec8895061e0cc406289390bb622c40da85d9112a36b41e583cf072e37ba2edc1630416084c1c28205041e21ac04188b500ba189c08e883f00a6176444a8dbd0a263a745298c1c8bb30dcc4ef411d819a0e141988163041e21ac04188b5070a06b41e583cf05d60e54066805d0c4e0814186830f112a097c376836705360394016811c8107058c107886b0426082c102805d086617641c286d30bb622c47268e9d107e03340d68331079e0c4c58687630eee020c0208e5102fe0472726c3851c9a0f2274ec0530a1e3a9c44a83731d520a5c17e8c1b12be3a72754c37304b6257c0a04ea7870a0c3c1cc83970662031449c876f1d4b06c4750c2f9079d176e0b1820f10d6084c105820500ba17641c281b507960f3c750883f00a606d41c283cf05d60f2c16586d31d4a176c44a8373052e08ec304867b0d2e29ac0c185988bb706d41c283cf07960b2c6d6830f0bb61dba752c1b51d47023c2cd4ea1859606d41c280cd19c204940438e509d3f021c5354e9d86e6040409f4dbd8a261b5436b88af1d3222524f0c141031204f20b1c05d086617641c2832f066e0c4418980d716b21f8c26485e50bc611d4200405d93c201742ec8385065e0cdc2f283110626036c06680d707de24e4456883f02c622c40da8d878796293e165859b0b2e023c0c1876e93c301742ec838515aa22c419783370bca036c06683ef115a20fc0b1c51109c6151c51488b680bb22ac2ec820f0416084c5278601085e2784456805d070a2b5445886d3079e0f240d081ad036220fc2888163112a361c45784230c0e182c16a824f1afb1efc3b74163870a0c3c0b185db8662031449c4163879e0f240d081b1072e1dba02ec9e1115a1b4c109820b0bb2017406280cd000e1d8c41f87c102c6023c043844308820fbc21188af0bb6141c26f41638bb21b4c58689e1115a084c105820f15d60684726839f03060e6445c8e0d049e22c43058d7d1b79017658682130416083c1c28331061e0c4c41a80070ec61e043e0824f0c123a741f9808315d601740d08162810706c404181629d3b1a542f04e4d8da60e141e581a103622c343b78939106a392a586c2cd05921822527c20f10d6084c105820511560e1445a8a4f05d62c3406280cd12721d8c72683cb034206c41788aea9c9b22d44358e4d0dca1bb452588b89c9b0b2c1ca883f05d608146c88895073237be17c876e9b23097c1b9836506be0a5c07e831f163b011c0074b0d870a0cc4186830f106a225412f86ed161a20fc0d6811f0796039458e4b0d861e2254376825f061a0e146c48373072a0d8c14b83cb020201340d081b100fa0b1c3b74a4f841e21ac52788b7161a0e141e483cf06620e540d68d89107d2c36107821304160e1406287150cae398c40b4a4f870a2b54458820f10d6084c10585d9079e06b40d8883f07920e5458688af149e22b428885471b120cc40628c2509c624e41f78c7b0bc222e432887510e393626186830f112a097c376837306bd2c3628585db13c2261c45649e1870a036c1fb8a2e8bb712b425d88ad01b62c322ecc3850d66170c2ec85db11563424198832f018a033406b85dd0ec61ddc221803d036227822edc5bf116a0e142ed862710d6342635989488bb717642df88b50b821acc2de83851b120cc41978827019a081410785db107e21ac34d86a100a619cc16682eb05f230343b78685053622bc2bb8dee8bb3122c2ec88b70b7e22d42e086b30b7a0e146c48331065e036c0668205041e22b441f886b1a1222ac289862700a6117c22e8407081e10ac4578e4d09ba151c45881b509223642726c6cb097e12f4007846d04b22faa684c5d9116e0e14359833101b622b4066883f1b120cbc2ed88270b8216fc24a84991162151c28884e31a120f2434e8c7b05aa1a122ecc6ab070a1c442ec86b3065e176c72a4d0985e2342264fc20b042620d464f4e4b818a0cc26c4c6b30b860cc406280d7127134261f78b8111620e1468481a10d320f2c2f08e55072a05fc0c1839f0d4a) (q (ReplayFast.packedGroup 6 0x3ac633582c48f0b08a43c249ad8c4e1bb412f842b135a187418483011dad26b612f86271d6226b26ccc56d0ad23662532c62914c93ac636486bb04be189c7584edb883217f451185cd126936d63128db480bb082c02e4ed98d960d642804ed78d9229b65c18a6d00f9027604e805705393b562ab87248f0f19ec3c34ed3819e2aba768c5d304b21862767c4c30212140224bc497037a166a766c4970b313b2e24b84429d930fcc1fd89289d8f15b450186ad09d506561b1819506bd3b1637987309d87008c14b4ec18642043a75fc4bf122e1b2c19f4eb594b2106475a85cd1d7b154c2a0846c9c2b385426f4ebb89be137423f841e9d73096c1da835e80430a64010829e9d6f08a41504a8f863e2a3a75aca590d8e13826aecd5d09dd3ace025841108b1063e059818e9d630d7c14f8051170538ae12f861906be0d8c0ca8e2a9cdb19ec7364eaf8cf635c2756c6d9073a1a0c3994eab809608c415044ab88f612aa754c6f30eb13a9e32c8a3a9d3b02244ac4e718856116a726c6d9182d381e1908b8300fa041c1b04def80a20a8231fcc430d2e18fa6d4c1bb1549063e0c7810e9b2303440188124930f140c4c34d898afe1c1c3a44d59979621ea687c31f04c60d8a5cac613085d2e2e005826896f70c7c007409d8532027414e4acf81b603344224ac587160e144634a1186422b124dcc2311371271647d88d711c62acc44949bd870e26d617a83c886bb27141ae478788461b6c2b686070d561cc20c3c18714c1187e37586270856187a3b4c2e105ca080a2edc7070dce343a244c489159d057e18e83770679056e2078b2082930524199801b0bb50526107831301820cca08ec6f50cae1c42040c4d10d62178202ec5df19e212c4268405b93a622dc4da88b1023a09b402e88a902b620fc06681af023e016c44a86d7061e057c49880e901e236743a9820b0ed624e445c8081120e1ce456085c102911ce62b4859682932b043c386f90d6d016e0ad883f136a22c40d780cd02920494016811f01ca047402e88a90606274c1b7805b11721b4439c88ab0ed222d42df89bd040a0a5c11d860b0872166a4dec11d00ba22a40a4830302b620fc06689b5116206bc08f80e5024a00b41b78769116a1ce445589d300b622e44e584371c3d1da612f86ed052e0d8c102830d06651ce602e88a913a6052402d88b90da204741b7815b107e26d445881af019a049401683030866241c39c8627116a16fc3b4867b040a182411d829680b722dc3a986ff00b51da606689cb0666005c35a8311062631bc2ed415b823a017445481490606274c4da88b106f6056c4de805317161ce431388b50b7e1da239cc29f0e72097c5bd476986f61da4181867b0c1208ec14b8a110452003c19080fd06ba0d8c1ca86ef148a22ba5c5c8b711722a8c3a9805a9663097c45a49bd80ba22a44da815b13a622dc45589bd156622b24dec8ab116226343a98495116226f42ca8565178e1bbc25d8b9482b7047402e88a906f60c0c4e988b7136a22c444a86d7061e2e2c456898d0ea626f40ad88ab158e12540ce859507c615945e38395097639c41a7415b936a22545c588ad00ba22a44e988b7029226343a98b310dae26f449a863311721c6c08e837b060622c421980531ab208140ad89309ab30af414b82a10c4e09aa5c5c30f0dae047402e88a906f6045418180db09a62b4c49883f707fe081410588ab099e014c2598297047636a2598c9d3116e26d402e88a9131a1d4c4de84dd0d8612f455bcc4b0e4526f645885070a262f1c455895d892a16524a6c2591169148e2e08d5882c319ec3044149823a017445481490d521b5c44a836f0ed22cc441f4149936a22c44a6883f019a06bc5988337023e05842cb83110626084c6b585230291253608e805d11522e2c44a8e07116a097c376836512ba01345c18d89129a36424aec05d115204745c588951c0e22d412f86ed06ca26d4458837b167a22b44ae88ab052e081424a8ac7065e16540ce8d891bde0ebc5e3436586f60c241808b8300fa04041b2495d84be0dec31380530a2626f414f830912ba2ada703c05d115204744da88b106f62e2c44a8b3d115a274c45b85d70c0216fc7038303131a1d4c45c867b0c121ce411d862b052e2844114800f01fa269a719c1050dde141c4c24e078c0200b402988ab085e12547108595115e1594082850709f12e2e08e805d11520dec4e988b7136a22c42eb830f065e0cc4102820b0426036c06288ad0ec60c0c4c6875311722e2c30085bf0cf6182411d8299052e014c3154b8b8fd622d45c5802d00a622ac24a8595088215b42144b8b852e0a8411d8627178622ac56181b3158d1da636786d30daa1b4445a88af1172097c0828b8a82931da40a44def820a04da6e1c6590e2933b61c580cd16c52fa67468894956f0c241808be900f926d64da88b713a70e2c0b1820b0426274c19880c512721c5432f86571493398c56049d3871628a24dac9d3136a20fa4e9c05d115204741bd830313a526d602e88a90eae03344da820b042626344568c390a9614ec26784d308da12cc25883fd1c6526d6199898d0d6a133c456411d823a20fc066886b041e26d445881af06662aa406586b30d6a0c4418985e30bca31bc4cf49b5823a20fc066886b041e01744548337071622dc3ab8a48823b21ac107811d02c6) (ReplayFast.packedGroup 6 0x141436983591dae23dc26e8ba10aaa03344304ed78a0a12ec77643598dae1fd44ef850509761aa4367842b13b6259c0728587195e0d6476b88ef041e13742aa8ae310b90d6637f86cf112e13742a8846d0d0e174431083590d993b5e0dd8e7f89761a9408f80cd141e137c42f882318d532be21584bb1f66188c2a88c2908d9277e37f86a50da61b544748caf11ce083c5d080cd10b615544ef4caf8bae188c2e58fa9144d1fd608a832507061b4435488c910fa1fd42c88ed711c603546578e7e9daf1b443fa8ed712022cd46094ed78da21b544c388ec9cff2cd41984caf8da22a8c06a86a912e62e841988fe3195d23d6203846c8feb1b4436a88ed1192229c08a86a90d9e23d40dd87f51cfe235c28e803b1b52048c6c880cd10ca3b5c59a83cf065e34bc1e582ed040e05fc7284ed781ca2cec1f7843f084230cc76b4e7f8da21b544768a9f0a0a238c06a8ba111f6188c53ec5cb1cfd1fd636888c911ea06ec36a88ed114e1b3c3fa88d70076048c0728df9084230ea3fac6d1119223d40dd86d511da2a7c45386cf085637e40728a7d0fea238a53ec6d10daa23b454f842b114e1b3c25d896714fa149c26e4fe990f63fa446a4c19923630627f4c8f917e623827f3caa313153f9646d854f10b13f8e47a854f10c92efe5df88ca9fc305fc0914fdf9ca2060c7064fdd8b9608ac2fd4fdb859639427ecc23b1faf0e541ae4fd58d46299a7e9c8e11fa31bfc4d44fcf841e208c7e588f89f9b234c43080cd15493f2e37f898a9f932f3c4704fc78ca217da7e2c2f5079d3f0e2a484bb1f653f0647e83871189102e025840b1ce13d167a288a49893150c6244fbf82d205c429681549f7b083c32c85e29f7721a44508fb11135128651a84fa808b011420584a108bd2b165628863070e215259acb3512013ee606a8ab4813b189404e4fb787de2cea04ec5cb1372299404e4fb5965a17821efc3df07b20d827d9c50512052e863548ba09f63083c3548a969f5f009c244841c962f06b458b4973870a25ca7d6c46b0a7e3af27d5c40d09c53ea633588e69d7b238475e88629cff1a9c35480d515320ccc1f78e7e9f4f108c7734fa585f234b27d1c2f907993e86044869e9f3f06f47504cdf8936337a7cec7d707213e6e11d80e506b93e663b887ee9f2f0c0c1de4f958e1e1a4c2cd4f9386de0d72003c0070f6e08527c8c1ed12753e3e32e87149f1b05742cb401f82d2007c02c4f8b83661662798cf31066d35f66be82529f1303241984f87833a3e1613687de9f071ab464a4f8199d6094a11ccf051581089611282391c6d099e2b6898083e7170c0f941fd83fa099a7bfc1af162d3df607284f09ef703f41b14f7986323d9a7bbc6ab0c113dd6122827a955b1bbc5564f73873624fe1c2893e9ee3023c4cc4f6f807e3db63bc876e9d1320d474489389ed720d41974f69987e18827b3c36d06793d960de878c9ec7091c1a54f1584523c5273ec6e71cf93d8613483669ebf083c13c4f5d81520d427adc31701d20d427acc54f0e413d5e24a869a92ef21f44bb887886a7237406a884886970d4c354834a9eab04b445e4f53870e2db27a8c3f711a93d3e35986a506993d3606487629e972d643ba481f88ca207c3304f498ec61ffc24e4d1b87ee1d8468d4f4781523a027a2c387112d3d0e10285e29e830e1c51d4f3f84462f741614f3d85ea219a3fbc2230cda1fda79dc2f510e93ce63ac888e9e6f19642f44f358e3e121439049a5934a0d02799c6a30e212c8e01c8b228abf11a42af4f3181ae20d2797c66b0e061c8a02ec0d51b3a01741994f2d81a634e2795c0c318993ca617b82ef18a93c9e349867f0b3616540dc8c549e4b1bec2b487310d2616521fdc03b18a209e452185e919d60bbc1fd87631e471ef41294e1d9c3a178c790c20506853c7e0ee87de871f153c1c74f1d883220a278dc2e105753c661fb80809e2f08941a04b37844e2cda78ac06705893c4e39a82d50e613c4659987d707193c3e1028d649e1b06440aa4b9789862e5a40bc20f102d3c2e3c4879d01f5394e1c38e529e0f3c1c10783870d5e0cba784c65f0e293c1e1c387129e0b083410389389e070dc41b04f018b02142c2da445388a607023a0c5490a1e1d0277fc2211c353bf6515894e9df70c3c370824706a1368e6d183669df30dec02681369aa31b746a84e83806a3a0a77bc0371645291e3778a468163030c05849878976261a6fec56d1bf938f617c8e3c9d8f0e1456a4e418db63b1a484c6e31211375e3718dd6895708c425549ad86de26b239ec6e50e7938be0058e2e98e31bec720414384da050a53ec6ef18e129965328a7c948f14345234ef585de38920d5c623035502c618b80b0969f19945a74785860a1e1276cc6bf1db13aae3148eaa9d731ba475c4abb8dde2aea653c6fb194d322e2e58c8a94231bbc5084ecf8dde3b3a614c5d118512d3e1118b4e995f0e1c65789009cf30bd413b402f806a00bc73c4ef38b7e31a2778c9e102253bbe04d805880ab027c02a4eed881a137a775c6670e3d3ba60788cfe9dcf125421e4ee586620cbc06b8d369dc7194438a4ee187f6084c2f2463f8d3218fa23bc47709513b7e33387248a5f0664297858c9bc7108c6f184ee9d671aec2fb44ab8c52104475984ab0bfd3b7612f86ed1b6937be1848dee9daf14046fc84bb0a39))))) (q (q (q (ReplayFast.packedGroup 6 0x52402a8359077e30143aa86d7021a1c1438384db0e860ebc1d983b1179211b403e89511552128c44d812d0b6d136e602810d0e0e1c140a4805506b20efc26d812d124f250c45644db86b201546028755175616043a6810d0e0e1c14369811509b622d43efc68b0fbd136e2818b1709b5043636b835900aa30143aa8149077e04543678927025a273450a83af0219273636a89cd0a8a2362493c35900aa301408a89dd0992249c1d887df92a21f7a493c14906b2015460289dd01aa249c26486d50eaa045450a8f1f10b5277636b81150d9e27741d78bc9021b226c25d810c93bb1d5450a8baa8b6313dc2d8849f085d04362818581135e1d5450a83af07660ec40868951016a303c6c78a1d128526262a2850f13fd249e3548ba2829301541ac86cf029226243aa86d30daa1b5c4ee88a511fa23ac1d78581142a36243a686c30e0a1a2c23689511552249c7f44aa98a062b7a4eec6d70eaa1bfc4ee858113f228541d783b30762228444d8bf312a201f444c84a50a1216e24eec6d50d52239c10789dd152e23624eec6ff0eaa1a946c1498986b201540a486d10d52240447d86d5041e23b44c38a9711c505260a48ae50eaa1b5c36a89890eaa1b5c36986cf1eb227744e68581142a1d141d783b31146172c343846d0a7613042ed8537017205424e6c7550daa1b4c3678bc911d20ebc4e68d89183127762a589dc9313229468a88ea82931b444808757154626a202acda9115a30144c486ff0da61aa402a8aa902922d0c5e08ced1047208c1974b43980a2624572c6ff116d2aa65a188fc829330144c487050e0e2c5c02a86ff02922b9445841498daa23cc47588631efe00b401d88d50c461414738405580aa2aa40a44bab8daa22ba554cbab1165052602a8c0513121bfc0a488f280ab1b4c45a8c0513121c1438386ff0d862aa402a88b095532c5c0ab8aa8931326244564c198d0e11b25a1cced10c12626615898916862eac4774b438da622d44c48c2b180a2eac5a18c1911a12d0e36b8bab11421b5447384bb0a0a2ebc6ec800f063e2d0a572cbc110f22b92615c8b10da622d44c48055822a0154572c5d7183222aa02ac6d500aa22ba4c4cc0518fe262447988f902922e8406688628293055c47c820f0daa23ac25d86d7114a1b4c47e86a50bca178c1f78475029223543188c3b084230a4554cebd09c1052610786a909761b3c2198505085605244ed8967175e07ac2b28587001e165c033819d151205a24c4c3590d5230ac4c4885d15ca23ba4c4c359185632bc4c480cd17422aa4468498986b21d4c3528fcf10be178c3288988995f0d6461586d31afa23dc65788609afb0d6461586cf1cfa12ec282842b13b6259c072858706b230ac73e84bb0ea61b5c73f81af1afa154426e4e7d8daa216c4738caf819a2e8263fcc0506b231fc45b86d70daa1b4c1ac86cf1e7632bc73e4f3b8ea63cec47888e5113e0ebc4e687490d0e161c2364e7d9cfa0d6279dc55113bb19a44ee4e7d8ea61b5c36987210aa214fc73e8861035e3f3273ecd7d019a2aa44554d7d88da2144697c687139932be36a86d31a5e23c447284bb1f6614fc6574d2f8daa1b4c3678d2f11d2218425d8505019a06bc5b44d2f881a172c3118a270cc619a465eca5d08d931fe36b86d50da604543678157185623cc45288fd11d60ebc2e5805509761b3446a8321063e003c24a841909c23af4343855d0e9d30ae3a9898a983300ec36a86d30d46125465e8c3b088610a43f587e51832034420284750e1d30666298aa5034e30b25d5c6a51f7927ee2aa8cac937b173c3664973882619b42ff435986b221aa022c46d00fa0114007435986b222a2493c50917550d666d483588feb252446e4741870e304a1acc6d70da61aa417a8359070e26f41e783311a5e0cbc0bb811b040e09ec1688d7c86b325cc17a83590fea1d0449389fb0ea222ac62888231f9622b24fdc8f918fe2352493c9730b221b4449386ff0ea23f4c4c589fa924f1b5447088eb10c612ec28189928e8325cc17a86d50da60d643fa81150d9e3cec7db86ff0ea2249c2c08a150e8a0e543398c3d18321a7c0ce88df10c2122c3a04c198ea21bfc50a85090b02164421589671cfa0ed442c8fe51831249e3a886ff0d4a236447389271f9e30aa7dbc6a911f225944a44f3b9e763edc46f88e91f8621827dbc7510dfe3edc2c08509142a10ac58d8a7706b639f27dbc8d91316216a79dc8e111d63f0c4314da98d4e2ec21acc3591b5137fe5e788ac9b531a9c5d888ac86b30d6443549e581ca048a1acc3591162279445440558976103431185050856116c22a8dd900a927960dd89e4962f104c23649e59f8a25961c388b690f31a8c31185cb12ca289a1acc86b06b22c5c4f286d3118a21e447849e5962e0d643fa86ff0da623144f288f0962f0d643fa8b171b5223bc46088cf041e3cec6284da98fea0d6458b86ff10f2230c45d820f0dae2e8406680c110aa37fc1fd4879837621e408a86a511a225cc10785e51f6e215a58bc1150dae1b5437f86cf0b9636a446088cf113e239401d84bb0d9a0c7c190800f08322c5c59d885c9b5322a437f89e5837625cc65689df8aaa2b1c42b487985ea31441e7832d1b510d663fa86cf06b221b443a86d30daa27940dd887910e612ec28284fd09ee03942c38caf1cfd0d663fa89df0976) (ReplayFast.packedGroup 6 0xb409c88ab033a2b1a39dc1050c461cf44d445db9782301436b86d50d9e176c45f88970e7622f22edc8e5115a2f044fd86d70d9e301439d85db0dae1b3c602873b113e283c428874385ea3b1a39dc4bb1726172c08284fb14261b34382873b0e862dba4fdc965141e24ca472c6d511b21b546028c0f11ca304c47548e585ea1b544728c050dfe2b544fd4c0f924e0e1c1c288eb13f727ec42d4bf38cca17f25e0c043107d26fe1b8895304ca26fa086c32102192efe29d846c914f0dcc12f88a714260d8a5d1c37304be0d725d0ca131727106426f436584be0d925b7c4df09ba14ac58b4b439e0a0fc45604b3f84be0d9414f4b3b88fe156259cc41915c708dc2fe4adf80463aea4f3c22b13cd2aa62838a0e953f04ec0a08103009a01f254ec39705e20f2253ec1d300f92996624884c947b1a2c4c94a158cd617f24ffc6a9065d121e24381c093f3098c30e49f396fe2e4a4f8c25713e1277e11880610055079e03c81e693bb287458b49d58d520cc41978019019234da4e6c6a50bc92626027807c92a30bd46e548a7808e0dcc12f835d06c600843aac9c3026d18563128a648947011c09e43538d4a31a202ac9f31081010e367805500860d4c36986d7180a1d5430a84a3114616041d7836f0e921d34362870512a1185636b86cf00aa0d4c6028043022a229c3aa85810c2a2252453c7550d9e229c5e449519d721a32453c25f075e0dbc30a835d06be1614760461584be0ebc1b786150e910d4e354895106a61b4c4c4835300862a7c36989f911fa229c47b89511fa9229e1a986d300862a7c251858112a21aa436788a713132f3c46f48a78a0612ec4b38eed085d0d4e4a886a906a6229c36b8bcf1135261e37f87510e89229e1a988a712a2010c36b89f90bb7304c452435392a21aa44c389cd0bb60d4c5e788bc86a7015412f80430d521b3c4c4858113aa3f241a9805504be1b3c6da842100aa18943548bbf06620cbc79982050ca217fc1f7843f087a046c34c83ce86a73f5408a83530661262636a89889327188451e86188bb7261c4a8805504be176c60980430d520cc425d8503019a264c43145db8daa1a8c47585db14ce239a4e6c98712a21b446098900930f25443548987139a37fa4eac5090c4e10ac61f861c93131aa44c449cd93f2010a4c4cbcf11b1261e36889510d52262436886d511da261c0214989979e238a4a8c8f100861b4445c8751071e250e4548933870a214a021c6d3008622d2493c6ff11e325944544359917a0e1c47040438dae22541ac8043115a249c6028b7f00aa097c313805111e1010e36b889517560d6445689270d9e015412f8627085618743648367021604242e98c050c3e1a2c007807d008623c618288f0924f1a9c4938a991c1622aa493c0550c4a29f2478c0d500aa1aa454e829a88170394620435988160d62469c6630bf9128e36986d511d1102e2518c0500aa2eac36b88d3113e23c420588f291a71b5c5d584a3180a234c44a840b80aa045435186cf04be0ebc205836f06ba2844072810b013a26ec38986a507c622cc0ce8659023e0cb42f148d38dae128c60288d3114a1d4c4ea48d38d9e015460284a31756097c1d7840b06de0d7408589bb11a523c61b783af0ea62cfa010c25f0042284a469c3e507c61d4c0ce8879958e2352251c4a3115121763828a1c89471d04251440b84be12ec2828baf0856189c27b861d1852161c2e9800f081611b22edc6cf10f210b46da44a391521b4c5d584a30bb623f447881bb10ba2b1c469485d8da61aa42828331019a283c43045db89761b5c6028055022a1a9435486cf0bb6227c479825f0dfe249c19880cd10ba155459d83ef12663ed447749338c4a172c75a8a130d99249e25d85050856189c27b861d1852161c4998a008bb71b5c60280550376176c4528927158e2262493c4bb0a0a10ac31384dd185224d22edc1bb180a1aa42ed892706620f3c06880cd01820f2c1978943059606ec47c88d505f2082c7ef49438376277c02a826d022a2ce41f782cb03761b5c36a82f91286060c3c4879d01f6048c563895892871a94706859911a21a642f0492780aa097c36785050856189c30e8c2914022dbc06683fa8bb7015412f8c05022a1b3c31285cb14ee296430c8a130d0e2dbc2ed80cd162e0fec59c44a3916230145d584a30b6306ec26dcac71155128e1c284bb00aa14141ac842b0c4e30a426e83fb899224d475e43598da622d20a4c46d07de2972086c4c30d9901564358359077e1b3c02a8149021a128c3aa84db0da61b5c09683fb075e2f24451889b0b0214e44a187050d0e1d121fdc3bf025a1d543678d8907f62854382892687f71b541fd88d889b70d6402a84a30eaa043426d83af07621b5c5e4858112a216d42818fba89b70d6402a84a3021a052426d85b10fbf035445645b1822a0d6402a8149021a128c36984db0eaa16c42c0874d17421f7c47b45b18daa239c7d888d889b71d543678d8907f6160450a874d0e0a16c423643fb8dae1b5436987550d9e36245e488e911ce136c107846d17420334060885b03ba26241fd88cc8b631b0c2c087550a062aa42d8868b12a1136e3828d2e8947043402a86d10d5223ec10784db09461524571886489b71b4408688fb1f62238a251c6d10daa23b428184a287f719641fd44a3841e1a9463584e2821b)) (q (ReplayFast.packedGroup 6 0x32bc555842d1b6a33f443288ed11ae23ec0da83cf0796241c7068f9f05e20bac1ca8e59174632440978b1299fb1bb412f8caf155610b46da8cfd1a1f016c4594c6b9102055c00f8c6b117233f6555837304be1bb408a8caf0a2e10b42648db5115e15b445988ab19c61abc35586ad06620cbc77084ed041602a43c74ce38ada097c3768a030e620e54339835f0d92264a555c37304be1bb402986270bb20a7c10282eb065e0f241868aaa995f0dcc12f810514222e8c4fd839518ff0f2c0ce8b1d963a04da635c01f0eaa31ac45689bf0eb62632635c37304be1bb4264851700a6189c2ec829f04520bf41828a13032a01f23aac37304be04145088ba313f6003c11480470eaa0a5a624cc2918563124789876e98d306cc7664c4998521abc35683311dca13b43cc8e2298831ad425b8331065e0834103878e803f22a400f88b0986730cc1e783cb187f0bcc63d4c33834206c43b74c2b9e0a2e9a614c3131c953066064847504720cba07bc39f1b5502b671180f7015a0cc2607c56d1be1007e00f8513115a14342198601068a04544578bc7181d304e2b68a031c822afc2ca86f90df6109c2388d96981f12bc63c84eb0f3f109c3f7879f0b2e12bc0d48e23099d30164498891109e2f061c48b6c975f2db443d4bab81062db44314ba79e620cba00fc01f110221ac4998853170f06d47e24b6f8106214a5b3caaf0ee6031c06c820912712a563b78c7b05da0f3253bc75b0e4113ce2b684970b2a165c24683c703520f0c5018e410e6e37a421c8cfc803f007c4df895f1171007e27988ad0aaa29dc35386ed0d8a1c0c3c2801f151205aa53bc1330d4e01a62aa81710e021c0c0348ae1162e120c20f46a78eb6262a279c4f3112621f446b88e511f629dc59a89010e262ddc37b83f10d4d29de55189f8924f21ac49388aa93f71bb468744f389e62732497c867070e21ea279c92f0266132428b810513f6384c2798a47801a1c043818f0d104513ce18f85d30a2e1bb451886cd09e618c439d49fb925e04cc2648517020a1bb44fd832109861cf405e814f08da155c67149fb925e04cc4fd4a318b961b342608c7713ff1d6c38f49fb91b6003c034c7030e0211b42ab806902e127e63ad89a893af0fe426649d58352165a497c92f139b257c4dfcda511e222424afcb6d116d24be2648517020a007c36288db91b622aa493c8b311cb083c3b9c3f70ee62d9a46dc75b0e421c7c2a186511aaa31dc459401f8dda1e141b18361026e09941dd80770322007a467c8e704ce217a460c87304ce21323c2c12b0f09106e0b8802b0aae106a411c32702d51fd6099878583a627023b3c4c3021202f451a8ece8e830cfc1168eba89430c842618109094202f239ec7011bc11cee2e989f88d9f2d0427c8193031a05a2021c6d3116a1b5c0218894807b10fc518803c86a701144504043978230143678bab020a0d4c021837304be28441b1831f001e1e145bf4615820a141c6ef800e8bb71b2412f86151425010e021886a86a72f045d58043020a2e8c43540458b9618944f34043974e2f040218c05075e0dc45d5810506ba26fc11d8137005a2a5413d4043808601145d583530a1620fa1a9c8a906a6176c47246a79f8a26d47cf89511c7606a469e45db8bb60d4c39d45db8b960d4c5d580450bb6141c28686a9065e081c106820506621b5436980431f8a26d40bb873d01b6032435388cf13aa19ac3f587a90bfa10a40e083ef14611a9e17a8f9f0d4e2d643b1877515d600fc168827a8e7b236c4658f9f0d4f19ac24a89510bfa0b541f786a3985a10f22edc5cb180a1bfc1a980450d520cbc102866b1a3217f428e84d919590d4e47885db1be62eac0228bc10a1a176c28388ad11560d4c45945db975601145e0850d0a0e1b4460289270da61a9c45688b10bb60cb426745db85ea32b413e894311560c9c4a88039158e18cc6b281a91055011645486d71782176c02288f10d461cf438988a48e7b1b3c602873d0b0204144d784f90d961b0c4eb839513691cf636a874111d5176e0228bc1180a1b3c37f87510bb616043a286870d16257c4978f008bb701142ed86d50e7a1d9c473473d980a1d447e845db980a1d4437f86cf175616043a286870ea20e145de8c38808b1aa402285db1186083c39e88f1065d1cf602285db1186083c354832f008a176c461820f0e7a22f43fa835311751fd62ed88c1008a230c1078bc10daa22fc36b8897020a1a9458d85650bc6165c2ca819d0d322e1a39ec6d5117e283c4a145db8bb62eac0228bc10dae225439e873a8ecf083c4ff473d91621cf4459820f06a622aa39ec10516361594459820f0b2e06741e38b868bb701142ed88f10e771aa46f9832e8bb72eac0228bc10dae1aa42ed873b1292228239dc73b11de236c10784bb132a273239dc10504da1aa4367873b104606d4197873d041e237239ec4bb186613ea39dc6a9141e1fd22edcbab1266283c45640459756176c4608c0517821b5c44b804511761b5c44b8105092a2b1c2ca819d0aca04e427c802d0ecd176e36b88950bb62eac5e0873b0e79239660988b6808b04142158a47175e188c53b8b1b1852130413282630b16011239ec1050dae1b4c17a8fc5033a04e401689b513aa340413d82d11e451cee5e085db1756301449388f1020a3014458873b0d4e0bd4267832d04fa) (ReplayFast.packedGroup 6 0x31a409e8d598092284a634c6ef020a04f409d809b1381112622488a892bf1554612872288930db42248880831b04140c64449889223c44af44498892007c634810519fb22b45c2898498d31124300801f115a2e140c6898590a6111613388ae831b1bbc4c284bb085e13ec26e84df0a4e11142c6818d02712e162aa8c2514ed2d0665688b2889322a42248345022a0b6e2b68c7905b61fd2224c8af08920db4440444986da23b400f84491682041400f8b8498830f34602c2f510d52d0630081050dde108455d8e17168213e436584c100f6071c297813906ce00b411d826903ea3104227cbdd0bed112600f860117161bbc2508105180a00b4024844f08922aec70b84f90d961304007852f06ce08ec0fa8c19188331046f9886a988309e44354c1997ba17f2602c01f0dde041409c81c7168210845c2c67b0dde181c30686ab04761d6439883950aca2e141b34b8b820a1bbc2178abb168213e4365807b00ee071c297813906ce2e2c02c4baf896e02a42774bab83da182a00fc01f11712dbe10d8c1b052d232620184cc86b315b41ac43bb91122214464888683cf062c0f383ba9687003c023806905fa08a44efc25b052d0cee48b833a803f007c45844ab8822277c2554a7d8ec61ef4127476786e6286200fcf79003d1a9e27586ad0d621cd47ec860a803f007c4544069808e2b5409b81c700f9007e4e686a7003e01a407281050ece29f258ecb1d18d213c258ec98110b529f65e388b511563a1c45740698d4e01a43b3c513115901a63538069003e2c743b3856d06e629f44748889119a216c0da838507960e541ce872f06ba08ec30485c518ca166a3b3cb1d0aca007c2178069178e1bbc28086cb0ecd2c7600f88b5148e1a9c034837314fa145c2aa8ad5163a0c844d0814b16852c761b98ad5163a04dc0e38b4393ea22ac45783950846390258ec373005a011c00789cf0d7a13841f788ab115e108c21f4ad5809a074c09b4a7d8a0e22b247fc1c714f91a9e35388ff116d1a9e3538ad50a1a03945e28c79115d2b5603486a700a614341b98bc7158b396c2cb49f593ea0d72523c98110a51a9e00f80690d4e23b65b788808f0b223c04188608d4f132428b842f020a1bbc1b987670d960c8418f8501001e28d40238067026e05bc0e386a68ecf0414377837306c61e143b38257163923262118c0e80d33de4034435991da2db2034c06906b2220c46488c710fb23c45b64823811a1d2a1acc8b100d20d141ac8c05158a208c43e8865036a2b546148c2b1b0d208e4118d591099208e5d58b430a26141c08a8a4701ee2db42b68863104623525a1c859179623821acc06906b2224c59ac89111ff36945b648ed98922d7a1acc06906b221f4471c92f175d0d660348157003e0d1408a8b4318320d6459a88ff11da238c620851311ae108c27584ef164615bc056879d0f120bb412283c905aa18321acc0691686007c60c83590a2633f447e8fc116d933f60ab81151ea623ac46a856d084639042758c4118930f0c2cb435991c20d645b64c1998922cd448088ed0e262d8c35786f50dee2afc60c87149687141c456850d00d233f459a890111ae1c4c5b186af0dea1bdc5bb80c916860cba67ec06918933d4c45b4c339bd21ada034c069115123060e381688d4f150c2c64069916201a408280e5003e1a9c460889310fa23fc4768865070a020c6148ad511c60bcc176851311ae30ac211876f0ade13c2460c6a700d204144608069020a039400f8c33068a007c03481050d4e34f42898c49148d1a9e35388b89867223c444856d09e231e421188870a262212353c069020a039461980690256041400f83450aaa1a9c0b58703151130ce4578bc718f222b2034c069116127fe1c28c291856351c61941fb810a114a034c8b9003e0d140fd80690d8a21ac67e86a7822a1a9c4ff406983f601a4460806903f6007c1a28cfd9a7a144c523856d189232be4c0884e989315b4657839f022a214c1c28ad505e63122657c56d1c8231a62cb81b5187f21842118856948f222442d81b5070a30a456a83cb185630fa411cc6918911fd6257856d0e6e1a0c4114069995e15542898a470fea01a453b4caf83f6007c1a2811513ff27fc45782db1159291e35c8a7693ff22bc2b68a030e6e22d445686ad0d0631e4411c597035206f43c484cf0f3a388a3b4c1bd0f110d5617a8dfc85b70e7c2b68ad318f2165c71181bd03ff1e6c63d41fb803e1bbc283850d085e07ec0ff86c50d960c7c2808d3d05b60d74134807b0b1a150c53b42db833216342a18881115a32b449341ff8dde07ec1b1801f06c20b9413481ff0a1a10bc1dd81990a021b0c16d41fb803e143421785070dde04cc0fd86cb06420c7c2808d3d146a33f40b441fb8a0e34f46578133003e143421785070dde0d540fd836703fe0b6a1aac6c30e02360a16dc6cd0982312c4ff41fb8dde0d5452381fb05b60eec0cc81910a02208c3638bea85b70b8416d8769057a1b1c3218d838a0228d44114d7d8cd62d5a0fdc22303f61b342568914995f141c6578d3d910234de5b788ac9a5f06d41e58d1592862202657c01f0a1a10bc3b381330dde32bc67ec067001d32be6358fbf06ce01ec1344c6b9f7e06440b44b1387121c4a555c56d18f1007e7bc801e825f039463c401f915222c400f8c6b11020dcc12f86ed1286))) (q (q (ReplayFast.packedGroup 6 0x237c08a885710b20c944a780df10bd237e46284a187361282462c01f113621440da808310fe26042b8856d113a143444c8497152a2d9c4a788a0883722c4454841b0a0e007c46288df14ef21a4439887b0ada35e246fc89511be281e1cd835491bf141c45748c5803e106c28388950aaa22bc2b68a770de235da430c027083d208e1c38e60883722c4435841b11511b3e2cb88230b29106e00f8a4b083635cc00f81150d9e225c44188bd179a2314219850d117e303c21388610fd523165e1824304762f34462881d117a055c28b88bb11ca230c46f88c70de61c3c5af87331ad618d43398c651416281c2cd48df917a22ec47288db11851b3e36788df0a1a2f94615c35511b12f962868ba0978f3e642134ba18866180460988ae91bf237c456448d892e35ac616843f087a09cc24683cd1bd2164c39a48df803e225446f88f7110a22443798b5f0e66125c2b48571124f1bcc6928e3491ef23c473048df91be221446d892691bf055c08a88db0feb249c3c9c88d01bf0fdc3b98aaf099a082410884b30ed61e4c06f46cf803e045436784330a1a23dc59d87f511bd2cee3fa8c1291ef23dc47446cf803e225428b84e5022a1b3c45a4a31892e35ac575876f139a1e6c00080f88837106c45849f987fa2afa4f8c61d0c2e07d46b349a7811a114a4c2c2471dfa3d8c7a78be4929f2b4436289f88d4f0e6c123894f1dfa3d8c4a58315062e060434180f90f321e7435387628837106c45448618ada280c37c86fb1972205220dc86b10c2180400f841b09ca15b428b8433130a0e6c1cf839d1136303c62f81bd0b2d26161aa841a8ed3269c267441b803e292c00f837d0ed226144578339026a04cc286897d1462019c20d4985867204d409986c513f228c44be4769803e0df456889b5130a055c08a89f10a2e2364473843306820c941028b1d05e60bb43b48233044215c4007876f15d6029c3cd80f9069e1acc6c08b2987fe179258ec3cd04ee09f40d481bd04861dbc3bc803f1577004c69c49f18a1a27c2531cb5f116d28c6033817102d200ac2968b3a93e322b41a088ab040a1dcc45947698e6e2d7c6b283930fa630f40d48768939b1d8c6c084b3069e02a426749b984660d024d3ca2b0b2e0d341a781a9037a3d1a4c2c89d1136143444c8ad1114225c6707877290c3007c43084e50a2e10cc4b888c511be228c1cd8c1292e322a400f8861022a25c2302c56d10d221c41cd860492e315b452587f510d221c4302cd770d5e0d3460786050e6d1fd62b68a0314561ab44a784ed0fea226a430c861116923de08a88f70a1a227446e887291ef226443788dd87361b3a430c8611151233e5b688a490c3007c08a886b14962254367c247129e3d8c4a5831714561a0c2b880f90f321e746c086a78f120bcc66e45d99d7600a426f44f3841e342419783370bca178c18883130036267a255c31106261e3a056c777007d007e45c80ad0ece007a16dc6090d56325200fc8b11152007c4e642678452003a00fc01f1151028e31289b90bb1007e00f80ad0146099c12f86ed06e622bc2b68ce30d5a13b407289cf06c6128c4b8426784be1bb41b981051422273c251800e83cf2374446808310bd028e16d80ad003e028c2b681e7130221820f3c56d06e61a9c211826710ae079c072845b9f0613b20f3c05306e604fc0ce85968147079c05143bb80a61034314845a85b7028c35e801f165202b416d805306e6007c46781e685b722d4056837303ce15b41dd41e78dde22ba051c2db130a02b41b982db020a007c2558053027e079c11d80a3134e1b3c2108c5b09e5079e0f3835c85b702b4255801f05b62e141b98053115e233e2b688ad18f2039409e44ab815a0dcc00f842f0d9e0dcc457856d116a0eee50c88aa814702b400f84ab077623dc21888cf00a60dcc31489f108ba116c208800f142603f409f80a3138123de0298373003e23dc42f89a7111a020c46e49a7820a269a47bc37300a6041409f81e706e6014c082813f06c20d743658a1304b613ec5318eaa877702b41b9801f085e1b3c45788f7077622ca47bc56d195d0eee1b983bb11ee1b2c5d048f78ada2c740728361072a390449f8c3e877713cc69b83ba895702b400f88f7095622ca16dc37305b512ae1b98053146218a44f8800f05b610c42554a3181fa04f247bc0ad06e6007c21786cf11b6239c47b88d10ada286621186a691b719ac3ad89a91b7e1c923cfc5cd0c9d1a9e7be86a68f0b2bd409f46cf820a37e2056c0ad116114be0bf84ec815b02b445444f38f0a237a250cd2f10a5063625787f1157d02b64358f79015a055c0da8d15079e03dc6a382f3110211243b740ad90a627342508881031a007c08a8b85115a0d1427980f71a8e39745e388af0f1228cc3ce80ac89e722b45e388af1466303c27984330f3d13ce27988aa8943273400f8a0f115a34f400f818d09421b143658abb116a10ac46d44a1910234f400f8105031a1bbc25088b51432276c2158b1b0d9e14bc0338e13001d28664938a310e021d6c1938c38831b06344584449985230aa0c6c18d11510b6e37781051bf231a409e8d59085d0636224818d143227320c6c2db0992180400f818d19f92e2e4758bc110b523b645b8359115d0b6e22482db1432220216dc449115a0c94300801f068a04544768b8b05b622ba5c5c1051716) (ReplayFast.packedGroup 6 0x22b40dd8b151f720354795844715a6166c00a808909a603ec21d879d0ef60102485c01f1216128441f8a4b115a06ec79588e3088e3c1454a490b868a242a4b8c6fb0ad21cd2485c01f094220fc48588ac927f1bec2b48c490e69242e2238fb9176208341038ca48e83006440e80a90e8123f61768998844b10341128a5a91ef10345908225844a137a00fc01f11711d061e483cb0e822f0a474c1a10f69234e33d8e0284b3086c12c829a8e830b240458f90803f007c4584527863a0cfa1acc5cd11a503de06d845281bf12f46ee401f9152037c3fa8359166a007c1ac889511e203da19dc33b097e1d021acc35901be149c00f88fd112a23a447b88528e830cfc117874091fb1fd45c28d1491ef06d41cd83ca8a4f23dc1ac8507003e225429388ae91ef214c1ac88e98eb615544c588798e4a1b0c3818701106611b207bc30f07360cc47328d9b01ee0f2c1e48e8d015206f416481ed003224ea3dacaeb0ede327c5d34359915a22a41ac87f501bd0d661ac888088370f3420d859a894315c44ea441b859238021acc41b06b222bc1cd856d0942242c0de88f686b3139420d80df022a0d643da839b1cca366c4768d6b01f221e43ce82490f12238e0de8ea307991ed606e87b51261237606e8d9c919f268c4c18882918303246a748798ed61e746b580f88f6b084c45943599cca366c1cd830f04da175c1ac81ed10f20cc46d680dd019203e410b87b50f3921e619688ed1ad6134c07c801d139a1e621acce651b360e6c187833301ba03246b5835901f215a43cc879d1e9a09243c481bd079a38042cd48238436003a3fac37913051a9e1cd89850d4d037e06f88b086ab108c74a418d8ada257206fc8a9003e0d5406f818d14ed157e0da848d87120f2a0c6c18d140e22ba0c6c8a5113a292c53a40df86aa063406f841b091a21cc5c2884d0a4f06d4250c56d073635dc35786f90df60d3448587370b320b4c621448d88360e6c0c680df170a217c429435590d612340c6835501be007c25d8115112a12843fa8157036a2f0447e86eb09ba137c2af847f08da149c27b842b10f11fd659a8853104612ec08a84a1073622d43fa8ebb097613742a0823300ce0d044688a35118216323fac9db08561fd2411c4bb172608d45688cd512f51236435801f031a037c44a839b10be283c4294355803e12344118a77119e0e6c474835511d5208e00f818d01be208c434839b170a24fc426482381be0634411839b11ba24fc42948dd81be2e140c64823803e27fc5c2885089430e6c4c288dc891b007c192818d01be128447184bb09ca233c24688e9064a23e410789bf1d19123608a88dd0736137c1f7840d10460e6c46a8d9b1cca090c24648cf9e8a233a250c18d003e037c50784a110d23dcc42644a181be063400f8a0f12e20c94250497193fe214216dc67b05b5245671a8de90e6523de39b87350cfe32e46f448ed81923132474c39b10452396123860d12ae236e2108de4831b06344544445848e30520c6c01f031a06d4222886907360f344c087390b3615c4700860585920b3424bcd8d069911160c6841b0736217a0c6c85308360e6c00f84970c0a125c47688ad092e111420d801f022a236c5e2818c8ed3029c007418d87361cd435586ad031a239c3c98768831b063459d48db822a0d642b688dd11d2245446288cc892f125c43548d18d7e23421acc39b0e6a28ac39b86ad0df21bec1a682d30b2a165c266847106b22cca3c9c2111651125e45684e5088a106c1cd80df022a23743c988db11ca22d42b286eb11a223dc24b48d1861a1b2c5b5834e892f125c46a8c0711a1253e66e803e892f15c42b2839b09ca125c1a6834b0d5e0c5c072873301f213e43ce842116460d04787878891b7045427288dd0736253c46d88b50aca23da4a7c4e5022a239445589158ae20e6c24b834d061a2b42472c39b14c51e4e08a841b09ca2374222839b01be253c3c988db0aca239447bc42b0fea2c6a472c4e511ba22d246dc39b14561cdc1a6834f0ce622d411d80e50dd610ac58f89da8feb039458e47939156045427287930ae20e6c24b834d061a25c44594497848608fc24b47939aee1ab448a4497892e28c4575834f1b021ad44eb444588360e6c00f84450f26181643888730ada18140c68c128f27111420d87f50f2623b23fac39b18551e4e20d8445022a23dc46d87f511ca1e4a490c2d3069923961cd88e506aa239a47bc39b003e04542198ba1167623744744445888a238c222841b11ee22444df8b6c91ef0e6c47b444590d6106c272839b01be045446e8445116a1bac2158b1d01ca2c6c4ed85650d8e28ac39b892106992c76375834b069e08ec3578a2b0e6615943398f68888b22b420d88db022a11143fac39b110a23447308bc3041e2c0c58e80c901ba0bcc1e38e810ae2165a222c1150fe9106e00f889481bf22c4454801f01be141c20d844510a22134503885a81bf037c45848df85e606c41e648c58c46172c4f440df81be22a242bc0db15fa133c2598f0481bf037c435435983523d9206fc41b003e037c1ac885f073622941c488ce86b32144431839b0de60d645af8733171615a42b8850d10ae125c49340df883623141cd801f022a037c272856d0a2e10cc59d898110b1037e20d88c50736037c42f885a81bf23141cd80df10bf06d461e40df8a1a)) (q (ReplayFast.packedGroup 6 0x3de4440886b05ea33bc65688b3165e2edc0448cc8976f3de444082f51c860e741cd8c7b0f7e2cb45db8f8099070e7c1ce8ce8974f0c4c1984a2d8736225463283851d4a0e1463d80db06622e9c5164c698d3a1a7c239849c98cb20fc7bc888098b7042c03e4bb183620f3a5d3cba717620cc2624cb070e6a32ac6734c3f835a3822450c0d5066229bc35a88a1003a134260bc0d5023e04841e1833114de00544504c0787962a7458f811717cb36041a74ba5924e007c2c881ad019e2b346f680f101da2e2e3c4880f19662c1c39a4ad9924e007c2c88ad9034a347a56ccb0719cd2b360d680cf023d03de00f85910cf61ccc39b83c907961abc0bc82f905e203dc198425384a622da47cc7590e6e234c35786fb069e13a42bc472d8cf60e54355872d0c123e6c22d47678cf612bc1cf839d0736007c2c8876701ba032406d88f905f231ec41a89390b8e1ada47cc455079d094e7a9825291430c446244767895e0cc419b86b306220c4c304824f196a1342129c6f304a61d9c47c8b5f0e66349433986770cfe249c4bb80c301a6228479c896911122b3411d825f10fe0d2c1a6831516092b36375826d0c3e25fc442888d07ee196455c85e10b86001a450c8f90ece1bcc3998d250cfe249c3ac825304da22d4113834306d622544508c3f0c4a172c28f844e91431bcc5af8d250e6619dc33f892712ee034c3ac88a1187e15d43878aeb0d2a36041e68979822e0d3a450cc07114125de6558c8f1331249e0db8fa291f3094c5258877923e2202424c0e516e51d9e1298767107e21dc37988490e6521de1df87f5137d21265f287108ecf094c1cd884910ee0efc4df8767107d21de3798a67110222cc1b5822f0685212641e87f510fd094e12988b68c5b07ec0e0823d12721eaa129cf5304a511564d3869e84a722dc435862d0de6115400f85911812094c61e87330cfe06dc0d282f5163e249c647811b1a0239a2129c5d705ea0e6c1ce839f16da0f0c0ff884904f609f46808219174a094a424c6f31a4a0bd401a803b15b22a5434f87e71976133425889268d4f320c091462d90d61bcc22a801f0b220bd46048b130c5a1ccc1e686730cfe32840fd876504f609f4349823b040a220432888b50b9634642fe83ef06821afc3108c61115518b61cd8b6d110218b444a4455803e164422a85d70d4e212443d889105ea19ec34f869d08e621dc37c86fb103d21de33d82f50d3a1a7c2398115077e1d641cf8cd117412126435867b0de6175c00f859105ea1d641ce839f1a4a1a7c56c8ba11a022db41e181ff1e56342a353c4550d4e21ec42588911222212445246a788aa1bcc35388771b7621a243bc91111291a9e35388671072212618c836d15991a9e33d86f3003e164417a87591d5a2c4c34f839f134e0f3c440862d9aea0db441f445588aa18b400f859110f623e417a867b1e5a305c646869f0d3a091412084730d4e1bec560881519e224e458f8cf317411a9e2398759073e2e842ef8d3319e118b65b688b30de6180439386590c5a316c4bb462d8cb225e222ac4550c5a2e2c43d462d8c5a1bcc33d8ea71cda0f04399462d90ee1a9c45044558c0218b400f884910f623e4425889105ea19ec18c836d182e1a7c11d848b08aa23ac574c6ef14f1115670f842115d2235428a845507de3c844e5484990921bcc62d8e6d1165316e1e0875890931bcc62d8f7914ce212262dca6711192a163358a8513cd31361fb80810bc2030c069852291b7234c46d834e987f19dc71a881501da1ef461f834e963f069458f4c49906a39446098ea091d30f241e582f905e223a25dfca9113fa1c845df871e9523152c5484bbf8cce2efa61fc34b062a0942615c17908a5304e0d28d06981f340467d4be58d2a0f225e2c03b04f52ec600e883497430bd473c827d048a2b6601a803b15b12e2e48888a4820f041c0a580bc970b123c4b44b6b809a05025b3c6f30e652ca6211867b18e21a7c34e860708e612642e2899895af1bb456b4b1f836e2baa00fc01f116129d600e84d2941f22941b5887a804f009c20e401f8e4e0efc264801e83ff034c662401f803e29d40ff8881141e2c7c45b8b6d14960dac6ba4b1f965220fa507c01f03fe283c41f8b1f116d2cee32b870e966b197c3874b1f8de606ec1ce839f0e1e1ce42cd86551885283e00f81ff107e06ec3bd887b0de61c3c39a865d0ad2283a3bdc1bb187907fe458877b166a1c2c53a81fe923f0c643cbc36b123d07fe1cf839b03763cac2cb859b0ada1e5c067811f024a03ec04481fe8f2f06ec2cb856d0b363cac1cf839b163e02240478123079e1e5c07d4b1f873a0e7c3c487d3072606ec7e28b1e966b1dec594c1bb0e72166c2488a0e9643089c1a04b1f873e0e6c0dd8ded0b2e166c7958ac70ada126c63d879b01f6048c08f801312b1283e1e682f9141d1c6638c8142963b0b443044afb8b96176c71548038efe200a53bc7d1072129d620d88a894c7124466d4a358e5e1a6a518c3fd09a5283e6f683cd122a15c46494a07991e24a24ffc5cd0bed275e2ab89cd8cde1c8a4c5c0d515f5261600a80d5006a332a073c04101ce3d2a49fc3131f11106e20d88b09217021c00a8e508ef7007c41f441b915a007c20d8bd515f5128637c88148837007c49f877b0736399420d81bb107d106e250841a8ef7007c250890b107e) (q (ReplayFast.packedGroup 6 0x2c6a013c483004d2e466e885f69717007c456488f911e10ac4444b1b870a22424f6c0db13d92b6618c836d15592a561a6834f049a092c5824a85844e0e0253cc1ad0919288e49a87209443147c58b49f98b7a3d0a4fbc2df09c1237e1c388de9223171430348df9ca63c140608c0291b708ec72648a3897e3aea450c2df09c521de32f8e3e8ffb0bc4609467f8c5235fa30fc41909c5106e1798bb084a700a400741ff80a6011c75d40738046050200fc07303fe094c06a801e84a7094c44041ff84a603dc039872709920efc1ca839f073a292c440804301aa106c30f8c170b220f041e180e5162a2c1c33f88b503fe21ac02287fd11660c3446e887683ff0e7c1ce82531102187c1e18073162a0354666898503fe379c54a487780ba1a8478c8e9c8ffb1bb412f83668cff19ec64a869f011232da30fc8a100e5094e368807301ee094c33f872d003e034c493870b0c3e0bc439a8c070da20c941138341061a0d3c0768ce88e6b247c44a461f8e5a247c1e681170c3e2252396c91f1495094e129886a8cff1b44039825310d6247c5258ba51129187e1a78d810d5e327458f401f80e61b44493801f0b2231222d5c36b15ad11561b58a2088a720343bc804084a703dc039811509920bd412986d1003e292c1e6819d08a6153c7c2445380e60bd436883cd035a214456c817d074a39a458f42538da201cc07b81150992007c1298c3d033a06b47c2854f10a5094e00f8591063201cc17a832501ee1c2c08a84c9072a0e7c1ce82530c021bb422a803b006a317c3c187fd18d21cbc6f8845310a6153c0a1819d19060f3a22ac34519ee303c3df8c1288a701cc1ce839f068a033c5668ca9099e02bc7854253916a0bd4039839f003e164418c867b0d3a1a7c2398e0f174103de368825280e71b4403940ad916a22cc4fb88aa80e7094c396801f0b2203dc429883f11be114c2a789110b5632b4056807100e60bc46f6867f038222cc399869d0f52323445140ad803e1cb441f845304a6164407b80ad12220c3c40e88db10a6237c2a785ab195a399411d88b5116621dc17c8455030203d439a8737115e1aac33986950c3e391c2f04877803e1cb441f845304a6164407b891111be16ac429854f079a2cb443b48db8cf6234c39b84e90aca22bc28588da8b57399411d881d01ca1bc43ac87350e66159433985ab1169244641f88df11f31fd444045ab8d821b0c35c85ab1325237e056886a88ab01d43c687890f82204c3ce845517de094400281f101f227e461948a38df633d243bc4970eab269c35040ad81ee007c2c8872d04a60efc17a8453122205f41e483cd092e269c0fd86a104fa19441028755109e153c44080ad116a22cc68c8a2311560fbc221484f9286213a3aac8530a9e269224bc17519421abc1a740f7892e1d5407b88808eab20fc394c7f510d5125e229801f0b221cb417a817d0792237c1e6815d03422b4c5c5445388a622521a9c0db070a24da0bec67f0486125a0bdc17d02f628ac1a740f7870a036c229872d04a603dc49b8869114623a41a9448783da001a22ac67b11f1114e41f8b1b06e6094c00f85910e5a0efc43b84531286153c22a82f905e2121c45a8755115e1ca42bb857315d632dc1968c9b008a22ca243c759196a1bc45a044558e5a0f3443b845304a6007c1df89430a9e20fc58d8373150a164424388b50eaa22bc39485770ae61154038867f03821a7c34e87330f5211cc250445588aa29e2394c25f0dda1cdc339899318f21b2472b445582f21ca422a4a7994f21cca229c72d150a0f2417c82f1107e2c6c1b9801f0b220f2c0ce8c2b08a605d451988af0a162e4253ccca10ce6269c35086510e46097c37683730d821b1453c899290ef21dc58d44878cf61d6434f869d0e6e1be437d8473011a05e424340f78e5a03da58dca85107e007c3968253077e3194602894310d6075c2a780ad116633bc6564afb9112223c442810516352a1641f8cc50e5a0dcc1298cbb003e0efc43b80db06621abc02d8759116622d43128afb1509331641f8cbb0e5a301660283c899773de45e14c2b87960f240458c2a996b19ec2df875911a61cdc37c86fb160e0cb42f18ef30cb6350a3a0c32d0e8123a61c288e891cb1b844724caf81ba3d3257dc6ed15f52cfe3768b3e914f1bb445344458dc211124f9c6e913e52c2e3138b0a97870efc5e14cab844635f246dc6d911b5327e33b8f2686ab1b7c1aa4afb8c4a2bea59fc36f167d0b6e36c82da91a71b64469433b86f20cea30ac4bb0c29229e31288a699271b7c6f143658dda0d92532c48514c92c2e2868b0a9657010c59541078642041a5e1c1571a292ede2828e98965f18947ee4b298a863cba516c1df1df11fde2e787f6903b010c40e49bf80862f0a430c3bf137d1cee376873a8c5b13247d642df890621820fec2df03f902b617a83cd003e16441078e43165e28e4516833311ba03243168ca10d561bec2f28c9b07ee02b2516c6af0d660c4c65087930c591d9e02682968e5b0e6c44a8a2d04a62edc41f8853003e075c2a7839f073a1d9c1e08c9306e60e5456b8aad116a22bc33d869f0e5a2ca42458c951156159428a85b28ecf20fc4298f791102007c0eb854f192620fc1b9826d072a2b5c55688b5115e1cb43b34bb7945a094c00f883f10a6153c0eb8bb699270c7c1908d40976f) (ReplayFast.packedGroup 6 0xe3c429428584121d8a140c6f51331097e48f887482cb00341e54061801a22dc1e583c9034a3e3c7318e3c801b003401bc01f1171003600680d515a600dc1e1898b001900de457801f10c62a8c00680d500860c941ca83bf022a1b9c1498061078200dc2d5811f01ca22542bd849b092a29ac45582d505a21a7432881650d920c3418f8321066601740078205116610442fe416586c20d9c1c182810516097c14282bd116a2a2c60a864b13ce22ca01bc293001a01841e08395003e218c55186e701aa0e5c1cc8931162a323c4c280150af600dc24d895880c3059400680d5003e0182149c395003e218c5518a17116105960b2800c806f383401b852a80c30f3c16585ab1d3e2c52006c88100c223cc00683190d7e218c00f87db098e22c2006c06111e6003437286e90526218c03086d507861cd424983c1112a22d431f839701e239cc5758783023e048c734877501a60e94020400d8526218c030801f0e6a131c1a284c9072a2a8c27283c309260f0431f8a6b05aa1a7432887230aae150c19385970aca1d3c48f8647001a1b32263c89500c20a4c00f88630fb6139455183c307820e5428c857a801b11b426386870d12003405b8f608e6b007c3ed88b08af71a7c2cc86731031018644083950526218c0308797003e15ec1a283c31162214c06789810e6a047a409c4ad18dd1e5e030801f072a0a4c431857b078622c44298895019e0e5c1cc8c8f130218fc295473599c2323c79580fb1ad215f222ac341150a0cf2030c01f072a0a4c431857b07860f040308345063222c43cb886b0c7e115453582d11c1e09da030c157003e0e54030829310c615ec1e1889511620e5c1cc8ce90c7f126c2cd457b9546285c457452b983e15f2149c73510c622042578395052615ec2958c731f8a247c637884c8a57007c3748aa30ea21d1c390852b1e6a2e3438f457b8526007c1a287db09263e944588c63059629aa149c8510ea2245c31f86bf0526227c0dd8fc5164221a2149c6d51f4a124c257801f072e03c44088aeb0f1a204c2bd81bb120e2ad47e281231cb2034c14989590c7218f47ab457b81e21b542578cb70af6034c29082928c7f21443a883bf022a2b3444f81bb18c63f141758869044e335431f8340959b1b544288fa509261d4400f8aa3095e0e541cb80f110222bac5b985650e9e19cc45881bb156a159c7e28123120e034c14989590872205431c869a935f275c2364851803e2a8c1ca89af10a203c447987211e6a1c7c2a18c790aca2e343a648f3895e31bc4294851803e2a8c257889f037631bc2cb88510aca23cc3a649af803e0e3c48bc91701e22b34429491b8c920b8c346491799022142479c7210e3e1904193486380c222da3edc751071d1f161048d011936046c647475d90c615344794735910201845728395116e22bc50b88b103763f144358735116206ec7e2886b003e0efc08a839707323e7c63182eb044e0a8c067834110a60c7431fc97d1c5e019c03c807b03d23efa151c0750f8a1e24407876f0ef20494647863f0afa0a8c7068003008118fe3c4880f191e04942be85991c1a256400b84d10d5a1ac431f40619aa601822d5c1771911124e0bf818318f10186030888086d7398c49442939cd2360460386b680c3007c45c8293068a1c2c1df836b0eba018438286f1072a007c48e88b103762b1c455870f0b2e347432886590aca060c459874d14d6322c163868c85270dac03086f111620a4c0dd8f9486d701843628395003e124c1a287050e0e1bc435c86c30992045448e8b1310a62ef42d583c1078635d4035836b10d633dc7c280350076246c45582c714d605fc0c18c79115e05bc2c08509151226ba2d5c0610de2132408a8a67116616ac16583cf033a3e1411a8e1110d516ae030891d0de231240bb83cf16261c447e282eb10a61944435806b044e0b12249c0610d8a0efc08a8895072e0e646418c4880c3007c45c8c650dd21c2c1ca83bf00c222c473d8565193911560c1859680c3319418c806109260b5416584548b4f196456888b28b3f3e14435406198ca1ba418c839502ee05fc0c18c0518f2214c45785810e9e19cc03083c108ab2b4473740618dd20c647e2886b0b560dac54784551d72042462d868d122e003c1e786410c92018417582be892731943748319072a007c1a2811514d60ea403f81b70fb61f9c3cd82f9196a22bc662859f0e9e19cc34f869d0926022424c8659024a2afc06984028b3f1ba426485650b4e167c2c28c791f0a01f4072886b04b60d9a662c6e90e9215942c28c7900fa03946d14cb589ca16043a786730d3e02240918f2b01f53196632870b072a0efc44a88b10376166c73d85650a321b9c64ec75d0e91146624584c9022a146445784af01e22afc487812307de10d4210802d08ae22aa632cc65072a0efc08a8895115e0e5c1cc88110aca0a4c62486730e9e1afc641cc171ae931961ca86e70b021d3c3398293877e045444a8397073231241e0869d0e1a196445982351aea0a4c6674c499f1e3122149c3970732089c5898d2510a631241e0869d0ca2196445983410d9225f42fb82931e2931267318e3b1c7a34b44cc4c338daa37c260bca850681301e35281f106a1301658986ad18dd0a9615281f2974b0c6c5904ba19a66148c2f28e750bc1279601689e4963708144e544838712)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x186630c88b48c3b187445a46178c2e22d2348c6010d2117462e888b48b97172c45a44318c0210c2315c6010c5510be300842e8c5f18043174bfb87d20f9c181837e97e7126434f417582ea0f2a5e3c47d09512efe1bb8d3a977b00ec5384bb1846a17345f94ba781a236725c6c0ed034e047a5bec6c50e410e761c2839c83f707ec1e74af586e20f8c1758af1020204dc57a835c969b02142204b4789360bdc3504b3b8cb22d1c5484b1f8ede2c7c4cc4ab781be2ada095c9530256271a1ddc513077528be06e8a2f003a0cda594c05306f60a8258fc06119212c3e12889be95f338d4140869c95bb0b5434f4acd8a1a2df255ac2ef1b9519fe289867e953712ec28384dc802b0cc418883370376047c09283cb079e05fc04380151fb52a561c48910952319645f846818dee1c3a0bec3a102f9067e076819f023d005e36b80cf024a047c2698c8f160e165c576843b011203b400b847108061f8c40287830ec215f41d08680950b057c77f83428e331c2c38c47db87da0f9c1d689ba8abf1f6c2af476786e60c7c12b876713e528f61b980fd06422b544f94a17819a27fe1c58936935f2ca44d7498b8d660cc2485ca5d09c21b0c55b439f97ba2d5a0fdc3c904ee09f40bb82d103f50e760d680cd187e0cc41e7839f073a0c4419b890b02491ff663d83cb0ffa0f224c3c6590bc118de31b86b6930b03045d3436b927e0daa14ec0530c4e0a724bcc5cb153525de029850706e6041409e492d80762c52495c53115b9247617782f70f11245e26180ff09f921de75d84df001221da48ac351069a05fc07c4911953a3e3c48883991031244671d8e631f1e266471e8bb08db7010c36a888888b71b6c22d48f38d9612b45a6836291df19f4122860c91c700e444fc2f704f5222e0698c2e90ab27f42ab885490ef008c3cb487585ee0bbc4cc48638dea2cea430ce3909c521460bb81fa909f19d448848199cc60f241e581a11c791f760678ee88f2330dc39044ed895e31e427580f3178d0ea627684eb01ea317a140c7310e6e0b2c6f440e38376165c0c187890fba203c3b787910ef21fb4575859b0fb600342be86d505020e1c1d480f1023e048c0098d8101c60d4425b890f0872109c123804085031c54389847305011f6e0dd838918c60b2c73187150e2638b42cd84730dea060c7b847c58de60e2420d8e6310ee1c423cbcef102791dee12e8a3c8e6b00a41a045a7897a15042d3464b897e386a323c9cb1165169e383853683f307d40fc835e8af7060440e454d8daa108c30544c786320da41af447b82ee3f821fac03107ea110a1c1c48f09322452182c3991a050b8e25e846c854719944ff428b86422fea12fc22b06b1050e03c83051c5d039e57c8e0c80c3084c6b6400d803e22e403083bf01ce00345e1884e801b039c171814318e600344588853187a033c1e683930545050e3a88bbe81cf0b8c03080e7037622c43a8854f15223b7c3928651078e0674236857f18b216da073c143003e0b8c3ed80e6836f162474940e7910222c400683cd05e2241c06a8c8f162a249c08f8c3d003e2a8c2a683270e4632b432888b3189a2fd426380150416039a0a1c28b003e0b8c3858061001a13241df811506321f6c1c1819d036e06ec1e3825f123e050c2ab854308da2b4431988ef08f6336426784d3146212c468d8cc088f73cac03083c71a0a06dc0d28b1f0f8a24ea1c1c38305150e4e48f886a8517007c1718aa3077e0e4c23d81bb0af60a2c458447b8726055c00f82e315460efc2bd828b001a0f34178892708f62252145c7510a9e0a2c392457b801a220444a88af05262bca1c9c01f05c61f6c1c981bb11610e4e00682e300c20f341788927064a055c385857b061a22541c986d7069e03b4623457b877e045422a42a3854622522a6c63312ee165a151c2f905e2003461e801f023e03b407882a2898f323c3c18aeb05461dd464d8b0f002a010223dc00d08f6035440e8b15137e24c407680e903da005449d447b8dae0034385806111160e4c3e887d30f1203b4679834f156a0c546ad42e3916e018417188610d8a132408a838f123a11ec48f886b098e06740dd8f850a33153445844c780c20b8c43086c5070611ee0308d75077e045460b42e380c20b8c45b838f8712214a171c8b700c22184171800d123e21ac1c7877b11610e3e030886105c6247c435831902ae132408a838f033a0f1c7c28bbd0c66169c7958bf10e1e034c08d86ad0dee2b4468084cd125622ca1c7c06110c20b8c1c1c00d123e3102171c06110c222dc03083bf022a0b8c1c08d7485c7225436b800d0992089c17188b1037639ec1e688e30b3615941c1851901a61b9c1c780e50682045418686cb11a22a54280851d085710ac45a42e3912a0b8c11384c7033a335423d852b80ce31aa263c89505c6089c00683cd05d634d40338f1b1c5d0b8e11382e309271afc1a042e380c2311411386d7001a1d3c33982e3078e1a7432c88b315a21b241868979154d0b8e113800d079a0bac23d80671c5e0b8c15d447b844e34d21dcc20d12610e9632c8c66871f1b5c1a786af0d321c3a1c1c59b0d322fc2030c061006d059616483c880c301840d6816485171b9c50b85810516062c4c382e907710a4e18788948517285c2c08d11125a16dc23d84a880c3018400689411161018600f80610ea2) (ReplayFast.packedGroup 6 0xbb41cb83c8914f01846098ea10edd028e45380fd0145340e0ed807c99ff16d423c85b899fb152c38e4a198ada286267ac69d05aa29aa677c23518090b862e58c051f5e17f20c5c2c5057a02540c582e097ab1bac2158b8894f32f5453c4ce9848e03c44ab4ce783a2079403e42e185c201f2668c05105352f561c4811d0f892e7e29d8adf8a9611b222ec515020a2d4421584f904ca1172550c3770bb2050456f8b18920712f429c8902940b0c6437686cc8127024c14b48598dd612ec5cf440197a6100238cc98310fd1ae63f2840089df151425bc53908d900c621184951c4213bc2788031096e15bc49d46178ce6185a244c0850389019667387030e0211b467a8ae10cd612241028ce900ca1ae438c8acf106e035442c471995fa22b235cc2050d721b1476a8719033a2a845ea80e507be28125eac11f107d2a865ea88ac80cb33a4570848919fa019467a826d09121ae43628aa1020a19ac6688aa300ca22bc2b68aa30de23252674ccef11012a861b883631e060eac67d406599de22044fe8cff15c2122410286c5115a019457e4a77906a29da032c0d519d220fc2ab8c1700ca2a8267fc7030e0211b4677888115c2122467ec8ad0526081419980d519d2155c0358aa099f707d41344cf7988a2cc4508842c99eb21ac1158488954333a4550883e99a31d5c6684cef846a1222334c495087a110c01c8c2c8913339c38086c113fa19a424485fd0bee0fbc204847f0e4a1d5c35c86c1058a0b0c1758303151618bc4558a7f892a29fa674c8ad01b6214a673c8a915c2338e5c58aa295c327f42a887010e062c5c5704ce18ca238c229aceaf115d0d1e35983470c1514ce29985350d99336e006883e99b315f4406880b0fda2054212884e931312940f285b88a13142427b4527845e149a22ec50d0b0601f44c484a508b933560f1813a944f188c2e58a26973f10ac5cf4cd18a961c92666c6d10e61332e2a3872092d314540f185ba90330e2440c46e38dba25a200bc1af002d13b637184ec94331b6450c4cc98db2244a1d4c6e30751322e1df8f96892f05dc24b417d8dba05f20bdc6dd02f52a4e1bd8a928777144c1dd4b798dbe3a3a526c37b1915245e28689169163077c5bc47db86de1f6a2c8c50f1499145e2c885168a3b164428e41e98b2207a22adc5910ab515662c885588a37164428d475b8b221d6a253c591094d16362c8858c8b7316e445845b38b6622c22dbc5b7116116d62da88b08b7716ec45841e183c222c20f2c1e51161072e0e588b0839f073c45841d183a222c229ec53d116114ee29d88b08a7314e445841e383c622c22d2c5a51161140e28188b08b5f16bc458450b8a1622c2284c5091161145628a88b08b5b16b445845a98b5222c2252c4a5116116862d088b08b3b167445845838b0622c22c2c585116115fe2bf88b08b03160445845458a8a22c22a5c54b1161127e24f88b08a93152445841d783ae22c20edc1db1161153e2a788b08b47168c45845118a2222c22a3c54711611d463a888b083bb077445847578eae22c2287c50f1161301e3348c06998b1bac215861c998308ac4bc4217926e0cbc00c82168083010423d4015870a033400a49698e661cc41d0896894e329c44e54c5d881a144c4d94a7194e210dc62e4cb7841e058a65ac6c908322f465e885fc95031964540870e84730e1c49f8e8d1cc63e3c71d82389807300c78280dd1ed532661bb8c989527254c12d8a93138d24f6181893c8a5700242954175861e010c746833102ea0d3a64ec3211ef52a0e3148a829917077c5b542258a26089259fc62700a62cfa644c6c51e050eee20683bb086212ec26f4c838b9e003a5a9c37b16a513562068d7f09aa138263ec5cb0d99245e215891698f70bc41cb83cc93b714144ed4c7592a604fa639c5d30dda0c7c366497792ee10bc7194c6b81ca20721ebc37b07ae26ec530c10106b9244e33d84231c52244a14ec37316620a723a0ca5500d105d60ba874085b30f9c16c818914c129ce123830f00860d445e6817f14e63d7c16580871edd057e0af800e96f30c245bc4c678dda0d9a632c4bb0dd61b3262dc10506e204ea30dc94d0c3531662b88ca10b2d2e7e28284f69237033467f48178e261c541978ba70dee082c40b4913884619ec64980e51fae234a300c659173e244a16ec60105b922d6300891a8ef71dec45a497992f222d214ec29d116931363008c7498933b4445a4ad795ae22d2622cedd1169011602288b4844b089445a425984b222d2051c0a3116927c64f888b4918b231445a4bb7976e22d24fdc9fb11691cf639e88b486cb0d9445a497f92fe22d22edc5db1169008601088b497472e8c45a4b2f965e22d239dc73b11692c2e58588b4967f2cfc45a48a7914e22d24c9c9931169027604e88b4935b26b445a4a1f943e22d261bcdb51169303660688b493df27bc45a4c2f9c2622d20d5c1ab1169307663e88b4982f307445a4c07991622d2602cd191169282e50588b48bf317e445a4a5b94b622d253fca7f1169276e4ed88b484cb099445a425d84ba22d2309c6131169098e13188b48c23184445a468b8d1622d2343c6871169174e2e988b48c1f183c45a46e58dca22d2375c6eb1169189631288b48c4f189c45a46ed8dda22d2311c623116909ae300826a84d31804134468d8c021a32310c6211169)) (q (ReplayFast.packedGroup 6 0x3d3a3e1cd6b07320d3a152c30f165626fc0bf8aeb0ede1f0c3b18061054927060de863e929f253c13d49bd878e0f140ba499f836a0f341e58a39011e36f409248e981da05ec2b881848f6b0e144748ea5153a0e643da49778d86164403289f687532fbc2c983a9099e02a407c41538a9e054a4a1c6870e9d20ce63581368e6b06ec51f8b05023d185e27088330e6917ae32885ed0bd6185c34d49338bc235842df86848e6b1cd420f49198aca2de246dcbd30805219637a86f715812186009801904f1132e18b8f5c84df132c35b40f58f320bdc1378aeb122a03d41a8485b8dae25aa418c31717b11fee18a87f1958630c23edc7310e660e8c2bc474180ca31f216cc2d907c918ae0ce8b148ba70fbc58d41e19662189c0f044a388ea11cc22144778d3a1a6c16587fa88bf0c7c4de43d795ae236c1af41a587163e3c1c58e63089238ec5604041930a393c7d288a70426082c0d2876307961ddc020436385aa0b341e4435b8c0e182c169824e85fb0cbc6c28e4f06220c4c688899e853f151c287886109b90a2e31385d2850f173c68a428384de1a7213fc53f14a1099e257856d183908c62888cd483cf117c2828430812708ac0498eb0805300a476141e186de0eb45c189bb16c90666299853682a71d44390413f8a2234b42a3825309c504ae0268047142627ca083c8151d0901a61b988af020a1bbc4e7812b02a6079c1ca81990a1a01a42178b31142231fa034c8af00d2079c19083731422096c0834069915e04143778373139e003c4578105027e054c1b9826700d208c40f04267915e066428381e702a60ed45c588b883c3054c45781e103cd08c60da88528333079c0cc88af033a054c0f0c12b1a250666457810506e604ea09fc1e7115e1bbc08283730a1608c45098ae904b62cc409f89c100fa0d6c0cc842f123104fe02681e1027d08c6457850b020a0dcc25141e7915e1bbc0828373155a1b2c0f3850b09f604ec2c181e113e9079e0f388af020a2e8c2df86d306e60d7411d815312ee2ab430584211db215945c588b90b1627d40268ac483cf08c44578105174625dc1b9835d04b62ab43648ad902a6014c56688ff14262a0c0f3423182a622bc0828ba306e60d7412d8aad0dde0a2c4e7842f1db215945238069001d054e01088a8820f0dcc08284c3020e02f476781910a62054a095c91f0462008444183730dde04144e780210256250a118c26d07260dcc3778105139e2204499812b82562d0a114cc9d001d077e1b9874082570c841b98ae90986096c083412785fa277a012c0471d6d00860ef8021051a0dcc1418127050d008601081df0fb603f411440218fe2008407e83d6804304ac1338373104626ec14f802103be003c1b18231004a11443154025804a20c2133c26704fd0d96369836484ff077c12d895304fe11da411c3ad14c11f6e1b987da8b1f163c2d947f18436077a114c8230452077a3edc9c718e90f5e1b989c712a604da141c1df06e60a0c0268b8306b90d9633d8f770eb10d6e0298515027d077e0ef87db0fe22a4a148c6d31ab90a1e026836283bf0a440ef825b12a60dcc1ad813f009a0a1c1b1cb8307c50d6e0ef825b12a60dcc080835b13760f8a0efc37307ae0a5c0268b8303bd0d5e2b28ece852304ac1b9829113760f5c0808287026d0a46095837307c62e0c026829706b604da133cb8306b628b20efca9307c500861b98b3106ca008414b8047009a07565098c1680430d941b981d5009a0a440108c1683ab086c598837303aa1bb41b180fd04cd07560ea81df06e6216c1ab813690b707540ef836508ef0dcc1f141d586ca1bb41b98c1717061b24365831906420c7c5d182530202041403e877b07c6041407280a3167e078c0ea812b09be11dc4e2886488ef11dc465818d11b111de555888910b6233455988e6813f138c23b8077013e050409c896315360dc40894d4f8b5629aa6a1c5470e062974665841f0b5e34fa26ac62909a9350623a8473087934f60f081cf00f919fe115867e99c713246714d3b83c212942dc4d37870a3a422e9c5d3129a3312697cf9d166534b6288854712c51cae0328cac8c07075442944a18c06109c6b884a10fd5180e39586028c770ddc41f46038d6e180c31d8d97084d347e6198abf086a16523f8c30112a50ea668d84af099a1fc41d44d19933a21041ba8838950708c45414c5f8b9617da484c6d71a3224241d083a30ada346c2b6818d18be0ea45b08dc50cee37ea68dc595011a165a301c6ab0c0635c268cc9090ada116c1a482da94571fd441f4a0380a6144c0a049098ada1b5c4848a030e6e28ac07a86fb0df20d341698dfa99e30e6c0ba42f385e635ea244c11f09120482661c20d01a224c2531c0d91a71046e1c58e8c82332a8c4c8402f8dae3cb4017827704123d6c49c8d19113e1dbc08d84b1191e04642668cc30695046e67886a114c61a72017c6d71a320bbc13a8c91005e323c5188b8d10e900be08c811b06a20d2c2cb8183005d346644f8f2d1a56346413d820905de2c147358aea913f00d444f4d199a5609f413c82ef05ee08fc5828e671d012f6e1878f5f17b60d4268ac62913a106560ca8c1a971f002426e84e10a1e107a536c6ef17062e3c5364ad58cb20202083c0fd15aa041c03e4d11803a006c19b452786f2149a683c5470e3934166d68e5d0ede) (ReplayFast.packedGroup 6 0x9d416d88c7118622ec33580650a2a1c7c3918c7d0b5a22f427f845685b71b8403a81e30112111417a843705d6252c1ca824707d20f8c3ab8d4b06ee24044488a471df613a416d443791d6239c45f8fa900ca1d5c38f4275848e1b5c6fb408980ea1b8408a82470dae252c222885b0c1a255c35986b102fe02242658769123a1e7413a842311ce2454054843684eb252c12386d712ae05fc373860d0dc2045403a876905de1e0c3ba878d0fde09d417581e3072a00fc212886109d224c416d83e907c6352c1bb88928ed31b9c34e869f0cba10e424e8803129d1b9e17b8fa0886f10e421b869f09a209d446c89310a2222241bb8db6899722bc36b82470c1a09ec177894b12ae05fc17b876f05d609e4102808910b6171c35585bd072a111403a86e11bee03cc2748f0512721cc4430801d13621dfc37384cb0ed2235a3bfc88d11f61da61bb8b528dcf1b9c5df88868dcf10344818c188113091c370811512961b5c306895702fe1b9c42d85c70d5601d445f8df701e613a4398808917ce09ea044cbe70d3a1a7c66e865d01123d22373c39705ea1a7c13d808908723db44a745c580b2008c4d98b388a4b2f742fe8b3904462762265c8891bee2212239c20f10c229ca10cc6e7117101d612386d712ae216c306894b02fe171c239839700ea03cc2748219078a165a10cccdd04f624e474b876e80eb252c239885b0b8e1acc123895702fe1b5c30684450dc2045403a839702fe091c36b82190a4a1e243c6879d0fde166c48a8425015210e449b83c104f5086636b89bd078633746828331099624e203ac397048e01d41e281bd04ee33743d8821880eb091c292878900ea1e343ce87b70fde166c48a8425000210e46b1452585e602242cd447399aa216c359894b048e255c0bf86d70dc204542398205044608dc13b891d0f3a14943b489148a4b05fc4848be688e7202466a885b0b8e16f44a5824712ae05fc36b860d088a1b8408a8525121203cc5f3827719ba11cc685452584da149416582f70f1a1fbc2128433092a18bc7e3869a88e7216c2e286ab1296091c4ab817f0dae183422286e1022a11cc079852505960bdc13a878d0efe1fbc4108425092a1a6c25186608eff34945f38b1b10e914966e5869f084a126c3f7877f129d11ce106885b0b8a171c35886ab0d66252c123895702fe1b5c30684450dc2045478287630f461e6423989151a4a0e2c2748b09028a14924aac3771509202642d85c50b8e1aac35982471296111436b86e1022a202449b84cb10c21d8c38986d7126e132c19784738dae11cc16580f4901322a466a86e1177e2202239cdcb04f61a7434f808908e6253c33088090eed1b8641f8ce9107e091c44f8cd504da255442d8957086600ec5e28bbd0b7a1714076862f05de08143708011003a110c24789610bf60a8c510899892ab091c44f86d71eb6216c30689570b8e33dc21280ed05de255267bcbc519ba368266ac445116532ce43084cb0f1d32be18e8ad0989f0c6c78b47cb8b7e19ec36e8e1f121a2c6c21287ef0fda1f2c64b869b0d3a126c17d44f189e210a2042c59b0e9602146274c7f85ee1d2a4fec0dd1a71244e59c8a5f1c6e0c8436647918ca22dc22edc2d114d507860f085da8a97010c489436186c21c943c883618a962e7c4fe8eea85b30b641b04acb8ca22b2a59ac3fd16ea2cd263ec5470e450b3635082cd0d35236e73187130e2a2ddc60886f508ea006c46d4ae78da62b9a594c62904562ca2303c67b092a126c2488b1b18ea0b6c39b8731048a1aac35686f91bd2181c40a852f1b3d31d633d8495093612442b685711b26171462a8d9911dd2a8628581e309762a82635c4411d3610f260ec571074635ac0bd849703092fb629e875c890b3bb47d584bd090a11b25f0c847001a23625ecc06513512f4e132807c8ebb11b42a5875c8bb7176c56b4b5383c6352c1f54b4d8ade05dc2cc452f8ade14ba046c08d16991a5628a850f16a513ae26f83ef1c9112862b68d7116361cdc35786ad094213aa140c65b0ca61b4424a803b0886177c62886951e520bdc706873702ee0a025d1cf250d012d9624a881513321fac2148441010a166a4cbcc8f132e32ca4b5cf131a362baa0b0c5c70482058204eccf716620272370c2470dc225ac4ab85c7160900c62118ef70dbe39dc078824b049a00c25a9c8871687003441d42e585d20b9430c4b3f958e2332278c7ed192d10165e98404896b108c5bc84f1096a03bc4cc4b218a06259a58ec873107238cc4384a9380d238cc43948379096211441d88370aaa2a4a38cc83d0e320de443f4b1b8ad2376a0dec1a9037a2baa426c87b10e620e44268aa910e11c6638c886895d32f842664ad985aa2c723bec35b007a1df43e04acd80ca153c65648f58396340a09ec13b1dde04f2143c6c30e021c0c47a84e0843f087c1434ac59212211a559c8d91212226a556c87f12122222528c4e114a2138a555c25d052d2a4e4148b2094eb12643504a6180ba035478c4a518976146a205c67b0dae1d6435788d3069e102c39b4a478dae2fb251cc25d16a523a60d383a311d128b60d78ac6822712fc25d8112836706cc0d187c68fe31d8c3f84a118cb239524fbcd3d0b6527ce25d850309b9240e287890292430e5c49049df83520e641e649cf91da1d8c6578a7512612716486824d072e))) (q (q (ReplayFast.packedGroup 6 0xdc001800d0dd220fc041885303be12442c9804311da27042b288dd045207c417883cd072a0b54168874f0d3a30543288687064e1c8a114c8ad001a000c41f856f030601a462041f180862c7c23181f083bf010c47689c10106214c37485650b3606740d481df0d3e1a8433986350cb61d3c1ca852b079208a44cc84b1191e14842668329173508a637482d30cfa390c4358373032a2cc411441f195d626643b184b10a4220b20efc2f1078e1dbc5178e88800722b44408037078a000c44a88ad08e627044e78aeb090a235a001c311115a010c39381df03da07c4199889508e609241e086b705b6118431e863900060a9451f869b0ede12543f388c8878312c4257857d1382307a16dc5210dfa27043c442a58622010c5b78c9117320ff44e086b70a4226620efc567112a1c9c1888005115a338c2b280430106214c0068473137e2cac1e183c1072e241c0ef86e50b8e236c305867509d20b6c07c86b70f3614843fc41df937e0e54021874f0ce6236c4a181df000a000c105869f1922126c15248db8b8e18222b3c895115a0c4419781ed165611cc0f7820b000a338c0418853001a3e7c54e87891b4e1c9c02184af0ace1adc37e863303bf26bc4594047947a0dcc00780470286077a23ac3c10d390f166d288ad0e26398c38a8b7714521bd423a8d21102a220419785df11b62b1c24a83c515ba06f2690ce630e2a0f2c1e481a91845276e7c78e3b1cc636b44ed4767908a33b444344ab8ca2317a0efc12703bd095e19b84ab065d0656374837304360c7c12b81950ecd304e0c18f8d0b55205e40b83871451205e1c3811d130a205a46fc7270ea23f9a1b1c3871f4a0bd44da8fc511be2004609836305a22f146344cc796ee38ec7c78a490036331a588c6c51621163e3a8858e9a2b0c0c15d464b8d96192a185c4dd1b66192a16bc4bd0a2214e426e40a1858a321c16b830b055e0284234846b1f7e156a47ec17110a5116647e8e5e82d705ac42941e783ce1162689c6651671342e08484bb0a6602f2682c1fd0c9d340e2a1885299ef01ac42946cf8d9e214a674c6f31ae115062a08852935726ac1818a8b0575335663b8d06994f15245e0885294db0dbc5364c6184ca186262bcc5706612eae2e38baa95c710445714c57819a312652a89f2904320844634189819e03344434111831227cc088461b9892186c375842c97db2e2c454492383c6248a5f0c86d001a21c2404c80911751a0e5f088be80eb307403a86830e5e2f32367c15717d91a0e3678f130d061aac56c87369857220c7aa88c69833010c36e887e981f010c62b4c03912e007c44d4bff8efe0d045f5c3ef040a3cda5efc0fd02792efe4848872892f010c23984971c19075e0eb885297632bc4162478790de1e1c4394b8d91aa1e1c4754959954603d2090cb8d061e0ccc5d38a6100ba082c5398b15160a25640904b158372251c58a4ba18372251c0924b9f840e08fc4988d211655209e413876f0d0a2f7a585c4111615252e375894a96df0c3c46e88c10f42082c0308b6f010228fc539832d1b5a1dba5b7c65316a7196c5744b4b9a86037a52ac54910a504ee69e81410276013452a4b29819a214a566cbd90eb62b32130c261054e2ffa581cacd10a5044e02c8077022507760ee8852953f016c4358375110126761df837b133a219a547ce35094129ce242869d05920b2c4df45eb87de31842f54a478eae341a155c2ab1e7d28861ca8ea8942b2f7459c4a099c6e36c24fcc937048e32ca4edcf9f1331038600280e093b31d446834735837631ec39a49bd80e200e460749618976276a4abc3031651252e1458917001d24061ee813a91f71bd432a870e91cf24fc7318f8f1c76300c56048e5985a30ec3a548d785e2381463d475d8e161c8438f853b0cce1d72461c2ed1ee922f61038311065d224e0d3899888f7035462942738da619ec72686071636091434f8a2505ee09cc329865b1bd611ec4cc488d96721b245684861830215f2249c205092502fe07580bf023d216e034889c897312e456048219096003447048099086003446548039272069c3b745d58baa0aac32747b787ee2e82063c4b3018e133a3d8c95511511e8e11a8a148f4332442f485e50cb6170c574477f9052192c2704769835e25d20adc23302b5192e4f5864b0681088611982211c6e1762373c7011dd51b8618e8e1a8b5b08841294581863a13144fc834086c31d5c1b040f581ea1602061c0c31695160638f87250e022e7a2bdc5d517d5132e6158183020d0ab62dc85b508f212a212ac5d504aa0ab410141cd86f601ec0e68a9e890b0b4c16a89be88e7060c2bd43ad848e11cc581439f84460e7a0acc6ef063e2a3c12b8a6d075a01445b74145912e01a443640ab8ad21bec3688ca718b225ac64785970f420564055814488af19ec04444378df2349a218c235081a31745d884850bf904fe4f5813f06810b6e2588a0917dd022637080750112142c36b885b11ca1aac2b285810e6222e213ac581117103d6390853b1895022603a8089088a091c218827b05ea10dc13a82ef05ee09e44a586e1022a1b5c42d89570d66171c0bf80f301ea1dbc782876310c200744d882db110622f445d88c30a2223da218c0750dc2045412386d708621834373869f0872253c4018c68886300b42228089086201d437082f5086e) (ReplayFast.packedGroup 6 0x1c6616f88fc8e2f144452a84dc8027006c0098b008e13151c6128c4b18f91c1e29c89b68e0b15044db46ff9f4e22fa37eca5509c51ba632282c48dcb28b42aa419792c221640cb80df0b1913f627e86df832e1632354c5570ab51a4619682768d1f19cc2c74337866e0cbc06e831112511a2e2e885890c0a188413a842c89132c1440e85ab0911014602884a500c60292344c07d183633422adcd0308d907c60f888fc82af055c2ad406d82ae01b20a8c15702a105a60b4885282db05b4429416f82de214a0e5c1cb10a5076e0ed88528a9f153c42945198a32214a29ec53d10a5071e0e3885283930724429406380c6214a0b3c16710a5019e033885283b3076442941d383a6214a2aac55510a5154e2a988528aaf155c429414d829a214a0a5c14b10a5053e0a788528d0f1c9c3ad46638e4e300231ec7270e111636393858c8c731c9c348460b8e4e1a3a303c74f117118163a288b88b4f1d2445c45918e8e22e22c7c74d117116162c288b88b17352c45c45898d0e22e22c3c58911710ece1d988b887630ec445c43b5876a22e21dbc3b7117115fe2c388b88afb162c45c45678d1622e21d7c3af117115263a988b88a871b9445c452b8e0e22e2290c705117113b637488b8898f14144b744b191ca0712255cc5912d5118636e8c1c842f0c3c10b445d8db2181a22cc6d918e910c636e87da878f163c2dd43c38642342a1e0c3a10c090ea635e88f2873b00245ef409d82a60272049c30301250e3e3698608870f019466a43858dbe373a09dc373027505661b7815886c7144c21841618db205821a3c223089d0ca638c8868864f188c22e42f1897e2e3a16dc6a9068d05ee1d1817a85b301ac4da42ab844e3452152c46b05550986111826083c30dbc0f0424d8a2a34ea0c5c9c3031506de38081b684931734689423d86e2208a114c6eb122d07c604c8bc683df15241c7871483d32b7c38e41b78cc61e7a0b2c06b1d19054e0348c4509ca10b2071c32f0e2a081425540d191ea214a041c00d142a22b2037c11d1b5a020a020c06f008222da037c06f001a22b408a8ae10029010603580411282398c63182cb1f4a38ec7c78e3f01c50106020816500d60034456898500de175c1b18a290662315c19780d1040a2f743af81ed03de21ac457854d12f10106020885300d6261403785d702a607ac1b18a2906620cbc068875e82a70034456806b02a601bc25e8b6d117215fc2d384e1029e36ba0b2c165115505c62bf88b882cb01ac00688ad02a601bc2878faa82a715245948b6280df22cc40b806f02a622da037c8b3102e22dc68788b3102e059445c800d115a045403580150b2222ac037832f0d660c441898fa51dc224e43fe416590a6003445683bf116e15543ad8c3882a7003445681150dfe0052020c06b1a6e06b406683cf1f4a0e7461f82f11a9d005641f8165002a054c0b880150ca201ac4c28e4f041e0f2c1e782f1114e060c0db8e0d008106de3a8898e82e306ec0d688df10a5059641f80150ca201ac45c81651c9e01be035898500c21ff4038806f114d059641f801502a719ac459401592da214c00a89d9073a22e20a1c551139901ae0a183bf12ca0e14429832502a606542aa8c390eb605940db87030e2e11b4035895f0b5e05c20dbc143064a25940a98195070a214c1df8acd02ca155461c875b13ae11b406f850f1695050e4b2838510a6054c1c38ae503e219ac333866f08da150c0ca88b3107e12f40db88df0ca20efc27083ef0bd239142f0820b065a084c43585bd0b7e1cd437288950d9a284c69f814303d107c64b6819599b622b20a9c965070a214c192815302ca0c9c5ae415392ca0e144298325077e0594193815311722e2c61c875b0a220b5c61a895e82a725941c28853064a0594193838715ca32b4459815300062aa44b689d70ca211b425e8a5d036e0fbc03e8e450bc221ac2de85bf0dca1dea0b2c7010cce25b445680030a9e007c392812b8ea222e207ccdb911a9020e7848e6308b1011e06b80c5125100de1b4831905b2131a001c047006e22b44408003112a010c2cb81a911da165468d800d061e020c51780f9137e0e5c0de876f0fca1e6c03089151a3e2afc238840281f306a404181ed139e06f41cb81648107003419683c3099e26fc40e8bef03da273c3cc4047806e220400188951d1a24c445680c901ba0c3c021800d0b2e346c2ca87c3078626fc40e8047139e1e640de80f9049a347c27640478492092c3b7879b075100de4568881006e000c006883f13aa011c2cb8d1b0b2a23b457e819d01ba020c435800d092a0bd413b827d007e1ddc3ba8763047a1e0a041c37300d231e4072812b026d011e0ef88ad1102338c02381f11102000c0ef8047115a020c4298327197221ac3198207041a2ba410283ef06b237d44354047840a22b40068037107e020c4298195008d07c65a0820f10d5077e1e288b680070f1445b88ad1102020c429800d006e000c41f8ce30aca077c5a081f10a8622cc1938c7713521a2434386490e7e08a4190831f001e297c03382c284531ba442e84ad099a0fbc1ac825f14be33ec07e836683e3150c374874f11660c9c63b83b516fe175447f80630a56003c1908169017621720efc881000622b401b800d107e338c0ef859303e21ad426684cf07fe0ca441a8d87079d07c6456888119c6)) (q (ReplayFast.packedGroup 6 0x1f40b789cb01660ed413283668ebb3c1c41d877f17d6333a37bcbfd152d1b6e3dd87148dab1b3c55f85210c0a23aa345c12b199502a605488b7154604ac3ae449d8ba210ac42441fb85ea07ea179c5430a421a2a054c8a90e1622cc05488ad0a221bf440e83ef142224bc05488ad0a22207435940a990d622cc45480a90d662a04102834306da225421986d705ea1964350869d1c92218c38783fd0d5e1bdc49088150ffe209424e8685128e0bca359c8b311521a96783888084231b5436d827515f502a64598631100e20a4102821106860db4455865905ea0fdc56a8b35130e2af43db869d0b7a1acc3528543015219cc30c823b06a22252414caf71155201e45986591e0e22146fa8ab88fcb16d409c8275184d1eee724870f10c60ff437b8f108eab19cc302473f884e37c20e8c36f021e0c0c416410f875e162c1b7802109da0744673825b138e0d7c58883210e9a09d4087471989da162c0ee83af06de0fac4dd85850b4e163c386c6c50a420b7456b46f587da0f9c374c3b315e11afe181836f07c513ce52a851109e51ab6035804102ea0f3c1cb83990ea903d6551812b01e9073e2da81cf02a1190e2aa8b268b63190c3208c0c8b470c0c39f457582e21d322afc54915460a521d1c60311fa04dc0b48d03151103a64cc892901d23a0a1a5c81d14aa1dfc2878718830b154c672417b874632840bd8185069610dc2ba823f1251156e44f82f7047e34322a8c6d7175111d664281c903b23652238c1d900f910d61f283e705fe339a207c1e51b810e6e1da835e8603053c0b742958e3e1c8479a86670ab50a362c581e3009a0ec41f589bb06020a5414685850b1e31343468eb30a42169a182c4d70832284c4ee42798b9a088c48942158d9231b44be41ef8f123a0c01a80e90ed608fc1048278810700440418a2d15da1244200408387de019c1c6802b0fa600b43b68d2b08e224743504007801a22b41c1831b063a003c00386c903de106404187a30a8214e42af88b683df0e0c18d831d001e001c10a8319001a22b436581ef0a8e154429f846d0c6600344568ac7112a22ac6ec859b0a0a126c24888af18f639642cb41ef83de22dc6a2870e84a71ba415d41ef87060c6418d831d001e094c0038011112a22dc3568215001a22b437986f50dee1c3445981ef1c92166c2cb8471080210ec21a88150246243c405886084a7001c10a838306320f3c45b87130e2a1bdc44a83051845085600688ad03761f920d6c6c50e46333c328866704da17842f48d6108da170c10a851f0f5e201c3b08491059a24cc34d4007801a22b41c1831b063a003c414840f0b620034456838306360c7400786cb09ba0c6478e88b31052225400383ef0d8a1afc18685a30a0622bc5798395073604ac30388b70ce6284432c8474800f2df445b838306360efc00688ad022a0c744148253000e09b46674007801a22b41c1831b063a003c18c8f1d116620a420788950dae0b7c0d683ef0022010463d89871e6e16fc2e18007042a3d6c3d787bb04a106b60ce81ad11f9214e01d8b009093150c2c485211a0a18821fdc3fb11f920b61d7858b07d5208e03388fc806f13b41d780368cf319e455a47dd8842212409c46478986191a396cb0b12951c9618786d70511191e541800e8c2f1f7400b45d39472254a1e6c8a111f9012e02588b685fb095c77082fc8097012c1e645af8aaa1c8a279c7190df90f3644088b317160f341df868700b615541fac8790e410f36020883f171622cc02d85110a8e2adc36187168707010444042f188e21002114c06b19e104fe440886b00d613ca025c8b7009604fc5c582290aaa0e0c1e68ccb0c96138426e82df05e10f3636286c30c2d0e0e2aa8c7d0e4a30944bb82f18b5e23f2116c33d09c204cc38c4229971615541df8646843b225448488ae827f087402588b7171604fc325885f0a8e1374288883f035a30f209fcb8b077e04fc343898c827f2e2c1df8229045a11b40a186c5027e0e4c22a422d8e02199c63e42299716151c36884670a3e1c0c25e8dc905e213742d185110a0614dc41f8151035a05cc21b8ded124e2bac4558393115e20541c1889507ea3604579421d80961cb452583191ef20d0441f8205115636e4435404b8452247c45b8229009608745c586d1077e22cc2df898306f220fc0dd8a4b079a2c34116829f8aaa191a116c98306f220fc4cf81bb0da225c444a88e9086e241c4cc404b843a247c5158a4b03760f3417581150c4e1b441df804b174a003c18e84548097012c116829b068208ec186834d112908765c585470a1e0a7c6d9821d068108a645b82291716151c287830a845322dc114883f037625d45c585d3115e14145068bd50dbd174e4598229171622bc1df85050976174a323c687187108a65c5851313d63de40ad864b053e003c6d8831d07de0d0410288951212191c11488ae8ba7333c2e984de903b295418548178012228a3fec00d11591fe65d6884a8fcb06b452a460584ea086430247db84ea0864590479f8eca22da3bdc38911511d6e43d808911491d4e0ee83ec8ea33afc2ec8b1887630ecc1d8807c8e9f172c502474d89da0ebc2d347498a56148423647478baa003a0cbc505032d1d1600583228dbf258436f88588e7f0dec30183ec8e6b33dc4a244c78976140c10c8275098e2c92393c2df02dd) (q (ReplayFast.packedGroup 6 0x124c2f142f1916602640378aa3026a1324454829513d60bd42a1822d0e46340c2ab89c105a611b42e888490b12193c21081fd0c3218c424e8bc905e204ce1028341063a003c033813285e309f455d803f0eee326c5b088ae85a70fdc3b98d5512a22c0451b803304122d4a116c9eb05ea2a8c328866f0cce1c6c34e867308da1604007806711fa05bc0ce892b187a0e543034135899222a40018098826727ac4d280a10585043e01d86a719ad01be45b806f1152001c45983830682081454040b38d02166c43182f11c9101be43588b7107e1acc7bc883f0d6622a40878099116602cc1c4806e816722cc04c80b300dd04c64f5864b0616138428982df026223f43708133068504c618585130c9608b2037c06f112902ce459864b1aea02cc19c897d00ce04c432c84ea826304cc09a88fd09b200aa059c89513d6192c45983411372081400780a705a6194405988ab0a2636c438283ef080e11b42f2852103c902ce459843314e2205c09985070262061421689a1029e02ca169c5e319d617a434084eb0b823b2428988aa851f274c44141e58b7a16fc2a186cc821f22cc04c886b115222b445b82f50c02196459a88630e1e1a044e0869d10ca20543bc894f05a626640de8597030630f2037ce5d00dd02a61af8ec106b9026605480990b16256204cc0a90b1602640f283af06de043c41689bb0b0a163c386874c83cb0d2c0f280a90132162c126c40f07610796054809903ca22941ba824d088a343c448424d83ca02a404c83751122343c05483d107a60ec41ca81e501320dd4448830f06f6212c45986d70b162bcc4758275051e129446a834f14c209320f2c1e506970264054858b116611141a58434888b162c1dac303074907960f280a9076202642c588b3081e0d2e1368a9e83cb02a42c58099075e0ecc1d8834b076a103c03181e5137622cc32c8445051e16a447e428f80c616dc0528519051e0b1415d86450ce111162dc848b0e1e1a6c3788754876b26ec49183951166196441f870f0d5e249444a42fd83ca144417e434b81520ec42c58099081e02a404c88b304da2a7c054809902e20ec40f283b31376018c346859d0a320294147868e85fb0dec5b54099813222da126c0e5098e238204cc09910d508865698888813322cc054858b0cb202641d78037044208441d242218b1616ea04cc8b30cb2093405480990442164445688950cb2162c10882fd0b1e19cc34e844505d6159c1da42fd8b16161457883e90b42169418542218152162c2dd83a48133093408a80a90b160ecc1d88af103ca1fcc44a80a907662bc41d8839505fa22cc2c5834b089a164445680990a06143c45788ab01e200ec543812302ba370a04cc1e50b7216d44c48479013214e4110868f84a611b22c8c0cf152111362b282751bae22ba1a5c8b30cb202a41df834b0db622b217ec8b3041e32dc223834b1159093612688b684d3040411e8269063e3c0a160c4ed075e0dc40f1844c849b0934054858b11660b0441e83af006e20ec17e89d3074b07741f442fd8b160bac5788585074a163a160c0a90b160b0421a837111290b061d78894849b02a445982c1107e0bf4126447d8a8614842c4859085fb20fc37482fc849b22cc43d80a90dd2224410781e3068a162c1a588e1049a0fa457885850b1e19cc04485430b12169c367852b0b6e11b423e88fc849b078c2c583b307621a3c57880630d9e1bd412688d507ee3bcc2c486d48deb09d42ce88eb014a013c7a88abe858302a4160883f0dd3162c0f183770de90b0613282c08c7712944b442c181520b042c586e90c7610d2374c58b07662bc431d8752858302a41a2834b058222ca347c1dd07621a3603188fc858307742c5865905820fa42ddc2eb15e21a742c2868e858307741df83b315e20b0445641118a060442226c82d15e216140808c890e99044613a84c7022216d21dacce707d10d2e05481dd0696162c1da837f17f61ba41f643b594aa02a40ee858b0a2213cc37e85bb02d611343f2439b8a421a320e7c37108e902a61da81db01510316551812b1a0e19bc33381ce815322a4062800700820454054833d91020afe48f8454818b20fc054839b018a22041da88b3057e229402d83730a22295409d8db306790afe454806b1b8622ca062c8b7110222a4459806b018a0ed428882bf1165073e2368171039e1f821dac0f5076905d60358174876b22cc05483b511511a9629e851908d90ed6456800d107e0ed4456468b8fea22040358dc2876b22dc3fa88810cb201ac49f8e4f14ce3e3c0308864867b13b419e41cf8a8e144469681ce87371fd4054433d84b60e6a15fc6fd07de284208eca8b057d03161c489371e12059406280611cc6047456040479cc6011a059c0b308d90bf602d889084cb22cc108c05b110102a645480a904ca04ac4598211116d09961328959116d099645988a9015208461c48dc283f71b4c1088c0e8167174442440a9816621b405488390082219c5f08a55000e0cf41c083451166076c5ff8a0e839710b442440f9910201ac10780411a120bf2059c8b3015222a466d88ad03b602cc0e580f883b72a8c34540f9907e22b452a88910616333c287820501f1072e035820f008207ea059c8b3015222a466d88ad14aa1d7400386a5061611541a5877f199e143c27681cb03b60fbc16f82050b5a) (ReplayFast.packedGroup 6 0x1dec40e8880867b22cc1848659007e02c47a088a886131134058c8b3082a19643b2803e805322cc19e85110612113432c83fb06f21d440588ebf0282278475d8e151a7a306c01485bf04b90fee44088b3089a196401f83251e820fea226c03f009622a2184c33d11660fb4288830907ea196401f8a3b088b0e2c440433d888a0efc41f8041000e0cf2222c40f115210562228b37082911166878a55116e10d63ab8c3887eb0fd445b441591220fd63ab854707e9103e604803e880f1afc3468b8287f722cc44189d307db075c27943e7907e0e0602088a886d32e241a1c4fd09ed0cee01f86f91a5d0c261ba802106762a843658876828f0dec0a3425195d61dbc3b187bf04a23d6a180c9a30a1a0c22155c6dd15862d7a0a4cc0d0b623314173860a828f180c50140b38fd61fbc40a878d0df215c464a40b19d7e07fa04dc4bb0a0e265204cc1470161020e368830f173e330c3f8406f8dbe0afc42c403f916602640378149055600fc0d780cb0cb2164456380b2807f052404c82ab116601bc01f809b0106225432c83691c39020e1df8659150208141a0897d064a1b6c32c86810e2a218c0418e4885a7154c20a877e857f1504298816a855700fc04d829d9ae606b61ba886a8293026c01f812792aa20fa092c99915d61ae46b0409b9102026c0928ced00dd049604d88b300de00fc04c8149024a06b41d7886b0d7e0a740ce81c903b2081403e89f513ca049a0a4c06f1166049401f814911660264037809b007e06b61df81ac853b196416941ad8086196444a829314e62e9c169820b035a11cc0d38596835b3474582822c82930dbc4354135853a0c1c15f8af081372204459806f013604961078a808233083c1c0409b84ca00fc04c809b023220fc456886b0c06302c50183b1030a129c03188b0823320fc01f837b10d5026e459806f007e0efc59d86590db501be1a1806f116d0256113830306ea24f41f683b10316025404d82ab0c8a26aa037c03f013222cc2a48aa30e3e1b9c3908f3500de04642af8935035e19444568157019e320428f8e2d023e032c4308181101a203c3cd891d17423cac63780fb026a374a08cc03f013222cc08c855f0a922a8c390871f1e6a06b2037c03f013222cc0af8149035e1524551871f0ca238b466f8ac700de06bc0678c811a9a323c08f812507fe114c430414995461524180814882bf0efc68c89e3107e32640af41ad8ca222b40ab851f1a9a031c1ff83fd07ce08140d6883e87cf148c2f1411783d6003a073c0e5022e039a1e9c11f0c7e2c121d6c5430ba2162430c438194e20eb208cc03f0a9204621bbc20f14a50d0e1328343116d0d7e301889100420dec60588a5072a0ec402688328687157c01f41cd8a0e17640ff81cd028226ec55589528613014c313830902810ce60e48470865321c4010889a861327844dd85d286030dd414e830913760afe1d881c907cd0a761f283ed03b20ec2116cbe317ca2baa0f2c0cf018e281a0d6c3770685061e06781af190238b408f88bf0aca03944098a1e81bf20f4020887e807f22a401f88b3035a037c0c38211123e089c19c883c830f1fd410840df835a22a4180803f04da037c0c38325123e0ca400382be830f2a8c0ca80151101037e4598aa30e1602643fa8881000601ac2aa814315361c8c32886671c9e081465e83ef0bc216f42df854301be0dcc598829d13261c9c20f82df0ace0fec0c38028835b22a40d6803f116607941168227107e0ce60038340845b1ed444041e58f6a23e20d6c8a9007e0ce4180834511520264551870b007e22cc1af84c90aaa050c06f822d002a089c15f8837063a0c6c1f7800f002206b206fcaa30aaa1c8c3338651028622cc3fa846d097a037c52e83ef0bc207942898727083e053c3a2435f915200fc04c8a2b0005071e0e3814d02d5048606a812086bb35ac2b78a328697237449f832f041601844948c970695074e0e981c700f90d2e1fe8d4c86730104003811506790c064548301000e010408a833d007d0c0645b88a9007e22cc345883e85e3150423642d39c9e2d145fa42b9858a0af4031806704d62b6a0ddcba508dd056e490882a807f00fc43541498e3e2994390406f932222b201fc03f01320454459806f154622a40068007037630f417a83cf115a050c0a48c13178611541a284ed02b61c8c3288a3f19e9056e1ca8aa30a7e38b466f846d0aca29ac30382d505a216242df838e829301bc01f88a9001a22b455180410572220201fc06f154622a401f88ad02920ae441f8099036a2a8c0a188b313d6192c16987230a7e2b1c23688ab0a26056c6d8800f07de0c741a082051396150c39e42d385ea19443338a230e360c2c2898b7111550ae60a1855502621dfc3918ccf0cce0ae42d6830108d90526037803f115a22a40a4809905ea06d45e183ce82932a8c1168099116615540a187230ca2199c0a4422d802a20ea0a4c2f516e20524107846d110a144c3824149829217a201fc8a9013222cc17a803f036a26040638b81187a27045318183045a09dc4a782091e9508b674085da826b33ac34e876305aa2baa01fc135007e3de441f41338702278c66786e108a900fe09a84c900de22a44598099154627ac14a82f10b7e08b41698133138216fc3c982f504ee09f4122803f0eee1dd464d8783035215aa116c651045a))))) (q (q (q (ReplayFast.packedGroup 6 0xefc0a0820f015d050607e8029007e01bc054805b0aaa2d1c1418895110224240be88e9061622bc6168505023330ec45540fd80b6155403780a90ca21c8c381803f116600a444a828104e6242445586df115d02a6098805b0152050401f86d1116601bc014870b077e02bc08c820b042606e40d3889514e603f41284141807e1b44459806f0052016c2aa870b077e00bc328865b0ca63c943918c9f0eda0a4c3788ccd0fa62e9c41783911309046601f806f0052016c38583bf015e225447480fd1166084c105803f0da200a44748a7307a6094454680c109361d8c2cc87bd0e5e2c3a057c8b317fa393c5fa85e3174e0e4406085c30fa902a64358b371101023e1f181c9015101be0e6883f03de20fc037802f030d01be41f806f026200fc36c80290c06023c0af889512120464057830f10f623ac1bd8c0b0a0e0e5457741198c06219c4ce88890a0e12ec0ff8140815f00fc37988b30db216fc18786b7116600a401f89090c0600bc3b288630cbe21ac6058395069e25c405784b8811f01bc1df808f1166046444a406f805e01bc41f8187830e22b2037c06f107e07be014803f03cb198c0e7406f80de0736098883f030f155430188fd030e0b7c48541878aaa144c1438ab6828f00a424a88b308822c0421483f31b2d01be41f806f112a061c0178029007e2424207884d11d6051c1bd84bb0399061e0178029007e21c4090c6630b4503e62a084e080df20fc07c88b3005200fc36883bf005e180c09088e1114a23ac4aa850709761bac037889111aa0f34187836912922f6c23084210722090c5918c468243225409083bf007e1bcc01486d111661c4c3b28863071a197c3e987cf07da1db2090c03f0da222cc1078120826300bc4564121807e1bcc01488b30cb205f46488d2517462d1c62a83f481f300a401f8909112903661c887d100bb1e6c137893880b7103c45b402f807e13245f680d9068a016c01f86d1116600a42648b8b015600bc0d780cf18de134c66f8b07120e1ad41ff8c591c6a1ccc53482d105960b3c646869d03ca177c0f9402f805e036402e80818726220202ec029116600fc02d840f09922e2c06a805d14622c5437b80810416084c2ee8121116600fc3688029146202ac02d81a701f104864598029007e1b440178d55115621ac05580d909922e2c57c8e350ada2a3434e88af161a26b206cc02f00b600fc4598029081e13245c580d9118e300c343890902423b4c45d87cb030d048661c885505290366017829d110200bc459805b0052048444a402f807e13245c588a9005e036404cccd3110100be01f88b30052016c79680ab005e031c0d780cf190238b4142811f120e2c1c2b88799026203ea017c895005222cc01f80ab00b63cb4474817d03de00bc3d28099047e00a44598e811272325c5a340d9866a0c4a02dc05b107d018622e8dc7108d016e06c805b007e13245c583f701b201841b888b3150a0842142c2851935036641f832b00b600fc2648b8b01b2233c43640d980b60cac4ce803f0052225448480d9150a0c0206cc029007e22cc03080ab00b6031c24a8aaf06761dcc06c85bf0cf6121c1c7432b86560d2c41f432b916600fc368802900c2298c66f80c70992300c055832a86972554014803f0da222cc03080ab14c6016c66f80c710fe0cae484832b08c205f449d405b9166016c030433586ee22ca030c34b00c200fc2648b8b066a20fc1fbcf7911050cd61a58061066a334c41d4335869601841b88334869700fc2648b8b115220fc0308313004221aa19dc8b307ee3554278843c866b2a144404301807e00a448488b309922e2c3e5886711120c04442432b84de082464d879884df08fc18a891480c3018441f803f09922e2c047c7b111010186030826f112a22cc109803f0da2323c518840f09922e2c49b808f067623042ee883084df22cc01f8c8f1462103c2648b8b19222ac45608b3307fe20d43eb8391066901861fd832b065a032401f86d1116600a405580610696325c2e086f904de35821fdc0dd01920fea189c8b3041e27f41fd831301920cca1fdc029007e22cc0558c91081e13245c587a107fa2ccc7ce833687db15a4255405d9166017435a8a9907fe177c53b8a6e851f153c21a4029881e00a40cfc361116d04c601f8ca911661b44098819f1aa2194c67542339776220209fc1e300420dc443d87571909023e459820b007e01843b18929192e19dc21b8c8d0d36023c5614131807e22cc4948763086e352464640fd807e22cc2df867b121a2a3207cc5ab19e610dc4944029807e2fb41478a5501f204c401488b308a609b426483ed086604fa07cc0f907f6143c229803f01fa20fc0038029082a22cc136828f14aa1c2c22a864b199e1dfc102823307de272c2f2841f0dda16f423384690c7a1b321fdc28f103a03e64598029051e114c26480f8851f1054014828f0a2211ba147c03f082a00a445980fd0836329c14780fd064a105401f83fb16d9106e01f88b3089a0c2c1478a3b1e12195c6a3841b1cc622cc01f89990f8a0684246446f807e20fc4598a7908a703f4454444d91660e24185828e882b03f422643f5902a0aaa19ec64908d90a0e459803f0cf6290c1418e4c8613319c0a58bd284630bdc53a40fd881e0fd2058c0fd046100a6435803f016200a428788b30612196419e8a3b07f7) (ReplayFast.packedGroup 6 0x16c07e8259179605bc0f583bf07f61044141865107de2254539828d115621ac41f823119860f9604180c109110a365398909115612545808497087a251c616416f80b60c9407e825906fe05bc14683ef04160a0400782e514aa07740b588fd029e052c031833b15e22fe2172c83f11560a6e429886a851b1bcc1fd84d482df0fec151841105060cec105800f0a82053c0b5816f0e0a07740e481d9056e146c331807d0dd60b941f2425987f6100c143847906060a8c3288259001e158c02b42598806186c12c8e8b0c15015e21a840305460cec18183fb050e15040a7816b0392076402b807d04ba0a6a07ecb5b0831026671b818f08da2f2c07c405b80b6220404c83191ece03f204cc09900b500a61468028860b0c14014402d805a156a2afcc830051085610a80288a9f191c014452f8e5a00a2293c74f005109e613c80288a4b2c0c0144523805a185a1c3c3870051092612480288a0b2b8c01441b7836e00a2281cf1d005113f60168cc682a7054c01440e381c600a2279c5eb005113c6446802889d732bc01444e78cfe00a226acbd10051131e76b8028854b0a9401444b98f4600a2130c261005112de2e28028846f08dc014425f84be00a2115c22b005107860f080288957255c01444a598ba00a2250cad100510d8e1b18028893b27a4014449b918a00a2249c66b005108d611a8028808b0114014449197b200a2246c02d18d5121e2fc802888f333040144471967200a2237c9730051117e292802888ab00b440f4347868e00a2111c2230051114e5658028889f1cac014444d9dda00a221acb2f0051024e0498028884b117c014421f843e00a220fceb10051106e3a080288833289c0144405805a1012032c0650051105e4818028864f0c9c01442e185c200a220ac02d0ebd104e26a80288823317c014440f99de00a2051c0a300511036541802887770eec0144217805a085a204cc070051101e505802888071894014440192fe00a21ffcc4500510ff64bc802887f7172c01443f793de00a21facc0500510fce61b8028802f00b400b43ed8c4600a21ecca5b005106ae0d5802887af3eac01443d396a200a21cfc39f00510f365ee802887572d5c01442a3854600a21cecb9100510e4e30f8028815b00b40564379889e00a21bbc8f700510d661ac802886d332ac014434b972600a219fc9e700510cee58b8028866b2d3c014432b8fee00a2189cedb00510c2e4e8802886132bfc01443019d5600a216fca5f00510b4e5538028859f00b43c5429f805a172214aca1d00510a1e52c8028850b199401442838bf600a2140c5ed005109ce2f7802884df10440144265805a1982128c02d080508be20b8028844b19b40144213882600a2108c5f30051083e2f880288417106401442098bea00a20ffc5f7005107ce2fe802883df17fc01441cd8b9e00a20ccc5cd0051064e2048028831f1034014415f8c5200a20a3c1930b1905062bd860b0c4103a62c5852b0ae9032e4f981dd02d623f40c7806700c62e0c617800f06420c2204ec02903c20dbc04e405b8052172c06581411122212c0a3815f10f6235402d819901d106ee01485cb0bfa212458b4199918e0bd45b88651032f00a411a8b391a69057e1128028828322040658141107e051c0af8511112a057c40e8187952a22a20afc86b017e1dec5c388a8828f00a411a85cb0c4a29641bc852712f60cfa0a0c8810196049a04fc1e30a2229540b589631256027c2d941318052172c51386230291049629581710a7212f40cc40fd81fa00a42e5862514b208bc0dd40fd9a6200a2065c881017e032c074c02915a225f4124888d1e3a19b425b40cb805206bc563823514b622aa05fc02915a232bc627800f04923c7416982f0815f00a46278235195e2b4465a800e8153162c09a404b9a2e30b201fc24305de09ea016c5d7005300a401f802d1782012a047c02106e2141c5db8105073a27ec30a402980521ec4047405b92aa2242017cbcb116d00a64548029116600b46698210805300bc45688a9107e00fc01488b30152016c1398029007e22cc01681af0e7202fc01d818d050212540578146817f00a401f86d1116600b40d78739019600bc0748899120e065c44e856d094202fc2cc86770a4624a434984010412179a074c029007e22cc01681af0e72032c01788e902fa241c0598653168e0492059c99901d208fc44f40af8cee1a6a054c29d011f0994016406f806610fa016c02f005a22b4014803f053e01ba040cb6d00d622a2037c081007e00b43b2806e810300b46a2806f807e012c463402d805e22b4054806f005a00fc459802900b6155438583bf0132083c057865105021c8c14388aa805b00fc054802900b61b444598555077e00b42df867b15ce02042b68a4508b635c4273852f15b21bc45968a8c810300fc36880290cf62c6c45985bf071e2b9c45786ef010219447188a250d3a1094248849b059202ca040c8b3007e1c8c43586c50de20dbc65883d6805b016c2aa8c39015201bc08a86ed005a1394435830306de2cc420383d9011d00b602d80a901fa199c3378651010200fc03780290e160efc45786431156125434d86a1015e19dc175820510d611b41b78b310a3e0a5c016814681fb1554391886b0d8a1c04381830306de2b5c23683ab0e6902a609880fd00de22cc054805b0e16)) (q (ReplayFast.packedGroup 6 0x10f207cc28509e603e4236410f802a180c0c2808f0a860fec424846d097a14ac15f85410d9a14dc47e81c7029e018c578807d06460b7c15382bc81fb043c02180b1002a04542648e6305262fa4198820d040e38ec7c78405112a22ac0d280fd1601043e047886a8163005428983ed07b205bc25e844c811f150c00a83fb06f6100c143822b060607ac1508299097a14ac026825d129a1b341d8807d12a6003c05c80b50b0e066a040c01509ce054a02bc8b700ae020203bc0150a260f6411182371c6e113202bc8b700ae194403b801500b601042b1811a80af01dc00a808f083210b41fd847100b60dc4509804101620502020c6631796073a00ac01503b620fc02d80411152016c02b8015075e043c074858b08fa0f3419d839f07f611c471b846d0a8a1382087c015013a015c435810f044a0a14114825911aa11b46ea88530c5a0fbc528425980ae33b412c82e3002a1bb41fd8c730d9a0c84236800f0a82037a114c6ed07f60f6411182371c6e0a14112822904b314ac23642298d9a0c8416f410f813a21ac37684c907f61064238810f11aa214c1f781f31baa088c0078e370642138436685211d79043e1fd847108320ebc3768ced1426084436685210a560cec0f98205115611b4087819d0309084625e8e370656083e13182230af611b202bc01503b6015a101c0650b5d080610281f283b701940ed832b063e098c111857b05c631ca0edc3fb092611c43768e37001e032e190841a80af20fc45b805b0082015c00a80cb1151062e1018533056605b2065c09d0196052e0d2886a819729540654057907e016c02088a900ae22da0a3c3210976062c0848ecf028e02f202bcb5b00ad037e1058a5080af016c02b80df115e0634455414185be1bb41fd800f04c2098c0a040df87f6005402d8471142633b404e80570dda12ec06f822303160b7c08480bd029622ac435858d1aae30ea0c5c3c3001d037e1fd84711426319467686ed03e60fbc06f800f04c2098c2bd860b080e108412c40df83e6084c25d8109078602f4236814b0c9a2bc415e409985be07ca02bc8b707b208dc1118419050a089404c401581be015c0ed818b040201940cb8015108108060c583fb026220ea0c5c4930832062c020819711761b9422741978a9212420c5c493083201141fd813108e221fc44288670152125401d8c3b07de34ac01f804b06d2139471b851b09bd04c6249819680af015c45b40df81be04c20a8cac51079037e249806518fa037c11a820502a220fa0aec15d158d05462498419008a220408c886911323754092c555089d0466498844f019a155206fc49300ca31f41fd849303e60fbc20c804501be044641e886910a6226206fc045092610641f783fb08e2037c0548909089e155408884611072210c24a817d19be1a8a088c4d909ae155406681af167e1bac5b440df89d602b64f5800e8153219c41d88531109015e3858057040a02b402d8077064a08ac1bf811101be21a444b81a501510446192837f061e04440b28381108104462c58bb50269015e056807700b6046419280df112e015c08881a510d1046602d8077015a0f9c19280570716044449b80cd022f069441c41118b16150c1fd840303d614ac25e81250a7205c42d38537076602e40a840578b160f642a183fb14aa04d4088837f085a100c14380570c3a253400740ad912a02b402d88a901c701ac54e89da815b016c187807707f602b4102832f0456088c11b838b01c6045c0b7820f04e629442a9811908d905be11583fb079a082419d85210b1234141d641179c6e14ac2a08705001e146c0a7857f0a6d038e11b82231c6e063c20c84e1044a0a1417840ad80b601dc056838b07b20fec071811702de062c0e5855303760cec14081199092108441f811910d5062e1fd83d9022e146c0c5855309b206ee0f9828508d905be1ec87050402146a08bc28307de0b92071c3d90a8611e421a88ab092a13ca056c30f015a33b40d280e3080620e2056c3d91cc638ec7c787610f5e24dc187832f0032132420283fb022e05bc38281eb0e2a19440dd842d172a1394056829b107d072e1fd84e309ba0cec14084bb039505be1ec83fb0a3605bc100818b09b21c5432881f2831712ec2a183fb09c2082c19d82810a42162442482950baa13d400786070172062c0b5420189760fec29585410afe319427085370a060a0405c814d001e2bc410082bc82df3b8c208411787b20fec1368403050e015c08b821680ef016c03b816f114a08a4463416f80ee0206040805a8263016c1f3807780ee22da08dc51114aa0f5c04f40fd84e232ca03bc89501fa016c18780770236081411182371c6e2ed438b411b87b22f2c04f407780b603f4331816f040a046c3018909115e08dc1118e370456141c09884df001e084403b416f80b62f2c2d1805b07b22f2c30189090de6010c0c2816f051a2334439846d1a4a05f43198ba3092e2d92146c4bb0a0e1bac1a184df08420fbc12ccee7115507ae14182a3067505be2a08a9b115d01de28386eb01fe2e5c38281390b1a01dc25b40fd916e05bc111823700b608ac10280fd014f22ac007889510d620fc62880a705ee020a0b7c05b01fa0fec12c8bcb02de0a340f58281079a03e625e80f883d707ac1df81f307de225443588ab107e05f466188530076110c24c83e4851b) (q (ReplayFast.packedGroup 6 0x20c1fd804b12aa148c425404b846a0c240678126807f021402c800b002a00fc44d88a50172025a01fc0b901061b5c1df809712aa21ec46a884b009600ec4298b5501e234ac01f801b1d0608b204bc325077e23ec6b984a113d60c7406c87150d02025c1c688ab0fa60fc43b640d9846a00541fd865108a60b84162814b001e0f741e8822f00b5031614181ff07de194404b40b987da0854250409796ea1c3a042cb3700b3002c0cb889500b222da038c19303dd01660058015010a220460783bf010604b45dd80b911f621ac5eb80d511562b1c038819d09ca0ef40b588fd0a2e025c613806700b204e441f4071892a2b1c2ca817900e102e65dd83bf025a21ac5eb80d5107e180c1de88fd056e0ad41fa404b892a00ec61d8d2b007e012a038c0b908521fbc3f687ad104e01c40df40b994f62c8c01984b1037e090c17787a91b96360416a834c810b002c04180850156220403b88eb17720d7c3fc40ab8a86159c0714085910202140a08651015602d65dd88b6815722dc6458bf1033a180c06a8ac71085021620183fb181a159c45b807797760ce4645400b810a01dc0054085801602ac04240b382920312055c49300ca1c7c00a823505c2107c1ee8d72810b002c2498084814f05340b640858da2002c09b80b3010a21fc05580a7113a15b465c818d06ba346c54740a780ca00541fd80a71132008c1028a530c061c8c681855712ba11b41ce85650dd60b7c26180ff0169021608a8045026e0efc03283fb121202e4556805702fa02ac3918461010a233459f8669032212c41f7803905ee33e40f9408588120fd41028a531a0611b43198c43010902e60228137014e220448481150da20efc385801507f6113c011820511da3a3449880db01ba180c6818557073a036411b82230dd621bc007846d12ba130c07f8565016b106c28080b90c1e05a4013c2b1036d008e032871f0e4600541fd81f3004e11fc20e841f00460f741f0811315e102ce0058045026e1c2c059883d10fe035405580b515a6227205ac86901aa314c27280c51132125461d88531abe30b41f882cd0cf21152059c00b008a04dc0598aad00ae0544661817d173e03544748c53194502ce0058015008a04dc37580c50a3a02cc18780c50dd604f41028223046e2a5c421800f12ba130c2b2841b016a13ea09ec01507f607cc1f7802709a6107c16180d505d607f453f88428167019441d8885027a053c43380a9015623a4210817d07f20fc43918b890166155c319846c826f00544438493002a226c4848ab3077e019409b80a71196125424b804510e205f43918ac70b2a15a40b78191892a0fec66f876f185a112421e8dbd07de0804498416f8e161aa4258863300722d1c2518454826f005444d890915660efc42288e9008a21c4062817d1196375456381b90961002e00580f7802a22b407b88a8823b00540ef88c710fa220a089c103026d002e45b8b5b0015043e11383fc814f14bc062400b801625540058015081e08d417082c5058635cc4f583db05fe0abc0a581ad08d215647c24083802a22b2012c3ef03dd002e05383cd043a002c0b7802509ca220445b8015115a02ac0874025802a100c115830306f6121c0128299004e11a408e400b814e0f3400a800b0282220445688ed107e2254435847b0105002e00a80a707f60fb460681bd022606ac234800b054a0cd42ac866315e20c1c03681c917f606440b541bd84560c0c24382bd03260cf20a0c01504560c0c0a0848682df11e406240a782de029c10e402589560092053c0a70a3e11ac2338113004a139444088b7021f1bcc69287650caa225443588ab092e05f45b24025802a100c181837b090e009420e40a782de043c00a83bf014e0544556819b11c22eb4475419b825a22b2087c10f02df19443cf414987f60fb40a4414f9076221461d8866821f119c23c810f014f11e423380c51102052c11b80a6829700541fd81f308d6119c013841d058a0b0c00582ff055d050601382c482270fec1f68c0d07a60b9c089413d910e20ec4428ac910cd044e1fd83ed0c163032087c15100ae2ab4087801502263e1405381c9046e019c5d841139796375446a410f802a0fd410282930fbe0cca053c3fb002a11e420e81f3040a088c05340c58dd60fec1f6842b13e20fd2047c555153502061c984dd0f2e044c09e405b88fa11b202bcbbf10d1005602b81db00ae049400a805b010203141fd8131008a0494440886b0e8622a2040c0570926019463e805b00ae01de343849080b7015c02d844f07f604c40cb8c190926080c0328a470832011400a886b112a22ac49a890902fa12544ae84970c6622bc66f8d8b0aca26642838c65185a350451a88d080b70fec098888080af023c040805700ee016c07ec14b116d01de00a85110dfa1c5c1058a130421015e45b8057011e020402d88f1115201dc71d8f8f1cc621ac45582d91f8a20544a882d50379015e45b808f00ae016c1d78081002a21ac0d2860315e9038e12e840081630bcc1f683ac811f22dc02d8057002a0fec04780e30a2223c407e80b117d2081416b81eb0396052c52a40fd802a14441fd840304561c1c0f540e380b6015c04788a90137038c44a408f802a023c04d814b023503e60b885390b69026e05883250a86005407e838b0c060614455849501f2043c210842d0136) (ReplayFast.packedGroup 6 0x30ac7c3402d802a22b40a48821101209b41ff8421005a01547c78e3b1cc628bc5608779007a0fbc0588714805b00543fe88a8801b005402288ad02922084006800507da030c02580d1005a010c064806b11cd032600a804318563e12021cbe1107100b600a83ed0186010c45686ed07f62cc41ff802d08421a0c5b980e5045603241b383b70d1103262068a128097012c022c045116d030e37683fb0ace3182022c0051102027452b8082801b00540ca800d008a231c5e58882808b00340028045116e02741a28015115a00545e5883b110a219c0c4888b00762a1c6af8c81018e290407d8d01123a1e72022c00d000a22dc5e586f30da20054443883b0eca19446408044801b00540ca88a9001a077444088b7002a020c059cc8b0155026619080988157065407f405b83363e12006c11d00b6020c45b8015032a0034440812d115621ac41f803b0c563e1202dc6d1002a001408e81e107da1bb41fd88ad116e1bcc38782670ca2004452b83ed07f622244478c0d0e7619cc00783570e6101161f683fb1112223c606873b0ce61cc42b28ecf001e0046137823703dd002e3b388e0800b002c0028011008a04ac032849300b61c7429d81e8812b01943378cfc805b0a2c09340118016001400a836117d9001645b800b000a004404a86e9005a061c44a402d80160014008802d012a1ba411a84eb094225f40eb8067104605a429e851902aa11b46438252812b002c0028011005a04cc04a8015115a0fec11a883f019e0c2204ac58b00b6077400a886b0d4a3e12016c00b000a00440168095002a22b420183fb044e0a0c1f7877b16ed025605580d1021e100c1fd8227050612042a182a308da14ac29e84c5012a208c0074095821e089c1fd831b129a062a016c58b0129004645b813d000a00440418955046a0fec3b282d3019e20fa008c895000a02cc00580f70106030c1f6886b0de634940ee86d1002a0fec4aa8f850a321d94229865507de107469984cd002212cc01688aa81870fec11a8b5b03fd02ce0028b3701ed00164408005116e02cc00a8bbb113502ce1c58bb3010502c63288486814f115437c8636807f0694438402d902a030c494400d8eca19440a040058016038c0028881007e005445680a70162229446388d510f60c3c006806b05ea05940ba8331005a0f3c3568207072e0e640648851134e2d6434f84a3103618d413240b1802a22b4058886d10d221bc4978a9d1f1e398c0a640a7916e005445680a7016302c47a288e68163005445682391151029e00a8433115a303c5f0886d10d224bc0a5403f800a038c01f405b87f61624290828500b501be0ee858b012216d201fc00b03ba162c09a837f00de00fc04881f10b6d02460ee858b0b0a1a3457883b1074901be1fd853d0a320f343a4846d0b12016e68280b0807f14542c5863b0b6a25a41d88171093e016a002c015000a2fb2016c0dd0771001644a80e30016303c0538005010622dc18781dd077e0054379812d077a0bac1838af102e622ac4358f8502fa045401c88af095e1adc01f802d00be044c167405f847e081c13b403f87f203744d840398a16160c0818901055900b63c087ab0ede070c01c849905ee08c4048865d00bd001605380e3181e002c43f8891110a219c0168115002a221c1df86f3000a12bc09b838d0fa21f4c3e780c3007e02cc3b586b701e60b3c1a7865504622b0a01fc6f31a4a0fe40378d33046200fc3b641378de634943888e3b1cc620542328b3300de030c3b8829f1061030e18a823f11c62b0c1a6406f87f200cc4d8844300321a6413e40058de6030c1c687d10f9a1fb4402842900de01740028831059e118c09b40c38de634940be87111c76398c560881516661fb44058429086201bc349844100722b0c155878d03020d3c18b817a81670c5418b876a80df0fe4037402d81c622440538885001621fc433883b002a221c01d80c3077e303c0be80b301e220445aa81230aee034c01681c4816700ec06180b3071a1f443e787ed085234a469183f909321fec49c40b38de634943888e3b1cc62b043b687ed101e10a421886931a45029e00a8bed01c6002c44088b707da02cc1df81dd002a22b41de8af1025a22bc0ad814f044a0a1415b80a708d9056e15a88fc829f13fc0f741138caa19dc34e40ff825a167a071c11301fe038c45b888111e222a44558f8f1cc6225454e814d9c7605d440a8399104a38f44cc868517e5052e1878a9d02ca24fc49b8f8f1cc638ec265801915820dac3f6879b03da109c619891482932d0c441413d802a2fb209bc6770861044e607800b01fe150c05580d10226220409b851500a614bc44a8015115a22bc39287dd07e504de4788293002a22b45e7883e824f150c1fd82750856153c2844113801603fc05580d100a3162c18183b500a20ec207fc01517da038e00581dd1102020c64588b681b314a40ab405980ca1c8c00a83fb07ee11fc1ce403f958610da005c00b00b200fc02280a1802a0fec24982350972126c22782e108fe107416189eb0012028205cc389170d002e44a80d9007e22a402c800b01721b5c250886b061a22dc47d89c10f8622ac0ad895081b3016401f8403044e1fd400a88ad07f60314410409789a608141f781f2810b22fc24984ff07ed016601f804b802a000c454403f8016065c02c803f112a)))) (q (q (ReplayFast.packedGroup 6 0x19440f9820502c62202006c2230755002e005805f107e334c00481af0b3638b445789050ade0a7444a800513360222005c8b70012002c00681171075003667688808017002402f800d001601bc02a883a80df33b40c48220801b057c004805f001a063c037883d10760c3c1c5832f0e2a081432881ee80df00140c781af19da2bb4444887f091603c44ad81e680bf22dc02f8cd3098e002441f88ad0a46225202fc009098e22045678a1a80ab0e2c5678c1080a30dbc0af8303045605641808def001e0c84536400980a2255445b800900a2015428a81dd077e01c402f8371115a22041de82eb15e208f4080878480bf2254004805100aa14541df805f00e62204096806e80bf115c0024055895621aa028c00900a222dc669883f053a017c02c84eb046a10cc02a80850a3214f444a8005011219cc23682850a4214143a34055800a115c379889b1a4a1d9432a8054810b162c0ee809100de16dc228844b0505014602888b68107162c1d783a505fe2bc42c2874d0736163a028c00900a2220402f805b83ba0efc02d4055800a3cac64a875902c2060c041899701a61dc402a8ae8810715cc56980d312510146004888103ba017c059805f00a221c202fc18f0a1e1bf2028c00503ba1b4c1df80510de619ec75487310306017c328847680bf08ac0af81ef031e22b2004c00912aa017a03bc50d18b5017e002800900e60efc255808300ee224443d88a50eb62f3477d848502fe115c1d38be70fb2017c4e74083800a0024255860306e2073c33184ed075e01f61f182ff04d22bc203bc00500e612ac30183bf10d622041de82eb112a239c5eb82470d2101c6301807080e7180c4568071831e144c252844d030a1c1425f804385be06ea004c009008622dc21983bf19a62cdc02c8235064a21ac1848341061a20fc00286d309fa34740698895071a30c412380890fa60b541a880ed0f11016627586c9039a26e400740438086002445b804f08662204476883f10d603542238bf109a632fc10682071b9a094202ac7e904a1013e0af830304560dbc14c8def04b62e0c19c86be80870024021804b9102225441f8045804621aa021c8b7000a1b4c2198881191601dc44a883f033a0b1c5d680d50b2e2fc46478cbf11f634742398c5519b100d60bf8be28013002445640278456057c1128070804700143698cc3173e091c0448bcd1df63d6c2428b05127200d40dc8a4f04f5002605f8009004622dc01381cd031e088c1cf81f3097a1944435802d09da14ac212402d800a11745124027831e131c00a85530a82009c276801b08da0a14290827903e5009e00286f30a69008e0048881107e0014263889510d60a4c45782470aa1006e0cc846c802b138436384bd1c6e11c4124822508d900361b7821f02be0c0c115830105320c2c6f7800f04b61aec703400982be08ac23782a308da15042094005800a002418c8f67001a0fec0048015000a22b40328527095a006c41f80cf09a20fbc25c401b923e334c050852480130024002801b001a124c0118027002a22b406d83fb012e294a013c493002a22b402180651106219c001801f0256025438e8cbb0a7626d4236839508f9008e0068493002a0024002801b00ca1bb41fd852500061c7c39186870d52340c2c4864f0552074c01188bb092a16542b28607076e01f4031816902aa02ec0654023802a22b41fd83ed181a0212004c0050036003400480270dda0fec24980230106036c26784d3095a0fbc04c841a8047065c249805906c20dc43768885092a06344448105004616544fd82370aca003c767861319390026002801b001a00b4301828f089e00242ab82df092600141b8801507f6008c0f9851700e61072016c37107f6124c28281d500c6013c1d1401b802a0654454883f002a006c0c4802d001a001400a86ed107e124c0cb8361092201640d7851d023e03942cb89750aca2cfc59284f90d96184c1ea402d80360034002802788121bb400a83fb09260d84227850501b2284c20d401b801a001400d828f013a20fc00a844f1a06155c004802d063e083a004c44f0aae340c249805909221bb400a8009064211b420e841b06b202dc05d83d507be05a43088026805b00b4007823708da0d641f78b9d015100b64658871001e11b4429823707de0d6200dc00d000a0fb4376801507f6124c1fb850507de284c20d84ad099a22b2006c005001a3de40068005002a065466988a8801b001400a800d005a22b4022804b016a010c00a88ad068a22444418867078a120c79e801b110a0f3c4da8b770362068453582d505a21a7c21d827a803710cc19388890e2a2afc569865d0e26006c12887e710c9012e0228005001a005401688ad009622a445b804300d6239c435404b802a22b44488883008600541e28f3d10ce04541a2804b110a36941e48fc51c76398c7c781770ec211943d387c1137a0702025c043002a0f1479e84330d2a0c9c0fd88891b4a0f3c1e48e3b1cc63e3c0bb8ac1020e1fb439f4045805a04f2021c15300a6028a016c00d000a00b445b88810716008400a8561007d00f60178880805b00340028881116e180c1df8083025a208c1b883bf0dda0ef417f8307182e381c5bd400d802a0114456882102922eec00a8045115a05244108005001a20240168043007a0154473403d915a05243fe80d5154a) (ReplayFast.packedGroup 6 0x69c0c0895a805f22540028495060608ac01888af043200bc3288225050a1a6c4ae846d0ce615942958606805f001410c82c5005e0af2020c005060608ac1bd860318160ec40268063052e09ac15d402f80c633dc45a87490c0e15fc2be8bf708d900b65528c531125006e46a8ced1085004667688388017002c4408011022a0efc02580050cf612544ae869f0b3615c4045801b0f8e1d2c42b876e8037001416482cb06c9004600580111102012c24a801b15da20fa00dc085107d004645b80050036198c00880411796168c43584571129006e00286d90cf62c6c00483bf112222143798d2516ce23ec24a8c59102a1a7c2cd87c9059621d404582fa80230014005801b0cc61b6433d801116360d14017804b092a38c4016869f109621ec17b82ef01aa00ec42981611abe2a1c3b784a307f2329441a80a6805f0dbc0174011800a19ec36c80091122221441d80110de6349476288fb1a3a12541b78c550d3e0bbc433402d899202ac41f886b033a24b200dc005077e19ec00d804b092a1a7c016889508ae001436c849707821f1a016c08b0b35006e00286d90cf62c6c448887f10761bcc6928d1d11f623a46a8400b915a002c016801a806f00145bc86b1070900b60028009085e38cc1b888ab143222ba00dc01b000a012c718865104060086516883e803722b4005804f0042220400580050db219ec58d80090c5e014446a884b171a21ec016803b1baa19442518037003611543198ebc80a3001436c867b00121bcc6748ec51a4a01443c388cd1b963ca432a8e3080a3001436c867b1d8a1594331800917963aa41ca86f31a4a10bc25d86ef0a0203940858af107d2067419c82c7158e001436c867b1d8a15c458d884310de00b47418c20809f00140048371085e38cc02781e51796235450c88ea809f00144428a191111012e00488aa8037002400d4037839a088c0ff401b800a1bbc25d842f01be294400782131426051c0848ecf003614c405e4021801600841b78663002200be017847480230024442883b092a2bb423a400b915a001400880370016012c004862f000a19ec0048125089e24d41518205112a0014187808912620cbc0ae886e809722b41bd800500ca124c0928143060608ac20f8313057a01b413580928017221c556800b0976141c1a5808f00ca050c181822b083e29340364037800a004401b800b001218bc03880090926113c49a81990546082410283ef0222001422b8119107100de01b800900962264516883c8097001433d826d0db200241df88ab092a2b1c34f83c1036500de13680050cf6004400483bf006e0494465889b0a3a21145598495092e102c34f83a1158e06e43e34037824a221a008c03d006e004444080050db204541df889500ea21aa01bc04b002322b4440802f02420042013c42309190046440802f0cc622dc002822b06061b6433d8b1b001209b41df86f31d523b1469283950ae22fec19c82c7151a194432a82bd058a310c62a82a702ce1a7c00a808707de3b2c455400980120d8400889550012065c0088037004e22040278051115a2ee44574051801212442498077020a1bbc1ef86c90a0a284a027c0050cf6008408a83bf009d00de0088009006e065c002867b0da604541df84ab00e2002c02880db19be2bf42698b07099e00743ac8c590d622b645348ca304960e3a028c0050cf6013e435845d1dea166c2ca869f02f231fa01bc009002e0042013c4a5031e002424983690a0a282200bc18f0a2609fc01b401180120d8400b8010804b124c09884eb09e2157a00bc009092613ac02c8505015900460048197000a009400886d9077e005c1a288af0ada325435586f90df6116c522817f15b229a46218f8a802f0094008805f002e05446408ab2804b004402f8025000a002402780271b8e11744354027911223640428846804b00441df806100ad00462728017107e017c0128073004e0044435402780a2219a012c0090926113c681855700361414012800509260194354800f063e098431c85d4804b1bbc032810c802f017c002867b0db210cc00b8091159e009403884d315fa2c1c26780c719be007462c86b11b261054304824b10d10096567800902be004442284d3092608ac012401182be002448d80e509260cfc227802700221b1c364855f02ae14b405e4091800a005c0308071012220e422b883c81230024042c0d50926113c6818557088e134c10283ef003607ca038c00510e2115c44d40179076221c43f800b002e01860af8009067e113c0138d030035017e004805f098e0494038800500c201ce00281af1c5a11642cd407190721da44394057800a19ec02b815108ae22742b6845d0e6e166477a8b4d037229a2005c00b0009017e004815f00ca113c0a1833f0a7e006a02aca731519002645b800912aa017a01bc4a508bd002e433845710fd002602a805f00e222b400280090016162c11a8b37006e20fc4358895019e32040448309115e19cc360860480e30154005800900df00143798ea9192a060c4568d250eca195441f80cf1902265a02fc055001208cc45640558016143c1bb800b0a1e105c0c7800900aa151402f888080870664021405f82c608144d981ba80ab002c28783d6801722dc0058955001600242198055088a017c59e88ac80bf221c27e8c1080ab1294222818f0e2a)) (q (ReplayFast.packedGroup 6 0x1c011842f1526026a011c007098e139c439401380021c2c441802d0046000401688830e161324009800111e1004e0028001000e00a424a8e3b1f1e398c59987610f2a1ee43f1848d0846051449b821700260382016c001000e001443683bb117500a608a8006804308644b3400b800a1aac56c8a6a800f002c00484a1000e20fa00dc0051cc62b043df87b3127e0cdc5d5836b042e03744c5835a802327e4002400b907e0e0c004c8a9000300046698011112a00140108009001609b404482470c5e19cc014858b0096006c41f80050b1619cc123803b177a2f141028697088622bc1f786050d820a0a014c00500160024136862f0002012c41f823510a60fbc02c82828043004400280290002002401088a5005a09b4018402d80022cdc43440218052067c0028457005a0004004802f004200c63178059093900860028493000208d400483750606008415c402f800200a459b887a805b00040048b3710dd00a60008955000a002c01486f30db200040048457113220f4018889d005a02bc037402d800a000411a800904da18bc0ee805918920de429e8f848053012c005826d000a0004004823500b218bc67081fe80232554000400b853a0006000800b002200a42c582c080530014000801103c6002c2c58009085e00a4016862f006a00bc3ed82750432142c27b8cff0d8e1b0c260846d073a19043024035801600a40cb88a4805f162c0048197000a23543ad887b11d619cc123801a805b000400580110b160dec126837b03c6162c18183ea8053001400080110016002444080290c5e0014014802f072a00b4435402f805200d40178868806b078c2c5830f006a0e2c5d9803f065e144407c8205054611bc236403583c6162c00483bf074a027c1758af10b0a163c339869f0916066c2db4029800a0dec014826d03c6162c645830307d60e541d8883305fa0ca200dc0050da6108c14882db069a15341ca86b11232163a008c001033e0004005803503a2006c01b81a5002100de01a800b0002020c002401b800a006c0058001006a03a400483cd03a2219c31780051076002444286d30b1610bc11988870fb62224211884f11de348c6948499091e0fbc25a82090aca1b043a6401b800a20ec0048885006a000400587190036219a01ac0050012000400586d3085e220401a838b17763e3c71d88ad0fb600dc676883d108e27fc74684231756011a01bc843142e226201ac0050002077444080090016162c217813506fe2fec6458293072a20fc44a88ad15e61f6c457401b8c5e00141d7858b074a0bac5788c510b0a08142c782a305b9002e000819f0016006c000800508ae3aa41ca802f83c62bd444a400b801600ba018c005007619ec2118e21006e389c42788ef170900be000819e80170014004801b00161bcc64a85770da63aa422b83bf1156108c71388ef14d1002e00d80011102002c02d8c49115d00b65e688948037000400d803103c60d8401688b7000a19ec36980090de600bc43784230eb2324c306834910d20dc42a5402d800a219c016889080630014004801b0da600041df83610cf600c443d886f10722d9c2118c7119260e14427860d01e203bc2e382d1049e2a343de865d102900c6002800900361b4c00083610cf600c441f88d50846324c469860d01ca03c41ca823b1f262292018c0050036002400080310cf61bcc64a8573006a0e2c71d8f8f15821ecc01c803d000a00241b7854b115500f6002883d113203344c583848073001436982170496236a01ac00500121bcc64a85770ae619ec3698b67072a0efc0ee86bf006a20f444c842319260e1430680eb0b8e0b4453e8a69011a364201ac00503ba19ec64586f300120efc02a86550cba1b8c56087e71156108c24c848c8063001433d8009110a219c41d8c9301e221fc1b78cc880370004440801b115e0d8445b803100170e2c00286f30cf61b4c5b38c951cc638ec7c7800a806300141b0850b03c600c409f887b114a302c1ca840a8063046c0f18009077e00bc43883bd060e00e4578402f800a00b65108c0a803722bc00d800106c200f200dc00106c222040ee801b10f631240558870803700140ee83610cf60efc624801b1096238406a8b07199a1d646478395030615e435f880b114a1f3c1c8893680370c0c0ee83bf077a22b2005c1831691000600581970036002c0178001110203f427683af000a180c1b8807c800300bc00d800b1102012c0028495001213b41a2842f10d620fc45b8c3b1dea295c2118001115a22bc25d802d00622a1c072855d0a0100c6002803b01820cb40738cd71d06048c1208802805b214c7c7802c800300040098aa5150e314c0d38f0a805b001424a8ef51c76398c0168013080900be00d800b009612541b783af06060f8c0ce859a8037002c0cb800b1102006c017804b000a12541df886b1dea22540188004805f012c0208023800a1b4c24a88b707163e3c71d8e630e26337c2cd86ab034626645868e248037220400583bf0036008c24a802f000a20f441c8ef50063091c77d8bcd11c600d2017c01b008a2252011c00910862264011886e803700240178005116e0e2c00d8ced1f1e1c4c71d8e6319be2b1c41e86ab034635ba017c04b107e1254181822b04da00241df802f076201fc0ec8063058a194411286a1059a257425387c7014a) (q (ReplayFast.packedGroup 5 0x13ba008c7f5000d00060028007001a144416b801504da00440328d2d0a8e0e1c013839313e6138c26e8db314020004095862f001e084c19d86bd189607fc0fb81f50c9e18e4174807900f607e41b384a902520f1a008c005002a0024369800d05ea004452a84831d4a0f3c1e48177002e1124400876f0cfa3bd447788c3087231a200bc00500120bd4369800d14aa120c1e483cf02ee3a944488911194e002c3894011802a09b4009400180020df40084015800e003416b85110e1200544354013800e001400682d70a22004a00ac007000a1b4c00682d70a220eec00a88ab002e151400c846d114a01a409d83730846096c66483a90a4213b418284de8033001c0148005001a2954004888100d60eec455842f0da6132471d8ca716c628a43898e6301ae3e3c3ed832f0d56101442d854d084607b43be4017800a001c1dd88ab001a0b5c2888963072627cc27184dd1b66003c42d83ef067612b410d8423087a2de412a848b0aca27da00ac007000a00a41dd842f00121b4c00684c9138a22040358165126e006400a88d519e205d43ed839911d6108c5d58baf0ec61e3c7528aea802b0024440816500d6081400680151222295200ac005000e0c3c00682d70da614444b1839309c636cc007833b04aa34f4144857a8027009c1c984dd140218bc1a38e368023001c006851112c627cc040400d801a0094016400d801a0084009800900222e043a18017110900463a18890801b008400482f500260494008800d0f222352008c007024a13240c78513004e36c43828ebd0aa612fc021400d800a001c014842f00421b4c00984c9024a224446a806b117a00444528e3311d6008c00a83ef1a22003412b8ebd040a06640f94015800a00a4211843d087e164c019835504e2095a006c00d0029008e00280290da601ac45e80111cba0f3c1e582ed1c32165a010c005005a008401184c9110200c400b842f10de00a400281b500d61b4c1e782f907960b2c483802f10d22c747068423109e396200bc017000d00c60108023000e00141dd81b509b500be014800500d630a40da86d3079e0be41e582cb061e05946d68937003210543c4824b17561e74595891509d2165a016c013116d00860038005000221b41dd842f0026231c032802d092a113c4c889350d0e165412f856507de136401086fe804f001c28983d68047004c09288b68027004c01180bf01720022011c0130e52001a009c01300122204035800500523f140d48f9f1cc63e3c71d82f5149226643bc867d048a25444a74013802622040358e631f1e38ec2648023005e1d843f188ab000a1254013402f800e139c4354023800a) (ReplayFast.packedGroup 4 0x1046a000c003800b0922002400f812b138200d400681b5120e2604011886b112a0bd4002801b0066277c0128cdd1cb200a43b7400b800e000c00488b7003e008c1c48b131d4a3e3c4358819152a3f140bb800a801b00544e4400780220002001c001002227ac27580590006127425c801704de003a001c00100b208d41a08011116e00344be801700ce09bc010802a8003000c0048001003e03d2001c009110201ac0018037116d000e4358009110201ac016826d002600640018031005e0cc44528311000e105400e8026805300a402e400d818a0032001cbbb001900060008002806f239c0064035818e0032002c0890009001e034800680672714002403186a60032017c9ed001900b649f800c803f007c006402793620032012c6750009008e369800480430124003401b848e001200cc0db0019005e3178004802b0db400340139102004c45b8001000a00a4003800d001201ac3698a2f0006075c136893f003e3e3c7318e3b06d62c2400d833703da108c1c788ab0cfa145402984cb025e04e2009c00700d209b445b8005001a00a4440800900d61b4c149833101ba2fa449f8f8f1cc638ec20a8ac103da1e6c48a8894801b22b4000c005000e0004008800d06c608d4009862f0546)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2480239 : (runProg 6 (evenMask 217) (s2480239,get4 s2480239 0) p2480239).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h22 h28 h29 h44 h46 h52 h58 h60 h64 h74 h93 h94 h120 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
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
  have u67 := (R (R Z3908 u29 29) u93 93)
  have u86 := (R (R (R Z4001 u22 22) u29 29) u93 93)
  have u33 := (R (R Z4051 u29 29) u93 93)
  have u97 := (R (R Z4052 u29 29) u93 93)
  have u39 := (R (R Z4054 u29 29) u93 93)
  have u103 := (R (R Z4055 u29 29) u93 93)
  have u56 := (R (R (R Z4061 u29 29) u93 93) u120 120)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480239 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3691,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u65 Z854 65),(R Z1734 u33 33),Z2594⟩,⟨⟨(R u7 Z335 7),(R (R Z4018 u29 29) u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,Z998,(R u101 Z1937 101),Z2821⟩,⟨⟨Z525,Z4167,Z525,Z525⟩,Z1213,Z2222,(R u121 Z3136 121)⟩,⟨(R u7 Z723 7),(R Z1445 u124 124),Z2414,Z3375⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3817,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u86 Z895 86),Z1765,Z2646⟩,⟨⟨(R u71 Z368 71),Z4044,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1022,Z2050,(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u121 Z1277 121),(R u37 Z2290 37),(R (R Z3207 u94 94) u122 122)⟩,⟨Z761,Z1571,Z2465,Z3443⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3945,(R Z164 u3 3),(R Z164 u3 3)⟩,Z921,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u101 Z2729 101)⟩,⟨⟨Z443,Z4072,Z443,Z443⟩,(R (R u86 Z1126 86) u94 94),(R u121 Z2102 121),(R u121 Z2939 121)⟩,⟨(R Z598 u74 74),(R (R (R Z1339 u74 74) u94 94) u122 122),Z2362,Z3247⟩,⟨Z780,Z1608,(R u57 Z2493 57),Z3505⟩⟩,⟨⟨⟨Z284,Z3975,Z284,Z284⟩,Z954,(R u37 Z1876 37),(R Z2778 u22 22)⟩,⟨⟨Z462,Z4138,Z462,Z462⟩,(R u71 Z1169 71),(R (R Z2168 u74 74) u122 122),(R u57 Z3014 57)⟩,⟨(R (R Z675 u46 46) u142 142),Z1390,Z2380,Z3318⟩,⟨Z802,Z1652,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3750,(R u65 Z21 65),(R u65 Z21 65)⟩,Z868,Z1750,(R (R Z2616 u52 52) u179 179)⟩,⟨⟨(R u7 Z341 7),Z4026,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1004,(R u101 Z1941 101),Z2847⟩,⟨Z535,Z1225,Z2254,(R Z3155 u93 93)⟩,⟨(R u71 Z736 71),Z1516,Z2424,Z3386⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3823,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u86 Z902 86),(R (R (R Z1791 u3 3) u33 33) u39 39),Z2689⟩,⟨⟨(R u1 Z389 1),(R (R Z4050 u29 29) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u86 Z1053 86),(R (R Z2060 u103 103) u120 120),(R u57 Z2922 57)⟩,⟨Z578,Z1294,(R u101 Z2307 101),Z3225⟩,⟨Z768,(R Z1579 u29 29),Z2472,Z3470⟩⟩,⟨⟨⟨Z182,Z3954,Z182,Z182⟩,Z928,Z1854,(R u101 Z2742 101)⟩,⟨⟨Z450,Z4078,Z450,Z450⟩,(R u7 Z1135 7),Z2117,(R u121 Z2943 121)⟩,⟨(R (R Z625 u5 5) u29 29),Z1358,Z2368,Z3260⟩,⟨Z787,(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2511 u33 33),Z3546⟩⟩,⟨⟨⟨Z291,Z3982,Z291,Z291⟩,(R Z966 u67 67),(R u101 Z1892 101),Z2796⟩,⟨⟨Z496,Z4142,Z496,Z496⟩,(R u71 Z1175 71),Z2188,(R u121 Z3038 121)⟩,⟨(R (R Z699 u74 74) u94 94),Z1421,Z2385,Z3322⟩,⟨Z809,(R Z1656 u94 94),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3641⟩⟩⟩,⟨⟨⟨⟨Z35,Z3756,Z35,Z35⟩,Z880,Z1754,Z2627⟩,⟨⟨(R Z360 u136 136),Z4032,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1012,(R u56 Z2025 56),(R (R Z2857 u103 103) u120 120)⟩,⟨(R Z544 u67 67),(R u57 Z1244 57),Z2262,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z745 71),(R (R Z1524 u22 22) u29 29),Z2435,Z3415⟩⟩,⟨⟨⟨Z156,Z3868,Z156,Z156⟩,Z906,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R Z2699 u120 120) u124 124)⟩,⟨⟨(R Z410 u137 137),(R (R Z4058 u29 29) u93 93),(R Z410 u137 137),(R Z410 u137 137)⟩,(R u86 Z1108 86),(R u57 Z2070 57),(R u57 Z2926 57)⟩,⟨Z582,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2317 101),(R (R Z3232 u64 64) u191 191)⟩,⟨Z772,Z1588,Z2482,Z3489⟩⟩,⟨⟨⟨Z186,Z3963,Z186,Z186⟩,(R Z940 u3 3),Z1861,Z2753⟩,⟨⟨Z454,Z4108,Z454,Z454⟩,(R u7 Z1146 7),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R (R Z646 u69 69) u93 93),(R (R Z1365 u28 28) u155 155),Z2372,Z3293⟩,⟨Z794,Z1637,(R u121 Z2525 121),Z3601⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3990,(R u7 Z305 7),(R u7 Z305 7)⟩,Z973,(R u37 Z1906 37),(R Z2800 u120 120)⟩,⟨⟨Z503,Z4148,Z503,Z503⟩,(R u56 Z1191 56),(R (R Z2195 u44 44) u171 171),Z3105⟩,⟨(R (R Z704 u74 74) u94 94),Z1426,Z2392,Z3327⟩,⟨(R u1 Z827 1),Z1723,Z2583,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3774,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z889 u22 22),Z1758,Z2642⟩,⟨⟨(R u71 Z364 71),Z4038,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1018,(R u56 Z2030 56),(R u56 Z2875 56)⟩,⟨Z548,(R u121 Z1265 121),(R Z2272 u124 124),Z3187⟩,⟨(R u71 Z751 71),Z1559,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3424⟩⟩,⟨⟨⟨Z160,Z3940,Z160,Z160⟩,Z910,Z1825,(R u37 Z2708 37)⟩,⟨⟨(R u65 Z430 65),(R (R Z4064 u29 29) u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u86 Z1121 86),(R Z2086 u33 33),(R u121 Z2935 121)⟩,⟨(R Z594 u74 74),Z1316,Z2356,(R (R Z3236 u64 64) u191 191)⟩,⟨Z776,(R Z1600 u93 93),Z2486,Z3496⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3971,(R Z190 u67 67),(R Z190 u67 67)⟩,Z947,Z1867,(R u56 Z2764 56)⟩,⟨⟨Z458,Z4132,Z458,Z458⟩,(R u71 Z1161 71),Z2154,(R u57 Z3010 57)⟩,⟨Z653,Z1381,Z2376,(R (R Z3311 u120 120) u124 124)⟩,⟨Z798,Z1642,Z2547,Z3608⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3994,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R (R Z994 u28 28) u52 52) u148 148),(R u101 Z1933 101),(R u56 Z2810 56)⟩,⟨⟨(R Z515 u3 3),Z4156,(R Z515 u3 3),(R Z515 u3 3)⟩,(R u56 Z1202 56),Z2218,(R u57 Z3116 57)⟩,⟨(R u7 Z714 7),Z1434,(R Z2404 u39 39),Z3353⟩,⟨(R u65 Z845 65),Z1727,Z2590,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3696,(R u1 Z6 1),(R u1 Z6 1)⟩,Z859,(R Z1735 u33 33),Z2606⟩,⟨⟨(R u7 Z337 7),Z4019,(R u7 Z337 7),(R u7 Z337 7)⟩,Z999,(R u101 Z1938 101),Z2824⟩,⟨Z526,(R u86 Z1219 86),Z2250,(R u121 Z3137 121)⟩,⟨(R u7 Z725 7),(R Z1446 u124 124),Z2415,Z3382⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3818,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u86 Z897 86),Z1773,Z2676⟩,⟨⟨(R u71 Z369 71),Z4045,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R (R Z1044 u5 5) u22 22) u29 29),Z2052,(R u57 Z2919 57)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z1282 u93 93),(R u37 Z2291 37),(R (R Z3209 u94 94) u122 122)⟩,⟨Z762,Z1572,Z2467,Z3445⟩⟩,⟨⟨⟨Z179,Z3948,Z179,Z179⟩,Z922,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u101 Z2732 101)⟩,⟨⟨Z444,Z4073,Z444,Z444⟩,(R (R u86 Z1127 86) u94 94),(R u121 Z2106 121),(R u121 Z2940 121)⟩,⟨Z599,(R (R (R Z1340 u74 74) u94 94) u122 122),Z2365,Z3253⟩,⟨Z781,Z1609,(R u57 Z2497 57),Z3519⟩⟩,⟨⟨⟨(R u86 Z287 86),Z3978,(R u86 Z287 86),(R u86 Z287 86)⟩,Z958,(R u37 Z1885 37),Z2784⟩,⟨⟨Z465,Z4139,Z465,Z465⟩,(R u71 Z1171 71),(R (R Z2169 u74 74) u122 122),(R u57 Z3015 57)⟩,⟨(R (R Z678 u46 46) u142 142),Z1391,Z2381,Z3319⟩,⟨Z803,(R Z1653 u94 94),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3752,(R u65 Z22 65),(R u65 Z22 65)⟩,Z873,Z1751,(R (R Z2618 u52 52) u179 179)⟩,⟨⟨(R u7 Z342 7),Z4027,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1005,Z2011,Z2850⟩,⟨Z538,(R Z1233 u120 120),Z2256,Z3158⟩,⟨(R u71 Z739 71),Z1519,Z2427,Z3388⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3824,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u86 Z903 86),Z1799,(R (R Z2694 u120 120) u124 124)⟩,⟨⟨(R u1 Z392 1),(R (R Z4053 u29 29) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u86 Z1056 86),(R (R Z2061 u103 103) u120 120),(R u57 Z2923 57)⟩,⟨Z579,Z1296,(R u101 Z2310 101),Z3226⟩,⟨Z769,Z1584,Z2473,Z3471⟩⟩,⟨⟨⟨Z183,Z3958,Z183,Z183⟩,Z932,Z1855,(R u101 Z2745 101)⟩,⟨⟨Z451,Z4105,Z451,Z451⟩,(R u7 Z1137 7),Z2126,(R u121 Z2944 121)⟩,⟨Z626,(R (R Z1362 u28 28) u155 155),Z2369,Z3261⟩,⟨Z788,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u121 Z2516 121),Z3551⟩⟩,⟨⟨⟨(R u86 Z293 86),(R (R Z3983 u29 29) u93 93),(R u86 Z293 86),(R u86 Z293 86)⟩,(R Z969 u67 67),(R u101 Z1901 101),(R u86 Z2797 86)⟩,⟨⟨Z497,Z4145,Z497,Z497⟩,Z1182,(R (R Z2191 u44 44) u171 171),(R u121 Z3039 121)⟩,⟨(R (R Z701 u74 74) u94 94),Z1422,Z2386,Z3323⟩,⟨Z811,Z1657,Z2573,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3757,(R u1 Z37 1),(R u1 Z37 1)⟩,Z884,Z1755,Z2630⟩,⟨⟨(R u71 Z361 71),Z4033,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1014,(R u56 Z2027 56),(R u56 Z2862 56)⟩,⟨(R Z545 u67 67),(R u57 Z1245 57),Z2264,(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z746 71),(R (R Z1525 u22 22) u29 29),Z2444,Z3417⟩⟩,⟨⟨⟨Z157,Z3869,Z157,Z157⟩,(R u86 Z907 86),Z1818,Z2700⟩,⟨⟨(R u65 Z424 65),(R (R Z4059 u29 29) u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u86 Z1112 86),(R u57 Z2074 57),(R u57 Z2927 57)⟩,⟨Z591,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2320 101),(R (R Z3233 u64 64) u191 191)⟩,⟨Z773,Z1589,Z2483,Z3491⟩⟩,⟨⟨⟨Z187,(R (R Z3964 u29 29) u93 93),Z187,Z187⟩,(R Z943 u3 3),Z1863,(R u56 Z2754 56)⟩,⟨⟨Z455,Z4109,Z455,Z455⟩,(R u7 Z1148 7),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R (R Z649 u69 69) u93 93),(R (R Z1366 u28 28) u155 155),Z2373,Z3294⟩,⟨Z795,Z1638,(R u121 Z2529 121),Z3602⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3991,(R u7 Z314 7),(R u7 Z314 7)⟩,Z976,(R u37 Z1908 37),Z2806⟩,⟨⟨Z509,Z4151,Z509,Z509⟩,Z1199,Z2198,(R u57 Z3106 57)⟩,⟨Z705,Z1428,Z2394,Z3328⟩,⟨(R Z833 u145 145),Z1724,Z2586,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3810,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u86 Z891 86),(R Z1759 u97 97),Z2643⟩,⟨⟨(R u71 Z365 71),Z4041,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1019,(R u56 Z2031 56),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184)⟩,⟨Z557,(R u121 Z1270 121),(R Z2274 u124 124),Z3198⟩,⟨Z754,Z1560,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3425⟩⟩,⟨⟨⟨Z161,Z3942,Z161,Z161⟩,Z917,Z1831,(R u37 Z2712 37)⟩,⟨⟨(R u65 Z431 65),Z4067,(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R u86 Z1123 86) u94 94),(R u121 Z2093 121),(R u121 Z2936 121)⟩,⟨(R Z595 u74 74),(R (R Z1336 u94 94) u122 122),Z2358,Z3240⟩,⟨Z777,(R Z1603 u93 93),Z2487,Z3498⟩⟩,⟨⟨⟨Z247,Z3972,Z247,Z247⟩,Z948,Z1868,(R u56 Z2765 56)⟩,⟨⟨Z459,Z4133,Z459,Z459⟩,(R u71 Z1163 71),(R Z2164 u122 122),(R u57 Z3011 57)⟩,⟨Z658,Z1384,Z2377,(R (R Z3315 u120 120) u124 124)⟩,⟨Z799,Z1649,Z2548,Z3609⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3997,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R (R Z995 u28 28) u52 52) u148 148),(R u101 Z1934 101),(R u56 Z2811 56)⟩,⟨⟨(R Z519 u3 3),Z4157,(R Z519 u3 3),(R Z519 u3 3)⟩,(R Z1203 u22 22),Z2219,(R u57 Z3117 57)⟩,⟨(R u7 Z716 7),Z1437,(R Z2406 u39 39),Z3355⟩,⟨(R u65 Z847 65),Z1728,(R Z2591 u122 122),Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3701,(R u1 Z15 1),(R u1 Z15 1)⟩,Z864,(R Z1737 u33 33),Z2613⟩,⟨⟨(R u7 Z339 7),Z4022,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1001,(R u101 Z1939 101),(R Z2832 u39 39)⟩,⟨Z529,(R u86 Z1220 86),Z2251,(R u121 Z3142 121)⟩,⟨(R Z728 u143 143),Z1512,Z2418,Z3384⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3820,(R u65 Z67 65),(R u65 Z67 65)⟩,Z899,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2677⟩,⟨⟨Z386,Z4048,Z386,Z386⟩,(R (R (R Z1047 u5 5) u22 22) u29 29),Z2055,(R u57 Z2920 57)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1288,(R (R Z2299 u46 46) u173 173),(R (R Z3210 u94 94) u122 122)⟩,⟨Z764,(R Z1574 u29 29),Z2468,Z3446⟩⟩,⟨⟨⟨Z180,Z3951,Z180,Z180⟩,Z924,Z1848,(R u101 Z2736 101)⟩,⟨⟨Z446,Z4074,Z446,Z446⟩,(R (R u86 Z1128 86) u94 94),(R u121 Z2109 121),(R u121 Z2941 121)⟩,⟨(R (R Z620 u5 5) u29 29),Z1341,Z2366,Z3258⟩,⟨Z782,Z1614,(R u57 Z2499 57),Z3524⟩⟩,⟨⟨⟨Z288,Z3979,Z288,Z288⟩,Z961,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u86 Z2786 86)⟩,⟨⟨Z493,Z4140,Z493,Z493⟩,(R u71 Z1172 71),Z2170,(R u121 Z3036 121)⟩,⟨Z687,Z1392,Z2382,Z3320⟩,⟨Z804,(R Z1654 u94 94),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3753,(R u65 Z31 65),(R u65 Z31 65)⟩,Z878,Z1752,(R (R Z2619 u52 52) u179 179)⟩,⟨⟨(R u7 Z343 7),Z4028,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1008,Z2022,(R (R Z2855 u103 103) u120 120)⟩,⟨(R Z540 u67 67),Z1235,Z2258,Z3167⟩,⟨(R u71 Z740 71),(R (R Z1521 u22 22) u29 29),(R Z2432 u103 103),Z3390⟩⟩,⟨⟨⟨Z141,Z3854,Z141,Z141⟩,Z904,(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R Z2695 u120 120) u124 124)⟩,⟨⟨(R u1 Z401 1),(R (R Z4056 u29 29) u93 93),(R u1 Z401 1),(R u1 Z401 1)⟩,Z1062,Z2064,(R u57 Z2924 57)⟩,⟨Z580,Z1305,(R u101 Z2311 101),Z3227⟩,⟨Z770,Z1585,Z2475,Z3475⟩⟩,⟨⟨⟨Z184,Z3960,Z184,Z184⟩,Z935,Z1857,(R u101 Z2746 101)⟩,⟨⟨Z452,Z4106,Z452,Z452⟩,(R u7 Z1139 7),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),(R (R u121 Z2945 121) u122 122)⟩,⟨Z629,(R (R Z1363 u28 28) u155 155),Z2370,Z3262⟩,⟨Z790,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 Z2519 121),Z3598⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3984,(R Z295 u69 69),(R Z295 u69 69)⟩,Z970,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u86 Z2798 86)⟩,⟨⟨Z499,Z4146,Z499,Z499⟩,Z1187,(R (R Z2193 u44 44) u171 171),(R u121 Z3040 121)⟩,⟨(R Z702 u94 94),Z1423,Z2388,Z3324⟩,⟨(R u1 Z814 1),(R Z1658 u94 94),Z2579,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3769,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z885 u22 22),Z1756,Z2639⟩,⟨⟨(R u71 Z362 71),(R (R Z4034 u29 29) u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1015,(R u56 Z2028 56),(R u56 Z2863 56)⟩,⟨Z546,(R u57 Z1250 57),Z2267,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z748 71),Z1553,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3420⟩⟩,⟨⟨⟨Z158,Z3870,Z158,Z158⟩,(R u86 Z908 86),Z1819,(R u37 Z2703 37)⟩,⟨⟨(R u65 Z427 65),(R (R Z4060 u29 29) u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u86 Z1114 86),(R u57 Z2076 57),(R u57 Z2928 57)⟩,⟨Z592,(R (R Z1313 u58 58) u154 154),(R u101 Z2322 101),(R (R Z3234 u64 64) u191 191)⟩,⟨Z774,Z1597,Z2484,Z3493⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3965,(R Z188 u67 67),(R Z188 u67 67)⟩,Z944,Z1865,(R u56 Z2755 56)⟩,⟨⟨Z456,Z4112,Z456,Z456⟩,(R u7 Z1149 7),Z2145,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R (R Z651 u69 69) u93 93),Z1372,Z2374,Z3300⟩,⟨Z796,Z1639,(R u121 Z2532 121),Z3603⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3992,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z982,(R u37 Z1911 37),(R u56 Z2807 56)⟩,⟨⟨Z512,Z4152,Z512,Z512⟩,(R u56 Z1200 56),Z2201,(R u57 Z3110 57)⟩,⟨(R u7 Z710 7),Z1431,Z2398,Z3351⟩,⟨(R u65 Z840 65),Z1725,(R Z2588 u122 122),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3811,(R u1 Z45 1),(R u1 Z45 1)⟩,Z892,(R Z1760 u97 97),Z2644⟩,⟨⟨(R u71 Z366 71),Z4042,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1020,(R Z2033 u39 39),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184)⟩,⟨(R (R Z567 u28 28) u140 140),(R u121 Z1271 121),(R Z2275 u124 124),(R Z3205 u122 122)⟩,⟨Z758,Z1562,Z2463,Z3427⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3943,(R Z162 u3 3),(R Z162 u3 3)⟩,Z918,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u37 Z2714 37)⟩,⟨⟨(R Z436 u74 74),Z4070,(R Z436 u74 74),(R Z436 u74 74)⟩,(R (R u86 Z1124 86) u94 94),(R u121 Z2096 121),(R u121 Z2937 121)⟩,⟨(R Z596 u74 74),(R (R (R Z1337 u74 74) u94 94) u122 122),Z2359,Z3245⟩,⟨Z778,(R Z1605 u93 93),Z2488,Z3500⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z3973,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,Z950,Z1869,(R u56 Z2767 56)⟩,⟨⟨Z460,Z4134,Z460,Z460⟩,(R u71 Z1165 71),(R (R Z2166 u74 74) u122 122),(R u57 Z3012 57)⟩,⟨Z664,Z1388,Z2378,(R (R Z3316 u120 120) u124 124)⟩,⟨Z800,Z1650,Z2551,Z3610⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3998,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R (R (R Z996 u28 28) u52 52) u148 148),(R u101 Z1935 101),(R u56 Z2813 56)⟩,⟨⟨Z522,Z4160,Z522,Z522⟩,(R u86 Z1209 86),Z2220,(R Z3129 u29 29)⟩,⟨(R u7 Z720 7),(R Z1442 u124 124),(R Z2408 u39 39),Z3357⟩,⟨(R u65 Z849 65),Z1729,(R Z2592 u122 122),Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3703,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z866,Z1749,(R (R Z2615 u52 52) u179 179)⟩,⟨⟨(R u7 Z340 7),Z4025,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1002,(R u101 Z1940 101),Z2843⟩,⟨Z531,(R u86 Z1222 86),Z2253,(R u121 Z3143 121)⟩,⟨(R u71 Z733 71),Z1513,Z2420,Z3385⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3821,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u86 Z901 86),(R (R (R Z1788 u3 3) u33 33) u39 39),Z2683⟩,⟨⟨Z387,Z4049,Z387,Z387⟩,(R u86 Z1050 86),(R (R Z2058 u103 103) u120 120),(R u57 Z2921 57)⟩,⟨Z577,Z1293,(R u101 Z2304 101),Z3211⟩,⟨Z765,(R Z1577 u29 29),Z2471,Z3469⟩⟩,⟨⟨⟨Z181,Z3952,Z181,Z181⟩,Z926,Z1851,(R u101 Z2738 101)⟩,⟨⟨Z447,Z4077,Z447,Z447⟩,Z1129,(R Z2112 u97 97),(R u121 Z2942 121)⟩,⟨(R (R Z623 u5 5) u29 29),Z1355,Z2367,Z3259⟩,⟨Z785,Z1620,(R u57 Z2503 57),Z3545⟩⟩,⟨⟨⟨(R u86 Z290 86),Z3981,(R u86 Z290 86),(R u86 Z290 86)⟩,(R Z964 u67 67),(R u101 Z1891 101),(R u86 Z2788 86)⟩,⟨⟨Z494,Z4141,Z494,Z494⟩,(R u71 Z1174 71),Z2185,(R u121 Z3037 121)⟩,⟨Z693,Z1393,Z2383,Z3321⟩,⟨Z808,(R Z1655 u94 94),(R (R Z2566 u58 58) u178 178),Z3635⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3754,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z879,Z1753,Z2626⟩,⟨⟨(R u7 Z344 7),Z4029,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1010,(R u56 Z2023 56),(R (R Z2856 u103 103) u120 120)⟩,⟨(R Z541 u67 67),(R u57 Z1239 57),Z2260,(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z742 71),(R (R Z1522 u22 22) u29 29),(R Z2434 u103 103),Z3412⟩⟩,⟨⟨⟨Z155,Z3866,Z155,Z155⟩,Z905,(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R Z2698 u120 120) u124 124)⟩,⟨⟨(R u1 Z402 1),(R (R Z4057 u29 29) u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,(R (R Z1075 u69 69) u93 93),(R u57 Z2067 57),(R u57 Z2925 57)⟩,⟨Z581,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2313 101),Z3231⟩,⟨Z771,Z1586,Z2480,Z3488⟩⟩,⟨⟨⟨Z185,Z3962,Z185,Z185⟩,(R Z938 u3 3),Z1860,Z2748⟩,⟨⟨Z453,Z4107,Z453,Z453⟩,(R u7 Z1143 7),(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z2999⟩,⟨Z632,(R (R Z1364 u28 28) u155 155),Z2371,Z3263⟩,⟨Z791,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u121 Z2523 121),Z3599⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3987,(R u7 Z304 7),(R u7 Z304 7)⟩,Z971,Z1905,(R u86 Z2799 86)⟩,⟨⟨Z500,Z4147,Z500,Z500⟩,(R u56 Z1189 56),(R (R Z2194 u44 44) u171 171),(R u121 Z3041 121)⟩,⟨(R (R Z703 u74 74) u94 94),Z1425,Z2389,Z3325⟩,⟨(R u1 Z821 1),Z1712,Z2580,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3773,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z887 u22 22),Z1757,Z2641⟩,⟨⟨(R u71 Z363 71),Z4035,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1017,Z2029,(R u56 Z2869 56)⟩,⟨Z547,(R u57 Z1251 57),(R Z2270 u124 124),Z3186⟩,⟨(R u71 Z749 71),Z1558,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3422⟩⟩,⟨⟨⟨Z159,Z3939,Z159,Z159⟩,(R u86 Z909 86),Z1822,(R u37 Z2706 37)⟩,⟨⟨(R u65 Z428 65),(R (R Z4063 u29 29) u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u86 Z1118 86),(R u57 Z2080 57),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R Z593 u74 74),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2325,(R (R Z3235 u64 64) u191 191)⟩,⟨Z775,Z1598,Z2485,Z3495⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3968,(R Z189 u67 67),(R Z189 u67 67)⟩,Z945,Z1866,Z2758⟩,⟨⟨Z457,Z4113,Z457,Z457⟩,(R u71 Z1158 71),Z2148,(R u60 (R u57 Z3003 57) 60)⟩,⟨Z652,Z1379,Z2375,Z3306⟩,⟨Z797,Z1641,Z2541,Z3604⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3993,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R (R Z992 u28 28) u52 52) u148 148),(R u101 Z1932 101),(R u56 Z2808 56)⟩,⟨⟨(R Z514 u3 3),Z4153,(R Z514 u3 3),(R Z514 u3 3)⟩,(R u56 Z1201 56),Z2217,(R u57 Z3111 57)⟩,⟨(R u7 Z713 7),Z1432,Z2401,Z3352⟩,⟨(R u65 Z843 65),Z1726,(R Z2589 u122 122),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3816,(R u65 Z62 65),(R u65 Z62 65)⟩,Z894,(R Z1761 u97 97),Z2645⟩,⟨⟨(R u71 Z367 71),Z4043,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1021,Z2048,(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u121 Z1276 121),Z2276,(R (R Z3206 u94 94) u122 122)⟩,⟨Z759,Z1563,Z2464,Z3430⟩⟩,⟨⟨⟨(R Z163 u3 3),(R (R Z3944 u29 29) u93 93),(R Z163 u3 3),(R Z163 u3 3)⟩,Z919,(R (R (R Z1842 u44 44) u52 52) u164 164),(R Z2722 u181 181)⟩,⟨⟨Z441,Z4071,Z441,Z441⟩,(R u86 Z1125 86),(R u121 Z2100 121),(R u121 Z2938 121)⟩,⟨Z597,(R (R Z1338 u74 74) u122 122),Z2361,Z3246⟩,⟨Z779,Z1606,(R u57 Z2490 57),Z3501⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u22 22),Z3974,(R (R Z272 u5 5) u22 22),(R (R Z272 u5 5) u22 22)⟩,Z952,Z1870,Z2770⟩,⟨⟨Z461,Z4135,Z461,Z461⟩,(R u71 Z1167 71),(R (R Z2167 u74 74) u122 122),(R u57 Z3013 57)⟩,⟨(R (R Z674 u46 46) u142 142),Z1389,Z2379,Z3317⟩,⟨Z801,Z1651,Z2560,Z3611⟩⟩,⟨⟨⟨Z334,Z4017,Z334,Z334⟩,Z997,(R u101 Z1936 101),(R u56 Z2815 56)⟩,⟨⟨Z523,Z4161,Z523,Z523⟩,(R u86 Z1210 86),Z2221,(R u121 Z3132 121)⟩,⟨(R u7 Z722 7),(R Z1444 u124 124),Z2411,Z3359⟩,⟨(R u65 Z853 65),Z1732,(R Z2593 u122 122),Z3690⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2480239 ok2480239)
