import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s2455598 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 125358553464916) (lf 155653) (lf 155653)) (lf 12819243183) (lf 15101272277) (lf 8389615707)) (node (lf 1812127763) (lf 12953526441) (lf 17114587355) (lf 3195179)) (node (lf 6375596059) (lf 35738289045536) (lf 1071984270166999206) (lf 16912539772)) (node (lf 15302230178) (lf 14832771277) (lf 140203907735783) (lf 105565330604086))) (node (node (node (lf 188423) (lf 139653412798566) (lf 188423) (lf 188423)) (lf 132503030849709) (lf 16846151899) (lf 2072701)) (node (lf 30238247673875) (lf 16980074669) (lf 123710025113761) (lf 3227987)) (node (lf 35736342749209) (lf 1613893) (lf 132506789388457) (lf 126454038577176)) (node (lf 8486285992611741450374) (lf 6510223377) (lf 1085498367919390896) (lf 13893058618))) (node (node (lf 92368641532038) (lf 3691405331) (lf 51132995575837) (lf 140204578824383)) (node (lf 396334361072549896) (lf 69823350956079) (lf 15369789603) (lf 3342703)) (node (lf 123705863954589) (lf 5436399625) (lf 1941613) (lf 126454307012636)) (node (lf 15637881001) (lf 48933972369477) (lf 2007251) (lf 16107700288))) (node (node (lf 1695903) (lf 531458844581478422) (lf 139103053717709) (lf 3244301)) (node (lf 120407060603027) (lf 140200686117047) (lf 1892455) (lf 12483354682)) (node (lf 2886000675) (lf 1925325) (lf 132507057823917) (lf 16107503656)) (node (lf 59376849494058) (lf 14564253847) (lf 8523800631) (lf 17047249022)))) (node (node (node (node (lf 9518817198302440767492) (lf 139652204838996) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040452263) (lf 1794139) (lf 8523833403)) (node (lf 1466515) (lf 1531963) (lf 53332690051153) (lf 3309873)) (node (lf 12819112095) (lf 106115691389105) (lf 1908841) (lf 92369177608216)) (node (lf 56627600613411) (lf 15906611405) (lf 140203773485231) (lf 13893025846))) (node (node (lf 1237127) (lf 132504104607917) (lf 53332555817045) (lf 68727664902236)) (node (lf 100615582834835) (lf 16980123805) (lf 1013431976714698912) (lf 3211615)) (node (lf 35736342732825) (lf 6778560517) (lf 1925227) (lf 92369446043676)) (node (lf 57727112241161) (lf 132506252353681) (lf 974947) (lf 126456320278586))) (node (node (lf 9887797112474236461060) (lf 12282388627) (lf 105181121531399715726917660) (lf 140204511576254)) (node (lf 119307817394327) (lf 69823216705591) (lf 8634112179769926238370) (lf 3219847)) (node (lf 106113677893785) (lf 468422745127436356) (lf 68726792429645) (lf 94569274638376)) (node (lf 32438613270563) (lf 48384216547396) (lf 2056371) (lf 14228676692))) (node (node (lf 1140957193) (lf 855785096552530086) (lf 8265136760400524181660) (lf 3244303)) (node (lf 51129505521677) (lf 140200551866543) (lf 4353927054535982596166) (lf 1695879)) (node (lf 1466531) (lf 1925315) (lf 139104127590605) (lf 102266124582956)) (node (lf 1941677) (lf 122060287819926) (lf 16443580601) (lf 15034081376)))) (node (node (node (node (lf 1597587) (lf 138553498501216) (lf 1597587) (lf 1597587)) (lf 35737416622125) (lf 6376087579) (lf 16980599019)) (node (lf 14295441555) (lf 549473243359494170) (lf 436900847076180048) (lf 3342663)) (node (lf 12819095703) (lf 565315) (lf 7047258153) (lf 105563317338136)) (node (lf 56628540137507) (lf 778319) (lf 132507192107241) (lf 126456051843126))) (node (node (lf 22541666164741) (lf 132504104607889) (lf 51133398294557) (lf 16980484317)) (node (lf 12282159251) (lf 1564735) (lf 6913040483) (lf 3342687)) (node (lf 53330676293661) (lf 125908377247941) (lf 7449960547) (lf 105563585773596)) (node (lf 57177356419080) (lf 6107603027) (lf 1007699) (lf 12885450816))) (node (node (lf 9961593105864873607174) (lf 1499191) (lf 121510733455517) (lf 3195139)) (node (lf 1269787) (lf 69823216672799) (lf 486445941139456068) (lf 10470088732)) (node (lf 123708011454621) (lf 468422745127436296) (lf 13429720636300764741676) (lf 11274838056)) (node (lf 129204227498147) (lf 121510330785989) (lf 1126034062429536434) (lf 15302418532))) (node (node (lf 3288604689) (lf 855784546461073558) (lf 69825498701855) (lf 3211543)) (node (lf 1319069) (lf 7084410014100092207262) (lf 4353927053985891008550) (lf 15033491552)) (node (lf 15235113123) (lf 6241787981) (lf 9298226494919463764140) (lf 116559775957036)) (node (lf 7449485359) (lf 53332287332377) (lf 16376463544) (lf 15436734566)))) (node (node (node (node (lf 4630585349) (lf 138553766936676) (lf 4630585349) (lf 4630585349)) (lf 35737416605713) (lf 14967087323) (lf 17114816731)) (node (lf 14228324498) (lf 12953542829) (lf 436900846807679008) (lf 3260747)) (node (lf 1318945) (lf 1614019) (lf 16175145191) (lf 13892780056)) (node (lf 127005338443943) (lf 1827023) (lf 132507057856721) (lf 105565599039546))) (node (node (lf 1677860873) (lf 417827) (lf 53332555767837) (lf 572024230805094462)) (node (lf 18143619768329) (lf 69823350956091) (lf 6913024035) (lf 3211631)) (node (lf 53330676293649) (lf 1630279) (lf 16040943843) (lf 13892812828)) (node (lf 11342766217) (lf 14698586323) (lf 679987) (lf 116561118134336))) (node (node (lf 1695889) (lf 279253416822489110) (lf 123709890928797) (lf 3326211)) (node (lf 50031738724379) (lf 106115691405471) (lf 59380608049220) (lf 11543830572)) (node (lf 123708011454609) (lf 12175328519692063703106) (lf 139104127639781) (lf 116559507521576)) (node (lf 26941055131661) (lf 9003002018649834406084) (lf 16980549861) (lf 1966275))) (node (node (lf 11879587985) (lf 101717107875993) (lf 140202833862875) (lf 3277083)) (node (lf 4228128799) (lf 35738356162593) (lf 131407277777063) (lf 15436144742)) (node (lf 15369347241) (lf 5167947789) (lf 13503516619794991923246) (lf 16107536428)) (node (lf 4228243495) (lf 1777877) (lf 134155989614776) (lf 16913129596))))) (node (node (node (node (node (lf 286725) (lf 126458065109076) (lf 286725) (lf 286725)) (lf 16040468655) (lf 123709622493337) (lf 8389615675)) (node (lf 5570256915) (lf 12953526425) (lf 17114587295) (lf 3244331)) (node (lf 4228112407) (lf 4362469408) (lf 1044962122311188646) (lf 17046683655)) (node (lf 15302230184) (lf 15906513101) (lf 132507192058031) (lf 12214362166))) (node (node (node (lf 319495) (lf 16913399932) (lf 319495) (lf 319495)) (lf 132503030849705) (lf 14967070875) (lf 68727664902236)) (node (lf 30238650343447) (lf 16980074653) (lf 123709890961617) (lf 3244381)) (node (lf 53328528793625) (lf 6778626117) (lf 15638241449) (lf 16107372568)) (node (lf 8486322024707295297670) (lf 12396644407632502292496) (lf 1085498367650955440) (lf 116560715481146))) (node (node (lf 24740957921293) (lf 3959840803) (lf 68725718556701) (lf 140203773386943)) (node (lf 48380659310600) (lf 69823350956063) (lf 15772475619) (lf 3228023)) (node (lf 106113677910169) (lf 7047012361) (lf 68726792478821) (lf 16107405340)) (node (lf 128104984289417) (lf 51132995625029) (lf 2007219) (lf 138551351017536))) (node (node (lf 1695919) (lf 101717107957911) (lf 121510330736797) (lf 3326221)) (node (lf 981871590655615122) (lf 140200686117039) (lf 57731273252903) (lf 12885426183)) (node (lf 6644097059) (lf 1794255) (lf 139104396091597) (lf 138549740404776)) (node (lf 59376648142860) (lf 122060287918278) (lf 7986798647) (lf 14227767375)))) (node (node (node (node (lf 1204359) (lf 125359358771296) (lf 1204359) (lf 1204359)) (lf 16040583343) (lf 6376104027) (lf 8255266875)) (node (lf 1728659) (lf 34638576050203) (lf 53332690051105) (lf 3244351)) (node (lf 14966595743) (lf 12953526449) (lf 7047274597) (lf 94568200896536)) (node (lf 30239724216359) (lf 8707854109071898083468) (lf 140203773452463) (lf 116560447045686))) (node (node (lf 1368199) (lf 132503030833297) (lf 68725987057755) (lf 8389492828)) (node (lf 10268893331) (lf 16979959965) (lf 1013431976446263456) (lf 3244383)) (node (lf 53328528777241) (lf 55531042086981) (lf 7449976939) (lf 94568469331996)) (node (lf 57727649128457) (lf 1008921229322190992) (lf 974931) (lf 16107651130))) (node (node (lf 9887797121270329483268) (lf 12550824099) (lf 123709890978005) (lf 140203706269886)) (node (lf 12416458905) (lf 69823216705583) (lf 1876069) (lf 10200743943)) (node (lf 123705863938201) (lf 396360752371892232) (lf 68726792429613) (lf 100066832859176)) (node (lf 58827831877675) (lf 50583239802948) (lf 1859795) (lf 15033172035))) (node (node (lf 3288473613) (lf 855785096552530070) (lf 9298154428528259072156) (lf 3260687)) (node (lf 17594132414476) (lf 140200551866527) (lf 4353927054535982596134) (lf 14227767303)) (node (lf 1859747) (lf 1925339) (lf 139104127590573) (lf 105564659515436)) (node (lf 1433647) (lf 122059885166742) (lf 16443449529) (lf 15301640271)))) (node (node (node (node (lf 1597603) (lf 139653010145376) (lf 1597603) (lf 1597603)) (lf 35737416622121) (lf 6107586587) (lf 16980599003)) (node (lf 14295474323) (lf 549471593488007194) (lf 3579091739248066953248) (lf 3162443)) (node (lf 14966579351) (lf 581699) (lf 132506789404901) (lf 10201096216)) (node (lf 56628540203047) (lf 909391) (lf 132507192107217) (lf 16107618358))) (node (node (lf 1677795333) (lf 7084346957107568115856) (lf 68725718605853) (lf 1139548161054703836)) (node (lf 12282224791) (lf 35738356244535) (lf 7181475939) (lf 3195235)) (node (lf 35736342700049) (lf 116561924366530) (lf 7449960491) (lf 10469531676)) (node (lf 57177826205704) (lf 5704933395) (lf 1007667) (lf 13087801408))) (node (node (lf 1187975) (lf 34638307581975) (lf 139103053766813) (lf 3227907)) (node (lf 32437673631771) (lf 96114251522628260181950494) (lf 59380608049250) (lf 11274616839)) (node (lf 106113677861009) (lf 468422745127419912) (lf 132507057873125) (lf 13087604776)) (node (lf 129205167038635) (lf 121510599237829) (lf 2072821) (lf 15435874371))) (node (node (lf 10805715081) (lf 106115288719529) (lf 12913153249393756454942) (lf 3227927)) (node (lf 1810589) (lf 9371810785588751483038) (lf 131407277777123) (lf 15301640199)) (node (lf 11611218083) (lf 7315529805) (lf 1957999) (lf 123156845821996)) (node (lf 3154468903) (lf 5973385241) (lf 16376332472) (lf 1966159)))) (node (node (node (node (lf 4630618117) (lf 139653278580836) (lf 4630618117) (lf 4630618117)) (lf 35737416572945) (lf 14832853203) (lf 17114816699)) (node (lf 14228357266) (lf 12953542813) (lf 436899747296051232) (lf 3293515)) (node (lf 18144022470681) (lf 1630403) (lf 132506789404841) (lf 116558433779736)) (node (lf 127005875314855) (lf 1958095) (lf 132506789224625) (lf 12482797626))) (node (node (lf 2751602697) (lf 417811) (lf 68725987057741) (lf 572024230804963390)) (node (lf 17593863946248) (lf 35738356211759) (lf 106993846205060452603936802) (lf 3260783)) (node (lf 87046200935750735069642768) (lf 12027736546106338197510) (lf 16846282987) (lf 116558702215196)) (node (lf 15637749927) (lf 1794259) (lf 549504032302579762) (lf 123158187999296))) (node (node (lf 1302663) (lf 531458844581576742) (lf 139103322218701) (lf 3350935)) (node (lf 10404368998033204142098) (lf 140200686117051) (lf 128108474425541) (lf 12214255623)) (node (lf 7084274890716363292816) (lf 1695949) (lf 139104127639725) (lf 123156577386536)) (node (lf 59926672416811) (lf 14564352199) (lf 16980549845) (lf 16912449603))) (node (node (lf 14027071633) (lf 12416639145) (lf 17114603743) (lf 3326235)) (node (lf 6375612447) (lf 35738289045536) (lf 128108608413863) (lf 1966087)) (node (lf 11544101026) (lf 7315628109) (lf 13503584176538449985582) (lf 138550008840236)) (node (lf 7449468967) (lf 1843417) (lf 2056315) (lf 17046683727))))) (node (node (node (node (node (lf 548869) (lf 16107864148) (lf 548869) (lf 548869)) (lf 11745452199) (lf 14564368537) (lf 8523833451)) (node (lf 369322658980085779) (lf 12416524441) (lf 9371954918371161129118) (lf 3309867)) (node (lf 6375596055) (lf 12953575609) (lf 1071984270166769830) (lf 17046757502)) (node (lf 1368103) (lf 14832738501) (lf 140203907735727) (lf 13087719478))) (node (node (node (lf 581639) (lf 17047617662) (lf 581639) (lf 581639)) (lf 132504104607919) (lf 9224371956933029675162) (lf 8389607532)) (node (lf 10256524826167014998022) (lf 12953428125) (lf 1013431976714764496) (lf 3277149)) (node (lf 53330676293663) (lf 6778691653) (lf 16175145129) (lf 138548666662936)) (node (lf 1384489) (lf 132506252353741) (lf 1085497268139327664) (lf 123157785346106))) (node (node (lf 24740957888517) (lf 12550856883) (lf 68725718491165) (lf 140204511707358)) (node (lf 12416393367) (lf 34638576148527) (lf 15504007331) (lf 3252619)) (node (lf 123705863954585) (lf 5436383241) (lf 59930565189677) (lf 138548935098396)) (node (lf 8560118009301034123400) (lf 414379549934633028) (lf 2056419) (lf 139650862661696))) (node (node (lf 927837191354318982) (lf 105015777091751) (lf 139103053717661) (lf 3162383)) (node (lf 1286173) (lf 140200686117023) (lf 61029808365607) (lf 12886007872)) (node (lf 441380254091886627) (lf 1925327) (lf 139104396091565) (lf 139649252048936)) (node (lf 59376849494028) (lf 122060287918230) (lf 1684415537855905846) (lf 14228774996)))) (node (node (node (node (lf 1335431) (lf 126458870415456) (lf 1335431) (lf 1335431)) (lf 1450033) (lf 6241869907) (lf 8255135803)) (node (lf 12013756563) (lf 279255615845777434) (lf 53332689952801) (lf 3277119)) (node (lf 10671579287) (lf 12953526433) (lf 57731273498665) (lf 100065759117336)) (node (lf 56628003282983) (lf 663631) (lf 8855513644349823500462) (lf 123157516910646))) (node (node (lf 1630343) (lf 132504104607913) (lf 53332555816989) (lf 16980599021)) (node (lf 100615985504407) (lf 105565599924380) (lf 1013430876934635680) (lf 3277151)) (node (lf 35736342732817) (lf 46734412128261) (lf 7315742819) (lf 100066027552796)) (node (lf 26391030841352) (lf 1080978823360118928) (lf 974899) (lf 138550948364346))) (node (node (lf 9887797121271134814221) (lf 12550824083) (lf 139103322218715) (lf 1148555359906676926)) (node (lf 14564139161) (lf 69823216705567) (lf 59930162520133) (lf 10201653272)) (node (lf 106113677893777) (lf 468418346409820168) (lf 59930162339885) (lf 102265856147496)) (node (lf 10994736874783114616866) (lf 50583441154116) (lf 1859763) (lf 15033983072))) (node (node (lf 3288473609) (lf 828762948696850582) (lf 1826911) (lf 3293455)) (node (lf 50579682598938) (lf 140200551833775) (lf 4353900032388126785574) (lf 14228185172)) (node (lf 11476983971) (lf 1053962173398220994) (lf 139104127393965) (lf 13087637548)) (node (lf 3288719399) (lf 1777753) (lf 15638143161) (lf 15302516836)))) (node (node (node (node (lf 106663500726406) (lf 126459138850916) (lf 106663500726406) (lf 106663500726406)) (lf 35737416605737) (lf 8255135771) (lf 16980598971)) (node (lf 14295474329) (lf 12819325083) (lf 436900847076180000) (lf 3195211)) (node (lf 14966841503) (lf 680003) (lf 15638257893) (lf 13087473688)) (node (lf 88859811120685952352403462) (lf 1712335) (lf 132507192074449) (lf 138550679928886))) (node (node (lf 2751537157) (lf 450611) (lf 53332555767885) (lf 2089087)) (node (lf 6715326495144419672198) (lf 35738356244527) (lf 6778806307) (lf 3309933)) (node (lf 53328528744465) (lf 125358017388738) (lf 16040960235) (lf 13087506460)) (node (lf 11879653543) (lf 12470404363979179180050) (lf 811091) (lf 12885549120))) (node (node (lf 1302673) (lf 65425170161687) (lf 123709890928845) (lf 3252619)) (node (lf 32437539397651) (lf 106115691405495) (lf 57181383442500) (lf 11275395112)) (node (lf 123705863905425) (lf 630851) (lf 139104396091627) (lf 11274936360)) (node (lf 1053937981860438178) (lf 14832836821) (lf 2007269) (lf 15436636262))) (node (node (lf 11879456905) (lf 106115288719513) (lf 12913288357382577569822) (lf 3277079)) (node (lf 2214846491) (lf 9371806279240076607646) (lf 128108608643271) (lf 15301927012)) (node (lf 15369314467) (lf 6241755205) (lf 69826438324327) (lf 125355869110316)) (node (lf 4228243499) (lf 6510288921) (lf 134155989614776) (lf 1966287)))) (node (node (node (node (lf 37384200716293) (lf 16108011622) (lf 37384200716293) (lf 37384200716293)) (lf 11215841098488869093392) (lf 16846135515) (lf 16846250171)) (node (lf 14228357272) (lf 16980123835) (lf 123710025212113) (lf 3342667)) (node (lf 35736342749213) (lf 1728707) (lf 15638257833) (lf 123155503644696)) (node (lf 127005875298467) (lf 1712209) (lf 1085498367919587536) (lf 13087752250))) (node (node (lf 2751668233) (lf 3959873587) (lf 68725987057693) (lf 4686022498755334094910)) (node (lf 48380659310614) (lf 35738356211743) (lf 15504023779) (lf 3285391)) (node (lf 87046201075363972919820304) (lf 1035941177349128326) (lf 16040943787) (lf 123155772080156)) (node (lf 101716705222823) (lf 1728659) (lf 2056437) (lf 125357211287616))) (node (node (lf 1433735) (lf 531458844581576726) (lf 123709890863261) (lf 3178765)) (node (lf 10404369013426501148690) (lf 106115691372719) (lf 130307766132933) (lf 12214919222)) (node (lf 8264866511433774596240) (lf 1679555) (lf 139104396091621) (lf 125355600674856)) (node (lf 59926672416781) (lf 14967054535) (lf 16443547861) (lf 16913031292))) (node (node (lf 14027202705) (lf 12416639129) (lf 15101321375) (lf 3178785)) (node (lf 2080595991) (lf 4362584112) (lf 131407143297191) (lf 1966215)) (node (lf 125355869667490) (lf 7315496973) (lf 132507192090855) (lf 139649520484396)) (node (lf 7449600047) (lf 15101272217) (lf 8523849851) (lf 17047347326))))) (node (node (node (node (node (lf 548899) (lf 138552693194836) (lf 548899) (lf 548899)) (lf 12819226791) (lf 15101272217) (lf 8523833435)) (node (lf 1237139) (lf 864792845495894168) (lf 1843297) (lf 3178801)) (node (lf 10805829783) (lf 12953575601) (lf 1071983720075411622) (lf 85772107743256)) (node (lf 30239321546787) (lf 15906480325) (lf 140203773485287) (lf 12214460470))) (node (node (node (lf 1122439) (lf 139654889193596) (lf 1122439) (lf 1122439)) (lf 132503030833321) (lf 1810525) (lf 8389607516)) (node (lf 10256632915856606773254) (lf 16980123821) (lf 1013431976714764448) (lf 3342685)) (node (lf 18143888220177) (lf 5704818693) (lf 1080992019110461608) (lf 139648178307096)) (node (lf 26940786663433) (lf 132505178579089) (lf 1007735) (lf 125356808634426))) (node (node (lf 42334217805837) (lf 12282388643) (lf 105180088500219139439820828) (lf 140204511707326)) (node (lf 101715631349911) (lf 34638576148511) (lf 15772442787) (lf 3187075)) (node (lf 123708011454623) (lf 7047094281) (lf 68726792478765) (lf 139648446742556)) (node (lf 32438747504683) (lf 50583441154130) (lf 2056403) (lf 14227767363))) (node (node (lf 1187857) (lf 105015777091735) (lf 139103053652125) (lf 3211535)) (node (lf 18143888236557) (lf 140200551866551) (lf 65427854647335) (lf 1597575)) (node (lf 1368227) (lf 1794243) (lf 132507057627309) (lf 100067101294636)) (node (lf 1450157) (lf 118761350283414) (lf 16443580633) (lf 15033172047)))) (node (node (node (node (lf 1335443) (lf 16107962464) (lf 1335443) (lf 1335443)) (lf 26941189365801) (lf 6241869851) (lf 17114833147)) (node (lf 10537345171) (lf 549473243359494186) (lf 53332555735073) (lf 3350935)) (node (lf 14966579355) (lf 869299194036617376) (lf 7047274537) (lf 102264782405656)) (node (lf 56628540153895) (lf 647239) (lf 9372022478413690945710) (lf 125356540198966))) (node (node (lf 1122313) (lf 132503030800529) (lf 68725718605909) (lf 16980549869)) (node (lf 12282175639) (lf 138551351410844) (lf 1859683) (lf 3318163)) (node (lf 53328528777233) (lf 55531042021381) (lf 7315742763) (lf 102265050841116)) (node (lf 57177826205734) (lf 1728595) (lf 1007715) (lf 139650460008506))) (node (node (lf 112711552966797) (lf 837769598262853778) (lf 139103053766869) (lf 3187075)) (node (lf 7969822190145161576584) (lf 69823216672815) (lf 59930430971973) (lf 10469212167)) (node (lf 123705863938193) (lf 468422744456331272) (lf 68726792233005) (lf 105564391079976)) (node (lf 10994736881380318601250) (lf 14564368595) (lf 1728691) (lf 15301640259))) (node (node (lf 5435957257) (lf 855785096552431766) (lf 69825498701915) (lf 3326223)) (node (lf 50579682598924) (lf 140200551833759) (lf 4353927054535982366758) (lf 15033171975)) (node (lf 12013887651) (lf 1679437) (lf 8855504637150434525356) (lf 13892943916)) (node (lf 4228259887) (lf 6510288981) (lf 16376463576) (lf 15435874383)))) (node (node (node (node (lf 872488965) (lf 16107995236) (lf 872488965) (lf 872488965)) (lf 26941055115281) (lf 4501428942933745877018) (lf 17114816747)) (node (lf 10470228114) (lf 9224227823600260169882) (lf 436900847076114464) (lf 3244363)) (node (lf 8191210140627843104918) (lf 811075) (lf 128108608659625) (lf 10201194520)) (node (lf 100617059377319) (lf 1695943) (lf 132507192074417) (lf 139650191573046))) (node (node (lf 22541666230281) (lf 483379) (lf 68725987057749) (lf 572024230805094494)) (node (lf 1253401) (lf 35738356244511) (lf 7181492323) (lf 3342701)) (node (lf 53330676293657) (lf 125358554259650) (lf 16846266603) (lf 10469629980)) (node (lf 12416524455) (lf 1745107) (lf 811059) (lf 13893107776))) (node (node (lf 1433745) (lf 65424633159703) (lf 139103322218709) (lf 3285391)) (node (lf 50029725442067) (lf 106115691405487) (lf 59380406698052) (lf 11543085063)) (node (lf 123708011454617) (lf 876635) (lf 132507057873069) (lf 13892911144)) (node (lf 1417261) (lf 14564368581) (lf 2007253) (lf 1966147))) (node (node (lf 14026940553) (lf 12953526455) (lf 15101321435) (lf 3195163)) (node (lf 2214846487) (lf 1581121) (lf 131407277777095) (lf 15435874311)) (node (lf 15369347235) (lf 7315497029) (lf 69826438291503) (lf 126455380754476)) (node (lf 7449468971) (lf 15101272277) (lf 15571026104) (lf 16912449615)))) (node (node (node (node (lf 73735) (lf 138553901154406) (lf 73735) (lf 73735)) (lf 11215908654132681342992) (lf 14832853147) (lf 16846119099)) (node (lf 1237015) (lf 12550774941) (lf 123710025179297) (lf 3178833)) (node (lf 53328528793629) (lf 1859779) (lf 16175145189) (lf 125354526933016)) (node (lf 6715398561535624495238) (lf 6510223437) (lf 1085498367919587504) (lf 12482895930))) (node (node (lf 92919001391241) (lf 3691405347) (lf 68725718556749) (lf 140204578824415)) (node (lf 48380189523976) (lf 69823350956087) (lf 15772459235) (lf 3309935)) (node (lf 106113677910173) (lf 4765294601) (lf 9224444023324234498218) (lf 125354795368476)) (node (lf 12416589993) (lf 1744981) (lf 2007267) (lf 126456722931776))) (node (node (lf 1433759) (lf 531454995955236886) (lf 139103322218653) (lf 3195149)) (node (lf 120407194837147) (lf 106115691372703) (lf 9003074085041039229124) (lf 12482723847)) (node (lf 1335331) (lf 1794253) (lf 132507057823949) (lf 126455112319016)) (node (lf 26391299309580) (lf 14967054487) (lf 8523800679) (lf 17046683715))) (node (node (lf 1204243) (lf 106115288604825) (lf 140202833862815) (lf 3227943)) (node (lf 4228112411) (lf 4362584096) (lf 1071984270166999238) (lf 16912449543)) (node (lf 15302197410) (lf 14027432133) (lf 140203907735787) (lf 102266795671606)) (node (lf 11879702695) (lf 1777817) (lf 8389615723) (lf 123159530176596))))))
set_option maxRecDepth 524288 in
private def p2455598 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x42c1f3833d0be617bc186851d09f622a414382f304e12586307894d102624141fb8808929b183c4b08765129a241440486150f5e258c2de83d70be609ec140879712721f124b1c60f0fc21ff448288090b7a184441e85c707f20f62333c66700a1258630789350e4e25344afc3f5121d25761fc85ee92b70dfc2d249358c1e241440489350f8a25561418848926b185430787af046e241440485bd12aa1d94424840504fa17bc3cb82b3109e24d24acc5a912af0f6419084d492ab183c482880912a30a14424494d8c1e2414404894d12a22124393495385620c3a4a8c60f120a20243f087fd117a184441e811912aa25424a6c1190c1e1ff430887e1120a202441e88bd129a1d94142828112a52556095813712121d1a4a6c60f129a1e5c13e872712aa183c08c87fd0c221f844828809107a22f41548747025625424aac60f0fc21ff445e89051012184441e8119129a1e5c13e89538e4e1f1409b8951902610044a7c5c70b7a253a4a6c1a50232183c3fe86110fc22414404883d117a09444a6872712a2204c4a9874702620a0c3e249538c1e241404a880892a3171c2de8403129d253608c860f0ffa18443f08905101220f445e85c70b7a02dc4a687470256204c200894f895a0dfc1ec494d85520a1a4a5c19b04d125262de85f0928f16a426a46978d2e0d624a2c12905fd0bce02b82f2928700f40d949418962134249ec325079124de21c83c6925302bc1f349058c5a2412492c185035d24661f88137017924561ff85f4920b183c49487c50c2a1ebc48c881b122a1d1c15585bd0efa24dc11b85fb0b7a0fb41fd8813127a17c4482892507921d942da828504f6135c3938797026e0acc44c81db051d24fe10a8302927b0fb4284893b864a249e26a85b50791245630789191036249c49888130b7a245449bc9370bdd24e615982fe926f0c9428484d5096224d641089338a322092498c439125b0fbc48d49298c1e1f843fe88bd1232206c154874712521c9c496842708b6204c1f8891a925b183c3f087fd117a246440d82a90e8e24a4393892705020c343b2892d102624be1f8891c925b245425683a5104924562f68914924f16f42f9892712570fec409492787da249a494c5bd050617cc1f684071026249e21c891b864a0f3248cc60f1232204c48d87470c2a1ebc2de82a90f8a249c3b285230be209ec14287970e4e0acc42649278b7a245c2f7892587de0ffc3938923826e243a48cc60f12312486141891f87fe17ca48ec12b121d246e30785c50b7a24644098439122e17bc26f83ed06420f3248cc915122f147c41249158b7a244e1fd85ee92230fcc487c03d018524362de890b84fa101c2f9490985521f12482c5c50b7a0c841928904920f0c9426a490589be206a34cc6a50caf0d6432b86989207062c162825a920318a447fc5af09a523f62ea83ff10f123ee057826c91f3142426c48f78042008c12f48f589a616bc31248f38a1a23c60c781ae91df063c28781b091db175428f85f0883f107c071468d80a20b4c33586bd0d1923ae23d864491d311dc1dd83e291cf11e432248e587720f62111c22300c9238e2a984bf09bd23860cd850291bf171432348dd8c1e2282112c231044a019246dc3a90955188e31186938b620f1a327c64f0d260d6246cc6c90ca1235e2fe8624821f043c211848491ab182414745b38b5a16cc31d48d38b5e1352448c4371121234610482030389233e2f082c904b9233623e806491970ec421783ca91931a541ac48c785d20bac03248c58f7a15743e048c385461f0a16cc47b0c910b5e16b82d891830b9c13548bf83be079429781ce917b1844309836c91770b8c1728064917312c426a48b782ce071245ac437093522ce16a826a9163174c2f748af8a820792456c4bd09bd22ae11385650b4922a625284ad0216056a453c2ef04d522961c383850c65228e3078632913b208c412860f0ad62272450c5810c8d227e307889d8bb218ca44dc5d50be9226615982fa912f186c14b48958bfa152c31248938c06189a448c3cb0b62189a447c157080e033a446c2e10c8d0b6616c80648bf3174c2fc488b832e0b741374889840204240324887838a059c0c048858bfa18e2441c4430c51220633886778d9219da340c6c90d011f263e4801490ff1bb43f280648f3b1e74370801490fb08b40e2487b8c1e1912272c4e50c7121e628a85ee90ef0acc4234875898e1742439c10f01c521c61fc85f290df01441ac86670d921a52436c51f0bdd21ae28a85f090d30afc17e4867880a17d2432c3b707cd218e21c81310929218625e85170a01217e094830290bb0ee42e8485b831e13aa42cc3b707c5215e221862690ab08d4427427f85c209fa348c3af0b7519be348865b80a2196c3374831887a125213fc27f05ca08b4032803f1061213e2f1884e90a70c841e44851846a213e0c7825a909b04dc17f484b84fa212620285d70be5211e10a82fa908b05ac26448438a4a17c2420c0ef01da011406a80d30cab002402886510d92199a329c0090caa194a41fc3bb07d520f6227846106d920ee02a805705e120e625884d2906f00241ac86530d8a1a5a41ac4570c6520ce1b5846a906307140b381a2905f0ea411785a2905b180c312482b80a2087433286c70d0d05060a7814100c920a63d387a3064a0f121b4c3690029) (q (ReplayFast.packedGroup 6 0x1b9c31d8639030a15cc33f87770ef21f3428c83fb0a0224443b984bd091624b43ba467f8bc21b9c0c588cf0146028411e884f0c1218d446a8291039615e433f84110d5a19e423987dd01b527ce3b787790ac6273a3eec3f1090e04ac3ee49f180221aba4f7c5d3047a0944143884f0f7e17c428c87c093db0ecc1e349eb864a279628884d8825f004c00886bc823f1c442e9871b023e0ac41648727120a18cc32387230a8216042ae872110721c7a08fc2a70e1608f438d87170d961c4c42787850e420aa4383811f108210e4097484181da03bc06980d90086011c32d88410d3a0724305828e823f08f44278721023e04be38e89dd0e45047e11e884f0e42174c153870b0f0a1c5c365812f023e19ac33a89e50e4e241439189e98a3216042f889e7860a191a4f2c23d0c12233c14880d50149276e17b8251046a276c39287ad0566213c17f881f026e208c408851913c30fec4b649db8ba6276c3d1870f13c21da410a8303026e0bf43d282b1057e1ebc4f1c90505b12786155872f02520bfc15f89050f56159431949db846a0acc4ed89df0566213c4e582ff0eee04dc3b989dd0ef1277e4e5870a93b7094417b8287046a276c15582b3109e251417f8741026e1cf43a189dd87f61f324edc2b30ba608d442789d98e42274439149d78b8a19124eac0510d7e15e24e9c6850399274628c85f0939f0044009868e939b036c44080a49397085417e48c98592178411e88cf112f1f4412d479d802600443ce47e18026004435947dd818602f401880370fba10e424d83cd071a0c443e8898f04b51f763e587e710261f443d947d986360f9a36cc0130db11f460c587d08fab0b143c247d1830e259a337c3270799110601e80be801310e41e6831109360e34010828d058a002219dc38f0cde0cea20ac54109a50a3621c849b079a0e3418889668013028411e800912ce071c146828f082a16c430583c708821a723e6c5d30f9314642f747b38bc2096a3c2c23d0316071c12d85a7051d1db621e813101d91d4e3e587e70dde195239ac3a909591c562c384c30a7d1bb62ee84bf0ba108ee12282e7112d08e611c823b0ca51ba611a825c8dcf08d412d46d980221b4213fc2e304fd005637e80148d931bc436446c78e021b1a362c6cd0d891b0e36e86c28d7b1b9435e46d18dda1f2235dc6f90d751ace36886b28d5f1bd435746a18e0a1a8234dc6d50d351a3e36c868e86db1ba41b6431b805a0c6a19ec39706790cee1c7831306750db6373836c8027004c1b6401180220db200ac7d900291b263e680148d8f1f7400a46c58e2a0052361c78500291af63d980148d771f5400a46b38e6a0052357c7d100291a863f080148d371d4c00a468f8eda00521b3c36700290c6e18d8014863b0c7400a435d86ba005218cc31900290c7e18f801480131a3c004467b8d1e19ea331c68f0cc50d66357835880a31abc028467f8d7a1aea2f2c6c50bc90ed636283b48ce71b1433f466d8d8a19ca25dc6c9097519a636488c88ca31b24328465f8d92197a332c6c70cc9179636185e489771acc25d43b58d420ed21acc69b06b1014633680508ccb199402846598cd20142004c6590011259e01089668d2b0e4c34a48398a1a20e24a7c455129d233e11e88ce911f0a0c4474195804606521dac315076912ee18b84ba8af70e4c2bd4579872615e223ac39108e911ce1c884728677009419d43a3871a0e8a053c021014d029601080a48333146c0cc49838736260a4e0c2e713812586140896090f3175443c49c98bae21c2199c31906650106013804087570e541d540b5805202d20d0c02b034116361cd858c833f00ac0cf41a38056068a242c39909090cd618c8334866f0c6419b4845863e2112264c31f0991163e1cd858e867b0c6c19e486b8baa21aa087c399021d271e25884ea938b0b8418749c388f6129a46cc6750cd719ac02846718012236433849c18c361932328c651001126fe0c781b09113027c1f3407980f222224dec443112526ee115822100c926e606d82928d2b0d642bc86950d921ae22e5c3e50b9614024dbc20b00c926d6059826a883b107420c8648936702bc1f449898f4226224d8c57f0c8d0e261c083890b4126be2c0859e8cfb014433286c70cf926b621389869357015c02a82f49353002c04d49a786b60d8c235466b8d7a19aa46fc58111be25fa4d2c57f0aae1682055c0ab07c9268e3498626934315cc31c42df883610641f142dd85be0b74032499f8562213a4cec54b1201266e14d872c81e703cc4ccc0870135265e17682ef00c90eb61ca83ac932b1504314483386c220ca4c9c39b072a168a4c8c54b102d263e2d583c6931b17f4313498b897a25fa4c4c6e100c9261e2d38626930b027c23683e4930712f425f858e833316fc0cc85830a0123862df88e0930317f431d497f8b0213fa445c4c50ba109ce139888a92fb0f9c1f483bb090925ee41085e30f2d25e61fd83e492ef0c9444849758a4a17da4b9c43d0c4d1a7634e835892e30fc4061496f830a09c24b6c2870bed25ae14085f892d310dc1e349678146028432a4965830a09b24a0c3251281258e1fd85f292c316f4421494d8a4a209249ac4010be522f61fa891c907b183c3f087fd120a20242de894d102624d4308883d117a1c1430a85c90b8e25841ec894f06fe03c404b84a5010e) (ReplayFast.packedGroup 6 0xaa439486e9013e096c46a863b0c7207ec0b0846d145e0a341f284a7075e24dc3ad428d87da0fec061875b006600e41464a2f825628bc253875a945f04ac5174a378ae61402518c74d0ba61d6438486d514621d3c3b083f3146a1f342f7875f067a142428f875d064a12c41e484d1075e16ac2d885410c660f8c41e846d057218ea51ac5d3145e1c243ac8757026e281417f8765120a0ac431986490aaa158c2408a338026004434d4a318ba609dc50e85090ec223b428c875d112e1d7a517c3fb0eb528a649e875c83cf0aa439440098012079c3ca88070e4a208c51487c31222287c09b8819102228b62ea8a2b8a3e244a508ca11102128a613b88ed0ce7287c40c41958ce60652513c4b309a528961d88429078d2286166863a83cf00242e981e70f461c6c3c5823711421ee450e82a704ee14243b8880511da14644008803007a12c40d984d3041a15040ed830f0c660ac42fd828e94470aa439d48a18f461c6c2e988050fca22843b8821513960c0c15882b9026e20f440487ff0c6619242aa856308f21b62450c565055618cc39d8a0710791e1615885730c8d079e00481e711421e124adc8970f511e163c2895a944307940f080490396193c32e495b82f6003c04c47858f0a256c28f82a70f81287613b85f0825f1edc097495b854e24ee50f87bc8f0b174c49d82a70f0a1ef249dc5d30ad618cc15382ab0b8a1cc426f85ef06420fb41e6843907f61eea450c8a11276256c50e82150eea287e1f9867e943b14244a1495b8a12147c3bc8215128524ee4ad89110a1204a4155873f07e624ea4adc51f007a0fcc15580c302521d0a450c5d312b622841068215143a1dd43c2c7850bdd28762e989110252273c31982ab0c22184c50087430e7216941d287e09143256c45087a7143700f450b48a185fa0ac415c8905007a06cc2878511102e2054450881a942f14440d949cf855615943a1495b8ba6285c1068215139e15ac31985c50c22184c26f8a1b0f421eac4ad879c939f1de43b7855d0b4a18cc2e286110c26137c1bf89ce943715ac31982ab0c22184c41e82b902ee0bfc4a286b314021d0c39c8011074a169250bc5d3060604dc50b8a1992261e9250bc5d305fa0ac415c89050c66157440782d910492856010801f017d284e4078a11857221324fec9fd07cd283e01e8970941b1e94505c1370605282616082c30cb1281e0948a0585720bfa501c09f017d280609b81290e7927fe3c4801300221b0a4fec0b3090a0f8a49bc3f1126d27e627f820913eb059c0cf41e78e1e079c38649ef91a616ea0f3c5d303ce1c4413b85f10a1227bc38f83250e46146445c872093df174c13b85f113bf147c39141e78ba61c8c0f3871f0f0a1f342f7872113b7142444bc4b1120d1e161f6867e851710a421a869c83cf174c2ae851f0c66171441e84df0572277c19981e712b500264ed8009100e1f0c39287ad0516209c3c287dd10211e1639288070f5a208c1f8823d112e1e124f4c5e3031e143442048978e021fe4128803d11de02fc40f8253112e06c428888188f0b1c043fc8251109e207c01e8785112f14642c08879097a140427f818507ba06b43258645041a22ec17186170c32168c1d38013033d210625884ec851708f42f0860905920a2c40883f11046213c12d881f030a146431c85730a0212f43c2c8190cff144449d45998a3e167a145c2c90c1217841fd84a703b311b431d416582d61742004c9db00121e643d1870f02ca0ac40ec87af120a192423682a90e5e1f7433f87a483b3174c3cf86df0f420b4416782a90e5e07643d287ab051618cc30886130f3a0e941fd84ac85170fec2f78599095907661f880e7025610e433580bd092a03b433c80a108de03720b2c5d3054e1da411a879f0f3605943d789050c660aa42a0872f14021f743d283f1025610e44b880bd131e00c444b4165854e1da43cf879b0bc2097412d818b030e00f448882a90e5e049c4b3804513fd047e237847110dd039e01b8135018500264ed85d3023e039c15882c9107a18cc2a080091012191c402855d0b02200441c880280130b242e9883d0c660b1416382b103b20a9c1548785108200242e9883d0c66210414585d3107a18cc2a08a01047a27a42f1818f04be27bc0e484b902c927be1fd85ef13de142401881b093df02844fc85ee93d30fec4fe428b8a8220f440788130aba191c405858110722032004c23d07e204ac21c8971017a03b41e38031006e094c004828b0b6a0592420c2a90a8220f42e987430aba1cfc41c89f6810b0ecc05080848f0b1df4395864908da0b643b9867f87e204ac21c849483b3094414387c50c8e17c42c887c081cf174c11e89ef0cfe20f40738809109e200c4f4880481cf174c41e86330a820aa4153823d109e27d43c289f7108227f407385a70dd21b9c0c381d91403085c02181e483b3028c0508a01008a0fec3a940e785220a3c06980d50392039c10b81d914030fec3a9803113ff0c9c00e49fd8ba620f431985ef13f612b42cc89c3104927ee40787cd101927e63a984ad0b321f5c3f9896681cf150407381e490830fc4095843912e212541e3801f07220c5442049f78e861d1c4f4874081cf039c48849f58efa1cac49787730fbb0fec4e1467f8bc2182433f863b08da0aa439d88bd0ffe0fec253467f8c12178411e82a7109e))) (q (q (ReplayFast.packedGroup 6 0x1eaa4adc5f715e6256a59cc32509b1256e2f985d50f4e17dc284895a966f10dc4c64b3585820b0c4374b3385620bfa598c51d0a092cbe04f80c0965b0d7c20c8abc9657109c3134b29826e0302593c4370c552c9628085bf0bdd2c8e2588ab0964317bc2de8646962f0f9c58b83e2963f0fd44914b19876e0f9c56a8b178226021c05a497d87d20f9c4be85cf022a26d2580c4bd0ba60d842ac88518666137a302c6650cba01221a2c6050689181e09c8302868b181c43741c196021e64428870f068a07043d281370f56174c4218b170e990d16428870f16021e640e087a5163209ec3bf8345107a2c7615f884c868b2c643d5852516021e640e087a510a21c3c09b85d30dc217bc1f683f90f462b5c48c809f163a18cc21383c7125a0f341d787a706420d1426f8493097a11b419e83ea963b15042ae87a7064a0f2458dc5b509ad080e28f84df06fe16942ce82030b1d2c66580879903821e943a688510e1e04dc58bc303042a1da415588bd0e5d2c562d2859d0406260a589c54110712c462c086470c8a140408a8ad305e121463d588510f520ffc3e649f9897a27e4281485196261e8c42485d30f562c4c3d1840516021e64142827d0e9a1dfc28785e3031e17bc28f87a709622c444284b138f56174c58787a70a3e17c458982850e992c4e2e987ab161e1e9c28f83bf0aba17c413e877f16021e642878b13095e16dc26f8333114a213c15f883c96272c043cc827d0efe178c0c78235109e2c4627582b1057e15cc3d7883d0c8d2c3e258850b120d125e0988496961b0a1448f4b0b8a3a17c2584c09505592c1e13e8b058ba6247a581c5d30be52c062e98b0112421c3a580cb030e9a0a044e487a31602148c3d381c10f4a0aa4498872e9607174c582877f158e0fe458187a2960b2c045798ab30f512c060e087a50ba617bc2f8828305021c3c3a683f916021e8a581c1c10f4a2c0649782a90e5d2bfe284892695fb10042f74afb943e1e9a0e0c1c115ef174c4894387841616320e0c5d312c607041c3855d0f550e1e1c387a30f4e07042a0832511f10e1e2f681c115ee0e1c19a4af788ae174c515c3b707b107062e987a114562bdc3d1840108ae18cc30986110bde17cc3ce894f019603c404b800f038205fa57cc5b10791214614288510e992bde2e98a2b12261e9c2848af5864a135425887a915e714643d54af1864a2bbe1e58aed8b6a1352515c5d314561eaa575c1a5050e101c2f74ae98ba617c2573c235057e213a572c13106052b8e0c7825e95c3183c2e84adf897a140a56ec83d14bd038e14b829b01c52b6e15e8ad9824a0bfa56bc13712e12b561fc885895a7081c568c2090c8d2b3e23d8963159b17041f141d5840a0752565c0c300320f22562c5e1158921762eb885c83ab05b40ea4223845e088a564c5ef0a320cf2563c2770be52afe55f8822958b08d415f825c95870fec23d83e307d217042e383bd12c60b6413d8111016922ce12288b28a4f13842934ac181da03bc07f804b8096197c3334abf8a12146428f881f112e206255ec33507b1289e22a83a5095914ee2a28a268a6f14ec29b85a08ca3091c1248318847f08fc1208650957711ec42c4ab98b12191a55bc46d08f61ebc2fe82bf0bc218ea556c98b0b022ab255ac277143a170c1354ab3807a23ba558c54b09a52abe28184ff0412067a556c3dd0c952aae1488081051e0a4429780db0cf61a72554c12912212a9e2178626954b145425e850309fe162c4fa4aa38ee62a86152873c953f258c406431387e60c4c188834e8237034c08d80ec953b0fc44b44a9b847a0b244274a99854a1dc254bc5730b392a56221898c952710dc3134a778fce29da548c3b307912a1e5328a86951f11b44c04a8d81ee041424a40f5856e0bfc07a8290920708f44814a63847a028c5314a8b8afe185c3224a89830a09a24dcc5b9076626e2543ca8510de048416182fe950b084c16082fc95071a043334a81898a06742804a7f843621ba53ec23d109d1a26028821f8d12087a35ac55106b21ad253dc7030fbe21ba53cc6fb0fae21ba53bc6ef0f9621ba532c21b14c929d609180a301811a6634c844694e70b841354a7181fa0a42537c03d06a129b647b86da94d7285451d886e94d31fac3e786f310dd299e426875a94cb04cc181438b82661962027c04f0715298e163825c94c31fe400980110d8d1b663f286d894bf17642ae863294bb1844309812e93e329544f84a5b842e06ca4b2c1b1013e259252cc037024e030a52bc5650ada294a52ac55d0ad2294e3fa8013002200524f8c8170fda158c00989f0948315945204a518ef215743ba4a4f813e09aa526c2390d2d25be158896e949700dc524c1330185291e09882fe948b0dd43524a438572272a520c56b102d28fe18e831f0ba128f61c68391093128c601881b286eb0f1c1ba83c88d4b195c3528448882f0ec406c84311462105a51dc31506220f2251cc0a7017d28d610982b505f91aa635484729467048408280bc94630ec420583c68ce30ecc33880a6827b19f409e4a2f87260e4431b48a1862a0c5c2dd41fb8c1211c4450400980121d343b18a3103f60bdc2e982870be628d43b0428d8eae28ca0fdc74d0eb228c43a587090e9e07ec3b282a90e521f743ad83f1025610e44b8849b068a0f320fdc609059217843ac823d0e12) (ReplayFast.packedGroup 6 0x2eee40c82a90e7d2ee6151809c965b2b5459689fc908308445c846df8a16210224dc5d70dbd0e861d0813909351a5e4c58696976f16c431d4ba386460ca441b4b3f97462cfa5dac59f0b460e0c03d83aa9767186c173864697631cb41528766975f13dc322497f92fe2eb62c08bab87ba19125a2c5d516892ea629c85d0974f17c42de8648974b150426f45778bbe0b042bb86389747066c5b44ba1848e09243634b9f853602e25cec2370b752e6e14f870a97330b8c2c28646972f0a7c3834b958a8216925c9c39b07321912085c06511760c3c0858648972319ac33c886f01b6182c1484b8f8066030a5c6c4791717186432440418082033a5c4c3f313452e1e38e8b858ffe2e0e3ad8b81943e202a5bec00f02fd2dee58585c30a3a066c47085f716d30f841364b638bfa25ca0bac4bd02ea0c6c28147e1903624c440447398e721f82575ca5f157b109c1e34ab7876e0fdc2ed8457157928661b6801100260c7418d847b07d60f8c1fe80b4936f004c4db4a0d8022025a4dbc01106da093c51f498b8bfe150c31244d1879216d42684829886620a241ac58b05c6191a3d3c5db10691e6e23d83e28ed307c40f684ea8e5f144c370c4bd029b176426f413f829a04fa343c57d0986140209fc13f00c91336289898a8383160432281150c8d02e650c874d099a1cbc3bf8a0d0d0e17840e082810f320afc37480b905fd1b7e1fc85f483831a1c0e087ad11ae28643a6868703821eb42fe872f0efe1b7c3cc82bf0bc218e457585730a821b843d3854b0ed21eac113859e8dc328643a68aeb0baa17c236fcb7d0bee0fec5b446878f5e1a1c5b187988d0f1b843cf879b0dbe07043d6872f0efe28644db8a0d00da087442684cc843b0aec15e865b0cca1a1c55b842b08761a7410e8b778bfe151c3124ab78cca1a1c313862b0bfe1804437854f043926de2668a0b0dc31e9417b8a190e9a133405b86e116da1cbc3d086e10b7a17041fd847b136e0b62506ca190e9a133405b872f0efe1e843708ab716c61e6450683fb10d21ebc23d8b6d0b7a170432489b78c8a0f9441d8111136d2db61fd8b7a941b133455b8b63141a1e6249ac5d712692da65bb87a496c728643a68281099a02dc39781c10f5a1b845758b630f4a2db45b44b6394321d341fd8b6296ff04641874b7796da28643a68281099a02dc39781c10f5a1b845b4cb6f16d12db650c874d0502133405b872f0dc20fc45b787a2956f2ddc3d283fb0e5e1dfc11a8a190e9a07043d68b7d16c61e6448985c1156e0f9404f8b6d02320be425389ad04b92df650c8aeb0e992dde5bb84cd03821eb45bcc43707e2268a5bbca190e9a133405b86e10f46175c5bb87a508022de45bdc5ef0a3a0cf45614b798f5e1e8c4e4872f0efe17843d187a514321d340e087ad05021e6415f83b70dd2027c547897896ef1b8439784cd016e28643a68b7716df175c1fc8b6e96ef28643a684cd05021e6409b8b7707da030a5bbca190e9a175c3d58b758a4a17ba5b9c2bf13012dc609b80ba96df17d428e833d16b52db605d84cc96c70a042fb4afb885610ec33446558316061c32a4a19899a28642eb85d515f61e8a579c113016928665b187a915e628625b5c45902a20f64256837f0669286650c895d099a0fd40e087ad16d32d043d14b678452158426f85a506fe0cca5b2c32107b12d8e397877f156613325b0c51916b92d7e23d83e307d2171c1de80b50222192211fc23f0ccd2d762c088df12fe14142628207033d2d6e1db83f9162d2d6623d83fb07d1219e2eb8866899b1c3c266874d050a1eac2928b1187fe17da57ac52311352bae29287aa8d2f189c312837b08561a5a480c2ff0bc217f4313848b130122d621588298c02189a266c70f15ea0a0c58884cd0f4e23f43d4850f0e5e1dfc11a81c10f5a0a0c3cc818f109e06bc106821505f21eac3b4851f0ac216942f78aeb073a0fb420287a5116a1e8a266c72f0efe07043d68511105210145ad8b5d120213343d58b590bc6063c477833f09d92d765ad8321084e28aa5adc4d509621eac5acc7c90f5120a626581c10f5a1e8c19284d50b6a12c43d587a90a3217bc1f68407105210dc3d24b118f321cbc3bf81c10f5a1e6c2df85bd0bae17542f487a30f4e144419288d309b213542a485430b5212c43d587a916221ebc15f89810c72189c5abca8508161a5257acaf50e1d2d56288832511a62a4a5a9c2fd06062b6c15d813910dd2bd61ff88490bee17cc3d185090baa2bd43d349f98a2a27e25a5c5151135181e10d86069693147c2fb495b864a0d22397c72f0e9a09ec5a5472f8f56256c3d185d70e5e2cbe28c895c8e5f256c3d1884b0e1e2cbc4ad87a30dc20cf4425870f007a2d243cc85d7080217bc28f83b710ca027c05d81190252289c397845915792d4609480c2965f2cbc3d24b4f84f6210a597c95b0f461eac1fa8b490f3204dc370803d169e146419e83f9165e21925a7c95b0f462d362eb895c914f0fe4563459785c208942cb888d0c96172408988a69697256c4e487a29693256c3d18b4384ee27224adc1c10f5a256c1f683fb16852d1e2ea827b168b148c2f84b438f4a2d0621b89a2967f09ec28e88e1161508e611c85ba967b0b8459dc64907be09aa4adc95b04f609f43a6870f167617bc2ea8afa9677256c13e870f04f61d3450f87a70a3e)) (q (ReplayFast.packedGroup 6 0xe6c1ca80590fca1edc2ce85250eae1c6401e83f506c60d941ad82a90e72264e09580c28ffb1ff458287f88ffb30a43f687f507360e5402c87e50f6e167428c87f109621684114876f0a122ac23f2c0590fea0e541cd87e50a4a16723f2c7570ffa1fe42e985f30fca1fa44c983ff0e31264e3fa839b072a01642d0820d14151f9661487ed126a101c3f28a1f0e3121a63fa851913251ff643487570f121fd41cd839500b2167428c87f10b4208341cc8ae705fa20bc3fe48698c421d5c02c87f5072a0e6c43485a1041a269c3f48a930fca212c5c949a7872a30a43f68399126a1f9450f8719080e12ac252814b134d30a602c87f5072a0e6c28f859c9727282c38c4b7b8b8e0faa4e0c2b3148d0c2610a88f284670b0c23941e9842a282a031c1390cb501860c7825880b301840d285410fea0d8c1b281e90fda27c42b0867d0baa147c614806300b20e541cc839b0c9617c42d18309046507a603081e9099606940c14993872e018c1cd84ff16f613140cf40618fea1d5c03082270a4a264a434c36306ca0e641ad839b0c0617f43ce89c10ff91ece170864a80c301843ab41b5843221ba030c0610fea14940da89928a4308d415f87b280c31fd41b2835b185a15c461585d50f6e1484031806107320e6c4c98b93168e08343c482f110d230c2619c669042208643334c318c961ff2616c7f506c60d944f88c2d0fe230be2a0810c985b146c5bd4b938f6e018c02c8993041a08cc5a7878910d22e4a615c521045a264a5c9c7fd0c362e4a609c23d182530a646b87fc984f040c05e4261900a1c8c5bc880e84b309842d68258977f09dc5df45b78b6e16a412d4c25958a308e4c2863a91f709f447d4c21903a2b9c3c94c1f8eca307658f872698371e3c40a8ae70f7930663b088170a1a207260bc511102d30562d3862498270b243d94c118bb218cc2b582ac981f1d6c3b1843903cd3036227846113fd302e21b88929813168c1c1859e980f0cf41f54c05886e2fda601c43707992c5628f85d5162a137a600c57f0c952ffe31d81fd0c6d1afe02886be97fb17143244bfb8506101c2fb4bf98a9618a24d8c61713612fde2a58bf297eb118c22889fe97e7180c31440ab877a02aa5f8c66b0cea029a5f6c81b057e1e3a5f5cbeb026e1f1c3f186eb0c0617fc30087a31416299410982150ee22fb4437854917df10ec3154bed81fe2fb414f873a97db10f40764beb8f8e1f8c3758a0b14ca084c10a8771131618943138549087a10ac39d886f056e0a7c3d14be98bfa262c46b862717cf1524215886e97cb0fd401e80c097c3175c2008ac6906b141427f85c5098a223441a819e8cfb157c2a98a6084eb09d4135413b8cfa04ea571c5c90b9e191427b83e2905f0ac415986490c3602e22d9c5b3109d14de5f0851f1032146440f84b10a4a1d8c19e8509105e027c29c8795015e1c9450f88070bae27241db88590a6e099c2ca84d506420f6424e8419070227f453086170c8d14de5f085250ec6146440f882f013e17a429c8795158e09f429b4539846a178c571453797c217a429287630a3e206428c881f067a14244178725050e287c01e80b30162098c40383b710b214e421084b1036620e426a820d0a820c842d0853707b218fc5308455090914e640c8725143e201c42c83b7007a207c25885d1036620e426a820d0a820c842d083d90a7210645308463012d2f862f785f70baa175c40c880717c209ec13e8be497c317bc2eb88070baa20642fb8be105060a045f2c72517c7287c3b14be18bde175c40385f70b7a20bc5f080c512d92f863e18795013e0a143928ac51232209c40882d911d60ac42c086e90bc6207a5efc29f01712f763b18a378ce6201a4f7c5850b3d249e10c8966905f20bc43283e7100e17041d785ef0be6142428f85190a4a206440f876309620c9450f872504fa1e542f1823513dd20be19e88790a3220642f785f70b820f94236892708f611f441385d7100e0c942df85190e021fe451b8763050a0a0413d81990e4a1f0c3ca806507e6178415f882f0ae62be431e4a37864a144450f88d30e4a0a0c13e87c30f2a08d42f082bf04b618f40c28a36924f14642f785d7100e17dc43c892710312f6e58e8794924f204423683ef0cfe1d8c14282810e4a249c3e141d383a6155c2be853e924f04dc1f780c307de0c94493834709312f66203828512e92f5e2f785f30a4a0a1a5eac5d514392f4e41e8bd18bb6113c31942038abe080a4dcc3b1137119c618a8670959f0fec5674ba3805600b42824b7b872e0e6c282410b9726042a101c5d5040526e62d889b8847f007c11f4b6f86222e8a570c28116dd19560118654882f183420b411f8722047a556c513155919c6010867094f71fec53d4a798fe629e2564c1a50011295e0168ac8848318045534085848202124a0c50b1281295613d8b7a8677174c5704025804a0cea4f9ca5113e51cbe2ae872e94a3156c52b4a418ab229523d0ca4114a11c5630b87148f3b1e843ce433d805a0cf20b6c16d034108fe01b8031047d2f3e22183c6979b2c3c40d4bcb85661ba25e4c0570b1d2f1e28781ae94fb0acc53e4bc5889611540094bc3865213525e0c7fd00260044350410d8962142c26940e3852e04340714bbf85aa091413445178a2e2b7a0bac51702e9217626d865110b92ef6310829d0011) (ReplayFast.packedGroup 6 0x30443d384270fe220225b4c249016e307a5a1c24905561d1c0948b23167f1f344124b2387da243a470c7810bc61efa466c72d0bc61d023c4c2a9012d1d361ec88a5066909262f0874d0f121e542e982488f1317843a688cd07f21e2c1fd878d07da26b2124c74d0bc2177c3c882490e961e24585436386c61d9a3c4c5e10e9a23341fc878b07f61e34124874b07da16ac1408781026e281405c86150f262bac49e878e8e9b177c3a688cd04921d7c1f685ab0f111d3646683fb119a1d3413d851d03362c8c2e18b6911c12c8e4c3874d8e9a23341f682490b561d6c3b183f912d21d623a6c5d30e9a261e13d8b0a8e9b09243ad8249119a0fe43ac874d0e9e09dc574885d03cf24c40f3474d849204dc5a18a0508722cfc3a648cd80b209242f085df0b4e261c59186dd0f221d2c3c5851d186a2bdc3ca88570e5a26342138793122606640a084ad094e0ea44664c358bc2261c591878b0b561e341f88c3512d21e5261ac5e1130e2c8c3c5878d0bbe1e44124874b0a3a25ac3c081371686281421c80b905461cb2591c2490bbe2c8c3af827b186325d440e4c2d8b5624f2591c249130e2c8c2ea8a55185716ac614c759177b1d745d2c3f312792c8e1248b22972714742fb4b4387e2263a59fc2a30e51261e12485e10bbe02dc2eb8b3f0dba1e1c3c186db0f221d2c3c9851d12261f343c68ae10f2a1e0409b83f5130e10f421d842b0e5a024c061884d0d8600e416082c302e621bc5bb8766967f175c12485df167e1d7c3b78756967f09242eb8b238fb21d543a886d30ec2146448987cd143a1d6c3b1874f026e0fd44c3843d087610ac3948a05018621343a6803905820b0c14f886f16ee1d22566c51d0bdd2566044824b0d85229e13d89c890bb147428a875c8fdb175c2f747d98a3a1d5a344c0bf018603dc0388688849321743ec82490bc2177c2eb87ed12b20fe44538ac70f21229e2f085d7114d25663de8511072a22020e9c4c30c3a074a440c3f9076e175c4ac47ed8fb2175c12485e10bbe22043f688a7969a146445387928fdb1f0c3f687c091031e445a187be90bb09242ef885d0f7e214c3ec485d8fb2177431a888117c209dc56683b707f2126c19e886515aa27f40148421083221741ec4acd8a2a126a440c5df0bc21f643c8885387f221e23fac11917791f6612485df0b561f643df87b90f821fd41f683fb0f76287c3de89ad0f86214c39747f5943e21e43de47d98bc2177c3fa85df0bc21f644408277159a20145918b4b143e205a591c82307f6203c21b87f0959b09dc28c88ed143a17dc2e183ed07f6259440c8801101626b621b898e92cb00f42888965017d22063ca87930f16146450f878f0baa244c59b878c8fb3174c3fa87d905521e4c3968519122622f43c647f58f22200c40e827711da287c40a47d98ba609dc50e886b0d6f14643fe45518102036c44080a6849301641248b1f0bc2177c01e87d90bae1fd43f786f70f22203419e83fb076e23a4432809f005202c456684cb135a28ac05d8331063204cc09086510982004c2e885290c3a2a1446b898d0172196c1bd8a430d6e15424d6c9ad04912b362ef83b70b5220542888a87872a255a3facb1f0fea145428c880f0fb2100460b87d90bae09244c68427102e29a62d483b712ad21a659589568feb2d343ecc249163e1fd43ec87ff143e21a440547d994d21f62434c5d5097a14544344a698fea00f41248a1f0a2223d43f186eb0f8e20140d985410a86152428c820d150e167c2d284090afa0e9436c47d980b20fec56687f5007a092440083f31346030c40b8427087e10bc08c81330242146405f8a8514d2129c2568913013e14a423b83a50b82004c00887d8959b21e43fa48698b560fcc1e488d706422e923facb1f0bbe20344018a1f102a28b440e4249963e09243fc89a684931fd458f85df0ba60924406891310d2205428f881c90d3177c1248b1f101a174c489850907f616a426a83211456287c40142498ba6092458f88a9145621a2454c3fb07f21ffc50f880b0e5e203a124cb1f0b560c8412483ed07f60fe41e487fe8493174c58f82f7034a178405b82490f1a0a1c4b14249864209242d58acc85e7281405c42498f9a174c58f80b704920bcc43c8805156e22944a7833781e2025a179c5df13f5092658f82f70bbe18d405b89fb077a02c41f383e50492174c23e891310f213ec27a8337066a09c42e8837f0c2a024c17988a8959b0fcc1e447f58fea0fb42138b1f0b560fec1fc83c70ffd1fe61fd88108feb1fd43fc89a78a6e208a3fcc42708ae177c3fc88698f9a21e43fec817143e20123fcc7f110051fd658f85df13f620423f8c5ab07e60f1a3d0c7a10ef6158441147ed87f21f323f4c7950f16119439640318062030a1b8c49506e212623f2c465089e118439c47b784f62c2c2fb85c3167d1e2613d8b471392205449e88028edf149440e475784f617d238cc28116890e6e50283968733059c0d04397854602e21cac42713190d9614e80b886c70a8405c435b84fa247a02cc39507361fd402c8c290fda0d6c1b18719050a09f43ab878910d21fc42d0820d11e50d8e02c87f5072a0e6c2ce85a10a12149410689430ead0d6e1ad87e9072e0e644b183fb15990d6e3fa87e50f6e0e5402c839b0b4208a43b7859d0a321fc42848c290fda2c8c3fc87fd0fea)))) (q (q (ReplayFast.packedGroup 6 0xa1c20a8b690d6e1fc4620ca1f17ad1ade02580b7050e2da42f784150d6d095e05f825703612da620a8031016e16ac43c833d16be00f43f883f3078e109c05f809f07ce171c1dd88c3141a2a745b485e31019283640f85e30f29230e45185590ad20a744db47f18f16178c401404b882a09dc02587b90e9e24ec20a82770f72094401880b710f20cf461f89110fe229a408c812b084e10dc56488c30e61012e2f784150b56012c3ac8bbd0a3e1d82025c5ef082a00c4506804b188631045bc833d187e2e02620c801067a3104622c13717d72fac17f4c43816e147c19e8261100a11ec01e83f314060fa2620c7ff187f11ec1f183e90b8e099c16c404b8bde28342848031187e012c62085371886109c3f84c438c1e14242d488a30a8216442aa86450902134c4f84c418b5616a440e8823102e20e430784d50a820cac4518427078e0fc4407847b05b2117c32282b105ce0bb43a180b90b1a04a417d80ed023614a410d821301b229e2025c5ef0a12105401885a9100e1f8c3758801100600f441c81b30a82086c10a821311461dc421382ab05422f0c26a873b01720ddc09480ef0236012a61fc5ef082a00c42d5851f100a0fcc1e3803d0186109c56b81190fba203a5e2c80716d71dc4155873a941b105428a86b6882b02dc5e283f9082a28345b5874f0ebe09dc2f1874a987b20743e085e304ee1e4a5ebc8150bc61e3a5b5ca0d076e00c405b833d10ca0f8c01e809f08f62c5c20a825114d20fd405f4a0d8bde142420a8031016e145428c87c1102e1d8413b803d0f262c641db888109ee06c412b80bf07ea203c23d8b6b08aa112c506864496e3115c3a64a698f7609dc3c6441587f20bdc05b841504f62f5a506c617141910560188a69067a10541db886507c6027c23d875b026e0fd405e4415867a30f42f78509082a00c41db886507c6027c23d8b2b007a2dc44054b2b8b4e2cac4404a69987a17bc28484150b4e146440b8627084e29a261ec5ef0062147c29188790ec20cf401e83b710ca0f8c04f847b16e2203a61dc5110a161d7a61cc3d309be05ac2e684bf00220db451f4be797ce30e261ac09f10c9304623d82d904ce25e220ac2f7016e105413d83f917af17bc5eb851d113b1e4c2f1881c882b304444e83f90062092430785ef186a142417b80b7050e10543e68be7067a30e63238c3784ce219220ac5a9101e205c20a87a6986b147c40784570f4e13745154c1190460fe429b4be591be16041328504913b0fe412485ef0a1200c43078137016e0c0c17f82b103de191c324846d113a2f9c3b0821514ca2f925f3c5ef0c1e15fc2c8863317a611842328a0c97cb183c2d487f30df6205c3bc84d309aa0aac2a083770e8618cc2138ac1003603ba44ec1370a3e1d8410a83f50ef21254213889c978b09ec5914b6996be1e32591c3f90bde147419e8b1895e71374319493d95e60f8a48bca9d0f71214e05b8261104521064c5886e8063092448b877d0062204c429876510822c8c3cb82770f8a08544a185091225214e13d87970bc6208428e89129083092441e80311026214c4048a1f10361fc4213884090a720f42d487a70802115c2a085ef0a12134c40d884194be2092018c2490b5600c441388410eca09ec3cb85e3153a2084404851d12b921061248031122e1df4591879704ee07a43e240318492245c3be87fb0fbe1c0c2d585ad006209ec14087970f8a178c09b88210a3a17bc1f683f910120f1c56b8435087210a401c87471232095615182550146028405c884105f500c6124883d122e1df43fd87df0b561d94429880907e20f1c1ba8a25126e039c21387470c660aa415185410f8a02e410a813700622882429c249122e1df43b2883d0b52214c40d8511082a18cc23288bd0e8d214e124893d0f8a09dc3cb85e310a6208249ec24903d21d9248bc2490b56245c13d87970bc6208428e85ef07da0fe44048179127a206a5a1c3f5026e282c17f8255043a00e406049178492245c13b8797054e2c8e12485e31042304412488270bc620842d58813153a20241fc8be6922f09243b280b7050e1f145a18b23122630d412489130a120fec2e387c5122e206c4408459104a1d1c52b812907ce00f404f80ba922f092448b89129647092441e882704a21fec3818813026e2c8c40d8b690606084c10d82ff0d1a040c5f24b238492204c09b85c7164617b428a833d007a0fd444480c096472c8c2f74b4384921f1405b82870eca2d0c4138bc50e8e04a44b9881312260fec60f851f14ae206c01e80bb143e027c4328808983f092441249738b4e25ca5e2c2490f8a2f144898c1f186b202461a8a1f103530d61248916983f14241fd870508b20edc51586510ba2136c440881a98230fec5f3c9330bdd2f16124881316f220241fc85ef053e02e45b489171035016602c8bc4941b01645064a1980b228624dbc059136d25f602c897c8b2f01642cb413f80b204fa111c0590445004602c80108027016400942dd80b20b7203cc05900f1265e02c8996918f016446348bb80b222ea4ddc0591375089602c822485af016416b427f80b209fa032c05900c9050602c814096d304dc12487fb0fbe1c0c2d385ad0606084c10d80f50c4a189c4c58be6968709243e287651686208415082ab0e8e2da44098c11103620e42a087a715522022608c2490ad6) (q (ReplayFast.packedGroup 6 0x23600d85e90bd6175c2ea85d30b8216f412480b7050e03840468c110b02214a060c01b0bae17545c2408d964a0994323404b8036175c2ea824901c1006e124801b0be60304025808d12560fe44b187bb101a178c3c68399168a21c22d6c80b143e1ffa025c04b011a030400d85f307da16ac4e487f5118623341cc8843168a20144c784370b590e6617089370b9209ac13483df0c9608241cc48cd941a26b43f848c38f8626b43dc47f58492209c4d6880884af00a4461404b811a121c00d85f3049216ac41e87f50096210c5a288cd13920aa447082570fe12386170888d0c920f7c24082730b1a0d8429a846911452336025801b168a03042d587bd13922e943dc404b91c21fd4124883d011a006c2f983ed00960aa449b87f1119a10e44c7493785c219241ef826b04de091c56981a091c31884060801b0be60fb405b874f13921ee44c7803d084e10e44b8873102320a8c56447f58492030400d85f307da1f144e487f5108620923fac249101202dc3b2803d131e25c421387f4918700ac137485d8ffa30aa41fc5190b561ff442e8ba50eb119ce1708b7f12bd03863b280e11035030600d85f30b5603041fc883f0ce521c62d58660907f006c2f980c111da0fec407467387f619863ff8ba51015145e4058941101910563ff845f0e750306060801b1086012c5a281958b56205c5d2880482070ac432440c1826e006c2f983ed0be20304025810316f205d63ac8beb1001040e2d58c29026e142401e897116a219845e240e1943e2022060c137003623b44e48761141e2012046c01b0be2147428c886b00961ff43b0404b803621c2018c1030181006e2d5801b04f6012c339801b04f6012c2d58031153a17bc1f683c90642244c3c685e3174a203440584bd032a137a018c04b003609ec2d58673003609ec070804b082a00c42d585ef07da0f1c21389130ff21e3445185e3174a203440584bd160206dc0ba8517077a0f7404640e18096006c13d85ab01c219ce291851d04af2e945eb40e1803609ec0188281009616ac1f883c7084e038419e8a0d114623842d58937119a0a8c3078919013e2e945eb85590ad226dc12ac481107d038620a801b00620a0402585ab126e0fc41e3842704aa1f0c398860f11462e943de8b010ad204bc0db817509020eec070842484ab17bc00d827b0062012c2d5893707e20f1c21383c9064228941ba8a3b142a246409b8ad704ae09542d6cba5103109562d685ab1146273c5d280390fd61e3c3ba82550e7d095e25e84df036e05d428b8501077a0f742c085871046023630785690676004404684248097006c140827b034a10543c587b90fc61bac3e387f10a3a244c3ff804b1686201a025c415003609ec3f8851d0bde00c430788050b0207045d18645044625fc2408c0909861b6200dc415016e16ac02583ed0bda006c14382570eb2244c1e3875b086e303a12bc01b00960fb42d588c304ae27dc4b4867309c231024fbc2571186012c2f68aea8ce7095c2d588c3016e006c1438031049224dc339860f055227da12bc8c30036012c1f684150f16200401e851104ad230e05b801b050e012c2f683ed082a00c42d58aa50fe20f1c48984271186283421b8a21901a178c3c648c38c1e288424088c2954b012c2f683ed0b5612f455683c90642137c2a08c15009616ac55683ed078e109c05b801b050e10540188aa507ba28843fc893712221d1408c829b00112ab625e80b700360a1c02585ed082a00c44028a298b022ab428082e313e9288630781ab860a192200dc04b07da10542d5801b035628a43ac41ab803609dc20a81ab127724ec3dc41ab8036012c2f681ab14422de4575c9131701288620a880112262da20d5c1ab0036012c1fd8a21163e2e02510c3ed082a200440188070a1a00f45a8866116d506ae00d84150b5630a400d827715d624ec575804b07da16ac1e3801b082a02dc0d5843707f62e1a454c6450c96171413285008357012c1fd85ab15d6012c1f683c90642006c2f68031035622a440841ab87da292c2d5837514760f1c213813715ae24dc5128acb03562f942c0867307ba21ea0d5c5a9102e208c3f987431146150415582a309a61de405c81ab14412bae00d8277009610543dc880115d60fec5b4cc450ffd2bae20a804b0bda00c4403860f100a2eb45f2401b809617b41f68415049216ac00d8759078e244c213875b16f21d8c273cadd0ec1006e00d8277009617b41f68415049216ac27387b9187a0f1c48984270f762b744b487c289cf17b41f684150b562da41e38aeb086e0fec05b8261101a143c01e86610ee6158427381b295d72da42d583ed0bda00c44898b1f0ff22bac4074b698bda0fb420a8803100a244c3ff803d0a1e19843b885611416139e10685a5073a143c1a884e70361198610a81b28037012c1f684150b56006c3ac83c906421d8439783fb0ec625a43ad401b897a012c2f683ed0b562da41e4832109be006c0cac5411829006e25e85ed0b560fb41e4832109be132c13b8251003623143e1401b897a17b42d583ed07920c8426f854106ea13842658a4b0f4208540f081e5003600f455481ad009207cc0b081950cc12bae3078aea96d312f402585ed082a00c440285810a02099455646b78b021402025c4150b5617bc02586b70eb21d2c2f1875f174a217235bc0b70096) (ReplayFast.packedGroup 6 0x14642cf4715936a0ffc17e85a90562160428c8b208b53169c4b9433b8022004c357416f936a0ffc2d485d30c1e1f3445888fd0a120cec40b8947064a201426983b7110211842a08091002a004c445816f0e2913ce5238728867722c4307848107762b8c32284f3067525ce4b986270e8610dc04a8804936b006c2d3870d050e178c39089b507f60fe438e871b175e006c574886b0a122fac38f4baf95261c925d1c60f0c8d26d600d8b4b16661c7c28c89b480fb167403e859e960f169c5494337866e09ec58383ff125324a460885f6960f09ec4e48b4700361c7c38d89b50a122faa4dac9c90036243638d8ae90bee1c941fd897d0e3922a6032899713690cde0cd833711522434499c33d159d24361fd833d187d22a61fd847b11522ccc1fd847b04fa24a44868baf0bed22a62c08519115217da34bc427095913362038b02866f066c26683370d2e24cc19e892987fe09f449489df8b8217ca499c01b0b4e1c2438e87210e4a1c7c2868b2b12651a5e2ea835b0baa0cdc00d85a70e3a1c94391851f0bde0fe4499433780362c1c3848721066e1c7c28689470e460cf4192871b07f22c1c30785d30c6a2f9c5814337960e18d400d869707da0fe438d83370e451a5e00d85d30bcb277c2f744cd899a1464599827d07fe17cc2e185c117451336128819b0c6a13842f284cd18521a5c13e8b108d2f006c2d387170e261c7439286970e3d30a600d85d30be217bc13e83f90e121c7c48acb3d0e3513360cd85d5099a2ccc13e8914899b17542c085f1099a17bc1ee88a8983f25fc3914c15967a1ee2607c805167a205a499ca930e35066e0cd897b003623ec1ff8933050a2e4a4bec437078b16ac19283ef078924ce4bd8c0f0eca24cc4be85d50bae206c59e8808981f25ec2f0874b181e25f42ea85d70f1e2cf43c5497b92f6177c2f08790981f178428c8792957f0aac3b3497d803623ec1ff85ee91f71c9c2f0870c83372afc4be8c0f080e066c47d8ba18b822e8247dc40704f617ca0cdc19b0fb2170c47d497d84f6303c1ff80af12fa30443ab85c311f6066c19e4c118a3a0cf2607c01b14aa2b4a5f5c325128d2eb659b872492df0bf44b781ac967b16a459e4b8794561844309833096ff04c45024abf957e2dfc5c384070bee17cc2e085c317592f1628c8ba0975b101c5d1c4fb17430cf449444fb91f613ec4944b8780362b4c1fd8723170314642fb4b7f96fe2afc00d85a904fa1c24569872507f621e438f85111656241c38d4abf96fe2e0455f8aeb95d60ffc5c385c30be52e1e1ff80af11f617dc27d897c957f006c5698abf0e452e065bf801b04fa1c743938ad30e4a2e0428c898d086e2d3438d4b8184fa2cca5bfc5d316fe17cc1ff85d316fe17c400d8ad30a322cca5bfc01b0b5209f438487270e222b4c59987cd07f21c6c5bf8b3d0e3d2dfe3e683f90ba618843978333114a0e1430a80b916d32b2408c8a0496872cdc3b14b3d864a144426a4abf8a32006c38e87270e4a126c55f4b3b812a1d1a599c01b0e452bae1ff80af067a25f2569c7270bbe1c8255fcb370e352af6240864880b3112c02c45078b0e130c283455181fa1542556c481136d093e044824e954b0b9c122827080b311541fb805900220c6c42c49f787ee0cc451548718bb2116c43849658022004c364493b8ac224ae009817a86630cc41b6801100260c62466c2a50eed230e00880130d7523062ee846110e315a4451485d898217423fac58111d5179e12288c0866f16ac55e8adc849311ec1db83f708ae0f942538087066d030604380968097186c025408d97421e52025c2450ba1006e04680b70bce030419e8ac30096030414085e7011a006c2eb85d310e209241f6883f11990926438804b01820a042fb80c10a4a006c2e985ab10ba0fc44b48abe8183179c046801b0b820cf43cd80c10fea16ac54e801b009602342eb85d50b861d643f8880104ee0fd44b2404b811a006c2eb85d3016e012c19e893b07da09244958ac311861eea495c3fb003617ac1f6808d0bae174c4388137119a2ccc429c5bd0b862cea124c8531276006c2eb824910122de4495493b811a0cf402580b712762b0c42989f70095283e4ba87c093ef023400d85d710e22de43f8827b13cf25d4402493b809602341248821183e178c3cb817584f625d2025c08d00361704025833d02ea1e6e1fd879a82eb1fd400d85d70baa05d449d874e82eb006c2eb85d502ea21c24d6c029005a0f9a4c7c9970c92191c24189718b0a01920bacb79026e05d23fac01b0bae17542e98bdc832b0fec23d833d07c502360468195050214742fb83fb07da006c2eb85d30b7a16fc124897112fe1fd44094971811a0654140851d0bee0fec1f6885310ba26b4438485d8036175c4024195811a065428e87b707f6069442e4195832a2e4c0464195811a147400d85eb0bce06542c081b71649065600d85d70baa065248bcba5102d2176429801b0bae16ac438891710e2214c5bc885c90e3006c2eb85d510e12176429801b0bae1f8c3e386eb0f162d0c3ff48538036175c2ea85d30b5620645d288068bcf006c2eb85d5049216ac40d8ba51011023600d85bd0b7e012c04685e712fe214a41fc5bd0b862cf2046c08d0036175c2ea883f0bed023600d85d70baa16f4124808d01c2214c2c089e690a7006c2ea85d710b9))) (q (q (ReplayFast.packedGroup 6 0x2ac1a2874f15d61e041db848905620b243cc861501221af4125836308de13040b887bf0f7a0a5c4f4810f06722b52244c3450e9e2bac1ff80ab076e1e0404886bd09121e64262c609069d12261db846f09121efa1a7cc230dd10d161a78aeb068a131415f8aeb069e0d142628a4712021d12262c79516c61cb21a7caeb069e02ac3a582bf012a13ca244c5b3130a01821cfc2bf18490d3e57583ff01560e7c04a8ae7069e1d043e6874288df13141b1439f876e175c1cf8c1508de1e3c2448791091b1f343c944898c2a12c42868957181a02444ac88750d8511be30a83b70bae02444ac885d0d850e7e04a8a470e590d8e1258b32868b0254055c0ab0f722cac05587b907fe174c3e087cd0bde1efc284851f112e1ef212cc43905461cc209cc6e90dce18e404f81850ae6172a055c0ab0eb22d0c0558aeb07fe04e4236874b057e1d843e6833d07d2027c374413981560ffc09c81a78ebe1f343b0413981562bac3a583ff0ec21d6415f82ff027204942e986d30ea21d542f7851f0eba12c45db81a7086a08d42dd852103260d120d3c3ef0272049415f85210c76064c1a2839f092102ae055834f01562bac0d38b630f29069e0988a05127e0d8a055c3ff091a096439d846f08da02ac39986cf057e272c3958ae70912069c39f448982ee1aca237c259091a1cec15f8b370912272c3a280b905421caa12cc48d057e096429888070bfa260431c846f100e1f8c3e382bf15ce235c4c6852b087619a437386b9031615e2298c259091a14c415f89cb166e1dec38086ff0fb611b41ff80ab10462b9c40f85190d8220640d3c47107220afc1f783250a222b14373818b034d1b0626585d5097a1e8426f8177063114c6246825916e60afc4e5877b09122f7a12cc48d057e0ffc12c8349900a1f3442a880284b3271c238846f0722123415f80b7046a0a8c05c86090c7209644678903109e0d242dd83b3139a24521a4c5310af21b040318a04834f069c1a449c7891a0afc151848901711236575878b0e5a2bac60f82a30172290c55f44898c1218ea1ccc18f138d0c0615f82fe834f122c24483010436069c1cc43a190aa2032031c12500c50d3e15f8a4684b30084011825886930e845468025069e0d240d3839f06020d14246863a823f14cc08f4c29864a1dd260fcb370f29305615f82b90efd2bee57d8666981f180c5ce4bff878e0ec423a4beb961e1efa5f3c7c3012a2d8c3984aeb84fa2baa5ebcb3710310476542811d159f0bfc5678302975f0cf44324b71896214345584b3d853e1d22599c6150bb61742595cb370f852c8e2928ae883b30ebc2d881d907d50816476880e82db08140b64b2185fa0bfc10d813a960f0a7c3bd4ae3853e1dc2038c609046e281451a80f502760ae403882fc95a7119c5e04a8395060732567c21b1411047608e812d0cb12af614f877295570a7c3d24a71843600ec0d94429892a0dc4214866886670e141994a29842a06ba506cbff10dd0cce199872e936b150c2a486390d2b2a1434a497d97fe1a5431b497b8ba627424b9c131127d251e28889338a9623d248ac609121b08dc15c829091c329c4555488b8bb62dc2440c55313fd05be0b786488fe3118427d44ff841a06ba27dc01311010f1630b861900250e66012835084eb186455e416f890601920a9c1530286019200dc16f003613ec27f8399050624cc0b7839907fe0e64141801b09f613fc4aa8b030be6170c2ea827517ae1fc4510897d141909d617080af04e90e6600d84fb09fe222c17082770732258c2de82d88733006c27d888b04ee272438d84ff0e3a0f1441f839910862d1438f897d0e4a183c15488e0878b006c27d888b04ee272438d8b030be61c942ea8437078a1c7a27fc4ff15a625ec1ff8ba10be513ee486828307fe17dc28c851d12aa13ec6078760921b13ec00d871f122a272438d890d0a3a2cf4384490d9392243248ac01b128e006c27d82810e121c7c4b985d7122925ce2f783f9122913ee27d801b0a2a12f4435887917aa0a0c1408a290e4513ee00d84ff10d6272427d83fb07fe1c7438f871b12e625f43924973803613fc27d83ff15d2251e28c872289f7006c27f85f30bee170c2e08519166613ec3c985e11049177e41385e10f2916a641385df103d13fe141827711f50cde32283dd09fd066e30c84810c8905be19b819b003605bc2d4888b050a0ffc57a8bd713922c0c3f88a0d067a2b3c4be8a2091171c342f187208b5305bc28e8337033616a444588eb850a2c42445c51d00361c7c4458725113a1c6c4be871d08f6244c2de86450b021c8a44ec5d71645222e00d851d11620fb41fc8c2d0e35220600886c48b5305bc28e801b0baa21e447e891307f21c7438d85a9160e1c922d4c19b02de23f443c84bd0a3a006c3078c1e82df0cdc4da83ff02de16a4506889d0e2a2f5c61d8947064a2cac3f847158baa21b22d4c33d07fe2c0c4588509113a147c5eb8947064a1fc42d3c0c510c905be19b89b507fe05bc3a787c10a3223f42f787bd0bae30520b7c19b066e26d41ff816f0b4e1d8c3b085810a3223f42f7875d0b7a175c475875912fa1d6a2d3c9b507fe23f42d385a90b0214642f785bd0bae23ac3ff8b3d101516a660b8817101e251c23d8325100a0edc42480c512f1169e4da816f07fe269c38a820d0b4e18942d485410b02) (ReplayFast.packedGroup 6 0x1c8c203889b0a122a543a187230882121c0478015048e14cc2dcc21513960ac449282688af31d844118c190882121c40b8a95126614ce3bc87430fe61bec14f8071017111c622d863287fb101c5a543b387fa26ca06ec41307660372220c635077e0bdc06944118266199a179c02117e10966522869283e3005c302411f842a285a069c0ab01a61c443dd87b907e2047c5a087c283bb07e4275411f823e02ac06987bb0e221ee41f887c103ba1d3c2e98b4f0f020b243cc8615164609643e085250ba61eec1e6892d06421ef44628a5f0e5e137c58a8381097e06fc1d58bc90b3d0776069811f0c4202ac3dd87b90e220fc437187b5117a1cc4151879905920b2c16680e70cb219b40ee84270e222b2408c895e83bb27b40538440836b119c229812e823f034c05587110f761ee42e983f10f621ed451287c1023e1d3c2928b4f0f0208d4374809f014602840da84390e620a8c3cc86090522235431c80db0a6615e20dac3c7079a24b40ec83210f7a2314370833c823f0fc437187b101ce06d421c84350e620a8c3cc8609046e235431d863903ee047a0dac3f101ce289437187b5078e27b42dc85b10c7618e423888bd0e620a8c3cc829111aa036c0fb80eb8cee199a069c0ab01a603ac38d87ff100e213415c80b905820b0c3f187c70dd6282c5b1898d0e7610ec2158ae3023b2ddc0da40eb81a603ac08e881103ba0afc3c682b90172091415881f102662994181875b00da09ec52780ba83e32634221873d085e235c1bd82b901720b041618a7716ee2af20eec5fd0c720bfc17e88d7131a07c4099812106f614ac2178a7682c717f431c82ff150a299446b898d0242199c1bd852b085e19a208ec0d301d62de409b8a050172213415882bf0f2a091408e876304f609ac04f8918823b0b0c15f8b790fee1bfc1f881630e8a0474480891882c72de409b893f0ef628145ef40eb81562eb438e40d38156034c38d87ff026e201417987ff026e174c1508771127e1d645a78b1d0f15034e2e980ab08221c743e586ef101e03ac15582a10aca1cf450087a50c120ae411b88d505220bec06980d901aa08340b1875b0a4a2d3c2cf878d0ae6096c31e816108e61aac2f7865307da2e3a0b1c9110e3903ae38e880f0ba61dcc353873d14020ab4144861501d60afc3c68b4f127e1d6a075c5d3108e1d6c2928b4f0f1a08d437485ef04b60bec10883ed0146028437787cb0fce030c5c7803912ce19ac0c881630cf22034199880b0cc20c941d884d701ba0774075433394be0ccc39746a78e3a1bbc3e587e701ca0a8c36187a50c120ae411b88d5052207240e386a70f1a1ba4531810f07da226409989670cd60c9c33c88d90791226644c8b8f124d1a9e310880f0dde1f9c2e98b4f021e1d6c1f6821514960bec09084498cb619ac353867911b211241e348d987620ecc06d46c3901e039415187a50572182438e880b0ba61b0c50f875a8d8708dc40587cb0fce2d3c3c686e90cc20c942da83b109ae1534470444986ea103c22445b394020bfa208c5d3015610441f88137140a02e446c82bf05860a8415183030b6624640618a3d00da282433686c30e861cb4395893f169e1ca2480c66d0d8710e436148d9909a104243ac32b079910460558411057e1c3415c80b905420a8c3858707026224fc3f087088823104405582ab05421c1c5bf870e90bb119c22984fa882302ac3858a470e0e0a8c3878a430e12174c3918b4f08221c323f0c27b16461c8a361c9ed014d1ae6205863a862b28cc2394311862a0c441e487c68b67008437589190d9502ae2d980ab10ba209c57588130d861f143cb87e10efa224c313862b0f5e17fc30088750eca1ae41be829f0e8e04c407746b995b61fec3ef87030d711f863fd87df0e062ddc46c843b08562b6c3f048d996ee1fec3ef87030c4e18ac300854f10ea1d9410a8b528d731ae45a94875850a2534433485d8156202440983ef10b91ae610d86b890bb02ac2d98813104e2d0440447e198662d4a3d0c54b0c551b0e21e8b3a8d73084c53d45b395d602ac35c84050b6610143cb8765104a1f34410833d0d8330d429c46b981562bac40483ff0d720a1457a85f71726206c284889710411ae640986b905561d1c41287150fc11ae63b287970f8a1df436086b910351b0610a88f3167e208235cc71510491a4601d86548bf30ebc1a744e58bfa122611a82bf0b76139429040ab81560ffc1428975101e12244a880aa8b670a14279c5b30bb62b544328af5022612141af844f066a28aa244caeb09e61e2c24480ab050a0ffc3dc88070bfa277c1cf44f3891213cc59545798cf60a2a279c489166e0ffc055828515ea17e41f782bf148e02dc3a28819064a13cc14f85788bf32bac60f44f38fee1bfc15f877b09e62b122e5c28507fe279a2d9cc110bf112261ff848901560a14507448989120afc52380ab09120ffc14289750b660a8c3a145b3816e15e620880b889e72a4427944118c1208d415f8ac5052207ec31d808108222732298c2350d220e7a279c2fd15b6086410888d901491226055828515d60ffc4ba8792868b0a1457a40ab81561eec3ad8aeb0f1a0afc3e58345102217f45738b7311ae263431c852b06f62d5a1d0c80f0f9a0e821a2c0ab0f761d6c575878d07fe2b9c4fd410f8ba621b440740ab868a043c5f380aa821f)) (q (ReplayFast.packedGroup 6 0x1c8a3dbc71f0962255c2e3874d962618ca373c6c30dcd1ba61db89fc8dcf006c038871b0bae179400d80710e360e542eb87170e261b2c38f87230f9214444a387210e1612c44ab83af0b561c3c5cb84d38a2217f400d85bb09a62f0c414898b0a922932361c01b00e20fe438d46ad803601c2353c0e501391a560098a3e8d070fec581432d865a0f3208ec211023916ae00d8c0e83e3007c0f843998bc60e62298c01b0a6110a651e842883b316ac0ec467d80362e72330c5db0e9913ce1fc84f283e301a40f843998a1a0e62329c5dd13ed17d600d8bca8a43145458044b580361ba2244c01b0dcd11062ae867c88230fec52b4259884e0f2a059c02901660192096c12d060506fe2d8825882c706fc2d24071888201c4516816280e301c40b1852308822bdc411848902c601c42fe84110f260afc2908639030a15cc430881c882301c40b185230baa110413d8410891311040b18a2d00e2058c291844115ee01c422084b504f6208c3c985fd057e122225ac44102c61754038852308230fec2fa416380e211040b18411096a205a2fcc28512c512d62928af68823058c587844100e212d42fc83fb15ee304428e84110f2117e622080710ba62bdc4b1851d050a1c8225ac5d304f6258a208cac5013e0f9c1a7c3af1749058e03884410c6a058c2928411103217f42fc8815096a1e3c5f683fb122617041a745f98882104440c85fd0c6a194c3c78bed091312241fd85f88ca7110403884e502c510460b1841104661102208c07102c6149422085fd08222c3c27283fb122617044d6839f07e62a544d184270f221cb40cc8141095a129c1d4847d00c912d629287b6882312d42e0844100e22f642fe865308221c32329c44100e2139613d83fb12e912d622080710a4a244a239c6530e8510c6587881688230fec1cf416380e2110441188170bfa2c3c40e851d14aa1e4c15f83fb02732a3c09c413b82421042038c44100e228b4218407182761104038875d02c60fcc1928aff15ed058e09d844100e21c24203875d08621f340b144318ec204ee09d844100e200f41f98a1f07fa0efc51684730186046405b8621025210c439f447385462d4439f43fd807a0fcc05b8621077e0ff4061811902521d0c218c45f00110ff61518aa90e8504ee22080710ba610c451684e5080e242c3e684870cc21bdc3f787d3102a1e44288832511a60afc11a84d50b6a12d42598ac50a4213640c5813b08e61dda09dc325042a285c2a682fb007603dc09d83fd10dd1986573850f0aef225c3c744e5888210c4516844100e21c7c288832509aa12c44ee87208863110403885d30862023c391890b184110c62e987231216305c2438793102e0afc11a832509aa234c2da84b509662b1429084d9031610c43bc8473854202e41478291039a03f404086830cda0292218c18b064a1fcc37d82150a9a285c17d803b01ee04ec53c83fd88620f2a082c52103160afc17e863b0c72086c08289d4862b113439c408f87f621e2038c441011e01c4119c4870ff214da038c08f00e208cc2208a2d0629080e1b08202862b0fcc4d1842f087e1d543a885fd0882121c3ae83fd09c2262c32b897d0d5a0c521fec75d152a1ca43aa86d30bfa1d7c44a85770e920ff417f82fd024204cc415423380e2023c2208709080e08cc3ae85d510f2242c239874a8467110438484070bfa08cc3a584730a3217bc2e0839e88e70afc2208709080e1d7c19e84e5075e0f8c2368bb684671104384889b0a32058e587875e80e3023c03882330a3202dc22082f7143e11cc330816313c119861f98a3a88e728b43f54163943e110451686f302c60ae405c8245062700f41f9891105f21982119c313143e110451687eb04650c4e01e87d30a1e0c4a119c8150de611ca038c08f108217542e085fd08821a9c270807107f615d411983170a621e0a2bac3910ae908ce2fe8233073e1e3a119c5fd0882121c288832509b226342a48543085e1a544be86570c721ab411940718a321104243889b0d961c5c38f8a9500e222543838b9b01711a9e04788410baa170422082f7067a1a9c20388c51836251c36183e2918b110404788410baa1a9c2038ba08d4f1c8428786a69137101c13e85f691330a7c3bb484188820fec4898a570a12146428f844112c60fec17b86a71216306c4a3898d084e2104361c46d0d862602420c3e9018e129a361c2bf182a1d9c54a829f0e591a9e39088970e3d0ff615c8bde871709f42f940fb82420e2a047c823011e1d8437d87f30fae03ec0b187f30df61d8415f82c10586263421f842f07fa175428a88d70a8222b41908a6514120fcc01e866d152228e21fec7d70fe61bec3b0881714ca210207dc7f30df61d8422084870e462a54353853307fa09f43c980fb16e514ce3b08817112a14ca353c2b105720afc05c8793048a09f40cec26904d6067405480148aeb2dcc3c3408f90461d8404786fb0fe61f5c40e8ae70f2609f4391847382c611cc17c891088e7263421782c3058215d418181330cb61ac42fe8441090e11cc31b4661940625ba2bac98d087e15d42fe830302662a9c59a45b98b6a13aa047c761011e308207dca8505fe03ec590408f8ec2207404788230df61fcc3eb850f0b7202e415c81628b732a543a182450b72194e14f87788af31cfc14f8774811f1d8441185790882) (ReplayFast.packedGroup 6 0x8416042c380420fe42eb863505620ae405c8245058204e419e84e10fb215d45b18729112a2cf2160c3b707f2175c29884b10a162a1a010c63500420b0409c833d019625142fe801b109a203c39e851909a6268454042c1876e0fe42fe801b145e175c0658511062e0c8c24389450bfa006c1df840b0d2202e41a4898d09661ae434c402187f20edc06582b90172008400d85a70bae0fe41db8511062e00f416082c3081e2d441fa86ef0811103e2eb83f9076e144418b8947088e04dc181821b17d21b5c14f86ce80430ae405c80cb0bfa006c2eb8511062e28bc0104317862e2a1a010c511007a0c8c205812911ea150c05d8021081d102e28889470bae11cc0e9840b0e8212c454345ab8ace16922d3c5fd145d15d63ad880d04f6252a274c39309d114c620085d70a62074c5a7875e8a631d843ec881c89cb074c40b44d381261b22223c9470ee60a7c39e440f90be086c4148b34881711644ab84b1113110262d3898c865311640f5c3d901260c620ecc2870be5074e2eb84010f9104e62eb83f9076e2cb2027c63505ee006c0698071100e2004027875903a6200c28e8a550f160afc1fd85fd003604e20e9c01b00e21d6440284b10bfa006c038863505ee034c0e9878b07f614c20e9c01b0c6a0bdc27280d2809f006c0388801100a032c3e387e30dd607644018519131a013c2d385aa809f0c8c40285fd128e1dc43e387e3003618d417b80d3090e013c29481d30d3202e4207890c809f006c31a82f701a6121c3f187c70a220c8c34888050bfa251c3b8804f09b215042a186990812102c36c85750c6d013e39d84270f8e1f8c375848706420ca402781eb08121b620f5c699088e12cc11c86a2809f0e942b3804e83b3006c0388801064618d417b80d3100a14442fe87c70fc61bac24384e109620cf44c684270ff20fb40ec869103d507663e387e30dd6134c3d585a7013e07623fcc01b00e21bac3f187c71002263421384b1064618d417b80d3100a144401e85fd090e2d4434883fb03d707ac5e1823883d71f8c375801b0c6a0bdc0698acf023203ec25684a703d60ea423e887e8473006c11c47ab807a1e9e09480ba8d2323d44c68543081a1a62191c5110646152426c45f9830a1222096c21b025917962fe801b11ae189c414863906f614ac4e586b48b4f0b041618433088a262c53f8829025a21ba2bac3a5152d136e11b80b8899b143444b43498c1219f2065c0cb0692179426682f70c6a175c373886d05ee18d43738879103913362f283490c6a0bdc37384e1067a169a0cec3d909b61742082c5c70c3a187c19883d881970bdc31a85e50dce04140658819033a1d740d3c2851605067606585e50c6a0bdc08288190dce067440a87cd102d06762f28349033a032e08285e50196006c31a82f701562f6414284cd1045032e2f28349020a18d417b86e70196212c2ba81a70ec515d617b86350dce006c31a82f70156175c2ba80b9182a182411b8a6d05220a3c34887c9103e1e4422b8489096a020407e8511030e006c48185d70f921fbc11b88a10bf11a4611b828f0522006c53688a10bae208c3f9879308ae122425a8903030e020407e8c170bf317e4259869103661b6e10a821b15051a4601a86908aeb006c31a82f70156175c2ba84110b4d15d641184570c2a14ce1db8660819704142f28349003618d417b80ab0bae1b9c258884b0a661d843b1857501961e9c2b28b08819718443098935051a032c51345f98cfa0ebc4ab457588ae18543d385410ac6155414683b916ca135a299c2f70962006c31a80ab0bae1b9c28685750bf2143425888550f2a14cc22b80b912ae18241d7867c8bf321543c945758bae0afc60a87930a671e5430a84570f4e255c2b18555077227fa082c5e5020a14cc00d863505ee02ac5ec88168a6717941a48105003618d417b80ab17b2024444a877902e60052082c5e5069218d417b85d70dce041429988150f92205a299c75d033b175c17b86350dce13841c58c1a820b17941a4863505ee175c3738575033a1f24425875f0f221bdc3f78104833b1d8400d863505ee02ac3f987d70df62074082879304fa067429985ab8bfa006c46b8829136914ce2438532833b0ac415c87ab048a06722bac5e5069218d417b86e7109615d4374874a8aeb12c45b8850d15ce17941a4863505ee212c2eb86e70ece0e544ab83af0b5602e436d8783003615d41d7829f09a61cb22d3c5a713910d2617b86350bca006c0558071069228b44024349803601c417b86350dce1fe43c580ab1002210440385d3069217e43ac4349857e006c03883489083006c03887f90f161f8c375863505ee02ac4308841020b17f415f801b1316041425a4861803601c431a82f701562b9c420c75917b220123fcc01b00e209f431a82f7015620145c08ba112151b9e20386c3803602aa2f2c6c30bca1c2400d80710e36175c37385ee8f6f0edc57b8c11162d1ba62fe801b076e0e7a373c5250e45179617b81a50d861b9c39285e5050e1ba45a487228dd3179438682bf003601c438d86e908ae119438e8a470e0d1ba63db88408bcb1ba400d80710e36175c2f246e98ff2218400d80710e3618d439087b7089e0cf437447b78e3e143400d80710e36175c3db4861803601c438d85d70bde14242f2801b00e21c6c2eb84570f6e210639087f98f9a))))) (q (q (q (ReplayFast.packedGroup 6 0x191c2b98581103e0d041a384ee8b531e94159878c8b4f158c23388a28a9f0db42a7457587620f1a2a7c0110d2914f616c8810885310a433343138c1e186c3d641eb87e600841898b79102607ac298c82509eb0fec01083bf145a05d407041eb80420c4c5bc88130fbe1fec381879705760af44128a2d03d6206a269c3a50b4a1504211c32516362e920f5c1eb04810c4e21184d309ea17245bc82b1101e13ac189875a89eb134c21182b116f21bc41df80b704c2191c2c0857f0c92263c275880d09021d6c4b284f109e60d2410a850f128513ce1d3822b0b5513c628f85ac89d7149413d8b4f09cb214c2fb44d385620ff42e385bd091912e607c8c26891b11ec489879b0c9613dc19e44238562108c15984c5016e1e4c16c85bd08221022211c423098a0af415d80b90c360ac424686010bfe0efc05b82610c92191c2bf858516f21bc4240848312ca01941b7806714ed1236211848d09890d0e00d80c3017a094c05083430b6a12e45658752868713c41a184ea898b2de43c6448d884602e430d82b105760af405b82f7077e09845bc87e70de21f2c37786490c8e18942bf85850a821204241896500ca0e9c033844704820a1c476880a88bb186c16c4447844614942d244238172186c1fec2b105b10e8e23d864b07fa160401483a287fb0e9422e83fc88130fec5af43fd8c9612a42c28140874711ec2e38c06873f1924323847f12e10e6e211887283ab14f40ea434985b21dca120c241131621bc21f85490c550c5e3a3873d0e861fd43a042438486072446a430180da20aa15fc613089a297a15ccaf90c71096e00586c4849b2e5c385411d945e19a4354897c81a7096c12e81930322259a035c2ff05fa048408e404f80d603ba010c0cb016e008402780d301e20fe431a84f304f6093415c80b90c12213400d83b7073e1e32078c3f90ba6258c13d87b681a7013c01082f7088e178403880d315ee1494402404f81e2008406580b70c6a0bdc02783f9057e0c0418b80b90ba621b4509430187f2123215fc3f90ba62bdc22b8a2b170e2bca027c0f105ee013c516834881e3032c010824d057e03c43ad8137128a0e6c39440f1816e0fec00d807101e21d6215fc021019602dc31a82f7057e0c041d183f913921f34143833d02710e8e18082f70693006c069430180420afc06580b707f62bdc3e68509003601c407880cb049a008401e83010172182440086eb0fc6200c11b84b110720d2446a8291036213542978083082605845b74301807a006c0388801023e0c0215fc0cb00420afc1d18a1301710e8e05b863505ee0e8c3fe42bf8042032c05b83fb081202e415f80f1876e2adc22b8661129e03c45be8096857f121c1fe82be88e7174c237c40110d90ca61518a0081a718d406942bf8c4202dc503841516d10ae615185b2849b008406580b70c6a0ae415f80b908e60ca422383b7062e2d6c19e84bd08de2ccc126831a8653032c01082b9017211cc05b863505ee0ca41fc8317091b0a1c5a5840b867a2d6a18bc3b707f218541228b33097a0cf42058457062d11ce30a82bf016e18d4204844707f20edc44584f304f62c64246833c888f18d417b801b01a601c4341827b0f15103e3c58b4f10091026194863505ee02dc1d1c61507f20edc44585d3139217bc143824502722ccc27a833c8653006c03882a30eb21cec094893f06030a843b8424b885607620f5c039149107662a785470d390416332869f074500860658635004204140f581d9049602e415c8b470bbe1e54038880707f20edc262424b902204dc12583010f29092e2ea89870495076608281eb0042032c0ec8a1101710b06426881083b3175405b863505ee0b042ef8071100e0fe40ec42c18baa092c28a86ad12ba201a125c6350b5201c440383f9081507ae11981058042032c160832903d6041405c82b9168e213420441058baa02dc5a383f9076e2d6c19e84bd08121ba45b1872d020a092c2e841058c3a2fd4082440987f21ba43c641eb86520b0401080cb0812103c05c83b7135a0edc15c8a07109a0bf43ad82150baa1cf43b98177131a109c0f5440f8baa02dc17b81d90c6a21e4205c3b7135a09142ea833d10ca2b544fe80870832187c51585d109820c62204c3f905810ca616080210652100443c424b849a092c18d43298042175416084010652148c3ab80cb016e0cf419a439585ee0aba19ac40116310ca61608021066a02e42ea840110da0ae426587610fe61f5c52187790bca1d0c1db89ad02ee0ca219ac2c10802008406580b705ee0cd41438b49169630843b04335880221e42ea8401048a0cf41ca8105062f0edc47486ed0ca50b0631a82f705820b0e00d80d285830084516804f803601c440240218196013c01082c10ec60b0c40888a717b50b0e010823285830084065803d0466204409b83f5140a2d4405c87450606085458342338466208a010c04f07f21ba4010878f0582229c3ae42c1819600841608b1f10150b0602783f900421fac3e785d70582179439f845914560cd44e58775053e02e440b8a050232289a160c0cb09ca00f41fc8815067a143c43281b3013e0be405d4021809e0fe406586e9016e00845ad82c10f1a2d8c396884d07f21ba460a829f112a1d9a160c5d708221e4a010c04f07f2032c2eb863500420b0c1608139067a1f6453342c1809e) (q (ReplayFast.packedGroup 6 0xb641758a19089a0eec14a842480d3158c2384033806604a40344033800203ac019884d0e7900ce0468033054603ac05c823704a2188400083bf07e603ec50a8311084e0f1c34983b10522154448c80bd0fce0aac3b981210266037a07dc3f305460aac05c823704a2000407d8779101e04dc48c8a25108e15443b08291168e16c448b40fb846e0944000802115ba2d3c5c18137123228942a882910b620f246148847177903ae019808d01d603ec22d844d0e72023423d887b0b0e075207dc021120a064416c847b07f61f74016899700f6129206fc23701be0a3c14881c7089103ae04680210066241422f819105b21f7401680ea81bf182c30681be8067006c04680010042037c39987370e5a1d0c11a8489030a03ec09d873d0e8200cc56b40df811a037c229842705ee0004010890503de006c1f981f10f26203c3eb87f3046a2b5c58f80330ec2207428e83cd125a0c840e488ad102d07c62298467054626dc2bf855503e1058621a887481bf02341518233003602e45368021120a0aac17b800103de037c1f98793101e1f5c3f98779096a028c0508489026e2b5c51282fb171e01b41088967172219ac0b083750cf226e20f8ca8b0c8e120c0f84239813e17d206fc2a31146169c2aa89b703360eec24084250b0a192406f82f083df117c084c2a311460b6423d81ef021221ec10582f0846708d411b877e83df0b6423d883b10f612a42c981ee83e320ec1788201075616820f7c3830759072652089f10aaa205a082c10905e103ee2438905062e11ec54580fb0e7e25042a0863308b60c5207dc871057e1ce2046c001011a08cc160408d877e02dc04681eb04c20efc5bc8b4f0eb613c42f783ed16f21bbc3f387cb0002268c53282ff05fa10bc21f8121041a084c07d886f020a17fc31285410a5a167c2c0880d007a143c1a983c3039107ae00082ff02320fcc4d184270fb9075619e819083930c9c11c41938a322f942f8419192c60fec61f40eb829e265a046c08d01d600041df80b7098a12240c2826102771f2428c85810a0a14041ee89d681d70bdc05b896307f62b3414340a792c62db4143408d80020234037c4c507e60064510880d0f961f9c3778235096a028c05080330912030c0c8819302661d4c193806e811b0cf405b840880df0f3421f810506a6138c1a5406980020bfa019c0390066034a023c7c90a3216045d58b5c80332134000c019000200840f585d3104d00660008021003207ac41383bf008e20945a7855d01c1011e02383f1026e008400081eb104e241400c82510c66109c4f68919018612e4053866d0d1601a416981ef141501a64f680a70cda1aac15a8bff00dd011e0108001003214c44094019800200840f588270ba60084000879703d6209c159801910260fc409b82bd05762b5c0238541104a1574211881a808f1ebc48287fb0e0618cc15184270e8e0f1c07680ef01ba01a40754019804200043cb82b30f5e0af415d82f703d6209c05b82a30e8e04a4489896307f60a1c56685231042206c1f98941018615041518747120a18cc150842708b611343be83c701de2f041d8804700d214a453d4001856202341a181d501720ad415b81f105f204dc099812904a22e8c01089050c92174c16c848109061bbc3f38a0102760aac33b834907e61bc43f386ef0002259429a839d0c6602fc21389ed078e0f344dc801903921d4a000c36f06e2119c05f88a305e61504000860503c907c60ea80b9056e0ad41a1825100420ac404689050c9211b42e983bf06520fc456b8919142a0c4403784270872228c4e782b1174614d42a080b908da174c24089f1148207c400880130ade237427586bb10721a6a0f8c1f113e501be4f68493071a01bc17941f186de0adc15a82f703ae0ab407285a708ce1fcc45181f10a820dc40f1806d039610a2194c3f30042241416c80c30652203a1cec5350b1218cc032842700ce27b4179437181ca0dbc23381f1115e228a194c4eb007a1d6a0eac2b1011a0d0c1b881d5004224141948919013e179c13d823b92221d820eac021120a192424184810ba6091415082a31746237427585850afe153c2b186331232027c55281d5034208ec007841e86e30084158808d120a0d0c19482d9101e13ac488875a8687023401082b1120a19245d1834301720acc16c8481090616a409b87930dba174c2c2857f00ca26dc1d3856312220dc21a1c08d07e6008415889050c9211b45d1832906861b7416c848109061e34151872d0872124c3c9839d0afe27fc2b188bd06e3111c3a5432985b20ca21a1c3f306850d1e45285690dc10d0e1818235003623dc15e82bb00420ac404689050c9211b42e983bf0622030c0368343144a218c51e849506e221bc213852911460a8c24087430ac61ce21a1c3470606030c03682bd05760ac40468ba30ae60d0c1cbc80d11ba203a1a3c2b1011a00844f1434185660e5a046c08d03d6171c2de82b1068e04dc1a04347891a20421a0c1eb0562023418982b30f2a0d1c411426b88f625e2046c26b03d60d04046434789d624443b1426b856207ac29e813706821e5441187010a6e13ac4c786490c8e0f7c3b184810afe09ac49f8a610bda13cc3bd434183d60ac429e83f1057a0aec01081eb0fee1bfc00d82b10a7a04dc48c8a2515ae0c0c129806d0cb61ac423a84991046) (ReplayFast.packedGroup 6 0x24c23787ba8127006c37187b50f620fd44af88bd01ce048c39880930d7a13040bb81690ed608743e2871507ae0f3c26f855f01f108762fe88d7131a2ddc1bd842b0916283210cc3f9145508461af836b0ae107562888ab082cb08543b040f9878a0592018c0f9006106561c986bf0af505c6007817107360a5a0c9c2bb04220bf2084c3f708f60edc1f28193094a041c0844047808e029c0008759016e1d840ca80f0808f029c01c81d5114e075405b804683ab00042e982ab05ee20142b28525169e2dd415088a311560e0425184690756056e41d841c814f07543b081d50432029c10e80b90bae00e40eb80fb067a07c43ad83f502b5087610c81d5014e175c1db804b043a1d84173861b01f6191c2bf8844843b075405383f90e2a1d8210cc1d5014e0bdc05b82d282b704dc061801f147a056c17f41d5814e229c090c0a7016e2272053c0a7000202dc3ac81210ffe04dc17f82b109d62012090ca55067a2b0a053c001100e00043ac878b0f8e1bac3f180b7014e04dc50582ff05620acc10e80b900ce201430d86490c8e120c2c2887e814f1e2c17b87ff158611ec016882f014e12d42e0812083270fdc4e1415b856e0ad41818301018500e60ad8039139209ec0c987630ec2065630789c904f60edc1fc85d701f61c5419e866110ca11842278267051a15fc5d141938072056c4e4827b07f21d843a485d70e2a1d742a5832882b7000401c875904a2056c2e9840e82b7000401c87590ee22d1c4008219032504a607f876c821301ec0ad4039807200043ac80b70ec203c62eb80bd87f21f242054039832a042405e85d3000200e40ea878a81d7230430786350aba07bc5e98c38807302dc01c804787f222c46088b5a807302dc17b800101e2121c2e981290c1e1f8c3e388050a4a17c402383f5003608d4401833d01d62004258850b007103ae31a81ef01d6106c20e841907d60ac418b40f18ba60a541fc80f116ea203a14ac60f100a02343ff40bd8ba6000439d82950e8500e65e180c309aa00e419f80d3017a094c36f4317813e12d218ac3f90ffd06561ca8109800204240ca83150eb2119418b81828653043407d875e862f18d427343158ba6094413d8b47169e2ba42e98b0b0c1e000420784650c66150440b810d0edd06560848001032a1dc43a485d704f6210c3bc4195821200040ca87590ec6175c18a875d0a9620b43b080b90c3609141fc83b701f6174461d84af11fe21a218ac76100021d6417cc3f90e290656084800104f606545a382190bae210c4c888228433201c2a58800832b042410c827b032a126a160c46308a2259210cc10900022d1c4008193800229540868802821300040c9860f02121dc43b3874908ca0a8c05c82b3057e00043b88523037e21343b941098002064c307862101ca04243c587e9057e07bc3c9410983260424232821905810b4e14389c88583119430782bf87f214ca10cc1ef0ec2148c1fc88b0821300040c9860f0ba61f8c3e38759003608d4084813706820bec4028219008e2dd440183ed171e034a084c0010ba6183c07282f7082a04243ff426190760eb20f7c60f14bd064e0c9874b00021e2c2eb81d5852a1e4a0c9c19300021dc42eb874907f22dd43bc4193832607543b18001100e175c14a882283ab04dc17f826103de175c1fc8b7503a907be3aa87510da607ba0eaca0b0fae1fcc37d81d484c300043f186eb0f8e07be50581d5843208720c9c00105ee02dc0c981d50002098440381ef10210986000811904c21dc43b984590fb90a56292895c84c3000413087ff0bae0fe40ca85ee84c309840ca81be84c3046400080b715860fec3ee8c110bde109c2ea87a1100107c61fb8aba83df06fc292882283d7152c086419380020bdc05b8193017207540f585a905fd07ae0f581bf0a4a06543bc41eb800224e43c5419380020bdc05b819303ab1d643ad82871269064e30d800103261dc43bc87730a4a06fa0c9c001032a064c5a687fe837f175c57e41958a1214942918823102e264447a419387fa0bfa0b1c19705da09c2070c595094900ce52889f30aaa1de200cc3bb09020f92000c021006620940108033000200644094001800200cc27a4001804200cc00080e1109a204a070c03300420efc51680e1006600840008797096a027c1df81630b8225e423e8477145a206c24481850a4a064c38282230d0e134c5e04193804200cc0008797096a027c1df81630b820fec19e83e682c728b4489852501c101ae50f874a806701ac019800102c6174c160416380d600cc0c884cb00020efc0b181930ba629545ee41938b8206520c8c5d30baa20620b1c47b0b8201bc25a8121813e25e2037c5d30f2901ae1df80b700d607ac130406b82c601ac01985bd0b7e000428c85810a020cdc32381850bee099424484c480d700cc2ea81910b7a01bc5bc86f1101a263c5c4843f085e019c37787e70f9600cc2ea800105fe0bf403581210a1612c400d86ef0fce2e0c0d28769105501be000806e83232de44054163806617042de87f5032904ce2e08c0681f714640c987c9027616042f883dd04ca192a023c5190f9204ec2c0897b008e06f40cd833718121734261854e81d72b74234855d0702058a06fc997073d023616c847b10f6082c54587f500d202341788111067a0fac2e783bb0a9d0236034847b1516))) (q (q (ReplayFast.packedGroup 6 0x1c8401a880d0f7e000401088031042037c22a844b1186021c40e40df903a1efc0108821006a203437c81a50e4200044018935050e0e1c084814f132e2e340a0817511860e8c06f4109806a203439087bf0002200c010810910410e1e3df8021104200d43ee880c86f7183c170864885b3174c58642b5856e0ad457d8892847310dc1f789a281af25543df4035903a035c11c875f05b21d0401a87bf117a24c4390895510050b6601a87bf0552207c01a87bf119a035c11c89470ebd08e601a87bf0502035c5918843103e175c4bb880282df22ec0b741e98baa147c50e40d781ae1d040f48803006a1efc154881f0536302c3d441e981ae1d0404a88150a3e00d43df85dd143a102a0b1c2370525035e40a80350f7e035c3af812d850223b206bc0350f7e22f42ea89210e4100ee1418866806b008441081e90e8204c41bd880305b21d7c01a88150e2a0fb4202890f0e4100d6010882106f6200c16c875f03d21d04098895f0e42212c3c8840518760cf43f787d30dee00d43bb8239103e0bfc4c58829064604b456d82bb10dd00d6098821502c614ec0d981af05f600ec01a81f9057a1954437842d01ae03b211cc2a110ca08e43d4437b870e0dec40a438780020334390437b83d224c43a041e983d21ea41c3881f06f6302c4014387870e0dec40180010e420ffc458438786f6200c28f876f102a1d7c1f7867e86f70254010882105b21d7c58f872083d30dec04a802110420dec16c875f0e420a7c0f4877685b306944a882d886f7200c000872106f61d7c3b788ea86f7200c00087210546207c5aa8815019b23b4066871486f310dc248408581aa02121bac1a9017d0dc630185fd0f520b6c41043638c660d262a084d8868b0084023882085e710dc3d042d9808e1c82125c62704961892117c8d11769079600d83bb07c623a424080aa836f06dc0f2895505060b3411742578506095c2fb8ab5019202b4112830e858714642c08834845f1d643c583ff0bee17cc28c85c110060cf4444853884470a0c58841e592aa20120dbc9550b9506d62a58a9882ff185c5d4864680b3175c23d82d91456185c02c41758c2e2ae20b5c36d0026004418c831d07b1058e2a681e506f21362075c001016e011c40482cb0ec9031610a8a1a81330ebc1f3408b8b022eca044c5d30a3e03ac38a408788f62a2a03fc0930f8202243de851f0baa01fc38a80cd0be101fe06287bb0f720fbc04487bd0baa1f04476807f0e9e026404e82c30116021c0b183eb067a06dc09d41638f7217543e084830902058c3e184410b4e05fa0b1c7c10dca088c28f85d5086e0f3434983210c52150422384df0b3e12fc2c2812f074e019203fc7c101121ef403f81a50a3e17540da407f818a1eec3dc83ef0f8202243de85d50f6a09445a388ed0e9e09f41618711013203ec01e807f0f7e143c4af80e7017e048c179818d036102260b581750f820b3438880c50f761ee437280990586287c04480870e9e14945a7827b14aa058c27585d3026622a42f386430f8608bc3cc859f086e0cde301899482eb03143e081750a4a0cdc3df833d0962142c4758b5b120e1ee219bc0c50f820cdc16183438bae2cba19bc7c1018a05d40cc87bb0b020cdc0cd80f10f720d0c1ee87cd12ee1f0a1a1c7c10b0214945458645025e17142de8c09043a06f42f843378f821604292878111be2cc415885f88333149447541758f021f043a783410f7e14640ba858103320ffc3e48b250b7a0ca60c281d38c8e0ac424441998f820ca407887b882eb1b0c11382c2818b1f043d883370f7a06645ec84070e9e006c28881750f020d043df87cd1702074c3e487c3018a1ee42de85c1064a232c26c84d50a5a15242d783e50fea11b44be87c48683144425889e911de0cfe19f84d482eb101c42581750f71066604987b90e220cdc3de8a1f0e9e0264043808b013a0fcc3e08525064a1b941fd891307ca0f9c23e833d0332050403283a90d2e0f3219bca2d0f8105d63e081750e9e287c388889b0a322faa194c711143e1d3a161c2c30f890b3613e83ff0be617dc2e08bc4844f0a1c24d4181838a089c0c04101859a0a44080863a83f707ec1c38b8c85a7113c3f842cb914e227214ac61911cd07ee23c887a83ef175c5a741b5850e17c20bfc5d914ba18cc0da84bf10a2147c3e0417380422024000872681f30ffc1a240938f8203e40b9816b0f7a147c2eb80930f8607ec0bf86110c260cc4397417f83f6171430786110c26080c097417382d61ef4202871482d703e4265817f03062df43a785d7052a1d3c00d863502d602ac20087c103a6104448587bf0d821e020b5c097055607dc3e040f9859605ac0b980f9012a0b4a180c40516050b4e15782ad076e0d8a165c6bd012203e62eb80f883f7157431983d510d901b603681b083ef1f0c0af81d70e9e1b8c3da87b101ca025414f87110f3207ec4c6898b105a0dec0fb41fb81ca1eec00d83bf0f6a1ec44c6898b105a0dec34c840d181e12c40e987be83ef006c2fe823703ee07ec215865706b21a7433c8685039a196c1498037026a036c04080ba83ef0b2c14781f70c710a5614a80970f820a5e20288490f9203145d742958f8a075c3e086e30f6a02543888511007a06cc0d881ed0d120fb41fa87c90f760cf40f8421d8a361ada07cc7c1169e03c2049c74f0e22) (ReplayFast.packedGroup 6 0x5ac1f6802d8802248c364402b816e1e22014c93d07cd009e236863c80331614171864a801b110c311400b8282021c005800d00a61b1402d8283001a002c00d802701561a6c01d802d00520ffc00c83e706da171c00a8069005a00ac214818f0afe074a02dc00d0016014c36283ff00ea247a029c00d0016014c02e805b10fe1a6c04d8a1f0d5d026e005800d0d3601a4128802d08a200f44778068804f0fec006800b004e069407086bd04da026c4a886c481c305f4013c06904a2017402d8053005a009c006802900161a6c070888f0d8a005451686af143e2d6c43f40e1801a002c070414183021bf206fc4e10281022e27080de806b022c01a446793a200d2047c08f0069087610e803485870b0c01a44638d6e00d2099c4e1026504ee09d8034868f0d1c01a40fb81f600d222ec7c900690cce199803488a327e401a444992f600d2220c4e10a2d10fe2708c3a885f138449b442d915a00d2214c507006905b6270816c884b25fc01a441f94aa00d220dc6870069105629080348823237401a440d8e5e00d2205cb0b006907060e0803488132d8401a43fd969600d21fbcb250069080e270820287d72abc01a43d9935e00d21ebc7cd00690f5647e8034879f21e401a43c389fa00d21ddc58300690ece27c8034875b162c01a43a38b0e00d21cfc57d00690e7627b80348737145401a427f89c209fa1cac51b00690e1e28e8034834313840d0437189c216320d1c4e103450dae280803486c3140c01a43458b0200d21a1c4e109910cf62618034866b12f401a42ff89c20cf216bc51300690abe28c8034852b21ac01a40e18d7a008407086a082fb0a0403a89628077003401d86fd0302157c2b3817c84e3175c10c403b80761bf2136c00d0016008402386a08137003400586d1004e00a400086cd050a033c0a5809a84b70a0c2ea891e83f70ac442a41c385b6186c323403b807606040fd86d48303003400581c303021af4010870483f71424016802b0a1e144437c8adf0de900ee02e805b00a607ec12d887f04da00d438280210dca070c36a806904e200ec28f83410de909b6029805d00b6096c1a1887e84b707ec38280210dca070c36a800d005a00ac13686f90a32140c2df84bd13a21bd41418a1f04b509b60fd870500421b941b0805d09c2163c0e186d500d2063c1a084ff0b321bd20fdc06904a200b40c086d516c200d40fd826d050623b437a834100d109b600681810daa01a4016825116c200d4046825a83f7003400586bd005a01a4128818116c200d402e805b00a607ec37a871507fe09b20fdc00d001612c404381fa84e301a4128802d16b509b612d800101e221fa0fdc9070da106060158027001a002c0d2852503861af402386cd050a23b40c041c38a4a00ac013828110f906fe140897481e70a0442140e1805a00a45ac40d7885e15d203ac02d005201d2046c03d137d01d62e083e680d3021c03480d700e901a6006800b0d7a008403a800d00161a8430786bd0dba017402d80530ba6023413e827b04b61b54000887f00d21b2409b82ff127e0ac434786470dfa15942bf863317a611841b6406980a6017402d800110fe003400586a10c1e06fc03486fc811b01d42e986dd00ba016c02980e10de2023449a887e81c3003400586bd0dfa1b74014802b04de0ac403a800d0016174c5a786d513961a3c1558a470d65035e15489a8811b00ac00680291216096c00086e504ee0b84137406988ae176c451840100d203842aa836c80eb01d438086030dba00b4006800b010e1b4404686bd00021b3401086a115261bc423d83b2811b006c36e802d005600a413b826d04de173c15882e107d62a3c3824087805a00a41fc886480eb1b7402e805b00a600ac0148989048a2a94382827105aa003400580210d7900d604687bf010e00d403a85d305062a7a03ac08700ea200c04680d680eb207c03a80f30f52180c0438035101a02343df8bfb0c4a26f43a082a5103a1ddc28f854b102903ce0438035101a02343df8bfb05060efc0ab86f9053603cc18782d700ee266444740f38b36207203ac81f010e00d4406808d0f7e2fec14183bf03f6055c25684ab084e03cc157830f052a070c03a82eb82260102157c08d0f7e0dc431340f3806a2034043808d0f7e055c0fd84ad01e6223a14ac08d0f7e1be4112881c83f7021c01a840710190236046829510290236046881f03f61ea43018237010e1fbc37b82af05d61d7c61d88f50a86212c07a8a350f220acc17e8489051e061c36d42eb855e254404342af9006021c01a880d055e2f6440e42af811a207c0fd87a90c0608dc3f787d30dee1d7c61d80f5146a29c412041fb83f6008441041fb810e00d4406881d17b2186c40e8035101a021c0fd814b011a207c37c8295102a101c61d8899133a109c39a88c7073d0a5640e80cd010d07ee14a82f7011a0abc0438035101a1be4010840710420bac463881d006a203404381550df226ec1d481fb0e6a269432184790712230a14ac035101a008422e882083f7055446d40e188960a5423c80e0829f0ee4330414186d607ea046c81d004220843078035101a0bdc04385d312160232084c22113dd037e105858e810f021c3af8721068a1efc1408035101a0fec6184087810e00d4406833d01be200c5f0833481bf1c8440e8035101a287c5168814810f)) (q (ReplayFast.packedGroup 6 0x81401e87bb062a0edc4e4813904320f9c04f826304ce02ec0bf82c1140100be407820f00721cf43ff802f155607fc3dd813f0eb60a24055822104fa0c22110c13f0eb623b4266880a815700bc0eb8aa3005e006c11080ab05ba08961a282af0b7e16f41b584250c8e07042fb826505e10886157805704420eec2d18c090755083e01c87ff005e075c38e8001041d00e63ff82250e3a0c641f98038863b0fac0078028863304fc28f8b8280730c7418c87ff0072089438e802f00021eec114801b027e1d6c1b68bd50ac21e342cf818f0ae616e45e7436d8ffe04fc5c1431d8ffe089438e80010f7604fc01782af063a2e0a18cc7ff0072110c112871d00021eec017850906320c74405800d099e0f3218ec5d5066a2d9a18cc13f0a1e1d6a112c03908860ffc09f875b0e2a202c28883ff0e2a2bc4405420f95461eea0ffcaa1005d04fe09f87bb050207fc1f685f70a4a203a0ffc13f0f761c64405828103fe1cf401c89c90ffe110c48d42019732002a0ffc02f027e0a943dd413f86321c740cc880e823f0d9c1ec81ff13e900be08f802f0f1a1dcc407884b0ffe00e413e88ed1016152c192810d083e27943ad412d8baa0d6a08fc773005e203c38e812d023e23b453480010629047e3c6813f0072202c2a5871d023e1d6c086841e823f202c01e85ad0bae287408f87ba827f00e428f813e825b00e438a812d027f202c29282af16e21d6a096c5ef0bee175c1008a68805f1dcc09f880f007204b43ad802f041e147c1578b71101500be096875b005e0ac4128801b0f7602ac2d482150c3608941b2420f844600ba096c199005f1c74017820f063204b43dd420f8e3a1d6c18e87ff000200e43f387cb0dde0fcc488803d0062035c05f8253035a085c107865b027a0764006431d8eb61c7401e88ef045f0fe41e7402f84a203c4405871d00720ac42a58b8500720c6429287bb050208b42fb830f07da046418e87ff001a030c39e802f045e029a18ec5d7021a0c721b4c2810be10d9e16b833508c504fe2448185046a1dcc09f80211026203c1b3875b109e0d1415783f706d60ffc19a836c86cf00e418c85250e3a03e41428849101617c42fb87ff0a9616fc2de8441084904fe3b980390f760d9c405854b06d204343dd828106ce202c01c854b04a20e1c588871d027e108c3ff436d84a21c7407885ac86d31dcc1b3880b00721d6c5b88369055e203a1b4c36904461c721b4c75b170616b418a87ec86cf08d424481850e321d6c427839b066a0dac1b38813068a203a1b3c235109e0e6c2448185066a0dac2b9801b110a00e21b2c3450c8d0d7619a85d0863f0ffc1fe431d88ce203a18cc02110260b660d28046840300043ff4115868a1912087c39f0b3d01c632386450b3e01f408a8069040201d417840458bb21564451403980721ffc40885d3008a000438e810f0ee60b643ad807110160a841ea835b06131e342d4885480e3006c03888130ba60c9428884d909aa15042da82591145043e01c87ff008a000438e88110ba6043c40583090eb60a14421880e8613000438e85d306b6000438e878d0612203c16ec3ff08b9043e3ff80010e3a0f5407c875b042a043c13e878d044b063c5e3410f8ba6000448f871c808b20443dd827f102200e438e87ff008a204c41e82dd0f76043c14083050c9212043ad87ff0ba62e0c559841507360d1c4b2410f844a043c14a42dd8f76174c3c68a6906f60b8450e8ac7111a0f7c1378225021e0eca022c7bb0ffe011413f871d044b202c3dd85d317062c3c13640458f760d943ff82250f76174c13f871d054e0aa431887730e7a043c19a804484ff174c490422584fe1eec2e9829d01721714309861112ca0a9c2b482a90ee61cf4022c7bb008a248438e40458f761c643ad87cb0fce0fcc01e810f14b20a541cd8a6909be23241908045003900e64088225007109fe52f880e844b00843dd83bf04fe2554112871c84ff0efc2e9880f062a1172136c2810815089601087bb021e202c2e9880f040a1d6c1408b22840b0d0416e878c821f1eec38c875b007a23bc534820480732044409810f0e3a00e415582a70f76011c500803d018602ec40783ed013e0f5c17f88648073204c408810f0e3a1dcc11287bb0072085450d826d101508962e98225077e09b4405827f05bb0c54563427f8f1a09fc09f875a84ff2e8c2b98399072d09b6044880e844b0efc18283150be5043e4aa840512a2212c3dd875b0f1a08943b98215101e043c1eb88f310150896425878d12a21d6c4aa87bb080a0a842d483a083a727240c0c1a505020a143e087230042011c412416f88c2113c529400b801605ba0bec00b088d059e005869482a7002c0a941418016263a085c00b021504fe0058ae081c3002c2cb40a7801604fa04dc00b0ca1025e0058318810f002c16e4079801601e203ac00b132d01a600588c680cb002c45d405d801626ea02dc00b0449014e005827e8077002c032402d82ce0682015c0010da200b436385db016e0084350802b08ca025a016c62100021b4401086a1014e00ec016800b00421a8400086d10bae02dc18e831f06ba0d9c1b4831b02d6109c449879d009600a201dc00b00421a8400086d10bae02dc18e831f06ba0d9c1b4831b07da05ac2138893162e012c3ce402b80160d741b3836900561af400080470da2) (ReplayFast.packedGroup 6 0xfb406f89930e8d04be41e803d016e20240b98a1f0f8a206c0f4812f066505363e28825158e1174097c8ef0f2d024e2ea85d08013176431085c50bf618543088613107a024c3168021017200240bc87190a4604bc3dc87b10ed60534574823706de0c8413d82850bde1e0438883ed055a0b2425a80e501460a3c14883c9079a072c1d888d908de19ec14540098126002420180930c5a20f401087b90c22184c36c85c5029a25241bf830b0b4a2012004c83d004201fc153800882bf04842f94029831219c2004c6110c2624ac007862d0b8a1764004809709be11c41cd883d0c2a02e430785c70b8a1764154820300510216490872280530e6c17f892108ee09dc2f68028801320f40108615017208dc00d86110c2624ac1b785fb02be00243a787490da61d44154872908ee0a0c13b87090e960fcc1648a63010a105c14781c7039611a42208127171d11de476876088eb04fc1e740098c22184c49584710c5a024c41e82a90c2a02e430785c50bb2188410183a107360a0c0a683850011080e1018a9b12421d0c3c98723117a11ce09f8ac688e320f4125c02100fd016602c824a856b016415a446f80b21a920ecc05903b111a602c88368483016412040d380b2034a031c05900c508fe02c823e85170164145445f80b22e4222dc0590ca9116602c860488af01645a9445580b22382226c059158104f602c813c88970164437444780b21ad2220c05914d50d6602c8358885b0164327442980b21a7220ac0590cb5103602c866a880f0164333405180b20142200c0590fa10ff602c865886630164464430d80b21a32004c30d0011003e007817a81270cc441e802107fa024a097c021025d0cc6308861306621714291862d02990ff6308861306620ff43088613066217642918401080e0a342308218880f101c30886130662176445e87e50431101e2ec815101be2e1a201c51f1009100630986110bb20cc44aa82d304310ff630986110b8a05342b4856b12550fee38580010ed50fae0a3803a87a709ac124837a87670e3403d837a87570b0454543a9827e17ca1d2c5930c890e861cd85f0823f0b0432240d38bc6034a080c2d7023d022630481008073022401c439f84ee27120aec48702b90e5e24384688727121c1d54391890e1212017c4ab005d0e3e254802e871b129c017437b894a00ba1bcc4ad005d05560aa802e82b305640174145828a00ba0a3c147005d0db623b802e86d311340174351889600ba0abc157005d0d3624f802e86530ea40174319894200ba18ac49d005d0c2623e802e85e311fc01742dd88f200ba160c47b005d09ae1d2802e84931154017422f88b600ba110c459005d052e0a5802e841f117c01741a7880600ba0a8c457005d0486203802e81bf1004017408f82a200ba02cc1a70e2e04843aa80df011e1ed400087e3007a00843fd820f050e0e3c1c682210fd614441a8834d07da0fd4190802f00b20edc133826a8443000411787e2811f037c0908755034e1c5c11087e3143e1fac047802f073617541f9803d071e0e341a587f30642103421687f70a8210dc0068bf3173e1cda110c0df0bae0fe422e87f2841f069c38b81210eaa037c14a87eb041e17c42eb8a1f0fc5083e06f82af0fe5069e0d380df0fe608161578b10834f09f414187870f6a069c3fb820500421fec06f87f303e30abc22e83450b7a0ca41fb41a781be174c16e87f28243037c1c381210fee2ba41428717034a0a043da8021008e1fea090c1a50c42069c142828104f61c5c3da802102421fea0d3c0df070e2d143f585f70816175c3f18977027f0fec01740df81be04fc28f87f2827f006c09f87ea81bf069c06f81f10fd617542f7820587220e341f68405080e1f8c1bc802e83e3006c09f41a78e2e069c01781f10f6a04dc1c8838d07ea12620f8c1a7005e1c5c06f838f071a07c43aa83f5040907c611081f1041e1f8a110c5250fe5083e2eb836883e300bc1fa8391071a0de20d3c71707f6069c2eb85d50fc61fac1f98308834f0e4c1c7801b034e2b1c3c3896312261424140820f0ea9069e38b87b5000200843f187fb05fe07c206fc7f70ba6037c1f682ff034e1c5c1fa83f3005e1f8c1db896304921fec58b802104ee1ed20d3c0df07da1fdc2e985ef0fee037c1f68221034e1d52110c2c10fee14241c7801b0726174c48582208583037c1f687f70ba60e4c1c7801b005e0fbc3f189c910960a143c385ef0eaa063c28484ee81bf1fdc06f87e305821d5418487eb05e21c5c00087190f690c261c7838d0a16256a178c7f701be1f8c16080f90ea904fe258850b027d0b062e9838f071a143c160892114de1c5a160c50f0ba60e4c1c7801b0f6a000438b835b04431e1c107c18f09dd081601e850f06a107fe292896a81bf1fdc2e981ff005e100422b82050ff6228c2a080df0fd620e43aa8b750fe5037e22b84010ba611cc460804501be05aa102c40100421ed414e8be10f3e1e1c609818f0eaa0a0458141ff947a006c0ff813f09621fac1fc87150fe507fe3fb85d30a1217bc2028717025604dc39b82a90f6904fe1c784e882731de438a87748073175c4368add0a3e118422783d311c62f02017c039101e00bc055c5d707f2117201cc039101e00bc1df83150e2900e617f880b096204fc3ad850d005e0efc1a0878d09aa0c842eb884b0e3a)))) (q (q (q (ReplayFast.packedGroup 6 0x8143bc427981f21dd44a88b0f0ee1091e31782470e9209e4617877484f3102c13682850ed61c2c139c02105b21df2123c6310c5e1dd42a0851109b20c8461482190ee106ee0dd8b95001905660ac83eb061d05660ac830e83f7224c05c41b98ae60daa0bbc3ff04f224a2067c121071502be1c985a0807f09e40578273007e054c1ff80ce807f09e40dc803f010e09ba0aac9310e8903a606f83b701d105160aa81450075041640b81c9113d01a609082030c8a0ecc1c6807500d2082c0824091845e0da4529401582ee024400a410f82ae0c3a02ec38d06f20db4184826b00ba043a0f1c827107a132c06f81510a65043e0878bc0832b0e6c19a836a825f04bc41e85d30c66119415488090f8a05cc373886d0bde0f5c4ed881a825f155409781e30ec904be0ca883d05561df456e881b0ba604bc319872705521504373883908b9078e4848195107a2b740f182bf1011078e17b80010e4e0a142e986e70be506562298ad281eb176c0a8863280fb0a541ea828680db01b4403883d00f901b6404806d0f46186c03ec78b10120e643c2885480db201428688090dd601f43c5839910aa063c41c852b058e0b140ca806d11e501f6301823709621bac3e3807d0f7220e42a485430cfa078c10d821303f6224c07a842b089507ee1d782ff03e70b040f5c13f07c5078e1668a1b0e35073e323832900e906d62bf8a8b05e202ea0d0c1d70559065e26f837f0b3905760ec8bee81ab035406c8468828f0adc56c410785de0bc432440e985820f8a05dc05d0b410236046828304ee0a0438d878b0eb22acc04682770f16006c03e8809055e02ec07486091826233c0c2813f0bde0fdc2e08573004d03a603e88090176023413b878b01d2201c1648609046a1f1c449843d085610ec4678455105903a61eb83ed011a0a043ac82830e3600f40ae40bb8f46041c05d87a300fa20245b1829b0e7502ee04682810eb20a0c38d813f0e2a200401e8511036204fc15785ef07ae201c0c283f70ae6023414087590e2a20042e082770f160a0c38d807d1012144401e818b030e17f43d1801b0dd6009c25a814705a212cc14d873b0176049c20382990d021dc40e7854b133a03a40f14027813e094c01383e4828f144455881fa826708d400d825e811b023415785f7027e01f4404808d052a11244038b630e76200444a8a98820f0a74403408d836e0232079c26f048e0682046c0f30e36041c3ac808d15661e2a046c0f30562041c3ac81e91002143438d803d011a06c42e18a88820f0ac403e8809045a149418785f702661e2c2078ab50b86174c0838269100e065c053803b0e762d8c0ac413385921e8c14d829d028e1cea079c1330eb206d439d80f30baa174c4008807054a07ac3b841b582661d6407981330eb201f440485d3036a201a0a3c147100d06d629285f7028f2d8c09f41338e36006c03e8809011a170c2e085d50ba62004403850d0bfa0bfc01e88550f1604cc39d8b63027e0f8c0d881b3107211b40c2820d0a8218f41348573010e0ca42d04133900e06d441c408d8e3600f4046873b05520a94403877111de1e2c0f481eb1001023638d803d0be60fb44c9813e80fb01f43ac813305c21e2c0468573068a0e64400830511d9023609980650462019c0db871b011a051c2cf854104f6174c0f9880684f704cc0328231011a302403e85f10bde09ec161819b07ba2a2c36c4133811a0b8c30c86170db204cc3258c090906016a099c13304f60d12171c13304f60d92099c07d0eb202342fb85f111da16f440083650c8e15cc1cc842f0f1501f603e81b70e3501f6046828115d2201c421822d12c22e64085814705c61dc4152873b087a0c6415882db05c21e8c3c58bf3096a150404f807d07b2190c099431980aa0a04116830f053201ec3d1833702f90b8e116896117320a040858067011a2ba440387191002051c0eb854b03e60c3c039888683e7006c37587c705620b6c17087a30f1608cc3018a6304ba12241478629014207cc21e842b0876117a13dc2770f160a043ac828315661c6a0fdc2990ee10576141871b1326288a046c5090a4a0abc3ac815d050609dc38d808d0f1505760db871b055e14943ac803d02ba23bc3c5415d84f6051c15785250eb2147c400815d0ee207ec00582310ce507ee30781fa84f705743b8851f100214943ac82af0b0a0b8c5d181fb96e2201a0aec5250eb20abc0a38229054a09ec02b805f173207ec0ae83078b7a248213dc1fb0232054c4af871a83f70e7c18781fb0f15051e18c86190c2e1b64135827b06de0c1c3b88229028e16840ac863f0c8200bc2f6830e86df0c642de833284f70c6430c85bd04f61dc41838333827e17ba18cc2c10c9201940ac8329027e00ba18ac13f0e290c1e18a88070c1e0c1c2c885630aaa191416e86d8862b147c40081eb055d0c1e2e9860f114608bc1b486d90afe2a2c3238315060e16820a3c065028e0a643d182a7100e180c18c803b05e20dbc1c78333084e26521b7c065063200ec1788c0104d62e2c36c433380ca0c6401d82f10452051c18785a50bda00ba18cc2290b0a006416e827b0b4209ac0ba86d884f7159c2ab86d8828f08a40a3803b0b0a006416e8319134a16842b386d884070b0432441c7824217da0a6c009066504be412812f104a00e440d80c5007a174c3e2814d0552) (ReplayFast.packedGroup 6 0x1c3c09f85d308ce07fc56381950e1105360f4814c832b2a6c38640818102183c52f871f032a158c2aa84fb05ba04542a0819706f6037c4a0871a832f158c2aa84fb05ba183c1d241958ba6228a040c3ab010105ee1a283950582045454585c50c3213ec10e81bd1811057603a822b02ba0d1416b859e82bb01d4115815d074e0bfc28f88ed0b3e099c2bf825509f5057628f85a480d301d4177860f0aca01a419480f5039e02ec38d8345029a07bc040c36901010536587871e80d301a438f856505c2174c4518b4f05561c24383814d055e0bfc498871b07f230dc4e4414d8c1e070403884b10a1a15fc26a811785a6036e192871a80d30b8403a863503de1764155851f169e00e4279870900d20e5a068c2d70abe065a040c22f09f501f607282f70e4601f41f680808183158409c40818bae117417f80c110c901f63888a47087a04c403e846d092901f60108727056210f432485fb0c4d01a657481a5050e0994133806905fe0952034c3670e4501360b980210e46148c004855d15ba01c4156857f10b9009e1458a25065a1102012c2c100d1008e2ed8461114500760c7801d079e0fb40c281950ae6009c04080db01a201f40d480bf14ea039c18882530142116c07e832700360ae200ec02701b601f40d4818f031600743e780251001007606d80d100fa06a40c5802301fa0fc451280c3017e05841888a7501ce04ac0508441080e116c259865f065e135c00e85450099009e0c780db08ea020400d807d035214240c2851110020ccc09f85c10ba60ed41fb83f30bfa15cc01380be81fb02344024081803e063c07e8475010103f606d801f10121f7c03e81a9031e062c012c3f114ea039c06180bf004a10043378327091e0d2a06dc5091699034603e80b7003e142412881a500fe089c0b940a584962092049c81b00421ef203ec07d031e024c010872300fe0a0c18f8c16812701f400f882480fb007c03e807f00421c9c37387150103144440d407d831e142411180810e4a2d342848223029a01f2040c18f0a12088c04083cf00f9020600f850904461c9c5a6813f166e023203ec5110e3d01261558138803f012417b818f003e09440d2807c8093063c2848185003e0cd41b583ad06c20d9c26585d5009201fc2f883cf05060fb409f83dd07c2057405c8603010219043918235003606a40c781870316008c4c98a630e86029c1ba825301420a4406881170076019c203867701b60d5c20984bb0b7502060c781850a120cd41b083cf07ba057405c81a507b608d400d813f07da0dac1d681a9030e062c01180930016192403382b104ba0a44147808101fa101c20686770d0219d4052899302d2036c0bd835703ae07320aec61b05b61922024c07f0baa063c2848185066a0dac1d1836106ce208c30783470092004c008831a80930cd430c85d50be20d841e783dd0355007e0c781850a12305c23185bf0275005e14f8138800f000438f400596ee0572001c003042a282c30382fd15ca064c0fc81f5035e077c0f0850f002e0df42a380490cba198c00287830e261f5c13e8204800b10b4300805880070854303802105fa0c0c092801f080e1a04001806315ca2ddc002830d000e057602c860102ba115a003c4070d02001c1aa8459117d001600d8603046e0f22001c01f000a000c00b88bf16ee0ad21e4c8a105690ed62ea8a36834722dc0d1439f808e1c221ccc03d0e950e3e11e82c911a90c761408af480c30fcc2e0831d07ce027c03041b98bc22a6c4678c13030a06e4013405f85c2017c08980f381e629ca1bbc467055e16fc2de8424845308a409c42eb88ba0d142de811e844b0b741a883b300ea19220e7c57f039e06d2103c5bd0b7e0abc1b28225040e118a168c43d092d0a6614c8138828701540a182ea8107020c1da41b58aae06d2150c2a1027108fe279813880c3063c2f1825f00c20b3c168823f017d0c762e085bf06390dbe2fe843717f10a96152813886bb04fc58143538bae037c2f94337854e04e2171cbbb0f7907f606f885883bb07f40ee41c183820d142cf805b00e1090e304829104860352162c2c908aa233a123c009048d09e61bb837306a5091e2ec835c8273091c3bd82c502722de43b885d70ef20b1409c89c907f20edc2f7845d0e2a14941fa82ff0e920f9c19b803d013e2ca43b5427393920fe41db8277162d091e09c82790ed609cc3a480210efa02dc1fd87710ba60b1401e83f50ef200e45a8872b08ca091c451427984f204e416282e3117a1d22171c2e30eea0b1414089c912621dc2171c7190e920aa439582c5117a04e2162c2c502721de409f87150eea06fc3a4836f0bde175c171436f858a04fc0df87490e2a0abc17f8775058a04e419b89c905c50cde3ba8139016e09dc5ad82e28633175c06f85ee85e3175c06f8ac685c7287c3b842c784ee0b844e280e100b60bc45d342c5827202dc3b583fb00421dc43be85d701be17bc3bc82af04f70bfc074427985521caa09cc70b07fe1de413d87710e1609e43a481390baa1dd41628767058e0abc2fb82830ed600840f8877c858f17542668774858b09f415fc5f7056f2c3c15741398ef2117413d87710bde1c5409c8509185222e213dc70b0bae101413d877908ba147c3ba884b0ece09e41a08748829f113c309814e852b113c472427b880a1fb213cc28504f2)) (q (ReplayFast.packedGroup 6 0x1d2c50f870c80cf01dc00584cb0616019a03bc00b1392014c046806b896210fc483400b845a0a044b081bf0a4a27240298b9900160fb40f4808d0a160154192807b00ee01aa03dc1a3038901ae0ca817c80cf00a4033895505060814035891f07fe023417f82b105b617042e980b903e6269c42a8603086e0c941f78bf900e70a94095872880cf019c384802904a203c40468511064a01cc157834907b101ce1a0870880cf00a412880f1011a287c5878345055e0f6406881c303360a3405c83ab03021554602876280a70abc1bb85f6805301cc3ae806700a600a40c88819082201ec3c78ab30e3d01ee2088277013a2b1a014c06705ee18d403d80a700521e3c13b8ac702b216f45cc40a780e61d7403389b100a61c7c03d80a7011a09d419d80d1031e08d400d82ff04be027c1f483e705820ebc54e40a78bae2b1c078407b80ce26c403d8275014e0cea03dc2f70c6a00a43c78277058e01ec1a68018814f03440298073014e1c7a068c345055e3022053cab30eb901ee02980730eba019c38f82f70c6a0ddc0ac8ab3005101ce033828112c2210c0df8525061e2e6408581910bae0fb4053807300f6023439f81bb0389019e029871f0f9e0ac416d806505c202e4033878f047a03443ae8281108606fc0c885d707da0ddc046813f01a60c9c60140d185b602e403280d1068a0abc5a683d90b46066c04685410652072440c843717e50346170878f05b602e411e899e80a70a0c102806b0562014c170875d10aa1e3a029c283040a1494029406b805a0c1c5cc402d8506036a014c07f005201ac068814d03d20abc1708277005a29cc13780f30b922b42016c1f70b0a00b20fbc2770f6622341ef85bd0be500b6170827703ee10bc2f985c3005907de2e4802d805a09a20f4c2e104ee139450e40f385c203ca0a6c765103609dc0a684670bae023450f82cd0e4d053613b814d0e4e2124587808c829b0fd401e89930e8e2dc415240d180fe01ac01481f7011a10dc068892d1035034613b8843107e06fa035c02900fe1e3c03582811086175c4bb808c80d700a43c7807f00d603f44aa870d07ea0342035c06b0e1a0a0c080cb0f040903463a5807f12aa02ac38683991072264c2a58bb0805301fc38a81e90e321e5c0688029029903460f485d5068a0cd4080819b01a22202014c1e911da0a0c38c870d0e960fb41cc802883f3157c60485a50b0a0e9c01d40298a1e10dc06183c7024602fc0d8866f005107d605287608057004c01541d1898e074429f41d78f021e2c000870c800f001c400402b802200ac3624007800e1ef20aec3530be604840b9413982ba04e2026c1d7009902ee05d8138836b06d409c405d80ba04e200ac015027107be0eb892a801f075c0074109821204e20f0c1d70421077e4e7813883b722ac09c41d183a204e20e9c55b0271073e0eb856e837b15b409c418383ae060a0c0c557027105e62b3813882a7159409c41338ad604e201bc03714b503e6587841e814b03e43e080a505b21c8c0bc85d50bae201409981530e86205c2e08181037a04842fb8c1103e506f61798c0b17be04e20bcc0f90f82029416c87230302247a099c0f90f82029416c872303022c1441140f985ee073c07c8723037a02643a140f9826603e440b4133839e021409940f981f202e40e7813307e60c9414e812b104503e60e7813307e603e409c8179102e0c9409582a7104504ae22183cc81f304cc0e7812b1046110c5fb80f88257073c09985d3025610c41364133839e1d0c0e9813f0265074e0e982a91045074e14d80b91816073e0e980fc837b1c8c0db829b01720aa441187230266302c090413383020c742fb88170a12225c1c34105810a24c440b409981f21f04498809901f3021440b4099850604842fb85091606208c192844315dd021604c87c10e32021404cc2f7014a0264000872307aa03e43b0812d0f2629f442a80b9056220bc30d820308da04c41f788308133000439182f70996208c1ea80f90ec20bfc1ff81e5025a04143c98427046a063c08b813307de027c04c83c6810b1d842ea87c1037a208c0958084837b110c0de872307e600f41e383af125e02fc09f809f079e0bfc1f341bd84b61f020a9c7c1102e060400087230886054c4988387038d054e17f8931064a0f2c1d781f28257054c09587190475054e2e9813f158e0c741e7879315661d8200ec635014a152c41182a90e8618d4052854b10460a7405c82370a9a15143eb86fb02a61d840de828304ee1c8c3c982c918260e3c121801d03b628c20decb0307da19fc07e840501be06be45e872282a7208c2e9818104da2c0c587814d87f203f208bc84f14fa0ac4189820281b7054c187405180a2087a034c0690ba6036c13b89d881b701a42e9871100421c9c07d872280d31c8c034871104ee27240a6871a813b183c2174069813a1c7c010883d0e4e1c8c3f087090ba601a45d9857f01b60b4c3a640db961e1c6a034c09d0e3e1f84384850d0962008441e82f70e46174c41c85410c66135403482ad08ca036a034c0210e4e01a45d1857f022d0276010883d0e4e0bdc391851f0aba00e456e80710afe217404e41a983f20c320cbc5b5078213520cac54109a1020639180810e4e0084388829d0e1e174c0ca827705021c3438482c9027e215422e419581021c9c0108711053a) (ReplayFast.packedGroup 6 0x166c0a1802e8023001c03f809300421e5c00882b70051002e003800b055e008c03f809300421e5c13e844910ce209c4bb8808805309f437385f68047002c0db828308ce0abc011825705aa02e422480388047001c3cb8b3700dd002e005802300521e3c3a581bf080a00b658780fc805300fc00981b68047002c003807f00421e5c0bb87648017002c05c8023004201fc14e8023004201fc0db800b01720a640d2802905aa00b2014c0290f1d00b61418299048a2efc459816d015a02a402d802d061e015c10480c9158e16f4071835f03c202ba014c36f0f29008e0038bcd002100662268a468017002c008c007036e01fc010879710962022005cc0b006a174c00586ad124201fa005c007059a1e5a003c0110052002c0038b0f0031001e00383ff07ad004602180190022001c01a80290016019413e806b00460132032c019000e00a4080800a809b2d543a54043800e00a40058019050a040201ccc0b006b0ffc4d34029819a001a005c01900220fbc005875d006a2d040c8400b80e200a400c8011001601fc01c881900ca002c03f8011003200a40388039032220641508215009a109c14486f3003604c407682fb01de019c07f82b1008616d406e84110cf2143c0ee840c809b186c15188a30e7e0724098804d05f500e630d8857007215e2038c01900220fbc2d8896900cf00a400c801107de20641e3843900cb0a8c39f40398096272c28782b106c900a600383ff005100d60038285108500a605c8019002200a460581908053002c03f800716ea0e2c22e875d14fa1e3a00cc0190bae0a5c0034019800e066400380cd0eb2001c31a880100321e2c036802387fe07c200cc2cd000f0044005807f005200e4003871b163e1d62003c00b00fe00440118029003200e40008709006a143c025800b00fe008c014801900ca00e40008709006a0bfc0088b55000e1754476851f050e042409c89b100ce08fc01d81410166120c5bd4067805621442408bfc80cb1504005807f004600a400c8b270021013624081028073002c03f80230052006400882d904721c6a01ac00b00fe0044011802900320d1415780390c3601c42a0803505b22c9c38d40358072186c08a8035055e002c20483dd12d900e605c80290016081c07d81d700fe0acc2fc813a805303c42eb8b4f015600a405c800b00fe008c1df8011073e00e436587130e4a180c11b801b028e28d43038893105a0ff420a843b085610a425b852f0b76020c149404b842a000c0d940398022002c03f85d7169e2c7c1cf40298bae0044005807f0c3603c41738035048a26c4324802905f200e400b8067076e012a01cc137127e011a014c0f1006a175c5a780230022002c03f82f90e121c9438f8b7100fa0932011c635009a00e401183f9029d008e005807f009a00a40118563005500a601480b9009a15fc5d980f0809b00a45dc80b88053174c3078011001601fc1448029169e01a40008065009a1d641fa803d05fe01d4476851f14be157403881410afe01dc36c823f0b4e068203bc25504ce107203ac001000e03145a88b6a80cb00a42e980ab05fe18d401c860f13920edc1fc83e7029e19841318267016211844d88166804718d45e98023005500a6078802880a704dc4af804680530134005807f03ae0acc14480290e362154023404d8c1e002c03f82af038204542aa8563090200aa014c00b00fe00a41cf8287099a23b40034029801601fc2e980110a4a00a40a981db114601241c0839702b60e4a014c001009a2c3c00340198e4a00044034011801600a403b82ff027e1c5400880e9000d00460058019005201dc03f883900220314040854b0e490046005807f003200a403b806500220694143826705de01d4194813f00f220e42a081b50176014c321822507a600aa03cc8390a820bfc587871b018a02ec32183e880ef04fc175406585fe0192033c1710685014e17f80528053048417582ff00520196029820280bf29f405c402982420bac17f802900a7171c0f9402982420bac17f800b03ca0eac158812105d6004413e8019005209ac033402982420bac38a801104fa0064005807f005204640a2807904160ba42d185a1017217a42a089b7107205e443b878e80530b04017401980320044005807f008e0bac090817b0e110066008800b00fe011c17f8019024207cc16085c10b8e19141f485ef0b2a031c01740198e1204fc0f985250b8217ba009cb0f0eb9004609f82eb05fe17cc2e081f28017002c02f80290baa147c008855f0b4a0e9c1bf84df0b8a0802008c00b00be00a428f85d500a60a0400c857f0026171430c83c500f6004404b80c109bd004e00c857f0016017c014851f0baa014c14080650a9e004400985cd012e24ec26f406580a612040d5401980a609dc140805f001600a400c80650a3e17540e1859f0aa6030403b8aad00f718640f740778c961914158861900cf21544ff40198e2a0b0c1a2836701a20f743228019078a067a032c053060a014c140800b00be00a428f85d5136201944d8864917fa1864146855f0b4a0dfc26f406580a60a04005805f0052147c241848103f20a3202fc30b00a7002c476805300520834118805b045a01943ae850f00ee192402f806680ef23b4014822d0eba083402985bd0be20384033c8f10f1d002e005807704ee0a0c078808d00ce))) (q (q (ReplayFast.packedGroup 6 0x302c39240278faa006c1f88a6301ce0c4420a8035104e0cc41c781cb004d00d6512843703b2188a018c72d05360aa405c8c0b0f2900be11a899b046500a600586a68013008c1408013000e00a42ea851f005e1d8c2ae80090c660c2c2d2859f07020e4c02b898305f22142017c01300460a040058709006e0be4014c023005200bc046402d84ee02f2014c02305021d74009802903ce1d8a014c0230502002c3848b7900270c54009802d007200a401a80fd00621d7419283f3007e174c0398bdc807f00e4011802d04ee00c43ae813f006a002c22e82ff162e00b407e834f005100c609f8029002600b401a80fd004609dc00d8039007e1e3c11a83f30082117417f818f04be027c1f383af066e2f745e78030808300b401a80fd005200fc1f9803d1406008c2f485c1027e004c016822907ce0f9417f830906da01041e1859f1812060419d404180260fdc20d83bb067608fc01d403f805200b40208035804600b4017c277001603c2016c0390052002c003807f004205cc01787651036175c06f803f0a1a12c417f803d076e21944ab809f04421e9c3a340138016001c18a8013005a01fc049802103c605ca016c02d004609dc00983150052002c01a806f0f1e02f4020ca1f01f900d60168035156600a2016c03500720c5401182770026002c3b1875d0ba602f40164035802600fc07e813f007200a422e83d717c60642009c3150052002c0038013007e05cc03f80fd008200d440d4041912a0c5401180070016004c01f817300fe09dc3c780390eba17f402085eb0b8216fc01480fd00360abc01e83f3122202fc06b80f7013e06e41f280b908da010c244863d030a15cc1fb40438f9e1bcc2fe82cf04a60a6c0d6873f042e220c20a81d88083004c1578332807f175c06f845c8027004c01cc0230016001c292828100fe0c640b94013862a00a40118007002609dc03f8093004203143b24013862a00a4011800b050e00e42f48013017a0232009c01316e22acc3c740398016008c14383150052001c09f8333063203f400982ff16e2206c3e780610f1d00be005800702e6147c18c4029801600a438d85d7007200bc38f40398016008c0038727004201fc140870900521c6c2eb80df08ba143425882770e1a063c47d84ed067e06c2014c00b062a1c7c003800b0e4e008403f802900720a943834039801602043928023000e1c9c010807f05021c2422183250a2219fc0cb83ca8053002c18a80290e3d00be28f83328053002c04087250046001c393802100fe0a04384854b13d5008e005802f00fe00a44e488ed01fa1c7c011813f057d008e017807f139203f40118b37007100de5bc80fc80630a9439f40298072008c018802f00fe27240144031805e01fc0188353011900d62a58422806301041f98023005e142428f8525055e0adc3ae86f30f9e00f4018800d818602fc06b81b1006e03dc0c68415027a076400640318a4a147c15b875d007a1f3c28483f3004600e4017807f045200c401a82990e7e02e42218bcf01862fcc1d8811904f2111c187852f0562235201cc02f00fe002c003872711da206c01f835301fa00e401f8041827e17da01fc007005e01fc476881b004627244bb80fc8073149450f8764806300bc03f829909b5008e01189a71606008e09f8023007223b40188b230eb900c601180308073008c4768818806300bc00588ed0e3e22f41714023805e01fc01c8041007e00c4017807f00461d8c29285f1008603e40374043864a1f6c1f88235174a24c451281610b6216d43a2829b01720b1426b4041807e002c3928b230e1100fe017807f001600fc39282a90e0e24c44e4871a807f00bc03f8a1f007327240464035805e0a9403f40318016001c393882716462c0c097876507da24743a3402f800e008400581730bae00bc4218764805f001c010800b0e4e00d41fa82f711da024c3ef8703007a1444017832311ea282c4268a650a86084c01888b5089500d6003800b02e6175c0ae402f800e0084005817305ee23b40498727007a209c0f183f5000e008409787470016264c393400b805e001c00585d50a3e1b9c2f7402f8016147c2ea82830be100a659b80fc801706640054011842a001649f819300c60012005c02f017200a40058011006a302c0db402f8052002c008800705360a6401780fd0072206c413803f0e8d00e601c8bd6807f0fbc2a5800c807322540aa402f92aa002a014c27f0015008e587844880170044005800700fe024c01087650a22008c09787470052202419283ef08722bb41e34029880a0f5c17f86c08047001c03f8021005220242eb840500461172014c07f000e00845aa88268023002c0038121002201fc04980210e061f7c3b2851100520abc1eb845d104e175c404832509aa136453885b50a82152c017818507ee0eec0a2825900b900be2db82bd05760902014c07f0042008e17f8539013e0944266886500d90046090800b04a2001c14181570bee0abc011810f12aa004419489ab005e0de414d829d083220cc235808b0711004614181210bee008c08782b102ae002c18b80408017002c0908011050606fc2fb8509055e008c08781b70072002c09080110506055c0df85f70046043c01482af000e015c49082cd00de1e3c3a582f50962075414c4039810e15da014c05502220102011c15700b6) (ReplayFast.packedGroup 6 0x2b94109812908950016004807f00ea0004040807d086e1e840458437112602e4020813111220c0c195832f0426086c00c400180020d740024001800a20f403d830500010016000805d000e208c0148007000a1d8404083190a1224cc00082f1000e1e4c04080010632142401b88f50a92150c0308235000e149c01e8299036202e40358077030e062c301839d0016016a01bc00112aa019201ac32104e100a60148004806302640324029800e005c003800105ee019400ac099100900160008013000a00c406f8066800b00140038016800b001c00288230102152c0038001011e021c59c871a800b010c000c0350002001400a85c10109005614281c6800300040174009800e1d82000c07f0056000404081a7000e175c42585ef0f2601ac03b80690672027c4f484b5073a002a000c07f00ea0004004806480170ac4023400980ea002401b8081000e0484411883d00162c3c0148045002900de03a8443010201c4578400b907a01ac014838d0016012a004c009006b00ac03f4009811a015c048800700c61d8c41e80090ba6048401b83790c6600d41c181cf0a6a09840244063811a001c03880630102208c41e80090ba60c941b14091811a001c0118822811f01c40fa408d800e00e403a81210102015c0fa8071064a234c313842700cd0176140805c80df09dc03583a90b7a01ba043c007050624840e385bd0b82149c014839d00a9021660880548107184c5e84081800e205a03dc06b00950096012830e80ef01ac0fe406f804a012a036ca1f00c901a61db80df00d60f92033c06b0719018e01c807480bf09f4180404d87ce044c026402980d600a202ec13f00d60ea42e085f718220f8a02ac06b03d50026107800880a70524004404d8c6a0e42014c6450051012e32480288093191c01440478c9600a2022c3a3005100ee1728028804b0b84014401f8bba067200bc7fd03e9005600380908023001c0524005850a057a001c00703ea005400f879300be001c00b8011014a01840fa88230116007c3c98005002a00ac01d80cb0052132c00d861b000601d404a8009087a291c15888b50c56189c2d785ff088e0dcc168846d0c9a15cc287885a800b05940024003800e004441181f50116029400b80030082001c04240038006012a00fc12d0055005600380111046005c00a823900e9000e21b803b019600a4003816511260bf40018607127e06b4092801f035100561cd80070022208c0fa80a5002e00ac01d80cb0052219c13e8793002a0594025801f000606b200ac007002a00aa00bc02b0baa001c09080cf0bde0f3c2848045005e1e4c0c78025001228a400b40258076032c01480450c3600ac09083cf05fe004400382f701ca03a4101811f004a0ba44198370808b001c0fa85d50056048406783cf0172001c022402b80760192008c03b00561b2c04080690e1a0044150804901722704004402b800e07d401d80cb005600dc014800707aa18843c98235022d00ae2ea835b0056001c03b8049011600443c9402b8076032c014860f000e00ac03c82a110960f5405c802f008b29f43c9402b800e07d400382150056101442588b1079e1424031402b809a00ec0658029008e230401580550089013601d80cb0baa001c5e9804d080a1c8a023c60f0baa020407a80df009a019a01dc2f7016e000403a80210052011c0d2803b0c1e021c07a805311821564041802a80a700ec010802900f60174023403b804200a4029807d00de00840148047034a000403a80b705ee037c041803b00560e141bf82c106f500ee17b80b7004200a402381a5000201d41a982870bae01bc01d842707a2224c05c82e7048a05fa01dc02100520bdc05b8047034a000403a8353050e185c083806d0076037c16083b281071864041408b800e1bea037c06f010f0084029802880df02dc0108029000201d42eb808700de08641a882490055021e000827b00e901f6003882280f7000403a80b70c1e01e603c802117a601ec03c844f077201f2041c0df06a60894143407d82660084014804703be198445e80de80f70204034804905421c3400489c10e1d01e62ed8079005606f4230863280f30a8402480b90012074c07a807900d22704386407983a603d40108029117a011a030c0070fad004603082b300210186003806080ef01d400381050011004605c800703ea24fc09880090546004203ac007100901ce00382a9010a0022038c007182d019e07a85690ab2019a037c6170746047a036c2ed02e9016e1478291039a036402d406b858200a2033c151034e176c0b54065800e1c8a031c8f10f2501864e581f480231e4c3eb8011104501760d2818280b70d6434240578296002202ac46512e60022026c5ef09ba0a52021c2a50011010600b8008807f0a6c0044039812a002201bc5d3019d00d6151800880630884004402f800e07d2016c2a9001100a60038824804f0a640fd402380920022009c08f0011002e105814480131d0c003c007001201fc010800b0e4e03ac003800900fe0084009800b1839002600485d7001600b401140098052009c00587070012004c07e829d16f21d12013c29b001302e4003800b0046004c13b800901fa00a401780310036009c38387470d9e1ccc1f882c9096a028405189031826039c512845f080210d4196402780360aa41528a6d004e)) (q (ReplayFast.packedGroup 5 0x1541f485c7077a01ec01d80b4800b001417b800b000a001c007400980120042002c003001a001c004802f0a1e0014009801504ee033c0128723041a250a002c003000e00bc28780050fae1bec0048043002a2b1c01f83ed0172005c0328955168201d200bc603007a007a00ac003000e00bc287879311e223bc106803d00ca2154141805312a5003600489210006005400382f7005e1c8c37d87d70a1e00f400c801700ea0fcc018800d00f9006600a8009002e11cc00180070e4601d41f9833700fa00bc00d82ff0f2604fc11a818f04be027c1f383af179e010a00bc00305fe09ca00ac015000e01d4391803116f201f200ac00305fe008413b8ad5076e0fe424d80170032108400e80148043000c17f8b5a803f000c0618135024606c402c818d0829003e0d781f48007000c015801f0012009c01182770bde0cdc01083db0052003c0b4831a805700ac016803300fa2de40324033800e201400f8b4c800701fc000c003000100c60398000805b11d4000402b87aa0002014c2470001009e38c800080470e84000402188a2000200fc39b0001005600f800080131754000c0010496002419b8015000200845b1807c8043009c0118074802b002400080210029009e0048001004201fc0138007016e00c40214027810201b401740238002092c4aa80090086020401780710002008c2fe82f7001201840458065007a06cc0d881ed053202e401484450866009c258810d03122f0c2a180d506b2274c0b14027846e006c013402982360144093804e804f00042fe808111ea262c41480890a920472011c009000e0cdc411401d8b86026c515401985be005e02683e2802b010c03f40118506057a005c01900fd00260008009112a0202004c00901020004010807f00fa002c003802f00ea00744aa80230632054401a88f8801700240008021077e001c00a801700c900260048081112a0002004c001004201fc002c02d00f900060088009000a0004005843d004d00460088029000a00044aa8725005622f4005402b92aa0b2c3b14011801600a400888068053002419b8004801700240218004801300bc004800a8033255400a4009803200240178001004722f403240198ba624840024015800e0052004c02f0012002e04080710015004604089310001002e0038933104500260168005802200bc0c18005001201d403f883d00f2001403a80070bb620f4005863308c2020c15080b914a6017c3c98a7d067a01141db85d103a2093a005c15303a600cc0b783b9080a1982004c001010224c40118005801201f403f8005005602040458061000200e403888f50a92150c45a8607148e) (ReplayFast.packedGroup 0 0x403f800d000a01bc00180050012003417f813f00d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2455598 : (runProg 6 (evenMask 217) (s2455598,get4 s2455598 0) p2455598).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h36 h56 h58 h60 h64 h74 h82 h94 h100 h107 h123 h124 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u26 Z1288 26)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u154 := (R (R (R (R u26 (R (R Z1314 u10 10) u18 18) 26) u28 28) u30 30) u58 58)
  have u206 := (R u154 Z3563 154)
  have u207 := (R u154 Z3564 154)
  have u209 := (R u154 Z3566 154)
  have u212 := (R u154 Z3568 154)
  have u215 := (R u154 Z3570 154)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u170 := (R Z3715 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u179 := (R Z3792 u216 216)
  have u211 := (R u212 Z3830 212)
  have u185 := (R Z3841 u216 216)
  have u210 := (R u209 Z3861 209)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u130 := (R Z3334 u211 211)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3454 u210 210)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3530 u210 210)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have good : Claims4 f s2455598 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4134,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u71 Z1163 71),(R u124 Z2261 124),(R u57 Z3111 57)⟩,⟨(R u1 Z398 1),(R u124 Z1438 124),(R u107 Z2420 107),Z3519⟩,⟨(R u7 Z720 7),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2642 u123 123),Z3936⟩,⟨(R (R u82 (R Z915 u66 66) 82) u90 90),(R u101 Z1933 101),Z2837,Z4035⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4161,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1212,(R u101 Z2316 101),Z3158⟩,⟨Z496,(R u94 Z1535 94),Z2470,Z3701⟩,⟨Z764,Z1712,Z2686,Z3955⟩,⟨Z966,(R u36 Z2029 36),(R Z2909 u128 128),Z4055⟩⟩,⟨⟨(R (R Z190 u66 66) u100 100),(R u57 Z1251 57),Z2347,Z3252⟩,⟨(R (R Z571 u28 28) u140 140),Z1562,(R u121 Z2523 121),Z3825⟩,⟨Z788,(R u36 Z1825 36),Z2753,Z3975⟩,⟨(R u82 Z1011 82),Z2119,(R u121 Z2933 121),(R Z4075 u56 56)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z1366 u28 28) u155 155),Z2372,Z3375⟩,⟨Z632,Z1586,Z2594,Z3908⟩,⟨(R u1 Z823 1),(R u101 Z1892 101),Z2792,(R Z3995 u56 56)⟩,⟨(R (R (R Z1098 u18 18) u30 30) u150 150),(R u107 Z2205 107),(R u57 Z3012 57),Z4102⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4139,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1174 71),Z2276,(R u57 Z3118 57)⟩,⟨(R u74 (R u65 Z421 65) 74),Z1447,Z2437,Z3550⟩,⟨(R u71 Z739 71),Z1637,Z2647,Z3940⟩,⟨Z921,(R u101 Z1939 101),Z2847,Z4040⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1223,Z2330,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z522,(R u94 Z1542 94),(R Z2485 u128 128),Z3752⟩,⟨Z770,(R u36 Z1728 36),Z2700,Z3960⟩,⟨Z980,Z2057,(R u57 Z2920 57),Z4060⟩⟩,⟨⟨(R Z269 u5 5),(R u121 Z1277 121),Z2353,(R (R Z3260 u123 123) u128 128)⟩,⟨Z579,Z1566,Z2537,Z3868⟩,⟨Z796,(R (R u36 Z1839 36) u164 164),Z2770,Z3980⟩,⟨Z1028,(R (R (R Z2141 u10 10) u58 58) u170 170),(R u121 Z2941 121),Z4086⟩⟩,⟨⟨(R u7 Z335 7),(R Z1389 u123 123),Z2377,Z3385⟩,⟨Z667,Z1594,(R Z2615 u179 179),Z3920⟩,⟨(R u82 (R u65 Z845 65) 82),(R u101 Z1899 101),Z2796,Z4001⟩,⟨(R u94 (R u82 Z1120 82) 94),(R (R u107 Z2221 107) u123 123),(R u124 Z3093 124),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4151,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1184,(R u37 Z2291 37),(R u121 Z3136 121)⟩,⟨(R u74 Z470 74),(R (R Z1470 u30 30) u157 157),(R (R Z2456 u64 64) u176 176),Z3651⟩,⟨(R u71 Z748 71),(R u37 (R u1 Z1666 1) 37),(R u36 Z2663 36),Z3945⟩,⟨Z932,(R u37 (R u7 Z1973 7) 37),Z2886,Z4045⟩⟩,⟨⟨Z155,Z1228,Z2336,(R u94 Z3204 94)⟩,⟨(R u107 Z535 107),Z1553,(R u57 Z2490 57),Z3757⟩,⟨Z774,Z1755,(R u37 Z2712 37),Z3965⟩,⟨(R (R (R Z994 u18 18) u28 28) u148 148),(R u57 Z2070 57),(R u57 Z2924 57),Z4065⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1341,Z2362,Z3319⟩,⟨Z599,Z1572,(R (R Z2562 u58 58) u178 178),Z3898⟩,⟨Z800,(R (R u36 Z1843 36) u164 164),(R Z2776 u56 56),Z3985⟩,⟨Z1056,Z2148,(R (R u121 Z2945 121) u123 123),Z4092⟩⟩,⟨⟨(R u7 Z342 7),(R Z1393 u123 123),Z2392,Z3424⟩,⟨(R u94 (R u74 Z690 74) 94),Z1600,(R Z2620 u179 179),Z3926⟩,⟨(R u65 Z856 65),(R u37 Z1907 37),Z2804,Z4008⟩,⟨(R u7 Z1139 7),Z2236,(R (R u124 (R Z3100 u123 123) 124) u128 128),Z4123⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4156,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1196,(R u101 Z2304 101),(R u121 Z3143 121)⟩,⟨(R (R u74 (R Z490 u66 66) 74) u90 90),(R u94 Z1528 94),(R (R Z2460 u64 64) u176 176),Z3666⟩,⟨Z758,(R u101 (R u65 Z1692 65) 101),(R u124 Z2678 124),Z3950⟩,⟨Z950,(R u101 (R u71 Z1999 71) 101),Z2897,Z4050⟩⟩,⟨⟨(R u36 Z159 36),(R u57 (R u26 Z1244 26) 57),Z2342,(R (R Z3233 u64 64) u191 191)⟩,⟨Z551,Z1557,(R u57 Z2503 57),Z3820⟩,⟨Z778,Z1765,(R u101 Z2738 101),Z3970⟩,⟨(R u82 Z999 82),(R u121 Z2096 121),(R u57 Z2928 57),Z4070⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z1362 u28 28) u155 155),Z2368,Z3327⟩,⟨Z609,Z1582,(R (R (R Z2567 u18 18) u58 58) u178 178),Z3902⟩,⟨Z804,(R u37 (R Z1888 u5 5) 37),Z2784,Z3990⟩,⟨Z1079,Z2164,(R u121 Z2977 121),(R Z4096 u56 56)⟩⟩,⟨⟨(R u71 Z368 71),Z1428,Z2411,Z3446⟩,⟨(R u7 Z713 7),Z1614,Z2627,Z3930⟩,⟨(R u82 Z903 82),(R u37 Z1912 37),(R Z2829 u56 56),(R Z4013 u56 56)⟩,⟨(R u7 Z1146 7),(R u124 (R u107 Z2252 107) 124),(R (R u124 Z3104 124) u128 128),Z4129⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4135,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u71 Z1165 71),Z2262,(R u57 Z3112 57)⟩,⟨(R u1 Z405 1),(R u124 Z1439 124),(R u107 Z2427 107),Z3521⟩,⟨(R u7 Z722 7),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z2644 u123 123),Z3937⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R u101 Z1934 101),Z2839,Z4036⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4163 u56 56),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1215,(R u101 Z2317 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z499,(R u94 Z1536 94),Z2472,Z3745⟩,⟨Z765,(R u36 Z1724 36),(R u124 Z2688 124),(R Z3956 u56 56)⟩,⟨Z969,(R Z2035 u56 56),(R Z2910 u128 128),Z4056⟩⟩,⟨⟨Z261,(R u57 Z1253 57),Z2348,Z3257⟩,⟨(R (R (R Z572 u10 10) u28 28) u140 140),Z1563,(R u121 Z2525 121),Z3853⟩,⟨Z790,(R u36 Z1828 36),Z2758,(R Z3976 u56 56)⟩,⟨Z1015,Z2122,(R u121 Z2934 121),Z4077⟩⟩,⟨⟨(R u71 Z332 71),Z1370,Z2373,Z3380⟩,⟨(R Z647 u69 69),Z1588,Z2604,Z3909⟩,⟨(R u1 Z827 1),(R u101 Z1895 101),Z2793,Z3997⟩,⟨(R (R (R Z1101 u18 18) u30 30) u150 150),(R (R u107 Z2217 107) u123 123),(R u57 Z3014 57),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4147,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1175 71),(R u37 Z2278 37),(R u57 Z3123 57)⟩,⟨(R u74 (R u65 Z422 65) 74),Z1461,Z2439,Z3609⟩,⟨(R u71 Z740 71),(R u94 Z1643 94),(R u36 Z2650 36),Z3941⟩,⟨Z922,Z1957,Z2850,Z4041⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1224,Z2332,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u107 Z523 107),(R u94 Z1546 94),(R Z2486 u128 128),Z3753⟩,⟨Z771,Z1729,(R u37 Z2703 37),Z3961⟩,⟨Z989,(R Z2059 u100 100),(R u57 Z2921 57),(R Z4061 u56 56)⟩⟩,⟨⟨(R Z270 u5 5),(R u121 Z1279 121),Z2356,(R (R Z3262 u123 123) u128 128)⟩,⟨(R u74 Z584 74),Z1568,Z2541,Z3895⟩,⟨Z797,(R (R u36 Z1840 36) u164 164),Z2771,Z3982⟩,⟨Z1032,(R (R (R Z2142 u10 10) u58 58) u170 170),(R u121 Z2942 121),Z4089⟩⟩,⟨⟨(R u7 Z337 7),(R Z1390 u123 123),Z2380,Z3386⟩,⟨(R (R (R Z673 u10 10) u30 30) u142 142),Z1595,(R Z2616 u179 179),Z3921⟩,⟨(R u82 (R u65 Z847 65) 82),(R u101 Z1901 101),Z2797,Z4002⟩,⟨Z1129,(R (R u107 Z2222 107) u123 123),(R u124 Z3094 124),Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4152,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1187,(R u37 Z2294 37),(R u121 Z3137 121)⟩,⟨(R u74 Z473 74),(R (R Z1472 u30 30) u157 157),(R Z2457 u176 176),Z3661⟩,⟨(R u71 Z749 71),(R u37 (R u1 Z1672 1) 37),Z2674,Z3946⟩,⟨Z935,(R u37 (R u7 Z1974 7) 37),Z2888,(R Z4046 u56 56)⟩⟩,⟨⟨(R u36 Z156 36),Z1229,Z2339,(R Z3205 u128 128)⟩,⟨(R u107 Z538 107),Z1554,(R u57 Z2493 57),Z3767⟩,⟨Z775,(R (R Z1760 u66 66) u100 100),(R u37 Z2716 37),Z3966⟩,⟨(R (R (R Z996 u18 18) u28 28) u148 148),(R u57 Z2074 57),(R u57 Z2925 57),Z4066⟩⟩,⟨⟨(R u71 Z319 71),Z1358,Z2365,Z3321⟩,⟨Z602,Z1579,(R (R (R Z2563 u18 18) u58 58) u178 178),Z3899⟩,⟨Z801,(R (R u36 Z1844 36) u164 164),Z2780,Z3986⟩,⟨Z1058,Z2154,(R u124 (R u121 Z2973 121) 124),Z4093⟩⟩,⟨⟨(R u71 Z365 71),Z1425,(R Z2404 u43 43),Z3425⟩,⟨(R u94 (R u74 Z697 74) 94),Z1603,Z2621,Z3927⟩,⟨(R u82 Z891 82),(R u37 Z1908 37),Z2806,Z4010⟩,⟨(R u7 Z1141 7),(R u36 Z2238 36),(R (R u124 (R Z3101 u123 123) 124) u128 128),(R Z4124 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4157,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1199,(R u101 Z2307 101),(R u121 Z3144 121)⟩,⟨(R (R u74 (R Z491 u66 66) 74) u90 90),(R u94 Z1529 94),(R (R Z2461 u64 64) u176 176),Z3668⟩,⟨Z759,(R u101 (R u65 Z1698 65) 101),Z2680,Z3951⟩,⟨Z952,(R u101 (R u71 Z2000 71) 101),Z2904,Z4051⟩⟩,⟨⟨(R u36 Z160 36),(R u57 (R u26 Z1245 26) 57),Z2343,(R (R Z3234 u64 64) u191 191)⟩,⟨(R (R (R Z567 u10 10) u28 28) u140 140),Z1558,Z2511,Z3822⟩,⟨Z780,(R Z1791 u43 43),(R u101 Z2740 101),Z3971⟩,⟨(R u82 Z1000 82),(R u121 (R u107 Z2102 107) 121),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4072⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z1363 u28 28) u155 155),Z2369,Z3328⟩,⟨(R Z621 u5 5),Z1583,Z2570,Z3905⟩,⟨Z805,(R u101 Z1889 101),Z2788,Z3992⟩,⟨Z1080,(R u107 Z2198 107),(R u121 Z2978 121),Z4099⟩⟩,⟨⟨(R u71 Z369 71),(R u124 Z1429 124),(R u107 Z2414 107),Z3449⟩,⟨(R u7 Z714 7),(R (R (R Z1627 u28 28) u30 30) u160 160),Z2630,(R Z3931 u56 56)⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),(R u37 Z1913 37),(R Z2830 u56 56),Z4015⟩,⟨(R u7 Z1148 7),(R u124 (R u107 Z2255 107) 124),Z3105,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4136 u56 56),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u71 Z1167 71),(R u124 Z2265 124),(R u57 Z3116 57)⟩,⟨(R (R Z410 u10 10) u137 137),(R u124 Z1440 124),Z2432,Z3524⟩,⟨(R u7 Z723 7),(R u94 Z1633 94),(R Z2645 u123 123),Z3938⟩,⟨Z917,(R u101 Z1936 101),Z2841,Z4037⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4164 u56 56),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1217,Z2325,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z515 u43 43),(R u94 Z1540 94),(R Z2482 u128 128),Z3746⟩,⟨Z768,(R u36 Z1726 36),(R u124 Z2691 124),Z3958⟩,⟨Z970,Z2051,(R Z2911 u128 128),Z4058⟩⟩,⟨⟨Z264,(R u121 Z1274 121),Z2349,(R (R Z3258 u123 123) u128 128)⟩,⟨(R u74 Z575 74),Z1564,(R u121 Z2529 121),Z3854⟩,⟨Z791,(R u36 Z1831 36),Z2760,Z3978⟩,⟨Z1021,(R (R Z2138 u58 58) u170 170),(R u121 Z2939 121),Z4078⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1372,Z2374,Z3382⟩,⟨Z652,Z1589,Z2607,Z3910⟩,⟨(R (R Z833 u18 18) u145 145),(R u101 Z1896 101),Z2794,Z3998⟩,⟨(R (R (R Z1102 u18 18) u30 30) u150 150),(R (R u107 Z2219 107) u123 123),(R (R Z3024 u43 43) u60 60),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4148,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1182,(R u37 Z2281 37),(R u57 Z3124 57)⟩,⟨(R u65 Z430 65),(R (R Z1468 u30 30) u157 157),Z2444,Z3610⟩,⟨(R u71 Z742 71),(R u94 Z1644 94),Z2651,Z3943⟩,⟨Z924,(R u37 (R u7 Z1962 7) 37),Z2855,Z4043⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1226,Z2333,(R u94 Z3193 94)⟩,⟨Z525,(R u94 (R Z1547 u90 90) 94),(R Z2487 u128 128),Z3754⟩,⟨Z772,Z1730,(R u37 Z2706 37),Z3963⟩,⟨(R (R (R Z991 u18 18) u28 28) u148 148),(R Z2060 u100 100),(R u57 Z2922 57),Z4063⟩⟩,⟨⟨(R Z271 u5 5),(R u121 Z1280 121),Z2358,(R Z3263 u123 123)⟩,⟨(R u74 Z588 74),Z1569,Z2547,Z3896⟩,⟨Z798,(R (R u36 Z1841 36) u164 164),Z2772,Z3983⟩,⟨(R Z1046 u5 5),(R (R (R Z2143 u10 10) u58 58) u170 170),(R u121 Z2943 121),Z4090⟩⟩,⟨⟨(R u7 Z340 7),(R Z1391 u123 123),Z2382,Z3388⟩,⟨(R (R (R Z675 u10 10) u30 30) u142 142),Z1597,(R Z2618 u179 179),Z3922⟩,⟨(R u65 Z849 65),(R u101 (R Z1904 u69 69) 101),Z2799,Z4004⟩,⟨(R u7 Z1135 7),Z2223,(R u124 Z3098 124),Z4121⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4153,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,Z1193,(R u37 Z2296 37),(R u121 Z3138 121)⟩,⟨(R u74 Z479 74),(R u94 Z1476 94),(R (R Z2458 u64 64) u176 176),Z3663⟩,⟨(R u71 Z751 71),(R u37 (R u1 Z1677 1) 37),(R u124 Z2675 124),Z3947⟩,⟨Z943,(R u101 (R u71 Z1988 71) 101),Z2891,Z4048⟩⟩,⟨⟨(R u36 Z157 36),(R u57 (R u26 Z1239 26) 57),Z2340,Z3211⟩,⟨Z540,Z1555,(R u57 Z2497 57),Z3816⟩,⟨Z776,(R (R Z1761 u66 66) u100 100),(R u101 Z2729 101),Z3967⟩,⟨(R u82 Z997 82),(R Z2086 u43 43),(R u57 Z2926 57),Z4068⟩⟩,⟨⟨(R u71 Z320 71),Z1360,Z2366,Z3322⟩,⟨Z605,Z1580,(R (R (R Z2565 u18 18) u58 58) u178 178),Z3900⟩,⟨Z802,(R u37 Z1874 37),Z2781,Z3988⟩,⟨(R Z1072 u69 69),(R u74 Z2156 74),(R u124 (R u121 Z2974 121) 124),Z4094⟩⟩,⟨⟨(R u71 Z366 71),Z1426,(R Z2408 u43 43),Z3427⟩,⟨(R u7 Z707 7),Z1605,Z2623,Z3928⟩,⟨(R u82 Z894 82),(R u37 Z1910 37),Z2817,Z4011⟩,⟨(R u7 Z1143 7),(R u36 Z2241 36),(R u124 (R Z3102 u123 123) 124),(R Z4125 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z61 u10 10) u18 18) u130 130),(R Z4158 u56 56),(R (R (R Z61 u10 10) u18 18) u130 130),(R (R (R Z61 u10 10) u18 18) u130 130)⟩,(R Z1205 u56 56),(R u101 Z2310 101),(R u121 Z3149 121)⟩,⟨(R (R u74 (R Z492 u66 66) 74) u90 90),(R u94 Z1530 94),Z2463,Z3670⟩,⟨Z761,(R u101 (R u65 Z1703 65) 101),(R u124 Z2682 124),Z3953⟩,⟨Z958,Z2011,(R Z2906 u128 128),Z4052⟩⟩,⟨⟨(R u36 Z161 36),(R u57 Z1248 57),Z2345,(R Z3237 u191 191)⟩,⟨(R (R (R Z569 u10 10) u28 28) u140 140),Z1559,(R u121 Z2516 121),Z3823⟩,⟨Z782,(R Z1814 u100 100),(R u101 Z2742 101),Z3973⟩,⟨Z1001,(R u121 (R u107 Z2106 107) 121),(R u121 Z2931 121),Z4073⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z1364 u28 28) u155 155),Z2370,Z3372⟩,⟨(R Z625 u5 5),Z1584,Z2579,Z3906⟩,⟨Z806,(R u101 Z1890 101),Z2790,Z3993⟩,⟨Z1092,(R u107 Z2201 107),(R u121 Z2980 121),Z4100⟩⟩,⟨⟨(R u71 Z370 71),(R u124 Z1430 124),(R u107 Z2415 107),Z3469⟩,⟨(R u7 Z716 7),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2639,(R Z3932 u56 56)⟩,⟨(R u82 (R Z913 u66 66) 82),(R u37 Z1915 37),Z2833,Z4016⟩,⟨(R u7 Z1149 7),(R u107 Z2256 107),(R u57 Z3106 57),Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4138,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u71 Z1172 71),(R u124 Z2268 124),(R u57 Z3117 57)⟩,⟨(R u74 (R u65 Z415 65) 74),(R Z1441 u90 90),Z2435,Z3545⟩,⟨(R u71 Z736 71),(R u94 Z1634 94),(R Z2646 u123 123),Z3939⟩,⟨Z919,(R u101 Z1937 101),Z2843,Z4039⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4167,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1221,Z2329,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z519 u43 43),(R u94 Z1541 94),(R Z2484 u128 128),Z3749⟩,⟨Z769,(R u36 Z1727 36),(R Z2696 u100 100),Z3959⟩,⟨Z976,Z2053,(R u57 Z2919 57),Z4059⟩⟩,⟨⟨Z267,(R u121 Z1276 121),Z2351,(R (R Z3259 u123 123) u128 128)⟩,⟨Z578,Z1565,(R u121 Z2532 121),Z3866⟩,⟨Z794,(R u36 Z1837 36),Z2762,Z3979⟩,⟨Z1025,(R (R (R Z2140 u10 10) u58 58) u170 170),(R u121 Z2940 121),Z4085⟩⟩,⟨⟨Z334,Z1373,Z2375,Z3384⟩,⟨Z654,Z1592,Z2614,Z3914⟩,⟨(R u82 (R u65 Z840 65) 82),(R u101 Z1898 101),Z2795,Z4000⟩,⟨(R u94 (R u82 Z1113 82) 94),(R (R u107 Z2220 107) u123 123),(R u124 Z3092 124),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4149 u56 56),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1183,(R u37 Z2285 37),(R u121 Z3132 121)⟩,⟨(R u74 Z467 74),(R (R Z1469 u30 30) u157 157),Z2450,Z3613⟩,⟨(R u71 Z746 71),(R Z1657 u128 128),(R u36 Z2657 36),Z3944⟩,⟨Z926,(R u37 (R u7 Z1971 7) 37),Z2858,Z4044⟩⟩,⟨⟨Z141,Z1227,Z2335,(R u94 Z3202 94)⟩,⟨(R u107 Z529 107),(R u94 (R Z1552 u90 90) 94),Z2488,Z3756⟩,⟨Z773,Z1732,(R u37 Z2710 37),Z3964⟩,⟨(R (R (R Z992 u18 18) u28 28) u148 148),Z2064,(R u57 Z2923 57),Z4064⟩⟩,⟨⟨Z293,(R Z1282 u90 90),Z2361,Z3318⟩,⟨Z597,Z1571,Z2553,Z3897⟩,⟨Z799,(R (R u36 Z1842 36) u164 164),Z2773,Z3984⟩,⟨(R Z1049 u5 5),(R u74 Z2147 74),(R u121 Z2944 121),Z4091⟩⟩,⟨⟨(R u7 Z341 7),(R Z1392 u123 123),Z2385,Z3390⟩,⟨(R (R (R Z678 u10 10) u30 30) u142 142),Z1598,(R Z2619 u179 179),Z3925⟩,⟨(R u65 Z854 65),Z1905,Z2802,Z4007⟩,⟨(R u7 Z1137 7),(R u36 Z2234 36),(R (R u124 (R Z3099 u123 123) 124) u128 128),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4154 u56 56),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1194,(R Z2299 u173 173),(R u121 Z3142 121)⟩,⟨(R (R u74 (R Z487 u66 66) 74) u90 90),Z1499,(R (R Z2459 u64 64) u176 176),Z3665⟩,⟨Z754,(R u37 (R u1 Z1678 1) 37),Z2677,Z3949⟩,⟨Z948,(R u101 (R u71 Z1997 71) 101),Z2892,Z4049⟩⟩,⟨⟨Z158,(R u57 (R u26 Z1242 26) 57),Z2341,(R (R Z3232 u64 64) u191 191)⟩,⟨Z546,Z1556,(R u57 Z2499 57),Z3817⟩,⟨Z777,(R (R Z1762 u66 66) u100 100),(R u101 Z2734 101),Z3969⟩,⟨(R u82 Z998 82),(R u121 (R u107 Z2093 107) 121),(R u57 Z2927 57),Z4069⟩⟩,⟨⟨(R u71 Z321 71),Z1361,Z2367,Z3324⟩,⟨Z606,Z1581,(R (R (R Z2566 u18 18) u58 58) u178 178),Z3901⟩,⟨Z803,(R u37 Z1885 37),Z2783,Z3989⟩,⟨Z1076,(R u74 Z2158 74),(R u124 (R u121 Z2975 121) 124),(R Z4095 u56 56)⟩⟩,⟨⟨(R u71 Z367 71),(R u124 Z1427 124),(R u107 Z2409 107),Z3443⟩,⟨(R u7 Z710 7),Z1606,Z2626,Z3929⟩,⟨(R u82 Z897 82),(R u37 Z1911 37),Z2824,Z4012⟩,⟨(R u7 Z1145 7),(R u107 Z2250 107),(R (R u124 (R Z3103 u123 123) 124) u128 128),Z4128⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4160,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1206 u56 56),(R u101 Z2311 101),(R u121 Z3150 121)⟩,⟨Z493,(R u94 Z1534 94),Z2468,Z3689⟩,⟨Z762,(R u101 (R u65 Z1704 65) 101),(R u124 Z2684 124),Z3954⟩,⟨Z964,(R u36 Z2022 36),(R Z2907 u128 128),Z4054⟩⟩,⟨⟨Z184,(R u57 Z1250 57),Z2346,Z3251⟩,⟨(R (R (R Z570 u10 10) u28 28) u140 140),Z1560,(R u121 Z2519 121),Z3824⟩,⟨Z787,(R u36 Z1822 36),Z2748,Z3974⟩,⟨(R u82 Z1007 82),Z2117,(R u121 Z2932 121),Z4074⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1365 u28 28) u155 155),Z2371,Z3373⟩,⟨Z629,Z1585,Z2588,Z3907⟩,⟨Z811,(R u101 Z1891 101),Z2791,Z3994⟩,⟨(R (R (R Z1097 u18 18) u30 30) u150 150),(R u107 Z2203 107),(R u57 Z3010 57),Z4101⟩⟩,⟨⟨Z387,Z1437,Z2418,Z3501⟩,⟨(R u7 Z719 7),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z2641 u123 123),Z3935⟩,⟨(R (R u82 (R Z914 u66 66) 82) u90 90),(R u101 Z1932 101),Z2834,Z4034⟩,⟨(R u71 Z1161 71),(R u124 (R u107 Z2259 107) 124),(R u57 Z3110 57),Z4133⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2455598 ok2455598)
