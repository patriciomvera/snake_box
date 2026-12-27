import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3326223) (lf 286725) (lf 286725)) (node (lf 53328528777241) (lf 102266661453876) (lf 53328528777241) (lf 53328528777241)) (lf 12550840493) (lf 51133398294557)) (node (node (lf 42334217805837) (lf 3375425) (lf 42334217805837) (lf 42334217805837)) (node (lf 125905424130181) (lf 16913031292) (lf 125905424130181) (lf 125905424130181)) (lf 55530236715013) (lf 7181492323)) (node (node (lf 46732801155093) (lf 3539307) (lf 46732801155093) (lf 46732801155093)) (lf 1053944578930204834) (lf 1053962173398220994) (lf 59930565189677)) (node (node (lf 1269787) (lf 92369177608216) (lf 1269787) (lf 1269787)) (lf 12282405043) (lf 12544200348022960848916) (lf 2040054))) (node (node (node (lf 4630683653) (lf 3293467) (lf 4630683653) (lf 4630683653)) (node (lf 88521223381137) (lf 12214362166) (lf 88521223381137) (lf 88521223381137)) (lf 1135012671697354924) (lf 139103053766869)) (node (node (lf 1433745) (lf 3293515) (lf 1433745) (lf 1433745)) (node (lf 88858040197222780681601030) (lf 2031695) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 7822338331541218279556) (lf 13134568226422339960868)) (node (node (lf 117108257235077) (lf 3449251) (lf 117108257235077) (lf 117108257235077)) (lf 7449468971) (lf 15906611405) (lf 132507057627309)) (node (node (lf 120409073901723) (lf 16644243480) (lf 120409073901723) (lf 120409073901723)) (lf 12148170901) (lf 1540282755513466902) (lf 16980598971))) (node (node (node (lf 581639) (lf 3309863) (lf 581639) (lf 581639)) (node (lf 11208532131) (lf 13893058618) (lf 11208532131) (lf 11208532131)) (lf 106115691405471) (lf 6510338139)) (node (node (lf 14026940557) (lf 3408215) (lf 14026940557) (lf 14026940557)) (node (lf 57727649128487) (lf 16644866148) (lf 57727649128487) (lf 57727649128487)) (lf 99135754527523827993837576) (lf 131407143526599)) (node (node (lf 3691241495) (lf 3539327) (lf 3691241495) (lf 3691241495)) (lf 1450033) (lf 53331750363153) (lf 132507192107185)) (node (node (lf 14832345243) (lf 16644276252) (lf 14832345243) (lf 14832345243)) (lf 135802505322647) (lf 123709622493337) (lf 210014909087838))) (node (node (node (lf 92918464454789) (lf 3522869) (lf 92918464454789) (lf 92918464454789)) (node (lf 29140078338053) (lf 126456722931776) (lf 29140078338053) (lf 29140078338053)) (lf 12953460897) (lf 12986944728738332016672)) (node (node (lf 10134659219) (lf 3342691) (lf 10134659219) (lf 10134659219)) (lf 96768365985928) (lf 972891882211819656) (lf 1925227)) (node (node (lf 84628054144109948558278664) (lf 13422878792) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 132504104607917) (lf 6107603027) (lf 2056439)) (node (node (lf 12819112095) (lf 16107503656) (lf 12819112095) (lf 12819112095)) (lf 3557105689) (lf 104576584825608357357961242) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 3522835) (lf 1335429) (lf 1335429)) (node (lf 35736342700049) (lf 109963242962996) (lf 35736342700049) (lf 35736342700049)) (lf 16980074653) (lf 53332555767837)) (node (node (lf 774704907479523460) (lf 3547567) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 125906229436549) (lf 126457259802696) (lf 125906229436549) (lf 125906229436549)) (lf 97926090784102505085681668) (lf 15772459235)) (node (node (lf 46732801122309) (lf 3244399) (lf 46732801122309) (lf 46732801122309)) (lf 11068532859376786292772) (lf 7315529805) (lf 59930162339885)) (node (node (lf 50029725442067) (lf 102264782405656) (lf 50029725442067) (lf 50029725442067)) (lf 12550856883) (lf 121510330785989) (lf 2056315))) (node (node (node (lf 11074084997) (lf 3522845) (lf 11074084997) (lf 11074084997)) (node (lf 123708011454621) (lf 13893025846) (lf 123708011454621) (lf 123708011454621)) (lf 1564735) (lf 123709890928797)) (node (node (lf 1433759) (lf 3490125) (lf 1433759) (lf 1433759)) (node (lf 100617059377319) (lf 123159530176596) (lf 100617059377319) (lf 100617059377319)) (lf 6912811079) (lf 129757741858980)) (node (node (lf 117110136348821) (lf 3391869) (lf 117110136348821) (lf 117110136348821)) (lf 91277957943850287122169894) (lf 663631) (lf 9298226494919463764140)) (node (node (lf 1286173) (lf 100066027552796) (lf 1286173) (lf 1286173)) (lf 3691405351) (lf 6510288981) (lf 2072701))) (node (node (node (lf 1630343) (lf 3195179) (lf 1630343) (lf 1630343)) (node (lf 12013854883) (lf 126456320278586) (lf 12013854883) (lf 12013854883)) (lf 105015911309471) (lf 778331)) (node (node (lf 11879587985) (lf 3539287) (lf 11879587985) (lf 11879587985)) (node (lf 7046766629) (lf 138553901154406) (lf 7046766629) (lf 7046766629)) (lf 110514274869385) (lf 131407143297191)) (node (node (lf 100615985504407) (lf 11274616839) (lf 100615985504407) (lf 100615985504407)) (lf 26941055115281) (lf 132505178579145) (lf 132507124990128)) (node (node (lf 14832345237) (lf 100066832859176) (lf 14832345237) (lf 14832345237)) (lf 1107989974220161174) (lf 136904298930377) (lf 1720442135247568958))) (node (node (node (lf 92919001391241) (lf 3506487) (lf 92919001391241) (lf 92919001391241)) (node (lf 88255274378863047984037892) (lf 13423370312) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 680003) (lf 123709890961569)) (node (node (lf 10403111059) (lf 3457381) (lf 10403111059) (lf 10403111059)) (lf 58826892337187) (lf 745551) (lf 7181459499)) (node (node (lf 88520954929289) (lf 15033171975) (lf 88520954929289) (lf 88520954929289)) (lf 132503030800529) (lf 14698586323) (lf 2056419)) (node (node (lf 14966579355) (lf 102266124582956) (lf 14966579355) (lf 14966579355)) (lf 1531963) (lf 14832853147) (lf 3547567)))) (node (node (node (node (lf 1335443) (lf 3277079) (lf 1335443) (lf 1335443)) (node (lf 87046200935750735069642768) (lf 123157382692916) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 12953428125) (lf 68725718556749)) (node (node (lf 918828892453707908) (lf 3408201) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8412526040113556504708) (lf 14227767375) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 125907840344261) (lf 15772442787)) (node (node (lf 117108257235091) (lf 3482023) (lf 117108257235091) (lf 117108257235091)) (lf 11611185293) (lf 7315628109) (lf 139104396091627)) (node (node (lf 10404369013426501148690) (lf 109961363914776) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12550824083) (lf 119311307415701) (lf 8389615675))) (node (node (node (lf 13221601413) (lf 3359011) (lf 13221601413) (lf 13221601413)) (node (lf 123708011454609) (lf 126456051843126) (lf 123708011454609) (lf 123708011454609)) (lf 4362592287) (lf 139103053717661)) (node (node (lf 1140957193) (lf 3342673) (lf 1140957193) (lf 1140957193)) (node (lf 127005338427555) (lf 16644735060) (lf 127005338427555) (lf 127005338427555)) (lf 1035941177349128326) (lf 1892455)) (node (node (lf 7822230220957885309074) (lf 3506557) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 16040468655) (lf 1712335) (lf 13503516619794991923246)) (node (node (lf 51129237069837) (lf 109961632350236) (lf 51129237069837) (lf 51129237069837)) (lf 3691307031) (lf 6510288921) (lf 1711436586065690716))) (node (node (node (lf 40133852209157) (lf 3522861) (lf 40133852209157) (lf 40133852209157)) (node (lf 55528088969251) (lf 12885450816) (lf 55528088969251) (lf 55528088969251)) (lf 860289795624386718) (lf 122610177917086)) (node (node (lf 1204243) (lf 3318163) (lf 1204243) (lf 1204243)) (lf 97318121824421) (lf 119311039013061) (lf 1108012517094375590)) (node (node (lf 819742003734659206) (lf 12080701492) (lf 819742003734659206) (lf 819742003734659206)) (lf 97318524526761) (lf 132506252353737) (lf 132506990543024)) (node (node (lf 6375612447) (lf 13087604776) (lf 6375612447) (lf 6375612447)) (lf 4362526773) (lf 1117015867454554312) (lf 3227907))) (node (node (node (lf 6198790635083801870468) (lf 3309881) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 99517413499043) (lf 15033983072) (lf 99517413499043) (lf 99517413499043)) (lf 1728707) (lf 1013431976714764448)) (node (node (lf 1220629) (lf 3408231) (lf 1220629) (lf 1220629)) (lf 10994736881380318601250) (lf 1679555) (lf 16846266603)) (node (node (lf 119307280490633) (lf 15436144742) (lf 119307280490633) (lf 119307280490633)) (lf 1466419) (lf 1744981) (lf 1859763)) (node (node (lf 8191210140627843104918) (lf 116559775957036) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 94905178124557991190806554) (lf 14698569883) (lf 3293449)))) (node (node (node (node (lf 1089541) (lf 3522841) (lf 1089541) (lf 1089541)) (node (lf 123705863954589) (lf 16644472884) (lf 123705863954589) (lf 123705863954589)) (lf 16980025517) (lf 105181121531399715726917660)) (node (node (lf 647215) (lf 3162443) (lf 647215) (lf 647215)) (node (lf 56628003282983) (lf 15301640271) (lf 56628003282983) (lf 56628003282983)) (lf 125907571875973) (lf 13134568226422340206628)) (node (node (lf 86321931657349) (lf 3473779) (lf 86321931657349) (lf 86321931657349)) (lf 1433647) (lf 15906513101) (lf 132507057823949)) (node (node (lf 102814874558611) (lf 123155503644696) (lf 102814874558611) (lf 102814874558611)) (lf 3557187605) (lf 972894631594852500) (lf 8255266875))) (node (node (node (lf 7231862348606289805445) (lf 3178789) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1335331) (lf 105565599039546) (lf 1335331) (lf 1335331)) (lf 4228309023) (lf 9298167940976811278492)) (node (node (lf 5436088337) (lf 3473749) (lf 5436088337) (lf 5436088337)) (node (lf 8486285992611741450374) (lf 16107962464) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 40136939708425) (lf 13208364209916567371814)) (node (node (lf 1677910035) (lf 3408255) (lf 1677910035) (lf 1677910035)) (lf 12819226791) (lf 1712209) (lf 131407411994799)) (node (node (lf 10478164982626875817996) (lf 123155772080156) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 105015642841239) (lf 48933972287513) (lf 16980484317))) (node (node (node (lf 40134926082057) (lf 3391797) (lf 40134926082057) (lf 40134926082057)) (node (lf 29140078370853) (lf 13893107776) (lf 29140078370853) (lf 29140078370853)) (lf 4362477601) (lf 12986944728738600517712)) (node (node (lf 1812127763) (lf 3473761) (lf 1812127763) (lf 1812127763)) (lf 792726454291169416) (lf 972891882211819716) (lf 57731273498665)) (node (node (lf 2214797335) (lf 12483354682) (lf 2214797335) (lf 2214797335)) (lf 132504104607919) (lf 8265082710607389065360) (lf 811091)) (node (node (lf 6375596055) (lf 116559507521576) (lf 6375596055) (lf 6375596055)) (lf 4362526745) (lf 1117015867454455960) (lf 3293443))) (node (node (node (lf 24740957921293) (lf 3473723) (lf 24740957921293) (lf 24740957921293)) (node (lf 95119098552453) (lf 1966275) (lf 95119098552453) (lf 95119098552453)) (lf 55530505183301) (lf 1859683)) (node (node (lf 46732801122323) (lf 3539303) (lf 46732801122323) (lf 46732801122323)) (lf 129205167022243) (lf 1925327) (lf 16040943787)) (node (node (lf 972865490711134356) (lf 2031751) (lf 972865490711134356) (lf 972865490711134356)) (lf 3557187603) (lf 51132995510293) (lf 16712130743)) (node (node (lf 53328528793629) (lf 16107536428) (lf 53328528793629) (lf 53328528793629)) (lf 12953542837) (lf 53332555817045) (lf 3211535))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3440913) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 35736342732817) (lf 105565196386356) (lf 35736342732817) (lf 35736342732817)) (lf 12550840477) (lf 68725718605853)) (node (node (lf 9887797112474236461060) (lf 3408193) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 99517413499013) (lf 13422420040) (lf 99517413499013) (lf 99517413499013)) (lf 55531042086981) (lf 6913024035)) (node (node (lf 29139004465157) (lf 3309933) (lf 29139004465157) (lf 29139004465157)) (lf 1417261) (lf 1679437) (lf 68726792478765)) (node (node (lf 17044376608787) (lf 94568200896536) (lf 17044376608787) (lf 17044376608787)) (lf 12550840499) (lf 12544200349672429617172) (lf 16712122584))) (node (node (node (lf 4630814725) (lf 3326235) (lf 4630814725) (lf 4630814725)) (node (lf 106113677893785) (lf 13087719478) (lf 106113677893785) (lf 106113677893785)) (lf 1135012671697289372) (lf 121510733455517)) (node (node (lf 1695889) (lf 3342667) (lf 1695889) (lf 1695889)) (node (lf 88859811084653856798556166) (lf 2031823) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 8412634141899923931268) (lf 125909316706469)) (node (node (lf 117110136316053) (lf 3187075) (lf 117110136316053) (lf 117110136316053)) (lf 4228243495) (lf 14832738445) (lf 139104127590605)) (node (node (lf 837756402579759250) (lf 138548666662936) (lf 837756402579759250) (lf 837756402579759250)) (lf 12148056213) (lf 1540279456575832086) (lf 16846250171))) (node (node (node (lf 1122439) (lf 3375401) (lf 1122439) (lf 1122439)) (node (lf 11476967587) (lf 116560715481146) (lf 11476967587) (lf 11476967587)) (lf 106115691372719) (lf 6510338139)) (node (node (lf 10805715081) (lf 3424599) (lf 10805715081) (lf 10805715081)) (node (lf 2751782921) (lf 138553766936676) (lf 2751782921) (lf 2751782921)) (lf 99135754527527676485877768) (lf 131407143526567)) (node (node (lf 84022336846697872777953286) (lf 10200743943) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 26941189365801) (lf 12396576851988690042896) (lf 132507191877809)) (node (node (lf 14832378013) (lf 138548935098396) (lf 14832378013) (lf 14832378013)) (lf 135801968320663) (lf 136903762026697) (lf 210014909087806))) (node (node (node (lf 92919001325701) (lf 3359031) (lf 92919001325701) (lf 92919001325701)) (node (lf 55528894341157) (lf 16107700288) (lf 55528894341157) (lf 55528894341157)) (lf 106115624206496) (lf 123710025212121)) (node (node (lf 10403094675) (lf 3375461) (lf 10403094675) (lf 10403094675)) (lf 1400875) (lf 972891882211803272) (lf 7449976939)) (node (node (lf 88520954929301) (lf 1695879) (lf 88520954929301) (lf 88520954929301)) (lf 132503030833297) (lf 5704933395) (lf 2023651)) (node (node (lf 14966595743) (lf 16644374568) (lf 14966595743) (lf 14966595743)) (lf 4362412057) (lf 14967087323) (lf 3457285)))) (node (node (node (node (lf 1597573) (lf 3178773) (lf 1597573) (lf 1597573)) (node (lf 53330676293657) (lf 12080242740) (lf 53330676293657) (lf 53330676293657)) (lf 12953493677) (lf 68725987057741)) (node (node (lf 918820095555379332) (lf 3178821) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 6641602578041397330052) (lf 16107765832) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 97926681079912863791333380) (lf 15369789603)) (node (node (lf 83418980732527781374738436) (lf 3285391) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11068532857727317475340) (lf 5436448781) (lf 68726792233005)) (node (node (lf 50031738724379) (lf 105563317338136) (lf 50031738724379) (lf 50031738724379)) (lf 12282388643) (lf 121510330785941) (lf 1024123))) (node (node (node (lf 13221568645) (lf 3522847) (lf 13221568645) (lf 13221568645)) (node (lf 106113677861009) (lf 116560447045686) (lf 106113677861009) (lf 106113677861009)) (lf 4362592315) (lf 139103322218701)) (node (node (lf 1695919) (lf 3178833) (lf 1695919) (lf 1695919)) (node (lf 127005338443943) (lf 125358553464916) (lf 127005338443943) (lf 127005338443943)) (lf 98531217785703672605851654) (lf 125909249589412)) (node (node (lf 117110136283269) (lf 3416479) (lf 117110136283269) (lf 117110136283269)) (lf 11879702699) (lf 647239) (lf 1957999)) (node (node (lf 18143888236565) (lf 102265050841116) (lf 18143888236565) (lf 18143888236565)) (lf 3691405335) (lf 5973385289) (lf 1711436586065690716))) (node (node (node (lf 1122313) (lf 3309867) (lf 1122313) (lf 1122313)) (node (lf 8338730055520019054755) (lf 16107651130) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 864796144299327662) (lf 778271)) (node (node (lf 14027071633) (lf 3359067) (lf 14027071633) (lf 14027071633)) (node (lf 7046832169) (lf 2031856) (lf 7046832169) (lf 7046832169)) (lf 119311039013063) (lf 1108016365720846534)) (node (node (lf 100615985488019) (lf 11275395112) (lf 100615985488019) (lf 100615985488019)) (lf 35737416605713) (lf 114912724066449) (lf 1085498367919390896)) (node (node (lf 8117288054694580748428) (lf 102265856147496) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1107986125593821334) (lf 123709622395033) (lf 3162371))) (node (node (node (lf 110511187435657) (lf 3522871) (lf 110511187435657) (lf 110511187435657)) (node (lf 95119098552483) (lf 14227767363) (lf 95119098552483) (lf 95119098552483)) (lf 811075) (lf 123709890896033)) (node (node (lf 12013723795) (lf 3506533) (lf 12013723795) (lf 12013723795)) (lf 58827831877675) (lf 876623) (lf 109412288176133265261609002)) (node (node (lf 119307817394327) (lf 15033491552) (lf 119307817394327) (lf 119307817394327)) (lf 132504104607889) (lf 14295916691) (lf 2056403)) (node (node (lf 12819095703) (lf 105564659515436) (lf 12819095703) (lf 12819095703)) (lf 11585104751532957909034) (lf 14967070931) (lf 3383707)))) (node (node (node (node (lf 1597587) (lf 3326231) (lf 1597587) (lf 1597587)) (node (lf 87046201075363972919787536) (lf 125356405981236) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 16980123821) (lf 51132995575837)) (node (node (lf 647185) (lf 3424585) (lf 647185) (lf 647185)) (node (lf 8412526040113757855876) (lf 14228774996) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 112713432342661) (lf 1876069)) (node (node (lf 99516339626131) (lf 3359091) (lf 99516339626131) (lf 99516339626131)) (lf 15906218149) (lf 100344827939109294114897932) (lf 132507057873069)) (node (node (lf 87421711769747) (lf 10201194520) (lf 87421711769747) (lf 87421711769747)) (lf 6863008549520194945170) (lf 121510330671253) (lf 1007723))) (node (node (node (lf 11074183301) (lf 3391779) (lf 11074183301) (lf 11074183301)) (node (lf 7084274890716363292816) (lf 16107618358) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 4228341815) (lf 139103053652125)) (node (node (lf 2214731789) (lf 3375445) (lf 2214731789) (lf 2214731789)) (node (lf 127005875298467) (lf 138552693194836) (lf 127005875298467) (lf 127005875298467)) (lf 1646665) (lf 61029942616163)) (node (node (lf 7822230220957683957892) (lf 3539325) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11745452199) (lf 1695943) (lf 132507192090855)) (node (node (lf 51129505521685) (lf 10469629980) (lf 51129505521685) (lf 51129505521685)) (lf 30239992635415) (lf 5973286937) (lf 208915598770268))) (node (node (node (lf 40134925950981) (lf 3457327) (lf 40134925950981) (lf 40134925950981)) (node (lf 29140078338083) (lf 13087801408) (lf 29140078338083) (lf 29140078338083)) (lf 1581121) (lf 1843297)) (node (node (lf 1543675923) (lf 3375457) (lf 1543675923) (lf 1543675923)) (lf 92919941079177) (lf 114912455598217) (lf 1108016365720617126)) (node (node (lf 1253401) (lf 12214255623) (lf 1253401) (lf 1253401)) (lf 132503030849709) (lf 123709085524113) (lf 1007715)) (node (node (lf 2080595991) (lf 109962437656616) (lf 2080595991) (lf 2080595991)) (lf 3691421737) (lf 1008925627771322520) (lf 3252619))) (node (node (node (lf 7379382255801213173892) (lf 3359035) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 125905692565667) (lf 15301640259) (lf 125905692565667) (lf 125905692565667)) (lf 1859779) (lf 1013431976714698912)) (node (node (lf 15944596496403) (lf 3424615) (lf 15944596496403) (lf 15944596496403)) (lf 96218878664867) (lf 1794253) (lf 15906726059)) (node (node (lf 119307817394313) (lf 1966087) (lf 119307817394313) (lf 119307817394313)) (lf 3691421747) (lf 48933972369477) (lf 1728691)) (node (node (lf 1318945) (lf 123156845821996) (lf 1318945) (lf 1318945)) (lf 12819325099) (lf 16846119067) (lf 3326217)))) (node (node (node (node (lf 872488965) (lf 3195163) (lf 872488965) (lf 872488965)) (node (lf 106113677910169) (lf 138550545711156) (lf 106113677910169) (lf 106113677910169)) (lf 16980025501) (lf 123709890978005)) (node (node (lf 9961593105864873607174) (lf 3195211) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 56628540153895) (lf 15302516836) (lf 56628540153895) (lf 56628540153895)) (lf 125908377247941) (lf 107598382910851810972958756)) (node (node (lf 99516339658901) (lf 3506547) (lf 99516339658901) (lf 99516339658901)) (lf 3288719399) (lf 14832738501) (lf 132507057823917)) (node (node (lf 120407060603027) (lf 125354526933016) (lf 120407060603027) (lf 120407060603027)) (lf 3557072917) (lf 990909030104334484) (lf 8255135803))) (node (node (node (lf 73735) (lf 3211559) (lf 73735) (lf 73735)) (node (lf 2886000675) (lf 12482797626) (lf 2886000675) (lf 2886000675)) (lf 96111964126363120197550110) (lf 9298154428528259072156)) (node (node (lf 82209907429036952849055752) (lf 3490133) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8486322024707295297670) (lf 16644833376) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 57729796874309) (lf 13208337187768711561254)) (node (node (lf 2080579607) (lf 3441023) (lf 2080579607) (lf 2080579607)) (lf 16040452263) (lf 53331750395977) (lf 1080995317913600174)) (node (node (lf 10478164982626875768844) (lf 125354795368476) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 100617327796375) (lf 53332287234073) (lf 139105000063196))) (node (node (node (lf 79790579942186610048679940) (lf 3424565) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 55528357437477) (lf 116561118134336) (lf 55528357437477) (lf 55528357437477)) (lf 1441187619047604256) (lf 106389051217826615441096736)) (node (node (lf 3422740499) (lf 3490145) (lf 3422740499) (lf 3422740499)) (lf 96768366002340) (lf 7969930299079227113608) (lf 57731273269289)) (node (node (lf 1677910025) (lf 12885426183) (lf 1677910025) (lf 1677910025)) (lf 106114751766697) (lf 8855446076609906966672) (lf 811059)) (node (node (lf 86441664369572614550798358) (lf 123156577386536) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 3691323417) (lf 1794139) (lf 3326211))) (node (node (node (lf 42333143965709) (lf 3522875) (lf 42333143965709) (lf 42333143965709)) (node (lf 125905692598437) (lf 2031683) (lf 125905692598437) (lf 125905692598437)) (lf 42336097181701) (lf 6913040483)) (node (node (lf 15944596496389) (lf 3178857) (lf 15944596496389) (lf 15944596496389)) (lf 837765199746654370) (lf 1794243) (lf 9224444023324234498218)) (node (node (lf 972861642219094152) (lf 16912449543) (lf 972861642219094152) (lf 972861642219094152)) (lf 3959873587) (lf 12544200349672429731908) (lf 16577781943)) (node (node (lf 35736342749209) (lf 16644407340) (lf 35736342749209) (lf 35736342749209)) (lf 12953542829) (lf 68725987057755) (lf 3244303))))) (node (node (node (node (node (lf 1106053) (lf 3490065) (lf 1106053) (lf 1106053)) (node (lf 53328528777233) (lf 12080144436) (lf 53328528777233) (lf 53328528777233)) (lf 16980074677) (lf 53332555767885)) (node (node (lf 86321394720901) (lf 3506497) (lf 86321394720901) (lf 86321394720901)) (node (lf 125906229502117) (lf 116561655005256) (lf 125906229502117) (lf 125906229502117)) (lf 55530505150469) (lf 106993846205060452603936802)) (node (node (lf 46731190509573) (lf 3162479) (lf 46731190509573) (lf 46731190509573)) (lf 59926672416811) (lf 5436448837) (lf 68726792429645)) (node (node (lf 32437673631771) (lf 98966247473176) (lf 32437673631771) (lf 32437673631771)) (lf 12148170915) (lf 121510599237843) (lf 16712122584))) (node (node (node (lf 78582687194285503361908741) (lf 3440925) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 123705863938201) (lf 109963377180726) (lf 123705863938201) (lf 123705863938201)) (lf 1135009372759752860) (lf 123709890928845)) (node (node (lf 1302663) (lf 3440973) (lf 1302663) (lf 1302663)) (node (lf 100616656707747) (lf 16912449615) (lf 100616656707747) (lf 100616656707747)) (lf 8412670172895966150788) (lf 130307497435301)) (node (node (lf 99516339626117) (lf 3219847) (lf 99516339626117) (lf 99516339626117)) (lf 7449468967) (lf 15906480269) (lf 130307497500845)) (node (node (lf 981871590655615122) (lf 92369446043676) (lf 981871590655615122) (lf 981871590655615122)) (lf 99517749035156) (lf 1540282755513368598) (lf 16846119099))) (node (node (node (lf 1237127) (lf 3408169) (lf 1237127) (lf 1237127)) (node (lf 12013838499) (lf 123157785346106) (lf 12013838499) (lf 12013838499)) (lf 106115691372703) (lf 794719)) (node (node (lf 11879456905) (lf 3473751) (lf 11879456905) (lf 11879456905)) (node (lf 7046766631) (lf 16108011622) (lf 7046766631) (lf 7046766631)) (lf 114912455614661) (lf 135805726941383)) (node (node (lf 87421443301523) (lf 10201653272) (lf 87421443301523) (lf 87421443301523)) (lf 35737416622125) (lf 12396644407632502292496) (lf 132507057660081)) (node (node (lf 10537312397) (lf 94569274638376) (lf 10537312397) (lf 10537312397)) (lf 855784546461073558) (lf 119311307448473) (lf 210014908956734))) (node (node (node (lf 110511187370117) (lf 3424567) (lf 110511187370117) (lf 110511187370117)) (node (lf 55528357404677) (lf 16644571200) (lf 55528357404677) (lf 55528357404677)) (lf 565315) (lf 123710025179345)) (node (node (lf 12013707411) (lf 3391845) (lf 12013707411) (lf 12013707411)) (lf 32438747504683) (lf 647245) (lf 7315742763)) (node (node (lf 84122774184073) (lf 14227767303) (lf 84122774184073) (lf 84122774184073)) (lf 106114751733905) (lf 745555) (lf 2023635)) (node (node (lf 10671579287) (lf 138549740404776) (lf 10671579287) (lf 10671579287)) (lf 1405158271735988248) (lf 14832853203) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3211543) (lf 1204359) (lf 1204359)) (node (lf 53330676293649) (lf 13893009460) (lf 53330676293649) (lf 53330676293649)) (lf 12953493661) (lf 53332555702301)) (node (node (lf 918828891648401540) (lf 3162439) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8412526040113757855906) (lf 16644636744) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 97926681115943859833552900) (lf 15772475619)) (node (node (lf 86321931657363) (lf 3309935) (lf 86321931657363) (lf 86321931657363)) (lf 11068532859376786243596) (lf 6241755205) (lf 13429720636300764741676)) (node (node (lf 50031738740763) (lf 10201096216) (lf 50031738740763) (lf 50031738740763)) (lf 12282388627) (lf 121510599237829) (lf 8389615723))) (node (node (node (lf 10000375941) (lf 3178785) (lf 10000375941) (lf 10000375941)) (node (lf 123705863905425) (lf 123157516910646) (lf 123705863905425) (lf 123705863905425)) (lf 4362592311) (lf 139103053717709)) (node (node (lf 927837191354318982) (lf 3211601) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 127005875314855) (lf 126458065109076) (lf 127005875314855) (lf 127005875314855)) (lf 927851487757353094) (lf 1062975421309026468)) (node (node (lf 6641530511650192507012) (lf 3441021) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11879702695) (lf 778319) (lf 7449960551)) (node (node (lf 15944730714125) (lf 105563585773596) (lf 15944730714125) (lf 15944730714125)) (lf 4228309031) (lf 5973385241) (lf 208915598884972))) (node (node (node (lf 22541129293829) (lf 3440941) (lf 22541129293829) (lf 22541129293829)) (node (lf 1351717) (lf 16644522042) (lf 1351717) (lf 1351717)) (lf 864796144299327646) (lf 123710025195679)) (node (node (lf 14027202705) (lf 3440987) (lf 14027202705) (lf 14027202705)) (node (lf 7046766601) (lf 16913399932) (lf 7046766601) (lf 7046766601)) (lf 114912455614601) (lf 1108016365720846502)) (node (node (lf 711652314142883974) (lf 11543830572) (lf 711652314142883974) (lf 711652314142883974)) (lf 35737416572945) (lf 132506252353741) (lf 1085498367919390896)) (node (node (lf 1302559) (lf 105564391079976) (lf 1302559) (lf 1302559)) (lf 1107989974220062870) (lf 136904298930329) (lf 3187075))) (node (node (node (lf 110512261177481) (lf 3211577) (lf 110512261177481) (lf 110512261177481)) (node (lf 99517145063587) (lf 14228676692) (lf 99517145063587) (lf 99517145063587)) (lf 1614019) (lf 123709622460577)) (node (node (lf 12013756563) (lf 3539301) (lf 12013756563) (lf 12013756563)) (lf 58827831894059) (lf 12175328519692063703106) (lf 16040960235)) (node (node (lf 119307280507017) (lf 15301640199) (lf 119307280507017) (lf 119307280507017)) (lf 7084346957107568115856) (lf 14698569875) (lf 2056371)) (node (node (lf 14966579351) (lf 13087637548) (lf 14966579351) (lf 14966579351)) (lf 11585104751532957909018) (lf 16846151899) (lf 3178761)))) (node (node (node (node (lf 1597603) (lf 3375385) (lf 1597603) (lf 1597603)) (node (lf 88521357631641) (lf 126455917625396) (lf 88521357631641) (lf 88521357631641)) (lf 16980123805) (lf 68725718556701)) (node (node (lf 385055) (lf 3457353) (lf 385055) (lf 385055)) (node (lf 1368103) (lf 15033172047) (lf 1368103) (lf 1368103)) (lf 125908377215173) (lf 59930162520101)) (node (node (lf 117108525670547) (lf 3391859) (lf 117108525670547) (lf 117108525670547)) (lf 15906218125) (lf 14027432133) (lf 139104127639781)) (node (node (lf 102815008792731) (lf 13892780056) (lf 102815008792731) (lf 102815008792731)) (lf 1482805) (lf 990910679573217476) (lf 1007707))) (node (node (node (lf 13221666949) (lf 3457315) (lf 13221666949) (lf 13221666949)) (node (lf 8264866511433774596240) (lf 16644489270) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 4228341807) (lf 8265136760400524181660)) (node (node (lf 3288473613) (lf 3391829) (lf 3288473613) (lf 3288473613)) (node (lf 127005875364007) (lf 125359358771296) (lf 127005875364007) (lf 127005875364007)) (lf 44535120453701) (lf 61029942616135)) (node (node (lf 7822230220957885309060) (lf 3359103) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12819226795) (lf 1827023) (lf 132507192090799)) (node (node (lf 10477894764999764770828) (lf 13892812828) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 11437260579116744491030) (lf 53332287332425) (lf 16980599021))) (node (node (node (lf 40133852274697) (lf 3309873) (lf 40133852274697) (lf 40133852274697)) (node (lf 55528357404707) (lf 109964048269376) (lf 55528357404707) (lf 55528357404707)) (lf 4362592305) (lf 53332690051153)) (node (node (lf 1812111379) (lf 3408225) (lf 1812111379) (lf 1812111379)) (lf 97318121824393) (lf 119310502109321) (lf 9076870067985174806694)) (node (node (lf 13745439023113) (lf 12214919222) (lf 13745439023113) (lf 13745439023113)) (lf 106114751783081) (lf 132505178546321) (lf 1007699)) (node (node (lf 6375596059) (lf 11274936360) (lf 6375596059) (lf 6375596059)) (lf 3691421721) (lf 1117015867454554264) (lf 3260675))) (node (node (node (lf 7379454313395251101828) (lf 3391803) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 125906229436579) (lf 15302418532) (lf 125906229436579) (lf 125906229436579)) (lf 1613893) (lf 1013431976446263456)) (node (node (lf 29139004465171) (lf 3457383) (lf 29139004465171) (lf 29139004465171)) (lf 102815948431523) (lf 1925325) (lf 16040943843)) (node (node (lf 720660063086346376) (lf 1966215) (lf 720660063086346376) (lf 720660063086346376)) (lf 3959857203) (lf 51132995624981) (lf 1126035161941164210)) (node (node (lf 18144022470681) (lf 125355869110316) (lf 18144022470681) (lf 18144022470681)) (lf 12819325083) (lf 9224371956933029675162) (lf 3178765)))) (node (node (node (node (lf 1409359877) (lf 3244315) (lf 1409359877) (lf 1409359877)) (node (lf 123705863954585) (lf 102266795671606) (lf 123705863954585) (lf 123705863954585)) (lf 16979959965) (lf 139103322218715)) (node (node (lf 1187975) (lf 3244363) (lf 1187975) (lf 1187975)) (node (lf 56628540137507) (lf 1966159) (lf 56628540137507) (lf 56628540137507)) (lf 125908377182341) (lf 13134550210374361710628)) (node (node (lf 117108525703317) (lf 3539315) (lf 117108525703317) (lf 117108525703317)) (lf 7449485359) (lf 15906480325) (lf 139104396091597)) (node (node (lf 102815008776339) (lf 126454038577176) (lf 102815008776339) (lf 102815008776339)) (lf 1387137825643986964) (lf 990910679573102740) (lf 16980599019))) (node (node (node (lf 188423) (lf 3227943) (lf 188423) (lf 188423)) (node (lf 3422904355) (lf 109963645616186) (lf 3422904355) (lf 3422904355)) (lf 106115691405495) (lf 9298167940976408625308)) (node (node (lf 9731940489) (lf 3539285) (lf 9731940489) (lf 9731940489)) (node (lf 1384489) (lf 138553498501216) (lf 1384489) (lf 1384489)) (lf 57730333745221) (lf 13208364209916567142438)) (node (node (lf 3691192343) (lf 3473791) (lf 3691192343) (lf 3691192343)) (lf 16040583343) (lf 44535388905489) (lf 1076488969238724782)) (node (node (lf 10805813403) (lf 126454307012636) (lf 10805813403) (lf 10805813403)) (lf 105015642742935) (lf 123709622493385) (lf 8255299679))) (node (node (node (lf 79791760605864921497911300) (lf 3473717) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 55528894308389) (lf 123158187999296) (lf 55528894308389) (lf 55528894308389)) (lf 12953575601) (lf 12986944728738600517664)) (node (node (lf 3422773267) (lf 3514795) (lf 3422773267) (lf 3422773267)) (lf 92919873962120) (lf 936859236700815496) (lf 57731139051561)) (node (node (lf 2214797333) (lf 12886007872) (lf 2214797333) (lf 2214797333)) (lf 97318390276241) (lf 1728595) (lf 679987)) (node (node (lf 10805829787) (lf 125355600674856) (lf 10805829787) (lf 10805829787)) (lf 4362510377) (lf 6376104027) (lf 3350935))) (node (node (node (lf 42334217707533) (lf 3211583) (lf 42334217707533) (lf 42334217707533)) (node (lf 99517145063557) (lf 2031811) (lf 99517145063557) (lf 99517145063557)) (lf 55531042054213) (lf 7181475939)) (node (node (lf 29139004497941) (lf 3359083) (lf 29139004497941) (lf 29139004497941)) (lf 1053937981860438178) (lf 1925315) (lf 1941613)) (node (node (lf 972865490711134344) (lf 16912539772) (lf 972865490711134344) (lf 972865490711134344)) (lf 3959840803) (lf 12544200349672429731860) (lf 136356019617974)) (node (node (lf 53330676293663) (lf 138550008840236) (lf 53330676293663) (lf 53330676293663)) (lf 12953542813) (lf 53332555816989) (lf 3260687))))) (node (node (node (node (node (lf 1204357) (lf 3490067) (lf 1204357) (lf 1204357)) (node (lf 53330676293661) (lf 13087703092) (lf 53330676293661) (lf 53330676293661)) (lf 12550774941) (lf 68725987057749)) (node (node (lf 95117487743109) (lf 3522881) (lf 95117487743109) (lf 95117487743109)) (node (lf 125905692565637) (lf 123158724870216) (lf 125905692565637) (lf 125905692565637)) (lf 55531042021381) (lf 15504023779)) (node (node (lf 46732801187861) (lf 3211631) (lf 46732801187861) (lf 46732801187861)) (lf 59926403964941) (lf 6241787981) (lf 68726792429613)) (node (node (lf 32437539397651) (lf 100065759117336) (lf 32437539397651) (lf 32437539397651)) (lf 12148170899) (lf 119311307530437) (lf 2040024))) (node (node (node (lf 10000343173) (lf 3490077) (lf 10000343173) (lf 10000343173)) (node (lf 106113677893777) (lf 12214460470) (lf 106113677893777) (lf 106113677893777)) (lf 1135012671294636188) (lf 139103322218709)) (node (node (lf 1433735) (lf 3457357) (lf 1433735) (lf 1433735)) (node (lf 127004935774371) (lf 16913129596) (lf 127004935774371) (lf 127004935774371)) (lf 1630279) (lf 129757741859012)) (node (node (lf 117108525670533) (lf 3375485) (lf 117108525670533) (lf 117108525670533)) (lf 7449600047) (lf 8707854109071898083468) (lf 9298240007368015970476)) (node (node (lf 981886983952629915) (lf 98966515908636) (lf 981886983952629915) (lf 981886983952629915)) (lf 1499191) (lf 1777753) (lf 1135045110511911098))) (node (node (node (lf 1368199) (lf 3522857) (lf 1368199) (lf 1368199)) (node (lf 11476983971) (lf 125356808634426) (lf 11476983971) (lf 11476983971)) (lf 105015911309487) (lf 6510338079)) (node (node (lf 14026940553) (lf 3490135) (lf 14026940553) (lf 14026940553)) (node (lf 3288670245) (lf 16644882534) (lf 3288670245) (lf 3288670245)) (lf 119310502125765) (lf 135805726941351)) (node (node (lf 100615582834835) (lf 10470088732) (lf 100615582834835) (lf 100615582834835)) (lf 35737416605737) (lf 12396644407632502259728) (lf 132507124990160)) (node (node (lf 121506572181645) (lf 98967321215016) (lf 121506572181645) (lf 121506572181645)) (lf 1107989974220161190) (lf 136903762026649) (lf 210014103650366))) (node (node (node (lf 110512261111941) (lf 3473719) (lf 110512261111941) (lf 110512261111941)) (node (lf 55528894275589) (lf 138551351017536) (lf 55528894275589) (lf 55528894275589)) (lf 581699) (lf 123709890961617)) (node (node (lf 14161191059) (lf 3424613) (lf 14161191059) (lf 14161191059)) (lf 32438613270563) (lf 876621) (lf 7449960491)) (node (node (lf 119307280507029) (lf 14228185172) (lf 119307280507029) (lf 119307280507029)) (lf 132504104607913) (lf 679955) (lf 2023603)) (node (node (lf 12819095707) (lf 100067101294636) (lf 12819095707) (lf 12819095707)) (lf 1405152774043533336) (lf 16846135515) (lf 3522821)))) (node (node (node (node (lf 1335431) (lf 3227927) (lf 1335431) (lf 1335431)) (node (lf 87045020344130017658339344) (lf 116560312827956) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 16980123829) (lf 68725987057693)) (node (node (lf 918828892453732493) (lf 3375433) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8412490009117514285188) (lf 138551887888456) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 117111747322053) (lf 15504007331)) (node (node (lf 99516071190675) (lf 3342703) (lf 99516071190675) (lf 99516071190675)) (lf 15906250925) (lf 7315497029) (lf 132507057873125)) (node (node (lf 10404368998033204142098) (lf 13087473688) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12550824099) (lf 121510599237781) (lf 8389615707))) (node (node (node (lf 11074117765) (lf 3277089) (lf 11074117765) (lf 11074117765)) (node (lf 123708011454617) (lf 125356540198966) (lf 123708011454617) (lf 123708011454617)) (lf 4362592303) (lf 121510330736797)) (node (node (lf 1187857) (lf 3244369) (lf 1187857) (lf 1187857)) (node (lf 100617059360931) (lf 16107864148) (lf 100617059360931) (lf 100617059360931)) (lf 8486430125394151096454) (lf 129757741613220)) (node (node (lf 7822122132367603810436) (lf 3473789) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12819243183) (lf 909391) (lf 7449927727)) (node (node (lf 51129237069845) (lf 13087506460) (lf 51129237069845) (lf 51129237069845)) (lf 4228309015) (lf 6510288969) (lf 208915598884956))) (node (node (node (lf 40133315338245) (lf 3457325) (lf 40133315338245) (lf 40133315338245)) (node (lf 24741763391523) (lf 138550948364346) (lf 24741763391523) (lf 24741763391523)) (lf 864796144299262110) (lf 123160269275294)) (node (node (lf 7674638256168252833928) (lf 3277149) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 89464347790445215167578120) (lf 16913465468) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 119310502125705) (lf 1071983720075411622)) (node (node (lf 819738705199775878) (lf 12080021511) (lf 819738705199775878) (lf 819738705199775878)) (lf 11215841098488869093392) (lf 132505178579089) (lf 132507124760752)) (node (node (lf 4228128799) (lf 11274838056) (lf 4228128799) (lf 4228128799)) (lf 9076653868811560468630) (lf 136903761928345) (lf 3195139))) (node (node (node (lf 110512261243017) (lf 3277113) (lf 110512261243017) (lf 110512261243017)) (node (lf 125905424130211) (lf 15033172035) (lf 125905424130211) (lf 125905424130211)) (lf 1630403) (lf 1013431976714764496)) (node (node (lf 7748434236364146507923) (lf 3359079) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 10994736874783114616866) (lf 1695949) (lf 15906726115)) (node (node (lf 88520954912905) (lf 15301927012) (lf 88520954912905) (lf 88520954912905)) (lf 8855301943827497320592) (lf 981901281160872082) (lf 1859795)) (node (node (lf 14966841503) (lf 109962706092076) (lf 14966841503) (lf 14966841503)) (lf 11585104749883086422042) (lf 14967070875) (lf 3227913)))) (node (node (node (node (lf 873787397950718084) (lf 3490073) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 106113677910173) (lf 16107601972) (lf 106113677910173) (lf 106113677910173)) (lf 12148121757) (lf 68725718491165)) (node (node (lf 647199) (lf 3490121) (lf 647199) (lf 647199)) (node (lf 56627600613411) (lf 15034081376) (lf 56627600613411) (lf 56627600613411)) (lf 117111478853765) (lf 13134568226422340206660)) (node (node (lf 117110136283283) (lf 3424627) (lf 117110136283283) (lf 117110136283283)) (lf 8707655931444491223180) (lf 14832771277) (lf 139104396091621)) (node (node (lf 120407194837147) (lf 116558433779736) (lf 120407194837147) (lf 120407194837147)) (lf 3557187621) (lf 990910679573217428) (lf 1007675))) (node (node (node (lf 13221798021) (lf 3522851) (lf 13221798021) (lf 13221798021)) (node (lf 8265006124671624773776) (lf 138550679928886) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 4228341791) (lf 9298167940976811344028)) (node (node (lf 5435957257) (lf 3424597) (lf 5435957257) (lf 5435957257)) (node (lf 6715398561535624495238) (lf 126458870415456) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 57729259987013) (lf 13208364209916567371846)) (node (node (lf 1237015) (lf 3383707) (lf 1237015) (lf 1237015)) (lf 16040452267) (lf 1958095) (lf 132507192058031)) (node (node (lf 10478164982626875818004) (lf 116558702215196) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 105015642841255) (lf 53332287332377) (lf 16980599005))) (node (node (node (lf 40134926016521) (lf 3375413) (lf 40134926016521) (lf 40134926016521)) (node (lf 55528894275619) (lf 12885549120) (lf 55528894275619) (lf 55528894275619)) (lf 4362592289) (lf 53332689952801)) (node (node (lf 5570207763) (lf 3440993) (lf 5570207763) (lf 5570207763)) (lf 97318121808009) (lf 119311039013001) (lf 57731273498697)) (node (node (lf 1677910037) (lf 12482723847) (lf 1677910037) (lf 1677910037)) (lf 132503030849705) (lf 132506252353681) (lf 1007667)) (node (node (lf 4228112407) (lf 13892911144) (lf 4228112407) (lf 4228112407)) (lf 4362526761) (lf 1117012018828214424) (lf 3285391))) (node (node (node (lf 7379454317793297612932) (lf 3440955) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 99517413531813) (lf 1966147) (lf 99517413531813) (lf 99517413531813)) (lf 46734412161093) (lf 1013430876934635680)) (node (node (lf 46731190509587) (lf 3506535) (lf 46731190509587) (lf 46731190509587)) (lf 102816082649251) (lf 1794255) (lf 16846282987)) (node (node (lf 7969714099905612644488) (lf 2031623) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3557187619) (lf 46734814781461) (lf 16712130791)) (node (node (lf 35736342749213) (lf 126455380754476) (lf 35736342749213) (lf 35736342749213)) (lf 9224227823600260169882) (lf 1810525) (lf 3162383)))) (node (node (node (node (lf 2483200005) (lf 3277083) (lf 2483200005) (lf 2483200005)) (node (lf 123708011454623) (lf 105565330604086) (lf 123708011454623) (lf 123708011454623)) (lf 864793395117523100) (lf 123709890977949)) (node (node (lf 1302673) (lf 3260747) (lf 1302673) (lf 1302673)) (node (lf 56628540203047) (lf 1966287) (lf 56628540203047) (lf 56628540203047)) (lf 8412670172896167502018) (lf 13134568224772871192612)) (node (node (lf 99516071190661) (lf 3252619) (lf 99516071190661) (lf 99516071190661)) (lf 3154468903) (lf 13758931085) (lf 139104396091565)) (node (node (lf 120407194820755) (lf 16107372568) (lf 120407194820755) (lf 120407194820755)) (lf 12148170917) (lf 1540282755513466950) (lf 16980599003))) (node (node (node (lf 319495) (lf 3260711) (lf 319495) (lf 319495)) (node (lf 87650737709102135901454371) (lf 12482895930) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115691405487) (lf 1826911)) (node (node (lf 11879456909) (lf 3359063) (lf 11879456909) (lf 11879456909)) (node (lf 22542605918217) (lf 16107995236) (lf 22542605918217) (lf 22542605918217)) (lf 99135754527527676485877828) (lf 13208364209366475784230)) (node (node (lf 3691175955) (lf 3506559) (lf 3691175955) (lf 3691175955)) (lf 8781505959783715651750) (lf 53331750395921) (lf 132507192107217)) (node (node (lf 10537361557) (lf 16107405340) (lf 10537361557) (lf 10537361557)) (lf 135802505322663) (lf 136904298930389) (lf 7449862207))) (node (node (node (lf 84122371432581) (lf 3506485) (lf 84122371432581) (lf 84122371432581)) (node (lf 55528088969221) (lf 125357211287616) (lf 55528088969221) (lf 55528088969221)) (lf 12953575585) (lf 12986944728738600452128)) (node (node (lf 82814444134824463330082835) (lf 3309923) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 96768366002312) (lf 972888033719779464) (lf 1621353597059760200)) (node (node (lf 5972893717) (lf 1597575) (lf 5972893717) (lf 5972893717)) (lf 132503030833321) (lf 696403) (lf 1666398938913718322)) (node (node (lf 10805829783) (lf 126455112319016) (lf 10805829783) (lf 10805829783)) (lf 4362510361) (lf 6376087579) (lf 3416479))) (node (node (node (lf 24740957888517) (lf 3350935) (lf 24740957888517) (lf 24740957888517)) (node (lf 125906229469349) (lf 16912449603) (lf 125906229469349) (lf 125906229469349)) (lf 46734143692805) (lf 6778806307)) (node (node (lf 46731190542357) (lf 3457387) (lf 46731190542357) (lf 46731190542357)) (lf 1053944579064430763) (lf 1925339) (lf 68726792478821)) (node (node (lf 972865490711117960) (lf 85772107743256) (lf 972865490711117960) (lf 972865490711117960)) (lf 3959840787) (lf 12544182333624451366932) (lf 16712122584)) (node (node (lf 35736342732825) (lf 100067638165556) (lf 35736342732825) (lf 35736342732825)) (lf 16980123835) (lf 68725718605909) (lf 3293455))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8042d088c38cba1f863f088c298f71d8463cc71d0f7505be061802702de01ca63bc8ef124d31d63c8860f0f5d228e45184ec98e71d942ca4c718c62165a637c6210be931b62a084c297130f2c1e48339171131ae1e282d3074931a662d8bf50f5d319e1d28c658ee61662631c7570eb61ec4630c8e90d31317e2af85ab08fa15fc5c9869698bb1a043418ae698b7181c2be4c598eaa15f262bc29507952d9e23e8b6698ab1ec4629cbf50af931461528b3a974312a435d4b8d8f5623a65d088e8903316fc3c14817971a205a3f4c7e910311fe63fc809a989f14543a84c43849610a46214c4d8b3611d42604c4b8ed619dc28a85949893150c04d88ab12461fda17fc32b05fd311e15683c6988b147c356489d913a13b2621c2e307d52d9e33d8696922719ec2af857f16ce244c4594c418ec21e02489c937122530ee0838609187530fe34e87590afd30ee2da8c3a987b11f45bc4c3b88fa160a61cc27b0d5130de2e68782986b0d9c3a8416982d20b62619c493005a149a618c2a5078d227e24d86ac8faf13b43eb889e95d31da43448ae90f7530be24c86aa985b1ec43a98698985330741408c2898570e041e54c2985ba1aa4355851d00561282588c21d1621309e3c586450c0e1f14610cbd70f5d06963ba83f70ad207940d248bf8c423082149c937117d0a36146800905253096115836508c5202e14082dc8217000c08587cb1246202a611c49b0b2930862b4859a983f1a1c5cf4c1d850212743554c1b8e221d1a60cc7330d1a1b2a60bc149015930561178676982715a42ca4c1186ae02b2607c70f0d121a9a606c1210b31302e032849709bd30261b5835901592266064833101591f363e6889909d9301e32287c6980b24943e74c038f161eb2600c375073a2c0c3d64bff8abe168205bc4c1016e12fa5fec79707d52fee3ab87c497f3286412e8ac097ef0cec19882de97eb24b445bc921116d2fce3ab87ae97e30d9c1704bef86720b7a5f6c4950d4d2fae13f899a97d306645ab4be78d161aa25f2c7071705209e44d84ec8fcb1f9441348b58b861e123efc7df116a15fa409ca5f0e2e298a3eec26b05b1110640984ed0fba228a21fc43f08812f8e32287c4926b06fc1fb47eb8f2e19143f589350f892f86154844707892f7e2e2811d02ed2f7624a859c97b71dbc2cb4bd98aa2172c33b4bd7965a249a5eac36717a70b7c12082e097a310f41e44bcf855202b25e6c5c7023a05ea5e5c35705bd2f2613782dc978f1a1c3534bc58dfa1d2a5e1c7170d512f0637e8bbf8bee1eea38fc35f0e3e1d425dec27717770d7c1704bb98a3a146c3dd4bb7855a0b725dac5cd0f0d2ece3c587070f592ec62b58598975f2bdc35d4bad8f221eba5d5c5a716f12ea61af8aca974f2bdc34e4ba58eee12c25d1c7630d512e0e1868b830f592e86488892e973f12543554b9d854a0e2c1e54b9b845e17340be4b99802e2e5e236846f09bd2e56577869c888311040564b9391d2244445c4b8785522e1c2218b918ece0f325c7c2a507160f125c6c8dd12612e2e1978b8983c202b25c3c44307892e161aa82a905bd20a63f48828970724bc427c911109d2e061aa80ac91cb24ac4724b7f85c20b7c120829096fb0d9c5654b7b8ad2165a46bc4e109be145425247e18fc2235a5acc76f0d162d642cc4b798abe15fa5bbc6150f612dd6406881b924a206a5b9c11716ad2cc659888b486b72dcc1ad835f14c52dce4f5836713f12dc642c888296df1714088817a909324944244b6d8c9a17d25b5c5cf0f0d2da62e1878694db29b400b4b678abe1d7a5b2c55109c12d8e2e4878696c3173c2e58aba96bf259c54980ac96bb154433b4b5b8b9e17145584b598222005a5abc56b01dd239e49088e696ab157c2c04b5386ce1d225a8c36705bd2d3e09185c502f52d3613f82dc96970d9c3a7483f921620fa5a4c7790f052d1e3bb877e96332c6422d4b45965a234a5a1c7610f052d0621987c4967f026c27687f9124a226a59ec4ff0c712cee1e383cb03d6053259cc7670749161e3b785870d552cde3148596966b1ddc3c048db91ba236a599c65d125324a4598c92b11a92c6658c893491e72484479486b8fd221aa597c609040e1972596c93712692cae1c083c896531a1c3664b278c8a1972592c93b10cb24844324b2387020ab41e386d10da61a3419e873a9643168458fc93b163b24844614b1b83ce17d258cc937110121863f48860962f1d7c3d78913126e249a58ac1110ad6165a589c6150f5d2c4611680ac961f244c3af4b0d86ce086c231405d813601743fb89230fd9200604d87dd10012c2e307865c9613091c15d4b078e360a143544b0586d201a416f4b0390b624b245dc7e511752c062d38aff8abe15f257ec92b12512bee2e3878295f319ec12d829b0d321ae457bc8e311df24dc4774863926e218a57ac36905c2031c3a84af3800e00441474af1837606dc03f8187030a1f4e001809b0f9e24943fc47d180061f4c3e84aef90ba2bb648888e8910f1fa44434aeb925622d2574c61d0c561402573c00309da1f4448f889c95cb189c3dd4ae389fe18ea42dc7e110b52b863c887ac95bf155c1b4874e90b324ac42c4add855a0b7a56dca3d148e290c23e857a89fb13f400b4ad9827a16c42d14ad78bfa190432e4ad5892a1652569c3d114312b461e883d91309) (ReplayFast.packedGroup 6 0x232a637c5630af93006432893b17c5177e2ef818e964b2c943e14b6d824a044c47a4b23966a2672584c09b121a1cc2540c6dd19b529f63738a798006212c1774a758f2e2f8a538ccaf0cb929b600a80131199246600a891894d30bac44d4a53802a004c47a47d385ca1f4a511c5a91331281e1eb83d9130127b63738b3e93a31aac35489af8a3a12824c7c2e717f91fde03c85410fed258e0f280e902a125663b5859686a30d741a8895885eb0e2417a826b054a092c3b183cb078e052422380ad00d20d7416c495f8222051c490817517c201a405649478d121dd249bc06b0aaa033a495c37706f21f42492c061019d06862b487a50342186c5b649238cfe0d8a490c3910ad605140ce80ee923f1dac2cc491d82a205d248dc7730b351b4e4d2825d13751b3e36787630da52466009890a922f1914643483988da166a134c7cb0fa220e444e870504d124563bd8b2292231e44600401792ea005a480c96b120123fe4be88fe91fb251447e48f592f223d246fc95511bd23764ae88dc91a32544468490b92ce29b2466c9471199232e4b788ca918f252c46348a9929a22a243fc96110fd24163cf8c6e8a03258c280446f809211ba299c53316111cee023873a896314cc25844ad8a6612b2257c533095d12ae2958467095514064af8500802b0054280400b80161402009c0130a01005e53c8016920329c400b48ff9502005a47ec98f002d23d653e801691bf288c00b48dd94a6005a468ca07002d23364d78016919729d400b48c793a2005a454c9ed002d21fe534801689f713ec00b446f88de005a238c471002d13c6278801688db11b400b447388e6005a3edc87f0fb5208e43f88228fe721fc3f944ed91a213b204dc8d10135000e46880029043234441047f191a21fc23eac90b0fa920f648f883c901f247c4074827924a209a3e7c9250f9d1f9e49187e6911b248c48248899246223211fc889047d076e44481da81bf222406f402591120092423c889108d21464448850906f248441b48939242224a41ac92b10691ffe49587fe90eb24ac43a480791ba201a3fdc8dd0ff51fde46e87f6914f2374463489791ba225a418c9111061202648888088653244419448039222200a3ecc9110fb1229648888f4912b244444a46eb926e1baa415c9371055201649b88048ebf24643af48a192361d7a429c91d0ebd20de48b875e906b24543af46eb91fa1baa419c9010dd520c647f86ea8d0b237c34245e1919a1782415c8cb0bc1144e45285129013229c28948079152144a276c8a109d90ca64298328847f20dc11f4805906208fa401c835047d1ffe419823e83b720ac0ed40df9012037a3fdc80701bd02ee40180ba8fef201405d409b8ffe026a3f3c7f701351f8e3fd809a804b1f9c01247d98fc60092001c7d900051f563ea80028fb71f6c00144b58b5e12d262ecc97193930a60058c28913714bc44d4b9788d631725acc47316b1235e5cb88d697572eac5ad4af98db22be202ec03b00b9337e2d68cde989718946254ae988e62ba2637c56918dd302e2e28c0a97c30e245f04b4d80de2d32150c03f0541050e01e8142854700fc151468588d61a122a1c5290a85122e232848a8e6314bc398448d88ca1232244c4650911016e01d805a8957010425545458a5215122a3c5290a8d324e29b8c92974b1de459548998a6e2262584c46f1749128623684a080eb010c03a4071808601c2039c04300e5156629885588ab714c42ad414d808a05320a8c04502a11cee1998b088573011c15c42b7808e0ada15dc047057515be238856e893f11b424f44a388da128a328c5370e7514d629a86508c9f14d432744b188de12c2256c46f09591cf629b873c895f11bc257414f808a053a03bc04300ed1be619b86f882df010c0b74ce198b21eba66fc55f027a16823fec7fd013530160018c0510191f3e3e7800299bb018416c4cdb88fa130266cc1d9190d2e2e1f6887b911221ea439c93710e503260648b8a961f1a2c1254363926e2c3a1a9c36306a602b2470c0030d0a1f6c43f88e099af0514226c56d01dd112e22680a90895226e2768731113624944834cd580d232640bf8523005a0242669c00d008a0014021813302e9334662987ae92b325640568389008a011c1e2495994822562667c06f02fd333628b85210e99332e38d86ae9993192c3248b3e998f0a5416f482d905a026a25ac659096a167a107c09b041e20b63fb89231059331639587489987028404f845099831e2c3d747fd92161ff2657c6451489327664e8cae894b11b42524cbf993a12942714cbd835218ea65dc7130e9932e60a28178996f1cac3a74cb580561aaa659c0f102f12f3e1e483c702922f3a658c14702e932be3a787510a421bb42804cad844608bc31b4cab806604ca654c4290e561f0a653c06f02f9329628d851709b1328e2228443015932861fe89a8993f098c12c89dc993b11b423784d89937041c4bf4b8186ca2e0264cc069019d2b8e27a8ae2992f14dc298874e8c7b157c2d146378c7a13cc31b4c9580ce202a4acc9590159324e34386890e7932463ae83990afd1be637c82fc991f0a043544c8d86d201b416f4c8b877a0b7a644c375073919062b286410b3d321e3c587c48f97248c3e58002990b01bc16f4c83826e168a3f7c91f0fdd320625f8c7f8b3e0a4c4474c7d827a)) (q (ReplayFast.packedGroup 6 0x37fe19e844e9bfb0a5435e4dfb8dfe300a6e2cdc511a937e649487b29bef2f5c6014df581a6050a6f9c55f148a181c657878b0f5e249c4968931052622dc6f8c8db096a15ea6f7c7ab125219623f0c7e10b3d37b640781429bd724ec6434de98c1e33026f3c7791031379635d8dbd9b7a16926f1c67b1b19378634586ab0d521c8c2504a3f8a361292434c86910ca229c49d8a3e96632cc432e4b21878e0f2c214813716421f1a4abccff0feb255c35340838fce1fd40414ddf8ee20f226eecb310af5315e1b88c569bab1e4c6ea4ddb8abe167a6ecc7951a59375e25f86b711de223a6eac795167d374e3ca8be29ba3167c6e7c7590d6d37360908599005605ea6e5c6210b2d351e24b8c0c82ab292451c815513120f6468f8a1c9a371d6434f4bc18d4e1454198c7510e8e0cc439e4adb8ea21d1c1988c929483097468d4a3f8b421d545f1415582aa28f65b58a3c82ab29040aa8a431477171c3c341558966292c2b88155148e1c5c3c087630ec21a9c3548bb912af00dc250415582aa1e0215fc6d70cf60afa0aac47d0dae1a4c0aa8a450b6a15c42598957147628fc3b08caf0952157c640859f0a7623046a388e515b62f045b34dc989521ada6e3c77711693716575857c857f230446288e5112a229434e84c1057e1aea09ac6b711ee23cc453893b0b3e1d5469641318262001c09a4a499482347c50e840f140237145b58a489b8b28f468f8a1d081e28040aa8a450f0e32bc25484151356371408380fd1486171c4c44dc58b4e0f544c485c71486370e3048bbf8abe15f42cf8b4395d62302524c3d5131105560aa8a430b7e1e1a0aac15514832cd4524415594821bf43c385c9147a2d0c36b867b0abe16ac0aa847d0bee1a5c5c9cb930af52d0e5238717149505562d584a90abe19ec23e8c5f0d2e238c4758293112e168c2cf84bf098218fc29c81550cde17344c44a4194822d0c5214a4194822efa6a3c8b915da225445988ef052619ec25486970b3e1adc05b86e30e5e3322284c509167d2efe2b8855f0f02351c3b08bbe9a8f1e043c387790eee169c2e685c9143a29244c48a3d15b604f42548d47116529065a18a4114852d0e2df862716861eea520ca4115d215c435486a7006e1e045b18761177212826e0c68b04ea2e7a6dfc38518a136f645388f69b7709fc1d28db98ece1e0246cc89511b136c61d28c67070e0e146d84db78d0e1b42538ca450b4e29c26dac7730b2d36ce2e285989b6312742364d5b943a1e4451b4c5381fe18546298d5a9b5f15242934dad97261a826d5c333048e0bf2608c369182136a61c083c697a30e245e84b278c1208042db8b270c1203fc46a8aeb1ad9369e2a884e29b4b17043b98da38c5204742cb4867914a219a6d0c5950b2e367e01a84a29b3b03ac0a84d9b84920ada60bcca3078e0f2415a8c169abf1c046af4d998aca159c57343f185ce0fc217cc2f90495365e1c5838d08d936563ae859e9b2712543558d918ede16626c7c40d135536366c4870715da24bc3d64d6781fe18546b38d5a9b17174c3c34d898e0e34326c3c33b056d361623e86dd1b071a5c3ac857a960f1a2c5834d8187da03646bfc3eb07da1b940c78823114535f62b085ff1af735943d74d798b922d226bbc8a710d135d64f9841113712de62d68b789ae70e041d24d7187b60f8c50f4d6f870e0e1447a4d6d8b5a2bfa0fac18503ea06da6b5c4ff0ca135a62b683870ee907460c581d09acf24b445b85829acb24b445b857a9ac71a1c5834d618ac615fa6afc67d1a19357639a874c920f241c3984125824a044c4854d5b8f222c4a18ec31d1135356633e86969aaf1cb435b4d558eb21aea6a9c89d0cfe1f42424c8490ff135463bd868f05661b32481c4330f851c3638684ed1205353e2b0857a9a9b26fc20b89f89a9726e420b89f29a93074c1f64d3d9372044c0928900953311a4232857a87e3075c0e983f094e719fc69e496d953229cc4b68b3e9a8f0a4c2d14d45954e0054005801311fd246654989189a871c5c3dd4c9d993a350638b8723153e00540058013002d327655f8a9b0e3a00540058c9c9a7f15443394d3d84a21a6269dc9f3050a2ad2491c40f083626b2467c47108e61dd2245c8a30f9a1f6c445837d1246122a294c5290a5a19823ebc57d0a1a15fa30cc7d7119e18622eec5610bba15f20e8c5610bf2190c41541cf839e07443e24d398a5e14b43e04d2588d211ac1b146478f2e191c6924d37927a229435b4d35906e24ea699c6530ba534c63cb83629a5f17245a34d2d8c8a1f02695c8bb15fd34a609b83ca9a4f15842fc857c9a4b10dc3e2449189221a9a691c8a30276200248cc00b123134864f38d1f8ef21e02536c00b14d9347621784310fc5346e33d86d90d313466260869d1a2f23944484d1591722bb434e4d1391da1a72688c881165a343e3cb842b17c5343612d86989a170f1c1e581eb1a1303840a64d0794520054005801311bd341619c82410571340e2db80ff0c1215f2680c339057133fe34386a899fb12643534cfb8d961b4419d865099f30b0c2604cf78f8233d658f859e99e710544bf4cf188fa1a72677c5f90c0a228a676c5410a763392675c67b0d7530fe36e847d187d33a631f8cde99cf079c0f785f494a7002c5294ce58c86191c59f4ce385ce1a0c4024cdb869201e41864c9d8026) (ReplayFast.packedGroup 6 0x157c681892289af135c73fc40f1599316e4cf84d71315259e3c385c90b86316c26b8a5d12ce296a26bc7870b922cd468f84d698b71e1c2e485c31572259c55744d786ce316c1368eb305be323426b874f0ea21bb439e80a9067a39fa759ce850576155405483391cff118c206823498b70d9c3c087670f0e17242e18b351a3e32bc73782e100ce39fa4b3c7870b4e0576322855f12ce05740ac8eb318b53aee30488d493db0c844f64c2796c62662092c78b0c8a049430385a9184e3a7e22b8b329d33082c4b341258c8a1e2c74c83d9041616c474f8125145622d43b383a502522ccc30789a89d3f16c410586450f1609dc75d89f11d3e1c1c601892708062cb468781549d7709f413685c3116a2d243b289551d5a17dc5994e998f16265c2e188b516921d9c4c3842d17c624e457e8ebb04ee3a6275dc3a502521ebc747c60f12fd34f63c58d3d130e10b46134d3d8b523a3c6b949678b62181c46a41258f161de45a48d73116a169c2e480f1024a25ac554855f19a218544dc8d3d022636fa092c0f10ef21e2c105864518d2049472689b6824b259c0898dbf0249235632e88d311aa0a4c5758bff02ae35b275cc72b0d9d3ade73e89389d6b1d74670cce10739381e2db86451c0e3ace5a18bfe9d6324e4757cafd0f553ab62cb8595022e11b274dc6151d353aae51583d5141d3aa65088ea787aa28b2752c86119113a8e2af80ff0c2a3a863838c549d3f26dc74ec78b0c8a3a0274dc78b18a93a665d989828aef1eac49688e70d3e15dc58b4dc59b8a197274bc2df17a60aea64dc41519360e72524c3ff14913a563228293165a2ffc1d78be29d272b444c34e9194c60f7c50b4e8f81e231a2746c6451d1718247164c01827a10cc6008e7a9cef0e346518e769ce739cc73c8a1e9ce70f7c7394e779cee02b240bc81702c13a265198e8787aa285a742c7510e9e0cec741c6ed0e793a063078201166539fe1d2840d025e004415d80a9067208d42314e7d95fa2eca63ec60918f939ee1bd84330769288e51185ad0b622aa2511ca23132d39e650183d5131539de0a583c89ceb169c3c34e7395a227fa738c06f05c139be03682e0903f1ff440f8b3f031e1e641f64a4d880a103c526842b14c907960f2814c85db227417687e28dab1a3439986d49cdb0acc1e54e6b80ea05f217bc2f7049539a60bc802702f9399e73389cd07be2602733c3dd07c2262a732ce63139a0f444e44e6387ba39861e98a1e9cbf00ac2524ce190be216c45d892d19c1397630a8d6c9cb70e2c2374e5985b6031416e4e57820e03f44cb4e558c8a393a729c6451ca3081c727c78b1c9b183c5994b918d0e0a04137846f0da1133e26784ac94db1e2c49c893f15fa236c5368bb30f5e183c4f94a6d93362ad41008645161526d64da8a6c878b2e441e24e4b91e624ec47b88a70b3e1d543e04135895216bc32281350ea61d6467b4e498c12337c4d44e47856e1dec15c4e4595461c743888a52988b14946224e438ada038c2fa4b5d8b7a2d7262ccc590f55354e33e8d52879b0d941aa8ca3015a05241e64e1f828e2dba630cc611765305e3018e1e8f971dec60b44898f96222c2444e41829205f271fc17f03be05ea71ec2ad05be05fc0bd81df182138d603784e09b1f095c3e8422784ba1a8210bc227042d32be1b382da98731ccc34686cc97e305545264a71828a05d210bc2170159291e343871b187128f66aa859e82df2bf4575857b0eaa1ec20aacd1f143a28f41ec8a391c6a32bc2148e3d11aa0554527878b02de1eb449688b71a3e287451e83d514020f6451c8155149e1e1c231840d03e626ac6c78a430b7e29c43078a4482df347c50e8a3d07aa28041ec8a390dfa1e1c523816f17e138f665784291a3e287451e83d514020f6451c8155149e2bf471e8c030dfa1e1c523816f94961e043a884630ece135c0b783a4995f32bc68f8a1d147a0f6471a8a38995f05545278caf1c7e2fc46014e3f9a3e287451e83d51402054c0aa8a4f195e300c37e8787148e292c3c087510ece031c26b8e27874a009c0394caf9a3e28740aa8a4f147a0f5450083d91472249c4968b2d116e321c3c38caf1c4e2912657c653195d38f60aa8a4f0f162bf45f887ac9c4f16fc6c78a4297e3347c50e8a3d07aa28041ec8a391c4e272c5238bf11495291e71389cb02aa293c13f8277148d38ee1a082de9c730d7c3a44e359c4e38d44e5478d8f1a1c0c3d64e3783e6118a71ac367149538ce0148072948f27a43838a469b1f38cc51e8155149e35b430a8d8e9c6728f407f8d8e9c6302840394e2f86c21c6c35386a90ea20a1c28a84a090cf219c35d4deb963a37aa716c7c5168a1972128c6ff04a22b9a715c13d095218f259bc129166d38a62ff8b3e9c4f28f468f83db143937ce08e859c947b262451e8df31311345e34b8d17097d38563c786411c2a1eba6f9cdf30f0d389614a824d05b5388e3b285989c4317ec70fc78f0f5d38763d787ad0a2217ec44e4df38b9a171c52185a702aa37cc5274e1b88fe11dc5cb4e1983da054270bc0f1009605fa70acafd11811f863f086589c27229445c4e11849a35ca707c92d116e35b2706c77915f5382e2fb8cc09c1310bc2188b3e98d3157c3038c689c0f157c0808c5a96672ccc3d7492992521eba702c02700660b72701c02b006e0b72700c2011615))) (q (q (ReplayFast.packedGroup 6 0x26744c58987130623f44cd84a9085a0a7c1d8829d0dae19ec1d685090b7e265c6c5863c8a13169c4cc86450b4a3acc4608e7d13450eb6068898d1326169c23a847d0902265c3e785bf022e1fe44cc859b0a82191410685f70fc21d5471643a98f021d9459a87870b4e3aac7718dd70752287c4f388df075a11d423e8ed70b7e045c76c859b0c8a082c6f585f709ae100c75a8d5b16650eb659a8ee31bae19ec36b84a90f0e169c5d386b70e5a0eb4384869b11da23ac4288897061a142c25f43ad8f02287c5108a27166a3b8c6eb86d7095200fc3b087870b4e0af4395872f075a0a84284823b109a0c2437e87070e8e28dc4b387bb0352199c6f58ed88a13224c58e80b70982332476a43ad90762104413809b0c92159463f80b6875319ec36b84a9007e169c1ec813d053e0a741d483ad14a2295c46e80d11bca3b5c2df8ed90c8a16946de88c91182231458e872d10f6239444a893b190e299c202892302aa1e5c1f6818b1c4e1a6c05b8509097d389e23c848115cd379633d86d708fa38ac6c5ced30d3923ce4ae895507b2251210cca59132a0f64514414f9d2e347c73987810ece2cd4662835f06d21e1c2d38125039a053c0df824d04fe08644cd8991133a262c4c386d70cf612a421686bb11e223dc47988e5114e24ec53689990b7e33c44cb4a6d8c8a2f8c3aa859e8433169c7558ee30952375c36b867b04321aec76b88f111ee23cc2df88e5112e229c49d8ed90c8219142cf85a50eaa11a401e815b027a1a7434c84c3144e287c4f384790e0215046798b3e843312a423e86d70cf638ca0dfce2705b9053e74b8d1f1ce61e043b38763166a33141ab835f06821e1c2d3812505760b440088009074a053c0788a6d1d563b8c2548de51b1604bc76b8403043206fc2af844b03e218fc2cf88c115d62de423a847d0d56375a6f2c4a90b4e16fc2c881291db21aac3228deb14be287c36b867b027a37926f5c64507b2082c4d484d71c9e3ad2536c14f0f0e169c4c8899d1316261c254842d1bd616fc2c8812913321aac4bf86451d66268c5368c869bd7262c4c3842d0f0e169c6c5812f132e106c2018219037e157c4d1844b03e218fc6f5859e9c6738cc35d4e85879607ac1e34e3391e223dc57588a716f2055c31e4cc5966a1e1c74b81251c6616fc74285390a9a331468f87810ec63bac739ce731d26262a775c27f1b761aac01a84a09d0b1d44742874e998b1e1c71985bf0b4e3a5c0928d1f1dd63aac76b8ee3198a375e52f83d9145d331623e84a90dae19ec68b8dd70dfa3312775c991132e266c4ce8eeb08fa12a436b867b0e56345c37e87489dd726444cb899b133a11f425486d70cf6375a719c1251a3e38ca74bc12506ce1e1c59a8d1f1dca38ce71987490e9e14642ac80a11d2d38ce74287511dd6028419d8e329dd71cf427a85591d2f031c74b4e858dda1cfc39e8e85014238ce5fb8e3305b53ba63c587c09dcf1d243a7851901961562772c3671dca0b6c16f802900e6028456f85570e7a1bb43a84ee586ce3a14336855708c60ce415d800900e62f4a741c7511d061d3a771ca6107b228c2770c37b0cf60a7417382550d761ffe3ff88f09dbf168c76ec8a711413b6e2af861501fe315276cca2d07b2297276bca2b07b2296a74cc4f51d313b560ad85a48adf15bc3ba4ed3914e23aa433c867076936f6254813d1b7a1ada6c1c7b1125a22dc4738d829da3098c1ce4ecf8ad63b343b983a49d9b09b413e847098fb307424e8c7d0d1218bc311800a9d9716642cb851b09453aee022804707953ad651b83d914cd3aae52a83d91449392616d802905bd31461c58c509aab09e41704c31871630c263ecc1d024e1dbc2cd4ad18ad603842cd4a499aaa168a092ca49024a2b443c5879702aa31f450d8d1f07fe39ca63eca4907aa347c568879702aa1e2c52481251ce60ffc51b4ad1949204945688d1f1ce631f473a83d50c8a2da4755815d020228dc724815d146e19145f184291d120d9c20a8463135207cc75d4e498abe24e449f8aeb114e15f420a8e4898fb29240928d1f1ce62b4463e8b69141d31f60ae8a1b13fe19142d88c7d1d5310544d34e7980ce126426e4ce1855a0f2a64dceb519a107962db8375193505762db815c81d303a40f24c9b8202181c6704ad19a3e2b42613cb35156d2b46524812516c63aa2524cc27024a261468f898715a239e43c385c3132e292464d4ec98f7e197a375c67b11de1e2c59f87e30dfe1cb4375883d0d7e3b1e11d82a099e710bc39787c299370dcc2af85a91d2a215c45989271d8e268c64d860919e5326e2be839b193529263c587971492268a763c78b0c0e1eba762c0671d870a041704ec18a32156a75fc51d0ea1371610386091b893ace207898b0836135c103897e98fb157c63e4e9b886629d274cc4ff0c6934f607f8e9a91ab03fc30a8cd089af10140aa8d0f08562c62092c7871a3e170c2e484d711aa04941ec8a2d14562fae3228e98824b235426b87870b86309c4cb8d3d024a2faa46ac78109ae1d8c3c385c90b86169c59a8d1f11aa267c61389a3130e26744cb855f1d66266c33d8c5b1d7b10140aa4c5b8f2e343c1bd8d3491ab0f645168a2b146e19141058c5b11a93ace13f8bc298b718244b3c41b1351135e3c385c90b86347c62d896709ae29745338a5b143e191466f88c115d6) (ReplayFast.packedGroup 6 0x1aaa72dc38d1cb53d9e005828a9ecb127424d8f638a023d86009801508d93d7e2fb8bac9ebb188c3178a529eb703840964f5985662cea7abc4970b393b5e1c58ed69eab1c742a487469ea7011402383c49ea304dc7a6c29508520f12759c241056d1c362dc8eb28dcb1b943864f419e82274c36b89de9e831b7436c8a888147028c7a04b8181462e021e6c0a3079936fe0518dbe98fb028c63e4e3d814638f210bc0a3042d1f2e05187ca9823028c608400b8146002a009c0a300251416051850486a3028c1a842f581460bd200ac0a30029328e0518ca28193028c0644bcf81462f3a1a9c0a306a52e260518b889813028c6044ae981462ba2588c0a3162110fe051843e922b028c48a40ad814602b27a5c6870e362fb27a4c4750b393d1e5c882da9b3f00ac25144938926136264bc595006a165a5d7c6210c5a294a553c5950b2e2ee46cf4aa3818e033416f4a9f8bda1dd254dc79d0f3e294a54bc03509b52a4e24c846c94532ac44e08631159d283632e85070cc1275e1c483ca936b1ddc57d48698c8a21a24cac4770af514de254859e8a6303a41e244f984ea0a2427bc56b08e1091e12382b689df11f42af864509520afc2cf436d826e1692051ca9f0a6e14c405187468157051c1e540a3954626d454f84f709f2028c54d8c9d105a347c514878706da2a4c0eb8a97176a02aa1b6c5c701570f6c4ca40a3936a2a7c4eb869309f213bc39482bd0156028c29885370e9e0db468f8a2907a6103c50649d793ae2a7a52cc67b09522ebc52849d7861e325a1a6c34d08b526d654f89d7136a0d7c64b49b593ae2a8c54f85310a6e3d1c5538b4b14b23d244da8a0c9e8f3d1c52c84f909de1ea43948f4b141a3d344d74f4f84fe32ba4dac4ef09ee13e420d89b51a3e325c514834107b226545da8a97040e135a7a6cb6b029d3d267a48d1f15453d2e68f8f4987a228a27a3c367192d3d160b8802700e13d0e45a84ac9e833a146eb80ac9e7f17242564f3d8f022b2a79dc77b0f013ce63bd8f3785660f1a79ac3d314693cce49c87c29cc7398c50183d713fd3cc61e989e495332a6407c87ce980b04044d0489f821203e46028df48e4b09cc392889e9e5f276c51683d714b93cb64f08abf0db22b12795cabf0dba2a2a794c5cf09593c9e02b8c6c967b13d459e417780ea05da792c1010af93c8e3228e2c9e431d3c28c87489cef39dc2cd4f1f86ea3b4278ec70704b62e0a78dc33d0e993c663e283270f81360e383847d1b053c5e42f88bb1ad93c56383878b0f613c4e38786a89a0f18bc3118d069e23183c10386450b5e38b274ac6150abe16ac6684e938ef230da19ace85078e092c19a844e9cf3233c27e84fb0f4d20b638c870f1a89084641682108f471e8c37983f69cef1dbc3534d7d9b221a9a624cbed092a17146c84bc18c421eea4afc06902e9255e3bb89568d231c645e04505801a257a245c00f1af90bd600782f485f31a4417c41d78c0e1e2c3d78927165a34b42d482930abe191449688b70af624c446d84b517c60c9c5ff81d70a5e00f432e865901721414624446588ca122a713c4651c4d36f62d98dbc99db14b46764e2b8b523a52664c52d199133962968ce49bc30a0473c4d5b8ede356a600c797180136fe0068e7698d316a4634448988ca12226ccc0091bc135f60088dbe992b11a46cc47f7840a1fda5c4cebb171130a664a8c288fc3003c3f049af9a3e26ba3cdc5ab1c550fc61be83f08f1f1e3c6be41d18f360742671c37d19c531461ae8e9296cf1d046284a518dae2d9a1c7c15314a10be61c782f889231a1c2484f0f8e3212426d1c5c11b4538ce71989e29e1b1c5c5e34d418e2a3502529caa314a524860888920899f01242674533809214ca258c049096112be02484ae9b4f172c6d34f0b848e0ae2784c6751e0f178c29a4e138cf6157c25485ab08fa1aec709857e9e0b16ac254855f0cf61b5c23e869d11c623ac14988971176168c260857f026e012c078817a9e071d8c4e8480b80c6202c780c2e1065a0aea77fc36311c53bf608f8efb84fa0e9277cc8e30d393bde1cd869c9deb018c6e68e3f02a13bce477884c9de305e4777c0c300e93bb60638070926b1d843b389349dd712542cc4ee38902099c34e4da38eca368a760c67b0dae1a626e7c29311de373c2d14e79893239e476086ae9daf0e3447a4ed5958e3ad6156877b1b6d33761b28cdc9d670404755c47d0afd3a5e21e8389078d3a4e13c8cdc9cfb2c7c6964e3387c228626f5c0a9170e37ac003814c96773aec59d49578d0e1b2c67d84f50dda255a256c049095937ae05080731709379672c807305b9375e1c482a9088e0f1a6ddc68f08e5362e3228dee9ab716542cb803501c211ca030c36500c20b82678ca1907aa28d2675ccc513fe0f6c4e34cc587aa0f844e44c7f93ba284c1e98a2e94a3053c52849af8f0e1e0413f8dbb0ec62e8435586a90b2226ba628c30f0dda1c9a5d0c009004e381401a82e10d560cb434382ba94a328cc1ec8a62903f0b9440f48f393520f644d6484d8dae33aa3f0c01118a11a6e149859e8a17079c22745098dae19ec67843ad8a8219821d4c6d70cf62e8210cc12b1ae506fe1d886ba829f3a5c09287870b4e33141a0836906be347c7398781166a1d9c3b2821911e630440e6814f007e0a540df824d04da09f413f83a91322)) (q (ReplayFast.packedGroup 6 0x2dd20c1c861110e1f145fd87c708b61e4c39784ed167e227442a81db03060d3c0d7839d04a609843e84b75885e2cfc6ea872d1a590eb632285a7074e054c0d4840917e21e5c2158d0f06ea250449f887b114e0fb42d2864101b2074c0c78b75028508363968b3f041a0eb210ac42917d206561c48bab171e3d4c1e28f6b079208540ca876102ea0fdc203806309fa36aa682c4a914d920e62388838975701a411081748c0b3f7c2b885a70c0a04dc3228fc517fe270458e893b1a1e10245f8460583fa3f8c03785710a16169c3028a19154225dc56386450abe3f144e08d0502ea03c4086811911ea2e3c2148fc317e21e5c1ba8d0f1fba250449c886110f62bac41a839d07da2eac69387d701b2008c5cb4fc3971e0a944bc8be1089202b47cacc8d159534164bc806f044208547b583bf01920b7a302c1fd1fc601bc2b8850b0b4e2a844bb8ac70c8a157c7e289c11f2a0dc41c6838b07123b5c5f8801902321e5c2158d0f1fba34144a089390c0a17e443d883507da03645cb4f9587963f0c1528f949ed73d4c7b583c49d170a9447a4d0591ea2fc40318797085605d40f98e2c83fb07f48084d019a0230aa5c9cba51a0a30aa0fecd1f03f92c6633d847d17261a720fecabb2012142c2d381fd13be278c2e785c713a62764322855f0952167c58e893b1a1e2fc42028ffc83fb402428585a71632173c2e38e8b150a2ab432286db026a12a4396872f202e2acc3c581fd1c9a26da0feca6b12ca2a44201841717e207f44f85017883610644db89f1040e0d1c26b4e8b8b9e169c7458645202e075c5648a8f1386406625482070c12230c6ed501788062fc468781d7127e2b2454788a70952376a745c5cf0b4e106c2028bf10f2e10ac3228d0f127e229c6ed9005040e3a2a58cd0090a16169c80b8b190c8a2b1c5678b5b0f162a3436d813509521cb439790191c9a3c2a80cc97714f62a84201841717e227ec0fec42b1a1e0d1c4a08939127e221c57e8897114e116c793864103fa2cfc3058cc09633106c58c8f0aa02f3f7c80490158836270458cc2071631404e0788dc4a0134024808cd1f14c93cce340872d106a3cca804d0091a3e2862807c1d71435403623e82bea0171e2c3228cc11666385449881fd041a236c59f853b0cb140261ee8d1f13c53c2e4e085c7136d083e1998f0a81733c6432e8659039e02e41074ded9bda3472803c811028540164de84a913613dfe0218f7e9df71a3c77d8472a0071dec1568c2b028e0e0474283c71d760e94202826d04fa113c800c4731fff0cf43664e4d840e39327fecfcf13c93fee304810715fd3fe608c88d09fef1914156877b17c61f04214872b1feb0f1c3b886cc9fe708141d641f783ee080c3f14ddb8c8a376a7f8c03d008218f27f7c379028526ae68789aa9fdb146c7364a4f9a1e293a736cf0d0e2e128401b8cfe8a171dec73683810a160ab459a8c2b1fd7051c0b38d8107493cee32e88d305262cb45ff8d0f026e2fc41e48429122e1014567450b9cda3cec55d8a650a16270410389e30b4e191458c8e4f159d2c665268419080a27ec5f883471632343a7f4c09f03c205d47f3c02900e93f96087811f11e9142e7368f3b1576106c567850b03ae2d6a285c41b159e046c5328abb07021dec7f18ab108060e94256841717e227ec687893915fa2ecc560868704ea0a2436888f5056a051c5ab850b07913f8e2b885d09f93046c20183a5089e00a47e44fe188363f7e0eb8ace9bbb19142af81d713862a3c56182070c1211f46ee865c9e231e2c7884fdd8c8a29d458f8bfe9fb723a43504fc9813e01d2736cfc9166a25e45328e6d0b8a3f662568acb1faf0ab43bd86d10ee20f2c742816d1f1d39b659a8abb0b4e39b47eac9c10c8a3f12736cb3512f217440378fd51f1e052410a8e6d02e93f5659a8aca9f933cec7e44fd38f163a527e8c9d9134a19147d94fcf83ae27627e6cf1911361f027e5c1d714cd37c62af8939127e2bac4538df09f8705ac7e14fc9943229947e3c3dd13c53f1650c8ab11f67157c7d94be98712051c5f44e6d8ef6043408c8ed71cda23d27e1c22117113606136827d11e935266a48d809f830e9413e8eca9f7f0ab41c0868f04da0cd27c1c68f1f053ef6014803709b93d660088f589f77045c09588ce9f73012c0ba4fb7898202dc02d4fb580c60b627d9c1071b893ec601a86aa9f33002c00a8f989f5f12fc05b8544981b127460643cd855a0f327d6c36b0ea13eae15683cd05bd3ea6115821b02d602b415a83c49e6f3b5c79b88f49f4f127414386ac9f4b08ac10d80ac9f4716647d0c02b1d953e7e4fd87210e26294a7cec7190e1e294a066c0cd015918ce31984a09f370a0413788f49f33004c47e4f9780d202b27cac1751f2704647c8c10d11e93e3e6088adc9ef725e41e583c51ef63b5a3eecc5106ba1f7447a4f8d98620f1c47a87731c0a125c2cc4df38c6237ca7c5c7471f1303343a44f87844a27027c2c62514a53e0e15986d097930a945e440858502021401c4f818b5216bc542405f80be05fa7bec06b1ef93dfe03580ac9efb08840bf4f7b80c639a40bd80c900660b627bcc87317f93dde2fb860f0b2e04744e04f7595fa330275cc4a71d713dce6b28cc09ee31c543564f6f8ee20ab43688e491cb53db62cb84c70b352bbe577869e9ed70aa40564f699eca) (ReplayFast.packedGroup 6 0x2a4a77cc1db010a1d943188fe298e312843534631823a31c21ddc5a509522a12042c1db034a3be403780850c6212c44eb89c1040e3f140a381491faa2fc42158d0f1282221c22d834107762b2a7eac9d71bae02b459ecb3d15953f160378b9d02f62dbc6f9c12111e90eee1dd8d2797a62e62318c645083b2ac42d48d26810b069477c806f010a1a4c4eb81db1a6a04743188df3083a3df40bf8597092e1dcc5e780c916fd34d650c8ac7156219ec2af840917e21e5c1ba8d351a1d3be60d283a702a6286477c8fd51f893be60428a191fc6076c6f98475083a2b1c54689fb0cf616bc36b84a90c8a098c0fe8ef89fc73e045638409107502160d289d703b602147f184b1158201bc5e484e109be12645cc8d97028e05f40658b889fc7069450c8fc5074e054c7eacfd5154229ec4bb8ac7151a2fc44e085af01b53f5615e8aa114f625dc5638a8d138216bc0c18095826e02527e2cf811fa902160d289d703b63f14560806f1f8e2f245cc8119096238fc04249d7808a011c05280a71ea6275c2274fc7828e04340bd4fc59582076c0d28acb08123f1408e863118fa165c4ac8bdb0ee615ac5e18ebb04de233a7e2cac71f0220ee5468ab110762fc279dc0b304211d7e401875e9cf31a2437d4e0b88020a0c1388ecb0ad639e2597c5a9165d370e4db90051bb50db649381fd85260db40fe4da18ad2368259ec55509c106960ed8b49034a2aea442c14716ad06965328dc303b62b1c4f18dd50702382c09183a5202a2b3c0d28bf1085629d44a08939110e2bf47e289fb082e37a44e041a58702048c80a8acf074a19143bd8403080227044fd82070c1e0d1c442845b08520f241e38147056a0acc47a80370b3a364448f8b3d05fa0692442c881110622145968afd11b63ba43d9865f0e561bf429c87471595382e32283810ef62ac47f089c1040e18242d48f3a9403343c5004de19c16165a6e1cabb1b86299256bca0d15ae2cfa6e1cdc31bc2278c7e381231b893f1e5f8842b03b6343c4a08939110e2bf46e28381074a40545678fc513f6105c63a89c09f8b0d1c5d9845b158207cc72ac28904ea05e46f6c14711e937866e18de1024637526f0cdc30d62076c25889e30c8a37845678dd5080610044e089fb040e183c72a85af151a3f145d98ded0f653f16496893111ce236c32f85391e9a2b047e1c67b0db236227a6c49509b137b637e8c49158137864f184051b8937564f18dc587ba28626e1cdc31fbe2ac26e1cfc713c6405450c4d9582f2030c5c44d279f8a2702682c83710ed331e2b380d30b450eee0a4806f18220b7c17083bd07763ef42aa8bce974f093413f8ab50cf61b5c23e8ba70751313675b8d0e97d3041c6e14be19412283c4d386452031076e68f81da9077343c254893f114e376a0cacbab07122f840ca84491d7602b20edc1db1575142e136827d1201021624c80851bc23044762420d8f9e20ec15041fd965a08320edca6503b60e040fe8feb0a151fb60eb8ab08a17076c0fe850b0fd92dd67f283a494db293456747ed8b4e1fb45ad86451fc2270459788d3165a343c5f884051fbd1fb6563897714f62a841c085a7151a174432284a90ae2048c1d2827f1b022b045ab86d7030204d4396872f0fda3c2c5368acf080a29345f88a750f2e250449f887b114e36541f64a6d8c1e402a3f6c12307020e9413f8ac104ee27ec20d8acf1d6e0852302c9c31586371413f80f107490eb65968293190e3414547431b823e0e920edc1db14c9083614988ef0b3e1d543ac87c51e9a1aea0edc1fd057a142c2d3860514322a8453d8977158e2d6c54684a90c8a076c09b85a511820a4c58e8afd11a624ec6878bf1030627042048acf0f16300c6608c871dd233cc28885fb086208320c1c4a90c8a169458e893b0305076e55886450a162b1c5ad8a8d095225e453d8aa103fa169c0ed8acf0f1639444e08215128224e449f887b15fa229c6018cc10b4a19042cf85110eba094c5f8842b1a91094e08e8bab17c22fa40ca84490159085608e86451a1e321c10a8bf083b72ac42858ac716b62a34254897714f62a840fe85a7074e054c1d68f0b01b602545f840db840e191425487970856343c1ba8e2d128224fc49e860d0bfa221c43d88a711b6229422d83ed0b4a167c7f9818501b21d641294095840e1914254897715420e9c0a9838917c2036c4a0893f127a221c4308897114e236c45285a50c82167c7f9865d0cc228343ae87590ace17dc29c809508b610c46f64095959612a44bc897714f62a8415e83a702a60d041298095039a02b4034831b0e561cb40ed431b8952331c35f42538286203440888270ffa1cb418d86be81b72f841c48acb0c8a12a44bc897714f62a8415e83a702a6060c1298429086210bc5c783c507920a543b180db10221ff40578ff3015a234c49088ef11ea213456082811785036e2548df50286036c2b3859f1192231443088a5073a21341268bc31581094e1038acb0c8a12a453d8aa1074e1f145fd87c714da1d4c3c987950e561cbc46488c50526221c4308895114a234c22d8ff30cba198450683410bee14e40edc4ed0f9a215442087ed069e2dd435d81db054203c4129839c96eb1b5c3a587171581076e1d386bb052a0a841e580010eca016c6264183840e191425485a511920a4c4698ad71fe6197450681830862)))) (q (q (q (ReplayFast.packedGroup 6 0xf44409c08516dd18ce47388b71a3615ea318cfdf09af3a7c73a86310c66296c74f842d152229ac4b2864507a2283c20d8405083226dc0aa89f1040e1e5c1bd8d0f09ae250449f834b068a21ec46d8bfd07da0bac0c28ad68c6728044d580b91d3e18c42d385cf14aa19143198a03080a248c51c86091a4e37c453a46338c8a295431989ad17d212a459a8a608c670dcc2048a390f2e298c2af8a55166a1e0453087630ec212a46ed88c1106a19ec52f8813191e350c31986a694031e1c74f49ab8b5218c474f89ab0f0e10b41e88b2f17c126ae3188e9f0f0e173c1e88a01083610144d5893f114e2cd46e14a01934e28242048a01127e229c6ed84a917552f860d485cf17c22eaa74fcab114ca18c474f841b138210145f885a90f2e1824103842d1e453a7e56986309ccb2fc43cb8f229cc705c40318d6f0749358607c8d608f8f14bc29687c692cf034447a4631810a287c5158bfb0c6227fc2028967046e1e1c2d38b2f8c8a2cba318cbfb010a287c3c38a2b0b4e173c73189a9144a28ac59a86311461398e32285a91f6538fe71f815102f53986136827d11bd394630a8e2b880626e26e6c93f127a229c4528a3d8b5e1b6c2548a3c9b7711d437e86a09a4b1dcc2b583f30749243e53f878b1a4914fe398889b121e14fc4004d878c423d92549ca9313c531be24c86ae965f18241038b2f1c592ffe44980b6967b03e46374a6795fa37a205ccb3d01721e1a46bcb47146121563c58e9f190e0d3e7ba89388137026c42a834e883b235c01b84de84bf097c20e495b85360ea205cc95b010a02e479743d787ae28b24d8c1af0af502e605c85a7010a26c450f8a5b135a29942e78a5517fe280c69386450c1213dc6f88a6714ea101451c4d27886628e42028fca97ff39844e649b18172169c04289b1139227644d2842d0c12081c4f185cf1fa2274c4e3864509ee38b44f28b2f8f2e3af24d8c0b90b4e02145ff85cf165e26c41eb8e53146d26c62d389a91e16270c4d8842d09ed2cbe1eb8e63145626a43228b2f11a62cb46878ebc97ff021458f4bfb810a28d205cc0b912b7171c59e47558062128a05cc0851e5e06a42d3808502a62cf42e78e650eaa295c4ad8a1f14b6295450186450836299c3c586071c5637c446980b88eab021459e85cf0b4e1d5473183d71456106c5b74755939227642168b3513a613dc3aa89e497572cd450a4b6f83ae28da59ec0851643278c58fca6515270f5c51a48998db62a3242cc6d10d9609046c3475593a6277c318c4a91bb62c7449d8d0f0812055227bc6450c0e37c448b42a3907a0a8a20ec4870d390fce1448275118d08de216842b1439076e144827511e906f676580370b3102160ed8b49010906961c08237030618c2042ca65010a0e040d281db083a010c0318069046e06f43bd82ad179e30ac74280a3028e02b47df9000846f01bc031804302460e94136827f09ee3b2a0dec1a5083a01a4042838103b61d543b283f3021e051c077817903ba06f411b43f387e62aea3aac1a5083a01a4042838103b61d54087883b828e2e240bc4755834a10740428abb00de01a4031804307023e04563883b11ea0a94051441d810a0e040d281db03061074318c12302f60e9477e804504da3b342368598883b076c0d280851576060c1f9c3bb0c8a0e046c08ab11fc227041d2855f20250eee2d48ab084a709fc1d2811f13a108861528c310d16085619a83f30495060e087814702f5036e1c68016810b347c04240c997fe0eea042cabb14ca02140d281db12f22b3c3c580c90ef60ab47bd814903ae3fdc558893915fa33046f485f7138204742ce8bdb0d9a1b4425684c905be22640bf40c9959e2b1c2588645019227041038de90c1e394449885af11b62a3432f806f0a721382064cacf03ae2ac44bc80c9028e052406d85af167a2a3206dcacf019204dc0eb8ab1023a19143c580db0eca3ddc6608b33124e07cc149817f0b4a01bc2548a8c81b72b3c064813703ae2ac408e864512f2036c0bf806300d201bc76b8a8d179e12a421485a5163e245a06dcacf019205240a3813703ae2ac43228979044202b46eb8bf11a1e24fc45385a5159612a40c18a8c8193075c5588979012a0854129876512722fc47bb8afd1759025608e817b02f22eac0318b890ee6365c2cc408594ca02540ed81a5010a1dec4eb82ad14323dec4e081470c8a081c20e80db0b5e2a340378f8d176e0b7c214824d0682032422d817f1102220c0788b2d10b22fec1ce40db8c8a1dec1568f7b028e04dc06d88d30cba17dc31883c71e6e1dcc64b46318cba17dc3bd82ad1ef60524318806902ca02b45ed8ffe8c633e3c56540db8c8a0a4c59685a10eaa3fda04ac1db034a02143bd89d7055a1ea40d48f7b026e051c0a48095156228a408e863108122f6c3b986cd1bfe0f1a04ac645055a1dec2af85a90b422c7449d8d0f17e20e240518b2100d20884395817f0d9a04646dd4085834a076c042876509622a4c4bc8a19158e2704322841d012a2a3406d814702922cf6565818380de349a06dc06f16de37340be88f5171e078459e8236812b25dc53d8aa1057a0e9c0a985af01b6060c04a8bf09a4f30446058d269f8b01bc69ac49509bd2a4e042876503b618c469a8a929df3304416f4bc9808605ea549c4b1034a076c77c806f1f8e25e456084df1792) (ReplayFast.packedGroup 6 0x2144184823d080626a211ec78b086210bc30a807f010201e468e87d10cfe0ba411e8b3f0ac22c5a06ec42d08ae28d411b838301ba0e920c4cb4f08a62ed458f40dd8f1610b411b8403135218543d7893310522d3c2e68a21144e254c218842f01e2047c08781b70376237c03f808100f208e468e87d10ac6062406e8b3f162e1a0446b4b019b02278a178c4b70f16279c22a8431085e10b42158b4f16020bc47498be49397272c20189a497cb09341ca8bf113c60f9c20189771542270413f886f15822f943fe43f384fe0fca5f2c07917c92f165508bc485e30e8c12683810f16115422b8431085e10ac2148b4f17e2100c7498a7b12ee2a844e086150f5e249c499892d1052214442388e705e21d943bd8ac70abe3f0c56081db01a2051c0778181036e06e4082808100f234743e8868306c608f41848703199220ac59f4be78cf61b6468642f195420e041e483c7028e0a5412088f5051200dc0148ac11e3a1c1c03c82f10dba2a345d2cda715952c062158bf108062c044e08381096e279c22b8ba497c33d4c5e78069045a05fa5e2cf5312ee278c1f38bcf10de02bc3fe4ba5874a1e2c30a87af126620a4550897714f60e04218842f085203c47f281bb036e08e479c807f010201e45638d1d10021f442b1818901ba228c3408b16960312dc424ce93169d0bc612d8d5f14e60b3c18482f10076212225bc4b7134112e63bd8c46896f2c042158989080625fc1c1842d130e11542148779078e0a544d58429085a261c5d28137049a1e2c30a87af125a22dc4998847124e0a4c5a78d791322157c2d5857b0b4612dc25c82ce96031e2c2158989080625fc30a87af125a22dc4d08615085a261c6b980f116022d224f3c42d08562f145f082370802279a5f0c42b17e22d3c2008e9313f52f164c4840113052eae3c5887515fa2ff418287ac969f16dc5a789db08a60a8c5d3cabb16df053c55c4b4f8b6e114c15183e313312cbe1718f78940309d45f346b98d72286242ac8db0a511ae650089848b6f114c2b885b710aa0a8c35c89a307c6279453ac14f15992156229857117d6215252fc78b0e9e1d4439586fd1d621f0a42ac5b705462152500c3e31401293e0a789c691e71c6c3a848838f1622044418b2d15fa1f0c3d5872b17891ae62db8fde8c6711f431987aa8b6f1ae42db88f31a3e3b624d6c3e313b523ce55d85b7935a1ae42db820b080a293c0aa879708563a344794a5584fa09b400b48f38836347c4794a4f935a101420d86b9041616dc4e08609149a399251cc079037526d61ec83e31a3e020e1c789c88037006c04149ad89ae0a8c4da89ad1403271c0a78a16866f0cdc39e49b587c61ae24d6c4d7143126ae27c89808d730a8c26b898513321ae44b5841b12fe288c597496b88563af235cc2a31341135e15184d712d50c8e19186b8934f1cac3a547f38fe622c24b5c98b072a399c748814f14c921560eb89a28f1b350c7f68f0c89af0f7c26b82a31cce13e60a7899e89af0a8c1ef89a08757125460f84f90b310c7e0908b588547021405c82a312d60eac3c68a1102463b3c55d85c710aa0c7a1d5c2a309ae2af452e808501722aec3c68a110f0e28b4216878b1552269c4938b2d0f861cac49688b70abe169c2e78f29150e0eac55b87770d9619e43438837156a0dec23e8a451ca215ea4d3ccc11806185437e89b91a96046c5d98ab504fe1aa4491c77107490eae54384a90d622aa42af8a2d052618f41d583b106c606fc5d38679156a2744405c009101521564b581231d9e0e1c1c28ef51201135e42a8a3b09ad215642a878709ad21561518085145a02e42d384d70b9e1e345088405148a215455a8a871552157c3cb837b184e06fe25486d70cf620d476f88f1037d215613f8b351b32202c4808823870e043c1d24813991e12823c6c085054628b41e88a5c8bf31a247b844d795760a8e26b8a3b05450eb62b48dca8547299426b80b9010a17e41d681230546171c57d87670eca0c7e5b58604854728d4151831f159d0d3e13f8db0863f10b409189791d9e245c7bb834e85471714567878b0b4e10b415e8aa114f62a343228f11122e21544e08941127224fc30585fb0806105c435887b15fa229c5f889fb18060dec6a4878d17fa0ed42d28e1d063e08ec25482a2875b17e426b808510260eb450d89ff085a2dac48b893915fa171c5048f1115f6269c3b2811d1bc10eb61e884d70bf2204c4da85c7010a28c457d8b6b0eca191451b878b144e28844a98a250b5e12a472689a9023a165c2fb8d0719821b84493900b085e0eb2409c0850dd32864318c3d1146917e626b8a3b09ae02e404285f9146a10b42028aa114f625dc20d89c117e2191410384190f2e0dec68789fb128224fc443886b10f6236c22d8bfd07da0d041a5834505d6061456b85af151a01bc5a7813705be0a5473d4605874a09fc7e045f99432135c51d83d117f5135e2fc8ab116d617e452d8085145610b426b8ab301722ac43028a0f122e24e457e8a851e2226dc20b89f1176626bc55546058bf2296c04283d1145517e626b8fcb0c622dac31884d712463e040eb88130172286c2af8645151e2a9453f842d0c0a0554527879706f63f7462d89411be204fc0a0887b0c1217e45fe83ed0dd2063c4118cee8c0b157c32284030706377434986048c6718cc496492389ae)) (q (ReplayFast.packedGroup 6 0x1b6412d8acb0aa20cac25b84b107cd12de3cb840517e10cae4bc866f0cea18ac30e8b1114a6391439a879d0e9a0cb4197832b078e1d8c37d43e78aa2172c31f87c5128224e4443884711ca116c0f98bd90d3a187423a853509b605240f7804b078a084614a82ce83ef1ef435b40bb8696116a03dc07b057a12cc06e845507020e5411e83a70ae22b3c1f3841b10da21bc4e0883f080a2fc43cb8253158211f436b867b154229ec2af85ab095202ec1d2824d0d3a2c6447186130c0223bc6ab8826817716ac0788fe5187a109c11c88b305422cb4679407b81ba115411e8087159e08445a78acb0e2e2ba425b841b13820e0420c89fb13c60d1c550897714f6073c2598405074a2fc412681db051203440a380bb0f2e01ea05dc4531086220422d81f302ea012c03a82cf0142027c14a844f078901ee25485ab0abe0e9c1498b2d03fa168c3e18cf30c92192c0a1872d101a204440788270ffa07dc03d853d08ee015c05b8893017512de08781db0d51084620c89fb13c6073c560867b08fa096c34e88e311d623bc44b8f050b4e12a467c83a881bb1154358823d169e037410883c3951a2b2c163c5cb00de154425884e08423037411e8455070215c4259821104a709fc1d28fe50d16094a108c0dd057a1e2c22a8395074e021c56083e710e224545508a7b0f16249c4968b2d11ce321c3e18a510e5a1c1432484ec839f1b6c4f140dd810e08f422a82c701ba1e2c1c08b4f13c62a342e581cf1626270411283c2839f0e045658a8d042227ec1a38b4f0b961e2c3588927126624c459688870f8633cc39681cf08b627040f983c3823639541d24211850a2c1c5ba41cf869a18546438b4f15962a342a885cb154225dc3c58653068e116c0e788011162151c4bb8a7b0962332426c870b010211d440340dd810e08f422a82c70f161ac45a784530966037458983811382089408d83a503b609d4144814702ea01d40508fc905720f1206ec4b3010e08f422a82c70f160e045a78653124e24cc4968293165a221c45b87c7190e1f0c679872d14f625dc4f1855f0b5612a432585a3026e037427c89c1068e089408d845b074a05d41088289015e01d206ec615069a0372163cac1058e1b644f142c795821e2c48a878b124e24cc4968b2d110e239c64387c319e61cb44f18fc313f612dc4bb8a7b058e0d343828cc8869b080c1a642c792ee29ec33d86970d32120c16383c308b524565898bb309f1235e3d6892d11ce294456044f993f612de20b89c088ab212411e441d81e23a52204c55f0b5614da1e1c203199108f668f89a0846f1c5c5748bc2833b275c1e38e85182202b419e874e82c7249c1498b2d0c7a3ae43e140e3968e3cfc48a40dd8abe33242d58994810f2d3c229842d01ba08f4043842b01ba2fc42148f53071208dc4248dd501c60f1c1e287610ef604dc0a48163159e2b1c0ce8a8d00de3be456542f1878a051c6ea8bf105ea0bc413c88f4833b157c2d584a90c7a23045758acb08122704083857d187a17dc6a18ac082c7212450c40e3885210ac5f88389109237547a98b4f052a0a9415682a909622c4420e8acf158e2a340b180f101c6067416980331bda05f20cec42715823d4c22a819d179d058e1568ac7095216ac7a982a916220a9414a838902c623d40318175026e0f0c31e8bcf118a22944268ac105020676565871715e9038e3d08b4f1ea6375415282a9055a12c420e8a8d158e0a542b8838901e2059c1e48763084e2b0422a8033033a09ec07183f71b5613d43798c7088ab109c5608763085f2f0c56544278dae384a20ecb111baa172c0378e4102fe05f405680e10aa62a5c47a408781ba10b45a78453010e08f67398bb5146903367818784810f1ea421580dd17e210a45a7857108a608f41c482e91baa03341268087078e0f143bd8147096206741c188f505ea09bc1ae85cb00de109c112817e870709346ea802904f20a041ae85cb08390d765638a8d13f62b045d9870711d23b020cec033026623d41218934810f033406e823d05d210ac5f884291baa0e247a98b4f04820aa416982d11622021c0ba8163078623d45e7802f124a155c56540879ea6021a066c0dd047a0ba42158bf1085237542af8dc507123d4c3c58431085e10b45a780cd05ee0a9415682a91622058c47a801900c605d40bf81370786169c2e58bcf033a02bc53d897715422b1c5468d1d095224ac31e8edf11821a0457e8c030f5e144471442f79baa2fc41c48f53078e0f143b1814702920d44031806911ea0bdc05643519baa0b646088aca85e30f140a481471baa2fc417a83511f6a23d20cec4291789058e1c48f53028e0f240ba876500d203bc0ce80ac819b2fc41c48dd51ea61ea42298087078e0f140a4816702c6059416c8351084e072449a867706560332043c55f01e237543c582a91622021c0a3810d138218547e98cd1151a169c65340879baa0aa458882a50abe03c43c588f50232009c04380ad1c82169c66886151381021e0788dd50f5215c4229842702660d740438c990aa627047e98a8c85d32ed45a7423d81ba08de22989851cce062627c89a081bb10b406e8189046e101451b418981ba10ac5a781891d2629b20c4c989080a268a06ec9e708aa10b43c584b705e208dc4a98a27144206244e480dd049a09fc7308a2f01a22ecc38389331706) (ReplayFast.packedGroup 6 0x270437e86110bfe089418c86af08ea32442bf8d6101e204245cb8179026e3b7a18cc22506310e5e25485ab0abe1e2c4bc8a19169e0a4c596863d0f8604dc3598f7b173a0d8c154839916223a547348179069b3e444e0419988aa2b1c5a7823d003a12a42d5855f0f160d3406e89c1044a066444788b306f3130470b857e8333157c3c5823d0526066431e8611026e32cc668434d88aa2b1c2b8807b14322d3c11e81b3096612bc00e85ab0f16038c56084a908ea11dc0cc89271626300c4e086fd044a1abc18cc38304de3e441cd4199954229ec4bc81b3047a0e9c0438b4f05262cb40fe863d0f86192432581370e5a3dec5ce88270552203458881431cd2259a071c5ab08fa038a00ec07b08aa28643c587a90ae22b1c5508a7b096612bc0d9823d169e114c2d3834d003a1d8c3b3876506f2059c4938b131806270437e8ba3070609bc13d88f5028e043407781990841059e254855f0f1601ec22a81b3047a0e9c0438b4f05262cb4204863d0f861924325872d0d66059c18c4379803a1d8c22a8ac7069a06cc53d8977154215c403d85a7169e08f4254878b096612bc0ca888f124e2c4c60189c10dfa08945d186a7070609bc23a88f50982051c0868fb8832b12a42af878b00f611540d9823d074e021c5a78293165a07f431e8cf30f861924325872d02ce06543088d7a832b192c324855f104e332440680b71bea1f7c44841678ae212cc257847508ee1aac413838304de13e200ec455158e0d340d98a7b12ee2a842b8807b1432169c5a7823d0952157c3c584b3095e0e9c043801d032a22cc4938b1318061ebc4e086fd0c2217fc112816707361abc23a857f192235840848f33172e209c41b8edf101a24ec66c8df4832b01ec11e84a90abe169c50c878b154229ec0d983a7010e21cc1498b2d081218f43e186490c961cb4359819506330d8c18c837917e6050c3088440803b1154563834d036629ec550857100f6169c5a7823d0952157c3c584b3095e0af432983971626300c3d789c10dfa18442ff822502ce0e6c35784750a8e223c45984bf016e13042bf8545003a1fcc02d4547836608f41d3808705262cb40fe863d0f86192c09b872d173a05d4413806309f3203447a80d102850e6e1c1826f1dae23d40a3817505a60f2a1cbc07b047a12a42af85a70f1625dc53d81b3010e249c496887305262cb40fe8893116e18f467987c30c92192c3968195016e15ec3088cc8832b04dc50c8aa112ee29ec1d3847f08ee209c44e880d125637d40a18e9501a203644e083ed02ce06545f8434d80f62d3c25485a714321e2c5508a7b0ca62b0433d86d708fa235c3c786ff0e0a209c40688ad0656223c7d7432b8abe0e9c14981fd06c618f43258fee8633249c4968363116e32420b3c167023204345ce88f481c73c141cd80e2842b04347fc41b380f608f44248dd481c70e5c489407b847a2d3c229807b03660e0427c877b055a275c1e383cb1d0a051c19586cd067a02b40348f8f01c6360472c41b3810e08f403d81b3169e114c18c834d0ef6275c29e8a8d042a14f43bd83810c020e9415a80ab03b5085629e810f03b6085229ec5cd168d0d365638d7915110c66043823d00f60c640d98381169e114c27c877b13ae30dc5468acf069a0e9430082b5078e0f2c19e81470a7a354447a453d969e019401b8ba4869b1dec2298fe505661a3c1d18381069913e67498ac68633021c11e807b036613e45a7877b0a8e14f422989d70f161ea41c08653074a347c4bb8aa115822a343008319056a0f1c1e58447028e09c44fd842317660d1c78e81a9124e24cc5968887190e116c3258f3a84e30a0c13888f48c03172c588817902fe05247bf4547986e278a29ec11b169e1e2c2298215049a14f46978a7b12ee2a845608fe5138209c458989fb124e24cc38383471e3a2cb4428808100f2321c3e183090c92192c4f6453d9a3e2a3210ac10f023e1dec1c0853d1a5e3f9479b82b30d1e085229ece93151913e65a78ac716c62a22195c7690d1e3bf4467420380ea05d20d9c4b3169e06cc25682031d263b52101c45307023a4c5638ac10ef60ab423e83c707963a140a38203159e400c2028fbf1fc9080e2d5855f12f2114c3c580dd0406270477d84031bfe1b320d9c4b307022d3c229832b03663a4c5638acf0ef614f420283a503b6051c61584f9079114f6343877b0702043c7f281db05660d36202833483670cac5a78e9313c62b04567841913f6096c1a3841b13821b7423e8aa112ee29ec2af85ab03661a746af86a10eb61d4c384840517e214f445988bd10e62cb44438bfd0f861f141a68321199114f636e847d0d3a30fc2bd810501ee18046a944f99fd20ad422741b391da23ac44388bb08b615fc0d9857a86570cac1748ac70ef625e43c584b307022d3c2298203074a076c0a38c2b07923fa415a8b11089e02b40ba8403018e03144e0861507cf297c565432b8f1621244f18ac108fa1b7419583c38abe16ac06e84f886572ecc383825b1fb5080e078811b1d2a270206ec6151aca2c4a03dc23d010e2d3c22a80dd00f60caa05dc20301750cae3588acf07862a341f3838108362a342e5853d074a10140ed8147030605e4035821d17121d9407781a70bde2b2c2a8832a8a7b043c7f281db085f1a2c21743e7870210644fd89e3068e172c3588ac10cf6))) (q (q (ReplayFast.packedGroup 6 0xba400e8acb151a15441f189e3159e1e2c1ec8a3507be2864550897712f20174181827706be2ef420082db00da2fc420b82a90856270405681ff162618540e689271266220c596882908b633cc0dd80b50135017600e85ad003a0ba456789fb176624b445b892701e20f8c4f1867b0f160f6451a83df14320e04550897700ba1d8c2af8b791ada235441b87d7090e17fc4e0811316da3604152824b08060b6c17f8bf10dc20dfc232405d803a0ba4567878b1766249c5968cf3125a239c45b893310521fa40788acb07c6278c1ec8a3507be28641c08aa112ee29ec4bc805d0f861f1439685dd061e1ad418c89c116da0a941368e8518220b6a18cc78b1766249c5968cf3126620a444381ff0c2a02ec0dd81b701020754375430f8e0e19ec3c58a3513c62a844bb8a7b02a61a6434b825504ca120c45187db0ac623544e087e116d9017607883d9146a0f7c50c838107c6278c55084290862115c1e48c31026e03845b6816111ea270400c8615147201720fbc2e9158e2b3c00e82e907be286456085b908fa07dc4fd8401082e2fc46b389c085d3114c4da801c858f38146f242538f5a2fd45bc41b384fe08da0cac4ad1fad0376156877b12f2381476b83cb1d0a05947c74087856a0acc588828f005205fa02dc07f01022b9a00ec087003a016c0c482e90dd22a4c2298979169e15c406e81b3032a2d320d9c27f0d0e1aa44e8811f00c630a477e82e105561d9c1878b1102ea3674256809f0d961d041b740dd9526114c58f8979169e037454685cb00de065416e82df16020e8c0cc83571595065603785cb05560a9c5888fe502fd037651a80dd159e2a4c2028bf106f6114c225841915822c7c4bc8b4f159606cc0ca826d16020e8c0cc82ab0e6e0d5c19f87490e220c020cccb1102fe05e40348145015906562028bf109662a4c4bc84ad032a0e943b887671ade066436841958b563f94347819483672d3c06e8acf159628d4560847d09662a4c2028bf106f61e5c20d89c108a62c7c4bc85a7095a157c0d98b010746094c39587c3128224e443d8aeb07da26c461e425395be1b3c15582d3162229c405641b3880a2fc43cb8e6305c20b746088295054e08747f283a502ea1dc43b381370d9639ec3958b248333018c1558b1102fd06560788fe5074230f4153824b165e22ca06eca9312f22d3c3c580dd151a172c037819513822c4c4998887033205fc0878fe51b020a9c16e419983e62c4422d82ab1c75037651a8ac108fa03744e086b10abe16ac3c58ac114f6105c4fd840317661e3c5f88927125a0dec4398b2d116e0d8c5fe87c30af619f41908611113503763c580dc832b089408d817e831306240ca405b803a06640d982e9158e1ba45a78acb00b60b1c2b884b304fe094c3b883851ade1aac0318f011c050b1e1638a8c80b7016c18c8acf146a2b0425b840517e20dec2af85ab037d0c663c58ac108fa07dc1e140dd8abe16ac06e42e985d206ca066c27f0f0a03345d08b3883ef2ecc383892d11ce2942066c27f019906ce0c48199803a114c0ca82e916410656503898680f701a40bf401d836608f45a7857108a600743bd82ad13ae14f403d8a8d0b9601bc7bd8bb705be051c0a48b91182206545fb86510c0202b427a8e050aa632fa0cac06f055a0b7c3bd86cd1aa21dc423983c71c0a0cbc300407b88a62d3c29e877b13ae0ab4259807b1ef6051c0a484ad15961dec7c78f8302cf018c47a407b8966114c5a7853d0ef6275c7ec401d836608f45a7801d1d26016e546806f169e172c2588b65159500760d9807b047a2d3c2b884b308aa2864563801d159e0e0c02d85ab0952059c3cb81f717e2223c45988e3032a2b040cc84a90b56157c4bc8b4f1bae0e5c588837882cf16ac2b8807b143212cc0d9823d010e2d3c1958ac1033212a42d5855f169e059c44788b3063213042bf804b01e2041c7c3817e80b72b3c2b8807b143212cc0d98b4f0b4e12a402d839903ee22cc471819506ed0e6603d8b4f0b4e15c450c84b303660cac1bbcac103332b2c3b087630e2e06645dc8812865706cc15e832b1166238c0ca432b8cf612a42af83a711de2cb41b1832b109a33cc1bb8811107e0a8202dc07b169e12a42af85a7159e2a8453d8a190ca6016c3c9879503ee223c45988e3032a0e5c25f857f0af6041c2838618872f2b045678319169d07de3a988ef03ee07f21c1cac709661b5c5608acb0e2e06645748c8f094213d42a6833080b701ec5a784a90abe169c50c81b3057a021c3298167111e22cc471819515820c6425f80b7098215fc2bd81090a0e016c3f788af0a890c6623a8acb03331c5c57486a6832b19ec23e8ef71879059e254855f096615c41498b2d0c7a1f0c56581370e56038c56087170e8e2ba464786a70a9a1282071c8ef0cf6213462b8362803b15c403d8455158e2a8453d8a19096612bc0d9823d169e1e2c00e85ab01c62b040cc8763032a059c4938b131806270437e822517460e0c13788f5028e04340bc419583321d8c22a8a7b12ee2a84563857100f628645a7823d036612cc257801d0b561e2c0718ac10952065444789271626300c4e086fd17461a9c1c1826f08ea23d4260804b1f8d066622a897715422b1c2b8807b14322d3c11e81b3096612bc00e85ab0f16038c56084a90abe021c0cc83971166249c5898c030f5e) (ReplayFast.packedGroup 6 0xdd45f846198faa401a1f3c7bf0d6d0656563897905fe03740ca82ad1c7a3dec0318147095a0ddc47a43dd94a61e743dd434f8c4e1dfc3b08d42868f03c41d641838c4e2d8c0c1878283ef07dc44e42698f1608ec66085f718061c146fd8bb306ea19ec60b889d107a0d1c4718ee3069e095c1348c95030e2e2c429434f91c6215c644869d01e23d221a3c87311de2cb41f583a919e63b1a11dc3750cf6249c496887311de2cb41b188e707d60ea467985671dc608ec106427180c604840bf405f8242017a0c1c7650ec22a9a07dc18301f5081e02d8a0e81f7021407d89aa83131a243878bec81f70f744c24087875a189c722895915c9021602d8453010e062455881230546170404280fb159d0216043805b03122ac42298085146a0a8c2e0842d024625e410389e3069e114c15185c1024625e44f18ecf0b2e17dc3c581a502fe1ebc0f9866b1266221c22d834107cd081e0c48453010a2c7a0d2c06f00c63b2a0c4c183010f0624042c05b08a6021c11e82071562278c0d285c10109081e11e818388a602ce5da82a2810f016c043823d01662ac4567812308a60a8c2e080fb8c4e0eb44ac8acb017339143dd40b3847a0af42298618810f0af402d8453040e09c430c8ab101720e0409183a505fe1ea407d85c1030627ec1a3824d158e2a844bb82ff1d761e2c15e8ac1010e1c1c5d98f1d078e249c4998429165a221c42887c3190e116c18483210dce192c0598b088c333a4c05c42ff8ef20bfa138c20716462682103c78b057a0e0402d8453040e0a8c7498ab1024617041d2824d04e21d942cc859708ea00dc2fb86010cba2b02300c6d90cf61a7447487ae84e30e0409183a50b821ea407d89fb04e22b040c1c1db028e36540c142718db2378a07dc3811d76048c1d285c101f609c430c86008cbb076c24a81471de2060a30cc0a11075081e3c5838100b6265c4d08779040e25fc2018989085622d440c899113322d242d38be30952191449f8dcd114e0a5469485a4840f1de445a89910db620644cc82070c1e2d242d384a90c8a19740fe88d28bbb047c14483a48083010401f86ba8b9703bc3b28b888a8f1c1434b453f87c60f7c4e3439f8ef63382142c00b002a233a07dc285073d014607d80508a7b042454c45298dae2c6201dc77b1f55006e01d801a8a0f0a0440540a38712028a27cc5a91ff512de2d48dda87431dec1d044af8a522b5a1cfc39f1c15039e15680e680a3120402844578a5e14fa19ac38b066906662fd8e14832b172c0ca40b1801a066200dc0b1003511562358d52889716a45f444418ef63efa218c77b1e6d028e75d80a2879b1b5c52c43c38ef60f321d0c38b1eb10e6e3b38f6e83270e340c940839ae2020a1ccc5c51a8d0e5e1c58f38870708ac4af43798d161c9210ac0451ab5046e08d821486ef1dec7c1436f8a663d0a197c71710590cae28f8754848f0ccc12343198eb2160217fc77b158d0ba630887050f550b5e5b189ae84cb09fc6f282c7124630a2129c55f187a22cc071c4a90526320c07142338b5630f20fbc83d054106ce42b855f06c506763cf8d4082c313d4348415b87b628ba097c4171389044e3c583eb0dca300a02ec1071fa5016e5a78453003a0f7c1f183d905d228644f18a35070201740ad8a8d03ee154420d89c103fe016c3bd82ad191a067202dc41b138203fc3d48a6d0aa2278c0d984b70702054c2b8805b074a09f40738c8d033a1d8425882530b5a137402582d70e9e1d44110872b0f7202a419e8f6b046604dc69f81610c7e205459687c881cf0aa4168822080b706cc5608ac70cf6106c4e080ff080a2fc43d48a6d0ae2154425b841913f60e04550897714f625e40a983a3061e02a4089812f01a2038407387610962157c110825309ba0b541e281ef03c234fc2fb862b0c3a1ee46b680130e8e22cc45e86e10e562cb41b188290f920df40dd864900b5094e5dc84a484431d3c3a887110e79044e01a811281cf027c2a880e101ce0f245c481ef1a7e18ac30e87b70f72004c3ba86f50e8d044e2a88067022507de1748aca82b7007417483e313c60f7c50c83d9146a01741c0897902a62d3c22984b3159606cc560841b080a27040ad83a5049a09f40fb877b055a0f1c7428f8f1c62113a0fbc0ff08fa16e42b88ac7070619ec34e88eb117630f20adc1530ae2056c3bd82ad03ed056e07f847d0b7215c45638383095230f445988b90526225431e815b0981014603f826500a2009468941f787020f1c1e58e8501c23604202841b089e04bc1978163804e0b6202ec01d07b20ba451a83df14320e041f189e3159e1e2c02e827f074a03c40b1876317461aac37e847504a5058e13f8381074a03c4229822116da270458986151c1d0176174801d15962b3c3c583d9146a0f7c50c838107c6278c4bc8ac100ba1dec15683c707963a14214813718220b6c13b89fb176616b40b1405d803a0ba456083d9146a0f7c50c838107c6278c56381f700ba0bfc13b83a485ff0ba4563805d159e0bfc4fd430f98220c3c15482da8327052c0c980ee861f304473780ac85ff1e2c00e82e9158e2ecc4938b2d125a239c383867b07b228d41ef8a1907020f8c550897714f60e941268b010d3e034424184870abe16b446a88371382100c5f8842b06fa1f0c3e287db0e5a192445141138962137202ec0f1169e)) (q (ReplayFast.packedGroup 6 0x16c4ec40a380b6028a0cac01d07be065217ac2f50b2d10b63c58d39152a24fc1058854884315047044195832a0cac4f2801d083f054c53a4195832a007419589dd02a6053c55f43c1992e3ab21bcc6410bf6230a1b6c66111b2130a17ac595192e04542364195832a0cac00e8453071e0f644e44195865606544e9801d02a6053c54541958656065400e82f51bce16cc1b68b35142a26f455b8403082e2fc462689f686db2cd47298ab686bb04a47678b3685eb00740a98de706ba1ae42d986d70cf60de417a86d702a6053c4d284a90c8a0db409742f585ea26e406e81291c210de636b8ab91a9a12a4322836d86da2eca1aec01d0b660d74729801d02a6053c4ed435d9ca62ae21a8cecf0c090cd60958117002d0cae1f1801c85eb352c508426987be0072016c02d0039065600e8095005b00b407dc153029d03763838c6081470f6c5154095803a021602d83e313b100b602d8aae803b114c04280fb14322684151801d005a2b2c04a80dd15822fe4051826313c6154438f89fa81bb189c06e40a38b82021c17b81210c4e09344bc8a1915822fe4051826313c61dac3ce879f13f61654529835f18960bd41798b10812b03ec565802d049a268422982a3003a17044bc8095032a12543488b590d55065604a80fb010a2864565802d049a26845608bf904c6278c4fd806f1775025607d8acb005a09344d08453054600742e089790dd602540b3831f046e1a2c354819505b61d14608821d0ced065604280fb14320a9431841678d123c4a04ac0fb010a1ba40b38bf1085603ec56086eb057a2a345678acb1342021450c8453054600742e08aa112ee29ec1d38095032a270436b8268863f186c7c2416781f602144d08a1908a60a8c00e802d049a1bac560826313f62b2c1af81670dd10bd619584a30a3a0c5a0b3c5c105ea0bdc0b382a91bae0b643b281a482cf25e40b342f7822237ca178c49504e32e7c18f8d92846f02c458a88f4805b03ec0428a19005a18c206ecd430f420372016c0fb1342007422982a3005a189c2e08b1512f21bac11b811300de23d41388acb18222f4a138c21d1c8108de37580fb1342007422982a3005a189c2e08b1504e202c447a826f046e2b2a138c6eb005a007407d89a1010a114c56582a30c4e170458a80870146047409087690ec21e8447a841f054a09ac19a423b855e0f12089c1211ead037631385c1162a02c447a80871a86047420f879d0f3e0de452940b1893a1d52051c627154e2b942b48e44805b021407d86e9005a1bac07d89a100de114c151801d0b8225e40518b650962037471e40a381f62b2a016c08501f6007422989a10dd600b44e086e9012b0a8c31485c1023a2f6c6d282251b4625e404a8be102fe051c1de806300d223d4051833504d61082016c0fb010a1ba407d802d0dd6268400e80851432114c15185c1095a3ad4563869305ee2b3c3c58aa112ee29ec11d80b118061ebc60b85110bee2c541388bf106ea044c42b839d01e203d408181af0b2e2e5c1f6855d1a0909c607d89a1010a114c151801d0b8225e42248447162202b4034817d02fe0ef409088f504de0d42058c0fb13421e2c0428a1908a60a8c00e85c112f2249c4998873110e2184565827117e20dd41f68c89030203c40d5845b068202c472482db1dae09bc44288f481630aa415283bd162202c473488f484e311242238c11162202b40348c8b02f908ee07d802d0dd6268400e80851432114c15185c1095a3ad4563869305ee2b3c4bc8aa112ee29ec11d8bf104e22eb42fb811310ae32240788db50859044e5d68617182e0dd43c58873165a0fb41f58c870f8633cc0d786e7022633246448b71017509c604280fb14320dd44d0878b08a60a8c00e85c112f2249c4998873165a221c43087c30e560fb41f58c8903560b8c078845b068209c415482a502cf2c44058816702fd09c61e2833f05be05247cb423b8b820fa4138402d81f6021437480fb134200740428a1908a60a8c2e086eb074e2b0417b82bd151a2b3c4bc8aa112ee29ec178823b17662b2c4fd819506be1b5c1348bf10892111c17a8b11015a14140348557193223d4016817e847703ec4d080851432114c15186eb074e2b0417b82bd151a2b3c3c5897714f6249c59687c30e560d745f8823b032a2b2a1aec0fb1342007422982a30b821bac56789790892111c58880ad0a0a01a40be817f07820ef409087dd11ea0d7434786cc85e30e9c07d8ac105ee1bac15e8a8d159e1e2c0428a191342114c151801d0b8225e4550897714f61c945d987af159627ec2fb81950cf61b5c1348bf105e21bd417a82a911c62c4434e850508ea23d43aac1210b391c9607d86eb074e2b0417b82bd151a2b3c3c58085143225dc53d8927165a1f0c39586f517e208ec56382ff055a3fd211dc6d704751bd604280fb13422b3c47786eb15822a341f4838909722b1c1ae83a9052a0bc217bc6eb05ee1bd2216c5c117c21d942cb42f781f626842168a3508562fc4214808508a60a8c00e85c112f209c639282710e4a0bdc1e282811bd91c96152826f05ed1bd621486eb08562fc407d842d146a0e244d084b9010a2b3c22982a3003a17044bc835d05ea0bc4138c2a91622141413888f48dd703ec0428dd48dcb1a1c67f86a706ee1ace01b846c803b03ec00e8ab08d23019424c8da68cbb) (q (ReplayFast.packedGroup 6 0xe943078927126603c40958117165a221c41481bb11ea116c0fa80b50882026c5634189812a06844fd8acf003a02ec55d842b17e2101c0c441a1812a2b3c05d8abb1766249c59689170323025400e8acf01762aec2158bf1080606264e085b11ca502ee04a8269143202ec01681f70b7a2b2c2a88f4d0322062418f419195aa12c42b581db183d060e24a827f0d56364c3b18769030502ee04a801d07ce025456081f7012a00741ec83e3146a278c05d89fb04ee2b2c1af82f8817702544bc81f7005a16f400e83e313c60d74229830308460254567801d03ee2ecc4998829110e249c59681a107c6278c1ec8a35005a16f41f48403138207fc05d845b06820d1417c8d81074603442b585970bee0c7c3708aa112ee29ec64386490c9620043fc881b032206e404088a285f30e041d282db0256045c74541a1812a00741ec8a35070207dc1f189e3159e00b42de8979085210ac25c8bf1158e12c4200867b13f62b2c3838bb30aa22d9449684d900ce239c23a848f0d3e09341d2830f022e068447a8a53054a0be216bca0103b631bc47a42158b5a157c69e41f7812a0b5a0c1c68b1f7504ee2e180e6825f325c2ca848f1ec5039e24a84df09b2031c0388029004e364a04ac02d003a054c0928095005a007404180a38ef222d2016c0a301ce00b400e83d907c60f7c02d8a3513c62864558827f07020e940958117085e23d2073c02d003a0f9c0fb802d15822a3400e85b3095a25dc53d80a30f52054c22980e7157617642db820b0c8a2ac453684050832106c5f889fb13821e5c6878e2d128224fc1ec85f7110e229c46d8a350176116c1c08345025e2b1c17f839f055a110410a86d0825f19142d986d7095204d42d2872d027612ba073c0a303ee00b400e815308a604bc19581830842189c4bc8381069e3b3c1d2859b04fa128c38e8c7b0a9a039c1e38e8518223c6c227434f8256045c1d188f5054a3792195c02d05af016c55841f7805a0caa0c1c02d159504be20280a2805b00b4066c01d010b054c1ef86b8805b02144d7801d010a054c0a7801d0146021401680cd025e07dc0a9845315162afc55c8645041610145f887971a1e38b404189390bee1de424589d711ca0cd47678d730b36093423a8b35158a19ec36b869c819b0b5c0c1402d805a02160fb80a3003a021420f8bf10f2e0f8c4e985b300b62764066834f13b6082c3228e2d0bee31046a1434f8b7e0d3a042c1f70146007420f8bf10a7e02141f189d2810b021409783e313ba27544a489cf13b6082c3228d0f128224fc44388a711b610643308a0d138a150422d8345166a277c7a084a9026a19042d2872d1a4502160428de70105111e1ed89a8883f101429f41f7814607dc00e43518f0e16343b186a6830716fc0c142f39a3e28aa0fbc15307be25ac35c40a3814607dc21642c78256045c47a41f7814600740fb83e6813733cc04d41f783ee028c20f805b156200740a9827f07020e94095811711ea0a9416341fb8e161c0c45141f78146007421080a3159e07dc5f8842b083e007454681fb157616ec4bc81530bb2394c1ef84f713822864558838102520d42104c3e313c507ee0518acf1582114c00e8153088e2fc4215841f00b62ac41ec8a3507be286417989fb0e0e2ecc49688e70702108c314812912f23b3c2cd8475074a093434f875b04fa128c28182bd160203444998851124e2cb44398aa112ee29ec22481ff03f6082422c8c870612192440f44498146107c560844717e2016c558801d07be28641ec8a3507022b3c215878b151a25e453d815308a60bcc4fd84230e0e2ecc3148129124e24cc4968ecf074a2cb444388e70b36093413e8c870f86116c23a84a30d3e3b0432485030cfa0c72179cba9070209dc1d2812b022e23d43f082a50ec60b64125807305e6027c2278d09171d111e05181f7085b0074210c3d9146907de20f80a31582007405181f707cf0f7c50c41fd84c603720fbc1fd074e0af40518acf0f162a345508a7b095a10044fd87071766249c49688ef165a239c64387c30c921cac0fb8ac7055a1b3a0fbc67b0dae33cc1d48ec10e5a1a5c12a847903ed07f60518acf151a0e2421484b9158e1b5c33d801d0b6612a420089fb1766249c47783e703f9107e051832b8656278a103c7e711561512051c01d0146107c051832b13c906561ed89e48147007405184531a3e0e3a0c9c7190d4d028e00e80a31692020a097c5b30b622a1a051c4470146065400e85a7040e2fc4041842b0f16114c3bc83e313a6276c1ef8f110416191468789c7134a38b44a08939127e0e0409781290bee221c45388db1ae6349422d866107e6166c1a089e10a72064c352874b1bfe0f2409b85a10eba2eaa1bcc7a50ee9081e103808286db0f6c516420787be1de425682070d0e1b2c39583e90b4e135c4d6878b0c8a34b45a28e00840f0fa4282820709860f8c4e98f1113b5081e2d3842d089206a4103820b0806253c5028a09138e285402c86db0c8a12a409a837906da1cb429d84208a0b06a426bc3e3139614fa224c5a70892130e1f189a48893394c4d64447803a111c041c45307b2020a223cde7014503361f189e08147114c05184d70146065400e809500b6283c0a984470ba60332223c1530ba62d22103ce2b1421028e0ca801d07be081c68f80a2840f0b5c10340a38146) (ReplayFast.packedGroup 6 0x2b142fd89df0bfa1ae22fdc5fb142a0f4c35cc6b9146117f62fd8a1507aa2b1c4ce8b6b0bf91dee0318ec2868b0a941a2469186ea0fba138c4950b8a09c22fec7810bfa1e1a2fdc5fb0d211d561c3811703022d5a392c38716e51c7e3cb8b408bf717ec56246f5809e1f622fdc5fb156e1bd44ce8bb5158d17ee37a899d081e2b2456385fb0f0d1bd656386b91462054c1ed814f13bd1bae21486608dd3043c65846b99a3e2b1a34dc3810022051c68083c88d23007453046358e1e1c64005463382e62fdc77345fd92e21de404a80b306ce17f455b8633029e171c0348173155a118c21f81d70ade2b2419e82210e7a13d42ac463386ce2f4c16f82bb17ee0ce477384628bfb2ed477245fb8b8e075c556451f91ca2bf461644a581662992018c0310a3e12922f0c3751a61018614080608a8b0e6c25c449f8a8a1f243ac8cf4857f1e5c1f68bfd030a061c3e94189819217ec51d89d916d62a140c48aab166a1e0468f8aad176a1d8c5158aa902c20a6c32280bb1b9a1c5c48b8ab2831327640c48a0f166a2ab424f8c371552103c5598917057e24e224fcb35155a2dac54287791456256c47882bf91ca0afa1dcce691cd50afe205840f13e23f0c559418993b22dac0c4825187a628aa0c4c77913b22a1436e8633166a30dc5a48aad1552169c2548645057e104c556872d1552191433d8a8513b209744b28a6b152227c40c483ff082a290c4db879706ea094408180f507721eec3cf879d1232140c24f80cd05ce0a5c4018878893f2b9c64a85fd031620dc2f043b9895219ec36e825d12ca2a4437e87110e3a16dc48c82970586176c7138d18857f19ec2a2879707fe290a0c4c693072a0a344f88aa90c8a2a1455684a913b22594548872b0e5a062404e822b06d6118c66683ff0f7210543db849f14861d344db8635018e03042ed825101e203d40ba8039026e0ee40a388cf084208e471382be84a30dd4254867b0dba09741ce854310ae0b9c12841898d2206241ac87b90e9906265af8149088a06241e446918a2e1562319cab30c6627c43308e931551198675b89168c672acc1b0863308220e544db85d3155217341178c1508c6334c2ab8ca28c670d8465684630822110c222863716be17342ab8f088c63239441a8ee3076110b67658599000e10b22fdca3b155d17b67e187071719174e48b854794ce24e2179c12302f103260648a3b05e50ec62b38565192a389c2a342f3955e2dac1b38bb505e63c843a7855901422a8c0348bd3076116de1d48af71d810ec659a8d1f05750bce5b58bb515521cac5598c0712722bf45428b350f022ab43b181350dae2aac60181610dfa02ea064cb6b166a28ec1798aaf150a2ab41d3878706ce2ed42d38aa90c8a12a41ff8a430f2e15bc39587c9127e24f445388a50b3e03243ac83b10d7d15be7908ee70e9e118c66185588a8b34dc3e4454384c611041ce84790902215c64a869a8a7f0e1c08b86048a2331dc3d8448f892e123c7b042f185e23f1460e826f08dd140628080150016004c23684710b2914163b9855d19060f2a27bc7971205135e3c88362816702cc4c58d1f071d13562a483308987170c2e48e98895f0314245c0a10aaa3a0a22dcd15046511661498420889f0e7442f8449917608ca220cb9507390e3e50f83db071e2732217c68b13a110b60158e3e88570a6c21344238aaa1d3a210c6450b49107e21b83ed03aa1f1220dc7070c651066008868f0add105e21a83eb06421f0a203c4f309fe1ca2202c76b0b29100e36e8d88880301145e443e9851209d423843e7983e09d4144846e87bf077c0a643d984fe0b821cfc22d1f4a0a8a06bc0d706c50d7638c8750869f232447c8dd086973bcc44741939eca064a1a2c26f05b50cae383831f84c63b0217cc2671b1d09a62f6853484a30a5c402424f81fe3972105c37306ea2872104cd41193a1c4455f41ff80da13720fbcbb90e462f1a0fac50100260a120dcc24f052e338a0d0c609036d06461198b43081106261e2838b0571020e1ec80831469060e69c878b154904a622a869c819b0df44c74085810a115434e82510d2d02ee3fa86a8813717dc7ba4087934e1f02042c5ff1a9d00b6006800511f9007604a842d003a02140168095013607dc043849501761c5c3578bed07461a245d78e76810f025404389c1003a026c20d8084816b1d6c34f4087812a2b0400e8087010a025404d80b5083227ea05ac095157600740ff80cd013607dc04a8979003a0f8c4f18a4d080a2fc43cb85b10c8a02d471683410bee0be41368d810ad60f02066c09503ee00b432285a7003a07fc04d8aa114f612cc1f189e3149a101405a8bf106820d2c3cb8d0f05f238b449f893d1b020e8c2fb860d0bfa236c2b586610b36150c26a88ad15ba209c563867d0e020bac39688308177025456540b581360254526840508b634445f84087803a025404d81f7005a189c2de8acb010e15445ae866f03c60f9c00e809512f200b41d1830f0411026e04a801d084203340fb802d013602544bc801d070202d40c18208816b0e040fb809b012a2b3c00e80bb1576082c3c585a70c8a064471683e30c1e278c4e0827f02520e9204dc01d012a2b041f38095003a10840d08189012a27ec1c081f7003a02ec55d820b159e1e2c550897708a60f8c20089e3082e2fc413b89c118ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16e55e805b081e2842436c7170f2517761c085dc80b7016c55d485b8682118a42cc4950eed21563ce85190e661bea429c3670e221ccc3a4484d819a0afa178c5c505e1212634782ff07161dd241cc4ad0d8d20c608d8462905b05241e2444f8292011202dc82d1552016c4168abd155220c452e8839156a0ffc0aa837516d62a1c209841513e626e41318107089d20c652e883110770ffc5f848319062297441d8838907f3c5c1ce483b9552212420083750bee25a454a883b150e20fc1ce883d082627ca424c107082a26e241fc5ab0abe1e5c1ba885710be0a4c1b188bb081215ec59e86491c3520f6200824d04b2347c4ed87810a0e3c0a418cc41106120ee5b588399a3e3a9c4cc48319a862ae2416c7810ef23a9c51d8998903f0f4c4ed481b85661cec65483c6902b15c440a85c71036267a24fc797086a1cbc24f405580aa31b240dc13d1033347c51948158f061de4519813d075e1ae23f7c29311de29223f4c36519311ae65658189133d001600286b884e30014138439f800a0e7a1f4c00507d1123e002848e8d67001435942f1800a0bc2142c00505090bd600282f48dcb001437243c1800a0f02187c005061d0eae00283aa8f7b00147674795800a3be23c7c00510710f0e00283c28f0b00147d24757800a1fba39ec0050fd100ee002803a8bf700145c04217800a085a2e7c0051b2d13f6002873c89f7001460844f1800a36c2236c00508d911ce002847289ab001427d4471800a2e6221fc00509f90d4e002847083ff0014278411b800a328a056c005179d029e0028352814b0014604409d800a10fa023c00516b1011600280ac80870cb415b402d854e1b32007c55503fd003630a8107001a0e7442f885b117624b462c400d8eae1d7462a40058f2a0014007800d005a25e40218b6910fd010e007800d000a010c47f88c70f1e007446e840f0139010e006800f000a00b402388c70f1e010c1ed88fc8087003c00680050bf624043228979008601142e38bcd02fa23340f98e4e808f003c002800d0bf616bc480402d8f7a003c002800d0b9e23f4023802d10fd02761e988d0808f2dac4bc402d801e003400285cf11fa027405380a516be231c2fd890112f21e3c0218045096613542da83d311a2046c1fc840f081623345f888ff115218243c8802d1b061184465878102ea0e8c781402d8bf6027401684b30ab2003c002800d120216d426a83f9081e102c5f888ff11521e446c18017008e0014007800d1196029c3a8874f0e1e10aa2e7c00f001a00142e745fb8f2a003c002800d0f7a25e40228043173623f42e7c5cf118d011e4b780470bf51ac6358878489171ac424543378d620cda34dc6b10d3512be35884ae90271ac45c945458a8a17ea20cc4190bf50f9e1f385fa83ef07dc2fd4811983217ea110c6b104411b9637285fa897312e42fd480f9d6a17ea1d5c3ab0bf51e363c685fa8a0f1ac4283480b90b217ea403c9570bf5200e73685fa87870f0c2fd43a1874217ea3facb290bf51fce3588f4087370e6c2fd47ef9f1e17ea218c4310bf51fa67d485fa86ef0ddc2fd403b807617ea1cbc3970bf5083e358820e8fcf3d1c2fd47df9e9617ea3eec6b11e591f5e6db85fa8dab1b542fd47d59ac617ea198c6b106611f4e52385fa8f9733ec2fd47c7978e17ea3e2cc390bf51e4e67f85fa8efb371c2fd47779e1a17ea0b0c6b102c11cf63e585fa892312442fd473b9aa217ea39ccc1f0bf50ac615885fa856b0ad42fd42ab855617ea364c6c90bf50a9e15385fa85670acc2fd47378e6e17ea399c7330bf51b0636085fa8e431ce42fd468f8d1e17ea156c2ad0bf51b463bb85fa8d9f1ac439d42b98d620ae215dc6b105751b3636785fa8d971b342fd46c78da217ea362c6cb0bf51b0e36385fa8d1b1b142fd46878d8617ea28cc68d0bf5136e34385fa89631ac4258442b8d621cf2200cb350bf50126358877c805b25d43c9894b0802003c02489790b9a173c0164401814a13cc02484010a32148429a866e8093136c4ba404792f20124023842a89b71e3c26d879307b6252a2e7c3db0f1d136e0078005001a24044a2879512961f1448584db12c2157c4ba85b509aa100437e871d0e321c844be896f129a181c23e825b1b5a15ea26dc4010a3214744bc80490086173c26d47c58802147429089790b8e31cc57d89788f2b1e4c4ba440192ea25e43c7800f08021e4c4a584d512c215243e285cf0fa51e4e0078005001a1f1c3c944d592f2012402386db0dba25c44b7842b8eee36da200c9790f1e0e9c05380a5013a010c006801d12ba1f1c4a5840116be10ac4a883db128a171c0918e3e885700744ae87c712960f4c3c7440192f21e544bc801d0d6213544b0895d080210ac4b787810ec60582215c7c7129610ac3c744d589ea1352200c0f1003a25743e3894b001e1e3c3e9801d12ba1f1c4a5878f05361ac40068979001e001402180451736100448085a7095212dc462900d114a25bc35d867902c11f4e1ed802c8f8f011c0218b508f8b012402184e08f831c3c3a347a58822023208dc2230086003c022811b02e91e3e4aa878f0f491ef6007800d000a1e4a3d2c78112f11e5659a89708f27007446e478f8ef225e23c2c33d0e791dfe2c6859302fd12363038bac80471234010802307391ae67d2816b170d17f63c88c688bf7) (ReplayFast.packedGroup 6 0x104c3ce879f11560af427588ad033a09a4248854b895a1b92196c5350ce509a6297840f14321e845f883750be2093420a89c11562041c1ce885f11761e743cf88ab057a104c27587b7033a1da446c8269151a157c2d5857f08ea1a9a134c26911a2110c196846309f208ba134c7610eda3a141e382690236117c27c854b0ce523662078a191156235e1f089a091a3090415c48cd8a9a19da455c8ab13c522b60038011051522ae54d8acb033a1da41b38c4f0d4d224e39584f6910f0f6c51a46198792051c21845f18ec21da45e18f3c83a700f40e98618825b06a4096452f8f3a1e7c7b287690d263274353452d946a14ae1e989e289d700547b344e98eb60ecc35d44e58bd62a7a1f3c5f10be61dd2051c21f008902661c0827f09720ab422e82da812f09fc411409381262a442af8893154a14b4297852b07ce169c3c58cf681272a844558a0b119a13ac27484e50132025c049852d0a5e14ac0518a8311a21b442d78e4b026a221c36d88ac91a31e0455041838246171c21681bd1ae5028e55088b511262a9455088ab1416028c4c981230b8614b429787650b2e1e2c77485f71841028e46685b1112614b429580a3144e04f40c185a48147028c55048cf845e05e2466caa10b7e0f9a465c2a705b90f9e3c38aa0875716f41f384950e720eac26f84d904fe0a240918eec918f136c5f64893803a224a456c9d5135e25b2449c8ad1126282c2078a56918715443a848ad88022a823f4c66f0cee078c1188675808a029439b874e8a872d841178676883f22b42a144178f2e105a106c797083d00fe01f820c832713cc0c940558b760152329c22b0fd10e7e050839e8227171408945d18ca617422eac6530ba908d632982348c73194c31c45d98ca617622acc6530ab1156e329855a8c9f194c32746378ca618da02dc67500b519ce339805a8ce319c402d466f8cde016a33bc67700b508b6116805a846308c402d421d843a016a10fc21f00b5187e30f805a8c3b187402d461b8c36016a334c66900b508be117805a8ccb199402d466b8cd6016a333c66700b519b6336805a8aaf155c02d45538aa6016a2a8c55100b51936326805a8a9b153402d46258c4a016a315c62b00b518a6314805a844b089402d46638cc6016a2e0c5c100b5189e313805a8b9b173402d45bf8b7e016a114c22900b516f62de805a91631ccc60d48af8e2a2fb2456caa11157224c20045c98b92016a0c1cb1d0305224e550889313260f844ea814f1539224e4498aa10a5a14ac5da805b11562a943c385c71522112c20a89b2915714b42978ee9127e2dac51d88a71506102454848a9976a016a0c1c93b0305224e00e8a56910f19ec36b888691230d9c64248878a5614bc35b477d8efa12b2151c01d09490a0e24a85c5008d032600880090259016e02d89db15760a0c50883d3110d016e55d8b6f00b603241818d75054505a63c282a902d22e1a02dcabb174e2dac543805b0f160a0c5088a3b1552041c74a488186760aea437c123074902ae1c680aa819303245088283157520f613682a7195d207e1c2826d0749204e1bd84d680f708ac03d4633865a3aca2c3c381170e0e0c3c2811b18d605d22a2c67b1dfe3b02064c0c9145a347c55d43d1855a0d9c646811b0a8903260648ab907a22aea2b7c22308c50f4640f856f08522dac3c383d114ba0d9c5868c2508c618cc022456f87aa2662285c68b08e503264f98ab915760f4c4ed83d513320f4452e83a700b60d9c0648b6b14761e1c2d3850b0b0e2ad43c084010ec6058405d86fd0e1e00344dc822307fa118c358856e8b0f0f4452e83d513322aec5b58a3b0a16157c3c385a7150e0dcc02d8707001a26e41fe8a450f2206fc200450b84c620f455a442f892a364c2c3859a86db05241dc431b88fa244a141cc2705060e14008836d13320c6c4ed850b074a2ae43c3817117aa0a8a18dc31b05050f5e0c581b686370db44cc8b6b07ae2aa418d888687af0e140048afb0246171c3b283a504ea3b2a18dc36d13322dac543800900b625a45378a950ae20c6c55a8275085d0c6e2d5829b09521b6c33d895b201a0f34213847d11e21c146638aeb11ca097c042428386da26641418823120236e418d428390de2ad41b6899900b61004440870713e609dc205828313b62974480881307ad22061b6899908022dac54384a90dae19ec12686990b6e238c47786b70e562204443cd1f145922061b68999157210045b583a70536276c15183f906ce15ba437c24d06da266402d896914de2a54349827f051234ec4ed89010802204c516829b0f021d8c151878b07f210340aa89b906f610cc55c818916d628ec0b0855f0c2a1e1c05d85a70dfa1ec462a8927126604144398ce310a2336c15f48138ef2051c409436d90de276c4408ab506da007452e840d137209fc44387630f01221e02d8aa90f16054c35486fd14463b6a440c05b0f160db4554801d14ba10344dc80ff00b6185420589f30e0e383c3d8487f8c2a360a1b6c15306da2dbc4ed436d8f0e309c2e18a8711022ad42d3815306da016443f8779070212a436b867b00b60fe4205815513e61e44383825b1f8617b42db8d1911c617dc14a847505261414685859a910b15ac1f48586910716441d248818f0e170c4d7886f13b50f9e1f381170755016e02d887f803a2972437cd1f06d9)) (q (ReplayFast.packedGroup 6 0x3e6c560867b057a2c0450c8005151a09344dc83fd17e20dd405c841508222b3c4fd86070f221c1c2bb40b980f60014546806f07fa088c0bf89b9082a06ca03dc2bd01b602b45808a191f362b0401d867b049a27040b48bf100f62ac42af81071912178442b407b81b60014546857100f6059410d407b800a2a342e2807b055202e20b4c0ad000a2a3406d81690d6623d40b680330b8a01ec7118dd682db036c056843d13820af45808005151a01bc655816d170e1e140ba416d800a2a34558855f057a036c0568b01143204dc0b683bb0c8a13e45a185a082db01bc1178b61078505a606d8005151a059612080b991222b2a056c005151a01bc06d824d0022161c70f814714322ac45c3878513ce05d422780f1021a2b3c4e084f9117a218400bcc891075001605c8147029217ec056816d002e068c00b80db04f227ec00c80ad0076093405c81370b4e051c7cd8ac102d22ac42e082bd16022864254897714f600140a485fb08422324460887b11ca0cac567841507fe118c7858bf10852046c1ba80af0125005e05c80ad02da00140a4814701b605940e2828104de005a0e2c0b9029202b4002816d02ca00ec2e385a7026e036c1268abf155e05a6254863d1da614220b2c5fb0f2a0ef423140ad815a05a45c28784815b02e40a384b301b6093401d802900d2059408d8b491dae23d4056826f0eca2b047658f051561068e5e988f482d302e40a485fb19160f0a05ccb870f0a05a40be80db0172068c1e282d11325068e68f80b91596046c1b280db170e1e140b48175006619b464c8311038a148a05ccd1f01b62e1c3c2816902ea12cc2e8858f05ee04740888acb04d609bc5ce8b8f13f62b043b08429088a10f4330864f03462b3c48280b882d3036c169806902360f1206dc16913620b540ba817d13be036c01d85fd13ce17342e0835b08ba0b82291c0910a4627321adc0f1052a0f241ad8ac11562109c54649ed95162abc2138abe86b71d8c1ad42d593be05a403482d51061279e0378b6102f917f601d81690bfa2dac4f38b7d08c5279e08d845d09162b2a2fec5fd13ce046c22e806905c1279e4d889df02d2036c612846307923dac16a87790ba239022fec5fd13bd26c64ef82a91361277e4ef85fb08ba20b22fece0d02d20aa415282f70bfa018c0ba89b182920ef461280448bfb05a456588f5028e0d9c1c1883082d326c40b443c38786118a227c1d704350f0e72085fa80f71e1403d844f02f10d6e7d88f0281b70f0c06d82d902d20edc231421b85ee2ac20d9cb5b17e217f456740db8bf6086c1e1814902ea03c43b880db024200d435583810ece06cc3c08a1883670d9c1c483710076114c525835b155e2afc3cb82630cf606cc1ce40db86ce0e2c06d43c380c61d9c3c08ed687373b5c27e403b878600ec034839b09f9277e16c816900d220c24edc6fd0f8d2766116821d00890d4e2b5835293af36ec3dd45d78ce619c42a885d693ab16f42a88676939b13cc2a6867303de14d24e5c551137b19d433949b996c2333a4dbc07b013926d62a8874693670d6415582da93630d543c249ad8b8a2b524d5c2a709a9269e3718730933b244c6a1488197a622024ccc06f0b8a05fa4cac2eb05ca228a4c9c22f08c5263e4ff840d1351149606787510a4a02424bec2310cea087c2a880450e6e0aac4bcc4ad0d9925d63c2817e844b15441128b610ced045e0038011022e0f042cd85bd094525c613f816692df1544271496d85562f2a3abc381055a3a143ab4207855a1f120ecc1d9064a081a16ec27f0012018c3bd85dd05ba0d5c15d4587821e051c2c3496b8c4e1eea4a7c94f155d259e222896692d30d641b580a511a2046c4b3c14b0789255635487490676324a4a7c955072a253a4b2c07514e10da61b4848a92c317243c3495f90e6024a4aec1870316240a31dc4ad0d89146e28d863a929f253c55840a7814e1d324abc21f046201124aac01d14b5242e4858d4292a3154427044d189a20cc24a6c0a10ab109464a7894d12a2276468f825092a306242148b6b06ce309458684630f0e22a4022817317ee3c842ac874e929b253c4a689968cdb155c3368830929f283c68f8a2b129e27641fc8a43086606241ed8996929f347c51583f9148610cc0c4814e929b053c1f089d8929708a430f86728d0b13ec3a740d789da240c34280d692132424398478d92261e324a2c14902f113ae26d849512561ce41d587df1e1e303c275436d813e0db249fc123037a05fc7d08c66927b154433ac231043e19d249ac1671ed124ae2b4861b15a924962f285e90d5609d426a838701dd248e1c082ff0ee91f0639987c0915f125445788bf002524662af85ab0af9201e2568806922b0dd4134c10704d1244e620890a812b0254059490b833a213600e8a648127024c42643b181260ec2318c0930c610afe04982be810b024c04241fb812607ea481c09315cd081e04982068253024c094401b8126006a22ac09308a90bb604982ec9203024c71348ff812633ba46ec0931a9123660498c949157024c6bf48a381262cfa232c09308c913b604984ec8f9b024c3e648278126209a44ec0931145200604988008ffb024c3fe47f981261fe23f1c09311391e8604987e28be3024c5cb457f81262bc2248cc05156109a61ce885f117613e20cec8ab081e286479a840f0be2) (ReplayFast.packedGroup 6 0x2a340e3834503fa04c20e3c29512ee29ec4ab84630852046c21e80af17e2071c4e080fd06ea1b5c3c5867b075223e4478886110f620d464483ed17fa15942b3825705f2061417684e70c61071e20889fb0e0e098c2db415782be028c0ab81c682bf0da408d415787fa10445f889fb0e0e098c488815f02ae172a0efc9a1042e071e1a289c081872b2c0618acf0552075c4ab84630bf6046a098c36513f5030e2b88a190552268456584150262104c4fd81c70186028a0e3c3ff17e2104c4fd8415138215c415480c30442118c065804503be058c560871712aa3e6c1c681c682c70dd4131826881932b0433d847d0299030e1ff8bf1082a27044bb8a7b0852046c0578369151a030c560890b0e2e08847c58517192602ea051c2310146118a025c9e3040e0f0c42685231432012c55883110922058c13089a103ca2b2c21e8bf106ea046c0648c8d15822a3433d86d708fa053420989fa83cb286421e8bf102362b3c56585fb05b609340f241fd8dae07f2130c9a10b5a157c13083fb17e2104c567841118a62702130c3c70abe26842d68531143225dc53d89fb055a118c13c81f30bee3c9420a83ff116622f44e08bf10bc2218441486830d0232240dd81b704c20bf6040895c85b323544e042ad878e2b3c3c583c5026e28644d08e070ec214c42318acf134216b41ef8229002227042128edb07ee1bf437c8749159509e63b08765078a118c0ef87bb1596242c1878e450c9e17d20b1c9e30786392476b414d84c61102025c52313c621341e18207062226840258acf04f20534156838d02c60f12156c3c508c6077c1ef80451bd60b6c1e280e10022001c1e3876308260a445f68723115d05364d0827914323e545678231013e02bc1e28571134225dc53d8a8d05b22b0433d86d7029a3a5c1e38bf106e23b5c6288cdd006e27ec12682ad0bee118c5d78a2903e61b8407e839d0882030c42f8479086a10dc3f283d7114505363b285d91a1205340038eca85b3032456542318462118a13ccacf143225dc53d8429023610f40578bf11596323420a8a8d1382104c4fd80c31582032638b8aa30ea1030e07e83750cf6098c36b839d00a2257c42b404b8a46278c42683c3040e0c4417e89fb009610a4222811b088610f406480c304622a8c339853509fe10ac16d8313014e2b2a061c9fb0186183c1b240c9887a27ec21485f7018617dc3c5843d17e2046c21486250c36294c5d68927165a1f0c565872b0aae32ea061cbf1175a1fac493404b85fa27ec50c89a1078a04dc06183c70ee63b5c13c82d90096009c01582ad0b32169c2bb80c906cb10444e040c981fa13ea061c2fd13f60f144d08765082227041a280c9018615dc2cc836505bd15de334846286cb1634015857709a60b6c1b28aca8aef3b2c13d82da81870f142bb85bd02c6001c06182de82c70f7c23140c98192038447a827902c515de64b8f5b0b2d0d162d88e9c85fb28644d083030aee2b042d0843d1d2e0ff44e080fd15960e24298876107ee0f1409b89a105b6392416f83451f36012c07082fd00e6125471185a709f616f217ec6f901422a8c17e87a30e9516862bb8ac117e21684214811b159632342fd82db068a176448b85d31f3624e44e0856b15fa3d7c17a45fb8aae17463a787510dda1ac22d0c3c517e215dc5608a1913422b2c16d8e4905be09347cd8ed7078e1d8c2d080c380e6030c23145a197da3c3c24a86fd0e1e2b44488801301fa188c4e04577943226842bb85a10dd60f1409b85cb8e0e19ec32281fd1806249c1498b2d0b4a1ad477445a18d260c0c3d48acb061e111408d843d08be155c21286290ce61d442038534861f0f1423183df0462077c003801105220b6418780728aef12c434983030f52169c2d885b3151a2b2c2a888c30e9e136420386ed091d148e4f1884d0786081c18889a10a46093413b827f160209b44fd8ac10cf615dc558840d058e15ac4e083f9081e2fc456787970e0e2b2c2d087b1125a24c447388db0d3e3b0423a8a8d0b3216f432282010b4e2c2a2d0c40f159e10344e0856b0bee183c2cb859b022e19b475f457793c62134291827f158209dc4fd8311134216b42af840d138203fc2bb45878b5a3a8a2bbc3f9081e2fc456786150f2e3a82291c3c305b6278a27dc201102e37a225cc5b910fd0f0e4f18b7d10990eee1638d72855b3b5c48d803302c5081e4f182ad06222b2c103835f003a29941e882df05b639240398aa306cb0d7c1898750840f278c5658365109a0ab417f83811d0a13ec16d827f158212e4214875713f6081c08d80c31546103c56787510cc21ca429089cc86cb278c56582ad0622007453283d106ce0b6c72482ff0fc212b4407829086b70ea447b88a711e2239447c88610dae12a433d826306ea0c7c771839d0e121c04663889d0fb608fe173823e8623278c002884c85ab0f141e488d105fd08b600880a90eca391c07781e70789071e04f81dd0b9502b61168069019e05fc05681c70ced0b460378b6112a109ae0c58185114507163ad875307d906ce2ab80ce834704445ab416d80c635520b4c5570ced05960eb89c281b71e2c64d40b9888a20b2056ccd50ced01ee23c87091a2d00ee11785c102fd001668f8005151a01ec111803b023a266201dc07b01b600145468ab1007605947c9403b80f6088c01d80db015a))) (q (q (ReplayFast.packedGroup 6 0xdec1b2881512e610cc3cb86b9031222841ea8a1710ca39ec0928295151609942d98abf068a04c42df84010ec61d9c3b2853f037e0a7433d86d70c0a295419a824b08160b8c07d83eb0e0e0144025809b11b1219621988651276245c453c5bf0f0d22861d38acd081e3a2244ec40d1d0e21fe4cf800514660ff45f8887f08661ae243fc415159a267c34ac78703ae17321e1c267159613e445982930c8a2dac20084091515095e12b869516ed099e4548aca84af22dc49688b304ae099c3c8837516ee0d8c37f8705078521065658833872a347c74445a18c1219142d0482f84ae099c53c40e182fa03840bf451b845e15442a181dd00b613642f1840d0a3520b620580fa902f1dbc1cc8282901f253c50747fd8246319c1f485988fe31e1423147e18ec21f8203dc53b00f51fae76e859e8fc31e044d04235814202a411a47c386f60d8a18dc99f003a262c4d089611322103c4c283ff13120dd43cb841512fe10043c385a70b7e265c72b80cb0636266a0a6c37502991e561448c2e8f0711d40ab471b8e3603ea3abc55500d6138a286c5510a19084e3fe882f042519d62a88b610cea1d4e2a185e300b51c8e3bb890b1b0e1e3237cc36b0e951bae2af878b0c8a16a467b46b583de114234bc15d1341198621986608a8715442a146698e66294a320c6750ea219cc32680a48c6301e418645fd8c1623722fdc4db1f3a2fb43e38f650e6625e22b7c56915a909ce13980fa850b3bac5ee87730ad615a4290828488df0054005801308dd141e1b385cb134615c42db8a8f0c8a347c25484091182231447288a50bf62b0c3c089af0a0e1d8c0af81610896128429289c3181e1d3c358856e8bf70ea471285088b9715c42db81530b9334cc3c345b796d604922d0cb3109f109ee13d80fa8ac31cac298c74f1e4214962ac8aa30142031c287cbd3057514364ec805a89f7057c50c448b86f610cc5fe415f82be10021a5c34b1501057e0af8a130cf6122c36b8a17003a280c27d898511521e1c51d85a7141e1914254847d0abe12dc64088c5201a14e445289c70d6e0d9c65b44fb942e347c4ff815309f5057e50b850f029e143450b864508021e043b18161091612cc51d8a0f02be02ec2048a1b0dfa23043c586071d5d143e2868a17091612cc287898514761004065900f141d148e66580fa8a1f347c675450d8f0e285c68f89ff0b9a261427dc3db149d139e0928cea8917139c50d87871412170c507855f0b9219142458985003a280c68f89ff19be23045758d031d51139e3c38a090b86283c245898502ba1722248c9290cb1122e5b58a0886c30d8407d44598c5a31e21fdc3fb01f5104e50c89c104d22ac21efc46d0d550cce37c82fb06661b2a1ebc41301f5079644a88a503c90f1e3808709104d0f0e2b1856112050c8e193832283cb07947db87f11081081e1038a34877f1e5c1f680cd12b90eee7c48558876305e4777817a86d31dac3ce879f091e166a0efc26f03bd04be2e1812e86cb09445574347882a1292192c395063f38cc4d04311872a0c3e67889a0860f003c51a42fd8556321217ccb61045e05fa17ac56b02a10bb6091806b12e90b6624b812b0b310ab63ac83b08553189c152c93d13a90a862de892a84f317141a3426189b61aaa118cf070ced085e114862913a9079635b86bb064a0a820efc68b173d07762a885bd075612c47a641c78efa202a098c5bf0f0503ee4fc81c7138a27ec07d8130838f27ec09883db1a41057e2008b6b019504c60988982827f1b6c254829b0abe15ec45988b9052623bc3f788950c821aec09f84bf09821a0c340853b00a6240a0acc6210f3e15a455341578c42304a098c13113f6055c0ac801d16d61e1c69089eb13de171c4fc83ff095227c42af80cb13d212dc4fa837b0f2e229c33d88a082b327ec4fe81571476075c4f84157915227ea098c40113f5032e38b87810ec6058405d407f8b82233a03cc07f00f2030e1bd8092813721dc43988e7124e1a5c28687b080971cb4175883310f62ff2007c9e30786213402582a9001e026c4ab80c304ee0b4c13e84631596046c20685570a49030e42689e30096003c15283111342103c567878b07762ac42d6855f081a0b6204dc00f109a0c44030c645081e2b3c3c5840f159e26842d8840d1d022702007c9e30622081c1e1884d0096030c55882a5055226845658131001e2a3404d80a300c2032c56784a9068a055c4e0856b18fa23d2065c90b044218b42ac406181462a3403088f50ad612a40ab8463019608820abcacf0f162a344d085b30bb219141a289c105ea17dc6608b33124e056422c409b9342030c098800f15620a941df83b7023617ec03088f50ad6055c2ec809a82af244c4858947175d026e3228429159e0d1464389c11272026c17a400f81862ac424a8157023612c40074157854a3b1447a80c31562125415484b1001e36fc3b18b9f17da0b4c38b8d35159e16f40ef846282632ac450c82a9052a25dc53d8ac102622b3c20a841307fe27044fd8bf101fa098c3cb8c8910ae217c67187e502ae2a340af848b0442028c23180450a9208040f181dd153624147228a530f761b842fb81bb036e06d603f82fc82af03f41318c8910ba2bb442f87e510ae21cc1ba867b0dae0c7c028814d0e02143c4ae83ef07da0c1c2148e37036904c633d82a902ae) (ReplayFast.packedGroup 6 0x103c09f87e0812b00fc0d08055003e18842c682090f021d8c3bc86a702b501564ee87810a5e350c38b8350807f0074059809502ca05cc128818916d200740598251034210044e987f303fa0ffc1a38bf1134a16c42548645093e1e5c4a489cf0cf60f5c207815f01fa098c1ba807b0fd6014464485670aca215c42f886106b621cc1498897069e00fc21080550e5a0fc4451422187aa057a0fec3d50461068600e80b30802007c3c383671882347c2e1841508b214942e882350441062600e80b3080219ec0b2809513ca0d9c68f85b70c8a28dc54786d70ac236f20b9c165012a05cc2e589e482e7059400e80b3046205cc2b8801f0b9105ce1ca801f1a3e139a0b2c095003e053c4c04095803a02cc00f80951346347c2168986812b025409fc3e102bd025668f83db003a02cc2078a36803f007c04a40478e36148c3538d7d0066011a00fc01f16d628ec1b284011a3e1e1c3c080cb0b4e17343b1816101761c3c0b98165014a07340c489e5146e2a3c4bd8a7f1a8a1b6c14d86450952176c20488c5112a229479386bd0e5e1cb440088a311fe11dc09f41898f0e173451d81d706c9059600f87810ec628ec5b5840102c202ec3b087650f0e17340658d1f06ca05942ac80a1013e1fc4327845107fa0fd431b85f503ae0cba0b2c01f16d6100468f87870b9a1e043b1816102e628ec05d870f09ae1d843b380cb06ca17443a781f304461cac358833702ca06240af83f917e2075c3cb89e5146e2a3c14d84330c8a37343e44189872a041c1af83f70302068441288b709f105ce1b385250ba21d3c3c2817317ed007e00f83a7031200740598b6b0f0e0d9c0fe84010b9a1fc43c2836711421744034855909ea1ac479041fd83121e1c2e6836716d6007c1d381fd08c605cc4b68bf70a6107f60c487870b9a0d9c5b5801f074e0cf4298840083132dac25f8bf103fa0254454801f08362b0c21981d70311106e25f8bf103fa0254454801f0836057c40a84010fe6198454789e50a1210cc0c4441b897e2fc40fe80951152007c798841b04ca10cc0c4848d125a22dc1e989d31876269220dc2630f2210cc0c483d30c0e274c2da841a897f07f404a88a9003e0ff41fd8a3b06ca0e9c1fc815f193e31fc1e989d313ca26942da8707001907f651d801f012a07f44ee842d87a608c6207815e83fb02541b284011152007c207815f07a61fcc4e98645095212fc2258c9f04ca26920f2c00700ea038200fc01f115106462ab81838462016a0b5c09f03d60ee200fc40102a6060c0b58bf1012a2dac0fe8a2f144a1e5c33d86d70f0e169c2e3836508fa157c32284a9097e10240c887eb003e23141be81e483fb2dac3bc80051c1a19544ee89d31f9e1fcc4f284bf081e0f5c64f815e82d702545b583fb07f20ffc0af816b145e289451b867b03f905ae3bc816a8307060c3c0416b887a2f440a480a508c605ac5a44183885a057c00e80b3030605541fd8b6b0ef228bc512867b07fe07f451b442d803a02cc0c183f902a9060e15e8b6b0f021d943bc8797145e28944a9867b0fe612a42d7864509de28ac2e38183085a057c078812102220dd412e8441073a237c3f584790902218411c88d90e5a0d3a277c5af09dd195657d82508a531b6c6e440418cf61b6402084a907521adc14b86e311b1142612d84bf8a1223ac44b88e3052611f42548f050b56157c20485cd097e195429448a18a1e0b7a44ec107024917462e8846290ff053c007487181362782001c00310e121962c98035147d20ce2b180f70af9111e74789a2884f28dc1ed89a2879b111c4bf43b38952157c23e867b0af622cc14988ef01c60d8c31e83a90766261a1a5c6dd08fa0a6c4ad84a9079a109c478834b201a1c146638aeb11ca014c042481993220f6c4e9415b82b6266a40ac01d105a02ca22dc47d08b50cce389882282db2b2c566840f012903ee0b680fa86070c0c19940ad860602b2053c0a701f51f7e7d380fa8fab0c0c45647d38faa03ea394c7df01f51c9e71c80fa880f0c0c203471386062bca302c8f301f513a63e980fa89af38bc07d4425860636aa208c30316fd0246181809088170c0c3934315862a03ea1bfc3030e510a3e181828e85170c0c145408f8606023a044c30301110236181808c85f70c0c17d4317862e03ea146c30305190a46181829086030c0c180435f8606109219ac71301f50c4e18980fa850f0a1c07d427786be03ea133c27701f5099620880fa84af2abc56681d703b307645198d1f1595076604d89e104ce0f6c4cf41bf8f7a24fa098c27f09e1026e5658095013604c44cf887f137e0f0c50b8e7f0262267c454809b026221fc4df8615133e0f0c50b8005146615c42008b6b151626bc7c08abf0abe12a433d847d0dae15ec45983f9052623bc5f885a309d2135a098c833142e04c455f89af081e06fc4b041319066285c04d840d137e100407f857112e61a4c33d8131159a185412b8961151616b42af8d6d13da0644254847d0dae22cc45c8c5f052623bc44a87050b461adc05b81d9097d095e09881bf959a057404d41319066103c50b41258f2218542c188bd116e218449682571911026e1b2809b1476267a04dc09b17e20fe4744809b17e20d943bc800507fe0ff44cf8acd137e0d14098409b8136206206fc37f030e03cc2b380df1192168a04dc89d137e)) (q (ReplayFast.packedGroup 6 0x106c56086dd151a154449e84470ea2294c052862b18f6150c1e68673139a103c18d81ed14320f541e48a348837007c485819d03ee189c529844710050cbe00f86d911322b042a883ff081e242c1988adb082a2fc427d85f70c4e303c216813d06ea2ac423a8107073a217c45d8b54809b1054026813c8193255c3358d5c809b106c388879d081e13ec4b5801f1562041c197804d001e278c51a885308720dcc54683d7019206c638884f50d1202ea026c01f009a2b0421387110f3a103c27d896b003e2ac408383d704b20ffc5f88c8910be22ec3dd85f716a90136388879d081e13ec4b5801f1562041c4bb8a7b0dc209741ff8bf10f2e0dd4644885710be217443988bb15da116c3ac867b0cfe215417183eb07de10d421b818b030e11942c0861303622574451804d0fb1119623e8483090e119222dc5e10ae61a72197c32f1075111e2a888b088730d9c461432f88361c443ce840f09f60cbc18d837512d6007c55881070f760f5c2fb84391582098c41f443986ea041c344842d073a217c45d8583084f11d4607432f88361c443ce896b003e2ac427d8107065e2b043448427191210b61268bc2884f1e7438887bb0bee34ac42f432f88361c443ce896b07ae13ec1ba801f1562041c131839d065e217c54688bb0a8617dc57f441b803e294c315841512160f5c1ff840f027a2b045f884fb04c60dd41fa822f0a86233454685a70b822ac4083832e87eb103c1f9c4fb0636007c1f0832510fe33c21f8c67d0e021a62135c3eb07da0b9413543e985d60efa1e6c76d0f750ece3b8802919690d9600f884c829f0e040a784fc86bb12a43f7435b828e0ec21a8c179099e05d21a5c0a513250d1e11489e2866f0fcc1d240bf817e0222197c47d073a110442f875911763aaa178cf1912110bb60658aca84bf3a945f840cb8196007400f8a6304be057c1e1813d082a1a5456640b5816a08ca12fc01f019615c4129c2570f5205b2128c4ed109508d600f8abe8463007c5664229803e21c2110cf0700b5032e00e801f02a6082c706887114c61ae4519843317e20fe4065420b803e2aba104c53b114507f608e813c8343099409e4195892a0bc4088856b1b6505ce314813c82cb08a409ec13d138105862b288a282b712542e2812317621ff20aacd730b3215ac1f4414f81420bb208fc11f00c605fa0a0c429014504fe1c084fc827b007c4df41018962039a07ec94d0e95038e12d87070a3d034e067811a81671ccc5a940958e6e0aac3fa40858a9a0d7201fc3731942082a00fc01f012a100401f8d1f130d00fe00f8095007e021407e817313021b6c09a872d0e5e12a42d78645131a250c3c587a9003a02cc14d8dcd122e3a6c21c815507fa111c248853b0a8206644514085812a007c04288a7132d021604a801f02e626044a1803f0f1603f4259801d016615c420084a90db602144cd87811a3e1d8c4c38161053602ec37e870f1f32176c069847508ee11fc35583d302be0a2413a88fd01a210342f8897f0d76185428840d385361b6c2af85ab131a250c06984a90abe16ac47787ef0d761af47b98c0302821a043978611125a2ffc45140d391660f4c2bd815f0c2a10344bf40858db612a42af85ab131a250c23e867b069640344c3863d0ef2094c07183b301a622cc471861104be021204ac4011a3e00fc04a80fd0f160074059810102b610341a285bb096626a44d284a9027a0d9c29884210e5639f2080c095003e0074059803f0202057c20683450799049644186aa82030af46624095803a02cc04a88a704a1025601f878b01fa00740598095024a1c1c0808d1f08021b5c52884b911c606544c741018e0e11f40808263016a1c343ae875915de3b4205ac2630e0e22f445c886115da02d4768412581fa025423e8693003a02cc2dc803f0f52007c40a813f02ca057c1fd810117e208cc45988bd0526243c4308ff1191204940a786d2812b02541ca8d1f02b50656149879a82b7007c0a78cea812b025400e80b302be347c4c783db01fa12cc00e80b302b610344dd415b935e10344d240958f021d8c20080fd0b7215c401f878b0966056c0ca809482b700fc3c087631a3e100407e85b90ae21e2c259801f02b606560b080bb03131bf476d40fd803a02cc07e87870b860d944b081d7007d059600e8265016504fe00e80b3102a0fec32e815e81970f4c0af403f819600fc4b080fd9a3e289400f814f1031032e3c380cb007e0074059801f0b7e0d9407e813f1a3e059418d840101fe05cc4e4823316861e6a0b9c01f029d05964d18a3701fe08cc45982930f36100209fcd1f01961b7407e801d016600fc2df8365003e04fc18d840107c203fc33d815f102a096c22d413f803e109a07ecd1f003a02cc07e801f007e0c6c00e80b3081e10540af83d5135103f600f89a3146e270c1ea840d02bd032e01f8961003e100407e8d1f0f0e16fc06589a3084e28dc4f289af044103f609f8095803e05ca02ac33908c500fe00f803f00aa025407e816502e7053c4ee4165807e015404a80fd027f007c4cd83db1a3e28ba07ec01d016610043c080cb1226350c38b87870ec6105435384c309a1025600e80b300aa0d94200801f1346347c51b85070329015600f80551a3e109c0a789e480ab1e1c01f81a100aa0074059801f012a03f438b899b081e04fa07ec0b30f76) (q (ReplayFast.packedGroup 6 0x171456782bd080e11cc22784ef092e044c16c80650eae188c146808f007113be56087070f160af447a833309f61eb44938b2d1a5a0f4c3958a3507ea139e72d84fc88e71714008824709f6053c0918db3099238fa123c7070f161eb44938b2d1a5a0f4c395873b146909162b485c509b61ce4394815b0ade303408ec28b0bce09143ba4043857a302c0218ac109b61ce4394815b0d8e09041454043959e091c0358c0b09e61e2c34980430e561cdc6968785008a24e457e8de9027a188c08e81970f4a072a021cacf048e01ac2b482bd0d8a1b343b8868f09fa113c02184ef1b66101c269874a848f302c2e282bd09be138424a85551582139c36286cd0ed21dc4347847309fa2c5451a8247056e13bc2f483390cc20fdc5f844e78aaa15a42e2878b0e561cdc6968785008a24e457e84e71bd204f4311811d032e25642fa44e783da2f7c6f4813c8607070c4d081c3017e2b3c15e801d14ca38cc1a282a9881a04f213cc82d14c909ce0e18aca817f070c56581c301fa216400e8a65081e13ec15e80bf07a61dcc51a8ed707320c9205fc01d0386299407e83d7082a02fc22c840f09f609641ff8bf102020af41e98a3504e6146452982a9191209e419242a987ae105405f83ff08b209cc28c8baf0f761bf45298679081e13ec5608259057a217457683250d3e17143c1427384e61dd205fc79d0f3e1ed43db8a9b091e0da42a48daf186602fc3a842738ad239140fa873310aa1cec1814101803a070c53280fd0ece040417f8a3504e62b0456581e905522b3c20784b885532b0417f8a3505520bfc51a84e709e204f2273c4e71bd113be560878b0c8a28d453d85db09e204f427786ff0e0a151c7e644f1881a12e2277c78b0c1e1eac273c927165a3a6c1fd8bf0858b0d144d042a98cc22fc41e983f909f5085e3d4852107fa18e20f4c97714f616f449e8551042e0aa44ea818300b604f456785f70c3618940f481ef0f163174529834106c21ccc383825b0e8e1ec43d1892712662fc44398851086618c2139c2ff146a12e40ad81c787b62682080c7610eca1d9c3b1801d0386299407e82bd0db22b04565849517da2e7c37e871b0e2e3e741268acf0202056c4d68db3073213ec14585e901e224441218bf11e6a10f41fb41018ec62fb437e82bd1342040415085a70c8a38cc206813d0c1e37e470041c381fa0af400f80cb038614cc368813b0fb9070e45a80fd81fa11942008aca81fb116c00e82bd003e129444c84db03861e4c3e3849d038e13ec07e87331eca0b1427385cf07ce13bc139846d064a051c0d144ef857a13b63ea854a89cf0b1422d801f1132070c15e879309b61342162c01f1132071c27d82ff1e6903f616287c709361e4c27382ff095a03f436644e789b618ea162c79309b6133c25682c4899f1f1c24e879309b61cdc39989571eca15a430d86410aae1d0c022864d0ce2164425684cf05fe173c372814b07ce03ba267c80b0ec2106c05141c788b6007c44c81c30f8e12743c984db003a129415e827503b60d4c16381c7097e186c2cb86410cca12b42ab82c50e6e01140cf85f50e4a111e3b0814b10150b163a486cd0d8a0bfc31941c788b6007c44c81c30f8e126c0e384471ec9071e00f845b1132070c3c98275058e1f1c24e83531ade076c26d84cf08b6007c44c81c7003a12940e1879307f22fc40ed878b146a0b14219837b1d362504435887b1cf60fb409b875489a312b440544cf85fe248c1f385e70e4a165c0a385d8897f007c3e384db1eca17ec39984bf098712b440840fd8c6603f475944bf8ec20bfc12386fa86f3136c25686c505fe0de20e1c45b003e3e742b4889909b6007425281c30ece0bfc51a82c506f21a9425c828904ea0fe41638bf10b361664219861b124a169c09b88691cf512e679a84fa86f3007c25c41c388b6007c44c801d094a071c25681c284930c3418480811329070e00f8f9d0ad21c6c37e84db0f520af436286c70e82092412686a5101609041bc8bf1097e3b5c1c083b70066118c2cd81c306bd12fe2b4801f0eea179c2cd80f1058e244427d424989b61b1439f87370e561b1c00f8f9d0ad21bf43c586ab093a09242e783790eea13945f885e7137a34b449c8afd15c1092600f82bd056e092425cca351e6a0f6c27d886f1341116e795801f151a1b7456041c788b611940e38acc88cb1b6c54541c788b6136c0e387930e2a2b2c368877d0f95071e26d845b057a2b2c3688d1f038d116e00f8899159e01343bb87170e46126c223c73307761f02213c1230b8213c21fac5550df10fce2a887c109b63c3c5b0867508de146a0a7c5c5029d0de61c48378867f188c09e43019abe240a177c2ff00be1e1411582b509fa1dc4363405f8242017c0bf84fd0056319216fc625184509461f583ed05de062c128404d86ca103c02683f284bf1cdc3a4423386020cfa026c365082a013430e83650a86103c00f82df07ae242c09e8ac109f62a345588263020e08cc45e83f504bd106e3268b1a87eb0ffc1b242df86ca007c026861d12160b7c2a185c102b10b7e1fa836485a31544168806f0e9e1b2416f432f85ce0bac481404d803e0134426431b854e092a016c4ad005906c61be82e7052e1d7a026c01f009a391418d836708721d44546854d14a62a6c429896b0dae06c4560431b803e391402689e3065e) (ReplayFast.packedGroup 6 0x10e27c8ab0801b00e4021800d003e11944034025823611742ab8750801b010c5658899007200343c68ace801b009451a80431132136c01c8ab1159600745328a8d057a1e2c0c482c9059601f4006825309ad003609e84fb0dfa16ac006407d89f61e2c3d4897714f62a3434983fd04ca2fc41ba82530dfa3e7412385db0b6a181c2468b8301b6249c499892d021221cc5968851116e105c323830905d60b9c29e80d700fa1fe2129c4ed0f25091e17f84db0e323e7425686c50d8e1cdc5b3873f0146252c1db84e4831310341fc813d17e2091c4d08ab1151a16e40c487c708ea359a123c38105fe136c2ee84fd13a208ac1b583a303b61ba40a380c70ea23e741f3844c833b02f40ba4025874e12e4021889900722ac4565801d14ca25dc53d8a8d081e1f4c20683f9159e04f45f8837b086618543c5855f0b56067443d88510592085c1668024842f1e2c1f6818b019a041407b82bf0fb607ec66d419d917a24cc2bd87b108ea276a012c37b086618543c5857d18aa22cc45e86fd0e061c2c43987930f8e0efc03c824d08ea0092023cd6f03b60672021c0e71596039c021801d14ca011c01c82171562091c79a81c3838613ea123c04d07e612e210bc0e70086071c51a41e98aa6138a021c0e700862b2a0cecb0f11e9010e0f4804701ce0bfc00e8a6509b612cc34980390dbe23ec444888d0956010c36283770dca1cfc47a8fbd185d010e26d8f0f1562067402185e50bd6085c38b8acf03ae272a10bc7930f8e1acc262873b0c82242c39586eb159d06767ce846f0f261f1c399873b0d65010e17f8ab1008619d40ce876d04a506764d084db057a248c719404385fe136c0ce877500861c5c7ef41e981ce011c17f80391562007453284db09661a4c1c681e9094e091c36f88fb111a085c2b68775033a094a10bc4db1e1e0bfc7ce80130e66085c1fa8dbe833b12dc58e893b11822bf43c4819d159e1bac3038917064e269c3d5425389b63c3c2a887c114a613942f389bc848f039c565421785fe0ad439086ca83d30e34073804705fe00e4558801d14ca2b2c26d86c50e5612cc3498f0f10221b7c52988fb0ada13944448775095606742f38acf0dd6272a023c04701cf007c01c80cb133e039c1f084fa8203007c42040e7803e094a023c04715960074252803901ce040455881c3881e3f7a080c2a9156204042a8840f159e0af40d481c305ae230c56d86a906620e1c052835911a22b8c2a18673134207b40f783cf110d070e30a85510f161bf43d8892d116e093c0e189a103bb2d840c141018aa208bc10f895713420294461874f0e1e1ac419d8da9110d039e565801d094a011c01c8ab1057a039c0248551081e2b3c3c5840d027a04042e880a503862e8c4b482d6838718542a886fd1f3a1ec4326892d00b622dc5b0824f1341040611784611342230c07ec5ad0311039e023801d094a103c0738ace811f15547d64047959600e400e84a509f6011c3b1808f159e013421683ff082a2fc41ba8412811f011c3b38acb003a129415e808f01ce15441178b610a86016c2f18f9d18ba2e8c052835903de07b416a804881cf00e43f6404789f600e45658ab1003a1294023808f03ae15441178b610a86016c2f18c5d014a07bc0f684b109c213640328f350b9e0f22047c8d709f5011e27d8ab1159e01341eb83ff082a09645f889150279010e3b88cfd1dad00e600e80fd0386299408080390db22b04565808f092a04740738495057a12bc0ee80710b8a010c02341dd892a00a40218522823b12c426e404389f60af40218f9d17da205c19240e7892a303c15e815b081e37044d08acf058e12c40ee80e7110a166c1a280bf9eba04f2047c1c300721b6456080fd092a2b2c6078101003a299429c85510a92294c2b4808f081e2b3c3c58dc1058e3bac2cd85a70bee1914248408f892a303c2a48a53057a010c38d852317da0a1c141831e808715a415e8e331342205c1388399023a26b201cc01d0386299407e8039011e010c2a88aca811f186c1528aca8087070c02189a101fa00e42de8101003a299415e808f04e624f40c1805b088a07b45958e32811f070c07e8039020200745328acb146a16f415e893d09d6275462e8ac10c4a0d640f4808f14a5010e07e80390b7a040400e81c314ca0af41178043146a09cc2a884eb0a8619d456081830c4a294c0f480a9011f366c3e24043807200740e18a65045e03f42de805f1dae13f404f8553030500e60e180bf159e010c07e801d14ca0c0c01c808f09f609cc3c58101048a2b041238bb3089e249c5968d2d07a61cac51a82d906be0e2410b83f509f90b662e282231efa017c1cd4217889e2f4410b814702261e3a122cf9d118d023e0ad814f158228d433083f917e1010e0e1801d14ca010c41684fa8087070c05f8acf04e603f401c8f9f003a29941b083030b8a1e2c021813d1bd2249c5968d2d07a61cac51a83f50e9613f42a487731dae18e464b4043803a070c1328a6480730af407e801d0386299408082730606091405f80430072023c41684fb001200445678265027a174c21484311e69023e07e81c3003a299405f82730606040402182bd048a00e441681c301fa09cc18180bf159e113c00e8a650202010c2e284fb011e0b641cf806b02fd0b6600e8a6509ce3cd2047c569073100e6560856909e6))))) (q (q (q (ReplayFast.packedGroup 6 0x6aa044c7bb0ed61e7c1b4848f0b2a3d1426e846f0a4e30cc04441638f72058c124c35904bd058e0b183d707fe007c12482fb05b22eba124c1630c4218b400f801510a61ccc39d8a35003e14ac2064163881e0e3c1ff804d003e058c436824d15622fc448a84fa82c7103c1c783d707fe013400f8ac115622fc40b184fa847b007c0ac41ab9d0a05620c5c4d91cbe13820acc4b913c5035e719823c802f005c206405780ae0d243fb40378e12183404084791011005e06b8017009a007c53d897715822a341ff83d7071e2fc413183750356116c4f1820706ce214c5d7815905de062c279879f0f761bf4124839d01e222fc251802b006e0b82124c5db08661e5c42b885d10e62cb4427848b07da01e406682eb05ca06040c38185061a2404482863f0f920c7422b860d1011062e00f8853175e0ffc5f8843306ce0dd43cb83d704c60e3c4bb8a7b009a0b245298c350e92140c28a872b0b3603c41ce885710ba21cc596848b07da01e406687c905d60b940c3818b12ba339448086f482b3007c4298baf01ae05641648a53186a1eec28a84048357005c1ff8bf106ea1e5c06b801f15820f5c1318a8d072a15c40d58a35040e0af41f0828d134209241ce885710ba21cc5768305057e086c1c5868f0566310c1cb430581ae007c56082ef095a0c142b8879f082a212410d4249803e005c06b8ac1151a06ac51a838f07ae081c1f089a1057a0ffc5f8837504c625dc53d80f1020612b415f83050bb61e7c31084150f76238c47686fd10e6214466d8093085210dc39e885b04910c1617783d707fe007c16483050eda2a6c27e854f1f590c1617f801f08b2212452982d90daa0ad417d42ef8ed615a42c282c90f750afe00f84ad05fe035c1d682ef057e3b2c1d884310ed60ef422c86d514a506ae1ff8bf106ea0f5c131838f003e25dc53d804d009e0e741e980f50206278c1b380f108661e5c00f897714f6013432285af0252234c47181ab10ea24e43e4872b0e921ed420a82c8835710cc3cb83ed018606ac0d785410cb504a6219879710e62cb424580cd0f920bac17281d2809f10cc3cb885710be21744398aed09160fb406683f105ca061c0c2818b12021a84384830502520f1c02787f683ef10cc4398b2d082e122c06684f705d6074e3e7890681af013448981d30e2e07dc06b44158c42275c45f441386e60e72206c40f09f5035e39980d6802f103c14384fb003e2ac400f878d15820f5c026838f187622f4430810704c6005a1fec609071d0f1e3fc88a3078e3562074c0e9120a07b432743f58b8207f40b9859687d312a42d984c0879f186c5bd43c183fa05cc2ce406d89be1364036855a87771bdc328435f80ca04640bf41a9835218e20e5c1a906bd04ce0d48132812306a4048408b8352022a044c1a90111069e0d481a6827b072c09e43b78c3e04f208cc1190279049e093813c8393072409e4223844604f21cfc3fd02790e3e20a813c821b043409e4115822a04f21c6c62f027907060e0813c832f065c09e419b833604f21c4c38b1035012e3cc804a86fb098c4174379803e175a01ec03d113d0d6e3b28504857f001c15f433188d62382116c5a90b41037e09c80de8297052c11641e18b5a3b6a0b5c1e102d50c9e5b0850c83a7007c39141178ad6045a06cc0d903a50c862b5853e862f136c3ca430384ee1812160c79d05810b7e00f8f9c85b31c4442a42c9803e3912041c08305910b3640a803885930e3c53242c18e2a39e20cac81703290afe088835a85430c8453e4287951a007c545428392ee007c4b942799342007c4cf427394f6007c53b41bb820603d448141b7803e235a0daca7b12ee17dc5d781b703761b840da427193c611d41328271001204ac01b849d08b609cc560804d159e17dc30d8a530e661d2437e8f9f04b61a844748f1484e735cc51a89e3078217040e3427184ca278c6b784a304e20b1c2c88593140209d43f4873f06f109c613284a31ade0e940ed84db0d4a1d243a884bf0e6e155c30d8b7b008a19940cf84ad01de111c2fa42658a9a3afa129c2e1074a00ac6b7424786f610cc4968877105a103478a848b027a185c1f4421396c215441178752832713d40c941cd8d9e0c5a0e1c2a10b7a12542a88f4d181e11bc0c9876f05bd0626308870b0f55060e12d867f05ce0df4539880505820c22073c0a506d6259206bc3bb0e8d01f62b485c10c36165a01cc01d04f1003600e80e714ca01f44d081c309f6035c09e800d15822b2c36c8039156225dc53d845b031218541fc8bf103ae24f42a8882d16c2150c33a805b04b61c1c78a818318ba24cc0e681ed068220a442881790612336c07882e505ce084c2bf403180621372112c73706721b320e1c0d701ce01f44d0800d15822b2c36c803915620074532845b04ba3cd417f8395027a08942a8804d16c2150c33a8acf18ba070c1b0422583ae09a456783751075070e3d4835f087a2f440a481d70695035e073807d13420034565803915620074532845b0446105456780d7146a075c2a88b61044a060c0e4894481af00740738a65081a0f4c27d407d81ce007403e80d709f60fe453240d780fa039c01c8ab1003a29940e180d6831313ec06dc40f159d035e5f8879700fa13ec00680e715822b2c01c8ab1003a29940268acf081a20b42c3813c80fb054c15e80e70649) (ReplayFast.packedGroup 6 0x134290800300aa04ac04180151ce20d94416837f084e1dec04b816a802b0134290800300aa04ac041802d04ee0d5c1bf82dd012e142c355842708da128400a85e3064d05ae28589d0825709fc1bf82668107015401681130006148400f808306ce04ac335874e8257058c1b3804d08c620b41bf827f1e9e01cc19c800905750156016811300061484026801f09fe1bc4377805502d60c3c04182a9197a04ac2c78585103e10fc1c380490ee904ae001801f022605ac0418367061e1c3c0958055064210fc136807282d7148400184ff0e1e044c095802d066a068c1b2804d045e0aa40b585c11979068e2fb804d003e062e5678a8d158213ec78a88e9065505ae1548cbd024606fa095c01f02c6020c095815082c715445a5415196c201bc4dc886512dd0156004802d0226000c1b283670e9e392433580550575020e04189a0825708743358684805b058c19a84ff02a2000c0898521009a007c0b587450cd6155c3338551005a2134231809d025610fc0c5830f0522072c4d9810d197201120c5c2a9064232f2095ce49055601140f58e69061e0aa413e8cbd05c204ac3de8fa282d7007c3a783671099058e0018151009a14841bf82770226007c18982db05560a9c42683fb12ae028c3a78451105a199c2a881eb03420c3c0bc8acf14f625dc10d8a8d17e213ec560815788fa16ac44e415180061484026801f0e361c3c0a8827f109a0d9c4be84630e9e155c04e81cb076e294a0a8c00302a20b6c15382ab05c2136c3a783650cd6155c2a88463008a07ac0f384ad0d8a1d9c130802b00e627440d1846c82a3000c1b3836480e71d3c170855700e504b615e800e8227000c15e801f001d03a6117805b0bc607b41798cbc81cb08bc08d84450aae0882047c521009a20b41548cbd09fe179c2f484070112023c1a58149045e07c41a5408989b6248a001c01f109a007c4f1804d011214841178003074e0f4c27d82cd0552035c2f1866305be32f417983331c31035e1d3822f0a42013406b82df197a1704091805b05e605fc3a285511f46118c0b582f481af013400f8acf07f22fc43c882cd074e08bc4f186fd0bee186c109840715622a343d88927126624b442888b701ae016c3a2855708c60ee40f2816b02a1035e439804d003e2b3c2ed837b12ee29ec2d388330abe2464409857b020a11d423b85f104c210cc1268216800708bc229801f12ee29ec0268acf02a61bf42fb8a3501ae10a408d843d08861e2c2ab8bf101ca0c9c02d8a8d0b4e1704558855f0f623154493892d10e622dc4738d850af62b04010871b05be03341db810701ee000c1f240e581ae111478340d7845e013400f8acf0a4217dc4c9834b06c20dac3a2814901ae178c33182df1cd21e2c56085ed0735035e02d81f10b8207042f48cbc81131bf4026801f0112186c1db80711561023e08d844308ba155c215874e8113007c290804d14a6022465e89a1003e38cc4f1801f07c60aa453240898dde0cd437686f10e1e007c19285f7009a2b3c56084fb13c609e41f183db14ca28d41fc838117e21e442f682ff12461cec2c2858b06a616241d2802912de130a038c01f00872b3c10a8278802f2fc460082788017005c0b1800b1eaa010c00f82c907b9010e005840f07ae0ffc00b84ff00860294211874f008a01c411e82ab0d9a13344b64071856a1cec22182328087103c00f804303d601c40ac8149063d010e04f800b02c6267420783d7002e007c044876f0eca15a4362804308ba117c08d874f02b2132c266841119e239a44d0408981521e7c0b1801719ce010c038808904be17143c28157099205f2044c00b0f3e058c673801f081a022429640438016103c00f804300e20564044c2ff1bbe1b12021c40f003e02a40b1899d071e0f5c026807102b20bfc0448371063e1e141a880f1081a327c1ce885f1176010a044c01f081e0f240ac4071881e005c00f83d1161a0c3a005c01702c61ccc00585490e7e023c00f8a528063004c0cf8cd680171ccc0b1840f071e005c026801f01121c743da87410062062c08981ab01ae002c03880e506221032072c2ff06ee0d4c2cd848f0b9e03a43ba8687079501c62c8812d09ba004c7218071013e193a005c4970016137401388be81af005c018801f009a0e3c20781630e66022438e87b50e82062c08981ab07fe11bc34686c1098e15a445f877501ca04b400480d7072506ae28083ad02ae15a424b812d1c86193c67381e308c5044e01880890e821ed438e87370e66058c1c783d7002e044c2e287850122140449b8569008a339c231418b806202243da871d02c6103c1c783ff002e062c0d585c51c6906ae15e840d003e081c1ea827883170f44399846f0d1a1b24360856911223db43ba80e5025a00241c94031881e005c00f803107a2062c3648891061d062e00b803101121d0438e8163133a103c1eb804d003e062c2ea8e7100de3ef42084031881e007c04487410e3a1cdc0b1899d002e01340d581ff0062097e207801f063d00c604f87851efe00c406741ff803e01341c7840f094e2ac427d8645089506ae02281ab0d92056405c80d68357062c2ea878510620562044c73302c6007c0448a53011f1e7c3dd4089802e0f5c1c781630e66023c61a80890e6e01141e6840f009a007c63d81ab02b213f46df83770baa124c0ff41ab8d92)) (q (ReplayFast.packedGroup 6 0x129406b878b00762ac43838263050609cc6f4860f124e24cc496892f10c2239c76880f1020603d40568287006e01ec06e869f097612f46c5407b965a035c33e867f08aa19143e882f11bb1013e00d8001060e003c1a38acb003a129411080d709f61e2c1b9803b15620d9c3d4808301ae19ec27d878b06e600ec55883670e0e1ea41318de90c1e249c499892d1262062c43188ef10c2239c46d8b5b00de22444508ed10d3e104414a80a901e211d4605812102f6047425381f3026e14e435f8ec9076900ee383810716ee2c0c768400189f60004010c21d04510006010823109f6006c06b8263050609cc00e84a51596013400583ff0cf62fc43cb837500761b640db804f050e16bc32284a900f61fac2b2805b0e0202d400082e7052e1ffc02040b58376107a02dc0d704c6290402d8ea511d9013e06b86d90f2e19ec558826316b6013c64480f1020603d402d87090e0202d434e88e3037223642f040b5896611d42448db30aba06c202dc0f502060dd43cb80d704c6290447188ed10e606e442882170fa2336c1728093086e1e82027c0d70db20dd43cb867b04c6215c42f885d10e606e42f087e515da15745f38d5f0d3a1c2423a8db30b2a03c40da81f9040a09ac21a8160807708c400e84a500420ffc5f88ab1001e0c3c1838433003a1294565834706ce13ec1ba879701ae002c33d804d0036098c141827300760a1c36b804f0826040c02d87090e020efc43b883709523b8446c405b8f2e035c33d804b1d82238c473887307da0efc0d78479043500ee03784110962302a010c231003613ec2b88021045208cc0c7402189f6006c1418273003a1294565804d0016008441d80d70db219ec08382631912053442b885d0906121c0dc85e103a22bb42b183008043035c565804d09f6006c131830706e609a200dc4fb016a087402d84fb03aa02d415e801d094a2ac400d803b0649006e15e832501ae2ecc1e981ff125a239c7e18acb0e0e0a0c139801d094a08f4143845b0806089c23c80d70e0e2ecc49688e7044e088c0a98933108e21444938b2d10e6098c1cf8bf106ea24443238183082e008408580d5038a10a42318341014a0c3405c801b042108f655881fd04462d6c1af817f046b01ac1cd405b89f602d402d821d87c2032c13c405b89f607543c580d70e0e02d415e8283003a129456583d303fe075c192839f17e2016c143845b08fa089c47188ed11ce21844968f1f05d21ec407c81090aea17fc22a85e080b705942a18b610aa2084c0e4817900b6052429a41d5803a12941c78230831f0f8413c412984162ac205ac01d094a08a4438800f031e059405a8ab102e6275418785c103fa078c2ce8d9f02fd02d600e84a5031e059443884fb046a08c43c580d70e0e08a41838373068e0d9c007828304e60c3c231839f08522fc410e89b9050e08f405a88e311da239c4398861125a2ff40668ed105d21ec417580f9021217fc48140b581ae0074252816513720a1c23e8367073e2fc423184290f161c1c1b98263050609cc34f867d0cfe02d407c81090fa22074094892705d21ec42ff87e2825321cc09483ed03aa177a05ac47d016908f606b847d09f6098c33d818b0dae15142ba814c843b0c3c27d80f103923b442a1885f08920a1a0c7c4fb046a08c43c58229060e0dcc00e84a5068e003c06b8bb3061e249c499892d044621cc596886111ce3b440eb8ab1043a0a1c195818f073e2fc20c7c4330916083427b841707da374c175873101aa063c410890c846b00741c784a4824f049c47a423184622b3a056c9990f0a0d540564233803e0f0c1054121800e048448e4221801e0c3a103c137040d08760fe89988437020429d8512842f0c2c0d683ee842b2fbc4504207852a0ed208cc119069907fe51a801f146507c615382c683c7189446641e1878609e201dc17302ca17040fe83c10cee00ec28a84d31b3d07066b287b0837f035c22d828708fa0c6434e41ab867201120d1c36d087a0d2a0a8c1510a85020e2e0808282d70d2c0e5814917a104ae2a889b500061fa2089c8810e9103a63cf8bc0818b03147f340d7846a2b02069c67300061d32055c0ab0dd20ad47bf40c3845e016a043c5390cae021a01bc53b006d02b617e8784814702e41a5409d80061d22047c4330186121413540839326072c04e85570159018e0e58091013a155c32940558aa201341178b610552016c0748f068073034c051402d8c36294a00ac01f109a007c01c8a350a421bb4529861b129e0edc2f1804d005a0dfc3a080551342035c095801480ab0fe45f886fd009a007c567879103c100e6026801f0a421bb452983b70c36253c2f285e30dfa0d940478042805b007c01c401585c239c44118063084e05aa001c01500061484376802d003e294c2f3801f0dda294c3a0804d02560b6c19d82e10856213441e86c30d0e20b41bf82611ad200ac236402d802a1cfc3a086ed0226000c290804d003e0c3c0168993067a015452983b7151a020c3298069062a0b841bf82810121020e27d801f12ee29ec0268acf067a08bc39f809d008a07bc02d85a70b82072c38d8bf115622b0423e889c80ab2244037850f05a100560898003003e00540168163003e0054026852100aa1bf42fb8acf14a62a3427d861b076e2ac4083878b16ee24b445b8918805b28d45698a64802b) (ReplayFast.packedGroup 6 0xf5c05a8acf003a37a44938b2d018a00da071c5670285014e02984c0815b000440a815f14420dcc4c6801d08d611a42338a7f0f1620d44608ad8805f08a4007402d800200b400f881502be032c4208278805b0004016802f159d014648a8bf0805b075c00ec01d005a04a200ec05104520004028881502be0074252801f07c207840d04051815a0074252800100a202b44d082bd010638ca056c01d094a000405680d587ae2b3a056c001059a13ec4bb8a7b01ae007425280ad13c602d40628bf110e203740ab8a8c818b000400e83fb094902d6000801d03421292056c001059a13ec00e84a5045e054c5fc8f3507f62fc40d0810703c2185464483611326217c42e811b088a22ec576855703ba06fa041c01d094a0004416405b87aa2682025c2ff056a1cdc365402d8546016c065822f0b8200045658361009600b4000882d010613ea047c7050159020e1e981fe80ff0d4c0974065810609e202dc00100b60b3427d405b831e00b202ac111028e01fa027c115024d00b601683468097264c08d80e502d100b6114884d000221c413b804b045201542e0822f08c6078c02d827305060c1c1438065009e00b4047406581ae00040d0882d07f62fc41bd805b09f609dc1178463085217040f1878b0cf61b5c254806511c6249c771808f0bee1ec437f8705016a0ea443388f1026e20d40bc82ad04720bda05ac37b053e0a7412888d91a09023e2e0867103de368429a40658952035c36b867b06f61e2c000887311de0d8c5fe83a90d6e159c2b286e7053e0a74150837d1202040c220405b845e0542027c335009d0156000822900a3003c4d0882d19e1013e3998726809721c4114804d159d00e6100822c805f00741eb84a4805321a41da401b845e2d84037811f01c223d46c088ca801b032c03282348003000400d81d88003016c3c580d70e0e00042fb87b111d202d2000c01b06ca012c006808f050e000400f8055156201441a3845b07b607fc1c082ff02a60e841638d730e262cec15a8957052a0a3c01780290d66016406b825b0b3a166c2ae804f11da211c16783410cda00e2027c05b001a09cc141808f050e013c000801b06ca007c02a8ab1009601441a3845b07b607fc0a983a1058e35cc147801907f22fc406b87070f16096c05684031abe29cc3ad895d016a180c22a80f302721fec4988bb2816b035c04782870002006c1b2801f00aa2ac40258051068e016c201875b08b6357c00682730506013c1ed81ff07020bfc0a983a1058e35cc3898b3b056a0a54147801907f22fc4383878b04b602b402c87b101c6249c4228873059e0efc1a08140815b185c23c8fdb0f61014600f8367107a0b1c02880ad0006199c61a40ad803e0b1c3de859b04ca094c08b86b280a31ef42cc81bd04a5012e02d804f0002023c143828306ca00343c580d70cf61b5c025834700b23f0c2f688e311d6180c1fc88ef112e2fc40dc85b309520fa429480df0e5a2402025c04f01ae016c04782870cf6003436b80510002007c141827306ca1e2c38382bd060e0fe45f8837b0866091c02588e7106e3b0412a82ac811f006c1b2801f00aa2ac42de808f127a0a9409581e30c3619a2047c05b00360d9400f80551562000405a83470b7a154400681530f16035c38387a90bda17dc4ea866f043e255c0528535080e0f3c3a682c71a121cac19e8af9047607fa02ac00d02a6007c02d80d70e0e1ea4021804f811e0d92006c01b06ca007c00089a1045e02b40068ab10b82048c179817f03c6013c49f8773074a0314014899300ea07ac0c8404f80aa150a006c01b000202b4154801f00b60d1c00680d704b60fe45f8828304e61e2c38386151e2a17b46318927126624b4439885111ce336c6af86a108ea11f40278a8d03fe2d843ab813e815b000400d822f003e035455885c1024602b40bf40d58036037414380010552016c3c580d70e0e11f430a85ab01a903762a18003087103562af81c0816b006c02685510872000c2de840713aa19bc10f8534802b0fe41b38551127a058c21c83d108c6005439b86b50ce502b609187bd034902a63cb87c280431c7c1bd848b09ee190c20b8a688037016c00d8021068a09e2047c2a90001020e1ed81fe81030a0c1398bf106f607da02dc01d094a000401dc40f04610086176801d094a000406b801f0036008411887070f16183c3d78927125a24c414988e711b600ec18381ff04b600346c685ed0d421d640eb8ab1029e0a1c32284b4809f023c06b403b80360084118860f0f161ebc4938b2d003a129400083f9006f3a6c5f84021803a129420780008037000400e82a90949000627d802109f600dc15e8325003a129456584fb0036000401b804f00761ea479a82ff02d610f40e5404f80762b2c06b870704c600742528de90c1e24b447383e107a626840ff81d7009e0dc43ad8c6309fa1a7c22d806b0aaa11d45ad84e2809f00ec06b8de91266218449688e710a2249c307878b0e0e098c14182731da2040c07a8b2d01ae19146968f19009e0b2c5398d5f03a5013e5968309061a1b9c04081ad1f9a1594415403b857a2b2c3c580d70e0e0a0c139801d094a17b402d85f70c1e18545f88ab107c20f4c4d081ff0a8608bc2e081a2806f003c187804f01ae13ec00d80010f160c1c1b9803b156200742528acb068e0d9c3d48083003a))) (q (q (ReplayFast.packedGroup 6 0xd9c042897d012a0c440318993035a017c228810d005e00c202dc4fb01022b2c06e80eb146a016c031839e81bb2b2c0408a3501ba016a015c04103160e1418d40158082062c08b8013002a0d9c0a1802b02d503ae009818b0241018e1b38085132606b4031405388fe014a040c08101a32b3c05ec0130fd9021e020818280bf0d9c0d689ab0271004e04380cb002500be07680eb027a05d405e808c80272134005801280433b5c30c4013909a00bc0438a7b159e00841ca801301a21704117805f07362b2c088c09f03210346565878b010e001417f818b022212b436280d10e561bf46fb8d2c8223021c01b85c503ee1d5c2b483990735004e017808700262b2a068c1830faa05ea017ca7b005d021e2008a7b0102021c01080c1934202261d383e1060d021e53d802f01032134005c00b159500be1518acf15961e2c0448021072a062c0c98a3506e600bc0a28f35049a278c0c3819506ce070408a80d1022215ac0608de9124e24cc4988b2d10c2236c1ce810301020e4404381a90bce17a427f84ad0ba634b4214872b07ee109436640878c1e1e2c0b0859b0b4e03543228e4f010e1962060c18b0446030419f81dd03aa067c06240c18c8a088c0e0856b02220d9c0ca81870316047451a81930b36035403d81d514a60b4c39981750e96258c2ac80c1027901ee1118111073e066c5f8813d08661c7c046894107062c144358206805f062c2e0822f038606dc017807b043a12b44058765027e0a2c12081d50d9a186c100873f0ced08762e083670382264c08889b7039501ee0c5807b07ea1d94268402f830e00ba0dbc1c30b82062c0c181b70006058433b86710aae1cfc32684ad008a0ac43664145872a0f4c0a289e2833f0b4c3bf414586ce061c0c5811d032606dc08b82db05c226cc15380690f0a11b4046804502220514490819f02f216340e5813c81130c44010c40105460084567402d85fe062c41c4021804213ec1548381005a048c0d184fd1ae60fe404f80f306a6022410f87a7034e087421f421f834617cc26a821d828e1c92016c02d15950006285800081130224000421b933a000210bc4270001064e0c980008387070c000421187660002100c4cf000107de122800083e70b040004047808e00020f8c3f30001078e19b8000812b02540004195832a000200ec01d066102160428000824b0494000415582aa0002098c1310001078613d800083bf205c00041dd85be00020edc285000107562fd800083a70c5c00041c19f3600020dfc1df000106f6489800083770b7400041b7926a00020dac7c1000106c64b88000835f10bc0004097812e00020d6c77b00010696607800083471774000418f97da00020c5c4db0001008e00e8022830f13a400041838f2600020bfc635000105ee372800082d70f6400041698606000205dc0bb000104ee09d800082cf0b5c0004161846e0002058c0b10001056e0ed800082af280400041519a6a00020a7cf4d0001053662480008287274400041418bf2000209fcc0d000104e63f38000825f3d3c000412b8d520002093cc450001048626b8000823f3c3c000411d983a000208bc6ab00010456137800082170a2400040f384ea0002072c4990001035e24d800081ab1a9400040c58d4e000205ac6ad000102b6357800081331a8c000408f8d160002041c689000101f638d800080f31c5c000404184fe000201bc495000100b600084db03260aa41c0809905fe26841a283ab008212b46b988110d8a076c52987370c3613946df85571379004e00082ff09b6064c394871b0d4e12b43ef86e50b9e2044088814716ae0f9c0094021959e0a8c00084fb005a268409180830042109c03e8275006d008600084fb005a0b344d0815b0f1625dc51a83f9151a2fc41bd84330552183c03c87b30e161c0c01088d30b5e19145f18ff3128221ec135402190e62cb401040798c1e2fc4219837b12ee1e2c493892f10e62cb403c848b07da13dc20b871f1ba60bac0c3889b19da0204385847b1011020e000812309b6307413f8097103e0f7a03dc001032a136c60e83f50eca0d4c25682a70fad012e0b38000805b221c016404180020b1c13a83ab09b62b2c49a87930d56186c2b4859104e21d143f44037959600042fd82df04920ada017c00103861c6c1b084cf0e9100b6000815309b613ec4f18c1d04fe35bc39c83a503e2379200ec6930003000415183d7003a29ec065898d000220540af808301590076016812900f6000415180d50096035c00082a3006e20b427d802f04ba02d400e878b0c1e37a43008927125a24c414988ef11ce236c5208705011e2a342408645008212d2047c03700960004151882d09f600bc1f089a1003a02d46f4893310c2035c12e860f0f16180423a89270cf60fec5f88c890bc203c42ae8db28097012c03dc0cb018a09e2025c0010546035400082a3006e20b427d80b501ae00bc12e80c513420fec5f88375003a37a44998861073a03d4081892d11ce249c596879712ee2b2c0258a8d08b6023c03d86990bc21bfc32285651f99012e06b8001054620b427d802f04ba02d41fd8bf106ea00746f4893310c20e740788927165a1e5c17f802d16b6003470f817f071223d43c284971b22012a062c03700020a8c41684fb01070f84017403783fe020c27d803707a608a201bc2a30002) (ReplayFast.packedGroup 6 0x22c0e6401d809a018a009c00b0026003454685b509f629ec4bb802107ae0e3c1fe83ff020e2fc41ba8797002a0074002800f039e0964644885710be21cc47781d1037222ec41985830afa11dc23f8759065e1f44348805707d6061419187a080433f7c009cab10016008400983a7001a0094002897714f613ec54683070b5e073c25486451596086c1c783ff07ae2ebc5f8825906ea127c011872b069e218443d8029111e3c9c0158c8906ea040c07a80930f9e10dc3fc402b80160a5c341823e8053002c14988ef0a6e1d642944023801606f422c821b00f2001400681f3041e02e4052874d0ab2031c050822b0efe0bec12181408043002c0108013074e0034229802502a613ec014897714f62b3c54683070f16073c2d784a90c8a04d40cc872f0e5a00ac413887d00462fc41cf85d31c9e07e421d402380161e2c322802b09520664011402b8e16182c29d8dee8047002c1ba81350e5a1cbc32284a9104e1f34406888b0056215c44780231e4e130445182c31b9a191a015c00b0c8a12a44398293165a083429b80e3084100a6005800d12ee29ec5678a8d0f16073c2d784a90c8a04d4397872d0342183c7278491033208140fc8208804b0c7c010c12d0027004c27d801d8a5a002c006809b00f2086c1b387510a2e1492009c1591562004c51a800d151a2b3c0058de9124e0a4c2d784a90ba60ebc210401380160c3c27d800d013600fc1b38acf151a28d41cf81a117e2004c00e85f7071a0cfc5d6852503ba249c3a58b2d1125007600581c10ad628d41b381ad044607f4006859b0092035c06a80990c8a1494017874b0eea01ec37b8a52802728d453d82db052a10cc009878b0b5e2f8c0148941127221ec57e8cc10bfa300a009cdd317ae3882006c00d0f52004c00f816d0026057c0098b6b0037007c080899e8027003400d800d081e2b2c00e800f09f60034009838f07ae0ffc558825900a1007627d801d0a5a026c005800d00f201bc1b381131121007600e801b0019007600e840f0019007600e8021134213ec01c8ab080430e3c006401d9596004e01b800d037a01e422c80c501d2004a006c02112c22b3c010801d004a002c56584b100422d8400685430aa2329406185e319790076005802b002a2ac44d08021001a095c2a880310086093c37e88b31186059c3a3829306b202941c38957085613d427f804b197a0de400e81ed03de0b5451a4031801606c40978163005b0cec215402b804200960e18aca80430084065800d0056268c0128b27156500960128020805700340108025068a075c4cb402586de04ec2e18037003e01b445a8ca518e50086567800b0962008400687ed0b8a077c3078cc10c8a174c498842911b62b2c0c7814f0a721d1471b865e80432b3c162800d801a032c00689610462002c00684b10042007c01b85c30276054403681bf00ce13cc27a838d00fd0086105815d04f10036006802116c205945658543042615440618c5d014a07b40e4817880430aa400a401d8aa233a4339400d801a2b3c0eb8ab1159600dc2e281fd029a069448f8e2303b500360068697159d00564d084fb01120c3a006cab105520032009c76300250036006831e80271da43b8808303e9003601b800d034a2b2a006c1bf009e02fc01b81af0b3615ac0e0400b8802002c006840f1099003642680d1001a2b2c00a82ff0016068c01083810736062c2ab8025000600c40ee400d9596002c00a882d05520034068800f057a0bfc009810b02b601dc01682b512ae36fc2ab836b019e0214048401380160054009818b1ae6050c01a8116801b213400a800b05522b3c015800b03a6005415480d100262ac417f818b1596154408f81b50742294c03888f51ad2179c37e864080172134005884d159e13ec0068a8d00262ac402e84fb001a034402d801d1596005408d822f05fe062c1b585570ea2000c0ee89bd095a17bc1bb86c702320ef40ce813c803b034427d800d00b600542568acb003a264a006c84d00be2b3c05e8015001a2d84117817d02920384019876d09fa028403580e508da1cec08883ba80672d8400a800d045e038417c80130316020409980e50066045a040c015001a0be41178b6105fe004c1af81191dae0e6c39d8419014204446b5406b96c23dfc0f4804480bf13ec02dc0c1002900c627289bc80571e2c1c084fd0456027c0d182ff00d602ac01586150f5e249c596838908e2075c5b0402b872a004c407401d85fe062c36386c506760dac3a08dbf02f500560408015003701345654015909a00c400a801b00560074040822f0026062c56581dd030602ec0ab810b02b602147f280e6803b13cc0098ab1159e213401882a90c2a00ac5468a3507f22fc421982cd0f1625dc0c580bb0dfa1ec4493892d10e622dc2af85ab019a122c419891910260bac082801c80572134018801b010207c4565401b946a00540e389e2802b00c44268081031601040438117002a1474416840b0dda1bcc015805b1342006c7f284ad16721b1202dc031109a0aa40098ab1159e1e2c07e8086806313ec296884d006202045658367010a294c0ee80b2806313ec040884d159603741b380850026062c0188003017500c651a884d00b613ec0408acb01ba0d9c01887650ec212b41ea89a11326089420d84508063213402d84ff09f6020456580dd01d6)) (q (ReplayFast.packedGroup 5 0x3444c80150c1e0e043c58a8d12ee29ec1fc85af17e21914254813503ae003c248849f0e5a04a4469853b0a82048c5858d7303f2056c451869b028e052c5ab85db034d004e0098d1f000d004e03080088023049c0484007800e00ec00440078016001c15e80110012003400980cb045e0a1c0ff83f915960a6c5f8801702160e8c0ad80e71326330c0f280750b4e17040ba8129026e12a431e8d771cf5005e0ff80110026005400480cb15960a0c00682870f16085c094841d0012032c1fc8bf1074a1dc46b785ab0016157c00c86150f16005c23a8477016a1bf40bf87b118aa176c49380f70be202a200bc55f1ee50056154800880270194003c015002200240068871068e0104025812f06ce05ac0098073000e009c10881e2802700b40054011802600440ff800907f22fc4005829b0c8a373474d4011802200560058009068e025c020800d10e206ec0008117028611b40918131070a0492008c871068e07fc00483f9025e0a5400b40098022032c0044013801a0a1a008c0090036057a007c00b0952191414988ef165a28f42d28f5117c500260058015003a0014009822f09f60034565804d001e00840e5843d1326028c1a5835906d60ae40a4836d002200242e0813304050086005804d045e01f41b089930886111408d85570222029c2e0842b09ea13fc65e832c801f002c0068a8d159612a40268acf0f16003c44c83a702a629ec4bb802303420e7c558825917e216ac1ba80211912215c42f8873052623bc0dc8897081218f402980d907da10a43df8dfd0145008600583750b56157c0d0825909521e2c1d3822f02a603c408480f90042210c44788b3124e00a42148443023611740578557004a14dc24f87eb11922304341887b0f9e1f6c1f687f9031a17c40fd861108ee05ba012c00b0b56157c254878b0c7e192c32480250ce6034c2fb842b0af61ec437084771156228c197887906860a641944029845e264c051834b06820a540a48fb9059d0096005878b0e5e1cb466081890af202dc4514021801616ac25482930372102431e864b0079007600984fb002a009451a8acb0042007429540258016008c117800d1596008479a89e306ce264c0d68085042a1284034808d004a04640e48171022a19c416d81ef035500960058367132608540348085073e08bc01281c1005204f400183b7013a30d452987350cce11440f581788053079c0cd804503ba0cf45a94025815a0b6c00181dd067204f40cb845080432b2c010852c804717040fe8173079e02c4117800d159619c433b85350aae07bc0f68b0d02ed0086005836100fa05a40d0800503c203ec042855705b6) (q (ReplayFast.packedGroup 4 0x460078009000e048c10b85c100aa055407986b28007003c001801f03b1000e00989a1159616cc0058013000e0e9c18386db14f625dc4d08009105a00543d483f917e212a406f80031562010c07f8615049e2efc3858703116622e432487e30372225402987d08007001c004800302160862001c00b0952002400383a7060e268402c86db057a003403b8019052a004444783e908ea007400380091ae6000c2b5815a8023002c004800707f22fc41c0887305260d6c00183a3058e023c12582e30022005c1e281371b9e16942d187bf0eba2ff2008c009002220b2001c00f0012001c4168d7302b6259c052801b0006189430d809114a6005c06484628037001c0048d73001e165c2cd866d01aa1d4200cc00b000e0e9c18382bd001a01dc00489a100b21b6c00c8843111e0fa423a801b003b0e8c163808f022d006e0078009000e20b46b98155049a03cc16783530682166c31285770122005a00cc00b09520024007800707f22fc41d383070db621cc14988ef06ba1aec35e81370cf21d6c3ac859f0c7e1efc0e28bfd03020b8c392804702b623d41578d7312ae00640018593016900660078009000e0e040928670802f003c003811b08ba117c0d94013801a2a32007c0130196003c06d8008801f004c065800b0012001c0098005068e) (ReplayFast.packedGroup 2 0x1518009081e00040038d1f159d000600781d90f16000c00880070012032c00680150346253c30a8a8d0abe16ac00280f1021e0e8c62a80010dfa04aa002c00b001e00241fc822f002a001c00281a301960e040068d7302b61a6c0a380e70eca052c1d880ef0cda069c2f785e90ce5)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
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
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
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
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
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
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3390,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z771,Z4018,Z771,Z771⟩,(R u94 Z1531 94),Z2336⟩,⟨⟨Z267,Z3614,Z267,Z267⟩,⟨Z906,Z4100,Z906,Z906⟩,Z1728,(R u57 Z2499 57)⟩,⟨⟨Z456,Z3809,Z456,Z456⟩,(R Z1074 u69 69),(R u101 (R Z1904 u69 69) 101),Z2760⟩,⟨⟨Z599,Z3940,Z599,Z599⟩,(R u121 Z1265 121),(R Z2142 u58 58),(R (R (R (R Z3100 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3447,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z795,Z4036,Z795,Z795⟩,(R u94 Z1548 94),Z2361⟩,⟨⟨(R u71 Z321 71),Z3668,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z938,(R Z4126 u60 60),Z938,Z938⟩,Z1760,(R Z2567 u58 58)⟩,⟨⟨Z481,Z3861,Z481,Z481⟩,(R u7 Z1145 7),(R u101 Z1939 101),Z2795⟩,⟨⟨Z641,(R Z3957 u60 60),Z641,Z641⟩,(R u94 Z1320 94),(R (R u43 Z2193 43) u59 59),(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3505,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z840 65),Z4055,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1582,(R u43 Z2383 43)⟩,⟨⟨(R u71 Z364 71),Z3718,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z977,(R Z4155 u60 60),Z977,Z977⟩,Z1842,Z2632⟩,⟨⟨(R u43 Z512 43),Z3886,(R u43 Z512 43),(R u43 Z512 43)⟩,Z1182,Z2029,Z2889⟩,⟨⟨(R u94 Z688 94),(R Z3977 u60 60),(R u94 Z688 94),(R u94 Z688 94)⟩,Z1386,Z2262,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩⟩,⟨⟨⟨Z179,Z3570,Z179,Z179⟩,⟨Z881,Z4074,Z881,Z881⟩,(R u94 Z1646 94),(R Z2460 u64 64)⟩,⟨⟨(R u65 Z415 65),Z3774,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R Z1022 u92 92) u116 116),(R Z1869 u116 116),Z2700⟩,⟨⟨Z568,Z3916,Z568,Z568⟩,Z1223,(R u57 Z2070 57),(R u121 Z2935 121)⟩,⟨⟨(R u71 Z739 71),(R Z3995 u56 56),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u28 Z1408 28),Z2299,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3410,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z775,Z4022,Z775,Z775⟩,(R u94 Z1536 94),Z2342⟩,⟨⟨(R Z294 u69 69),Z3620,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z910,Z4109,Z910,Z910⟩,Z1734,(R u121 Z2519 121)⟩,⟨⟨Z460,Z3821,Z460,Z460⟩,(R Z1098 u30 30),(R u37 Z1908 37),Z2772⟩,⟨⟨Z606,Z3944,Z606,Z606⟩,(R u121 Z1274 121),Z2148,Z3105⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3458,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z800,Z4040,Z800,Z800⟩,Z1553,Z2368⟩,⟨⟨(R u71 Z330 71),Z3677,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z948,Z4133,Z948,Z948⟩,(R u43 Z1773 43),(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z485,Z3874,Z485,Z485⟩,Z1151,(R u37 (R u7 Z1962 7) 37),Z2804⟩,⟨⟨Z652,Z3963,Z652,Z652⟩,(R u28 Z1343 28),(R u43 Z2224 43),Z3158⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3519,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z851 65),Z4060,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1591,(R u63 (R u43 Z2394 43) 63)⟩,⟨⟨(R u71 Z368 71),Z3724,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u28 Z985 28),Z4160,(R u28 Z985 28),(R u28 Z985 28)⟩,Z1848,Z2639⟩,⟨⟨Z525,Z3899,Z525,Z525⟩,Z1194,Z2049,(R (R Z2907 u116 116) u128 128)⟩,⟨⟨(R u94 Z697 94),Z3982,(R u94 Z697 94),(R u94 Z697 94)⟩,(R Z1390 u92 92),Z2266,(R u63 (R Z3237 u59 59) 63)⟩⟩,⟨⟨⟨Z184,Z3578,Z184,Z184⟩,⟨Z887,Z4080,Z887,Z887⟩,(R u37 (R u1 Z1677 1) 37),Z2474⟩,⟨⟨(R u65 Z424 65),Z3780,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1030,(R u37 Z1879 37),(R u37 Z2719 37)⟩,⟨⟨Z577,Z3925,Z577,Z577⟩,Z1227,(R u121 Z2096 121),(R u121 Z2939 121)⟩,⟨⟨(R u71 Z746 71),Z4001,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1447,(R u101 Z2311 101),Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3427,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z780,Z4027,Z780,Z780⟩,(R u94 Z1540 94),Z2346⟩,⟨⟨(R Z298 u69 69),Z3653,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z915,Z4114,Z915,Z915⟩,Z1750,(R u121 Z2532 121)⟩,⟨⟨Z470,Z3830,Z470,Z470⟩,(R u94 Z1119 94),(R u37 Z1913 37),Z2781⟩,⟨⟨(R Z625 u5 5),Z3948,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u121 Z1280 121),Z2158,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3477,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z804,Z4045,Z804,Z804⟩,(R u63 Z1563 63),Z2374⟩,⟨⟨(R u7 Z335 7),Z3696,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z956,(R Z4137 u60 60),Z956,Z956⟩,(R Z1817 u107 107),Z2594⟩,⟨⟨Z489,Z3878,Z489,Z489⟩,(R u71 Z1165 71),(R u101 (R u71 Z1988 71) 101),(R Z2829 u56 56)⟩,⟨⟨Z661,Z3968,Z661,Z661⟩,(R u28 Z1349 28),(R u43 Z2230 43),(R (R Z3183 u30 30) u58 58)⟩⟩,⟨⟨⟨Z156,Z3534,Z156,Z156⟩,⟨Z868,Z4065,Z868,Z868⟩,(R Z1605 u127 127),(R (R Z2434 u107 107) u127 127)⟩,⟨⟨Z387,Z3756,Z387,Z387⟩,Z997,Z1855,(R Z2644 u116 116)⟩,⟨⟨(R Z545 u107 107),Z3904,(R Z545 u107 107),(R Z545 u107 107)⟩,Z1209,Z2054,(R (R Z2911 u116 116) u128 128)⟩,⟨⟨(R u7 Z714 7),Z3986,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u28 Z1395 28),(R Z2270 u107 107),Z3321⟩⟩,⟨⟨⟨Z188,Z3586,Z188,Z188⟩,⟨Z895,Z4090,Z895,Z895⟩,(R u101 (R u65 Z1703 65) 101),(R Z2484 u128 128)⟩,⟨⟨Z440,Z3786,Z440,Z440⟩,(R Z1049 u5 5),(R u101 Z1890 101),(R u101 Z2734 101)⟩,⟨⟨Z587,Z3930,Z587,Z587⟩,Z1235,Z2117,(R u121 Z2943 121)⟩,⟨⟨Z754,Z4008,Z754,Z754⟩,Z1473,(R u101 Z2320 101),Z3357⟩⟩⟩,⟨⟨⟨⟨Z35,Z3439,Z35,Z35⟩,⟨Z788,(R Z4031 u60 60),Z788,Z788⟩,(R u94 Z1544 94),Z2353⟩,⟨⟨(R u7 Z316 7),Z3661,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z924,Z4120,Z924,Z924⟩,Z1754,(R Z2563 u58 58)⟩,⟨⟨Z477,Z3839,Z477,Z477⟩,Z1129,(R u101 Z1934 101),Z2791⟩,⟨⟨Z631,Z3953,Z631,Z631⟩,(R u28 Z1291 28),(R Z2167 u122 122),(R u57 Z3123 57)⟩⟩,⟨⟨⟨Z87,Z3488,Z87,Z87⟩,⟨Z811,Z4050,Z811,Z811⟩,(R u63 Z1572 63),Z2379⟩,⟨⟨(R u7 Z343 7),Z3712,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z966,(R Z4149 u56 56),Z966,Z966⟩,Z1822,(R Z2616 u59 59)⟩,⟨⟨(R u43 Z497 43),Z3882,(R u43 Z497 43),(R u43 Z497 43)⟩,(R u71 Z1172 71),Z2011,Z2845⟩,⟨⟨(R Z676 u30 30),Z3973,(R Z676 u30 30),(R Z676 u30 30)⟩,Z1379,Z2238,(R u94 Z3204 94)⟩⟩,⟨⟨⟨Z161,Z3564,Z161,Z161⟩,⟨Z875,Z4069,Z875,Z875⟩,(R u28 Z1623 28),(R Z2456 u64 64)⟩,⟨⟨(R u1 Z398 1),Z3761,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1017 u92 92),(R Z1865 u116 116),Z2651⟩,⟨⟨(R u28 Z552 28),Z3908,(R u28 Z552 28),(R u28 Z552 28)⟩,Z1217,Z2059,(R u57 Z2926 57)⟩,⟨⟨(R u7 Z723 7),Z3990,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u28 Z1400 28),(R Z2274 u107 107),Z3325⟩⟩,⟨⟨⟨Z261,Z3594,Z261,Z261⟩,⟨Z902,(R Z4096 u56 56),Z902,Z902⟩,Z1724,Z2488⟩,⟨⟨Z450,Z3792,Z450,Z450⟩,Z1067,(R u101 Z1896 101),(R u101 Z2742 101)⟩,⟨⟨(R Z595 u92 92),(R Z3934 u60 60),(R Z595 u92 92),(R Z595 u92 92)⟩,(R u57 Z1245 57),Z2135,(R u121 Z3029 121)⟩,⟨⟨Z762,(R Z4013 u56 56),Z762,Z762⟩,(R u94 Z1527 94),Z2330,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3394,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z772,Z4019,Z772,Z772⟩,(R u94 Z1532 94),Z2339⟩,⟨⟨(R Z269 u5 5),Z3615,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z907,Z4103,Z907,Z907⟩,Z1729,(R u57 Z2503 57)⟩,⟨⟨Z457,Z3816,Z457,Z457⟩,Z1076,Z1905,Z2762⟩,⟨⟨Z600,Z3941,Z600,Z600⟩,(R u121 Z1268 121),(R Z2143 u58 58),(R (R (R Z3101 u92 92) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3449,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z796,Z4037,Z796,Z796⟩,(R u94 Z1550 94),Z2362⟩,⟨⟨(R u71 Z322 71),Z3670,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z940,(R Z4127 u60 60),Z940,Z940⟩,Z1761,Z2577⟩,⟨⟨Z482,Z3866,Z482,Z482⟩,(R u7 Z1146 7),(R u101 Z1940 101),Z2796⟩,⟨⟨(R Z646 u69 69),Z3958,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u94 Z1331 94),(R (R u43 Z2194 43) u59 59),(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3508,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z843 65),Z4056,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1584,(R u63 Z2385 63)⟩,⟨⟨(R u71 Z365 71),Z3719,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u28 Z978 28),Z4156,(R u28 Z978 28),(R u28 Z978 28)⟩,Z1843,Z2633⟩,⟨⟨Z514,Z3895,Z514,Z514⟩,Z1183,(R Z2034 u56 56),Z2895⟩,⟨⟨(R u94 Z694 94),Z3978,(R u94 Z694 94),(R u94 Z694 94)⟩,Z1387,Z2263,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩⟩,⟨⟨⟨Z181,Z3572,Z181,Z181⟩,⟨Z882,(R Z4075 u56 56),Z882,Z882⟩,(R (R Z1657 u92 92) u128 128),Z2462⟩,⟨⟨(R u65 Z418 65),Z3775,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1023,(R Z1870 u116 116),(R u37 Z2703 37)⟩,⟨⟨Z573,Z3920,Z573,Z573⟩,Z1224,(R u57 Z2074 57),(R u121 Z2936 121)⟩,⟨⟨(R u71 Z740 71),(R Z3996 u60 60),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u28 Z1411 28),(R u101 Z2304 101),Z3334⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3412,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z777,Z4023,Z777,Z777⟩,(R u94 Z1537 94),Z2343⟩,⟨⟨(R Z295 u69 69),Z3632,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z911,(R Z4110 u56 56),Z911,Z911⟩,Z1735,(R u121 Z2523 121)⟩,⟨⟨Z462,Z3823,Z462,Z462⟩,(R Z1101 u30 30),(R u37 Z1909 37),Z2773⟩,⟨⟨Z609,Z3945,Z609,Z609⟩,(R u121 Z1276 121),Z2150,(R u63 (R u57 Z3106 57) 63)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3467,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z801,Z4041,Z801,Z801⟩,(R u63 Z1557 63),Z2369⟩,⟨⟨(R u71 Z332 71),Z3689,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z950,Z4134,Z950,Z950⟩,Z1788,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z486,Z3875,Z486,Z486⟩,(R u71 Z1158 71),(R u37 (R u7 Z1971 7) 37),Z2806⟩,⟨⟨Z653,Z3964,Z653,Z653⟩,(R u28 Z1344 28),(R u43 Z2225 43),(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨Z141,Z3524,Z141,Z141⟩,⟨Z859,(R Z4061 u56 56),Z859,Z859⟩,(R Z1601 u127 127),(R u63 (R u43 Z2401 43) 63)⟩,⟨⟨(R u71 Z369 71),Z3733,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u28 Z988 28),(R (R Z4162 u56 56) u60 60),(R u28 Z988 28),(R u28 Z988 28)⟩,Z1849,(R Z2641 u116 116)⟩,⟨⟨Z531,Z3900,Z531,Z531⟩,Z1196,Z2050,(R Z2908 u116 116)⟩,⟨⟨Z700,Z3983,Z700,Z700⟩,(R Z1391 u92 92),Z2267,Z3317⟩⟩,⟨⟨⟨Z185,Z3579,Z185,Z185⟩,⟨Z891,Z4085,Z891,Z891⟩,(R u37 (R u1 Z1678 1) 37),Z2476⟩,⟨⟨(R u65 Z427 65),Z3782,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1032,(R u37 Z1880 37),Z2722⟩,⟨⟨Z579,Z3926,Z579,Z579⟩,Z1228,(R u121 Z2100 121),(R u121 Z2940 121)⟩,⟨⟨(R u71 Z748 71),Z4002,(R u71 Z748 71),(R u71 Z748 71)⟩,(R Z1469 u30 30),(R u101 Z2313 101),Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3430,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z783,Z4028,Z783,Z783⟩,(R u94 Z1541 94),Z2347⟩,⟨⟨(R u7 Z306 7),Z3654,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z916,Z4115,Z916,Z916⟩,Z1751,Z2541⟩,⟨⟨Z472,Z3833,Z472,Z472⟩,(R u94 Z1120 94),Z1931,Z2783⟩,⟨⟨Z626,Z3949,Z626,Z626⟩,Z1282,Z2161,(R u63 (R u57 Z3116 57) 63)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3479,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z805,(R Z4046 u56 56),Z805,Z805⟩,(R u63 Z1566 63),Z2375⟩,⟨⟨(R u7 Z336 7),Z3707,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z958,Z4138,Z958,Z958⟩,Z1818,Z2595⟩,⟨⟨Z491,Z3879,Z491,Z491⟩,(R u71 Z1167 71),(R u101 (R u71 Z1997 71) 101),Z2833⟩,⟨⟨Z665,Z3969,Z665,Z665⟩,Z1355,(R u43 Z2232 43),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩⟩,⟨⟨⟨Z157,Z3540,Z157,Z157⟩,⟨Z869,Z4066,Z869,Z869⟩,Z1606,Z2435⟩,⟨⟨(R u1 Z389 1),Z3758,(R u1 Z389 1),(R u1 Z389 1)⟩,Z999,Z1857,(R Z2645 u116 116)⟩,⟨⟨Z546,Z3905,Z546,Z546⟩,Z1212,Z2055,(R u57 Z2923 57)⟩,⟨⟨(R u7 Z716 7),Z3987,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u28 Z1396 28),(R Z2271 u107 107),Z3322⟩⟩,⟨⟨⟨Z189,Z3589,Z189,Z189⟩,⟨Z897,Z4091,Z897,Z897⟩,(R u101 (R u65 Z1704 65) 101),(R Z2485 u128 128)⟩,⟨⟨Z441,Z3787,Z441,Z441⟩,Z1050,(R u101 Z1891 101),(R u101 Z2736 101)⟩,⟨⟨Z590,(R Z3931 u56 56),Z590,Z590⟩,(R u57 Z1239 57),Z2119,(R u121 Z2944 121)⟩,⟨⟨Z758,Z4010,Z758,Z758⟩,(R u94 Z1475 94),(R u101 Z2322 101),Z3359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3443,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z790,Z4032,Z790,Z790⟩,(R u94 Z1545 94),Z2356⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3663,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z926,Z4121,Z926,Z926⟩,Z1755,Z2564⟩,⟨⟨Z478,Z3840,Z478,Z478⟩,(R u7 Z1135 7),(R u101 Z1936 101),Z2792⟩,⟨⟨Z632,Z3954,Z632,Z632⟩,(R u28 Z1302 28),(R Z2168 u122 122),(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3500,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z823 1),Z4051,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1574,Z2380⟩,⟨⟨Z360,Z3713,Z360,Z360⟩,⟨Z969,(R Z4150 u60 60),Z969,Z969⟩,Z1830,(R Z2618 u59 59)⟩,⟨⟨(R u43 Z500 43),Z3883,(R u43 Z500 43),(R u43 Z500 43)⟩,(R u71 Z1174 71),Z2022,(R Z2856 u127 127)⟩,⟨⟨(R Z678 u30 30),Z3974,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1381,Z2241,(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨⟨Z162,Z3566,Z162,Z162⟩,⟨Z877,Z4070,Z877,Z877⟩,(R (R Z1630 u30 30) u64 64),Z2457⟩,⟨⟨(R u1 Z401 1),Z3762,(R u1 Z401 1),(R u1 Z401 1)⟩,(R (R Z1018 u92 92) u116 116),Z1866,Z2657⟩,⟨⟨(R u28 Z554 28),Z3909,(R u28 Z554 28),(R u28 Z554 28)⟩,Z1219,Z2061,(R u57 Z2927 57)⟩,⟨⟨Z728,Z3992,Z728,Z728⟩,(R u28 Z1402 28),Z2276,Z3327⟩⟩,⟨⟨⟨Z262,Z3596,Z262,Z262⟩,⟨Z903,(R Z4097 u60 60),Z903,Z903⟩,Z1725,(R u57 Z2490 57)⟩,⟨⟨Z451,Z3793,Z451,Z451⟩,(R Z1070 u69 69),(R u101 Z1898 101),Z2748⟩,⟨⟨(R Z596 u92 92),Z3935,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u57 Z1248 57),(R Z2138 u58 58),(R u121 Z3040 121)⟩,⟨⟨Z764,(R Z4014 u60 60),Z764,Z764⟩,(R u94 Z1528 94),Z2332,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3397,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z773,Z4020,Z773,Z773⟩,(R u94 Z1533 94),Z2340⟩,⟨⟨Z284,Z3618,Z284,Z284⟩,⟨Z908,Z4105,Z908,Z908⟩,Z1731,Z2511⟩,⟨⟨Z458,Z3818,Z458,Z458⟩,Z1080,(R u37 Z1906 37),Z2770⟩,⟨⟨Z602,Z3942,Z602,Z602⟩,(R u121 Z1270 121),Z2144,(R (R (R Z3102 u92 92) u116 116) u122 122)⟩⟩,⟨⟨⟨Z61,Z3454,Z61,Z61⟩,⟨Z797,Z4038,Z797,Z797⟩,(R u94 Z1551 94),Z2366⟩,⟨⟨(R u71 Z327 71),Z3674,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z945,Z4128,Z945,Z945⟩,Z1763,Z2586⟩,⟨⟨Z483,Z3868,Z483,Z483⟩,(R u7 Z1148 7),(R u101 Z1941 101),Z2798⟩,⟨⟨(R Z647 u69 69),Z3960,(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R Z1338 u92 92) u122 122),(R (R u43 Z2195 43) u59 59),(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3509,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z845 65),Z4058,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1585,(R u63 (R u43 Z2388 43) 63)⟩,⟨⟨(R u71 Z366 71),Z3721,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u28 Z979 28),(R Z4158 u56 56),(R u28 Z979 28),(R u28 Z979 28)⟩,Z1845,Z2637⟩,⟨⟨Z520,Z3896,Z520,Z520⟩,Z1184,(R Z2035 u56 56),Z2901⟩,⟨⟨(R u94 Z695 94),Z3980,(R u94 Z695 94),(R u94 Z695 94)⟩,(R Z1388 u92 92),Z2264,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩⟩,⟨⟨⟨Z182,Z3575,Z182,Z182⟩,⟨Z883,(R Z4076 u60 60),Z883,Z883⟩,(R u37 (R u1 Z1666 1) 37),Z2466⟩,⟨⟨(R u65 Z421 65),Z3776,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1025,(R u37 Z1873 37),(R u37 Z2710 37)⟩,⟨⟨Z574,Z3921,Z574,Z574⟩,Z1225,(R u57 (R u43 Z2076 43) 57),(R u121 Z2937 121)⟩,⟨⟨(R u71 Z742 71),Z3997,(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R u28 Z1417 28) u60 60),(R u101 Z2307 101),Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3424,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z778,Z4024,Z778,Z778⟩,(R u94 Z1538 94),Z2344⟩,⟨⟨(R Z296 u69 69),Z3642,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z912,(R Z4111 u60 60),Z912,Z912⟩,Z1737,(R u121 Z2525 121)⟩,⟨⟨Z467,Z3824,Z467,Z467⟩,(R Z1102 u30 30),(R u37 Z1910 37),(R Z2776 u56 56)⟩,⟨⟨Z615,Z3946,Z615,Z615⟩,(R u121 Z1277 121),Z2154,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3469,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z802,Z4043,Z802,Z802⟩,(R u63 Z1560 63),Z2372⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3690,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z952,Z4135,Z952,Z952⟩,(R Z1813 u107 107),(R Z2592 u122 122)⟩,⟨⟨Z487,Z3876,Z487,Z487⟩,(R u71 Z1161 71),(R u37 (R u7 Z1973 7) 37),(R u63 Z2817 63)⟩,⟨⟨Z657,Z3965,Z657,Z657⟩,(R u28 Z1346 28),(R u43 Z2227 43),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩⟩,⟨⟨⟨Z153,Z3530,Z153,Z153⟩,⟨Z864,(R Z4062 u60 60),Z864,Z864⟩,(R Z1602 u127 127),Z2412⟩,⟨⟨(R u71 Z370 71),Z3737,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u28 Z990 28),(R Z4163 u56 56),(R u28 Z990 28),(R u28 Z990 28)⟩,Z1851,(R Z2642 u116 116)⟩,⟨⟨(R Z541 u107 107),Z3902,(R Z541 u107 107),(R Z541 u107 107)⟩,Z1199,Z2051,(R Z2909 u128 128)⟩,⟨⟨Z705,Z3984,Z705,Z705⟩,(R Z1392 u92 92),Z2268,Z3318⟩⟩,⟨⟨⟨Z186,Z3582,Z186,Z186⟩,⟨Z892,Z4086,Z892,Z892⟩,(R u101 (R u65 Z1692 65) 101),Z2479⟩,⟨⟨(R u65 Z430 65),Z3783,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1038,(R u37 (R Z1888 u5 5) 37),(R u101 Z2729 101)⟩,⟨⟨Z581,Z3927,Z581,Z581⟩,Z1229,(R u121 Z2109 121),(R u121 Z2941 121)⟩,⟨⟨(R u71 Z749 71),Z4004,(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z1470 u30 30),(R u101 Z2316 101),Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3432,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z785,Z4029,Z785,Z785⟩,(R u94 Z1542 94),Z2348⟩,⟨⟨(R u7 Z314 7),Z3656,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z917,Z4118,Z917,Z917⟩,Z1752,Z2548⟩,⟨⟨Z473,Z3835,Z473,Z473⟩,(R u94 Z1122 94),(R u101 Z1932 101),Z2784⟩,⟨⟨Z628,Z3950,Z628,Z628⟩,Z1288,(R Z2164 u122 122),(R u63 (R u57 Z3117 57) 63)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3483,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z806,(R Z4047 u60 60),Z806,Z806⟩,(R u63 Z1568 63),Z2377⟩,⟨⟨(R u7 Z337 7),Z3708,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z961,Z4147,Z961,Z961⟩,Z1819,Z2600⟩,⟨⟨Z492,Z3880,Z492,Z492⟩,(R u71 Z1169 71),(R u101 (R u71 Z1999 71) 101),Z2836⟩,⟨⟨(R Z673 u30 30),Z3970,(R Z673 u30 30),(R Z673 u30 30)⟩,(R Z1367 u59 59),Z2234,(R u94 Z3193 94)⟩⟩,⟨⟨⟨Z159,Z3550,Z159,Z159⟩,⟨Z871,Z4067,Z871,Z871⟩,(R u28 Z1611 28),Z2437⟩,⟨⟨(R u1 Z392 1),Z3759,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1002,Z1859,Z2646⟩,⟨⟨Z548,Z3906,Z548,Z548⟩,Z1213,Z2056,(R u57 Z2924 57)⟩,⟨⟨(R u7 Z720 7),Z3988,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u28 Z1397 28),(R Z2272 u107 107),Z3323⟩⟩,⟨⟨⟨Z190,Z3591,Z190,Z190⟩,⟨Z899,Z4092,Z899,Z899⟩,Z1712,(R Z2486 u128 128)⟩,⟨⟨Z446,Z3789,Z446,Z446⟩,Z1054,(R u101 Z1892 101),(R u101 Z2738 101)⟩,⟨⟨(R Z593 u92 92),(R Z3932 u56 56),(R Z593 u92 92),(R Z593 u92 92)⟩,(R u57 Z1242 57),Z2124,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z759,Z4011,Z759,Z759⟩,(R u94 Z1476 94),Z2325,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3445,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z791,Z4034,Z791,Z791⟩,(R u94 Z1546 94),Z2358⟩,⟨⟨(R u71 Z319 71),Z3665,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z932,(R Z4124 u56 56),Z932,Z932⟩,Z1758,(R Z2565 u58 58)⟩,⟨⟨Z479,Z3841,Z479,Z479⟩,(R u7 Z1139 7),(R u101 Z1937 101),Z2793⟩,⟨⟨Z637,Z3955,Z637,Z637⟩,(R (R Z1313 u30 30) u58 58),(R Z2169 u122 122),(R u121 Z3136 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3501,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z828 1),Z4053,(R u1 Z828 1),(R u1 Z828 1)⟩,Z1580,Z2381⟩,⟨⟨(R u71 Z361 71),Z3715,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z970,Z4151,Z970,Z970⟩,Z1832,(R Z2619 u59 59)⟩,⟨⟨(R u43 Z503 43),Z3884,(R u43 Z503 43),(R u43 Z503 43)⟩,(R u71 Z1175 71),Z2024,(R Z2858 u127 127)⟩,⟨⟨(R u94 Z681 94),Z3975,(R u94 Z681 94),(R u94 Z681 94)⟩,Z1384,Z2260,(R u63 Z3225 63)⟩⟩,⟨⟨⟨Z164,Z3568,Z164,Z164⟩,⟨Z879,Z4072,Z879,Z879⟩,(R u94 Z1634 94),(R Z2458 u64 64)⟩,⟨⟨(R u1 Z404 1),Z3763,(R u1 Z404 1),(R u1 Z404 1)⟩,(R (R Z1020 u92 92) u116 116),(R Z1867 u116 116),Z2663⟩,⟨⟨(R u28 Z558 28),Z3910,(R u28 Z558 28),(R u28 Z558 28)⟩,Z1220,Z2064,(R u57 Z2928 57)⟩,⟨⟨(R u71 Z733 71),Z3993,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u28 Z1405 28),(R u37 Z2278 37),Z3328⟩⟩,⟨⟨⟨Z263,Z3608,Z263,Z263⟩,⟨Z904,(R Z4098 u60 60),Z904,Z904⟩,Z1726,(R u57 Z2493 57)⟩,⟨⟨Z452,Z3801,Z452,Z452⟩,(R Z1072 u69 69),(R u101 Z1899 101),Z2753⟩,⟨⟨(R Z597 u92 92),Z3936,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u57 Z1253 57),(R Z2140 u58 58),(R (R Z3050 u107 107) u127 127)⟩,⟨⟨Z768,Z4015,Z768,Z768⟩,(R u94 Z1529 94),Z2333,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3408,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z774,Z4021,Z774,Z774⟩,(R u94 Z1534 94),Z2341⟩,⟨⟨Z285,Z3619,Z285,Z285⟩,⟨Z909,Z4107,Z909,Z909⟩,Z1732,(R u121 Z2516 121)⟩,⟨⟨Z459,Z3820,Z459,Z459⟩,Z1086,(R u37 Z1907 37),Z2771⟩,⟨⟨Z605,Z3943,Z605,Z605⟩,(R u121 Z1271 121),Z2145,(R (R (R (R Z3104 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3456,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z798,Z4039,Z798,Z798⟩,(R u94 Z1552 94),Z2367⟩,⟨⟨(R u71 Z328 71),Z3675,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z947,Z4129,Z947,Z947⟩,Z1765,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z484,Z3873,Z484,Z484⟩,(R u7 Z1149 7),Z1957,Z2803⟩,⟨⟨(R Z649 u69 69),Z3962,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1341,Z2223,(R Z3155 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3515,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z849 65),Z4059,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1590,(R u63 Z2392 63)⟩,⟨⟨(R u71 Z367 71),Z3722,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u28 Z981 28),(R Z4159 u60 60),(R u28 Z981 28),(R u28 Z981 28)⟩,Z1846,Z2638⟩,⟨⟨Z522,Z3898,Z522,Z522⟩,Z1193,(R Z2036 u56 56),(R (R Z2906 u116 116) u128 128)⟩,⟨⟨Z696,Z3981,Z696,Z696⟩,(R Z1389 u92 92),Z2265,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩⟩,⟨⟨⟨Z183,Z3577,Z183,Z183⟩,⟨Z884,Z4077,Z884,Z884⟩,(R u37 (R u1 Z1672 1) 37),Z2472⟩,⟨⟨(R u65 Z422 65),Z3778,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1028,(R u37 Z1876 37),(R u37 Z2716 37)⟩,⟨⟨Z576,Z3922,Z576,Z576⟩,Z1226,(R u57 (R u43 Z2080 43) 57),(R u121 Z2938 121)⟩,⟨⟨(R u71 Z745 71),Z4000,(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R u28 Z1418 28) u60 60),(R u101 Z2310 101),Z3338⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3425,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z779,Z4025,Z779,Z779⟩,(R u94 Z1539 94),Z2345⟩,⟨⟨(R Z297 u69 69),Z3652,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z913,Z4112,Z913,Z913⟩,Z1749,(R u121 Z2529 121)⟩,⟨⟨Z469,Z3825,Z469,Z469⟩,(R u94 Z1117 94),(R u37 Z1911 37),Z2780⟩,⟨⟨(R Z621 u5 5),Z3947,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u121 Z1279 121),Z2156,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3472,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z803,Z4044,Z803,Z803⟩,(R u63 Z1562 63),Z2373⟩,⟨⟨Z334,Z3691,Z334,Z334⟩,⟨Z954,(R Z4136 u56 56),Z954,Z954⟩,Z1814,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z488,Z3877,Z488,Z488⟩,(R u71 Z1163 71),(R u37 (R u7 Z1974 7) 37),(R u63 Z2824 63)⟩,⟨⟨Z659,Z3967,Z659,Z659⟩,(R u28 Z1347 28),(R u43 Z2228 43),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩⟩,⟨⟨⟨Z154,Z3531,Z154,Z154⟩,⟨Z865,Z4063,Z865,Z865⟩,(R Z1603 u127 127),(R (R Z2433 u107 107) u127 127)⟩,⟨⟨Z386,Z3746,Z386,Z386⟩,⟨Z993,(R Z4165 u60 60),Z993,Z993⟩,Z1853,(R Z2643 u116 116)⟩,⟨⟨(R Z543 u107 107),Z3903,(R Z543 u107 107),(R Z543 u107 107)⟩,(R Z1205 u56 56),Z2053,(R (R Z2910 u116 116) u128 128)⟩,⟨⟨(R u7 Z713 7),Z3985,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1393,Z2269,Z3319⟩⟩,⟨⟨⟨Z187,Z3585,Z187,Z187⟩,⟨Z894,Z4089,Z894,Z894⟩,(R u101 (R u65 Z1698 65) 101),(R Z2482 u128 128)⟩,⟨⟨Z436,Z3784,Z436,Z436⟩,(R Z1046 u5 5),(R u101 Z1889 101),(R u101 Z2732 101)⟩,⟨⟨Z583,Z3928,Z583,Z583⟩,Z1232,(R Z2112 u107 107),(R u121 Z2942 121)⟩,⟨⟨(R u71 Z751 71),Z4005,(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z1472 u30 30),(R u101 Z2317 101),Z3353⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3437,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z787,(R Z4030 u56 56),Z787,Z787⟩,(R u94 Z1543 94),Z2349⟩,⟨⟨(R u7 Z315 7),Z3658,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z921,Z4119,Z921,Z921⟩,Z1753,(R Z2562 u58 58)⟩,⟨⟨Z476,Z3837,Z476,Z476⟩,Z1125,(R u101 Z1933 101),Z2790⟩,⟨⟨Z629,Z3951,Z629,Z629⟩,(R u28 Z1290 28),(R Z2166 u122 122),(R u63 (R u57 Z3118 57) 63)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3486,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z808,Z4048,Z808,Z808⟩,(R u63 Z1569 63),Z2378⟩,⟨⟨(R u7 Z341 7),Z3710,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z964,Z4148,Z964,Z964⟩,Z1821,(R Z2615 u59 59)⟩,⟨⟨Z493,Z3881,Z493,Z493⟩,(R u71 Z1171 71),(R u101 (R u71 Z2000 71) 101),Z2839⟩,⟨⟨(R Z675 u30 30),Z3971,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1378,Z2236,(R u94 Z3194 94)⟩⟩,⟨⟨⟨Z160,Z3563,Z160,Z160⟩,⟨Z873,Z4068,Z873,Z873⟩,(R u28 Z1612 28),Z2444⟩,⟨⟨(R u1 Z396 1),Z3760,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1008,Z1862,Z2650⟩,⟨⟨(R u28 Z549 28),Z3907,(R u28 Z549 28),(R u28 Z549 28)⟩,Z1215,Z2057,(R u57 Z2925 57)⟩,⟨⟨(R u7 Z722 7),Z3989,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u28 Z1399 28),(R Z2273 u107 107),Z3324⟩⟩,⟨⟨⟨Z191,Z3593,Z191,Z191⟩,⟨Z901,(R Z4095 u56 56),Z901,Z901⟩,Z1723,(R Z2487 u128 128)⟩,⟨⟨Z447,Z3791,Z447,Z447⟩,Z1060,(R u101 Z1895 101),(R u101 Z2740 101)⟩,⟨⟨Z594,(R Z3933 u60 60),Z594,Z594⟩,(R u57 Z1244 57),Z2126,(R u121 Z3027 121)⟩,⟨⟨Z761,Z4012,Z761,Z761⟩,Z1499,Z2329,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3446,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z794,Z4035,Z794,Z794⟩,(R u94 Z1547 94),Z2359⟩,⟨⟨(R u71 Z320 71),Z3666,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z935,(R Z4125 u56 56),Z935,Z935⟩,Z1759,(R Z2566 u58 58)⟩,⟨⟨Z480,Z3854,Z480,Z480⟩,(R u7 Z1141 7),(R u101 Z1938 101),Z2794⟩,⟨⟨Z638,(R Z3956 u56 56),Z638,Z638⟩,(R u94 Z1319 94),(R (R u43 Z2191 43) u59 59),(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3503,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z833,Z4054,Z833,Z833⟩,Z1581,Z2382⟩,⟨⟨(R u71 Z363 71),Z3716,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z973,(R Z4154 u56 56),Z973,Z973⟩,Z1839,(R Z2620 u59 59)⟩,⟨⟨(R u43 Z509 43),Z3885,(R u43 Z509 43),(R u43 Z509 43)⟩,Z1177,Z2026,Z2888⟩,⟨⟨(R u94 Z684 94),(R Z3976 u56 56),(R u94 Z684 94),(R u94 Z684 94)⟩,Z1385,Z2261,(R u63 Z3231 63)⟩⟩,⟨⟨⟨Z178,Z3569,Z178,Z178⟩,⟨Z880,Z4073,Z880,Z880⟩,(R u94 Z1635 94),(R Z2459 u64 64)⟩,⟨⟨Z410,Z3773,Z410,Z410⟩,(R (R Z1021 u92 92) u116 116),(R Z1868 u116 116),(R (R Z2668 u56 56) u60 60)⟩,⟨⟨(R u28 Z562 28),Z3914,(R u28 Z562 28),(R u28 Z562 28)⟩,Z1221,(R u57 (R u43 Z2067 43) 57),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u71 Z736 71),Z3994,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u28 Z1406 28),(R u37 Z2291 37),Z3331⟩⟩,⟨⟨⟨Z264,Z3613,Z264,Z264⟩,⟨Z905,Z4099,Z905,Z905⟩,Z1727,(R u57 Z2497 57)⟩,⟨⟨Z453,Z3806,Z453,Z453⟩,(R Z1073 u69 69),(R u101 Z1901 101),Z2758⟩,⟨⟨(R Z598 u92 92),Z3939,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u57 Z1254 57),(R Z2141 u58 58),(R (R (R Z3099 u116 116) u122 122) u128 128)⟩,⟨⟨Z770,Z4017,Z770,Z770⟩,(R u94 Z1530 94),Z2335,Z3388⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
