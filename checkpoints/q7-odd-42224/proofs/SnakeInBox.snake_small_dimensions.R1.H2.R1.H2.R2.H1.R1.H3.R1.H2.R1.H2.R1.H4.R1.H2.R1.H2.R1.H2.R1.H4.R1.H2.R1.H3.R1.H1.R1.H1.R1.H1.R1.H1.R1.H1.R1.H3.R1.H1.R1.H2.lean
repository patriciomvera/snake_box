import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2478461 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 100067101294636) (lf 155653) (lf 155653)) (lf 4228243499) (lf 6174711890) (lf 140203773485231)) (node (node (lf 927837191354318982) (lf 1695811) (lf 927837191354318982) (lf 927837191354318982)) (lf 1126004372998013082) (lf 53332555817045) (lf 69827243663423)) (node (node (lf 17593863946248) (lf 126458870415456) (lf 17593863946248) (lf 17593863946248)) (lf 1630403) (lf 1013431976714764448) (lf 3227973)) (node (lf 55528357404707) (lf 1794255) (lf 136905372803301) (lf 15436144742))) (node (node (node (lf 4630814725) (lf 139649520484396) (lf 4630814725) (lf 4630814725)) (lf 35737416622125) (lf 119311441748119) (lf 1085497268139327664)) (node (node (lf 11879587985) (lf 16912449603) (lf 11879587985) (lf 11879587985)) (lf 16979959965) (lf 139103322218709) (lf 3195139)) (node (node (lf 4228128799) (lf 138555109113976) (lf 4228128799) (lf 4228128799)) (lf 125907571875973) (lf 1876069) (lf 3244381)) (node (lf 127004935774371) (lf 15906513101) (lf 7449960547) (lf 109961363914776))) (node (node (node (lf 22541666230281) (lf 139650191573046) (lf 22541666230281) (lf 22541666230281)) (lf 132503030833297) (lf 136903762043081) (lf 16712007896)) (node (node (lf 10537345157) (lf 14362001487) (lf 10537345157) (lf 10537345157)) (lf 96114251527134608856825886) (lf 53332690001951) (lf 3326223)) (node (lf 35736342749209) (lf 1646665) (lf 495453140528414790) (lf 10200743943)) (node (lf 128104447402121) (lf 53331750395977) (lf 68726792233005) (lf 12886179904))) (node (node (node (lf 7379454317793297612932) (lf 12885450816) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 30239925518358) (lf 9150593986187708924056) (lf 17114816747)) (node (node (lf 47832446984211) (lf 117661971955796) (lf 47832446984211) (lf 47832446984211)) (lf 9371810785588751483038) (lf 9371950412022486253726) (lf 3227943)) (node (lf 123705863905425) (lf 7969930299079227113608) (lf 66527500755017) (lf 1105987)) (node (lf 26941055131685) (lf 6107603027) (lf 139104127590573) (lf 100066832859176)))) (node (node (node (node (lf 1335429) (lf 13087637548) (lf 1335429) (lf 1335429)) (lf 11879702699) (lf 14564368595) (lf 132507192107241)) (node (node (lf 2214731785) (lf 14362001475) (lf 2214731785) (lf 2214731785)) (lf 2072763) (lf 68725987057749) (lf 69827176415294)) (node (node (lf 14563877015) (lf 139653010145376) (lf 14563877015) (lf 14563877015)) (lf 55530505183301) (lf 1859683) (lf 3342663)) (node (lf 55528357404677) (lf 1925339) (lf 136904835899561) (lf 16644104312))) (node (node (node (lf 1105927) (lf 13087719478) (lf 1105927) (lf 1105927)) (lf 35737416605713) (lf 999917878962176198) (lf 811091)) (node (node (lf 1204243) (lf 13893173320) (lf 1204243) (lf 1204243)) (lf 35738356244527) (lf 139103322218653) (lf 3326211)) (node (lf 6375596055) (lf 7822338331541218279556) (lf 486445941139456036) (lf 3277151)) (node (lf 127005875298467) (lf 15906480269) (lf 16040960235) (lf 117657945423896))) (node (node (node (lf 79791760533807327459983364) (lf 109963645616186) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 132504104607889) (lf 136904298930389) (lf 8389615723)) (node (node (lf 14295441541) (lf 15301640271) (lf 14295441541) (lf 14295441541)) (lf 106115691372719) (lf 105784551419033653416149022) (lf 3326231)) (node (lf 53330676293657) (lf 44535120437257) (lf 495452590436827174) (lf 11274616839)) (node (lf 127554691580040) (lf 12396644407632502292496) (lf 139104396091627) (lf 1278031))) (node (node (node (lf 112711552868493) (lf 13893107776) (lf 112711552868493) (lf 112711552868493)) (lf 12752183462) (lf 8255152219) (lf 16846119099)) (node (node (lf 100615582834835) (lf 16107864148) (lf 100615582834835) (lf 100615582834835)) (lf 4362584096) (lf 53332555735073) (lf 3260715)) (node (lf 8265006124671624773784) (lf 8560262142083443753096) (lf 66527500738601) (lf 1695751)) (node (lf 216197523944275980) (lf 6107586579) (lf 1957999) (lf 13087604776)))) (node (node (node (node (lf 1335443) (lf 116559775957036) (lf 1335443) (lf 1335443)) (lf 11745452199) (lf 14832804037) (lf 132507192074417)) (node (node (lf 5436088337) (lf 15301640259) (lf 5436088337) (lf 5436088337)) (lf 1581229) (lf 12839492374438441861196) (lf 140204578693311)) (node (node (lf 972865490711134344) (lf 138553766936676) (lf 972865490711134344) (lf 972865490711134344)) (lf 55531042086981) (lf 7181492323) (lf 3260747)) (node (lf 56627600613411) (lf 6241787981) (lf 132506789159081) (lf 10470227992))) (node (node (node (lf 581639) (lf 116560447045686) (lf 581639) (lf 581639)) (lf 97318524526761) (lf 999917328870719638) (lf 2056419)) (node (node (lf 369322658980085779) (lf 125357748158536) (lf 369322658980085779) (lf 369322658980085779)) (lf 35738356211743) (lf 9298167940976811344028) (lf 3227913)) (node (lf 14966595743) (lf 56630687899719) (lf 129757943210210) (lf 3211631)) (node (lf 8486322024707295297670) (lf 647239) (lf 9224444023324234498218) (lf 16107372568))) (node (node (node (lf 110512261111941) (lf 117660227125306) (lf 110512261111941) (lf 110512261111941)) (lf 3691405347) (lf 136903762026649) (lf 8523833435)) (node (node (lf 1745029) (lf 1966159) (lf 1745029) (lf 1745029)) (lf 140200686117023) (lf 140202833862875) (lf 3326235)) (node (lf 10625756967207516225552) (lf 468414498119122952) (lf 1071984270166999206) (lf 12214255623)) (node (lf 58827831877675) (lf 132505178579089) (lf 139104127639725) (lf 15033663584))) (node (node (node (lf 647215) (lf 125357211287616) (lf 647215) (lf 647215)) (lf 104465886920854) (lf 14967087323) (lf 8389607532)) (node (node (lf 118209782145171) (lf 123159664394326) (lf 118209782145171) (lf 118209782145171)) (lf 12953575601) (lf 53332488618016) (lf 3260721)) (node (lf 2886000675) (lf 745551) (lf 136904835916005) (lf 14228185172)) (node (lf 11879686285) (lf 14295916691) (lf 13503516619794991923246) (lf 116559507521576)))) (node (node (node (node (lf 1089541) (lf 126455380754476) (lf 1089541) (lf 1089541)) (lf 16040452263) (lf 51682885648454) (lf 1085498367919587536)) (node (node (lf 11879456909) (lf 1966147) (lf 11879456909) (lf 11879456909)) (lf 16980123805) (lf 123709890977949) (lf 140204511576254)) (node (node (lf 1286285) (lf 138553901154406) (lf 1286285) (lf 1286285)) (lf 97926681115943859833552900) (lf 15369789603) (lf 3244369)) (node (lf 56628540203047) (lf 6241755149) (lf 1925227) (lf 102264782405656))) (node (node (node (lf 1630343) (lf 126456051843126) (lf 1630343) (lf 1630343)) (lf 132504104607919) (lf 119311441764505) (lf 2039929)) (node (node (lf 1253523) (lf 138551887888456) (lf 1253523) (lf 1253523)) (lf 34638576148527) (lf 53332690034775) (lf 3211535)) (node (lf 12819095703) (lf 127008023060679) (lf 1892455) (lf 3342703)) (node (lf 468400752277372964) (lf 1695943) (lf 68726792478765) (lf 11275567144))) (node (node (node (lf 110512261243017) (lf 16107651130) (lf 110512261243017) (lf 110512261243017)) (lf 1499191) (lf 136903761928345) (lf 17114833147)) (node (node (lf 47830433718291) (lf 16912449615) (lf 47830433718291) (lf 47830433718291)) (lf 140200551866527) (lf 140202699612375) (lf 3326241)) (node (lf 123708011454623) (lf 119311039013063) (lf 1908841) (lf 12885426183)) (node (lf 837765199746654370) (lf 132506252353681) (lf 139104396091597) (lf 16644276344))) (node (node (node (lf 1695889) (lf 138551351017536) (lf 1695889) (lf 1695889)) (lf 549473243359428634) (lf 14698569883) (lf 16980599021)) (node (node (lf 1253401) (lf 136353804124246) (lf 1253401) (lf 1253401)) (lf 581699) (lf 123710025113761) (lf 3309887)) (node (lf 15235113123) (lf 1695949) (lf 132506789404873) (lf 15033491552)) (node (lf 3288719399) (lf 8043744303020015894674) (lf 140203907735783) (lf 16107503656))))) (node (node (node (node (node (lf 286725) (lf 102266124582956) (lf 286725) (lf 286725)) (lf 4228243495) (lf 5704925252) (lf 140203773452463)) (node (node (lf 1187857) (lf 1597519) (lf 1187857) (lf 1187857)) (lf 1581243) (lf 68725987057755) (lf 69826438225983)) (node (node (lf 2147688456) (lf 16107962464) (lf 2147688456) (lf 2147688456)) (lf 1728707) (lf 1013431976714698912) (lf 3211591)) (node (lf 24741763391493) (lf 1925327) (lf 132506789388489) (lf 1966087))) (node (node (node (lf 1122437) (lf 102266795671606) (lf 1122437) (lf 1122437)) (lf 35737416622121) (lf 122610110881991) (lf 1007715)) (node (node (lf 14027071633) (lf 16913031292) (lf 14027071633) (lf 14027071633)) (lf 1135012671697289372) (lf 123709890928797) (lf 3227907)) (node (node (lf 6375612447) (lf 139654620758136) (lf 6375612447) (lf 6375612447)) (lf 125908377247941) (lf 55531981545509) (lf 3277149)) (node (lf 100617059377319) (lf 14832738501) (lf 8255299691) (lf 10201194520))) (node (node (node (lf 40134926016521) (lf 105565599039546) (lf 40134926016521) (lf 40134926016521)) (lf 106114751733905) (lf 119311441666201) (lf 16712007896)) (node (node (lf 1286297) (lf 14362992726) (lf 1286297) (lf 1286297)) (lf 96114251522628260181950494) (lf 69825498701855) (lf 3211543)) (node (lf 53330676293663) (lf 44535120453701) (lf 495453140528414758) (lf 10201653272)) (node (lf 96768366002312) (lf 53331750395921) (lf 13429788191944845590604) (lf 1278019))) (node (node (node (lf 1207006482650996740) (lf 13087801408) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 34088551759894) (lf 1794139) (lf 17114816731)) (node (node (lf 47832447049751) (lf 123159530176596) (lf 47832447049751) (lf 47832447049751)) (lf 1581121) (lf 1843297) (lf 3309863)) (node (lf 123708011454617) (lf 8560226109437932765320) (lf 66527500754985) (lf 1597575)) (node (lf 59926672416811) (lf 5704933395) (lf 130307497500845) (lf 102265856147496)))) (node (node (node (node (lf 1597573) (lf 109962706092076) (lf 1597573) (lf 1597573)) (lf 11879702695) (lf 14295916741) (lf 132507192107217)) (node (node (lf 3288473609) (lf 14362894422) (lf 3288473609) (lf 3288473609)) (lf 12550774941) (lf 68725987057741) (lf 69826371108926)) (node (node (lf 88520954929289) (lf 126459138850916) (lf 88520954929289) (lf 88520954929289)) (lf 55531042054213) (lf 6913040483) (lf 3162443)) (node (lf 10773348923200854310916) (lf 1053962173398220994) (lf 128108474212521) (lf 16912449543))) (node (node (node (lf 73735) (lf 109963377180726) (lf 73735) (lf 73735)) (lf 35737416572945) (lf 999917878962176150) (lf 811059)) (node (node (lf 1812127763) (lf 116561655005256) (lf 1812127763) (lf 1812127763)) (lf 35738356244511) (lf 139103053717709) (lf 3350935)) (node (lf 6375858207) (lf 8412670170696942895236) (lf 468429893160960036) (lf 3318163)) (node (lf 127005875364007) (lf 8707854109071898083468) (lf 16846266603) (lf 123155503644696))) (node (node (node (lf 79791760605864921497911300) (lf 12482895930) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7084346957107568115856) (lf 123709622493337) (lf 8389615707)) (node (node (lf 1745049) (lf 15302516836) (lf 1745049) (lf 1745049)) (lf 106115691372703) (lf 105785658228184424664121374) (lf 3195163)) (node (lf 53330676293649) (lf 57729796874249) (lf 131407277777063) (lf 11275395112)) (node (lf 1044931881915957384) (lf 123709085556937) (lf 132507057873069) (lf 1695900))) (node (node (node (lf 385041) (lf 116561118134336) (lf 385041) (lf 385041)) (lf 12752183446) (lf 6241869851) (lf 2072701)) (node (node (lf 100615985504407) (lf 136353669906516) (lf 100615985504407) (lf 100615985504407)) (lf 35738289045536) (lf 53332622934096) (lf 3309867)) (node (lf 8265006124671490523280) (lf 647245) (lf 57731139051561) (lf 1105999)) (node (lf 486415151055323172) (lf 102157552558725185994768402) (lf 69826438324327) (lf 109962437656616)))) (node (node (node (node (lf 1597587) (lf 117659287601196) (lf 1597587) (lf 1597587)) (lf 12819226795) (lf 990910679573217476) (lf 132507057856721)) (node (node (lf 5436219409) (lf 15302418532) (lf 5436219409) (lf 5436219409)) (lf 1581213) (lf 12839492372788973043788) (lf 140203773386943)) (node (node (lf 1270064574955216914) (lf 139653278580836) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 55531042021381) (lf 6913024035) (lf 3293515)) (node (lf 30239724216359) (lf 6241755205) (lf 136904835670185) (lf 92369177608216))) (node (node (node (lf 1122439) (lf 117659958689846) (lf 1122439) (lf 1122439)) (lf 132503030849709) (lf 123709622509781) (lf 2056403)) (node (node (lf 1237139) (lf 126457259802696) (lf 1237139) (lf 1237139)) (lf 69823350956087) (lf 9298154428528259072156) (lf 3178765)) (node (lf 10671579287) (lf 98530627489893313900199942) (lf 127558718603460) (lf 3244399)) (node (lf 1384489) (lf 778319) (lf 1941613) (lf 136349643374616))) (node (node (node (lf 92919001391241) (lf 123157785346106) (lf 92919001391241) (lf 92919001391241)) (lf 3691405331) (lf 136904298930377) (lf 8523833403)) (node (node (lf 954848893111255172) (lf 1966287) (lf 954848893111255172) (lf 954848893111255172)) (lf 105015911309487) (lf 140202833862871) (lf 3178785)) (node (lf 123705863954589) (lf 468418346611163144) (lf 1044962122311188646) (lf 12214919222)) (node (lf 10994736874783114616866) (lf 132506252353737) (lf 139104396091621) (lf 15302099044))) (node (node (node (lf 9961593105864873607174) (lf 126456722931776) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1531963) (lf 14967070931) (lf 8389607516)) (node (node (lf 118209782210711) (lf 125358687682646) (lf 118209782210711) (lf 118209782210711)) (lf 106115624206496) (lf 123710025212121) (lf 3309873)) (node (lf 3422871587) (lf 876623) (lf 128108608659657) (lf 14362001415)) (node (lf 1062946280693907596) (lf 14698602707) (lf 13503584176538449985582) (lf 117659019165736)))) (node (node (node (node (lf 2483101701) (lf 16107536428) (lf 2483101701) (lf 2483101701)) (lf 16040583343) (lf 51682885648406) (lf 1085498367919587504)) (node (node (lf 10805715081) (lf 1966275) (lf 10805715081) (lf 10805715081)) (lf 1417373) (lf 139103053766869) (lf 140203706269886)) (node (node (lf 1810589) (lf 16644964472) (lf 1810589) (lf 1810589)) (lf 125907840344261) (lf 15772475619) (lf 3293523)) (node (lf 88858040197222780681601030) (lf 7315496973) (lf 7449976939) (lf 105563317338136))) (node (node (node (lf 1122313) (lf 16107618358) (lf 1122313) (lf 1122313)) (lf 97318390276241) (lf 123709622509769) (lf 16712007896)) (node (node (lf 14295441555) (lf 139651399532616) (lf 14295441555) (lf 14295441555)) (lf 34638576148511) (lf 69825498701915) (lf 3244303)) (node (lf 14966579351) (lf 7896134315035445444742) (lf 61029808365639) (lf 3252619)) (node (lf 468396903785332744) (lf 1827023) (lf 68726792429645) (lf 11544002604))) (node (node (node (lf 6198790635083801870468) (lf 136351925076026) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 34638307581975) (lf 9150593986187843240136) (lf 16980599019)) (node (node (lf 30238650343447) (lf 16913129596) (lf 30238650343447) (lf 30238650343447)) (lf 140200551833775) (lf 140202699579551) (lf 3195173)) (node (lf 123705863938193) (lf 114912455614601) (lf 66527500755045) (lf 12886007872)) (node (lf 1053937981860438178) (lf 8265082710607389065360) (lf 139104396091565) (lf 16912711804))) (node (node (node (lf 1433759) (lf 139650862661696) (lf 1433759) (lf 1433759)) (lf 549471593488007194) (lf 16846119067) (lf 139105000063196)) (node (node (lf 18143619768329) (lf 138552827412566) (lf 18143619768329) (lf 18143619768329)) (lf 680003) (lf 123709622460577) (lf 3350935)) (node (lf 124256223805603) (lf 1679555) (lf 132506789404841) (lf 15301640199)) (node (lf 4228259887) (lf 1744981) (lf 132507192058031) (lf 136350717116456))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 105564659515436) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7449468967) (lf 50583239802948) (lf 8855513644349823500462)) (node (node (lf 2214731789) (lf 14227767363) (lf 2214731789) (lf 2214731789)) (lf 1532077) (lf 68725718605909) (lf 69827176546398)) (node (node (lf 10805780631) (lf 136354475212896) (lf 10805780631) (lf 10805780631)) (lf 1859779) (lf 1013431976446263456) (lf 3227975)) (node (lf 55528357437477) (lf 1794243) (lf 132506789388457) (lf 1966215))) (node (node (node (lf 13221568645) (lf 105565330604086) (lf 13221568645) (lf 13221568645)) (lf 35737416605737) (lf 122610110881943) (lf 1007699)) (node (node (lf 14027202705) (lf 17046683715) (lf 14027202705) (lf 14027202705)) (lf 1564735) (lf 139103322218701) (lf 3252619)) (node (node (lf 2080595991) (lf 139654889193596) (lf 2080595991) (lf 2080595991)) (lf 125908377182341) (lf 59930162274341) (lf 3211615)) (node (lf 127005338443943) (lf 15906480325) (lf 7449960491) (lf 13892780056))) (node (node (node (lf 40134926082057) (lf 12482797626) (lf 40134926082057) (lf 40134926082057)) (lf 132504104607913) (lf 136903762043033) (lf 2056315)) (node (node (lf 14295474329) (lf 15033172047) (lf 14295474329) (lf 14295474329)) (lf 106115691405495) (lf 69825364451415) (lf 3227927)) (node (lf 35736342700049) (lf 40136939708425) (lf 468430992672604198) (lf 1277959)) (node (lf 127555161366694) (lf 53331750363153) (lf 13429720636300764741676) (lf 1597596))) (node (node (node (lf 112709673787525) (lf 109964048269376) (lf 112709673787525) (lf 112709673787525)) (lf 105015642742935) (lf 6376104027) (lf 17114816699)) (node (node (lf 84023517438318590189256710) (lf 125358553464916) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 35738356162593) (lf 53332690051105) (lf 3326247)) (node (lf 123708011454609) (lf 8560262138234951729288) (lf 57731273269289) (lf 13422362631)) (node (lf 59926403964965) (lf 6107619411) (lf 139104127393965) (lf 105564391079976)))) (node (node (node (node (lf 1204359) (lf 11543371820) (lf 1204359) (lf 1204359)) (lf 12819243183) (lf 14832836821) (lf 132507192107185)) (node (node (lf 5435957257) (lf 15033172035) (lf 5435957257) (lf 5435957257)) (lf 16980074669) (lf 68725718556749) (lf 140204578824415)) (node (node (lf 119307817394327) (lf 16107995236) (lf 119307817394327) (lf 119307817394327)) (lf 46734143692805) (lf 7181475939) (lf 3195211)) (node (lf 1368103) (lf 1679437) (lf 136905372803273) (lf 16912539772))) (node (node (node (lf 188423) (lf 12214460470) (lf 188423) (lf 188423)) (lf 11215841098488869093392) (lf 972895731106496662) (lf 679987)) (node (node (lf 3422740499) (lf 117661166649416) (lf 3422740499) (lf 3422740499)) (lf 69823350956091) (lf 121510330736797) (lf 3178761)) (node (lf 10805829783) (lf 8412670172895966150788) (lf 486445941139210276) (lf 3342687)) (node (lf 6715398561535624495238) (lf 1695823) (lf 16040943843) (lf 125354526933016))) (node (node (node (lf 92918464454789) (lf 13893058618) (lf 92918464454789) (lf 92918464454789)) (lf 8855301943827497320592) (lf 136903762026697) (lf 8389615675)) (node (node (lf 1286277) (lf 15435874383) (lf 1286277) (lf 1286277)) (lf 140200686117047) (lf 105785658223678075989245982) (lf 3244315)) (node (lf 10625612834976808763408) (lf 468418346611163204) (lf 131407143526599) (lf 11543085063)) (node (lf 127555161366664) (lf 132505178579145) (lf 139104127639781) (lf 14228357204))) (node (node (node (lf 647185) (lf 117660629778496) (lf 647185) (lf 647185)) (lf 12282282134) (lf 6376087635) (lf 68727732019293)) (node (node (lf 118208171548823) (lf 138552693194836) (lf 118208171548823) (lf 118208171548823)) (lf 35738289045536) (lf 53332622934048) (lf 3326251)) (node (lf 2617548835) (lf 745549) (lf 66527500509225) (lf 1695879)) (node (lf 486415151055323148) (lf 14430150867) (lf 69826438324271) (lf 11274936360)))) (node (node (node (node (lf 1597603) (lf 123156845821996) (lf 1597603) (lf 1597603)) (lf 16040452267) (lf 1761367) (lf 132507057856689)) (node (node (lf 2951695242168969035784) (lf 15435874371) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 2072769) (lf 123709890978005) (lf 140204511707358)) (node (node (lf 981871590655615122) (lf 16108011622) (lf 981871590655615122) (lf 981871590655615122)) (lf 97926090784102505085681668) (lf 15504023779) (lf 3342667)) (node (lf 56628003282983) (lf 7315497029) (lf 8855486620552901755048) (lf 94568200896536))) (node (node (node (lf 1237127) (lf 123157516910646) (lf 1237127) (lf 1237127)) (lf 106114751783081) (lf 119311441764553) (lf 1859795)) (node (node (lf 10403111059) (lf 16107765832) (lf 10403111059) (lf 10403111059)) (lf 69823350956079) (lf 9298167940976408625308) (lf 3195149)) (node (lf 12819095707) (lf 98531217785703672605851654) (lf 129757741859012) (lf 3285391)) (node (lf 26940786663433) (lf 909391) (lf 68726792478821) (lf 138548666662936))) (node (node (node (lf 110511187435657) (lf 125356808634426) (lf 110511187435657) (lf 110511187435657)) (lf 3959840803) (lf 123709622395033) (lf 8255266875)) (node (node (lf 1237015) (lf 16643981391) (lf 1237015) (lf 1237015)) (lf 140200551866551) (lf 123710025162911) (lf 3211553)) (node (lf 106113677910169) (lf 468418346611146760) (lf 1071984270166769830) (lf 12482723847)) (node (lf 10994736881380318601250) (lf 123709085524113) (lf 132507057823949) (lf 15436316774))) (node (node (node (lf 1302673) (lf 16107700288) (lf 1302673) (lf 1302673)) (lf 549473243359494186) (lf 16846151899) (lf 68727664902236)) (node (node (lf 6715326495144419672198) (lf 126458199326806) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1597507) (lf 123710025212113) (lf 3211583)) (node (lf 11476983971) (lf 876635) (lf 128108608659625) (lf 14362402902)) (node (lf 1433647) (lf 14430134419) (lf 132507192090855) (lf 123156577386536)))) (node (node (node (node (lf 4630585349) (lf 136350985551916) (lf 4630585349) (lf 4630585349)) (lf 1450033) (lf 47834259308566) (lf 1085498367919390896)) (node (node (lf 11879456905) (lf 16643981379) (lf 11879456905) (lf 11879456905)) (lf 2072749) (lf 121510733455517) (lf 1148555359906676926)) (node (node (lf 2214846491) (lf 16913399932) (lf 2214846491) (lf 2214846491)) (lf 112713432342661) (lf 15504007331) (lf 3178845)) (node (lf 88859811084653856798556166) (lf 14027432133) (lf 7315742819) (lf 10201096216))) (node (node (node (lf 22541666164741) (lf 136351656640566) (lf 22541666164741) (lf 22541666164741)) (lf 132503030833321) (lf 136904298930391) (lf 2040040)) (node (node (lf 1286291) (lf 14227767375) (lf 1286291) (lf 1286291)) (lf 69823216705591) (lf 53332690034719) (lf 3260687)) (node (lf 14966841503) (lf 8486430125394151096454) (lf 56631493189671) (lf 3187075)) (node (lf 468400752277372936) (lf 1958095) (lf 68726792429613) (lf 12215091254))) (node (node (node (lf 7379382255801213173892) (lf 138550948364346) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 34088551858214) (lf 8265118743802991411352) (lf 16980599003)) (node (node (lf 47830836387863) (lf 17046683727) (lf 47830836387863) (lf 47830836387863)) (lf 140200551833759) (lf 8265145767599913156766) (lf 3309861)) (node (lf 123708011454621) (lf 119310502125705) (lf 57731273498697) (lf 548871)) (node (lf 1053944579064430763) (lf 1728595) (lf 132507057627309) (lf 17046929534))) (node (node (node (lf 1695903) (lf 13422362691) (lf 1695903) (lf 1695903)) (lf 4501284809600976371738) (lf 9224371956933029675162) (lf 2089087)) (node (node (lf 2147688470) (lf 139652339056726) (lf 2147688470) (lf 2147688470)) (lf 811075) (lf 1013431976714764496) (lf 3178821)) (node (lf 24741763391523) (lf 1794253) (lf 136904835915945) (lf 15301927012)) (node (lf 7449485359) (lf 51132995625029) (lf 140203907735727) (lf 138549740404776))))) (node (node (node (node (node (lf 1106053) (lf 11543273516) (lf 1106053) (lf 1106053)) (lf 7449600047) (lf 6174711876) (lf 9372022478413690945710)) (node (node (lf 5435957261) (lf 14228676692) (lf 5435957261) (lf 5435957261)) (lf 1532061) (lf 53332555767885) (lf 69827176546366)) (node (node (lf 10268893321) (lf 138553498501216) (lf 10268893321) (lf 10268893321)) (lf 1613893) (lf 1013430876934635680) (lf 3260743)) (node (lf 55528088969221) (lf 1925315) (lf 136904835899593) (lf 16643981319))) (node (node (node (lf 1613957) (lf 12214362166) (lf 1613957) (lf 1613957)) (lf 26941055115281) (lf 119311441649815) (lf 1007667)) (node (node (lf 7674638256168252833928) (lf 13422420040) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35738356244535) (lf 123709890863261) (lf 3285391)) (node (lf 4228112407) (lf 8412670172896167502018) (lf 486445941139456068) (lf 3244383)) (node (lf 127005875314855) (lf 15906611405) (lf 4501501009324950700074) (lf 116558433779736))) (node (node (node (lf 79790579942186610048679940) (lf 13087752250) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 132503030800529) (lf 123709622493385) (lf 8523849851)) (node (node (lf 1253509) (lf 15034081376) (lf 1253509) (lf 1253509)) (lf 140200686117051) (lf 69825364418591) (lf 3277079)) (node (lf 53328528744465) (lf 44535120453641) (lf 495453140528185382) (lf 1278087)) (node (lf 1044931881915957384) (lf 12396576851988690042896) (lf 132507057873125) (lf 13423050824))) (node (node (node (lf 112710479126669) (lf 12885549120) (lf 112710479126669) (lf 112710479126669)) (lf 104465886920854) (lf 6241869907) (lf 16846250171)) (node (node (lf 84023517546408279781031942) (lf 126458065109076) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 4362584112) (lf 53332689952801) (lf 3195179)) (node (lf 7084274890716363292816) (lf 8560262142083443769480) (lf 66527500738633) (lf 13422878792)) (node (lf 59926672416805) (lf 5839151123) (lf 9298226494919463764140) (lf 11274838056)))) (node (node (node (node (lf 1335431) (lf 13892943916) (lf 1335431) (lf 1335431)) (lf 16040468655) (lf 14564368581) (lf 132507192074449)) (node (node (lf 3288604689) (lf 15033983072) (lf 3288604689) (lf 3288604689)) (lf 16980074653) (lf 12839366271999406669900) (lf 140204578824383)) (node (node (lf 119307817394313) (lf 136354743648356) (lf 119307817394313) (lf 119307817394313)) (lf 55530236715013) (lf 6778806307) (lf 3244363)) (node (lf 30239321546787) (lf 5436448837) (lf 136905372803241) (lf 17046683655))) (node (node (node (lf 319495) (lf 13893025846) (lf 319495) (lf 319495)) (lf 11215908654132681342992) (lf 999917878962077846) (lf 67076786634802)) (node (node (lf 5570224147) (lf 123158724870216) (lf 5570224147) (lf 5570224147)) (lf 35738356211759) (lf 139103053717661) (lf 3211529)) (node (lf 12819112095) (lf 1630279) (lf 1062977070778040516) (lf 3309933)) (node (lf 8486285992611741450374) (lf 663631) (lf 16040943787) (lf 126454038577176))) (node (node (node (lf 92919001325701) (lf 116560715481146) (lf 92919001325701) (lf 92919001325701)) (lf 3959873587) (lf 119311307448473) (lf 8523833451)) (node (node (lf 1745053) (lf 15436734566) (lf 1745053) (lf 1745053)) (lf 140200686117039) (lf 123710025195735) (lf 3277083)) (node (lf 10625756950164884619280) (lf 360328107062231048) (lf 1071984270166999238) (lf 11543830572)) (node (lf 32438613270563) (lf 132506252353741) (lf 130307900350637) (lf 14362574934))) (node (node (node (lf 647199) (lf 123158187999296) (lf 647199) (lf 647199)) (lf 104465886920854) (lf 8255168603) (lf 68727664902236)) (node (node (lf 118209782161559) (lf 139652204838996) (lf 118209782161559) (lf 118209782161559)) (lf 4362469408) (lf 53332622835744) (lf 3178801)) (node (lf 2885984291) (lf 876621) (lf 132506789404901) (lf 14227767303)) (node (lf 486415151055273996) (lf 14698586323) (lf 69826438291503) (lf 13892911144)))) (node (node (node (node (lf 873787397950718084) (lf 125355869110316) (lf 873787397950718084) (lf 873787397950718084)) (lf 12819226791) (lf 52232641372183) (lf 132506789224625)) (node (node (lf 10805715085) (lf 15436636262) (lf 10805715085) (lf 10805715085)) (lf 12953428125) (lf 139103322218715) (lf 140204511707326)) (node (node (lf 1319069) (lf 136354877866086) (lf 1319069) (lf 1319069)) (lf 97926681079912863791333380) (lf 15772459235) (lf 3178833)) (node (lf 56628540153895) (lf 7315628109) (lf 9150634525732254580904) (lf 100065759117336))) (node (node (node (lf 1368199) (lf 125356540198966) (lf 1368199) (lf 1368199)) (lf 132503030849705) (lf 136903762043093) (lf 16779067602)) (node (node (lf 10537345171) (lf 136352864600136) (lf 10537345171) (lf 10537345171)) (lf 69823350956063) (lf 1826911) (lf 3162383)) (node (lf 14966579355) (lf 98531217821735768159698950) (lf 129757943210180) (lf 3309935)) (node (lf 26940786647049) (lf 1712335) (lf 59930565189677) (lf 139648178307096))) (node (node (node (lf 110512261177481) (lf 126456320278586) (lf 110512261177481) (lf 110512261177481)) (lf 3959840787) (lf 136904298930329) (lf 8255135803)) (node (node (lf 30238247673875) (lf 16644694136) (lf 30238247673875) (lf 30238247673875)) (lf 140200551866543) (lf 140202833862815) (lf 3277089)) (node (lf 123705863954585) (lf 114912455614661) (lf 1071983720075411622) (lf 12483354682)) (node (lf 102815948431523) (lf 132505178546321) (lf 132507057823917) (lf 1966236))) (node (node (node (lf 1433745) (lf 136352327729216) (lf 1433745) (lf 1433745)) (lf 549473243359494170) (lf 14967070875) (lf 8389492828)) (node (node (lf 7895918115861830975622) (lf 16107880534) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 565315) (lf 123710025179297) (lf 3277119)) (node (lf 15235080355) (lf 12175328519692063703106) (lf 136905372803303) (lf 15033171975)) (node (lf 3288719403) (lf 14698569875) (lf 140203907735787) (lf 125355600674856)))) (node (node (node (node (lf 2483134469) (lf 138550008840236) (lf 2483134469) (lf 2483134469)) (lf 26941189365801) (lf 51682885550102) (lf 1085498367650955440)) (node (node (lf 14026940553) (lf 16644595832) (lf 14026940553) (lf 14026940553)) (lf 2072733) (lf 123709890928845) (lf 3187075)) (node (node (lf 2214846487) (lf 17047617662) (lf 2214846487) (lf 2214846487)) (lf 125908377215173) (lf 8634112179769926238370) (lf 3195229)) (node (lf 100616656707747) (lf 14832771277) (lf 7315742763) (lf 13087473688))) (node (node (node (lf 40134925950981) (lf 138550679928886) (lf 40134925950981) (lf 40134925950981)) (lf 132504104607917) (lf 123709622509721) (lf 2040024)) (node (node (lf 1745043) (lf 14228774996) (lf 1745043) (lf 1745043)) (lf 69823216705567) (lf 69825498701911) (lf 3293455)) (node (lf 1318945) (lf 8486466157489704943750) (lf 61029808136231) (lf 3219847)) (node (lf 468400752277356552) (lf 1712209) (lf 59930162339885) (lf 12483526714))) (node (node (node (lf 7379454313395251101828) (lf 139650460008506) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 34088551858198) (lf 9150562459341049888920) (lf 16980598971)) (node (node (lf 47832447000599) (lf 17047347326) (lf 47832447000599) (lf 47832447000599)) (lf 7084410014100092207262) (lf 9371954918371161129118) (lf 3211559)) (node (lf 106113677861009) (lf 8560262142083443769540) (lf 57731273498665) (lf 1597447)) (node (lf 1417261) (lf 5839167571) (lf 139104127590605) (lf 94569274638376))) (node (node (node (lf 1695919) (lf 13423370312) (lf 1695919) (lf 1695919)) (lf 12819325099) (lf 1810525) (lf 69827243663455)) (node (node (lf 1677901832) (lf 125359358771296) (lf 1677901832) (lf 1677901832)) (lf 1614019) (lf 8302034753247350751392) (lf 3195205)) (node (lf 55528088969251) (lf 1925325) (lf 128108608430249) (lf 15435874311)) (node (lf 3154468903) (lf 50583239802948) (lf 140203773485287) (lf 139649252048936))))))
set_option maxRecDepth 524288 in
private def p2478461 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x137219fc301067d0cee180833a8c0f0ef4303433d86020cf2030c03300c1085610a8a9892ff00d44bf4ae7859a0bca572ca830ce52b8e269850095c30ce42a74a0187be037c20d46bd8d7a01ca002c00514021b0a56fc6650d391a8635080049343122433740a18142268256ec6310aa12b6e323866e8e6b03c4135424189a60f4c21d84fc8467090411980808e1b044c13d46cd860e0ffa351c113000a1a8c36646f186ee17c4386873f0e611b5e37887350dad2b66079826a95af03bc2174ad5806a00dc1334a9f909a2a7a569c5f70d2d0e7e1cf83a70c392b462eb8536959f0b1c34d4acd8b661872565c5f90c352b265648072829b01cc0a68ac98d6e1cf43694ac78bfe1a5a36dc73f0db52b1619c842e8d7b1cd435e4abd882e1512503c5f9140e2a3a55bc85310be12fc4284975956e2af2196c2ff0659211e42389750f7d2b0e2bc85f90c3d2766269843b13b21a6255ac3d315692b061ef83fe957f0ef41dc8554939709ac13480eb13952af630f8621074e16a41c5497d81aa106a165c5e912f90b2616582c901012aee183835e95730ef41dd882f0fde233c34d82a514652ade17f830106bd2ad62ac85630c3217e4439499b8486266a559c2db05ba0202558c053014d2abe1de83b70c3d2ab63398aab8c4a0ffa554c3df08392a9e2de890c896b160c29744b1896a0df42584aa580a20722551c6470ce52a8628a8a8e953f1d5c0404a9d81aa12dc2154a9b8a2a145c3034a998b5e076a54bc3e50972106254ac6470d112a4e31484188e031cec3804a9183f20972358c73b0d612a3e2fc854e89bf10b421783f309bd2a362c786428e2b1c541bb4a8b878a0d4a4cfc26d04d6085c4cf4a8989121002543c58d150b114c3214a838c4a1002540c0db01ae253a531c30b14c529fe2d9853494fb10f431f4a7b833e262a53cc0df04bd29de19885448d731ae40394a758a161502539c8ef14e3033c3ee4a6f834e09a2536c56f0a6129ae12782a7146529a632c8a648e1f1c3c1bb4a6781861f72532c29f0fb9298e285852694c303bc2164a5f831a06e252ec14901f9296e2958a598c52100a52bc30b132d2956185840694a70a941344a51888a18fa527c5870c75293602281029497115c31f4a4981de09aa523c5750a61291625b85028217042c0e14a438b221882520c19f04d128fe1918534947b060c0df47118e461a9e1bb86a70e2128ee02280fe929718c428b894b0cf528e61908532946f19d43118528943b28740e485310a660e940128328946b145419c85730aa528ce0cb825c946315d40e24a2f805a00bc1304a2d8a52188c3384a2b8abe065c0dc4a29832e15940dd4a278b0218f2512c15f04860bca511c07305861af439a86f69443032c3c84a1f8a2a0c7c2b98532943b0c942994a1b8bf2187c11c82d109ae1a6a50cc5d90c31285e2fb8a158b921862509c0eb0101284606587cc941f04fc1744a0d85660b9a505c3ef0825282611b8080940f18c434b4239849208e40404a0587ae0202385c0a1041e020234fc69f0e160dda501c50b0a51280639f86a093ff0cfc2bf833a82d7191c338416982d201d40b549fd8b36168429349fb87be106a4fcc351011a0d324fbc50b0a8527d6329827493e7189c34449f18bfa08dc30f41cb8432083c0e549ef857a097a4f6c0c30f7127ae18f852e880b0f84242840493d30a4c3c849e78f4e2796067879093c7146429849e18e1a0dda4efc2d705b202024eec4d30d31276e15e887a93b318cc21549d7897e1a224eac2d504d5274e0f481ef0b3e07524e8c58d0c75273e1e984550a0d273616782d10101272e0d180809393116432149c78a2a14ba4e2c5e10a61270e2d989c188fe19ea4dfc2dd04d526f61d283a30cf526ee2fe80809373196433d49b78bf21a5a383c7350e0d26d6332828093670ce421649b18c8e26be2de8670935b189433949ab833e09b24d4c50b0ab614aa4d3c2cd0d2d269600b89a385fe0c041b2499d834626724d0c20d133f04bc040499d8592099a4cdc235010126661b38365073a0cb24cbc3df08051b2e39f86ca8dcf1cfc3734887910e005a4cac8470eae005a374c6cf0e6a1ba24c9c58b039104de09b8114932310dc31f498f857a1a224c6c07306ee1ae439f870c931709a4136813901ed26262c0863a930f15c431e498585261f1a4c1c3ed0859260628a85750aa125fe09980b501e925f625b868492f70fbc31b4979832e150a4bbc14905d925d62538499071525ce1f684288c1b1844306853092e309140aa82f292df01cc02586b70e7a1ab24b6c5430c560982360c7090d5701cc35586c092d70b44122808100a607324b4c3070805259e2eb853092cb25443f5496382920ba24b0c4510c7d257e06187c692bb0f64281495b819e1f1a4acc29f0f8d255e2858955830a14a24a9c585048e073404f862092a3163c31e494f800a01cc350873f0d711a9600286a38d4a1a8a4a6c3f30861252e24b84a5071525262e98530928f01d403b82de928b00141bb86a30e761c3a4a1c3df080125062d985308d53001435586a8927f1934338493d811e24ee039822d0d6e1cf4377493982b6054c04049378af6069c0e5493590922154427893386160ffa1c3c387002d24c60cb8543125f18ac12e492d81be1072495c0e309820ac4494c41b0c5a097a493c31f0825) (q (ReplayFast.packedGroup 6 0x2e261d783b309dd2bd60a48b5516fe1adc35c86bd0d761bf438b87290d8e2bd45c28b890caa1c4a57ac62d07be0f8c07382a715e92e265aa8b7f08062e1438983c7062e13bc28684cd0c5e036412a86a4970f00f401081be970b10041c9840297071a9c391849097032dd435b86bd0e3a1ca426483df132e10041c9849095ef00f457b4b7f85f60bdc2014b7d82820aac1744b7b84460aa41734b538ca62dbc5a980fc96f308ac0a282ec96ef050409480fc96eb0f84232840096e70f7c1f18005800a039a5a9c65302522d4a5b8c6b70d721bf435083e30802100c1c9831696df0484091868896db2b240a84b6b876a0ecc3424b6985f60bf4317452382fe061c35083e30c5e148c201489f913e2d9e5b087fc8e771fbc39d4b658bd215425b1c29d0fbd2d8614f87b896bf0ab4344473b80160054009873a913f227c47687b5124224745ac887916b622e4022863d0c7e15642c08577122224641858afd120e10f447d8b5d86620d425adc58d0c792bc6578881e96b30a4c3ed4b5781aa0a94135489f913e2c1a5aac3e1090210025a9c2bf0d1112d618d84b496a314a40dc8509031a15425a7c03b02052d3645187d88f03002c3c041ef853e1f320e8c1ef03d6018c0e8869f0d652d2e0c680d504e12c264348b0895df002c5774b49805a00ac07f4b41856a0adc35d489f913e2d025a2c3c70d3e1c5a5a0caed16162cac31f863d16820a7414f8b4508a62cfc2ac87c7168f011459a4b4588ba2d0e2c687d6968318fc21e829d053e2cb41778b3f844a1eea59ec0450f8d2cee0a482ee9673194c15689d6966f1eec3ea89570fa52cd60de818d04da035407f4b3384d209b409c8b31816603da597c30b06a92cb60a487d096570a7c3de4b29905e005400580130ec52c9e14f87d6964b0a7c3df4b238ca6275a590c8f3030a204a58fc5150ae214c258ec0110012034a2c3c58716092c6e06a8a5c96170a7c3c8489f913e2c2c5894b198d761c1419a4b178a16151258ac56b0616296a589c87905262782579c00b15e52bae0058aea84fb01cc35e86eb0d9e074c089827c962312ec261898c961f040c07e804114392c2e44f8b0a95f7203c40d85d900162bea586c0130e792bb614f8aec96170a7c4f04b09802a004c0058760960f0a7c3ec48a3819a02f43b346e982261ba40e9489f91462174578889f103d2c16220863a95e30a6c3ed48a391460a845784b03817a1d7a580c42f085600e41f983f5002a0c0a578caf111470a7c4514aff8aee18f257ec14914992bee00980150e552be611282e6914709644514af7857a093c4f78af595020972579c01500262652578c29d0fb52bbe00a80130e7d1e0600a87809503064c5404aed852a1f02443c2b9110d228e45189e095d7005400987669503063c50e4a2b830a28aa4ffc29510e127863e089b5852a1f6a4b5c18f02fa06ea451c7bd0f761efc3dc889f844a226e15382e6912f14cc2988893874a0ca2447c5770c75222e0c281be910f093c0c9825c910717fc2a7487f91fe15a43fa486387b2141a414c3d90c4120263238a9505d20b9c339812308ca132404787e98d561cb23e2c5170c6d1e7e16a89b48f0b0134053478180261d7a3bec4bf15291de6167896a802f1e1400b47758ef221fa3b6c78d10c51dae3a1879e8ecf1e2441447638ea620223b0c75b0fd11d7e3b888868e9f1dd43e2474b8f021d7a39fc7470e7d1cf63be873c8e771d2c39d472b8e9e1caa38fc7670e3d1c6e1dc89fe87171db41c546fb8ed61c6a014c0290df50c0601c830085eb1d8417a433f87720cfa19dc3b906750cf61dc833c866f0ec419b433587620cd2199c3b106650cde17c8336866b0be419a433385f20cca1c5c7630715005600a838a8017002c1c5401380260e2a00bc89b002d21fe447801690c7228c00b479f8f3e005a414c89f002d202641480168fd3218c00b47c59116005a3afc897002d1cfe3e280168e7b224c00b473b8fd2005a395c809002d1c7e43f80168e37220c00b46fb8ebe005a1c2c385002d0c06180801685eb0bd400b43038606005a1bdc37b002d0bfe17f8016860b0c1400b46ed8df61bb2372c6fb0dc91b6637d86d88da31bec36846c98df61b221f5c72b07d50dde395837680e71cac03946e18e761b82362c73b0d891c1639d87048e271cfc4f046a18e7e1a8237fc73f0e3d1afe39f86fe8d6b1cfc35a46b78e7a1ada1f5c71b07d50dde389837680e71afc03946b78d6e01ca35dc6bb00e525d65578974943b00b454049a380162872378c3b50de126664d1899895d3157c4ab496f805625ba4a5c30512952b7e0b189ce908f21344234a038ab6280a4ffc30113fd27be12789ee932701644c9419b805e066a0cec02f03390fae17d83ea8be70ed42f943c7875e0f1a18bc2f7062d17c61da85f0899b0ecc26644c987661322265c3b309950c6617b8318862b0bdc18a404b8056012a024c02b0091011e0158046866f00c419b433580620cd2199c03106650f261d783c881cf00b407340e5805a039254dc3bd15352a6616a8ade8e170ef4385432985fe0ca202fc03300bd016e019805a80bb00cc02e43db876e0f6a07bc03501ed03d601a80f4835f00dc0d74605877a18120d6c037035906c601b81b087f30c0c1fc432785fe0c9a195c2ff0655147e182851e89c30eec27044dd8776) (ReplayFast.packedGroup 6 0x3cc4dd40e785562fac17440b181ce2f64073801310d62df43b788bd17422dec35b86b30c9a19c433983970d7222140a881b50b7208944c682ef08ce11ac29180b103d21a82058c257016209ec07d81e5037d143e0668b02836b23944358b7d0ede22f45d08b7b00e61cbc2d983970b8a0dd42cd859d0ede22f45d08b7d16f61af4391848f02920bbc08181b5008a22ac578854311cd05463b788bd00e61bac35d8397110a19342da85bd131a119c235815104aa143c317415183a609e413d82570d4a00f45f78bca81cf004c0a8864d0ce62fdc49f85b305c619342448485091a0a442dc80e711a21f245f988c881cf2dfc5a480e697f7095c1f1862e97f308140fe81b897ef24fc2de829097eb062c0dd4beb823a09da5dfc11f01fd1b660fe86f08d9f093c06d8bbe8d5318a42a24151802619340a88672839f17dc330869482a3004c5f585b30c9a1224242848d0d9e16f42dc8bf510ce21843ac80e78e2a039c0a88041044e2f0c0df81e503061aa412b827b015603fa073c71501ce047c090811d01fe09e413b803d039e095c35441518e2a1b640a880e7820603f452680e697eb2e845bd8b7d147a2a0446887c917e72fcc05e80cd0df52fce1d883af0a3214d429883070b060d3445346c98b361b225f8c3b50d922372367c01317d61b3c5ba4bed8e1e143c35246cf891a12143268ba116f62df45f6829b0f921f0c3678b8697db1234242864d101a201c3678a44970f1d143e1898c8d9f16742cf8b490d761af43678bed080618bc12a82570d4a044c01e8b8704f22fbe172810297db18b41f1870c97d724fc0094be984b606f25f3ca830cdd2f96401829b0f7d2f8e1128b3a97c32f745efc98d02820adc1744bdd84460ad41734a5b8626061c52d4bdb89122a8a5ecc2930f992f5e4088bd585361f325e9c6f3045d2f462e283770e5d2f3e0478102978f1e3c452898c97831ddc446898c974b05141774b9f90420a6c3ee4b8b8fae0a6c40d47118fa20a6c40a46c9855a1a1a1cdc711091d0c5e5ba829185260a443dd40e7807a2dfc38a869f0d921bf418b8403132e18b41f1839b01ce049c092c12504ed0e6e020803d07360aec15c898c96ef1f4405e80cd0ee92dd6402829b0f812d9e1d783b309d52cbe17d82f707fd2bde5c38316945f28bc3a84af58a1e2e92578c5150ae614c2540cb4916fe2632522c80d0e9a201c4c64a3d919222443bd898c8027004c5b349b7855a0ba244fc3f30c6d1c7614a87fc8027227c4db88ed0f6a217400985590ad215b42b18911117224645898515123a1c740a08a3d11f60ce45478b53124928f606e80fc8e3b145448e8bc7172e247446c878b124a2a3c197833911f60f7c57a890707a6291420c4013936e004c589471989221a94291c03d147912460be818f03710e6e12e8a8104bd05be0a286ba802726dc476891d0f6a21743c68ba100262ddc155814117162d4c57c8a4d01fa040c10e8925103e1f6c45c80dd036e06d40b789110b06259c05e80cd0a320c120b7c8fb149a296c188816f09de241c59784d30a0505be45c83bf078e2b0c38c89190e0a142c1998544802726dc476891d0f6a217446c88a10f16004c32982ad0d121a1c25b816f0446081429181bd120e011428183d3117105be32982ad0d122dd43438ba10d7a2e04363814914ba2ce45cf810315ee039a009c9b711da1ed442e891d11b21e2c57a801316f605ba1b7c5190a6905be47687b511b222843c5836f073605ba1b7c36f07370894578436f974223643c586b70d66228417387db054a0a9c14d883f0736207a13ec583065105be01e800100062e8435586570d6e1c745c381bf0806265c20381830c5a0f84248816f06de09f21cdc1e917822dc20f4c17d039e07ac0f4839b00c5004e3c588d910ba2bd4483892517422cbc28184d311f6265c1898b7b00252cbe1df83d311720114597401391b222843c586ab0d761ae4384865700262c5445c83d30a0612dc26988fb07be10644fd80d9066a1a9428582550c5d2bd65d0814914ba2934081803d15ea088c2914bcd89a62574559869a979700f40c381be8caf189432a8657170a1c525e4c0cd0ed92f1e4b3881e978b05041744bc3837e05b40de4b8b85560504176452382922e2a009c17f0026148a5e0c04514762d2e5a581bc977f0aec12f4bbd859a09a25ddc2cd04d52ee635483e30805004e12b86a48017236c00a800b00261db25dbc4b70d111e0645f8780976b2e5c3ca49b7913e26dc5924bb3860e14d25ccc5d30cf526de5cc89b6961b2ebc5864bb1844e06fa5d6c3cf0a0517962ed85e517592ebe2e985df175b234c00a800b0026005a586c90d1196176400a800b16192eae1e98502936f29a433d829f136e15a459bc7d70ba61f4a4dbca690cf62bb42d9829f053a29a43ee8b8f0fae2be42e982a5136e2cda5d4c225171d2e9e06a826a974b05fc2944995817a03344ca4ba3824e03f25d0c041028a040a5cfc25707c618bc2008b850b42139438982ed0456088c35c4b9d96ea10045c1cb851705006e0dc801b03792e6e05e80cd0ed52e665c78aed172f0ab457c4b95808a06ea5b4cb69049e209a5c9c5130a892e46016802b020105be5a482a705521ae435e86cb0d8e044c073827b01fe00f4350816f02e206e25c7c29d053e1eea5c6c303060a18da5c5c2a905d9))) (q (ReplayFast.packedGroup 6 0x2114425819710b216342c0884910aa01146248b7904ba098c0dd81bd04a2094c06d81870446253a625c21d0c393126421804509ce208c0cb8755108a212c15882af037606f40c3817f0456287435c8b1f04c1311e15282e6988b0e3c4c649c9890619da421c843109227242c6885893931e6442189c9109116262c486409887163c42c4c418906192c3394c3f8ce619c41cb84830e1d210e3cc884314a2214260fc2e705de2fbc157814b1319301e1158c1e926b0c2c1a648438c7e115c4298451109e2c9442e83410912210c49a8854956f130425c898c926b289c42c48438a42301a273c63d0c7e21642c685771092215c49a884309ce1e644b0844508ae213c42883df06622aa420c80d517762ada273c63d10b215dc42b8a2710aa163442489510fc618fc2ac804509ce214c53e844910a2213c61ec33118770c2c1a844e790b2289c42a863d0aee215c2c6884912a21f8c2ac863f164a21742738851086e213c608c48914a9139e28588490662139c2a2493590b224d442789610f3230445f244e7831a139c61cc0d504d924d6592885d10b218f42c6863f18721e64222845710a2214c1ef84891269291625b8a44987321644a887e30c7a163442480450ab22cd41128be4986f11344e84c35859a08e4308869b027626fa619c12d04d530c62c4863c985f0ad415b898c985b0f742004c2b90ae15dc42c4c2988fe19ca49ac9610c7a160449a44e7808a15941988353008a0cc42734c2782920402612c42d085204ec05980f489bf10bc26f813d15b1308e35b86b300c5306e3278c1a98430f7c20c4c1f82960bba60ec3ed0825306e328898c9833030c3df4c1781aa10ba60ac6290a81032606483009827037c53c862d0835304631f89510c7a11343f185590b022124022822511162152607c6210c32083c3034c0d8b1a2c12605c58d1391302619885408afb15f431e44e78202139c20f4c0787be0fec49a4c05889218fa601c6590c6d30064278bff819e1efa5fec3a30a6d2916522869497e716144a44bf19046193441f4bef85622fae0a182e88b27164c3204be1842e086434b42118d421c0c19941db842205d40ed4a09848e28225e6c63b0aee163419e4bcb831a294a5e0c7050e1d1b062a18541032a1b0254ec0fd153a13b2360c6c106652ee609680f486d30f4c1b44bab8c4e1a1a509c2c904d209ac0d58a12836b16dc0da40dd87ca0f9c4a240d981ba03644a74b1f84a2094c35046af862a1afc3574b0389a625ca13dc27b10851806300869695ef065c0de4ab58c8e29661598688948b17a42a04a1b8b7a25522b8c43d0c75108e2fc857108461a6a48ac5270c520ffa449c51912cd21fe1e984530a0d1b4613b80ab0b3f09d413b859f02261b4438a4763890a19ca2b8c5710a2a154c2a78603035a002458f88930a651cae05e872a8e8f1f54066887e8b431ef4066876287ef168431742b994b2149a100c2bb05721aea058c013016215642b4856d0ac60804427879910aa215c42c85151092212c422875512ce200c1fb8489090a12343df88530e8e217c48a82931085245632386710b7207a23a3c3d3109a17e45d5861909a217542e38af287ef14541fb885f12822b6a1fbc515151e0ce44288ac1060e14ca165c3f70c6d080605885630ada15a42ac82010f4e239445588e711d214544b38bd9102221ac48a8be311c5080605885630ada15a42ac82010f5a1e843d787b10a2a259c3ca89e905961e6a100c0130c9a02c42b1856d0ab226ec10082930fa21f5c3a387cb0f8e1f541e98bab143619c425b87dd0b661a142f48618922b20444358915172e23ba48acaf7175617542e384d10f011d0e1ab861885970b2c2fc8a8f065e0ce43d483df08322be425b86c9854a1a6a165cb970f6d080600980b10c9a080433985690ada158c48a8489090a123449f85b30c9a15b42ac87430d92219443d886f07a62eac16586188d9319345d08b7b16fa2fc43648b970b722f1a364ca450d9220823a1c5b30ac615b42b485590e862ad45d08b7b16fa2c0c57b8819119a1dfc44a85b913192c0e40a85b915e12ad62b68865156a21ba57bc5150bf2154430c861b07b2082c1254af1918a2f0248ac90d116a245449f85b315e126ee32686ed891219ca100c5690ada158c326855903be19cc3388489090a12342d982010dda26ec46488910e862f4436489129377259c56885150a32009c43fc7d5017a1d2a3a1c5591162242c43f83d30bf21862376c87110e6171628a89668403243445a8af1122902c6058820104f70a4c3df420181621e644278013108609ec31286490c9617145d0884b108a1d5433b848d0f7e1a7c14d86b30401171633684008403200c11282ef05ce148c0a08063131a08040f6427b81621e6442788431742212c4228755002619cc3388485091a1efc14d8803044a16e42de82ef05ce148c34f871502821bf44c68203037a06e4022817d15ee2ee20f4cba117c106d62868954823b094c31740b1802602c44f4811c82a3047c09484ec823b1e9c3cd864d0ce6123424284890f2219c43d8811d0b720a6c3ca411d96f61e8c3ce87150dda054415580e715f20ba412a81d3023a09e20a8c7a30f3a1c4c39287ab16f61d044c6808304560bbc1738089054a0ab40de87b7099606340a882a70f2d05463d2874304e203544fd87a9179a) (q (ReplayFast.packedGroup 6 0x33a62448ce8959f0eec1de8ace961f2c3c3d24ceb84a6035c1304b0f91020eb45874ce9917e033c5774ce781862bba66ac24f19a9339606187a499c70574254850285a73284169808099c3114c21e833a83af075c28e81a902f5337e0d4826899bb1fc4472856911d5336e06a80fc99af037c2644a3f8bc628fa2e7c5cf19ad336606f8cc099af178c00a4a8b80862a2a66ac2bd04b90e8630f83a10c35334e19e843099a3171c2fb861c999f1a241038684999b01cc39b4ccb8c621a62664c5bd0ce92b4e3308ad284fb14d429883a304f9331e2e38530998b244c15988369987122c33b4cc1808a040265fc1a9197b1474301cca104d205ec10982e0835b15542a786310a3a269c30181ac997717542e3800a95932b240a74cb9896e2a6265bc2870fb532d628581970abe1512659c9f31465222e2b5888a96cb06345b24c598bba172c0054b9d96fe2e725b9c2fb16e52f1e33286610cc62bca5b8cb7f16e12e061d98b80973b0ecc5ce4571805615c255bc3b3156d063e017818e81b300b406c4b1187662c4206ec2fb01b92dce0168b72970f23745e34aa58f922e1a4cfcc93133d268e55289a294f7003c53d4c3385ba30ca02dc58d00b52f3601c8bcc975f192c3b14a638aba298a536c51514d912d62ea84b495f7174457d4b9b8af23162287c0cf0a1d17960618b9a8ba317442f245cd8b9a2eba441c51b11052bce4268af295d7235c575435d80720d7238dc0390e350cfe01c833e867b00e419e485b8136216a2b8c041007a15c2658c50b0aba0c2c2954caf8c4a19c2421c197108532b624a849f0029305660a841c954b162c552498b9926262a19dc03906750176631805d03910b4e0d182d304d132ae121804d03990ae618582b894f7004453d4a8598c62a12654c3c5029613c253bc50b14ed329e5768878994b12fc4eb86250831328e1988b178aba2c5a542ca8503913286136813904d1327e0138328993b034439f4c9b8cca0b5434b47cb819e1f2a64cc13b1661325e24c847c992b02fc068876a992700d401b826c9923033c3e94c8f816a1e7a126c1c518c60932646c1a305b609a2645c0cf0fad1aa6354841c8267069c13640b5816a04ca2a4c50b0c8e263435d85b50bd6169c370854902e2066a644c2b50bde1a1a643c50f0f9932163ed878d017a033453d876c8ee31f343b880bd14f6143a641c717078d320619c836498ff104c05f82fe98fb21bc14987d08ec31d8405e87c098f70b3c63cc5fd0d2d31de1de83bb0d2931d614987dc98e716a43034c71819e1f02637c2930fa531b606787bc98d701640e64c6980ae0732099c13301ed319e26886630d3131960d4826c80bf017c088432d80460442012c0250659318e0e2809d03910d761ae833a95df1f2c5774c61866212fc2a086230d09227e331889e98bf0e143a78301006a25325f6c6490b6a19c2286c50d17d9260e121823505920204137c0eb04dd10e60778439130531762fb89a68c07180c167869698b703ac08845c58ade171262cc5f50a362b8262bc245038931562fa851b0aa1314e1e9861e940b2b0c6158a0498a304fc07e4c4d803a0c62550c56f1541310e2698694985717e434a813d0d2d3006046808909dd2ffe354841896f3187434d83d909ae0202547c18d03851bbe15782b10d561adc3778a8f0906122c38a822d160b19242dc8670951f1adc37786730cee1924325898d0b8208b204dc09b0c792a16011805c8137026c62187e2935b12244d68a88929f1c9426541938906122c389418f8326063c4a74a078616100a04dc09b04f5210e06f8331083a18b413044e78aee281a211c4d3085210bc31983f501ea04e434c409b98021d5442584e71046026c15882af17fe1aac3848b2510ba210c5bc842310922a144298a8f160a037c1308197066a2aa25ffc8430082139c5bc84231092208c5428853029218ec220885101be0402582cb0510a12a3e3168a8881372ffc427809b065e108c4248b791086139c411863b088221441ef892c8137026c4288b7908462c14424487f891213b204dc09b10be139c411884301be2de4131818d032e215c2aa85f910b115c658f86b88137210c211884916f206cc07c857110b2016e22983d306be0d9c012805b0136027443f850508e225d22b8cb2510ba191c4eb88528847139c4218b7910460d0421188590ae221443ab833b1856313442b8b2510ba2a3c42f864701be31442aa85e90d0d31460c68262951f06cc2738c4d10ae281e2fc8a07151e155428e82170359313642184e71046037c624c19704c530ae42184e71046037c02282e502013096316841c8ae32ffc2b8499587da10dc612457188460894401885916f215c442987bf1856224c4ca4c2b964a2174427848914aa21520bfc5b502fe2512211c84306822de40d98c490aca15ac42c885710aa31342b88853185625dc2738823054a0acc42f84230c7530ae5bc8341189221642b288570ad621546158c4d8a2a139c4118b2510ba1d5c19d8aa10a9e217c2f4864705661a1a624c4e71046313442180451891313e1988aa8989b2164421804506822de42738823164a21743ab8c4d067606f40c6819710ae15542f485f910be191c3434c4d90862de42b8897710a530ae5bc84370c752de65bc8c2a989306f412d80fe97d32fa40804b798ab2210c27388230eaa) (ReplayFast.packedGroup 6 0x1cf249bc8c3126d029630c80a50c352b6604088a915b1320664988a9105d07260cf81c88f8b1f141914c77854a17a462cc4b70d35314e64988a904d209ac0d580eb0101015602a80808db3166c36c471b8b22314a2ffc5f90af617fa2abc5570e36154224fc495093d2b762bd85f90aa917fe56e8c428a3717fc28d855698970b544ee4af58cc21f12255c4ab15e912be1c9834c893b0fec257849c91b70c8c299449f893e10cc46d85d1075a0c044b94c35875a005a5bcc3f308f92c3e21d8504959f12945674b018ba20eb400a874e95eb0eb42e880150ee92b7e2b6856911610c8e192832307160eb400a82fe959f177c4dc4abf8b6629b255cc5190c6d2ace19c85f90af206b254cc5f91885284e1af86210c3200e43854a098352262a502c5f90af2186238fc0150e3d277e01a80390859273645486990d2e136c4e5c5fd0101268e18e8500933f0b3434c842504d5266e47184a90f99260e093810084cf0634152826683a3118c0e849578bf215424a5c661001524e639684cc8f4b13c423284cc85a70fb43d2407980f20b4a46fc0791335173e03c85ce91b701e465648d780f2260a469c0791409137e03c84de919f01e461a48cb80f22de2463c0791425230e03c8a08917f01e4580401580f20052164c0790591028603c80a0915301e4559488180f2277a434c079139920be03c89ca846701e4119480f80f2267a11cc07904711fbe03c894a8ef301e43bc408180f2020218ec07912710146028831d190101762ba805c8f97009c209405d8a2a268c02e447588ea18da3d2c435124d1da64908907087a23ea256c4ed072213ba24ec8ed0fb612b424e800a895f12bc24d84ab15dd17460668aee8a5b00ec0de442181c21a821dec47f12850eee127825c876f033c15143ad817a2bba1c1c28310b50e06232867286f3142c50d41e987be12fc03fc331083101f606a841e80f30ef41db807911a6186403f81e911b601f41db8079077a234c30e821d07020e0c1bc8cf311be0eb41c08383076e0eec1bc82ad05da04fc676850280fb231c03f8421029201f2210c07911a60edc1de83b998960bba1d6c28915e507a603f81e9105e22043b483ad0772237c32382b3141a1a24343816b15460ba42cd81fd072e11945b7808f131907a603f8a9911a60e041c1837903d21fbc2c288cb135e340440741e9953222043b483ad07020e0c1bc86710ce60e5c1dc88df0f9622fc2428aef0536203c58281e919c90ee603c88d3076e0eec1de861d0d360874623418782961aaa0aec5bd140501fe434838107060de4678407d8f4a0e041c1837919cd01e646983810b6633bc0d9807900fa175c2e6856f101e236c03f886902d619c446f8a990ba101fe1128cf480fb01e403e8cef119601fc4348187101e06140ae418791a616cc1c0842082bb235c46585590b660ee41de82251406233c0dc8955031a14242ab407f9196234c03c855900fa33bc2d9838107060edc1dd837902ba2bec0c3807f11be255c46785790a5a338c577452d830a22a452f88bf11021da41dc83bd118e06d44aa852d0a1218a41848557031a06e40dd821f044e01141a28b110f4a106421c88c2909b06145014187919606142ac88d7105e33cc46f884d030e22a42bc8cfa830f232c52f8187117d297e185852c909b06142ac83b907760ef44638a03119e15e44aa852d1152142431586230c520c2c2ab884d117e0634461826107da035421841878942061a426c4bf13ae106c20c825b068a06ea0aec07d11a616cc677807911b6297c41783b907760ef40ae8aaf11be2b3c34d884d054a31dc127825d0c6206342ab4aaf8b6605aa0c3c3b7077613f42818433089604fc4618cd90f4905762ac88cb15ea235c41781b3119e165c28581971406150c0c385d111be191c1c0838306f205743378ce9118d17464178acf1572093c426415d876e0eec32385ef0cde11fc2818adf027e2c3a03fc3bb077a33fa03cc07d11ae33bc469807902ba232c2d983b7077a187c10e823f101e061403f85d1119d01fe465880f030a15a403f45d19406232a0aec07d11ae33bc03c85b311a60e040ae84218ba2108462c4a5f953219c2210c38107060de4338864d050a2bca0aec869119615a42d9880f030a089450188cf00ff297c55f407999de06cc2d988d3070201fc03c85d70b9a236c210815d11be2b3c49f884c80fb234c03e8a27119510861258aae80fb33bc0d988d3070201fc03e838306f2148468185e71a0a15dc6798d070c7e0a2414a867905c209ac13481af002205dc31b842108120fe2683c577119e203c6838225052a21a2683c82f1456203a682c52107060de42f381b300fe01e41db83bd0c3e0a541254cef99de340e1c0838306f2340614d8aee95330e041c183bb06f20ef4326864715e62a6446f4cff859a1a6a677ccef0fdd33f611486ee99f7280c4674cf984522632678c29315dd33be469838306f233c44348cef052a179a678c8d30b660e041c18cf111962c3465d858519f133c61c183790a4233c42f34cf9955e087467a4c578b0a315a67bc713044208a435c4cf587760ef4173816b054a1a6c46f4cf38cb231da678c37907020e0c14f8aee99db12a4577415d99da05744634cef8b0a0914557415d8c8e0e041c183b707760de4337847f15de05742814ced8c8e0e041c183790cde)))) (q (q (ReplayFast.packedGroup 6 0x200414587bc9a2707f43434d0f8b0220da686c2870f2133e667c881c963720fc58d826a9a0f29045a64cfb85161f6a5e4c0bd179133e614587d899ef1f6440e828b10b531966a0861c97071a24541c6250c9e19445c18a8298b705145c04c3d92a21f5a616c149136e1efa60fc28b1035305e05e80cd002d2d3e0458102869f0d3c1aa8561066d071e5a781c697ff08944454abb95760ffa5e0c59b0de12cfe14e82e7044a1e5257dc2ad157b0a243cc42038406150a547cb0519f10f861f083e302252a2631b847f185929de5f78cf7183d29d65f78b0519f2307a019c03314cd063e021818e94b308a417749f7853e1f42019c0331a61094e2b389fc806700cc1fd8a11018a00ca0a8c57b04a500ce6968151006634cc32f82b301f2137c6938a89091218b44fb425181861eea0a8caed04a205446978a8d164d252606380c30e7d05460f7815115d9094e28a89488383156c53a41518382094c128829d053e0acc17484e5027e0354088805902a127de1598a59098609744fb825e8987130c6834a5982960bb404984f0838307bc576829d04a6296422d83411a4a0acc25f81c11a1e1a2c4f9853f04b92966129844302a30acc07c80c302a213964f78d36832702e439f415185120ba43df815109ca064a0a8c2b309be054452c89f704ba18b42004a59829632a41768229101527de4cc84010c4a22bc34386c7040a1af24ccc3b507661a2a129c033165509461298d3081930acc2b1825101911ce62b2833117fd0f0e2f886f10e720f0c35542538196094a190c3210a6d22be1ef83e301c9203e2e48afa8eeb065c2b1854712da0cbc60b4767832e27da3a7c29d0f751d2e3298d368d872cfc3df465f81861ef2255c49b0955155e0cb8ca284a7030c3e080c304a61ee20c3c143030d094e0618cfb0186094a26fc02d005e098a129c25305662ea2129c0330f7909460cb8563196631244978abc81930acc0cb8a3319663124498825104a604a42f780e50d861b1c06486a086cb023c6a141c98bd206342aa41c1882a343468789d707620cd4327865117821c0c24387128327194c52c410985660ab44114107861626a2064c6bd0456006a01dcb050ce6064c35c403394ce042469480330c82030c2c787d6806734cc6948109019200cc0278053019600ec63281a7105e09b4650807901d2020465e8556807702e40848d290192016419e84df0076070408389051202238c45788f111fe156c61e410780b2014c0278033020e07246aa8767033e01e20e4c82f054a07243a5819f00f22c8c42b41c9897e356c4af4107809e1d3c08389aa838301640278033020e180c13683050382225a064cd290212032c0648c93034e328449b8903034e319413680d51a26349201bc0b906ca26644c981c9064200dc17f40c98192042469480b919261dd440789031a4a23a425f89fb16722f6c06a8859123a26ac32f480f8b22203a3bac0ef09be26ac6a540c9867a042469480b909be032448088e3115e23c41988aa901aa26ac3ba40c9821234a419e84df192603246928d3b116a12fc6ad891a8c07067c52085190c0609fc0bd40c98192203e0e688c3048e03ac4078c5a81931614064890b11ea239c52b88b2819316142ac80c91a4a030c3e38a7701d6328c4618a8e94ef09b40c68a768193243c4798d59116102ee05d80c89ab7158419882669a2712fc20d86251a2535662b08331097e099a6abc0590b1607241b383650642269407481110146203a6aacb3910b5354e1348d51831a328a1bcc8fb0fe623d447983791025353e06187d684cf01f413344df81de137a632c0ef09be31946a6c0b91a97031c1804d49850a207a694cd311a66032c6944d478a16157c50d4d45863e160c1af4d299a52030c67d4d299a52030c14e87b90f7e2e5c3dd4d29851234a46954d43812613ba6a0c3bf09e1342639885f28213342405c80c3018e04244d5873e8eeb031c3ba4d3f85d20b9c0478221159134f635086df033534ee06187d49a7302e4063874e9a6b1a243298d351a6f0a243df4d35952a1f6a133c4190c4a18a434482670a892ede1ee8625176e10c2684ca671a1234ce06187c09a133424698c0c30fa1342668489ec9a5f18e4144885b1672030c22287ce9a5b030c3e64d099a1234ae0618a109a133424694cbdb1a4f030c3ed4d2581861f3a684c0c31a4a10541448d089a4b030c3e780ef04d6348e1528ba997520b9a690c2e705d208ac5644d1f85f20bec44484bf083134760448ac89a371f5468cc3310f8d015601980549a2f174c2c185308aaf0c1410d85569a2b08941774cfb99f61f3259fc285167e0b9a32fcc930cbe02e40638b8c9a27069c52989d69a230adc5f54d0f897e308258cc3b11631343617c8ca51111342e016803115521dca5e0c4bf13ae329456084eb0c9e194419a838f178134263e78b390f7d341e0a184ec9a0b174c5364d0381861f62680c0cf11d533ee5ed87da99eb2f6c45c4cf397b61fc2678cccf0de21a12368c0b701821db2092c1250da132f60d38cbc941300445044cef817e03445c64ced804e14ca674c6610cc60052366c47f0d99339e1eb8ac2937f03ac4df48d7834e235a563c661158d1a7633184d90d390c96192853499cb057c0aa808099c7233c1794cd9877e0d52656c66309b21a520d2c1a501011cf62e883ad002a) (q (ReplayFast.packedGroup 6 0x257e06180b9018e1ee439f857b034e32f403ccc6300f1075e4af81d71a4d1dfe5e581b883af257c49e81d701861f5455f816a83af257c4fb84e303ae19f4171877f018602e40638cbf0e7d1dfe42b82ad16f61dfa0ebcd67136234ec06180b9018e1eec0eb873e92bf24f43d787b5192634743c9857b034e352a01bcd29006e349a133c5610ab622c201bcb611a5230644fb893d006e099c061816b0f7216cc2a4c585018e278c0c9426796c227dc29c8c8916d627b4530833f1a16008c4af856101861f3c2a48d62806f14e432387fd14c20cfc47d8023117215841988266804711542c88023006d30662b18d4917ba27dc2718b6b1aaa30640618cc49aab2f744fb84e3050a030c3dd822515f2345415282b7005606f40c682689a93191c6934c19855a3062018c031005e1512694c7b51a3a35243c94d0d855a34343cc4d1d8c8e1e443d1874113ee138c65a82ad050e1e62689c5bb0a4d340e1568b2497572eac53c4ced8ba200545c64ce199da225a541c11f16de189c12f477f93321dfc5418856998b26643a28a830f7d32ee4cc88030e9a2a0e329868906d30ba4173808f06d100de02c803694bf159c52f47678c8e2a0a1e1c3b5078500de06580368a1b0bf42864079992601e2058c1b3016115fe2af876680a315fc0284b1980622c6251fc519147d12ae25084aa983f174c65d4bcd99c22f3259ac05303852a3e01a80f3010128ae58f825e927b2cd4404c89911a21e0c51581b3183e131e323868713ee138c26382e703fa2022263caa3090a12343238a950d0e0b9c17484c703fa2a3c49e4c1f855a35d442c4bc185de05146174b8381860a143dd482f95aa20ba515ca2b12392e065c08b82945728ac32387f9113235bc3eb8ba115462f740b5848d090a307c5e08686983f22644688783055a30bc42c85b9183d32d66bd8688989f0a6c40e4bdf8fb20ab4143885a805700ac68e4b6180b61ecc02d8d02945728ac6b7891d0a42191c3fc878311a222643eb867116c216e42cd881b0d0e0a2c156885896c3191c3388ba115460e5c2428c2f15f22f4259acd270f6928ae6b7891d0c8e1fe43c188d1113224346448a2a964f12342dd866e9457191c3388aa317422fb42dd848517bd27162f087ef1389016e02d8c3100b628ac4a8890c945728ac4fb8a7d13ee016c1ee88b514ae23da1bcc2b30c8e28341748d1306f128ae4a8805a8b2705046aa43dd88a6164a02dc05b16c227dc1ee84530c7d0f764fb805b07ba28ac59343dd87ba016c59a89588e3f0eb42e8871e966b016c59a804517872ffc5c74b35853e1f4a40cc045044a2cd21eec3dd103128ae2c085d30fde14c240ccb0b00b51da61128a2a8213125c577405b93ee35e408483dd0f6a1ff402d88b90c7a1da42c089108ed30c2c2b580450c72138c57f89190c7e2d743b443dd949627da1bcc145127504266bc810906f1016e2298bcd00b50de631e85810fee26c46a641099af22bfc4fb8d79150e35e4513810884db0a6c40040d9844a148c5d08bc301b203fa084c26d06f2042440c83dd11921dec4858763106d0f7619e8c4f13ee10f41ee48199032242c45888f3108620da40cc819189f22cc453882b0eca1d8a40cca5711ea230441987730ec5042633e82b3021233144d88d2886f309b4627837887bb0c2c54a84b708520f74201437993ee18f42ac8a7d196a0de431e8559103230ea65acd7d15f2205a40cc63d0ab22064459850b14360a6c40548198c7a1564022830b13620a6c5ae881898771f1c3e98d1b008a30ea1bcc37905361f3a627c2ad01360a944fb826b14fa035414387cf07be346c20e426d9af2289c6bc8aff1af227dc5438d7904da27dc53e8c4f1a4a030c3de87d30faa346c65a4c4f8f5e1e5c3d687a10aae1ea21b4c123159109b64fb8a4b0f5e313c06a836904d905be0a0816e97932f243ed4d7f823e2b226bec29b0fa5335e32f8796996701140de47638566191c4fb84e317ba0ba45d081410d561cb43b18cb319ae31226bdcbdd05d2048c6904d798ff235d404d8d77855a1f5c14d8af9103535d614387d69adf353c3d8460385c6180c5a64a858b0a03e41a08d6f150935ce2c888c318d2068c0e24c698b22230c63480809ae30cfc1b14d6f833e2d326b6c2870fb135ae14d87d69a9b1f7c14d87b88cff340c3d942678c4619fc1334a6181de29844d58d4c94c310fc0778a61192626ac06380b9060535a62b08d251ab60cc46b486230cff19fc2a04d6993ee138c34385eb07be2e722a4c7d30f861f3c1858a630662131426385bb13f215226b3c0c30fa5359617c82fd0a81358e1ef807e9ac3069c649857b1a95357e2e987ef17e535261718d489a97328446181c49a9319f43c8829b0bca1e5430189b10f59313e5438a7d0f42313c3d44369831a1ec45438a7d144e1e843d48ca30f59008e011802706d135061448d4896370a1414387ba93ef2c6c4fb8b1b05c619f401987ab1a82352c40a888d0eee23143e8828710a62a8c246848505ce2df46aec221151d27d632389f503c619c26acc1fd127527de4fb89069aab051435c4d4b85361f425b2ccd516ca1a1a6a1c9e316ed350615688531a5f0a1c3e84b1b9a5e2c6c4b14d2f97b60b8c33e8033185b2c2c3da4b1b97b619f4171803305660ab41528b1b0f32217414f8c2c96370a2458d87b49a53) (ReplayFast.packedGroup 6 0xdc144829d176a1e6201bc7a30e82242c27187b50c8e32d2011c71b1ace1c6c01b874f12162a14407866b00b619f417180c30f7229844af87d5067e35a401187c6901f030c4e787c705ce089440749cf81860a743dd81851629203e1e9845505ce0ba410e813f139e141424b84b70d1617a4407861c950b353c38dc0370e9e242c3d687b100b60a2414e87990f2a194c34382e7172e17a410e87931ac21ebc083871b0f4126de2c8861e820f298c0f381068daf1a1c17382e903fa023c5b7822d845a1b5c0a74037950a096401b825903ae26dc49e4a858f6a1e8c3ce87410e9e242c2718a4f8c8e32d426349f5801a001c3b5474f8e9e0ab44fa80c31a6d27d657d874e93db00dc4dbc9ed1a75242e33e82e3006627dc3d341d7806e075a3a7c2b30e9e239449e88370f5a00dc0eb89ed1215262669687a691470acc15288ed107e00dc0eb88a28e9f0acc66b874f055a26244cacc9d109d262615982ad054a00dc0eb8b1b10ae29bc3f1474f85661d3c4c489b1107d262615982a5006e075c4d888a3923229bc3fe474f936223b20e4c851050e1f3a02dc05b160e0722301c59b17a1072602d874f0fb2072448d858311461d3c02d892100b6180c41e899510b6093c4c489f51419180e02d87d90392246c2c186031147228c40e460380b619f44db86030ff526de4c48af8932b016c6b6498980b62f7a3a7c05b121e016c3a789208f9729ec5a6474f80b61f6414d8d268e4f12fc60944ad895a320c27746418c6a14743e54217966601ec10b8587966209aa02dc587053e072402d84411686190202dc1c90e9e016a2c3c587131207242268a4e8b0f26240e4858700b71c9c02d88e111c62ce4648885a93132f5c0e4874f889a18fa393cc050e4d0ede0ef83b68e4f07245438cbe85db01145ff41c983922c1c176895119161c9c0e442ed8e9e0bb44c8898903922afc02d88e302920a7468a8810931329f4176474f80b60cde6a587f085db0cdc0e48abf0512216c393898905da1fcc59c87f485db033c59682ed044a1d3a4c4cc050e4d22de3e787bd10861f52404c0cf16591c9e02d81ee86f30cf44ca433783920ab4144885a8393072419b872706f2207467c892110121f642c288a39126228a1bcc1c906f220f445b8cf892ff10c44bf847c916f248455f82b311aa1e1c44e8baf0c8e0ba41738141028a088435585890ce11d8e2ea85368db305ac551839708ca1b62393c33703920de441e87fb0e4e207467c8abf124223543c387631012171448b472783921fec1bc883d05662be2264c4830b110de60e4833706f222dc39384c911d51c9e55f8921150a20222f6c16b15462c141cb839a86f307241bc885b0ff61f645cb8c4e8b1317042dc871486f30de40e487fb04e62be467b437986f213260e48cc686f3072445b8abf054a09cc3fd8045066e1f6467b8225114614646708559169603fa19bc1c9066e27dc67c43378392243c2c4885b066e06cc0e4892111aa1e1c55f84c9107a26c45be8378899307244908abf123606cc15688d50f0e2df417482e7028a08742648917034e15ec0e244c98c8e26c4644893a866f07243fd81c919f207242c4885b055a243c4908abf116e01142b584e311aa1e1c44e8baf1a5226dc20a82e9028205143238a950d0e132439387290e0a1af419b85ed13121a9a4dbcabf039222dc490856b06160fec02282ad01f2117c54a8aa3096e11fc4db813f19b213fa694cbaf0c8e19c464485bb0b6a1c4c2c982e89a4f26c440e4589839216244874cf991d6331e06787d893130c241a843c98d6e1c5c1e44589924226c467c41c98392016c61288ec839307246188cc70392162432080cf0b021f5a2c4c589198e2afc4c4885b055a34a24c4c9890c8e349c21b8d54967b19a419149899312258c6974989854a033c3dc826b01aa2cb459e81008b13331c0e4858913112d8606f8b608b1311242c44d53832e33524c4cd53198e11240e489890ff235dc42d4d75819e1eea6a9ccc7039211244c48d74998f07245138cbe993b331c4084c91850e1f3263fc64716d507260e48bd7184b033c3ed41c9839232445eb4b61984a29e23e5c7cb18fd256e05f8c9c8393256c0e48bd716c22afc6bd89631aa535ee1598c6c9aa726c43884b618892352c5468c8a92b72f5c4c8895b03922f5c5b08d7d0afa352e06787b896c32afc6028d791aaa354c2afc2a512c507262af8abf17ae03e46a581c9132a2d8463682b31a53258c6bc4b61979a322a0e4c33b16c20722693cc6d1a4e35e20e4cd811a5215dc6bd8c6d05660722694c83b1a52240a6c0c9011a5220e25b0cd7d16c2322a6bec0cf0fa935ee4198d2911e1352e6a5899117ad352e2af8bd7157e03e406880bf019e2ccc39f81a90fa92d86224888e8abf2f5c4ad8bd713222afc5eb855f180a352c6aa8d7912c635ec68f8b609af700bc6514d79819e1f426aac0cf0f9d352e1da88c118c223126a4c46507ca1062694c2b312c5349e15989d697af2f5c4a88cbe97af32fc02d88ed17ae23920e4c0df175607241314bd780b61fc457f88e71a8e2f5a68ec84f198f0a2c3e64cbf80b623a265ec517198d306631986670cd20c8c209418f807e063a5b0c56516c2122c5514b618662318454b85eb151630ba55fcabf01962d846968abe97970e5c2cf4abf96c2279a4f6c2e30cfa))) (q (ReplayFast.packedGroup 6 0x117c14588570f9d0a2e09f83d915aa215c03a8b010fe6019c14547e787621d5661088c0812f0f6410e8621175e020c1fd875502b6025c3e187cf0faa2bbc2868d6307561f4c18d87c68eab020c31c80b110c624ec22f8d5d0b221f9a37bc09304b2018c4258755051f214c0a48b3b03f60a3c095887e851f12240fe82c3051e1bda3aac093054a11dc031880f0eaa07ec56a884110b1215e5d389fa90830fec07c826d13ba1a6434b8c6700ea0f6442884b70bf217dc6108857108e2bcc17787bf0662019c09f884901620a2c3f1480f80c60a94093812b13f62774428475580c6212c3aa8093054a07f456a82591446020c42c826d8d321a5c26b89ca812709b404985a1854e203a049c26d00c61d5442588451046214c15782b1029212242788b3b175e19cc55680930c923112136c5a11a16210432682a905560a9c5d7867316d220b43de848d04da228e5828d5d174a2632420c5a100c60a9441188510daa28022d0c2a513b9161e153883a88ef018c152885b05520a9c23b81fd10b619342c386ed1211161e0fe892314fa23f43ee829b1042161c3ff81fd114a237431e863f0ab2114c45d804501b1161e2d0884088ef018c42d82a7054a0fec07c84770b0e228c4878916927b35ac4818be31035168605e85a0922f09a413586990d2e18f431f8be10276152c22e84dd0b1a0e2430245a194821682487c26b0d32242e212863e91470a941538587101f19343b3c6ed1069161e07c89dd0d321a5c25b84d70b0e20cc41d8a870bf220ac6b188388e9f254441d44778fb2216c32684770e8f1bb448246d5896e1a6223bc29b07f603e440e84770f12246c34c869718ce17e42fe85f709ae245c18e8aeb01020f3c25380670a0e117c14587fb1a8e243c2ea831b07550a2e461828a88ef10543b3406388ee018a2d7c8c502922e2223bc2870f9104de23b81368b4303342d08ad5171907ae44487731319018e58d86d502920a940fe80f903be018c3a781eb082a0a1c3ee87bd04d609a405a869703b60a02031c6d5029205140a082a503fa0abc03185af175e1af439484cb140116be143874483d70a94031c74f0e8d007e0f681eb003e018a10ac2150d2d076e2d781da8ebb12343ae476793ba23e23aec5c10ced1b5e47c89510fe51b5636a81fb05dd1b561778b1b03fa08a436a8273175e2c143ae86770b821b5a3aecb05175e09cc24686d797461b5a3a7c665050e1f723a3c273050e07243ee89dd0fa11b5e1618a23101e1bd236ac2a505622e445d78b050daa2ab45978677072a357236ac2290d561cb40fe8489091a2bc42658b871aba280433289dd1111197e4e389e30e8d14365d78bed131a101624685bb0ced0a3e5d786730cee2ab45978649072a1a9a146c7dd0fa21f5c3ea8a990f9d07f6286865f05d20504173808f080a0a3c4fb84e30f162174329868703fa0a32286c50d0cbf101414782a1055a1d54422885d15461214246865f056e2c146ae8bc08cbf10141568be4880b0a3c20282e90cbe1e2c0a082e7011e27dc2718cfb103e0884146465f880a1436174814105ce023c14782a10c8e2a8c0b58687090a12340fe859b150110161478cb716360a3c15082b5056e2a8c5828485091a10140a28a80880b2c141778229050e2a92150cb6b0c8e2362147cb490512340c17389f705d2023c0a084e3171e0884335828d93322dfc5c0428b80ae029a0bfc4050a1a14ac0bf852683af04fc52640c983ae032448584e305162f7414787bb051a331415687be851f138c14782a110060ab465d428b83ae03241458b971a6d0a2e14f80c883af0324011890b09c6197c5b1828b0dae194c36a81d70b0a271440146d590360a3442c465f8192008c48584e305160b9c4cc82210cbe22643c183690ece1a2232fc2e7044208744cc82e90046242c27185d303ae33142548b990c8a2dbc3438d3f0bd21d242c2861a85170ab414586038fae0a3c42c428b8ba61fbc0eb8bf30fc5075e2e987ef051e1ee42c285308193008c3a7828b0ffa180c40f878b1142236402d893d0b8a246406481d7107d180e3a7828b0ffa089445182e685171b54145865f0c8e2a8c5b586028cbf0a2c32f85e485171b543a7890b09c61ee43ef8a4f055a0a2c3f146d59216138c4e785e512161d3c36a865f8566197a36ac93d09c61fb436a82b313da1f8232fc1d70cbd180e24684850c8e008c290890b09c632d43ae86870c0605aa4e7c64716d61b523a7c1b30e9e273c53088d90f16207c17382e9011e0a1442e86530d0e2dbc6ac4a61939e1d3c0d9890b09c6293e32386d6939f273c3a7890b05ce08a411082e90f16228446c84e315921d9c5b749cf8e9e191c5b5890b09c61b563238aa3090a123417382e9160a08a41108b6f029e2b2436a880f8eba1c4a3a7c2b30bca197c0d982b313da24f22f2c5e50e9e203c59f879292bf197424b8b98901f179401187b11abe242a3a7cafb0bcb1e8c3ce87411216138c3da8d0d149d131e18d8762845b278c2f2403781861e9a011c989006e1d3c01184c71216138c40784df13320b9c174808f045a2a0c3138a911591203e01b874f1216138c26f899905d22a0c69f471b892e25d2116c08f0d0e2dbc0fe822c806f1d3c011865f006d131e01b890b0cbe138c26f899917ba0ba45418d20806f00dc58587b50e821e743d184c6806f) (q (ReplayFast.packedGroup 6 0x9cc153883f00ce2484331866100160aac15482a507f603e40268065027e052400980f18fb6129c483406580521ff415283fb05c603e41778225103e05a448e86630cc2002c21287da809b24743c6826b148232340f580f301e21db4547813f1186019402683d1014d019e330866300520a941fd80f9123a09a44a88066822f025c08b827305520aac15381c70292138c014883f11f60a941fd82e301f207ac3fe82ef044a207c0b4c29b02d212c400941eb923a23643c6878b036609ac5378a41191a03cc0788a8f12321db44618083009a35cc17781cd117224ec2c281071221071e01488fb054a277448341178052025c153883f11f60a944878920812f0a940148117012e00a40e38b2510b9071e01481eb01b30524152809b99b609aa04bc029012e180c48e4097854a00a408b80d9012e026c0f5895102920a2460688b9149a1ff204bc2a50052036408b81c70b5e025a0e3c77702922e4204bc2a50052045c04b81c710a621740a486990d2e12dc26c85f715e617644e084ec838f00a41368b7f038d09b6144883e838f071c01481eb0512052401487fd05de08946a041c783660ac4157802903d6071c13684870622101a136c14903fa0bbc0818b5501161af435b898d12761ca438b85b7099a13bc1e3834b0571071e01481eb02920fec136828b0512161465e8029054a002c177869d113e08742fe85f90a3206c40e3426d84da0a2e144891084db0df407c8585183e29b429885370c6a0c6c230833d19b610b20f5c289120d045e04b89dd01b323ec1448850812f1964332885c81270ecc3f34063918207aa014c1fd00c6025c014809305520aac40740938052024c12c806310960a3a049c09300c6168432286ed10a500a606c809300c60a941fd80f9088200a442c878305561f5c08b838d094e0a2c13682ef0ff204fc05841178cc2198c2e88ce9186900a604982a515aa036433086630c8a18c403186f705520aac2ce86c1022e174439d8ce9075a0bfc01486fb05ea2e84338850d0b6614d439e41178b3a1b0456a86390c8a18c41fd80f9071a0f3c08b87b917422ebc3398671154a1f0c3a287c9114611fc2d98bed0f761f4c1dc84b508be13f21dcc4d70d1a152a08bc3cf0d822b54322863107f603e425383dd096e1a3408b827101aa27ec3f980b1027e19c42d983b8822f129c1e78639022e0a6c25a870b01620c7410587518c3a1d3e2d986708e171f7c4d787f68d832b5431c86610cc619141fd82e301f23234339867108fe16cc360870b079e0f4c577845f13451c2e34d883d0a0613f461981670e16117c2c888288d83135c34688c31195167656a86610cc61914269869b0bfa17e43a78a8f01060f643a3875109a61a6c2fc874f01aa17a420a8645071a10943a287c90f721f542b18671175e19cc552847f0b3a140c360813f19811d1e269869b0bfa17e43a78a8f07b203c407986610cc6191452088c30e8e1d465778c2910791d1e1ec84d30d3617e43a780d506f6019462887848def2b545e3858710a21efc2cbc3dd096e215a2c3cbc7084a1efa220c0630882161c42c444181261984331864500c60a9422082a905560a9c594882d0ea6209c3a8838d079e1ef45d7867107ba228c2d984d70d1a20042a5c2330c3911de3308663165210943de444190462f1c3df842510a2280425b875707b91096269869b07ba17e401a874e87bb0f3c253883c822f129c1e7845f0a0e0c7410581ab074218742ea859681b303641ee8477012619843318645054a0fec07c86f704d21d1c49e863d0b1a18fc22e806784d603c431e863f0882109434d82190a9606bc5478605001200541e8861100c2034c08b80668e8f1bb43fa46f781b2024c322874681b30f7404982a508ee018c42d82ab055220e456a87870c7a18fc2ac845310821bdc44c88d111ee22d43eb80450536036440d46f78c7e114c31e855904d209ac330866301f22bfc51388630dee33a41d681af00f603da37bc3cf094e1bdc41e486398761f3a420c7f90fe61fac5138a570fed1e1e56a86610cc603e4575891b079e1f64253883d09ae1e1c59882708f0f19145d787870ce120f634d85030bfa0c723c3c5b30cc6198457583cf11aa1e1c44e84d70d1a1874119820b103a02042c480830d5520e623b8093054a29f42698ad50cc2198c575891b0d3617e42fe874f151e1f643b3c31d094e25723a7c4d30c66276466943dd854a11dc52083dd135a2dda1eec2a507ba11da37bc4d716610f76683895107ba29f447b84e7986222d452b890c80cf019c053447780c6216c15380930c8a20f43b380930cc20a9c3318b2905560aa432280f90e9e11dc41987bd094e1bdc09f883b150e2f341e7882b09ce140c41c84b71ac51bde3f0883b079e19c42d982ef0ea2209c416821d045618842868d0e88ef10f42118bcd1075024e03181fd0126025e42f82a9055607f442f864d114a23743c78baf0ce61f7424688a305362082049c47700c60a9404986f705520aac04b880f8c9a2ebc3398489091a2314446877711461c4204bc64d012e203c09f80f907f61f5c339847f016209b43fc480f85de025c3268673091a2e44145c8d1175e22646ae8b8a84db290460b40978c9a2b5431c83fb01f209b44ee86990d2e319c25b85f90bee342c339867108fe12342d987e7012e0bbc09f80b110c6) (ReplayFast.packedGroup 6 0x23b42de88e484f31c3c3258c3e84db19645cc416982d200a406787f1042f254447441fd88662c0a0e3c0cf11d105a60148d0080af173c29a402983fa00a40b48013805207f43ee829b104207f401488a511ba1e3c00980570282071a08ac79f050e04520e8c081110231e2097c3d71485015e00982e880730fcc26c897e8053015c01c829f005104262e68b0d0b92243206bc12f05bd015e014829f00ae1f643eb829f12a22a1c3dc87c7008a289c5e187d280af00a414f82170fae00a40fe829f0f921f0c534826d01ae1f1c02b82890f721efc5d0856914b604243e783df12862e1423f89b9171e16cc2e485d9030a08940e88aee8213134c12081cf094a042202bc3d30b22324c50b82790f9e250c4cb847f060e26e42ec8aef18ce0b7445488c319ce015c6b842798b220f4c4f88ad908760904123871a84db2cdc3e9867b0fde2a2210bc029053e1f5c0fe8029053e1ef42718a6901f2085c3e7828d09a6310c0e785e904f209b43e94279959e257c577426d81ae142c2ad87c70a8210ec1978422842f0a7c0098a79026b0a2412787be81af159c18582b91386101a049c3d309a62c3a01ac729099500a601487db0536207c09a8034805300a4009803501ae024c10b8b2d05d1085e0498a7d0c7e114c3eb863d0ab21f3c57f8a271875024e0098093042e095e4b18902842f004c31e8a270aee258c47f89011a8e1c420fcc66505aa243a049ca7d012618f42ac863f08a60a6c45a88191035024e0fc863d0ab218fc2298aff144e0a6c0498225168e22cc6a388b083f323dc57f8a2711ea23cc14d8d471025072610b81ae82270b54134403985161f4201ac029002600d420a89630072240c01a8415007218fc22984e70ff1024e4058a57102d00e64a8863d0b1a210201ac01312c600d43fa8951120500d631c8a7d0dae23da014c01301ae00a43ed829b103e2be406b80290ffa03e400987db006a10546424035923a1e3464688fb15b20bd43c6831d09a625740f5826d0932252a014c01307f603e408980350f861d143e482e905ce2ebc09f8141028a00a43eb8b1b0f761efc326867308fe02c43dc893b03ee09d413c862d04ae095420186a3060e0c3418987c70fa6164456840358226004c07c8287012600d45d082e905ce04fc0a08223007100d6009829b006a2be4409403580260a6c143828b026a1c444018b8b09a600d45bd8b7d0b3a1a62049c29b050e004c07c81c9082a342c17482e7175e05040a281f90c9a19cc2468093051e35344038a7b069624ec0fb827504f2095c12a86a286970064395428f882a024c0a28141175e2c141108a8083f3211442580291005072614d828703922e2c42c864d07f61fe464686710b662a9c0668c17033e278c28c858b0a6a05ec194837f03b90726089828b039219340fc87f50e220a2c32686710b6616f447f85851a8507e664981f905ba0f4445484d30d260f643f988c30ea107e607c81f90fe61b0434c826b09ae02f407b41f998ce324c26989dd07ba19843a3873a83930a1c14588530392134c1e885870d3105c62ea85830c31044e3ec829b103a044c09ac01315f1044e0098963120a03e43fd8c8d022610543e541138fb21e2447c84d315b207e448d40d781ae1e2c46c88a10fb620fc143811310b9035e00981350f7a1f0c3a287c905d2035c0a087bf038e2c6a09ac28b002607f414d8135082a342c17482e7175e05040a28171104e20b40148800826b0a1c1a5828f026a0e521a5c28b106a035c429428f90b2035c41d413589a60d2c09a86450cc61984347828f0ea62ca43a783c6851f004c06b8bc7141e07aa09ac34b09a60b8c1478c4301ae17dc2fe875305be0c7409a81eb07722ca21cac77311822224419811303910d2e4ee847701ae161a136c26d0932257201ccbaf082a342c1fd80b108fe2b043398677165e0e54324864d1096263201ac34b001a00d4003800f0072317c2188633141e09b21e8cc9306970b6c454831d12ba11fc24c826d0c8a19ca0ffc519176507e63c4831d12ba1d9c24c8aeb0cc209b20b8c4151a16037c5b08a0104c60ec426581f90fd1035e3268013049e2da426f825f04ba1b3c13b827502260b9c5d7867101ae07fc0b883730695044e127801304be097436782e905ce035c0fc81450b261aac365865704ee044c1f0846b08010f1e0f583cf014218721dcc3f3192d0d2e0f186e885eb258c483428f80260b8c428828b10a60ba409f885918860a3c4ee821b026a251c54f428f89a61a543df85f703d6211c5bc8af28517004c4b1426d8d2a17dc02681eb894e2eb20e3c2e700531d745d78d5c8027004c0fe802902d3299449241178ace0ae2079c9bd0bbe271a04bc5d915dd019665188b48027004c04b806481371a6404d8270812f025c07940d985120362079c29f05121ef406cc2a70f7d025e07c82a5082a07f45348096809b0e2c026409b97c206bc033c01102ee18dc23983f880cb004c01487db00ce00a403282a501360364483409b8cc2198c005891d0f1a165a033c065054a2d5c36a89fa80cb00a441f80df05620abc3c5806509c627ec62d80fc80cb00a441f80df14ba241a009c01300ca019a04bc26b19321a62033c29f0f9d01960098097054a07f453489dd00ca0a7c5964065854a0a9c04d8b2a809b0eb46764013812e00a447d81170052))))) (q (q (q (ReplayFast.packedGroup 6 0x9da2e2c5c504ed173e29c8c0e8b9b234c13b45af95c209da2d6cb9b04ed168662a82768b3b29b413b457d8afa09da2cbcc2b04ed165655082768b0f231c13b457b959609da2bccb5104ed15de44182768aeb2b0c13b4573943e09da2b7ca3104ed155e51a82768aab26cc13b41ab835609da0d0c1a104ed06a60d4827686730ce413b45538bf609da2a8c5f504ed147628e8276834f069c13b454f8a7216522a6c57b04ed152e2ba82768a3f15cc13b45158af209da0d7c539035d06c629c81b08a1f155413b44e78aa209da265c55304ed13262a78276898317e413b44b18a2a09da19fc539067d0cf629c833c893f15bc13b44878aee09da235c98704ed11860148486801f171c30c400d848a16143104007800e0034007873f01861182045c1b9011606ea230c00f000e00344fa846b0ebe00a4230875a8043280c0108526890f143c39f44618526118223bc75f019300a4064446b819e11860078007001a1cfa220c21b0c0d0f5e0448352825f0f5c03b85910c3e31cc097404f809e073221cc58313d510de329898e885b16f40c28a36884b11fc2d98ada80af0fbc2058056884715a40fb427784ee0a4c3ea427784ee21ca20fc19f166a320213bc41f0fa902ae32682a7049e097c13b80e70ce219cc055846b1795107e06780c311ce00a43d7401387f6004c06443f18b8e17542e840578c6a0fc402b8302883719cc264867083ef06140fb43998ac20cc41cc440789122f9a200c879019e26b4435403f8ada065c198873902ce2a5c2a384c10c56144c288892f04c2081c070803e87831454523432d870221da05dc0ef087226ac05d4321960a1d745d7870e842f162c190410d82fa060c4a2403f9516263435c83c10d4200fc1a940c5842e0314065810d144e2392086c7f1021a23bc31f8a4b088a238c47082950efa23b202fc32d00bd043660588ab0c7e18f4222857711c2239c08685571061043631f82cd04d62b540868ce284fb15dc2fc81ac818b031447442178196085a062c0c50fad04164a0816a81cb098412e812701c90026004827c816704140598bb887f31984300438b871600542e883ad05fe0c0c20943e58bf2326a1f0c04514510e562b28cb287030e044328b5b10e90e06638886b072a21bc43a87c1053e18f41c088788733037c5b08c1518ee107a1cacc0510d60e544388a7d14ae21b21caca2710e90e0624485810b1a21c452a886486f30a1c3e042fb8cce2cf216bc6490b6a19ba145c3d70c3d0a0642188e083bb0ab413f417b83ba05ea13fc647152a1a1c36c82e684eb279412dc5e50f4d095e33b848b0e1d07260e48b328483016c47780290f6d084e13f821303b108562bd895683fb106c20c80e3163101f603e827083ef16f451641eb97da2c1440b41e38fc61ff4326870a81ef04b407b41798c9a19c413a80e705ce07dc0f1893a82cf0cc42b08544826f04844c140b5873207b2049c3b5199a17ca01ac039184a00e463680350cfa04dc049874d101a204c40a80df029202d2049c1a5022a059c0bc8092834b0ac45e2417982922e245c883dd05f20bec4968888812722343bb88f101be024a0b3c14514b104de01a8137007235d412b880917220bbc44c88d119fa240a09bc035007235d44048b9105d20a9415381670cca1a5c2fc817901fa19941f686370a120a9434b85e904b604dc2a141799202225446683dc826f199434b85f70d32136402685f907da18dc2ac80cf026e069428f4137802205e409b8280834b1f143b1416790a6211442583dc806b00d461280388127059c1d883b3083d00d601c8093006a35d20a0c24f054e29e205ac10105de0ba404582af056224ea01ac0b50282051463684e30cfa033c01a41678d7a1aac39481670ce619c42c483e508ca106a0b3c6250c96132c20d4035806a0456157822105cd00d63a28b05022a0db42e08caf006902d663680cf14b20ba415782b1160a138c33e80b50b8204563e78aa501be192c1f28381083502d633886270c4a192c51780358f9e1f2406f86bd006a106a049c2e301f2024c21984d307da10ac4ef81fd019e02d408a849f0cc2277434a89470272086c04041158866134c1f6842b06f213f40968166816b134c33289dd0d2a18dc16b85ad0a9a1812049c43309a60fb421589df03fa073c24f8379048213f4096833d07b206942ff403b93c6143a01cc02911da045401c80f9192629ec01d88e3012623a201dc029102222143b788bd01f2258c59d82a503f608a413580b503d6213c3268b7d007507ae33282150f3d076e2ea8620822b00e401488ed1022324c6468ad900ea0454427864d0ce223a42d989530515045633282d50d321a5c39a826909b2076c08a409380520b8c07c8771191a134c56c81cf01260a8c0ad8767072a2572049c665189500e601488ed102222143b788bd10620f7401488e3106203e447483e1109e093c1538a7904ba23840c684d30bfe073c17487cd027e07ac0498781067a198c24c803887c300a464843dd82920bbc11486ef12c50a3e14787ce87a3037c47d43c78c9a216a1dcc0df0f9d0e5624c878086f310cc571434b864614d218ec011131605dc2048c02861b035425b841e851b069c56e41678146059a0b4c169051a1ee217acc37086e223c1bc42b98a2e0132147cd1b083d0a36146816918790a360b487d88517) (q (ReplayFast.packedGroup 6 0xdcc1b8836b00e201bc03683b507620c0c41681a1147a0c9c0288867075e237401287f9117a00a43d187ed00b20c0c031843b0fbe162c4c981cd041606c40618519113e14cc18d8357096613f21d7c7f90f3d0cae23588d5004a0ed41d883278ac6065c2a3430388761fe445e837306e20dac038806f00da068451e805110ce00a43cf87a311ba234406380ef07a6073c2c184fd0f5e22fa028c37300da01c4037836b06e201420d0c02508d61dfc46a406380c610ec21780b30a0a0f4c468406388761fe445e837306e20dac038806f00da2b5c3d1802910ce01461498aa4804b234402888c908d623543fc88bd07620ebc01287d1114d009601287f9117a1f7c46c878f07a5009601281a100c6229a0d0c051119211ac46a87f90faa22f2012c0510ff21e0c0128515004e0caa012c0510ff222f41d983b103420c9c012830308761d52181c7f9117a0ecc1d8836706721d520d0c7df11b20e9430c84c118fe2372031c78307a614543fc88bd0766018c3f340ed89ae1a6a031c33908760d7a028c46b11aa014445380630fda15b425883b1075e0d341838533093e2342031c0510ff212c42a58ce080a303b43f6851f06e60dc41b5807100de01b422180630672155c0d0878308760a8446e857709a610a41f983f50606014437d42a18fbe0a82076c7df0f120dcc036807100de0dac1b880ed0f46110c03181b30ff222f401488670bea234226ac50509ae08e2076c0ed1182110e3fc87c481db147c19c8557096216bc10c80ed0f06110c26a808100aa0f541b340ed88860ce43ef88d90ff222f41d983af0bbe03b4040805506ce1e1c1ea4789854223723c1c7df11b21fe43c788bc88d71fa445387890fda0dcc1b8836b00e201bc036878b08d61fa43c188a68f1718f42ac87e90f16229a235c46b14791fa631e858d11a11e2e3fc87e911791e263fc88bd0afa30c43c547838ff222f43ef88d90f061e8c3c4863e8eff156c3bf47f9819e1f223bfc50b0efd1fde1d883af0f19028e28080a309f91fd626981ce8fdf10f431f47c58f8a22f23f4c3b1075e24d23efc37300da01c4037836b06e20a7c55247d587620ebc3e8c56712691f2e2698ad68f8b0ecc1d88c208ea7020411c85530c3d0f3622a81630a0d00d60d98034863b114418e415f82422a0a017c02f1a79015e0af805682e30f340b844e38942266a22dc4e308b51176271845c87b7138c1ed44dd89c61372282c5050ea513fe27f87528a07140c3a945018a021d4a27ec4fd0ea5141e283875282c305843a9416582ca1d4a0a9c1530ea5055e0ab875282b305643a944cf899e1d4a24cc4990ea5125e24b8752892b12543a9416382c61d4a27bc4f70ea510ce2198752887f10fc3a9443b88761d4a22ac4550ea513ee27d875287b30f643a944f989f21d4a1eac3d50ea50f4e1e9875289eb13d43a944d589aa1d4a26bc4d70ea51346268875289a7134c3a943cf879e1d4a253c4a70ea51296252875287970f2c3a944a389461d4a0adc15b0ea512a6254875289e713cc3a9444b88961d4a250c4a10ea5115e22b8752887b10f43a9444988921d4a223c4470ea51ebe1d38bfc8f57154450a479f819222f237dc015075a174437d478f89122d9a3c6c56d008a0d4a229c4530ea51e261d983af08ae1e223c5c78511911e263a98787891213aa3c2c3b1075e157449a478387620ebc022856506a51dfe1d883b50a81095e5f682568d3b0af434e47798d0613b22fcc3cd0bf1075e23f81d7016108ee17382e9044635fa118c23b04620202085c70b0346042c4ce477780a632023b9c59118d51c6638c81bd00821aea3b8c1af04d1085628e81a10429173663d8597047217323b6c647049e0af44f7816b175e1d74092428d851a17fc02c833a8ed7081c2f947678a320c12360c49f09621b023adc4c10d2d1d4e3ad87528ec70a94524475b9af2238c0148c7c870718e432683828eaf06cc0b447539a621eaa3a8c2250efe2be23a7c4c10d29155621a85548e9b14645f94747886a30722b7c1a70add1cee2ac80a58d2e1a5430d80a5027a11dc10684ab05bd1cd616482f28e5709ac06a81008487031c05c801680af090c5584007800e015a0e8c00703a1190600386408e37001c6344717800e355a333c0070ccd1c460038ad88e17001c67245ff800e17fa37bc00713991bbe0038cee8dd3001c46f45cd800e173236cc007119d161e00385868dab001c46142ff800e0bfa182c00706091b3e00389a48607001c18142c9800e0b22050c007014112ae00388a888ef001c440438b800e21a2119c007046508e60038238870f001c3bc4081800e02021c2c33317250016016800486f7001c5c64033800e0b8c230876b0cfa00cc1bd8385070e11dc271844b09560e2a03ecc5900f914e62fe82cf0d351106230876a87cb14e4220412f8a7204ba13bc3e504ed0f061e08276839314e40e44215842a09da13ec27d04ed1b064ab8276813714e404d428d851a09da079c0f304ed0a3e29c828e8d4714e445b469d96ca09da320c64104ed05460a882768d1f341413b466f95fe09da333c8d704ed195e50482768c0f314c13b4605930209da300ca6f04ed17fe49b82768bf72b1c13b45f9940a09da28dc51b04ed17d65598276826704cc13b405180a209da2f2ccdf04ed177e562827680bb017413b41ad835a) (ReplayFast.packedGroup 6 0x2f5440883c111d605a42c0863b17c60a021e0c0df17b221ac01b88ef00662f5408281a584b22044442866b006a1fc41128563032e06f41308115034a15c218cc69b19961832037c585048a0bcc167806f05a21c6a01bcbd9006d085e298861b04322a6a01bc86b1922213c1568bd510222be44358c91109e0ab41e082ed006e160c4f180330cfa1fc410b8cbd0ebe173c1e98963063100de4358bd5102217e43f88b97109e0a2447686470ce600dc3e645f980660bb41e0867d0b0a14dc65e85cf073a327a1e0c2ed0ba62abc476425b89321f320b7c4d10e9d00ce4c482ed00660f04079815117aa05bc477859509821e3c656886b0bf20cea0b7c2ed006605444768aaf078100ce176825b05da127c019863d11d500ce3f882ed006621ac0b78595098217e419d8cad01e616722fcc2ed096212d42fc85c70f02198c2e645f98982165424f87430cbd05be477864705da127c33885b313c6321a019cbd510221dbc44282e302de23bc3a9803282df2f54408822505da1b040c6816f115615b4659416f85c60bb425885f9096a171c0b7878085db2f5440888e505da23ac082866b0f0e21ac3c588ef1a5a1e9c3c4878f836600e23c5c9b111c91e1e0828bd50506213c32687868f13108c3f8478791ca26bc40840ed84720bc4076428d937e04cc077828c8d1f129434747838c9a1e0a3c2c189061e14aa176cd2d17aa20444748bd910d625443f888e50f4e1e1417688aa8f0b2d6c47447839922213a2fcc4c10a2a17e405286630cc21e02259c3a309650b862a984c105c11dfe0d3854d047a071235fc5fd0101164e1558bea8abf0b7426b86988907134c214434f99021e9a18cc0b90f4d0ade21d84fc846708cc30e415982b20594040416f8cc61d3c3ad855f09a104160f788ec80770c0c5cc403780b60b8c08282250ede05ac4d885b30b8223944748af91a2a2f7415b877f090611942338033006e2e84291859302de0f2435f870506320d3c2c1803a869f22ac022807f069d1dfe2dc85c10ede22142c4818707351dde1e983668edb0f642824755832e01141f0839512d6060c10f822706d50a06229843d050113ee1ec84fb0e691a3e0e7878085030a04455417991360ba404781788cbb134c34c45ad8eee07321bec4d70d260ad636a861e81e7171c2ea8780806721ac01980f9004603cc15a425b8d1e23b2079c0f900460ab4427828911da191c33885b30b3900ce082886b04b603cc4728033055a213c1be881113620a24476437d806621ac1568d1c806721ac442803311da2be40ee8994806721ac08280f311ca00cc455804517fe0a74408403390d60f4c28a87ab0b5a0df4322865d0d0e00cc2f48a188b5b125c252803286fb19ec2ed8af9102103ce07982b5910a1a3c13f88ec81e7127c3b782b5056e03cc45580450d1e23b4323867302d62e841cb85b307920d54183865e81e7127c1e9837d11da0c0c079877e86fb0f4c1be834109621dbc4428aa30b8a12d44088781044a16b43c188e086fb0adc15a849f0ede22141be84630efe23b45d0816b076a16243b641058ac618e40d98cdd096215b445588e9096a15643aa83d30efe0414476478384fe0bbc15a82b70b2605140b586ff16320e5c6a4848e8eff0c0c5cc87ab092e1e023aac5630c7206cc66e84b10ada22ac47487551a2e23b23b6c5c510211d562b1863903663374435876f110a171440887538c8e09fc15a82b7180e0ed420d470782ca05643a94495997a236a1f7c3ef092a249a2a8c7070e51003e2a8800e8d5f0c54380837280971abc02546c9843a08cc17384d70d911c660ca8ab68e2b02242ef425788ae18fa012c02504ad09e601282788477009411d4713804a1c62387c0250ed9106e012841a81570094055403f804a00fa190c02506411bee0128b4482f300940bc410d804a04321eec02507b905fe012817e8b1300942c446bd804a2512286c0250a1917b601285ec879300941e446bb804a30ba0c7c025031d164e012859282df00940b74369804a0da2015c02500551ae60128d5c8d6f009449d46ab804a29da353c02514e91a7e0128d3e8cf3009460d4187804a061a0a6c0250299196e0128ac88ae300942b84605804a308a092c0250249037601280dc8b3f00942cf4201804a08022efc02516d915de0128b7088f700945a04479804a26321cdc025073511d60128a8086ef00941bb4473804a1a7a235c0250d4d110e012871287eb009438a43b5804a1aaa1d9c0250d790ec601286b880e7009403943af804a1ada1b9c0250e1d0dc601286ba86d7009450e4361804a25ba195c3cf0a0d0c9e0d38604860729a4181829f0f9a0324576403396120eb400a85d100650c0e32d865d064618c433c853485430f541b041b188e611d20d0c47908f618da08dc585112502ce061829b00e31e54014880480df0e2c16782cd1956318c0d8851913c614cc44b83a5081601b6674863680a3018c166805100c70a4c3de405184d2067c14a89ad179100963c183b107661fe445e8755004a134c15088dc804b11ac46a802500a2229c19e806310ce01b43f687f706561e8c416843f15ad01b61b9806d00e20dac1b8806f0ff222f423588d5004a1e1451e8561076a0ec44688c57031a151a031c0250ff222f4028833d00521e8c21f8ad7085e02cc280811b0f91014623588d5004a))) (q (ReplayFast.packedGroup 6 0x35d4408426f948a358a128c2510f29099624d8a0a848f17f40ac819f07161a4c3b64243991e27520e1c2cd134e1a6c0d0c66309b9067e0ac82f2831f187c31085a907c905ee0d0847c80b3164402c412f8a3a146c0bd4119971e1f6a085c32f18722aa2077c05b14cd03ae221894e80b3016422a8776818302e469280ef1356252205dc43f0f9502de20f82471901019610285f280af2f6c488401780ae005c47b8057021603ac137811104ca067c05d843f006a26b40c787d680af0bb40d281c3021609940cf80eb04de0444122877305e607342c2858f054a01940658057115626b40c787c680cb042c132819f01d609bc0888017087e34e202bc33d0196116c02b88e5135a063c3e94057976e281c01a401784ca067c12180170216070c13280eb00ca04bc0c6805719461f1a02bc26f01d609ac17881cd0b0a1f4c00bc10b04ca03ac137811100ca09ac17882c9033e030408c80b700ae13ec00b427f8c46150a097c05908aa0442032c1c301d6042c176806500b20444227812f05e6091448f88e917b60a5448e412f854a0b2416282f1025e247c591885880cb10540758265031a042c0e180cb04fe0c9c16482f100a604440e6845b0b1e0194486432781d609aa13fc0eb021630c422d811104df014c164882e81d709940d180ea84cb09fc37482f104dd03ae0758265144a0202186c92505321f720c7c2990da1042e0c7810a85db32041668a2485530cc42b086a88387069c33381c300a6161a13fc1c30216014c39a416188660fb4241415782c2055c04040d780520fec53483030045028e21f865d0d2a028c28084ab08ee086c06b427b89a609ec255865c84f705841ea8504846b140c28083d308bd08be22383d30a0d049609287db00061e4406f87c3045e0acc5b08bab04c614fc13f422f80061e4406f89ef0339057e11385de824b000c3c880df09c9000e00180f9024a057c3e082b30e8a0a245c787bf0d3e194c12780e682bf0a54092c7db0c8e03e43e18003154605ac1cb815f033a0af412789ef086e1314092415f8c8e1d143e182b304fe283417486870bde057c047865a83fb0acc13f41b788021f02001c003057a0acc0cec27b05060de20c7c2350e15038e0db822f030625ac3504047892613b2001c727097e105426f8d1f1252275c34589f301c6038431286510c9e17a412e8419031a0814197853f0a1e0f0c2ac84eb05520ebc03981fd0cf21ab4371839306aa063c023800303390aa625f89d70ca2137c20a8d1f0d16193c49480e313e609741028625083214fc1e184eb031a17a4197850f0ab20aa4600835507261bc2043c085010e13ba154c4bf13ae1a2c312864f08320cd438287330be10a060b182f284b708ac57b40ff81fa1c5407f424d8d461ee2118c3cf0651083e06f80db06e20dac38283848417069c193854b0ade328410786d5046209320f7c5bd0ced069653987dd14ce1edc014829310f50416198850b0616358c5548ca30a8227e4094820513fa024a079c1a7194217fa052c54d034e168204dc4431a11020e250867a80fb1584604403982b6020201bc2cd0416086457384f70d3500d6474803385da00cc2e988ed0b661e0c338403380fa00cc0d288e1006a20c45ec886b006e23bc1768bd5102200e42c285830fe222ac1988af9054a1a64186809a807304141768bd910d600d4418803711de01f405285fd13c62f5433580830fe200e44a9834e81072f644358bd5102200cc01a8831036606bc5298af880fb00dc47782ed0c62198c079853100fa0694470803305da18c401b88ef0cc2198c3c084b511560cc41c68bd50cb22f64332884f11da191443588110ede22142c287f10ce2089404182ef15f216e454b8c0702860aa423c407d834a238401982ed0c6200dc47786610cc61e0425a88ab066203cc01a8831096e1a4434682d90b0223ac03e807f031a18a40b341a5806e23bc176825b034a2bd40f784d901e61e0414086310d1a0b66297839d0c310a065ec886b17aa204417680351062096c01b88ef03de136407984d30dee02944a986930fe229241128b3b0f4d07be0f780351062096c31e88eb17b221ac01b88ef17aa204447682810fe2323438882470b5a1e3c3d34281844a0bbc09f8af9054a1a6452486450cca09b6339847f0161096e01b88ef04da134c12d426d97aa20445ec886b05da16143f8803510622f8c57c87630f4d096e17685850fe200dc4778bd910d62f54408808311da10841364083844a0bbc09f8af9054a1a6c34c860f0c8a30a4281403597b221ac01b88ef05da2f544088885050223840f788ed0106134c01a858501561fc442782250cca311c34c403597aa00cc01b88ef17b221ac14088e103de020c17682d911d600d426981cf034a10a4215833d07a6141427e812d04b603cc3c083a31425069631a83f301e614c201ac8ed04b22044442843b087e22ac3d38561006a06943aa87f085b3160421e863a8107106c0f788ed006e23bc5ec886b17aa204444280ab109e199434c82d90105106e01b88ef0502238426d81ef11da2f644358bd5102200dc47780838ede2214055884f0cca074408a8bef160a020c1da841b0c960fd42c48cc28843125c269868e85030a044c443c1844a158c0cb82ef15f204540de801b09222c14158808901260ec4210896c850300cc5ec886b05da) (q (ReplayFast.packedGroup 6 0x1a841da803d179d0ae60fd80db005a158c3aa831d05e20ae218ec08f14990ae60398bd285630c0c2e9803b0b060f4c30c84a5092e188415c860c84230e5400d8210850b27a43cd82850f6a29ac55e428593d21e6c3ce81970ac602ac3cc83f31262188c15882af050a19cc03882251a2a06f44f384890055090e0ac8c7b0a7213e41ce41c988ba0c740e442198226326c121821902ea06ba240c2750f3511f61e985150e0d107e269865d0876107a223c2ef043a111a0bcc24f054e05e223bc49f05b3175416c446f89a61a6a236c5150b5d11ae28f8a3886230c445558b26889306144d4444788fe31920dac547036a15021a9c21d044a18842eb807084a70f4c12940a389a6028a1a6c353189a0d321fac5c500e10fae2d983e9927e06721f1c91300b621c21e6c3d307990f5e014867e879300a43d84301802a17441d6830086af00a43d6434992ce01c21a2c7a90052238204fc61f07420f6c04f81cc868705a43c940f1868612940784343801612a4577430f87a6135217bc123023e24a2048c09107ad0bae17482ef05621ae2137c3d309f9094e0ab8504847f101c2e085b918821aaa0f5c4a1183a134c4b9835709f901760d3805c82ff15ac1858a5b02fe0ffa09dc13b1775078633282c70d2d068634d81a10d2d04c6168869b02620bca0dac5110e31066e11f8070830f15ac0b9c50b02db0cc4137415580ea055409d805e82872ba403841058912332206ec583060619ec24b84a5197a2c22057c4490c7d011e1718aec8063142c023850b0ace14ac198856713f2328c19885670a1615041028181004a0cc4285856700621504293834d04a616fc06e847707910256285803107f6032408240478ace1e12017c50b0ace00c41b886e1076a1cb423c85b7140606040cd8ca30a8617ac26640258ace0094110850b08f900961f4830906160bdc2858567006200bc2a0854306860d145ff80250dbe021c278816d008e124c391846b0b6e280c0c0819b010e0bbc5f782290761011e2de8a2d0d4e06040cd40258ace0fa4285802f0a820d141a18543004a0c3c184830b05ee00c402380950dc61b8437280af0c5e05cc35080ad030e0fd40b6814302960dc20b6c16d09e102be0da83eb088602bc0c3cb05184e124204ac5670a1600c41f482f706160c24012802f0a820d0c023834517fe150c18780950c5e06d422185b70b4e280c0f08b0516761242023c6ff008e110c324864f092613c42758143030e24e20dac46d08ce13aa04ac173163e066a023c46f08d213aa017c3e9061e0c2417b850b0ace00c40178185036a08940dc888b0a7e0644021834907c613bc0a18087012618143738b9713a500be1f482f7061200bc1858047012a0524248409587d20ba42b381eb06ea142c01882eb0dc2025404986830d020acc27684ef08ce0d0c3178b1702e60c9a04ac5670a1612f404a84ed09de11a423383430c5e05cc58b42eb8e6611ec2f941eb99520f140b6c46509dd025609582b109de0d0c19340878286052c1d840478ace0fa417b8309005e0c2c2858031008e16dc2b3850b00620fa417b830b061200bc02385a50bd600941878a030302021c35a86ff092632a400f8095028605b42764095995200c417b86a10bd60ed41b8872d0dc2133427684eb05ca0d0c1938b1f145602bc1fb408780621b7c39281eb099a0ec4043822902960f14600809483d7050c5f78327068613bc0b6c12b05d1011e221846b05d61cc439182290be6124c2618478805f077c29085bd136227240f5809a804b0fa418482f70a16159c01883311946150454b8205005e351c2de86a7140600940c086e1064d00be2b38ca30a160cc42a08205152e0fa4184830b05ee00c402381b5005d011e221846b07ea1cc439181870be6124c3bc8ca4805f159c651850b066215041028a9707d20c3c184830b05ee00c42238229005e05b450185b708d60fd455b8723030e011a017c3310a82081454b8031005e24ac35583b10d422c7c1f383f6805f0cc42a0820500620c9c01786e307ce01cc23bc41d025201fa223c5671946142c1988541040a2a5c1f4830f06120c2c17b803105d616dc2d28a0303da0604223802f07ce0fdc056841c888f24ac177814b0c090bae221846b07ea1cc439181870be6124c1758ca90d750fa62858567006214ac29381890302079c2de85b70b7e111c23b81490906110c35083e9092212041ff4491985a2844067829f11d9120e0a5814300620ec423ec2e70407081c10144778a16159c293852b08b7079c17744478b7a16cc2b3850b05f20bdc450852b069a079c223847f09d226e414482eb034a0ab44224447965e1f0c067888487c7142c0188b170a82081458885f301261cc425e8442839f17dc1f181ce8073054c01c423187a608c21f7c6950d2e0b4426e42d387a60fbc169858312e9108618f851f0cbd0fbe22383ee87ef168c1fb401d862a0074081441f8142141220dc0290045100634a83e38d2e04f426e417f8c520f8c689817e870f0e1c1228a2512e21afc30d43f38ac625e21e1c56d1729014612c8051191a067a1d1c53902b2140a1cec68d09ae08e430e438d8cc231721c2c4a913710de62198c1c869f19943ad43278a821514102819a85e30b9452642ed87a6111c2b9833f1a8901c603882930f75094657386d90c7901c612880f900e2) (ReplayFast.packedGroup 6 0x28fc03840f983be2c82076c1f100e103960ef85e681c7077c12540e183e601c2034c06900e1037e2f1807081bb077c15140db8b9601c205ac5dd00e1024e2f08070811708f4038408783ca24fc0ea404989120b5c1888c110cee2ab46038baf04f21bec292831308861ac427880870092088c0df4089811235ba020c041176100f60cb856319d6000404980db0376022c5fc803d041e31241308b1f0169036e0cb8ceb030605f4350870301b624bc131854501be0cca06dc17d032e33ac0c186a1040e02d413080db06d6089c38940b5840e1bd438180290c56093c2a2833314021a0c09582c08127065c02283e10eaa0e544b581831892089c10f86a5026e0dc2047c045078606f40f38670811323a43eb8029011100ae3eb802b01130a4c43a40738866134c280402b81861ec401481c680470da409580ea803f0f7c24489328037006c00f8023052a00ac06189bb0fb500ae695801e804700ac00fc197049e28cc66a801f18ea008a00fc563032e006c1278a3305760964517888714d6000400f879b00e6022404782950f69023e1278259145e3354443864d13ca1e9c24489a109e2166c04680928113158c0cb8887049e09645178a330576007c00d82a504c2335400085e9037a022410086c5011e1e9c45783f70125023e00f89e481131a6c25b836480e70534044808f0379007e2b18197016a006c1278a3305760a9412c8a2f04c233544438a6b000217a4675869b096e007c0a380fb00e60ec40de81bb0de6038a00fc2bb049e007c1d880930d960dd432a85a50e1902d617c82fd0a89007e020836517d1006e1278a33054a065c1308cd514d600042f4801f003602d4152879b004621e406f86590cba21b205ac30d0d36134c04d829907a21ed200fc01f1a56007c0cb8cd50002158c0d282590c9a2da40cb824f04c2035451982bb054a28bc66a888714d617a40708ceb01be037405a8071160a1c4c113809281c327a43cd40dd90d621b41f6843309a610aa00fc2590c9a2da41278a33032e098466a888714d6000400d801e808702cc3e0401f8c9a0a94127804300e2007c01182970fb9007e2f4801f016b1a6c269829701370ee43c840438eba2c145d7809a8037093c51982a5000217a400d802b01861a6c14084d704721f5a015ca6b1a65007e2f4846f0d3621b425b83df184214ec317401b832e007a000c19703f6010c00d8001003f3354533401b8c560fca000c01f096e010c00d819704c2049c1f986230d0a217c000828310f5000625b83f30c461a140008043003607ec07c8197055e00ac5cf4083853601c200fc1fb0002007c21f8774808707ec000801f087e134c3ba4023854e276a00fc01f0086008c041801b0afe22443bd887101560acc06e8854810707ec6a780230086007c00081fb016a115404140b58ac6065c05a876510fa2194055801b10920acc06ec3c11635020e021833f00020f4c2c182ed06be0c1c4cb8032804700040218563032e02d40fd802308aa2612011c02303f6000400f80830cd60cfc06e81fb0002058c0cb81b307e618ac1308a3301aa0a94088805f013a0a0206ec16307a6160c1e682ed0a0a0d7c23880c30965020e6a781fa8047008c00081fb02c6158c0cb801f008602d41f9857f0c4622c422a83cd08fe020c551891281070f4c1878247159a19d2021c01f11ee010c2bf88f28087158c0cb81fb000224c44b68127111203e4021886d01560abc4288b1b0057158c1128d15005606f2021c56303f6000449882a507e614240b182f3050621446a988fd0c1a03b201dc3d30b06188200fc01f123a00ec2bf89108077000401d887903f623ec19f81970ac6010c065803280870f7c05a88b908aa0f4c1e6858308fe2aea01dc8fb067e00040fd81970ac602d41f988b90a1611541e989110b060d4c2968366803f007c14a887514d6180a011c57f1219007e00f857f000207ec0cb856300460c0c2e98083006a032401d829510da02d4432403b8002174c14a80dc804703e4065802313fd007e00f88fd0002065c2b180b5117615fc1588912803f007c01d85db00e2174c2d9800103f6065c2b180b515d222c40848455092e1344137403b8afe00ec02140b58662151a01dc001007611fc5348083006a0f7c1f9850917660ffa021c295051221c45358854803f000400f83850f9d00b628b8a690bee16c4144829d0012076410982090d3613d4668401f8b66174c2ed814311e5006e2b189308003065c2b1896d1aca0fcc2a38931005a049c28982b9055e000401f80e1082e006c11582e5075e12b200dc01b037a1a9460083708003158c49882b9055e0a9c15983f30a22144c311862b032e25b4093802d0a8e15fc6b281fb01f20004142801e80030abc159819700020b9404381b900361b6c0c54001832e010c1d98073076a1ca436386dd0e120bc4072833300020d1c5fa40438086096a00fc225003606f400f814b0087023402182f10aa20cca00fc3b300e60ebc39486eb0e5e1ab435981d500920d1c00f836d099a13ac1cb80b4803f170c00f42f18f4a13ba15cc3f30c4607ec15c866b0dda06dc1498a1085732bb458942858ce231043398c07072e11e2108c70b05e507ee14281fb032e158c06f896c83f70a140cb856319d625b46b283f30a8e24c42898563032e00b410881fb01b60ae419987030e12)))) (q (q (ReplayFast.packedGroup 6 0xe0202bcd511665014e0088639017d00de51380110c7200dc2c781a500b60e046058a8d048a015c2be845704221c2c12281cd01be014c1ed837f07ca0e8202bc037151a115c1228c0b0b1e015c179810f0396027a02bc037151a115c1228c0b0b1e086c04f4037981600dc008863904ae017c034807510b6034402b88b9020a249415e80c503d219ba02bc057009903464898911057a2f6c06240578c9a16f44d0805680eb0a0c02f4069852a017e01b80110c720e041f1805b0ffe0e0402687690cdd00de008803708ae302c0348a8d0c86121c0708281054a031402f82c9106e20ac3f080d10315017e01b8457181601a40b18a8d0c860384140805f00220f64282850708e22944270405f80ea04e402f40e182c608e430b81550a0901a60088068806f19bc01b80e1181604c441b882b0fc22a34228844517b2295c41941318022005c4b087ff19e61c72070c63900220e0405fc05b034901a605f838080af25845ec4037802218fc4b080bf08b200d41c0803711760a5467a4037802202fc1c0804d01a20a5402b8912802300dc5138d670cde01340348b5b002204c44ac80e0826303440264011806e18f42ac866f0c7e1114026895100d22d6c00886390dae1fac0b986590cca030c06e410594a223ea034c03712c200d201bc131006a00441c08037020a04c403084890052013409d86770b7a1e440348581045904ee2d98011070204140988061080e00da098c131020a00441db804c826304c44a8827703f20862098c0cf05ea2d6c00883810c7227943ab81d90cdd04160088381161600a401a810512a22d6c01b866f1322072431f4105820a0bd45ad8011070218e44a8866f053e0762082c011070200cc14f81ba80c31ed401488ec806f00dc03040f78aca3022031c7a1005222aa030c011009a095c0318061144e19bc05780690066029e2de8a6280c3029c12b8011070201843da40a784ae00441c080611615018e12b801107021e84030c029015e00d2008c061002219644a8804d144e2d6c33788b101c21faa01bc45313a1004603180110c2218f2008c06100222d6c4b2401196b606cc03184c10bd201840538a2718de00dc008857f1055004616680f7002100de5138061027620ac1668a51006d029e513806118f60564128882b036618e409d819f054a0b1c082885a80c7018431c81e1134e1a5c34a885b054a0b441c58239014e20ac03184d3020b01841278257032d029e2c6828a80c71a5c15289a700c2254451382930cde2d6c637882b0fd604ec14a88b903aa0414062406180c2198c0318695195a13440988295028d018e030866302e9018631f866f12a2018403184570fde090c128829302d1018e0318659144e2d64053899117b2041463740a7814e04c631f866f12a20d04008845d019e05a2053c0630cb22d64513896101862f6408287d280c3018c3308659009a18f431f8a270c12185430980e518de0a4c1cf817700c226445ec81050fb5018631f80630c7a18543098609009a289c32c866101ca0e7c0bb81310526137429c80610e160532030c63d0c121854098863f0c26013451386590cc203941cf817703420e2c15283a9052631bc33789510682029c03087b901a30614658406197b20314068806082ef0e8c34884f705e5018e31e866f0c7e25440bb8609134e0a4c03183ef08ae05a2031ca270c7a05dc30489a712a204ec0314177944e254414a8175134e1a5c168838b047231bc30e83d907de264409d817682eb0a5463d863d0c7e289c4a8861118de051c0ba8991087a04ec4cf817797b2041441f4175852619bc4a8814d033e0b340b4c24d0f2105363378951068200440ea87b8828f0a4c5138c6f0cde25444b0825714a22f6408287b9030e23ea09dca5118de30343378293027504160268383020904ee3dc8791052a01340c283e101c3351c45c4037852618fc1358bbd01c2004401b819e81c32ef4337899101c217f458e81ae81ef0844140807b0bfa29440d040ed871203b2070c90b19fd00465ad82cd0676038413e85fd00222eec07b8250802300443b840ef80ea1c6a076c661039d038616681c302761a6a06fc18f05e502ce00a81de809b0a44026803501662e3c3ed804d006a06f4244863916360f1c33940bf8c7203ba034c1b911c901361488c71009a18e40a6404d83ca013431c896102d205dc0e386370cc2020c1a580d1017e110431f899119d21134206840f00d2078c31c81d880d318f40418b3314f605d42a7806901da185c1d54069837a038403484ab0f721f1c3c8804502921caa026c1bd02d205dc4b0804d016a037c0e38083028e0796204863e828f18e44b08147089a18f42a781e38eae1e42026c04d0cc233a40efc3ad0ba21102026c637009a0fb42d4840082ef198c4bd41698c6218e43778177019e25840e3863f13221134599879103aa05a20ecc34303ab1f1c3518790838f071c06580d1017e11044c88656838f18e406787bd01961e4458d885b02821f3c17a87d6837f06fc0658c94837f034405f8460837b02bc04182910f82095c0418035037700a43c841b986ae21c20c5c2910315065e3d08a791159062e5ba8639015e18fc22b8240829b016c5cf4147874a0e9c209412f83be04ba038c23300e1050e3bf8070826f1b24038411b823601c2003c00700e104ae0ef81e28223) (q (ReplayFast.packedGroup 6 0x1c2016c46f087e134c1528a0f0a01009e2b4802900910066014879100121f6c00183fb0f861d1425883f5160a2be468a875d01920a9409087dd09821654197801906820cec524846f047e1ef200cc0030fba130400487db175e1f0c3e3846d0f9e0f7c20c8ae5091203aa004c28907f62bb406487dd01ae0a543df800300121ef4153824f04ba1f5c0c6875b0b2e0b7c00c8ba90f710066001875b041a15340e2400987f62bb406487dd00521e4433581190006181c03b80090f7204cc0d380c1018e03a439f810b025d002657680290f22000c57680c701721cfc69185e4800700243e080030fb6035c02f87d907f603243ee8019004e1ee400085e9005a0a9434b402d94d61b0a013c02700121f0400187db01b20062013c0090f82006400187db05d20b9c013813504b9009e00487c100521e4410e8027029606cc3eb805f0fb200645f78745031a066435b81c50ee616143e381070fa5009e3eb80270b6600243e083fb01921f7400187db00521e442e485d9166e2bbc531849709a21f1c22a826e804f000c3ed802700121f041fd80c90fba035c01487910cf6125c2528aef0fae00b43fa85f70fa61f3c19f873b012a01643e34027800600243e080190f7229ac02b401980121f041fd80c90fba000c3ed80d700521e4402f87d90f7a009c02387b90ac600643e3833d01761f3c1ef807f02da14445ce404780061f6c3de80090f8200a43c880d7008d009e3de80030fb600243e083fb01921f74014879101ae009c023c0c701720dec05b87d6804f00243e087bd00061f6c14487bf0b261ee46038b7b171e017c3ec856300121f0401487910e8a2be43a882a5030a060c0be8a4904d609a43e780d5031a0aa42bb401980121f0400187db01ae0fec06487dd0abe00a43c8845504f61f3c19f83df0032009c040805507aa0a843668506804f0b6c1fc869909a203c457783cb0a0d00660ab82db18f21f5a001c019080e006402f87d900121f0401487910f86009c3e7833f00a21ef400180470cee19c45d7848d0c4e192422180670f7201643eb40678e6200043b58a3280a3009c19f87cf00121f04014879100be1f64023845500a2156c2b187d30e2e1ee2028c0090f820fec06487dd003224fc33887bf022627540c680d504fe27ec2f48cb8808f00243e083fb019200643e187c71a32358c55486770ce22ebc094848d0c9203aa013c0090f8200a43c883fb008e0cf401387bd017603243ee402780121f0400c893f0f7e0cf40148791087e014421780d5170619c45d7875d160a189c322802680a312dc2698ab50fb9011e00487c1003200a43c8843f07f6032433b87dd08fe134c13787d680330064572402780121f041fd80c90fba00a43e18745047e045412f8023054a1974147401980121f041fd80c90fba16cc02f87d90cd600a43c887c308fe12242468485003216f42dc87d70fa6110c39880270f7a04542f980010a921ee2013c0c701721cfc06e866505aa044c05180670d31006e09480ea8033006428486290a161f4c4b48a7e803300243e0866d16361efc242848d0b6600a43c88bfb003618b412a80270806006418383130fa614d405c836f0609009e3c88485091a16cc3e187450d7a16d43e980c7080602e40ff873e803700243e080290f221f0c073862f0b3e0f7c15282a70f9e29243de400985c606740048047127e1f6a004c0470fb60a442de87d30fae16e42e082e3033a0a0c2d9801b0c8e017c3ec867d0f861d140138009015202e43c880510f7209142c2821718ad01465d7864707f6158c08689ad0ce611fc0588b53008205640fa8474804f017c3ec83fb018e009c3c885370b0a160c33987b903ae1f1a004c0470fb60a442de87d30fae0b8c0ce85b300be1f6400d83fb01a61cfc28c836f13c600242c28583135a1ee43e3832902c608c46a9832b0a061ef421f84b71ab61f3a00dc7dd0036011c3ed828313761efa00dc7d7008e1f6c02f87d900a20b1c1c582cd0f7e05943de864d0522006c12787b900de01a43e94051852201d402887bc80eb0b8c0ce805f0fb2006c3dc82450502067c3c88539096e134c50087ce80a3011c3ed838d059a01443dc8d470fa601d411c84d7063101d6179819f048614e42ea84d115dd0146166824500a101a62ad850b0b7a149c31783fd0ce9017e00887d680af1efc14487da80a7130428a85f50b9a15d40d683a101da198c674835906b617441d686ce809b10cc1bc8507060e336201bc5070a06133c22f401f879e076a008c0530702007c5ec80cf00ea014c1c0801f17b2264403480a70cde15740088341006e1f3c63085e9009a015c3dc858f013d015e3e7834100ae0752026c04d00a60e0400f8bd9132219bc0348341006e08e412280a1025a1ee413581d4809b017c03a804d00a60e0400f8bd91322029c337850b00d2157400880cf143602bc12287b8815f0bcc14982a50efa1f3a053c0530702289c637407580a60e0400f80af17b1007e31e8053070216046378069090e017c053804c802301a40298381006e00443db8a271226007c0578bd9061618f42ac858f090e1ffc02287ef16ba23f200fc05f00a60e0400f899117b212240088a2712262954034401f8022014c1c0801f14e22f6200fc01111fa01a402f8a27003e244a034cb5b00a626141c0405f80a60e045ac8053052a) (ReplayFast.packedGroup 6 0x2a7200cc05f0fb2001c3e980270a16156c3e0804f0a4e0c1c00187cd002600943e387470f82004c00387d3004e2ba43dc80030f9a006402887bc8033017c3ec804f0f82004c00387d3004e00943e3850b0ab614a40c4852715d2013400187cd0032113c3c8809b02920404278838f011a012a00cc05f0fb2004c00387d3004e142c2ad8527060e01340f787db00061f3413280190fad013e0268013000e1f4c01387c100061f340f787db09c6013c02387cf15d21ee414480510f7e032c3de81410f21013623f804d008e015c23f801300be1f6400387d3004e142c2ad80030f9a1f0c3a28ae90a52149c0108181060e0e4c02a83790736123c1a087cf0e42346403e86e10d4a0c9c2d183e70239015e009805f0fb2001c3e980270a16156c3e080030f8600942948527031201561c983150d5e1c043908b05092501460658a7b037d013602687d6809f058421981eb06790136234846308fe011c00c86710fb5011e00980070fa616cc2de89b90fb500664dc85c9012d004e02f87d9000e1f4c013850b0ab61f0400187cd0f86004c5c787db16362fb43df893f015619342d985bb0f7a19cc3eb847f07361194233846316be1f74023813f05d20bbc152821d15a62bbc1e7861d0bd207042a1832f031a058400c404780061f34039822f009e1f3a00cc7cf12fa09c2009c11900061f3451087c30026001c3e987c100be1f645f680190cda009c285855b0e8a05244b18b3b01fa080c0938285169e1ada009c6730c9a004a003c047000e024c3ed85b30031001e02387c100061f3400387dd009a032c0df85350a621e44183831f0822103c2ac87c716361efc15687d70236194c34484b70f72011457e8a4d06aa04fc1df84fe809b1f04001804d0f99001e02387c100061f34003804d8a3206fa003c0030f9a0c940df8007022201b2023c0510f7a1f0402380030f9a1f0c3a280cb037e01343c887b907ba1f6c3a687d680a31f0402380030f9a032c0df8791029203f406a804d13561ee2026c04700061f34065879117c61f02023c04d0fb6009c3eb80470037000c3e687dd00a6006c0b08433067a0f4c20f82d28037017c3ec8b0500061f343e187cf05da1f1c68c856100aa19cc33b86250c961704028801b083901566a4839b072212ba029c0030f9a18c432286630cc219c41918a7e808f1f0402687db00061f3401387c3154617b43eb847f08ca119c54a82ad0f7e01442198c19008d014600187cd0f9e0bb4027c07f0f8d0136001830309c62e643eb404787da2ae40df402d80062842013c7c1004e1ee4016811916361efc3eb87c303ba1f7405587bd127e16cc5bd83f509821f4c5f6804d05ce08ac027804705ba12ac1ec8070809f1934339893f072e164c6208aa4809b1f0c0ee87dd0c9a19cc49f839716f61d1415282ab008e31046038478805b009c3dc87c1005a1efc57c82a5054e1ef413487c100061f340d481be805b017c3ec80030f9a0a243ed8af9054a00b43de826903521f5c02685690ada1f4c3e384b1084212d423585c715de1cfc33482ca809b000c3e681f70fa612c424f8533092a0bec208840b036205ea016caf9054a089450687dd0cca1d6c3eb402780061f343e087c30fae009c14487db005a1ef40fe87dd0cca0854377402d804e1f5c2a681a700f1009e3e080030f9a009c3eb854d0f7e0374335802d0f7a18040d38133014a03cc09c82e1093a139c2878641084e0d72016c1510fa6000c3e6805f0fb20a9c127825f01aa00b42b387c70196026c1f68554805b000c3e6866b0a9a0a9c127825d031a168424e80cb054e093c12f80d500061f343c8809b07da15543e382e9027e03ec0a4804c804f1f5c0d987450232050c58d87bd02f21efa00ccb1b127e1efa009cb1b0f7d002614187be8007009c3e080290f22000c3eb80190f72153400487db0f86004c3ee828d005a1ef405587bf0cca1d3c2cb875b03a20f641be402d80321ee401387c100521e4400487db00061f5c2a687c30e8a085414687bd047e022c0278192804f000c3eb80190f72153400487db048a009c3ee84c10af607841d0861f0b661efc016864d071626841ec402780121f6c5ed87d700121f6c00c87b9048a000c2a680270c8e17a42a98687054a067a013caaf0c3500663eb80030032009c3e984b100a2014c3ee84c108ee00b2029c0510006127c25882e300121f6c32380530f7a1a740ce405380060b8c00487db00be1f6413481ab033a0fec13989bb154605640cf847f0492161c05840518006127c00487db054a01443ee86470d0e17a402987bd058a0b243df8249127e16cc30d405380121f6c32382a50d0e17a400184b107f6049426487cf06723382028c2a50d820b1c166818d0f7e0eec3de402d8eb617ec3318aee804f00643eb8027005a11fc00183fb00be1f6402887c708fa0f3414180b080a3017c3ec80090fb60a44024c1850b7a297a016c01900be1f642b480090fb610b4148402780be1f642b480090fb61224216801900121f6c24487d7004e2a8c3ee4027833600243ed84890366000c3e1874500a605fc3e340198f8200243ed805f0fb21f5c00c87d30ad207dc00183fb08361f7426080290f221f0c3a28027026e011c15282e7044608ac1b4823b13f61f3c65687f5005a0e7c577404789821d6c2fd869b0cc62bbc26b80b5079e))) (q (ReplayFast.packedGroup 6 0xd2024c08300dd00960038049004a1e4a024c049000e00fc029807b084630b401480ae8093329c01f807b00a621d400685bd0ad2061401a884d00fa012443283d30a2a187c10e857880c30034030407b800e01ec04980ae80f7001c19683c9015d009e013844080df022c04b4055812a140a01fc055007d01960458268809b132405e833a80330034032401180260044020806f009a002443c801900c901be2128010803709d400ac0290069004605883a7002202f4319807900ee021a008c04100160f4c00883a70026005404688fb160223cc06d800910da01bc05287f3003602ea037c07b012a01bc00c8344811b11fc00c89430069005600583d3074e171c2c183f1060200541d6861f05fe0d7c1b184f308aa027404b808d0165021e1d6830100ae10a4218843f012e04e4059808701e9002e04d85c7074e0104009800b0b6602de23f8676813702c41d3809b016e0064472847f017a250c479409b80220e9c05f855904ce159c56f807d016a026c3f540bf803202fc1d380c1016202f445683bd1155030603c80770e3d02fe00c80bf061600d205fc5b308fe245401a40bd80ae027a05dc013074e03942d485ab0b6611fc04f805701f228dc47940118012006400888eb000e024a058c3a70b52004c05880e50c1201042e88015075a1d9c17f8532816316a41d38007052202e2049c01100b200a443b408d81260234040409b8a9a027c04d84f5027a0ad200ec0b5003a02c205cc041016702cc58440b780f201dc39e40b58c6201e403b80b186021322057c00d006902ae0228bbf149902a60138760814f12dc02b8d6310d9028e0508b08808f028c02340a58daa26da001c1530005028e0ad80028143129c001409f8d2a069204dc6970349025e34d81a4812b135c0d2409385a20692046c2cf0349022e16d81a4810f0b340d240838bfa069203fc5f7034901f626081a480f3198c0d240778cc2069203ac08703a501ce008823480e3048417b401b8ad2006a037c45504a501b6258846a801f127c00740698b0a32f2026c5210099019e2c184c680cb106c01a405f819200d202ec4d1034901663d980110f61005e00b805c80af134c0d2405585c6000c02a80c30371015606788e480a7020c001404f801a013a028c2870005013e0088088809b042460f891c809719ac0db40478a06010624c8002807f0024438403980c221e2019c4cf056d00c63f280290fe100be01c8002805b018c4324025804a1f92013c0cd0005008605e8002803714842ad802b0042006c01381a504ee04aa013c01b13621ff200dc02b05c6006a010c02b0ab61f8401380130041009e15282b3054e06941a787e280431f84010802580520cda010c7fd05d216f43a486710d3e189c08f825e803b05bc0d2401b8fca000c0618b0b0052033c0194017802e082a00cc4a30005004e14f8002801b033c00140098526000a003c0c30007001c00480030fa6001c5fb89b5000d000e00382e313c2004c00680030f9a001c17187c30e8a0a440ce8b050c9a24fc33987d70b82006c1cd84651a6a333c21b82a5057e1ef4065826b0f22035407f4013800e0b8c0ce893f0b6616743eb400d801a0a44003400d80061f3400985b30fae003421c85190031003600987d70b66000c3e687c7001a1f7455180cb0f22006428c89e30a6a15642c283070f72011452684e906a9003600687cf00a6000c3e683ed15720062009c007127e0022006c05f0fb22c1462087c3082a004c3e3833b001a05ac33886770fba188c24583770e6e1f5c2ca816700ca01f2006c41500260cec3e3805f0fb22c1462087c30b6617043eb837306ee1c0439b801d0f7a003432384bf1ab633c2006c7d7082a0cec3e3852100be1f6400380030f861d143ee82cd0b2a158468c834d077e0f1400687b9004217a42f9869b040a12dc39c4021836a2a4c07b401d80be1f6400387c30e8a04943ee8595073200fc3c887b90b0a0e1a009c0030f9a0c7c00382e300260066001895b0f99004e1f5836e800f001c3e980190fba004c4d887db004200743a58688803b009c00c87dd005a17bc00e8025027e1f0400387d30026017c3ec89b10fb61f5c00184e30f9a08bc3e387c3096e048c28085030866112c1df87cf0f2204940188331098a0514184878d005d00b600e8025027e001c3e980190fba004c02f87d913621f6c01387d70006138c3e6822f0f8e0084285868b00fa12dc3e784330a0100863e080070fa600643ee8013136200843ed40258f82001c3e980190fba004c4d887db05d200861568d36803b1f0402f87d900321f7400980070fa6009c285855b00061d14012802d0f220524020801d0042011c11082291a220d8408140478f8200b459d8790803b1f0401687910292017c3ec8013000e1f4c0138025000616fc023801d08b626a2023c0070fa6004c2db85bf0f8200643ee89b10fb61f0c37e84730ca212ec5af8d3680830524012850b0ab606144aa8225089225dc02085bf003a1c0423d40198026001c3e987c100061f34026804f03de00642d980470fae12742fb8a210292111a00cc0030f9a1f0400387d30026013402f87d9009e07bc01380250f8e142c2ad87c30a52149c0c48019093a166402a80510f9e10d4025405580061f340a48a2080a313c4276838f09721aba025c0030f9a0fb406587910292) (q (ReplayFast.packedGroup 5 0x28400e401380ba011a005c009001e21d40028017001a00d41c0805700d2000c01680a70026018c0598079013e001400580830c1600bc01b40138012008a001c0090026000c05c4013801200141e980130c42007c30f80710166020c02e8033005e01ca00bc00915da06da009c2370daa00bc02a400580560024007800d0036218401a8019005200c43ac84810026329c01c803d0ac6191c012802d011e06540c88a4d015628ec00b85df0a4602445b983310a7a18bc0568004804b0024006801b194e019401240398012010a014c00900ae003400d8ca7004b05ac2d9802380ea0092009c009001a008c009803880470024006801b0095007601f83aa801f013c0078028802f087c0af400f8026001c00b800d001e00240068039006a02342448407155a0c1c04a4017800e008c00680090072120400b801d009a00b4044856d0c8e0234042805b011e0634265832f008a0c1c037404d801201b4045800d007205ac2d9807500a1005e0d38017010e2cca018c0310f25008e0098022804b00840544023801a0094011800f801e0222011c00d009a0024011404d801a0134004809680a3003402f8760809b014c0578009001a001c00d88610e1e067200ec05f0fc9003e046807d010a01341e98081001e0072026c04d011a01f404980b4809b023403e804c80530034475800907ae21da012c013001a00d4012883f00a2026a012c025001206dc0068007006a00a401c879d0e8208fa012c00d004a022204dcbf10dd9025e02f882480cf26b405740458ada01141a8405780ae00aa001c0670005007e00f8002807700ec001409594fe000a00bc017000501b6036800281270b64001400f801e000a034c0690005023625880028117147c00140878aae000a042c49f000502060b8800280f73384001407593c6000a038c5c7000501be299800280cb160c00140638baa000a030c5190005016e1a4800280af1614001403f8636000a013c58b000500961fa80038006014a00cc05b0659000e001803f136200240018019194d000e004801300a6000c01f8025000e01842de8407015d00860108026804b06dc0014023800e00e2001c009001a01ec01a8029007e014c0038c2d010e01bc031800300ae10ec0148c2d0b7a00ac1e980b709f9000e03d8007007e00d40298029185a0094043806f00c616f41a2802300ca00ac5f380ef08fe000c0404023805230b403785bd0e821e743cb8405022a0c845f68baf05d60ddc382802300e21bac61086b90a1a0cd4042815d03da060403a408780520162001c003012a01ca03dc013007e2dd443c85bd07d101be2de811680cb068c03240438086) (ReplayFast.packedGroup 3 0x380090002003400a8058800300340048015185a003c0068009002a000c3c980531a2a04fc0058af9024200d43ae879d175e2c141bb87370df211cc3698067000a053c3b5806b00020b0a005c2730c9a09b2001c0670012003400a87b100ae000c03d80610041000e013806900050026007800910ea001400b838110ee003401a879b062e1d64430800b0fca00f44128011005a0cf40538049005e004c00c850300e60f641e78a8f129a02ca00cc0090082028a009c07f00ee027a008c009000a0f4c009801100c601c4059807900ba027c2818083005d004e00483d300ca00ec30c807f0106038c04c80131612))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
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
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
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
  intro h14 h28 h44 h56 h58 h59 h64 h74 h90 h94 h122 h123 h128 h188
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
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2478461 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4000,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u7 Z1143 7),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),Z2847⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4082,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1499 u89 89),Z2330,Z3226⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4148,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R u101 (R u65 Z1698 65) 101),(R Z2484 u128 128),Z3635⟩,⟨Z871,(R u101 Z1895 101),Z2684,Z3930⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4016,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1184,Z2200,(R Z2911 u128 128)⟩,⟨⟨(R u71 Z368 71),Z4099,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u94 Z1546 94),Z2367,Z3319⟩,⟨⟨(R u7 Z713 7),Z4165,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1754,Z2541,Z3745⟩,⟨Z947,(R u101 Z1934 101),(R u37 Z2712 37),Z3948⟩⟩,⟨⟨⟨Z158,Z4049,Z158,Z158⟩,Z1224,Z2257,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u74 Z477 74),Z4116,(R u74 Z477 74),(R u74 Z477 74)⟩,Z1577,Z2389,Z3390⟩,⟨Z764,Z1818,(R (R Z2615 u59 59) u179 179),Z3895⟩,⟨Z1006,Z2022,Z2773,(R Z3965 u14 14)⟩⟩,⟨⟨⟨Z191,Z4065,Z191,Z191⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2275,(R u121 Z3142 121)⟩,⟨⟨Z509,Z4132,Z509,Z509⟩,Z1603,Z2434,Z3501⟩,⟨Z802,Z1866,Z2655,Z3913⟩,⟨Z1077,(R u57 Z2070 57),Z2797,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4004,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1158 71),(R u74 Z2147 74),Z2886⟩,⟨⟨(R u7 Z339 7),Z4087,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u94 (R u90 Z1533 90) 94),Z2341,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨⟨(R u74 Z576 74),Z4152,(R u74 Z576 74),(R u74 Z576 74)⟩,Z1724,Z2488,Z3651⟩,⟨Z883,(R u101 Z1901 101),Z2688,Z3934⟩⟩,⟨⟨⟨Z88,Z4037,Z88,Z88⟩,Z1196,(R Z2217 u123 123),(R u57 Z2926 57)⟩,⟨⟨Z387,Z4104,Z387,Z387⟩,Z1555,Z2371,Z3327⟩,⟨(R u7 Z723 7),Z1760,(R (R Z2563 u58 58) u178 178),Z3754⟩,⟨Z958,(R u101 Z1941 101),(R u101 Z2729 101),Z3952⟩⟩,⟨⟨⟨Z163,Z4053,Z163,Z163⟩,Z1228,Z2261,(R u57 Z3110 57)⟩,⟨⟨(R u74 Z481 74),Z4120,(R u74 Z481 74),(R u74 Z481 74)⟩,Z1584,Z2404,Z3430⟩,⟨Z777,Z1831,(R (R Z2620 u59 59) u179 179),Z3899⟩,⟨(R (R Z1020 u82 82) u92 92),(R Z2035 u56 56),Z2781,(R Z3969 u14 14)⟩⟩,⟨⟨⟨Z289,Z4069,Z289,Z289⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),(R u37 Z2284 37),(R u121 Z3150 121)⟩,⟨⟨Z522,(R Z4136 u56 56),Z522,Z522⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2450,Z3522⟩,⟨Z807,Z1870,Z2662,Z3918⟩,⟨(R (R Z1097 u30 30) u150 150),(R u57 Z2083 57),Z2806,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4008,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1167 71),(R u74 Z2161 74),Z2892⟩,⟨⟨(R u7 Z343 7),Z4091,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u94 (R u90 Z1537 90) 94),(R Z2353 u14 14),Z3253⟩,⟨⟨(R Z597 u92 92),Z4156,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1729,(R u57 Z2499 57),Z3666⟩,⟨Z921,(R u37 Z1907 37),Z2692,(R Z3939 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4041,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1209,(R Z2222 u123 123),(R u121 Z2939 121)⟩,⟨⟨(R (R Z410 u10 10) u137 137),Z4108,(R (R Z410 u10 10) u137 137),(R (R Z410 u10 10) u137 137)⟩,Z1559,Z2378,Z3353⟩,⟨(R u71 Z740 71),Z1773,(R (R Z2589 u82 82) u122 122),Z3820⟩,⟨Z969,(R u37 (R u7 Z1971 7) 37),Z2748,(R Z3956 u56 56)⟩⟩,⟨⟨⟨Z183,Z4057,Z183,Z183⟩,(R u57 Z1250 57),Z2265,(R u57 Z3117 57)⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R Z4124 u56 56),(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,Z1589,Z2411,Z3449⟩,⟨(R Z782 u14 14),(R (R Z1842 u44 44) u164 164),(R Z2642 u123 123),Z3905⟩,⟨Z1032,Z2053,Z2788,(R Z3973 u14 14)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4073,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z1393 u89 89) u123 123),(R u101 Z2304 101),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨Z535,Z4140,Z535,Z535⟩,(R u94 Z1634 94),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3548⟩,⟨(R u1 Z823 1),(R u37 Z1879 37),Z2675,Z3922⟩,⟨(R u94 Z1116 94),(R u121 Z2100 121),(R Z2829 u56 56),Z3990⟩⟩⟩,⟨⟨⟨⟨Z35,Z4012,Z35,Z35⟩,(R u71 Z1174 71),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z2906 u128 128)⟩,⟨⟨(R u71 Z363 71),(R Z4095 u56 56),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u94 Z1542 94),Z2359,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u94 (R u74 Z695 74) 94),Z4160,(R u94 (R u74 Z695 74) 94),(R u94 (R u74 Z695 74) 94)⟩,Z1737,(R u121 Z2523 121),Z3691⟩,⟨Z935,(R u37 Z1914 37),Z2700,Z3944⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4045,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1217,Z2253,Z3052⟩,⟨⟨(R u90 (R u74 Z469 74) 90),Z4112,(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,Z1564,Z2383,Z3384⟩,⟨(R u71 Z748 71),Z1799,Z2594,Z3825⟩,⟨(R (R Z992 u28 28) u148 148),(R u101 (R u71 Z1997 71) 101),Z2762,(R Z3960 u14 14)⟩⟩,⟨⟨⟨Z187,(R Z4061 u56 56),Z187,Z187⟩,Z1341,Z2269,(R u121 Z3132 121)⟩,⟨⟨Z497,Z4128,Z497,Z497⟩,Z1595,Z2420,Z3475⟩,⟨Z794,Z1849,Z2647,Z3909⟩,⟨(R Z1070 u69 69),Z2057,Z2793,(R Z3977 u14 14)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4077,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z1471 u30 30) u157 157),(R u101 Z2320 101),(R u94 Z3193 94)⟩,⟨⟨Z546,Z4144,Z546,Z546⟩,(R u37 (R u1 Z1672 1) 37),Z2470,Z3611⟩,⟨(R u65 Z856 65),(R u101 Z1889 101),Z2679,Z3926⟩,⟨(R u7 Z1135 7),Z2112,Z2837,(R Z3995 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4001,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u7 Z1146 7),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z2850⟩,⟨⟨Z334,Z4083,Z334,Z334⟩,(R u94 (R u90 Z1527 90) 94),Z2332,Z3231⟩,⟨⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),(R Z4149 u56 56),(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140)⟩,(R u101 (R u65 Z1703 65) 101),(R Z2485 u128 128),Z3644⟩,⟨Z876,(R u101 Z1896 101),Z2685,(R Z3931 u56 56)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4034,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z1187,Z2201,(R u57 Z2923 57)⟩,⟨⟨(R u71 Z369 71),Z4100,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u94 Z1550 94),Z2368,Z3321⟩,⟨⟨(R u7 Z714 7),Z4166,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1755,Z2551,Z3746⟩,⟨Z948,(R u101 Z1936 101),(R u37 Z2714 37),Z3949⟩⟩,⟨⟨⟨Z160,Z4050,Z160,Z160⟩,Z1225,Z2258,(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨(R u90 (R u74 Z478 74) 90),Z4117,(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,Z1579,Z2392,Z3424⟩,⟨Z768,Z1819,(R (R Z2616 u59 59) u179 179),Z3896⟩,⟨(R (R Z1017 u82 82) u92 92),Z2026,(R Z2774 u56 56),(R Z3966 u14 14)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z4066,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2276,(R u121 Z3143 121)⟩,⟨⟨Z512,Z4133,Z512,Z512⟩,Z1606,Z2435,Z3505⟩,⟨Z803,Z1867,Z2656,Z3914⟩,⟨Z1080,(R u57 Z2074 57),Z2798,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4005,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1161 71),(R u74 Z2152 74),Z2888⟩,⟨⟨(R u7 Z340 7),Z4088,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u94 Z1534 94),Z2343,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨⟨Z577,Z4153,Z577,Z577⟩,Z1726,(R u57 Z2490 57),Z3661⟩,⟨(R Z889 u26 26),(R u101 (R Z1904 u69 69) 101),Z2689,Z3935⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4038,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1199,(R Z2219 u123 123),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z398 1),Z4105,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1556,Z2372,Z3328⟩,⟨(R u7 Z725 7),Z1762,(R (R Z2565 u58 58) u178 178),Z3756⟩,⟨Z961,Z1957,(R u101 Z2734 101),Z3953⟩⟩,⟨⟨⟨Z164,Z4054,Z164,Z164⟩,Z1229,Z2262,(R u57 Z3111 57)⟩,⟨⟨(R u90 (R u74 Z482 74) 90),Z4121,(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,Z1585,Z2406,Z3443⟩,⟨Z778,Z1837,Z2627,Z3900⟩,⟨(R Z1021 u92 92),Z2048,Z2783,(R Z3970 u14 14)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4070,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),(R u37 Z2285 37),Z3158⟩,⟨⟨Z525,Z4137,Z525,Z525⟩,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3524⟩,⟨Z810,(R u37 Z1873 37),Z2663,Z3919⟩,⟨(R (R Z1098 u30 30) u150 150),Z2086,Z2817,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4009,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1169 71),(R Z2164 u122 122),Z2897⟩,⟨⟨(R u7 Z344 7),Z4092,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u94 (R u90 Z1538 90) 94),(R Z2354 u14 14),Z3257⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z4157,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,Z1732,(R u57 Z2503 57),Z3668⟩,⟨Z922,(R u37 Z1910 37),Z2693,Z3940⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4042,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1212,Z2250,(R u121 Z2940 121)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4109,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1560,Z2380,Z3372⟩,⟨(R u71 Z742 71),Z1787,(R (R Z2591 u82 82) u122 122),Z3821⟩,⟨Z970,(R u37 (R u7 Z1973 7) 37),Z2753,Z3957⟩⟩,⟨⟨⟨Z184,Z4058,Z184,Z184⟩,(R u57 Z1251 57),Z2266,(R u57 Z3118 57)⟩,⟨⟨(R u74 Z488 74),(R Z4125 u56 56),(R u74 Z488 74),(R u74 Z488 74)⟩,Z1590,Z2414,Z3469⟩,⟨Z788,(R (R Z1843 u44 44) u164 164),(R Z2644 u123 123),Z3906⟩,⟨(R Z1046 u5 5),Z2054,Z2790,(R Z3974 u14 14)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4074,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1447,(R u101 Z2313 101),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨Z538,Z4141,Z538,Z538⟩,(R (R Z1657 u92 92) u128 128),Z2462,Z3550⟩,⟨(R u1 Z825 1),(R u37 Z1880 37),Z2676,Z3923⟩,⟨(R Z1125 u82 82),(R u121 Z2102 121),(R Z2830 u56 56),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4013 u56 56),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u71 Z1175 71),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z2907 u128 128)⟩,⟨⟨(R u71 Z365 71),(R Z4096 u56 56),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u94 (R u90 Z1543 90) 94),Z2361,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u94 (R u74 Z697 74) 94),(R Z4162 u56 56),(R u94 (R u74 Z697 74) 94),(R u94 (R u74 Z697 74) 94)⟩,Z1750,(R u121 Z2525 121),Z3704⟩,⟨Z938,(R u37 Z1915 37),(R u37 Z2703 37),Z3945⟩⟩,⟨⟨⟨Z141,(R Z4046 u56 56),Z141,Z141⟩,Z1220,Z2254,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R u74 Z470 74),Z4113,(R u74 Z470 74),(R u74 Z470 74)⟩,Z1565,Z2385,Z3385⟩,⟨(R u71 Z749 71),Z1813,Z2606,Z3854⟩,⟨(R (R Z994 u28 28) u148 148),(R u101 (R u71 Z1999 71) 101),Z2770,(R Z3961 u14 14)⟩⟩,⟨⟨⟨Z188,Z4062,Z188,Z188⟩,Z1358,Z2270,(R u121 Z3136 121)⟩,⟨⟨Z499,Z4129,Z499,Z499⟩,Z1597,Z2427,Z3489⟩,⟨Z799,Z1851,Z2649,Z3910⟩,⟨(R Z1072 u69 69),Z2059,Z2794,(R Z3978 u14 14)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4078,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1472 u30 30) u157 157),(R u101 Z2322 101),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z551,Z4145,Z551,Z551⟩,(R u37 (R u1 Z1677 1) 37),Z2479,Z3613⟩,⟨(R (R Z859 u82 82) u89 89),(R u101 Z1890 101),Z2680,Z3927⟩,⟨(R u7 Z1137 7),Z2117,Z2839,Z3996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4002,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1148 7),(R (R (R Z2142 u10 10) u58 58) u170 170),Z2855⟩,⟨⟨(R u7 Z336 7),Z4085,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u94 (R u90 Z1531 90) 94),Z2335,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨⟨(R u74 Z573 74),Z4150,(R u74 Z573 74),(R u74 Z573 74)⟩,(R u101 (R u65 Z1704 65) 101),(R Z2486 u128 128),Z3645⟩,⟨Z877,(R u101 Z1898 101),Z2686,(R Z3932 u56 56)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4035,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1193,Z2203,(R u57 Z2924 57)⟩,⟨⟨(R u71 Z370 71),Z4101,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1553,Z2369,Z3322⟩,⟨⟨(R u7 Z716 7),Z4167,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1758,Z2560,Z3752⟩,⟨Z950,(R u101 Z1937 101),(R u37 Z2716 37),Z3950⟩⟩,⟨⟨⟨Z161,Z4051,Z161,Z161⟩,Z1226,Z2259,Z3105⟩,⟨⟨(R u74 Z479 74),Z4118,(R u74 Z479 74),(R u74 Z479 74)⟩,Z1580,Z2394,Z3425⟩,⟨Z775,Z1822,(R (R Z2618 u59 59) u179 179),(R Z3897 u14 14)⟩,⟨(R (R Z1018 u82 82) u92 92),Z2029,(R Z2776 u56 56),(R Z3967 u14 14)⟩⟩,⟨⟨⟨Z286,Z4067,Z286,Z286⟩,Z1384,(R u37 Z2278 37),(R u121 Z3144 121)⟩,⟨⟨Z515,Z4134,Z515,Z515⟩,Z1614,Z2439,Z3506⟩,⟨Z804,Z1868,Z2657,Z3915⟩,⟨Z1083,(R u57 Z2076 57),Z2799,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4006,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1163 71),(R u74 Z2156 74),Z2889⟩,⟨⟨(R u7 Z341 7),Z4089,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u94 Z1535 94),Z2346,Z3251⟩,⟨⟨Z579,(R Z4154 u56 56),Z579,Z579⟩,Z1727,(R u57 Z2493 57),Z3663⟩,⟨Z917,Z1905,Z2690,Z3936⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4039,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1205 u56 56),(R Z2220 u123 123),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z401 1),Z4106,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1557,Z2373,Z3351⟩,⟨(R u71 Z736 71),Z1763,(R (R Z2567 u58 58) u178 178),Z3757⟩,⟨Z964,Z1958,(R u101 Z2738 101),Z3954⟩⟩,⟨⟨⟨Z179,Z4055,Z179,Z179⟩,Z1232,Z2263,(R u57 Z3112 57)⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4122,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,Z1586,Z2408,Z3445⟩,⟨(R Z779 u14 14),(R (R Z1839 u44 44) u164 164),Z2632,Z3901⟩,⟨(R (R Z1022 u82 82) u92 92),Z2049,Z2784,(R Z3971 u14 14)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4071,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u37 Z2287 37),Z3166⟩,⟨⟨Z526,Z4138,Z526,Z526⟩,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3525⟩,⟨(R u1 Z814 1),(R u37 Z1875 37),Z2667,Z3920⟩,⟨(R (R Z1100 u30 30) u150 150),(R u121 Z2093 121),Z2821,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4010,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1171 71),Z2170,Z2898⟩,⟨⟨(R Z360 u136 136),Z4093,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u94 (R u90 Z1539 90) 94),Z2356,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R Z647 u69 69),(R Z4158 u56 56),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1734,(R u121 Z2516 121),Z3670⟩,⟨Z924,(R u37 Z1911 37),Z2696,Z3941⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4043,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1213,Z2251,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z424 65),(R Z4110 u56 56),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1562,Z2381,Z3373⟩,⟨(R u71 Z745 71),Z1788,(R (R Z2592 u82 82) u122 122),Z3823⟩,⟨Z976,(R u37 (R u7 Z1974 7) 37),Z2758,Z3958⟩⟩,⟨⟨⟨Z185,Z4059,Z185,Z185⟩,(R u57 Z1253 57),Z2267,(R u57 Z3123 57)⟩,⟨⟨Z493,Z4126,Z493,Z493⟩,Z1592,Z2415,Z3470⟩,⟨Z790,(R (R Z1844 u44 44) u164 164),(R Z2645 u123 123),Z3907⟩,⟨(R Z1049 u5 5),Z2055,Z2791,(R Z3975 u14 14)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4075 u56 56),(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1469 u30 30) u157 157),(R u101 Z2316 101),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨⟨Z540,Z4142,Z540,Z540⟩,Z1659,Z2463,Z3608⟩,⟨(R u65 Z849 65),(R u37 Z1885 37),Z2677,Z3924⟩,⟨Z1129,(R u121 Z2106 121),Z2833,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4014,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1182,(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z2909 u128 128)⟩,⟨⟨(R u71 Z366 71),Z4097,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u94 (R u90 Z1544 90) 94),Z2362,(R Z3263 u123 123)⟩,⟨⟨(R u7 Z707 7),(R Z4163 u56 56),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1751,(R u121 Z2529 121),Z3742⟩,⟨Z940,(R u101 Z1932 101),(R u37 Z2706 37),Z3946⟩⟩,⟨⟨⟨Z155,Z4047,Z155,Z155⟩,Z1221,Z2255,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4114,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,Z1566,Z2386,Z3386⟩,⟨(R u71 Z751 71),Z1814,Z2610,Z3866⟩,⟨(R (R Z995 u28 28) u148 148),(R u101 (R u71 Z2000 71) 101),Z2771,(R Z3963 u14 14)⟩⟩,⟨⟨⟨Z189,Z4063,Z189,Z189⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2271,(R u121 Z3137 121)⟩,⟨⟨Z500,Z4130,Z500,Z500⟩,Z1598,Z2430,Z3495⟩,⟨Z800,Z1853,Z2650,Z3911⟩,⟨(R Z1073 u69 69),Z2064,Z2795,(R Z3979 u14 14)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4079,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1473 u157 157),Z2325,Z3211⟩,⟨⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),Z4146,(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140)⟩,(R u37 (R u1 Z1678 1) 37),(R Z2482 u128 128),Z3632⟩,⟨Z865,(R u101 Z1891 101),Z2682,Z3928⟩,⟨(R u7 Z1139 7),Z2122,Z2841,Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4003,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u7 Z1149 7),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z2858⟩,⟨⟨(R u7 Z338 7),Z4086,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u94 (R u90 Z1532 90) 94),Z2340,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨⟨(R u74 Z574 74),Z4151,(R u74 Z574 74),(R u74 Z574 74)⟩,Z1712,(R Z2487 u128 128),Z3647⟩,⟨Z880,(R u101 Z1899 101),Z2687,Z3933⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4036,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1194,Z2205,(R u57 Z2925 57)⟩,⟨⟨Z386,Z4103,Z386,Z386⟩,Z1554,Z2370,Z3324⟩,⟨(R u7 Z722 7),Z1759,(R (R Z2562 u58 58) u178 178),Z3753⟩,⟨Z952,(R u101 Z1939 101),(R Z2722 u181 181),Z3951⟩⟩,⟨⟨⟨Z162,Z4052,Z162,Z162⟩,Z1227,Z2260,(R u57 Z3106 57)⟩,⟨⟨(R u90 (R u74 Z480 74) 90),Z4119,(R u90 (R u74 Z480 74) 90),(R u90 (R u74 Z480 74) 90)⟩,Z1583,Z2401,Z3427⟩,⟨Z776,Z1825,(R (R Z2619 u59 59) u179 179),(R Z3898 u14 14)⟩,⟨(R Z1019 u82 82),(R Z2034 u56 56),Z2780,(R Z3968 u14 14)⟩⟩,⟨⟨⟨Z288,Z4068,Z288,Z288⟩,(R (R Z1388 u89 89) u92 92),(R u37 Z2281 37),(R u121 Z3149 121)⟩,⟨⟨Z519,Z4135,Z519,Z519⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2444,Z3519⟩,⟨Z805,Z1869,Z2661,Z3916⟩,⟨Z1089,(R u57 Z2080 57),Z2804,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4007,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1165 71),(R u74 Z2158 74),Z2891⟩,⟨⟨(R u7 Z342 7),Z4090,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u94 Z1536 94),(R Z2351 u14 14),Z3252⟩,⟨⟨Z590,Z4155,Z590,Z590⟩,Z1728,(R u57 Z2497 57),Z3665⟩,⟨Z919,(R u37 Z1906 37),Z2691,Z3937⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4040,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1206 u56 56),(R Z2221 u123 123),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u1 Z402 1),Z4107,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1558,Z2374,Z3352⟩,⟨(R u71 Z739 71),Z1765,(R Z2588 u122 122),Z3816⟩,⟨Z966,(R u37 (R u7 Z1962 7) 37),(R u101 Z2742 101),Z3955⟩⟩,⟨⟨⟨Z181,Z4056,Z181,Z181⟩,(R u57 Z1248 57),Z2264,(R u57 Z3116 57)⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4123,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,Z1588,Z2409,Z3446⟩,⟨(R Z780 u14 14),(R (R Z1840 u44 44) u164 164),(R Z2641 u123 123),Z3902⟩,⟨Z1028,Z2051,Z2786,(R Z3972 u14 14)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4072,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R Z1392 u92 92) u123 123),(R u37 Z2290 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨Z529,Z4139,Z529,Z529⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3545⟩,⟨(R u1 Z817 1),(R u37 Z1876 37),Z2674,Z3921⟩,⟨(R (R Z1102 u30 30) u150 150),(R u121 Z2096 121),Z2824,Z3989⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4011,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z1172 71),Z2188,Z2904⟩,⟨⟨(R u71 Z362 71),Z4094,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u94 Z1540 94),Z2358,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u94 (R u74 Z690 74) 94),Z4159,(R u94 (R u74 Z690 74) 94),(R u94 (R u74 Z690 74) 94)⟩,Z1735,(R u121 Z2519 121),Z3689⟩,⟨Z926,(R u37 Z1913 37),Z2697,Z3943⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4044,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1215,Z2252,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123)⟩,⟨⟨(R u74 Z467 74),Z4111,(R u74 Z467 74),(R u74 Z467 74)⟩,Z1563,Z2382,Z3382⟩,⟨(R u71 Z746 71),Z1791,(R (R Z2593 u82 82) u122 122),Z3824⟩,⟨Z982,(R u101 (R u71 Z1988 71) 101),Z2760,Z3959⟩⟩,⟨⟨⟨Z186,Z4060,Z186,Z186⟩,(R u57 Z1254 57),Z2268,(R u57 Z3124 57)⟩,⟨⟨Z496,Z4127,Z496,Z496⟩,Z1594,Z2418,Z3472⟩,⟨Z791,Z1845,(R Z2646 u123 123),Z3908⟩,⟨Z1054,Z2056,Z2792,(R (R Z3976 u14 14) u56 56)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4076,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z1470 u30 30) u157 157),(R u101 Z2317 101),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨Z541,(R Z4143 u56 56),Z541,Z541⟩,(R u37 (R u1 Z1666 1) 37),Z2468,Z3610⟩,⟨(R u65 Z853 65),(R u37 (R Z1888 u5 5) 37),Z2678,Z3925⟩,⟨(R u7 Z1132 7),(R u121 Z2109 121),Z2834,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4015,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1183,(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z2910 u128 128)⟩,⟨⟨(R u71 Z367 71),Z4098,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u94 (R u90 Z1545 90) 94),Z2366,Z3318⟩,⟨⟨(R u7 Z710 7),(R Z4164 u56 56),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1752,Z2537,Z3743⟩,⟨Z945,(R u101 Z1933 101),(R u37 Z2710 37),Z3947⟩⟩,⟨⟨⟨Z157,Z4048,Z157,Z157⟩,Z1223,Z2256,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z4115,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,Z1569,Z2388,Z3388⟩,⟨Z758,Z1817,Z2613,Z3868⟩,⟨(R (R Z996 u28 28) u148 148),Z2011,Z2772,(R Z3964 u14 14)⟩⟩,⟨⟨⟨Z190,Z4064,Z190,Z190⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2273,(R u121 Z3138 121)⟩,⟨⟨Z503,Z4131,Z503,Z503⟩,Z1600,Z2432,Z3500⟩,⟨Z801,Z1865,Z2651,Z3912⟩,⟨Z1076,(R u57 Z2067 57),Z2796,Z3980⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4080,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u94 Z1475 94),Z2329,Z3225⟩,⟨⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),Z4147,(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140)⟩,(R u101 (R u65 Z1692 65) 101),Z2483,Z3633⟩,⟨Z868,(R u101 Z1892 101),Z2683,Z3929⟩,⟨(R u7 Z1141 7),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2843,Z3998⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478461 ok2478461)
