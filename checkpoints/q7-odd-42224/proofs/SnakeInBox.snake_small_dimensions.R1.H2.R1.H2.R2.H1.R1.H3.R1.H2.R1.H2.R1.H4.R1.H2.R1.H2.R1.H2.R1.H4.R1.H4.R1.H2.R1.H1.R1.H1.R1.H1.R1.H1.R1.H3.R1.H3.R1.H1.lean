import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2478545 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 100066027552796) (lf 286725) (lf 286725)) (lf 2751766537) (lf 909391) (lf 8389615723)) (node (node (lf 1302663) (lf 116560715481146) (lf 1302663) (lf 1302663)) (lf 106114751783085) (lf 9224371956933029675162) (lf 3162383)) (node (node (lf 7896026205551422750854) (lf 139652339056726) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 9224227824150619963546) (lf 1859683) (lf 3375445)) (node (lf 53328528744465) (lf 106115624206496) (lf 139104396091597) (lf 3473789))) (node (node (node (lf 4630814725) (lf 12214255656) (lf 4630814725) (lf 4630814725)) (lf 26941055131685) (lf 5839167571) (lf 16846119099)) (node (node (lf 11879456905) (lf 126456722931776) (lf 11879456905) (lf 11879456905)) (lf 3959840787) (lf 68725718556701) (lf 3211553)) (node (lf 10404368998033204142098) (lf 8389107741) (lf 13134568224772871192612) (lf 3244383)) (node (lf 8264866511433774596240) (lf 55531042086981) (lf 69826438324327) (lf 11543085063))) (node (node (node (lf 1122313) (lf 102266124582956) (lf 1122313) (lf 1122313)) (lf 8707709976289488437388) (lf 1531274456545656852) (lf 2089087)) (node (node (lf 1946329107) (lf 16912449603) (lf 1946329107) (lf 1946329107)) (lf 30239992635415) (lf 9298167940976408625308) (lf 3424565)) (node (lf 121508719730829) (lf 69823350956079) (lf 16108011748) (lf 3539301)) (node (lf 3020202019) (lf 180325276237832) (lf 1657386792662171728) (lf 15033171975))) (node (node (node (lf 9887797112474236461060) (lf 13087719478) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 12819226791) (lf 1843413) (lf 3227907)) (node (node (lf 954848893111279762) (lf 16912449615) (lf 954848893111279762) (lf 954848893111279762)) (lf 4362412057) (lf 140202699579551) (lf 3342661)) (node (lf 6375858207) (lf 105015911309487) (lf 68727060930661) (lf 3457393)) (node (lf 125355869642884) (lf 6241755205) (lf 811091) (lf 102264782405656)))) (node (node (node (node (lf 1335429) (lf 13087506460) (lf 1335429) (lf 1335429)) (lf 32438747504683) (lf 1958095) (lf 8523833435)) (node (node (lf 1695919) (lf 126456320278586) (lf 1695919) (lf 1695919)) (lf 132504104607917) (lf 53332555816989) (lf 3293455)) (node (node (lf 2214797333) (lf 138553498501216) (lf 2214797333) (lf 2214797333)) (lf 4362575931) (lf 7181492323) (lf 3490133)) (node (lf 106113677910173) (lf 680003) (lf 139104127590573) (lf 3383707))) (node (node (node (lf 10000375941) (lf 1597480) (lf 10000375941) (lf 10000375941)) (lf 97318390292621) (lf 5839151123) (lf 1711436586065559612)) (node (node (lf 1543675923) (lf 14227767363) (lf 1543675923) (lf 1543675923)) (lf 12550824099) (lf 139103053766813) (lf 3522851)) (node (lf 120409073868947) (lf 139101174472891) (lf 1062975421309026468) (lf 3375457)) (node (lf 11208532131) (lf 1026937276964839618) (lf 140203907735787) (lf 12482723847))) (node (node (node (lf 2751602697) (lf 13892943916) (lf 2751602697) (lf 2751602697)) (lf 4228243499) (lf 990909030104334484) (lf 14093884496544902398014)) (node (node (lf 46731190542357) (lf 14227767375) (lf 46731190542357) (lf 46731190542357)) (lf 104465887019174) (lf 53332690034719) (lf 3359035)) (node (lf 8117414157133615939724) (lf 69823216672799) (lf 109412288176133265261609002) (lf 3457383)) (node (lf 2751766533) (lf 1695949) (lf 1657386792527724592) (lf 15435874311))) (node (node (node (lf 112710479126669) (lf 117659958689846) (lf 112710479126669) (lf 112710479126669)) (lf 1450033) (lf 1794139) (lf 3326211)) (node (node (lf 47830433718291) (lf 117661971955796) (lf 47830433718291) (lf 47830433718291)) (lf 94905178115550791936065562) (lf 53332690051153) (lf 3408201)) (node (lf 10671579287) (lf 140200551866527) (lf 68727060930605) (lf 3359091)) (node (lf 56628540153895) (lf 14832771277) (lf 2056419) (lf 10201194520)))) (node (node (node (node (lf 1335443) (lf 117658213859356) (lf 1335443) (lf 1335443)) (lf 102816082665643) (lf 62128917192781) (lf 17114833147)) (node (node (lf 5435957261) (lf 12885450816) (lf 5435957261) (lf 5435957261)) (lf 1080961229026328720) (lf 53332555767885) (lf 3522841)) (node (node (lf 10268893333) (lf 138553766936676) (lf 10268893333) (lf 10268893333)) (lf 33539064438813) (lf 15772475619) (lf 3424599)) (node (lf 106113677893785) (lf 1728707) (lf 9298226494919463764140) (lf 3506559))) (node (node (node (lf 73735) (lf 14362001448) (lf 73735) (lf 73735)) (lf 130304812884139) (lf 8043744303020015894674) (lf 139105067180221)) (node (node (lf 10403094675) (lf 15033172035) (lf 10403094675) (lf 10403094675)) (lf 499749) (lf 139103322218653) (lf 3391789)) (node (lf 51129237020685) (lf 106115557073053) (lf 13208400238163494748198) (lf 3490145)) (node (lf 12013854883) (lf 98531217821735768159698950) (lf 140203773485231) (lf 1105987))) (node (node (node (lf 79174032212100) (lf 125355869110316) (lf 79174032212100) (lf 79174032212100)) (lf 7449600047) (lf 12618104422856248672278) (lf 140204578824415)) (node (node (lf 1946329093) (lf 15033172047) (lf 1946329093) (lf 1946329093)) (lf 855784546461073558) (lf 69825364451415) (lf 3277119)) (node (lf 2214846487) (lf 106115691405487) (lf 16040943787) (lf 3441003)) (node (lf 6778363941) (lf 1794255) (lf 1085498367919390896) (lf 16912449543))) (node (node (node (lf 112711552966797) (lf 131953610063926) (lf 112711552966797) (lf 112711552966797)) (lf 35737416605737) (lf 104576584825608357357961242) (lf 3482023)) (node (node (lf 47832446984211) (lf 131955623329876) (lf 47832446984211) (lf 47832446984211)) (lf 105015911276699) (lf 1585320401457348640) (lf 3162443)) (node (lf 14966579351) (lf 9371806279240076607646) (lf 59930162339885) (lf 3252619)) (node (lf 127005338427555) (lf 13758931085) (lf 8523800679) (lf 123155503644696)))) (node (node (node (node (lf 4630585349) (lf 131951865233436) (lf 4630585349) (lf 4630585349)) (lf 1053937981860438178) (lf 62128917192721) (lf 17114816747)) (node (node (lf 10805715085) (lf 116561118134336) (lf 10805715085) (lf 10805715085)) (lf 450611) (lf 53332555702301) (lf 3326235)) (node (node (lf 1269787) (lf 139653412798566) (lf 1269787) (lf 1269787)) (lf 4362575901) (lf 59930162520101) (lf 3359067)) (node (lf 106113677861009) (lf 6778626117) (lf 62129856929839) (lf 10469212167))) (node (node (node (lf 1122439) (lf 16107044904) (lf 1122439) (lf 1122439)) (lf 8707709976289488486564) (lf 1531274456545771588) (lf 139105000063164)) (node (node (lf 7748434236364146507923) (lf 15435874371) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1499191) (lf 139103053652125) (lf 3178801)) (node (lf 88521223397525) (lf 864795044787617948) (lf 1071983720075411622) (lf 3391845)) (node (lf 1351717) (lf 4765294601) (lf 9372026984762365821102) (lf 14227767303))) (node (node (node (lf 24740957921293) (lf 139649520484396) (lf 24740957921293) (lf 24740957921293)) (lf 16040468655) (lf 999917328870719638) (lf 140203706269886)) (node (node (lf 117108525670547) (lf 15435874383) (lf 117108525670547) (lf 117108525670547)) (lf 3691323417) (lf 105785658223678075989245982) (lf 3375425)) (node (lf 4228112411) (lf 106115691372703) (lf 68727060930667) (lf 3309935)) (node (lf 125905692565637) (lf 1925339) (lf 974899) (lf 85772107743256))) (node (node (node (lf 9961593105864873607174) (lf 12482797626) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62125695672337) (lf 14832853147) (lf 3547567)) (node (node (lf 118209782161559) (lf 125358687682646) (lf 118209782161559) (lf 118209782161559)) (lf 138001260044443) (lf 15101321437) (lf 3342667)) (node (lf 53330676293663) (lf 11806208975238779502624) (lf 130307900350637) (lf 3375485)) (node (lf 1035927981531652230) (lf 8707854109071898083468) (lf 7986798647) (lf 138548666662936))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 102265050841116) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288670217) (lf 1712335) (lf 8389615707)) (node (node (lf 1433735) (lf 117660227125306) (lf 1433735) (lf 1433735)) (lf 132503030849709) (lf 1810525) (lf 3211535)) (node (node (lf 1253401) (lf 125359358771296) (lf 1253401) (lf 1253401)) (lf 9224218816401005428890) (lf 6913040483) (lf 3391829)) (node (lf 53330676293649) (lf 106115489988768) (lf 139104396091565) (lf 3506557))) (node (node (node (lf 78582687194285503361908741) (lf 12482723880) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 90673421238059478307651620) (lf 6107603027) (lf 2072701)) (node (node (lf 14026940553) (lf 131954281152576) (lf 14026940553) (lf 14026940553)) (lf 12550856883) (lf 68725718491165) (lf 3277089)) (node (lf 102815008792731) (lf 68723570745373) (lf 1603340847750348836) (lf 3277151)) (node (lf 8265006124671624741008) (lf 55531042021381) (lf 69826438291503) (lf 11543830572))) (node (node (node (lf 1677795333) (lf 105564659515436) (lf 1677795333) (lf 1677795333)) (lf 3288719399) (lf 14832804051) (lf 69826438225983)) (node (node (lf 5704425491) (lf 16913031292) (lf 5704425491) (lf 5704425491)) (lf 105015642841255) (lf 1826911) (lf 3473717)) (node (lf 6936696433977169445004) (lf 69823216705591) (lf 1925227) (lf 3359079)) (node (lf 6778298403) (lf 180325276221448) (lf 1657386792662171696) (lf 15033491552))) (node (node (node (lf 86321394720901) (lf 12214460470) (lf 86321394720901) (lf 86321394720901)) (lf 16040452263) (lf 1745049) (lf 3252619)) (node (node (lf 954846693886673028) (lf 16913129596) (lf 954846693886673028) (lf 954846693886673028)) (lf 1531963) (lf 8265145767599913156766) (lf 3227975)) (node (lf 10805829783) (lf 105015911309471) (lf 62129722662989) (lf 3482023)) (node (lf 1368103) (lf 5167947789) (lf 811059) (lf 105563317338136)))) (node (node (node (node (lf 1597573) (lf 10469629980) (lf 1597573) (lf 1597573)) (lf 32438613270563) (lf 1712209) (lf 8523833403)) (node (node (lf 927837191354318982) (lf 131953878499386) (lf 927837191354318982) (lf 927837191354318982)) (lf 132503030833297) (lf 68725718605909) (lf 3326223)) (node (node (lf 1677893641) (lf 139653010145376) (lf 1677893641) (lf 1677893641)) (lf 4094124077) (lf 6913024035) (lf 3539285)) (node (lf 106113677910169) (lf 811075) (lf 130307497500845) (lf 3408255))) (node (node (node (lf 11074183301) (lf 647208) (lf 11074183301) (lf 11074183301)) (lf 130304007577771) (lf 102157552558725185994768402) (lf 14020088513050138345532)) (node (node (lf 1812127763) (lf 14228676692) (lf 1812127763) (lf 1812127763)) (lf 12550824083) (lf 139103322218709) (lf 3211559)) (node (lf 981871590655615122) (lf 103916399599773) (lf 1892455) (lf 3408225)) (node (lf 11476967587) (lf 954875284410613892) (lf 140203907735783) (lf 12483354682))) (node (node (node (lf 2751668233) (lf 116559775957036) (lf 2751668233) (lf 2751668233)) (lf 7449468971) (lf 1761367) (lf 14093884496544365527102)) (node (node (lf 1677893637) (lf 14228774996) (lf 1677893637) (lf 1677893637)) (lf 104465887019158) (lf 69825498701911) (lf 3473723)) (node (lf 8117414155484147122316) (lf 96111964126363120197550110) (lf 16040960235) (lf 3506535)) (node (lf 6778331173) (lf 1679555) (lf 16175194349) (lf 15436144742))) (node (node (node (lf 112711552868493) (lf 123157516910646) (lf 112711552868493) (lf 112711552868493)) (lf 62125695688749) (lf 6376104027) (lf 3350935)) (node (node (lf 47830836387863) (lf 123159530176596) (lf 47830836387863) (lf 47830836387863)) (lf 94905178124557991190806554) (lf 53332690051105) (lf 3424585)) (node (lf 12819095707) (lf 140200551833775) (lf 62129722466349) (lf 3391859)) (node (lf 56628540137507) (lf 15906513101) (lf 2056403) (lf 13892780056)))) (node (node (node (node (lf 1597587) (lf 123155772080156) (lf 1597587) (lf 1597587)) (lf 102815948431523) (lf 7584096337) (lf 16980599019)) (node (node (lf 3288473609) (lf 13087801408) (lf 3288473609) (lf 3288473609)) (lf 1080969475564880016) (lf 68725987057749) (lf 3195163)) (node (node (lf 10805780631) (lf 139653278580836) (lf 10805780631) (lf 10805780631)) (lf 68723570860077) (lf 15504007331) (lf 3473751)) (node (lf 123705863938201) (lf 1859779) (lf 1957999) (lf 3539327))) (node (node (node (lf 188423) (lf 15033172008) (lf 188423) (lf 188423)) (lf 130304007577765) (lf 1744981) (lf 139105067049149)) (node (node (lf 10403111059) (lf 15033983072) (lf 10403111059) (lf 10403111059)) (lf 499733) (lf 139103053717709) (lf 3440941)) (node (lf 85837127663781805736280084) (lf 139101174472877) (lf 13208400242012120989734) (lf 3514795)) (node (lf 15235080355) (lf 963883583311200390) (lf 140203773452463) (lf 1597575))) (node (node (node (lf 83572078723204) (lf 126455380754476) (lf 83572078723204) (lf 83572078723204)) (lf 11879702699) (lf 12618104419007622332438) (lf 140204511707358)) (node (node (lf 5704491029) (lf 15034081376) (lf 5704491029) (lf 5704491029)) (lf 532535) (lf 52232909938719) (lf 3309887)) (node (lf 4228128799) (lf 106115691405471) (lf 9224444023324234498218) (lf 3539307)) (node (lf 55528357404677) (lf 1925327) (lf 1007735) (lf 16912539772))) (node (node (node (lf 918828891648401540) (lf 138550679928886) (lf 918828891648401540) (lf 918828891648401540)) (lf 26941055115281) (lf 14967087323) (lf 3490053)) (node (node (lf 84022336846697872777953286) (lf 138552693194836) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 105015911211163) (lf 12986944728738600452128) (lf 3195211)) (node (lf 1318945) (lf 1581121) (lf 139104396091627) (lf 3449251)) (node (lf 127005875298467) (lf 15906611405) (lf 8523800663) (lf 125354526933016)))) (node (node (node (node (lf 4630618117) (lf 138548935098396) (lf 4630618117) (lf 4630618117)) (lf 1053944579064430763) (lf 1080987069898670284) (lf 17114816731)) (node (node (lf 11879456909) (lf 117660629778496) (lf 11879456909) (lf 11879456909)) (lf 483379) (lf 68725987057693) (lf 3490077)) (node (node (lf 32437673631771) (lf 138554572243056) (lf 32437673631771) (lf 32437673631771)) (lf 8389140541) (lf 1603340847750594628) (lf 3440987)) (node (lf 123705863905425) (lf 6778691653) (lf 69826572574823) (lf 10470088732))) (node (node (node (lf 1237127) (lf 16912449576) (lf 1237127) (lf 1237127)) (lf 8707655931444491223180) (lf 1531274456545771540) (lf 139104999932092)) (node (node (lf 1220629) (lf 15436636262) (lf 1220629) (lf 1220629)) (lf 3691405335) (lf 9298167940976811344076) (lf 3211569)) (node (lf 88521223397517) (lf 1135011022429847708) (lf 1892581) (lf 3424613)) (node (lf 24741763391523) (lf 5436383241) (lf 9372026984762097385646) (lf 14228185172))) (node (node (node (lf 42334217707533) (lf 102266795671606) (lf 42334217707533) (lf 42334217707533)) (lf 11745452199) (lf 1761493) (lf 1148555359906676926)) (node (node (lf 86321931657349) (lf 15436734566) (lf 86321931657349) (lf 86321931657349)) (lf 532521) (lf 140202833862875) (lf 3506497)) (node (lf 6375596059) (lf 140200686117047) (lf 62129722712109) (lf 3375473)) (node (lf 94569074278532) (lf 1053962173398220994) (lf 1007715) (lf 10200875032))) (node (node (node (lf 1187975) (lf 13087752250) (lf 1187975) (lf 1187975)) (lf 62126769446953) (lf 14967070931) (lf 3383707)) (node (node (lf 118209782145171) (lf 126458199326806) (lf 118209782145171) (lf 118209782145171)) (lf 7010609527555859234970) (lf 15101321377) (lf 3440973)) (node (lf 53328528777241) (lf 869299194305052832) (lf 139104127639725) (lf 3391869)) (node (lf 22542605918217) (lf 663631) (lf 7986667575) (lf 139648178307096))))) (node (node (node (node (node (lf 1106053) (lf 105563585773596) (lf 1106053) (lf 1106053)) (lf 10920688686960707141640) (lf 1695943) (lf 8389615675)) (node (node (lf 1433759) (lf 123157785346106) (lf 1433759) (lf 1433759)) (lf 132504104607919) (lf 53332555817045) (lf 3244303)) (node (node (lf 2214797335) (lf 126458870415456) (lf 2214797335) (lf 2214797335)) (lf 9224227823600260169882) (lf 7181475939) (lf 3424597)) (node (lf 87045020344130017658339344) (lf 565315) (lf 132507057627309) (lf 3539325))) (node (node (node (lf 10000343173) (lf 12885426216) (lf 10000343173) (lf 10000343173)) (lf 90673421238059478307602444) (lf 5704933395) (lf 1711436586065690716)) (node (node (lf 11879587985) (lf 138551351017536) (lf 11879587985) (lf 11879587985)) (lf 12282388643) (lf 139103322218715) (lf 3359011)) (node (lf 102814874558611) (lf 106115557187757) (lf 15906676963) (lf 3318163)) (node (lf 1335331) (lf 97926681115943859833552900) (lf 110621361578709332567638062) (lf 12214255623))) (node (node (node (lf 2751537157) (lf 11543273516) (lf 2751537157) (lf 2751537157)) (lf 4228259887) (lf 14832804037) (lf 14093884496544902529118)) (node (node (lf 15944596496389) (lf 17046683715) (lf 15944596496389) (lf 15944596496389)) (lf 105015642841239) (lf 53332690034775) (lf 3506485)) (node (lf 8117288054694580748428) (lf 69823216705583) (lf 7315742763) (lf 3408231)) (node (lf 3020234789) (lf 876635) (lf 13577312605488510795824) (lf 15301640199))) (node (node (node (lf 95117487743109) (lf 13893025846) (lf 95117487743109) (lf 95117487743109)) (lf 16040583343) (lf 1843353) (lf 3285391)) (node (node (lf 954848893111279748) (lf 17046683727) (lf 954848893111279748) (lf 954848893111279748)) (lf 94905178124558541550665770) (lf 9371954918371161129118) (lf 3342663)) (node (lf 12819112095) (lf 140200551866551) (lf 62129722662957) (lf 3506545)) (node (lf 56627600613411) (lf 7315628109) (lf 679987) (lf 10201096216)))) (node (node (node (node (lf 1204359) (lf 13892812828) (lf 1204359) (lf 1204359)) (lf 58827831877675) (lf 6510223437) (lf 8255266875)) (node (node (lf 1187857) (lf 138550948364346) (lf 1187857) (lf 1187857)) (lf 132504104607889) (lf 51133398294557) (lf 3522835)) (node (node (lf 2214797321) (lf 126459138850916) (lf 2214797321) (lf 2214797321)) (lf 4094124061) (lf 15504023779) (lf 3359063)) (node (lf 123708011454623) (lf 1614019) (lf 139104127393965) (lf 3441023))) (node (node (node (lf 13221798021) (lf 1695784) (lf 13221798021) (lf 13221798021)) (lf 103915460059301) (lf 14430150867) (lf 1711436585126035516)) (node (node (lf 82814444134824463330082835) (lf 14362001475) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 837769598262853778) (lf 139103322218701) (lf 3309863)) (node (lf 981886983952621714) (lf 139100906021037) (lf 13208400242012121219142) (lf 3440993)) (node (lf 15235063971) (lf 1026932878448541828) (lf 140203907735727) (lf 12885426183))) (node (node (node (lf 79790579942186610048679940) (lf 117659287601196) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 4228243495) (lf 65427317907527) (lf 14093884494345342271550)) (node (node (lf 46730922074117) (lf 14362001487) (lf 46730922074117) (lf 46730922074117)) (lf 100617260679318) (lf 53332690001951) (lf 3522875)) (node (lf 8117414157133615890572) (lf 96114251527134608588390430) (lf 15906726059) (lf 3539303)) (node (lf 55528088969221) (lf 1794253) (lf 16175194289) (lf 16107044871))) (node (node (node (lf 95118293049477) (lf 125356540198966) (lf 95118293049477) (lf 95118293049477)) (lf 62125695688745) (lf 6241869851) (lf 3416479)) (node (node (lf 47832447000599) (lf 125358553464916) (lf 47832447000599) (lf 47832447000599)) (lf 105016045559987) (lf 1585320401457348688) (lf 3457353)) (node (lf 14966579355) (lf 140200551833759) (lf 68726792429645) (lf 3424627)) (node (lf 56628540203047) (lf 14832738501) (lf 2056371) (lf 116558433779736)))) (node (node (node (node (lf 1597603) (lf 125354795368476) (lf 1597603) (lf 1597603)) (lf 129205167038635) (lf 6510223377) (lf 16980599003)) (node (node (lf 5435957257) (lf 12885549120) (lf 5435957257) (lf 5435957257)) (lf 1080969475564863632) (lf 53332555767837) (lf 3244315)) (node (node (lf 10268893321) (lf 131956831289446) (lf 10268893321) (lf 10268893321)) (lf 68723570860061) (lf 15772442787) (lf 3490135)) (node (lf 106113677893777) (lf 1613893) (lf 62129856929895) (lf 10200743943))) (node (node (node (lf 319495) (lf 15301640232) (lf 319495) (lf 319495)) (lf 130303739076749) (lf 51132995624981) (lf 139104127525053)) (node (node (lf 12013723795) (lf 15301640259) (lf 12013723795) (lf 12013723795)) (lf 303125) (lf 121510330736797) (lf 3457325)) (node (lf 85837127663780156267462668) (lf 139101174472861) (lf 15504007335) (lf 3539297)) (node (lf 12013887651) (lf 1035941177349128326) (lf 9372026984762366017742) (lf 1105999))) (node (node (node (lf 83572548509830) (lf 131952938975276) (lf 83572548509830) (lf 83572548509830)) (lf 11879702695) (lf 12618104422856248573974) (lf 140204511707326)) (node (node (lf 5704425477) (lf 15301640271) (lf 5704425477) (lf 5704425477)) (lf 450601) (lf 69825364418591) (lf 3326271)) (node (lf 6375612447) (lf 140200686117051) (lf 1941613) (lf 3211631)) (node (lf 6778298373) (lf 1794243) (lf 974947) (lf 17046683655))) (node (node (node (lf 139271) (lf 139650191573046) (lf 139271) (lf 139271)) (lf 62125695672361) (lf 14832853203) (lf 3514795)) (node (node (lf 100615582834835) (lf 139652204838996) (lf 100615582834835) (lf 100615582834835)) (lf 138001528610971) (lf 1585320401457250336) (lf 3244363)) (node (lf 53328528793629) (lf 4362592289) (lf 132507057873069) (lf 3187075)) (node (lf 127005875364007) (lf 14832738445) (lf 8523800631) (lf 126454038577176)))) (node (node (node (node (lf 2483200005) (lf 139648446742556) (lf 2483200005) (lf 2483200005)) (lf 1053944579064422562) (lf 1008921229322190992) (lf 17114816699)) (node (node (lf 14026940557) (lf 123158187999296) (lf 14026940557) (lf 14026940557)) (lf 3959873587) (lf 68725718556749) (lf 3522845)) (node (node (lf 32437539397651) (lf 139654083887216) (lf 32437539397651) (lf 32437539397651)) (lf 4094009373) (lf 1603340847750594596) (lf 3490139)) (node (lf 123708011454617) (lf 5704818693) (lf 62129856897071) (lf 327687))) (node (node (node (lf 1368199) (lf 17046683688) (lf 1368199) (lf 1368199)) (lf 8707709976289488486540) (lf 1531270608053633044) (lf 1139548160517701820)) (node (node (lf 15944596496403) (lf 16107044931) (lf 15944596496403) (lf 15944596496403)) (lf 4228309031) (lf 8265136760400524181660) (lf 3375413)) (node (lf 121506840682651) (lf 1564735) (lf 1974503) (lf 3457381)) (node (lf 2751766563) (lf 180325276237892) (lf 1974385) (lf 14362001415))) (node (node (node (lf 24740957888517) (lf 105565330604086) (lf 24740957888517) (lf 24740957888517)) (lf 12819226795) (lf 1843415) (lf 3187075)) (node (node (lf 117108525703317) (lf 16107044943) (lf 117108525703317) (lf 117108525703317)) (lf 532505) (lf 140202833862871) (lf 3522881)) (node (lf 4228112407) (lf 140200686117039) (lf 68726792478821) (lf 3408241)) (node (lf 125355869642914) (lf 1679437) (lf 1007699) (lf 94568200896536))) (node (node (node (lf 1302673) (lf 12482895930) (lf 1302673) (lf 1302673)) (lf 62125695639569) (lf 14967070875) (lf 3293449)) (node (node (lf 118209782210711) (lf 131955757547606) (lf 118209782210711) (lf 118209782210711)) (lf 9224227824150620029098) (lf 123710025113761) (lf 3490125)) (node (lf 53328528777233) (lf 106115624304816) (lf 139104396091621) (lf 3416479)) (node (lf 2751782921) (lf 647239) (lf 2056315) (lf 10469310492))))) (node (node (node (node (node (lf 1204357) (lf 10469531676) (lf 1204357) (lf 1204357)) (lf 1400875) (lf 1827023) (lf 8523833451)) (node (node (lf 1695903) (lf 125356808634426) (lf 1695903) (lf 1695903)) (lf 106114751766673) (lf 68725987057755) (lf 3260687)) (node (node (lf 1677910025) (lf 131956428636256) (lf 1677910025) (lf 1677910025)) (lf 1548349) (lf 6778806307) (lf 3473749)) (node (lf 88521357631641) (lf 581699) (lf 139104127590605) (lf 3359103))) (node (node (node (lf 11074084997) (lf 548904) (lf 11074084997) (lf 11074084997)) (lf 97318390292645) (lf 6107619411) (lf 1711436586065690684)) (node (node (lf 7674638256168252833928) (lf 139650862661696) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12282388627) (lf 139103053766869) (lf 3457315)) (node (lf 120409073885339) (lf 106115557187741) (lf 15906676901) (lf 3342687)) (node (lf 87650737709102135901454371) (lf 125907840311429) (lf 110621361574202983892762670) (lf 12214919222))) (node (node (node (lf 1677860873) (lf 13087637548) (lf 1677860873) (lf 1677860873)) (lf 7449485359) (lf 14832803989) (lf 14093884496544902529086)) (node (node (lf 1946361877) (lf 17047249022) (lf 1946361877) (lf 1946361877)) (lf 105015642742935) (lf 69825498701915) (lf 3522869)) (node (lf 8117414157133615939732) (lf 69823216705567) (lf 7181459499) (lf 3424615)) (node (lf 55528357437477) (lf 12175328519692063703106) (lf 1657386792661942320) (lf 15301927012))) (node (node (node (lf 95118293082253) (lf 116560447045686) (lf 95118293082253) (lf 95118293082253)) (lf 8781505959783715651750) (lf 123159665344664) (lf 3293443)) (node (node (lf 1237015) (lf 17047347326) (lf 1237015) (lf 1237015)) (lf 94905178124558541550665754) (lf 1843297) (lf 3375433)) (node (lf 14966595743) (lf 140200551866543) (lf 68727060930637) (lf 3539313)) (node (lf 56628003282983) (lf 100344827939109294114897932) (lf 13651140118577370775602) (lf 13087473688)))) (node (node (node (node (lf 1335431) (lf 116558702215196) (lf 1335431) (lf 1335431)) (lf 32438747488291) (lf 7583965261) (lf 8255135803)) (node (node (lf 2214731789) (lf 139650460008506) (lf 2214731789) (lf 2214731789)) (lf 1080969475564880044) (lf 68725718605853) (lf 3211543)) (node (node (lf 10330320810210796666888) (lf 131956697071716) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 8389107771) (lf 15772459235) (lf 3408215)) (node (lf 88521223381137) (lf 1630403) (lf 8855504637150434525356) (lf 3473791))) (node (node (node (lf 7231862348606289805445) (lf 14227767336) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 130303739125925) (lf 14430134419) (lf 139105067180253)) (node (node (lf 10134659219) (lf 14362894422) (lf 10134659219) (lf 10134659219)) (lf 3422855189) (lf 123709890863261) (lf 3408169)) (node (lf 1286173) (lf 139100906021021) (lf 13208400242012121219110) (lf 3473761)) (node (lf 11476983971) (lf 6912925767) (lf 140203773485287) (lf 12886007872))) (node (node (node (lf 84122371432581) (lf 123156845821996) (lf 84122371432581) (lf 84122371432581)) (lf 7449468967) (lf 12618104422856248672326) (lf 115457101795695841518534718)) (node (node (lf 5704458261) (lf 14362992726) (lf 5704458261) (lf 5704458261)) (lf 104465886920854) (lf 69825498701855) (lf 3211583)) (node (lf 2214846491) (lf 106115691405495) (lf 16040943843) (lf 3391851)) (node (lf 3020201989) (lf 1925325) (lf 16175177905) (lf 16107233392))) (node (node (node (lf 112710479093893) (lf 126456051843126) (lf 112710479093893) (lf 112710479093893)) (lf 62126769446959) (lf 6376087579) (lf 3449251)) (node (node (lf 47830836371475) (lf 126458065109076) (lf 47830836371475) (lf 47830836371475)) (lf 103916399648923) (lf 12986944728738600452128) (lf 3490121)) (node (lf 12819095703) (lf 9371810785588483047582) (lf 68726792429613) (lf 3506547)) (node (lf 88858040197222780681601030) (lf 15906480325) (lf 137454121795762) (lf 117657945423896)))) (node (node (node (node (lf 873787397950718084) (lf 126454307012636) (lf 873787397950718084) (lf 873787397950718084)) (lf 129205167022243) (lf 7583965201) (lf 16980598971)) (node (node (lf 5436088337) (lf 13893107776) (lf 5436088337) (lf 5436088337)) (lf 1466419) (lf 68725987057741) (lf 3277083)) (node (node (lf 720660063086346376) (lf 138553901154406) (lf 720660063086346376) (lf 720660063086346376)) (lf 4362575917) (lf 1876069) (lf 3539287)) (node (lf 123708011454621) (lf 5704884293) (lf 69826572574827) (lf 10201653272))) (node (node (node (lf 581639) (lf 15435874344) (lf 581639) (lf 581639)) (lf 6936768500368374268044) (lf 46734814781461) (lf 139105000063196)) (node (node (lf 14161240211) (lf 15302418532) (lf 14161240211) (lf 14161240211)) (lf 1387141673934684180) (lf 139103053717661) (lf 3522861)) (node (lf 85837127663781805736230924) (lf 139100905906333) (lf 16040911015) (lf 3375461)) (node (lf 8338730055520019054755) (lf 5436399685) (lf 8855513644349823500462) (lf 1695879))) (node (node (node (lf 1155085) (lf 138550008840236) (lf 1155085) (lf 1155085)) (lf 12819243183) (lf 14967038103) (lf 140204511576254)) (node (node (lf 86321931657363) (lf 15302516836) (lf 86321931657363) (lf 86321931657363)) (lf 450585) (lf 105785658228184424664121374) (lf 3350935)) (node (lf 2080595991) (lf 106115691372719) (lf 62129722712165) (lf 3285391)) (node (lf 125905692565667) (lf 1925315) (lf 974931) (lf 17046757502))) (node (node (node (lf 385031) (lf 105565599039546) (lf 385031) (lf 385031)) (lf 62126769446957) (lf 16846135515) (lf 3522821)) (node (node (lf 100615985504407) (lf 123159664394326) (lf 100615985504407) (lf 100615985504407)) (lf 102816351084699) (lf 1585320401323032608) (lf 3260747)) (node (lf 53328528793625) (lf 4362477601) (lf 139104127639781) (lf 3219847)) (node (lf 1035923583015338118) (lf 15906480269) (lf 7986798679) (lf 131951596797976)))) (node (node (node (node (lf 4630683653) (lf 11543085096) (lf 4630683653) (lf 4630683653)) (lf 1417261) (lf 1728595) (lf 16846250171)) (node (node (lf 10805715081) (lf 125357211287616) (lf 10805715081) (lf 10805715081)) (lf 3959840803) (lf 51132995575837) (lf 3178785)) (node (node (lf 50031738724379) (lf 139654889193596) (lf 50031738724379) (lf 50031738724379)) (lf 8389107757) (lf 1603336999258325028) (lf 3211615)) (node (lf 123708011454609) (lf 6778560517) (lf 69826572574767) (lf 1105960))) (node (node (node (lf 1630343) (lf 100067101294636) (lf 1630343) (lf 1630343)) (lf 8707709974640019669132) (lf 12544200348022960848916) (lf 139104060407996)) (node (node (lf 1677893651) (lf 16107724912) (lf 1677893651) (lf 1677893651)) (lf 3691307031) (lf 9298167940976811344028) (lf 3391797)) (node (lf 121506572230805) (lf 69823350956091) (lf 1974501) (lf 3506533)) (node (lf 55528088969251) (lf 180324605132808) (lf 62129856946257) (lf 14362402902))) (node (node (node (lf 42334217805837) (lf 12214362166) (lf 42334217805837) (lf 42334217805837)) (lf 16040452267) (lf 1761433) (lf 3195139)) (node (node (lf 117108525670533) (lf 16107823216) (lf 117108525670533) (lf 117108525670533)) (lf 335897) (lf 140202833862815) (lf 3547567)) (node (lf 6375596055) (lf 140200686117023) (lf 59930565189677) (lf 3441009)) (node (lf 125355399856260) (lf 7315529805) (lf 1007667) (lf 100065759117336))) (node (node (node (lf 1433745) (lf 13893058618) (lf 1433745) (lf 1433745)) (lf 91880723694654925561987088) (lf 14698569883) (lf 3178765)) (node (node (lf 7895918115861830975622) (lf 138552827412566) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 9224227824150620029082) (lf 1013431976714698912) (lf 3277139)) (node (lf 53330676293661) (lf 106115624304800) (lf 132507057823917) (lf 3441021)) (node (lf 3288670245) (lf 778319) (lf 8523849851) (lf 94568469331996))))))
set_option maxRecDepth 524288 in
private def p2478545 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa8c30f821505f929fe3ed81cb0fe529f61f483f30ba129ee190830f1005135626a84d112b929e621b8438876f13b41db844e8d3f01e40c286810eea1a7a1b8c07f00fa0dc23abc5930b8d1b462ff86288d0f1b4403c43018eae1a1a17dc3010bda0bea53bc1cb10a1265623c8a77028601b44ca4a7788ee11e417f4a75910a223c265888294e7019c0a144378bc210dc28f4a71884210ea537c191033a12fa536c0e708a129ae07382ce94d30d641ab808a94cf07440e2883494cb034c3ec4a6386d60db40454a618baa147252fc2a3064e0bfa52ec6290bba10e252dc42108a529662b78569121d295e1ec84ba8983104c2e444bf89820f3425f4a558f56022a529c5510431294614d830f056d293e21384c5089d29362ff86489497019c0c7814c9493039c2294a47875e25c61de844f0e1a1b9a388c9710e2129162c08636948724642fc887494830b5c43a4a3f928e10ea51ec6051477126c31446f98636229a1e3c6f9078d28e616e87fa946f20f451ac2db114d28ce20a83c0946328844de8628945f0c3c4c44a2d8bbe178c3158a2b8d221472514c421073610f4513c97f0a3528962ca892a94471424285892a9443124c21d4a1f8bba10ea50ec1e305991bde1cd86f6943718ac50cc9bd0875285e39d851a942b189c509c9510b9128461d78530930f0a1c140808a8d7309fc35c80788e7b146c348c9870e7919e633c869094171844505883c8d071a0c03c4a0b8c22282c507c2df0ff5283616d883c941718443368a0988c623d24ffc931056d268e23187fa92d705b4096425384a6086a4a0c20b125524861f583e90c7d1da619e837e8e13104c27b46f58dea0f1a381c96b13ed1bde281851a8cdb1844336867b940e1fea33ac58d13e119c628184210bee10f44a08a090e0119b630886130c2e223c46388e713461bdc14d845f1202108433689190a76244c41e839b05b6072c453867b0e0e1c2433886750e7a1b144ff82b70b1a034c490881c8cf710f421c80bb01a6120c4f6881c8cdb184422f8901075e1084232890b0c26185c44788c711ce268c37b829b0bfa19ec48985870a7e20f448e82db0826229c490881d01a6125421d87030e1219b433a86e90d8a0f0410082b68cf717dc1d784210736140c4a087690ed619ec33686e70e021c3c1de843909d2113a504c7890ed1281e16f883c940b0e6c2914a0381a6280624a89f693ff21640e889e10a3e1594281891d0a7a24624fec5030aca14724fdc51f0bc210f24fcc39b12dd27de1cd84409243248419a863e93eb03e416549f3867a0b224f8c3330c7d27be067843c93db0cd40c8863f13d70fdc0a646f791ce231c183830d0616207442c89210b1a18fa332c3c70cca1bda360c071048119be36086c30cde19c43bf873d13d318ac4f3c5db0a39279620983c093c703e416649e18a4607440e5881e93bf01fc14383710701277628e85db0c4d276e17e82fb0c4205a409549d98bee166c26585c7089e1d6c386c7890e190786151834f05fd07760ee800903c11b4634387570da1275e0b380a50115275607b808a93a70a34142808a8de3029412c808a8cbb197437883c693a3166c265864a939f140c28e49cd8eee197a4e5c4190b9127262ff8626938f0a6c18782b7127e189a4e2c54b0b72099412f82fc93871084228464d877e02541de464b8c9a174c32549c18c160b924dfc5d90bbe19220c9c191032622724dec77f0e0b1dcc38249bb9366022c4dcc12306c60bfa4d9c211136526de2cd85c0936b25d42e446f38de60f1a4d9c36105f91a6e33a869a9363216c185883e935f0d9c1b4808a935b084c18149ab8c2e187448f498186a226024d4c4cb0c91269e1b282ca934b0cf41bc49a38c2618541ed49a1896e267e19a863a933b0d741af808a92bf124c27b474392be1d0a4cdc34f059526662818982932f251c15b499585560aa400b499386da0b2a4c8c6110c6d263e30e8304931b17fc2b78626931724e429849898c0a18a24bcc22512f2189a4c3c7630f0126161ad8654930724c428f498186a6022a4bfc73d0ec61c1a4bec357059d25ee12b816501151a7633c869c92f31e0435ac7630d6925de2e4852312eb1d7439cc77d0e7125ce2c1863892e319bc396496f884210f24b6c321094218aa349c7770d251ac63be86b08d671b043b986b292d713dc4a9c9530e0525a62c48638915722ac00b49678f76232c04549658d661cee3b9873a90f721ec3d5801692c719144b0c7870e51257e3c4875a92bb01e41e386830eee1bca4adc2c9059a05bc07f4959896e18ea4abc6110c711cc6399873092ab13c43bdc77b12a71df4395495192761d724a7c7870eb51d1e3b987468f0f1e243c3494d8f1a252e3b987108d8f19e436349498bce18a43b487890ef1251e49e86c4928b128431449438ed2179a372c06704811a2e372866b80f219ac34549418842179a49fc9290efd24f633a87088357090411e81ab043924ee3be877a92731cdc49bc7890e8524d609b813300ba047408d8933800601e432f87770d05198e00186618cc61982498c6c3125f1d8c39e46dd8cf21b7219cc35b06ca0ce2496c77d0e0524ae00183c70cc21dc437a49298cde1b02493c6050c4d1afe3be86be8d731a043ba86b885e70cac179823c924b221c4408923873610e21ebc3d7002d248625484b907b5) (ReplayFast.packedGroup 6 0x5bc057c0af01fd2b1643280150016004c3a84ac392ea170a556caad0b8d2b063988764957f182c4d44abb8c162aa255ac49508811da63f087df0ed21fbc55a87f314fe2aec3fb853d0fea0ebc1cd85f70a06147c39b873f126e1bbc29881fd077d2aee210829b05b61f8c4ca87dd061609d455d4abd818603544954abb8aca28141cd87410e7e1adc363893d044a0adc21c8057026202ec3ec833502992ad655a853f0fed2ad63f785bd05b61f8c4ca87dd0a760c2c0e282750fea119c1d78abb0bee1084305859b156a102c27f84c3151719144a6c94d089d1da614d87eb05b61f8c4ca87dd0616071422e87f1157a1fcc1cd89770fee14f43fa85030a3e1cdc3a086c90d8e0adc06987d9066a1da4545497784ea15942098976957b26543ee81c5061614fc29d87f70fea09d42098ab515771fec55cc66d06b618dc32a83810aee2ade12c85b6956b0a6c305859b0b8e1d6c3b387870d8e2aa415b833d01a60dfc19a87d895670e6c28f4ab1890a12441e34aaf8986102c27f4aad8eca1cc427b4aab8b2e1b7a4d4c5f313512aa62f8859b0c8d2a9e16c87f8954b1bac3af4aa38a0614c24fdc39b13f521ee005887a95430ccc4994a9f86662a762c1863e9537131c267895c9533082c285868484e709cc02c82249187232c19989c71185101642488550b02002c202471b80261c6a549c425087524d600a801300161d3a34dc6c50d361af43648133026e046c08f805900be19ac49a83c7041618341724a8b866a18fc31d85fd0c2618541738119028e052401483f70026038a4cac7eb06662652499c87f1265297e2b28a049267271c4994995938e2652523c41112b9271e31d863f0c2618542c6800a880b004c00a8404937715542e449958c7618fc30986150b1a263e00a80130ea524ce31d863f0c2618542c6887b802a004c43d48c7802a004c38e48c38c7618fc30986150b1a1dce00a8772917f082449948bb873a110245bc2750b911a2e1fe868b076122ce2b285c8915f01f414848ab9056209c499489382d202cc08048618656019c11b48479206070c45888d10f8224ca2d7c5af0a22154a414c34f064a0dec4c380f7136520261098a8b0029120631084808fcf0a8c1b2898e8f8f0aac15483d48de3049c31086f087e31eec542823d07e211223ddc3f307de11223bac6210eea0bfa1b1c12306c60bea3dbc2a306ca1ece30e82fc8f470c9414082870f1110ae26384cb078e199421586690a0e0a2a3cdc8350ac220e23c4c9810116048c17d477d85520c0a3bbc7fd039620523bac12907a91dce00987488ee30cf41aa88e7099629320efc23d046e15d42bf80150016077a3b7c32b13291db619589ba8ed718144e340178f9e005a3b1c7c30ec51d863e987608ea71e5c3a947518f4e1d423a7c7af0e9d1d263dd88aa8e671efc3a447258f961cca38ec79b0e491c6e3e3871c8de71f5c38d46d78f3e1bca202c7a30dad0f6e3db83da871f10141c743b5880a0ed21d8c3fd070e0ec21edc7b307b5005600a83da8017002c1ed401380260f6a00bc8bf002d1d8e45980168ec3230c00b47538fce005a3a8c861002d1d3e44980168e9322bc00b47339176005a392c809002d1c7645b80168e37231c00b46f39052005a36bc847002d0f561ea801687230e4400b43cb8796005a1c9c393002d19a636b86688dab1b5c36a46998dae1a6203cc72500f1000e39280028cfb1c9433e46e38ee21b8a36fc7770de5197e3bb865e8cef1dd433b41a78dbe069a056c6df0159008e36f80228d6f1b7c35b46fd8ee61bf2375c7730dd51bee3be86fa8d4f1df4353468d8e661a32344c7330d11199e39986668e2b1ccc38a46ef8e661bba340c7630d011c663b187608dff1d8c3a446ed8ec61bb2352c7890d491a163c486848bcf1dbc2f346fd8eda179a37dc76b0bcd15263a885488d531d4c2a446a78e9e1522238c71b08e11a9638c84708d1b1c74238442b8dfe10aa1f3c6fb07cd1a2637e83e6834f1aa40d346858d4a069a340c6a7034d02b634680ac80f31a2403c46778d0201e2339c68500f1008e33b80228ccf19cc01140038cce000a334c669000524d61888934932b0f544ca4a238bee291a4efc07d13bd26ee15189ba93db0e2c51149c5881227124ebc4b913d926ce15182ca8de30d3c52f45a7854626ca0f7c03503dd03ce01980f288570e2421545a58802169226cc4010b4d135e1ff84d8874b0ffc26b404d870a0e92018c03100990ec601b83b08b770d9454943ab88121bc21c6c40713ad01461c683aa807300e402840558072015220ec4030839106e201841a81ff00ec07f4101807604020fcc03d03f107de01e81f68b6f10242db44e5880e1392218c39108610ea61c683a8875b0e341d645b5881216d22dcc4090b71138e20485ba8767101c271438f871e0eca1dac38f0769014e01c805294a7097c5294a978a0614ba54aca1f0c5127361ad838086030c0403c468f800627343474a938c3a196a343c6870695197e32f800295230e6c1df4a8f8b8217242cb827d12b91b3636f86cc8d931e24364497b814a25ea4a1c5e30a390a2e3c4894285070a2c141808a951b084c17e4a8b8c3e0bf234ac0d50cc3048400186610d292a2607e82ca950f17b432b447788ee11cc32b4a8587e60fd411e4a838bda0b2250cca190c51295643f8a549503)) (q (ReplayFast.packedGroup 6 0x29d4336870d0d8e195c19c8a5b056e0aec42d4b5b96de221455088870a7e222c2098b85110614ec44483af1046118c440842116ce16245ad85771082185413a863b13b211cc44786530cae2da61ae85b696cf2dbc442846311022a844438b831006125429f888b08262e14441853b111217dc31c89570bfa19b453a859b12c52a86411846311022e145b788851716222429e888b08262d9c3838705125e1cb40e58a050aaa15944208aa10666120c4ab8a7509d92d9e5c588890a7a118c440839b0a2e2e14441842116de22145b3843d0906125405d8803066a275c5b4863e9717118c440839b0a2e208c5c28883084217dc1d785031716113c5c6c70f0e261ce437686ff0a3e0efc0fd8530971714ac2a08b8511060ebc2fb8463110210845b784c314ea184432985930b9614b431b8745090624b44924b898b26194a5c3c52d0e961d1c38a878d089e177459c4b8596ea117c3f0470388260396064817b092a1c0a070c0e1000e03925c1cb830c7618fc30a8b5a970721fc25484b916b621ec5c0c6130c712dfe0e5851e96fb12545bdc4210876113c5bcc92d0e1d2dde3f08b7585be208a5b9c51b16e325fc21c4b6f90462db62328b6b85be1f825b4c9330c76184c2c74b67884210cc4924b6585b621da5aec495082605fc5ae4b63885a17ba5b0c6110bdd2d7e38a874a96bb13dc56085c8967f2cfc3294b5b90fe15dc2c3887a96b3216c302887296af0c1417e832702552d56187887696a709845a8c2630ca92d3e16d840a969b0e6c4fb897f0a452d2612d8b48951b0aa45464b4b8556049417f4b49835e08624cdc2a3133528964f685310a5a07945124b4785be20ea080c0b50201275653482c9059607d44ea4b218abe2c825a2c427085224aa175c20b05d5134e22984550852198c37a84d30ce503be4ae86f5099a198c07789c296870cc41c1494f8c8a253c2e045b18b6219525a0c9c912a2170a59fc5930a592cee59d856f167b24bc3c08626967317cc2658644964b189c4a885c095b71104573839712b910de24986290efe1cec3828779073627dc59c8b25087215b42ae85e50bae109421b83c715b607343344b3b8ade2b2a59cc39b0d33146c2f0843881570b9c055854585ca0b9c2a281210d320f1a592c42309162c943144b378ad209d450a4b35929e171a4b1c96309d92cce427833110252c9e2498b270c492cc63768706965f10640c0895e965b104c0bd895e9657124c209862507861bac3bf4b2986b60dfa57bc11f15ed2c9e3bf870508812c963bf870508711b9614386e49647109421e4b218a0a2b2a58fc15102be13c24a2c605062a251258ec5e10a6116a62d486190ca52c6e37a85070cc52c661a18646962f108c21c4b1586f62a244c34b1386b60b2a0abc15705cd2c462b38624961f0e241c2843885d705740ab82ea961b0fec20085c09603141c5804ae195c218542c3840a8ec3238c00a800b00261d823b9c8cb0ee5263e30a86130fd6002c4c7457d8afa18da38dcb070e352c2e0738a1c9613160c2c68b04960f15f42c38b0591be00540058013002d1c6e48788d70b020054005871a960709d413d8842960306fc28e498f8fd6184c30a898e955705f427b46838b922aac20c86828b33197c33186830b321bd214ecaf3053a217a57fc391072617ba57ec411092213b21f0c43b07c210f257cc423023e123457c86a495f7162431e4af9884611ac21d4af78846121426386a495eb054c0aa864895e70e241c5828a95cb182c2678ae495b706fc283843705152aae2e485c308222aaa3b4c60b068a167c32342218ed2088441d440b905a102a110c22115b3208455cc2d70fb52abe3c786ff0a5908861108822955b10f422084211062117424a88329333158c37a4221905e1f6c11082dd10491a6e16e87da8817002c00a80130dad088614d80cf105a1e7c56d8af1103e088441c853f0a7a20d453388370736266415b42218f3e20b4578881f15b60a6c06785bd0d3620cc22e883108422ab429d88370bee0ebc55c860b0b362b6426184ff08162abc1348381067a191c3c986cd0d8e270411082b6955f1084556853b106e2abc5794ad98bee182c2cd8a8a955f0ebc2fb875b155e1c340838452955b033c41a8a6707362b6415b469b85362b6c3cf882d15e2207c06788270f3a20ac2098aad04d209ac1c18381066a0cf41ad87fd107a12540bd84f70d361ca415b86c904422702556c29b15b61e7c4168af1103e104c2de80cf15e61d6c3b387870d8e0adc533853b106e2ab455ccab910792ab6305859b15522ab419e87fd066a0dfa579c5c90b8e15542b28637106a282c29d859b106d2bc61998adc95b720b43cf830706160dfc1c18adb103d1da63b48aee955b05ec24a841315592bbe16f87f895db05c407f4aeb8b3617c43224ae98aae141428e4ae78846121421d4ae5868e1922035c06b03552b8e4a785c295c3184c2bb863c8ed31da456fc2df0fd91dce00587728ed30b5416f87688cbb08941118061041a197433f4add87060dfc56dc359130d24d644b8934918f002c4634a77838a29da56cc6c5127a27ba535c33d03c629aa56bc39b15ab0efc28f8ad38e721ba2568c707125e147a567c7410a3d2abe1d785f70eb61d7c38686eb089e2abc1e04acd8c160cfc4d44acb838e1472564c54b0b6d2b1e0f182c9059a) (q (ReplayFast.packedGroup 6 0x1c542f345498b2a08342a44c3387060df41ae80949863108425080c914352cc659889f698170f3c6054c2d985a1bda617c4310bdd30b638a873e9707164c5c14c2b807630a601e82ce984f0a9c07f4c2584760cea5d5c41317551a66315877f0e0a1cec34c4c2390020cc441f4c21863e074415b4c1b87361c1439d8c1b1791307e0318142983b174c3134c1b856a281260cc3330fb90b4e16987de94bb24b449d8a5c982f00ec01e82cc975705ec24d8bab09ed30562fb85db0bba14c45af8452963b2c742294c0398062862608c29b1821304e2b489c897c702cc5f14c11819e124c5ff49518ac2124c2e189510c492fbe2ff849317dd27660bf849513b1303e2ff8561104516fe24984cb0bfe1dfc396878d0c4a13b42df8b38981b0d0c55f4c0b87b212f2604c4830c75301e24d87d8980b15845ba8bf0980717945ff4bd794a20c3c5eb4c01854a0a9c3a74bff97ae0ada5fec37b04ce025210cc25d04312fee16b886a97f30d3c1be4bf785ae21ca5fac35d0b5a19525f9c4c314d92fc62b089ce85a70b4c3f149d993b213c2532c307066a299415b4bef94420acc3144be585ba2f925f6c2dd0e9d2fae20484070ca5043e0738173021d2fa616b887097cb2f9442e498d927626325f3c49308712f9616b87e297c705a407f49438e76250c15b469b97c21a6c4124be185b62f7e16f87e297bb2f6c41282d310412f6e16d8bd985aa21725ebc6c5125224f43bf8a9497ab12845384bd38fe22f4616f8832979f034c06387ec92ab17fc24d8954970f0c8418c88a4947717fc51d48c79226280c47a480d901a231a4a9c95309d92a2e1d785f309962e1c2ed85e11515098612e8261036d2f362c4895687b70c4417342ad802a004c00583db055a2bfa5e5c35b06f92f2621e85e10a352f1e20984ec9637141458d4bc58b3614ba5e1c0f7059d28ae515898c9783122426384ec977f13141db4bbd8b660d7432a4243848e090c2974bbb8396148a5dcc4b90b0218f204ac1950312022a049c093012a17225b4c35b06fe0df415d83aa809b11cc23b8b690ca5006600c804c976f2c742274ba382e60e025c5c19707052dde2b089c896eb1a444e44b6f8e3e0e920dfc55d037e24aa076c5f901da0ebc52d4ae395c6191a411caa90b362b8a00fc01f10452db63c38aa895a7146c56983bc966b180c5278b350c512dae3a2892d08712d962ff862512a226da00fc01f05aa216a59fc39d072e27b24b8c39b12e12cd649d870e94eb2e8c2764a25899a13144ae4a138dfe1c1a4c9c4c3167d249613a87aa911715845c6401f803e22042318b7691070d6c4e985cd10fb261432c85ed02e2264a420c9850f53196430d83b28577058c0b38a2481df06540c48a691669007e411801f08be2daa00fc82316da220c3d4888701de222c21982bb111a221423384930a7622241d7882310fa29d400f8b648f57284c316401f8bee0aec446887f0f56007c1ad80e701ee044c52d83810e1e261c49d88410ad218b243ec2bb111a21fc3d58307063629ec18f887703222b7442047a985762234077888b0ac20e6c43e845f08ba1f8444280cf0f521774593487d81de222c15d888d110610843d48b6f11091ea61cd85610a2e10cc24989250e0e1c14497877f0a36176c31240ef88660aec44687a910f221f45ba87e108be119444188850842124c29f8887124a1c04383870d126e1bb44978b8b0736140c2fb83af0dee147c527864d0a5a14c42b6855d03aa070c12780ee976b0df40ca8a68976716742e34bb18b3e165c4ae4a318842124c518495592aa18a23bdc77b0c512ebe20989b6975b078c2994b3196620f0a56dc413092617fc312877f0f021e0c38287190e62170459784f70b3e165c084817715b52cae2b0839b164e042c59549d993b21caa5d5c77b0c592a96024841717522a942e340f3815203ca5d4c3af078129d64418421110a124c4478a750bfe17cc31487790efe1e0c3868705174f1cc41db8438974b18943bd84ec97471c442274a878b362d02401c4930c59007e22f88830bee0aec446887f0f560ebc00f8173031606740cc8191110a022c401841312fa126c0f184f714f61ca43958937127614c42ed8628803f117c44183af0bee0aec446846508c6221444084130926007c1e08041022e02ec5bd84c314ea0d6c512ca870595007e15d888d1102124c21083af0bee1ea443c887d0dce1ba43868937125a296c5278a21087202a41cb801f144a208a5d0cb2906b6062459ac98706f919fe20984f48cef2aa42ed852c86830ebc29940618cee19fc030426f8682167c1378b350c952bf6248839715fa254e4a98438943b0a5c50e4b9b8c0e2e6a5cfc421089d26661de852d126e1b9a371c6e30aae26625cec59b1552192c3038a9a973718244ae4b9989962a6c345839907792e5e2278b958bc214b25c9c5110bdd2e463048644948f10645234b8f8bc214825c6c1cb139d2e2e29e8888957b12142488abc970b140c5c642bb8576208a19cc3390b8d2e0e261865296cf104c2e34b5b8c2a129c31d49339266210215dc2bb16c92a860af895c93b324b421d47438a56150219cc7430a590aee4118b6b170a220c5b7888508c6220421088231542221c29d853f1112222c2fb83af08262d6c18383350666200c42081c501a6125413a843b16f62764380870b0986) (ReplayFast.packedGroup 6 0x2e862c6857b0029077e11e858503bd162e2c5801496ab20cc4188b55106d2e6630f85ee972b0c6c602486184ae1e8c1b747898ac2148a0f8c1a9035e07c44308788970318445acc63907e618ea5abc04914652d5641c86e31079295e1e78a56962b0cdc2c486150c7926b619581270c421f1c4d64af984fa09b451e47b386aa1eca561c35105f526c62cd8ac2842f0e6c1db4029962a2be456d802880e7085c3be40298f4e2194014885b13020dfa014c0290705015e14d8c20805321943d38b5510ea182c5ab883f136209a44e9882106fe05ac0a48057005201cc1fb8bef10e60c4c4bc853f10d925e62b781c712f12d5e4d8814716ae05ac1bf4b578f4e21944e9838296ab30cc597818913a52d1632482510c892cc603c8758965f0e0c1bf828d13392b6e146838293632c2458a8adb0906219c31187a710ca14fc436839b07060dfc4e9828906a620fc5ac89b10ade1a62595c56f07361a62584c46316112c560c88b09988e1f7a56dcadb10e51df630f877c95b712a425c8adb17022b1256dc3f315b524fe3028a51127e18aa583c33d05c92be6144838295ef0ea40174ae1895218ea56dc4a90ae62b12552c4a10842286254dc1c9037a198a3b0c5850aea1d82240c127090110ae579842a92ef09f455243b7838e25da026c61b009904a60068128852b124c2ff86290ef21c3421085f309961dfc38284390f061cc41db428f851e01fc14a442b87fe10aa547cb0d151d166620085989533109c5df4a6d870a2f92026c3d9009903be19880ee948f10045d84a3f87f6291a512c3ff144913561ff84d48c1f183c57c4a3d87fe2a6a085c5f70215284e1988ba091570e245a24789864e1e2243dc79d115520261548808862b0c5451e477584da2eca15dc36d05750bae14f82ea8e6b183c57b472f853e2a62094c62102511b9618d8b548d9f0cc4372468b806e1a2a202c4050cf315ec58445af8aee2c1a223c6190b5d0ed643f887a807f00fc1da4445865605340a3806d024a1bca032c8e700160192221c1af03ed107e3358ab087f3140c21083af073614c4509843c877328fc15b42b18e6e147a117c43d056a147a116c937154508662bd86388303104c1de4169873e075428f406591ce005400986f2805b0cdc2bd863e804f0194003802d004e08b4113822f05fe029c1fc813d025504de182816916ad04a609482ab0022001c1ec877504320c0a087c3af02171c3449b8b9508a504161cd843c813f0d3c15182c880ab311c16f8055013e14ec41b409f8dc620c404f845b105d027e06786e31062166c2f881030d36015404f883b0bfe20b4413879d0f3e20ac16e84130572124c5978adb12c615642b48567098e133c40f86df0d9e042c27b8b2d020a0cc43fe410b8e521cac3978937125a24ec38c843b145e171c2f082430695041619e817303022c5454d82a3068a007a04fc79f0826040c29d8837076a1b8c418845b105e033c082810b02e6043c19a87fd092a027c27b410f8c7e2b8431d410b8c4608841a7832906fd041637188310826120c04f84f702f61ff425c84a9066a102c072c6130aee18e204fc59b0be2104c39487350e561cbc49b87870cf224b438c84410876171c20f85dd0bc209a455489630a5a0cf426183b90702043c22c40558b7a1d0c41a81030d3620b4413879d0f3e20ac209883701ca0414241810b107612dc25384b308b61ff42058c49088e1114221817b018e184c288801f09ee17bc14d830d0e6a0a9415386c70d3a1b5c15b81370372299c02b881f005e2bc404f80548217104c2ff85610c4a2e943bf87810f06133c37587190e62170427b85970b3e06045cc4105906a0394209810b020a13b4265810d88b620c2085c83502061a6c20987290e6a1cac397870d0f0e1b1c39c893b0e32116c41885f30996042c41d856113920ac4187851d003e1784536899a821720c441a81031892007c14d8abf067a042c2e4826906fa0c1c19a83330ffa207c0638a67056d042e2aa856513e2207a082c83501ca040c34d88270f3a20ac2098b2b0dd6252c22d8831021617cc265878f09ea1c640bb810d03020414598817b0786114441d87fd0732109c19a8bb10c7e15542e04b318bfe158424b84871762253a595c4130f1a116c085c8270f3a20ac08188310be6132c27a817302ee05ec0c087fd021620ec6248335003e0dfc19e8abe8217125c2438bb118710396081869b105a1e7c20984e7105e2cac072883b0ffa0cd4233844b02161cb43af8b31090618fc31d85550c2e1724110826917692cc659884f69187230c4254c4b864a007a4bac975136d31261a786171891256e60b895a871f00fc1c74a8994d22a240454c4986520a8c0f08be305952fbe19a84b90c7d27f60e889fc965f124c2ff84130be2166c5548b6512c61e2c3c8878f0ab2159c496893b0e621bfc38c8bef165e171c2f082431535311e16b8c4585be2082595c5ff16552f2641a8ae785aa21b2371c59b15150ec60648a0082170e6c20986eb0e0a1cec1e183bd02160e1c1fe83b117922b9c3714c43892a13da620c97f140926364c6878a987f1c34227442f885e03ec22c4c3d8a062aca61dc41509e91c4638884549423140c5084be587320e7c49542d397ca0b4a598c39b021a04245984bf797ee1fe261cc5ff0c8930de49c852c986b18741b286548bcf)))) (q (q (ReplayFast.packedGroup 6 0x236a10dc3d107a6101c1e484090c0a17fc1da85bb11cd081e1ad865883e318445f541af91be0f4404483d3040e06bc33c84050e36086c41685550b9e14f446d81f1060e0ca444b8b8d12ca08720d7c8df07a60f240d7853f0b21087613881c5044506be46f81af046208ac0f8c82d03e2084e16a886483e30f441e983c917f206d65a78896835f081c04483d310fe087410d81b5035e07c40fcc53d11b507c62bf88e3061e0a6c46b86050aaa20b416a8b8d10ca1cdc3648b07059106b625c84a90029068e37b841312e9038e20989b480a7281439d875f08261702004c38f0b160cac10982bd0f6e003c11a81ad06c60a0c1e785b505a60fc400489ad034607c400782130656002411a82bd0f6e0d8c0d6828307e2014c1e785b505a607e419e8a8d0bd20aa400881b9047e0a4c1f980a5029a038c08889b283e309a431183ef05b607c2216c9b1139d07c644f88a1114e07c445143f18656003c1098235035a0af41b1828303f20cf4154823703520b22141c2830b0a08f20fcc32b046a084c15e83630f6e06b41e7858b001e00244d681a30b6a0b4c311832b03f20fbc1f88555047a09a416d889f1142229c60788a283f30cac0dc823703f20b6c4e243f18c460fbc16d83f085a70d3c16943f191420fc445142bd835a0f3c2c5832b001e00244d68213046a068c1548bdd0f461ecc11e82370aaa16140dc85b505a60cf415e887112a221b215ec2d505790b4e109832b046a003c3d1823703522ff215ec83d106a20dc41088390bfe17c4281859b139e1cdc49b87870a5e0af432341f984d20a0c16941f18ac22eca0d6c32b001e00244d68213046a005440485150efa187c09181f1047a154c3d1828304ae07e40d6842d09c506b60f882130656003c00489ad002a1df409181ad088d07e6109832b001e00244d680150efa048c11a81f1047a0a0c3d185151012162c0d181f9104907c619582350426003c00489ad10120cf42c581a3055214e42ba8513106a20943d187b303e208dc41e8837037216e2289c32b046a084c0078009135a14e40d18513138b0cac0dc82370f46072c44f45138aea14e42aa832b001e00244d68809067a162c1098235034627141c78513114127162ba800f001226b419582350426202419e858b03460aa43d981f1069e2f2416a895190de21d42dccbf10bfe2db439b45758a72003c00489ad002a15d41958809114620e41a782d510e114e60078009135a00542ba832b046a084c40485150346162c16d81f9871e0dcc311821303f206e41f787b717b907e619e8213055208dc0db826104d207e43db82d28a270fc4216c7b717b50a4e11b81b704aa0a4a1c7c1ad03e22f72119c6c3125224bc3bf89dc83bf0c6c14a41ad8656084c1b1800f03be0a0c154851303e606dc1198053001226b411a81a303721edc0f8858b071e06b416d889e871f1e6c21641df83e2077c1c782a903e6278c34d41df842608d4195823d001e00244d682a90a2607cc0ef87b70a7227142dc8265059110b641a882f104a20f418d8b751409099e16a883883e307c4007821306561e8c1c141f18656003c00489ad04261e8c11a81df0346014c0f882a90f66162c0cb8191012a0d441338a8d1012164c2fe83dd10462f4c216883d10c301543ed442d846e06e411e855505be1e543f987fb0fda1f9424989510c4a1de43bf87870e762ba42168af90baa1912411c68f107106b6195800f042608d42c5823d0f4614f45ca82130f6e06e40d6823d10c209a41548a61104614e41c789e317c129863db85610c3e2a042a9833d0b2628d42e185ff0eba2b8c39c8a6090c30b6c4514447842608d4195823d001e00244d680151012111c4304b958426003c11a832b047a1e8c5ed497b85aa20ea2c5c32b001e00244d68213046a162c5d08b95046e20ec0d4897b013e2ed616a887292f7003c00489ad0b162e844bd4bb393622e325cac009001e26b4109858b17421e8c4bd458b8656003c1098235047a1e8c2c5897b90760b6c45245b98c3e18742dc482384b216e2347c2df0fed162e19586170c7115e616f87f081e70354061868f01e508d60078009135a0cac0388235101110b611e82370aaa06e428e43f1946a17fc55488230f1609ec39c8bf1113d0fbe41a883b107220f441b8b9510490dbe16a87de85eb0b5443742d3906a20e441e8c0f106d014e23080528347075c0d1823e80a7118c195800f001226b40298809151a0aa422d821305f62f8c2f5812305ea0b2c16942f5930e0fc409c837a815f0b7c4124053865608d410980af047e06a4029800f12f60fbc0b582570f46116c1548bb50022256c1b740af80a6003c11a897b07de05ac14182f5042600244d6832b034602bc3db85410552144c0f9842c8a4f17fc4d444b597d21fda1f7c213001e00244d6832b02921df425a8014834715e42c540af8426003c02987a305a5014e11a82a90426003c00489ad0656014c11e823703be149c0d481ad0a822ecc00a84b507de068c1f5807f00fa029c04a80af085a2ed61b282d2815f0aa42f5861d08920dbc22d80af0599068e4c089af085a0bd40a48165034510b62f789c508592ece30f854b0bde10b629c842d071d08d6109800f001226b419582a900e2019c00a8981135e14543be861f02d61db41b7826104ca08d42a94bb1913a228c45386e31141) (q (ReplayFast.packedGroup 6 0x17cc47d4a138ff617c43fa4a078c220f224f1c8f3061e2202498c9310a4127561b282a305a1274e19782fe938f12cc25380648e67002c00980150e6526be009800b002a1d8a4d3c00b03b5261e009801500161c92289c5d50a2525d615189a683e707cc4ad48418c3a0a8c2f744fb923e244c47a891d0aa6242a1e4cb6913090ed647485fb10cd0e3e1da82dd10820e3c4c383c908ba227448285f910d60f464d789c50c22274a1e4c38f05be235a1c7c3b5108214ec503853d02060b7c623869b071e20cc41c847708c20f441e483330aca207a23bc35b165213ec32b86590bda11da420c2dd1082271c16f88d712ea209462389af13a70d6c4e285ed0c3a186460b82cb0592115c32c8263101207dc2db8443051a06a42e589cd032a026461249c792ea0ed4505884113620b7c62388d7138b0d6c32b845705960b3c15289bd96a607da4dac33511c526c6081869a935f0d6c594837d014a26bc2f68c170592095440449af86b6261432b8b6908ae30a24d6c30711ce21241878321063e007c47188830c3a0d5432b865506fa0dfc12c8289031216dc1ec83b281df03bc3d1498b8dee25fc15e48418a7a14ec420898b076a210450384e70206119c5058c470d360d6c4c286570a6e115c1674841908214ec29e83b5020617542e9845b135a0b7c623869b107a0e3c41d879b10720d6c5d584130ffa285460e82690efe0df439d83310e4e14724d6c3b50206282c16f8c470d3620f41ad8985133b195c29b8959859e0b240b88c26908314ec29e884112b2262e16f83d092b3210418383b5141618e42aa82df0793175c2ea838f079220ba420c3b5020610cc4ac82df188e20f441d8535861e007c30e83070a6a0a8c4c28477982e2da215dc7d3114a11dc1ad8b2916d20aec4204959860e0ed4505863916b218ec4ac84a705be1ff4205831d0af6207a4acca0b12b1261e485891908ba261a4b2c48312c91ede254857b0815169e4c389188aeb078c19e82ce8a6b188c183831b063e111c2ba889910860a8c1b287b70b4e26cc17f82c908862f8c29a8b62930f17dc480498185be20ba4bac3b5140d138e23b84e30c22267a4b2c5551321254647785f711d1232e19b896890ff21fc46548e7913617dc45048e3902217dc40b48df90da17ec47c48db922a17dc47e48d7906e17dc41848d3920a17dc47b48cf91f217dc486487f8bf221fa465c86f0bf623ea44bc8710bf623f2424c84911fd220e42685f710a521fe2fb886890cb23dc2fd886a909317dc48b472794ce29dc40f41ad8e4e135a025c04b035900260258008905b012c5d0482980962cba156c04b055920260258a8881df012c07747eb8096220a3d9c04b1425025602580948f47012c56e477d809627523b8c04b15e1002e025800a8027012c009476d8096271a3b0c04b130d1be602587a2802b012c00a46e5809620a22ddc04b14d116e60258a628b6b012c4d74591809626722c5c04b13a51616025876c8aff012c4c0408b8096022a2bac6110c3a111a2a9c5d70ba6124c043453990b20c7c48f45158286053423c812c8a27072c2b0851c846f01c411b8a8500560532271c8010bf6204223bc8730bf623fa223c01f0dca0c2445244098df2247a201c307114e18445c0863b0c72100c49a857b0a9a210c3db84078616007a201c47709520d94402830d003d0fc604f801e87df24bc28d43b58be20ed41e9c2df106d0ed616f85f3076a117441843b585be20cc02a83b487a3175c2ea882f107620d43cd83c9857a0e6c51343b58a7a20e21c7c53b10690d8e47d853d11f90b4e2ea856515950af61cd89ee85270ca431c423f875e0602118c41915550876209849316c9086e1d7844e8097012c416414b80da052a0fcc5690c4d07c62b38af88257177457540878736158421c89bd0c49012e02583d107a60f2416d889704620b7c3f5846508be118c46988cf1196132c21084130dc6236c29d88d7042e0e6c424895309061254249880d11c6064419889f10706155413485c918361d7a025c12b11a6012c23287ea8097237c2048403010e087444b853d11b604ac469845d119e0ebc41681f911ae17441448849038e140c025846115ae232a095c12b105a0b7c3f5412b91be14f446d812b11c607c447385f1105a07e446b84631196117c1494213884208fa095c82d042607e446b88df0812100c043821d112e14f446d85030ba20a24424882d0256086c59d4293919e0a0e1cd842109960ebc11fcb85089d08ae0738454843b0f441e983c9169d07e629f88de836b03d416641af830619aa095c3d107a60f241838323062620341da819101130d3c1bf408791be021c29f88d6810f20b40d7855511be0f4c1e4851703f2164429e81f111ce084c46d85f10a060f441e983c9171a1cdc10e801f010e0d3c0da40878546185c1e88089010e0bf4182832f025602cc00881f705a10876305829b05160b7c3f5846308be232c21088ce83f320b446f83d10cf21d8410e81f90aaa08aa11ac503075e262c37b422b846217c42ff83d107a60f245c687370e761e1c3bf8235112e0a24115830f0642007c4068b8b11a6189424988cb08b6233c3b8837c846b0c6c4e44231880e1024118421d87a21d842aa840708120874118c8e70cb20b6c16a889706b62192115c5ff167a2e3210ec30713921dfc39d853d171a) (ReplayFast.packedGroup 6 0x54641982db1139053e231814f1136209444c842102a222942ff84930a7a077a137c4210f161e444968715174d077e44c88a30a76021c44f41519132108426587ad112214f4451841315fa14ec44f81cb0736254c24184850c7e15540298a050b3e1cdc39f873b0e1a1cc43af89c30cfe0544547414f88c60b6c418882f029e077c41d414f906220bc21084cb0f3a209c415853d1072104c1378361003e182c14d8309067e2b343c9878b0f221b3437d873105ca0b9c2a3867f09da053c0c1841e86c320c4265841304de20bc2108afd0f3a209c41582a30c2e305c4dc8513103e14d418b8277067a0d84045808d0aa60de40bc866b173626a43c8878f0e621c6427685c70b2e2ac22a9c4cb0db21b6c3c387311352192c33f86070c12167c0bc895c8a27185c15180090b0a144c06b88e68a27019c0c780090c2e292c0a184a9097204942188aff0a26002a29ac61705462d2c4e982c905fa049c5a484310a25138e06b80db0e910e9e21084e282af0e9c01740ab82ae02aa289c613172507ce00881f280630efc326803089c7034c4ec44e189660ed223bc8570662206a1eac33312d10f461ad8c2b140d0ed6005801515950e3e25c800a83eb04540fa897c86c70e042c584e10cb10aee2b5805f04490ad60cc818b0226022c0fa82ce8407010405d8116822b06640c5808a82230ad41018465056a080c1c78111022a118c1b985d508be234c4a882bb135a21242498363119e0e6c4918707125e2dfc46b4363871e044408a820308c62544249887f0bae174c29f88db11ae104c50c8b3701a6220c471819106622ca215dc1110406117c469838f022a118c4a8887f0baa184415d82a506c60ed4467839b12461c1c497851b0a3e15540e889570666220a1dac35b0c22195c513845f0a7e0ed408989bd059d0ed61ad8b2907020ccc12c85b705220f6403e83b286c7120c24a89b50c750aee1ad8c1705962614164865701f203dc13183b301160f640cc85b70fd60e02101c38f022226ec56b83d1022b169c509411188ee117c1b1847708c614ec2eb81150a7a11941018111112e237c1da8aab0736144c39f893d0872124c432411188ca0d6c15d8bbd130a195c29b809f059e00ec088811301ee0f241c0808b07661d8404d847308fa051419d42bb8bda186c2dc82c900fa14dc1d98658840711dc232853d022a0d8c231853b06e6175c2ec88f31182238448882bb1212246c41d830708260e6c0e58a890e821cfc36386b70dde24f415b83c30872280c06a804904061214248881b064e0cc400f88570aca197208ac47706c6118c29d85d70c46119408a88df15560ed41cd81cb15121cfc49e843d0872034c24184e2822b18445de835b130a195c29b82cf059200ec07a8111022a044c07b82a50ee20e0404583b303ba026c1e68af707a911de29d8363071e1fcc23b845b0fda29fc544839b0e821cfc363893d0a6a1fe422d87ed0bae11745f387f08a6b0e3c2eb85d90c2229945404477871e14ec3f987950fca1fa41b185d70baa1dbc3f7835b0aa61fe429e87db14fe1fdc2b085130e821cfc39d86b7127a1dfc29a87ed08ce0e6c514847708722f3c06a80c3060e127424587d9032e0c9c1988381003e1f741348223041a250229ac5d3086614d431348c78ac22cf428e455386b618444ce8a2686c70e3c29d836308b6117422f87f10fe61fb42a987f90926248c383892f14fe2a222a9c38f0a760d8c22f87f308b61fb41cd845d0fe2175c29e87db14fe1fdc54483b70e7e1f7449e83330872120c31d863f0b1a263a27dc91f0bea21ca1b1c38f14d2118c46384650a76154c29583630a7a17cc27d45538b7a2b8c57884fb0be6154c47448c7871e29a4231853b0a7a119457888c70be62d3c47e48c78baa244c47a883d14160e6c0e5851f0e7e24f44638923103a120c4cf4b4f8bae175447488f910620e6c0e582170a3e213439f8333127a248c501843d0906204405d802d0c76275c30a87328aa7154c47c4b2f85aa20f2583c0f913352bc648585f311ed2b8e48f85f311fd2b7637483bc95af1f7c2fc87f49597004c3a94ab3831e022a3b7c7df0bf61fba15ac2b517b912063b784808eb30cb431c400389b2000c3ac47b78ffa1edc40f4aab904217ec4184a81981210e2513c6110ca9239e06d8afe856b2a0415a840311ae0b6c47349bb8fde17dc3fa42b5856a100e22f869a856b289c1c7853b0a7a0ad43f18825113a227c4518413080622942a984631131100e0e58891112a0e3c3f186410bae1764308840308c622641cd8a890e821cfc36386b70dde24f415b83c3140610e406a82030092201424184850922264431d8555066e0cbc421865d003d0ad629e853b056a1a6c2318aaa856b14f429d8a270d36118c15a844d85b620ca15ac6110bae175416d8831107220d44178413073626ec28f851b056a155421e86370e0e120c3768953089a0ef24ddc39b08261cfc39d86ef127a1cc43af83bd12461134241867f13220ddc4dd4aab85b620cc41d8839106a154c41745b9982e16e416482cb03ea03dc0454a8d84f62d9a491c5d71245290e52185f10bea21ba544c5d515652a06232869a94d31fec2f987ee8b4f117c2d34a278d36117c51388a70be6226a513c69b08be289c5064a6385b620c2530c2db1141289e2f9883105b6226a2d3c5a70be2))) (q (ReplayFast.packedGroup 6 0x18642d843e38ae208941f18522875b17ac30a861308921eec00583ac825717cc3868787025522ee2ce81e70a6515d63058b1881f303e44ba4361914614fc44f83611142209445d889b0d360ebc0e581110f5a2254448846308ca226444e8421073617641d3822f089e1ba42ba48bb95ba2092066c0cd11752e360888503186e2e32568cad113f1260e4c182b695bb117c5ef473d82f62552312c73d0c49297652e8adc84db09f4136895c974315a4191862c973f18042ae8624952b24b449d8a949737132c22a4af189c218ea0adc34705ce056c32444e1894e13821fac56f07e916562ca8af095870cac04a8211158528e658a8a388c8f118c5f0424b868a0b941258646905b18fc31d861510592e56231869a9727119430888ce879b0f341ec858e971f185c31d464b92fe27e2122c6450c9609145cd4b8b8c2e185409649dd8ade277213bc27104ed2cc60b180fe8337066c08a88ce8713100459885a4870f0e1c1c4845296ff1c5c3a68b96845b08b43734b7d8ac223b25bcc561175519e60e889ce880b19e4202857310a9279e4f386248d0b07943424b7581922f52503c1d11409216e2488a068e470a6414d885a8ccb16bc38d8573121d06ce1b2861d0546195c5f981b2874b199439183a496e30d941644551838a20ca23dc41909ed06ce32b81b305a1097e2a8825f0b6d06ce5a981f7002206cc2f7847b08612db60d98011185d2da62e586368e5f108c21d41bb837607943974b658c2218744464b4f87fe2d3a2a7c5510a9e1f9c05b884096c727e45bc8a7296bf0b3c15281f696ab0b7c4184b4f87fa2e7c4664b3d8aa22d2259ac29f0416270258bc615002506fe58b8acb0a3e06fc28d472580121c9258bc48b162d2ca600680050ea514862f1852084ef09dc41c49bf8c16046c26789bf07b52c8e16c88009637184c30a863f0b021dca58ac2dd15c52bde2458423143128ae0e88a2a95e314242964a2b8ade28aa571c64106e61a445064ad785b620d2567c2db105d1a462328111119d11fe37187ee853b00dc01a8530818b21e4305829c816f02dc23f4027879a009a011c0c5004517e60888690846b17dc11a45498ab615221d1c5f90745009e03e802680470e7c0114acd890e2cd24aac32112a926b62fb89ac8cef17c433b49518bee2542565c38b163514561958514821f17dc0874445801211122a4c60d0a912b161878c1082970cac0a545478be6151a46bc5fb11ad07ce15281f28f6f0fcc3db43f98bee0fe249fc30f127d26f619b89bc94e717dc5394a118bee284255ec4a916292ace1998bcc8527185c1494aab807603f404545838b06174a524c42113f21c0450ec3af0e1a292450e4a9d8b1a2b1254bc2d710412a4e02780a683a70e141c5851a820f18845a54043820e0efa011c05d03a6010c0118ace951f0dcc5ee4a1d926e140c5518a1d05152a2616d883a950b24bc52f4a818736158459e878894f30e1c1c5852c94e7108410d4a658ad22a1a4d6c3af14b62d7c29943f5873626b431241ab950a0fd453e825f035528de3fe881f107225cc2c1863f0c2a184c25c840a926718ec30b8932849b09342974a2985ba283616d87da940f0e8422049d9897212a41da49d3977218ec31c84a90ae60ed24dec4b90c7b163431e49b98c12131c32446778b3624dc3c386768d571aac40849b590e21b8c43449ad8efe1cec3828b8f0871052e09384a90295267e0618b22933b1c642e340e383a2159413b80e314bd25463c8878f0e2a1bfc1d78bb69283132c5e349238ef218a2473c0c31525237e380843891b70cdc54e43a383d22a5a0e6c1cd0745052e06d814a91af07a450848d397b220920d7c179035d233e0a78bdc912f18e431d855509062dc45dd43ef8e0e176c1f7487f8b12174a1d1c3a30a3d21961cd885090932d5c512457589d20ef20efc17f03bd04ae095845080a3002c028422b8e1a08ac2ba46ab8d56205a3b7c84d0dc621523acc15d08a111fe23f84308b0b048c2c246db8396244236cc4290152114a355c6e310311a460698b7c83bf12540ef8a028cbf197c35581ee8aeb1e1c3868937089e17742f086490aea14c20c3c187156508be281839b16e2147a0a7c14f045e225444887ad114e209444e88a108be118c44d8899099610845d883af089e1c3c1d3853f113d08be117844c8bb30e6c5c245d788c620ba117c14f05b620f441b845f08c620c45aa882f099610841d7853f089e20d43878503073624b439c822e8b330e5c2cc45d38c2e1d622dcc463101d169e23188e888870a8c17e82c904b7096c2214585830e050a1c7c4a9071d1456006812514e6022a0b5c51502d6050a2a9c49501a629c20bec17d1875151e2658b9e8a6b00cc01b8a5b0f79144e036874889c7037427143a787361ce449681cb074d107e18d883a874f147c1d389fb0a0a141c55e43a787361ce44968a7913ed0de6348852283bf1c143968708829f117c0a7846303be229c44d889d11322014265842101a6125421d87050e5a2f1c1b0c53d1145077e506844d08c60b6c418882f0ffa132c1d3414f88c6053c0ef8307114e226c412889d11320a5445283370a7a210c451853b042e227a0efca0d089a0c1c0ef82db067f20c414a882e83bf0b6c418882f10760cdc197853d103e007c41c853b14ce2b3441a878b0e72297a0a7ca37029e) (q (ReplayFast.packedGroup 6 0xf4168807b001e00340028749059e0cf416685ed0c160444041846508be1d8c3df84cb135209bc24184950c760cd438e42d1800a003c00682d10e9d02ae379835b1855020e03d87d305a21ebc18780830f7e1e9c01e800f000a00ec00682cf06b61f5c0558749052a1f0c232808181022ca2055c7af0f4e00ec01e82cf06b61f5c19e807b061e0a6c08886050f621ed40078005001a11843b18b191352132c3c9878b0f22118c366893b0e2a1cc459482e70c4e18a423683e50156114422a84290a8a05dc1d7867f0f9614f43e742d185b61e7a041c08108be1e5a040c2df0f3d01ee3d38083010201ec01e800f000a00ec0068a55054627543eb82d1069e2c543a743778b2a1352122c0b10c9d04de09b890508ca0f4a0fcc60503f108f618f8c12826f0f4c09b8540836718441ad8656826f06cc241823d122a139c3e5846308be23bc47d8413026e245c12287070e0a1c6439689411232282c25f88a10e1213b41bb84c31712171a25fca0b130a0f241ad804d066a195c60583b3010a16da122c4210366120c21c85530736205c48684a9097225344c388370aee0b6c31c8335114104de12284e70366118c3118a57047a2454209845f11f6120c53781370e5613b44a084c312320d6c1c08ab70cb104de0d9846309ce188c25f88ef08be23ec2108483125a24ec21d8a2f0566222431482a3013e266c1a786f10bfa096c07a8136846728b411982b686a70d3c15182fc84b31e0c39f89e684330ccc10c41b387a60d4c0d98917048a263412c8541937e21ba12cc23d04b2205c3e4854084b308f448a8413092a154c382872d12822464505835b1322195c4c284c3159209645d184ee836720dc4df886f036609144d98493047a24543e5841311b2214c4ee88890c0a249406988170f661ea24eec09f13360d3c15186e5064a096c07a819113b526fe16a88368f53246422f87a893671f2c1838321061e0c7c40b888910a6064452581470afe048c3b0837a9313124c4c4424593ba22820bec41317822504265849909ea05f40ba8a47048a171a4b5c33315f5233e52382450b8506ce0d983d2827304e4561472587060dfc143857e836726cc47780bb022220dc467891709261c944c6844b08420a545188a9512321814387888905aa06cc43748cf92d6233c4c6496b860e18ec5c7863f129a22242c6830b10a5233e41b823d09ce04444df88cf12d618ec31f894d0b0e15024dfc83715ba29844b5c9b311de02ec19683350666222440b88530536154c4a3c1c5132d1c96187831f064222243928852924b28c44c64725902e035c06d87248c07180c57b48d9863e1fd62b489248f930cd44df863a87a70f4c3fa432d8c2e0ca431d42f5843e0b8c1968932847b0bd444487c9102e0c3414d823d106e072c16f87f508c623bc0698997140522e64a38a508f93277445087c9122e0cd4557894d12d618ea3e4c9b311de0bd44448605061e20dc11e88d911721f2421b49b3906e0b7c4d942f5906e277445089e905e922fe193866f032a02542bf88be8cdf0dfc337838293d30c9c3e582df0fea06444f44aaf8b022fba4f4c3a906fe19be146857e85eb2774450881705ea0c1c1948325122e19bc42949b388c61fd2337c23d0ade126c41b81cb145a19bc15b82df01a61fd41a9c46311dd0bd64f489dd11421f2c2c58353106e0dfc0b189b305e927a641b89dd11422fe417a496b8c7212a44b5423d8a7e243209dc0951586084409d823c85d30a6c17449dd85b620da0fcc31303f126fe31f85871299263622f88fa8c97192c52f496b8ae6261a4b3cc410761253630a8613130d22fe142837c8f530a5447d4347868e26fa3b9c32b15860522365c93b0e72071c4ee46b38ac2146a342c5370a811a0639c893b13d1193e23e896a8c67044414d860b051512260e28275056e1acc112447189362e821d4c38306fa06642bf411b955e193c2f0894c8147182c17389c10236047445f402f974e118c017853f11d900be01788f5014606961ad845f185611943f589cd031604545fa85ad0f51028e04e882e805f20bc017809d85aa219a017c45f11d220bc4c6853d08ca23bc47583af099602742c9802f153e0ccc144896703320e0a017c8ef0b4223ac2658503105e072c08887b911522324425802f0146069419483351102203c305829b0d0a034406083a90c6e1854309877307ba11c459a820b03ca1a043654471925622ac244811f0dfa11c21d4c3af0a06072c3dc88c90aaa15cc2c089390ee607940fe846914da2b520d2cb1b0c75028e183830b171e2202017c593005e259c183819915b502762818111171a2abc2aa860b05262202017c51703ba212c47584cb11de0ebc088882f0f7223242c985a112ce01ec0cc828d07060e0453e83290c6a0cd431983a91102174440784bd0146027423486850176030408b802f01ce0b1407a8aff173606945368b848d0b0a6c1d785030396044415b839f0d7a082c34249679686259c14283570ba218d41be496792ce03dc1ac8b5f05952d0e1f4841c931b117c47488f31686212c18f8bb1131a149a5a1c8f305122ecc0c88b429767117c474880f16322ec623288ea974f118c4784b198a4e0c843c5893b147524e65088939139d2abe557864e92e70ccc4b9439f83a20c744c182b707320e7c35e88ab187d2b76308863a8b63) (ReplayFast.packedGroup 6 0x56c55d8a51023a00f40e48846836320cc16a886b05b6227416f87f1029e01342d982810512062c07b83590b160b3c16588850362181418781f708c623ac4838833009a00f448181cb15010dde1cd843f0bc21aca0b5c00701b601b40b540f581ea25d20dac2a703690d160fb82c884571aac1be8199075505460cc83d2829f2f4c3c9886b009a04444278151120e14fc231845f0aa2240c47588f70ade10840a7890b00f6273c1a2873701ce28744ba877c829f154423188eb009a14fc481856f08be23dc29e881308420e6c18f811111a21f0432085ff029e1c74442883317762cac39b87410e7e122c24e86330d8e24f43a7805682a32f4c3c9886b009a213c18f811111621f040a8890306ee117c01e822b11ed0dde5e9845f0ec2242c0a88903009a213c2b48bd30f2621ac081831f0222234445887c111ee10841bb86270ef21dfc38689370e0a00f41d78a730b2a114c073815f12ea221414d828b0a1603cc00783e107490dde47b804d0c0a2214151897516e2039c0f1803d075e30520a8c37702a1153e1518b7086ef213c3c9886b17a607442de804d063e118c4758a810bfa18142ff8885121630d404f8b070a9e0b445a980aa84570ebc2b485ff1392166c5438779164a09ac13c89370456103c1bb47978a0601ea3c9c2d510651df630288848ee716442d9822902461be23b6caa511ed1d8e18789268ec3118c4754671873619c22bec4a1165514060e38a5e89ab088c0c582f8889b0bcc17f422384120df41ab811484130dfc1c1828d0afd01662bb8990809b11343b088eb1212227402c890b14162f4c22f88f7084213544278209120614fc01e8833120e088c4ab8add170215dc02689ae8447117c47b803d075e1544475842102221f0445888d1060e0ca419a801f10260a6c0698223056e120c24f848d0d7a1b0c4c8870d126e1ad42aa844f08a6165445d827315410826427839b03a20824241832d15ba264400f8307066a155414d881313c2034c4ff44d586662acc481839b112e20ca02cc8eb00b222745e9890308be23dc26a832d003e0a6c280830706660cd4427881303a2034c4cb89f88a03117c47b863f0c76185430989af0ec61604427890703a2192c05d80d313ae204a26ac9030906082442783330e5a007c14d845f11ee10841cd84390e161b1c41981cb112e185430989af0972204c06983b9861a0ada104c45f11ee10840e8839b045e10e403d8707150a241a02cc89d11d601642418209003e185c149832910fe2d642bb884f135e12a423c881303c2034c18e886b05322fec3f8845f11ee088e47584210aa20ee2104c8eb00b22274111820917a5088e183830b061a213c409858912d22fbc55e8613135d0826475822308be23dc210803d0c160a6c24181110f822344104843b056e1c040dc85510516213c28083330b1225a429486150c260fb44d742238176034c409833513ae12a407289ae84131084305829b02221af4362870d051624f4539843911ce134459f4059913a1f04458832d003e0a6c3b6863b0c6e15f44b58307066a1554483884f1026034c01e8833038a09d424482b705be017c02c86bd0d861fc438686b50446117c104820d11ee13545394771857e14ca3b6c89d065a007c30a8613135e1d8c1ee858717de213c409829b061620cc0e280d3056e1b1437786bd126e1c3408887c111622f443f8845f007a14fc47b83af120e29cc2ca88bb09aa012420b8ba88ec70ccc416876d13e218ec3b1858d162d15e623185788ec3118c5e9474f933e03545654345875e17dc6168a5a8237182c1a285a30235011e0238a328e930c8451d473d8e1a24dc58e472f869e2fe40b1c37f04aa058c052808a8e5b1c941d4818b0b6514ae265873c800b00142954139800a04e2392c0050e4903be00280ee8e3b001445f466f800a19ba09dc00502751be60028772833700140cd46e5800a2b0a0c3c005030d0ea600283a8890300142404115800a04520fac00503e90d8e0028362879300141e442b5800a0ad2355c0051051193e00288088c4b00143f54095800a02522efc0050f450f4e00283d28b77001457f45b7800a1dc22dac0050f8d16ce0028760872700141c943d7800a0f5a1c8c0050721164600286f8879700141e5458b800a1b922bfc0050b750fa600285b4875700142c8438d800a0eaa17cc0050b150bde002838c85e700142bf408b800a022a051c311014504f65be88f0804f001419583e907e601b4091813d0ec208dc12082f304220be417b8027011500a642e8801005221c22d5c4cf15ea13c22a2c37317d915062d6835d0cb114f625080d3064214f415b86c5125224f43bf8a1f0c5514f62ef85e5143500ee249839b0ac200ec2ee85e10c4914ae29589dc8a7714ac55b425f8a56097a29bc52b1591110e29586aa83e714ac221413783e604da288c52b137514362958882897f14ac471446d8a56290a1f7c52b142507d60fa813687cb14ac4e242b5856a04da12dc52b04b50136295804c87a71df409b42d18a6e04da166c5b3026d07de29581f6815714ac2db40878b5604da041c511026d02062868136807f14ac01f407b8a7a04da01ec53b026d00ee1cd8493010e0fbc21c40058f3e0b54002400f89161cba006c5930cb100163d3800f000a003416880ab0076003c23180808077003c04087a70076))))) (q (q (q (ReplayFast.packedGroup 6 0xbc19e83810b9a18941b18a2710ce23a447981e90ade24e212ec9810fd9079e31289cc83af20bc0eb80850a822fd42f6861b0766115c22f8b1305b101fe41781d705120d04198825d00fe02142a08bf503ce068430d845f07650d06144822b17960b663f682d910cd09760f3811515bd079e4e6809c83af20bc16a82df10ce1fb4312819d1399051e12e808a821b0c94392837d033e0bca070c4e301c103b6397899a81c300240a3814d024a144a05cc57b153901460f38a2480870ebc2f68937021e2c2c2994007821a001c2ce803c800f282c58a81db000e014450586150c2627c429f8043081620e4200803d00aa1a9c3ed40438c2e007c003853f00a227c402181d903ae06e40868a0b0c22185430985fd0bd617b401e803f05be03ec076845f0ea6276407080b906dd03ee20083c9131d03b624180ed088612e458286e30e6503b614d8111061a034c15b86bd0d8a24dc3c3893d0aa610ec47e85e10b3614bc25d8aa903c627cc4da40b981f610bc05c816d0959001e3098615008613540038a0b162a03b40edc72d104903b601e853f021a282c30b801f00a2010c0dc85fd0bda2fbc076829b05be0d0418680d3056e1af40ed876c86831acc3ec41db8e1a0d043fb845f0792076c47e434185361e1c49b830b04ea166c1a08b67155212ec3b3833d0d8e0adc06985c70fb227d4221434182220f241d287ef05aa0ebc5d6876081db00f429f829b0222207c41c87fd0616166c35380d30fb60adc02a86bd0e1a24dc07683a503c60d0441840ed807a14fc41c86a70fb601541d2883112b603b4410476d8fba0f2422f876e8ec31fdc3ec87df04ea166c069895b056e0e94361874f88262672396ca0b162a044416f8b930fc5089e113874e82fb089c0be426d844e09b2051c227014506fe11381be8e37089c49546f5844e2b2a0d7c227035d1a1e11386868d3f089c34f46b9844e1ae236fc22714d91a0e1138ab08ce7089c5ce4061844e0182335c2271155134e11384d2886f089c21b465d844e1a0a318c22712b917d6113865c8b13089c36f43c7844e0f1a2bcc2270cd50c06113830080f3089c03c4529844e1bd221ec2270ce5088611389ec80d30f4c0c88069025b053403e81950442052406b812c835306a40fb41db875e151a003c0070022076a1f6c19f0afd014602186150c26161c00580150b12076a021ca0b0c2a184c28b80430b0e1c6c205803d05be263c22f85790e65010e08680430c2a184c2f485290c7e0fb40284043821a00f42ce85e90c6214fc2948395007a0c1c30b801f14162c5430a86130bfa10f420588250f3a209c41c83dd066a0ccc2cd87fd103e034c35387db00aa17d437480d3155a0e943808831075e010c08546a788be15e4418443d8bd218c429f8529007a185c00f81111416184421e86a717260cd4359c45f0d57110c1e446a797c20cd432fc2df0fb110f61ca83070536034c32f843d0e161b1c15b8be105be071460c443d81a6110421e849508421a2e1d282df0fdd197e14d80d3060e1a441e4845f0cbe0ccc4a3876e8cbf2ad41e446278e021c1c3c386ed157e17ca2fac22705361afc49682b7133e27bc0e781c10bc2108c495820d0ab61a9a2f9c76915ca104c1de83c300921a2a2e3c80101a6219a23fc085115d0436505853f007a0d4423f82df10721b8c086459d930211fc3f68a0b0a7e164622f88f111d215e637183c888ff282c29f84630fee116c23f835089ab00544d3420989aa08222bac06705e515462ce826b0b8d13fe22e85a8873f089c1cf44fd961a233a27cc5f71439139e2fb8a48823717dc08d42598ac20962125c60b0495056e305815a874f089c1d344e5806a197a26fc5f716fd137618f8a2a843717dc10d44db8be62e6a25ec565140d12ee2fa8574833701fc0cd41a189ce0682258c4e7097912be27384ba88cf139c233441d89ce107220dc4e7083512b627384e48767139c1d9404d89fe01320cfc19f009906360c6804c894b1294026419d833a0132255c4fd0099119626f804c88c3136c026445d89ba013221fc4af00991006256804c87ff12c402643fd89f201321fdc4ab00990f26232804c874b1174026435188c201320cbc1970099089e415822705be1fa2113c22707fe0ff41fd8111007a2354231845f119223342108970844f0e941a888d50a060444113874b0e2a117c2318b4f11910d461a883a58fd20b7c415435186a2225416d882a86a304441d2835111c10e9641582d510c614fc46e83ff07fa1194026845f08c6233446486e30cda17e447283c9066a202a1a8c3ff07fa0fec231845f08ca2324466804d0926108453a422787fa10042964223852e0a6c2f78621003d06c6206849709ed06665c5808b014a05220c9c3250e59053e1138590811b0c943928189012a16cc1a8837c809b20cc0a7821f009a0b5416f82db10d61fc444e81b1011a14fc48184630446117c0e588eb16660c9447b80d3110a22e44fc408d906602342bc88ea811b20cc16a886b05b6227416f87f1011a06642bf82b510660b5443582df0fe20b6c04681931026034c0268321113a053c00288850c0a117c3b6408d920e20cc16a886b05b622740d889cd1216013416f87f1029e162c442830f05361814088821f08c60e0c1c088eb16660cf42bf894501a602343bc87850d921e1c363824b05ce) (q (ReplayFast.packedGroup 6 0x142226c28900d106be210839b0a060ebc2fb81ae888b12cc5224325864a01a2221c5cf075110be2aa856506cf174c03442fd86ce0bf21fac5ff0926071c1fa43db8572311a1b8c37f07060dc40b7825701150f462aa85650c720f2e1998068829f053c22f80550fb10f161928333111900c637686ff00610eb61d7821b08aa109c075863084f309e427b4389898e2e4213cc46b09e906b62bc81ac84a3121421c424d884a108c38d41ef84a20932018c1ef006219f4356424f8a060a74551852d049e28f42d283890eaa13242c442618622182c1ed8b35023d094e13c89ca836f01fc47840dd81ba01a40db882f041b0b7c0eec3c90fd906de44c8335105e01fc478841304ea0b7c16a87ed10ce064422f83d106fe23a447a833d069e1b8c00f8abf007a1e3c4768719116503765ca833503ba03744d086150c2612dc31f81b70b02263c16f840a836f0cd40ee80d901be268430984b7050a18fc2c781b70795056614d83c5041a183417482e502b219820eec4b7050a18fc1d689a0836f12dc4d0863f0c26185400a858107ee17b42f48285065a0774130825308fe06dc12a819884c30e0c1be826101290fce0e8852282db11f40b683b28307060c23d43eb873a1c6a1dfc19707050a16003863a831b0dfc0c6837c82c7058c1be418d831a0be20fdc65108ca0be42e841ef8a5a14c412781ee8107020c5cc406983f601a2076c0ed013d07ee16f881e80d301a42264181865a0a4c1f9828480d30efc0fd8623088a212c3ee881f08be2134210818100f600f442a886508260fac58a84cb1086254c2418495065a1ffc19a863b0c7e17b4309861500d2163a1f5c44510961f7440f81fb077e060401e885110ca117c42684210cda0fac21c8707125e1c9c44b851f060e178c0d3842e883b05fc38443eb83f61114425866d10b2207c241863b07d626420c0c45f109a108428683af0886216433681810a7e21444328503035f176453984c30ca6164c4cc852d09d22daa0c0c855030229cc26181b30839060620983af108a1e84389870d0dda1bfc394818116ae22ec2ca8397144a114442184ed09ea06bc341445187a20cd42fc87fe888721341d7850d0ede151c29f85d910a10efe1e487dc83f71f741e484451096114442881fb082600f442b84930b7a1f7440f88450f42117c426876f0a1a10841d7885914ea130c266844306e6120441f81e9077e0e741cb80f10dce1c04394875b16ae154c27b87750d3d123e1d7849314ba0e741cb80f1124512061ad86570cb217b430c80ab04c60b22228c1fb10ae111401d884a83f7111442588570fba207c42a83c908be124c42684210a7e214443284390e021c1c49b86ed00f60ebc508822f03f62a42078c5fb0e1a24dc39e8a4f0a6203c411043bf875e07a42fd842108721c04383870d126e1cf43768a4f0a6203c41de83bf0a16142420680450e35113641f82d5103d111623187dc8887210c16d881e87d718d418383eb085f1ffc19a841c87d70fac00f832d083b0b6c42143eb853629dc16f87dd08be0f24231884d034e212a00dc31316ee1de43c2877f0d6e1cec00d43b98b42083435486cd13810da61ad89850cb20d8e30d83b286b30c2c0e8898286a70e6c4c1420b87020df40cb833a834f154c069899682d328443a587150e8a1ce43a686c7075e140c0e8829b0cf205a415b85710abe1b641e386690416069a1a0c72b125a154a16cc5870aee004a169c58916dd09062ff8c0284730d645e14237873215c456942298f162afa10ac31f052906862a983c8833b0a6c1dc417d852a24420a7c443103904ee37186f2827311cc1d9412589422a52083c0d30c95038630e832b01ae2d2c1f4836706d2063c28a40a7885203c4228406780ce1a7c278409780120382033c06709e102460be869f0cfd01c6047809109e9019e04b84ec805706741c040258c460c3c1908539111e20740128215064a187c1a98b2f10e9009619281070ee604ec09c802500ca188409386f900ce01b42da844c804b00240388149024a048c379802b046e0094120821107d6029c045413b820e11140c8867a820f0c940a786e5020e0fcc032847508e604ec2408575028504ee08383f300ca1bc400481a10471041e0a786e500120c9409d86cf05e6041c17d8229107a050c0d08a0e8277053c3728009064a04ec179834f00ce050c01586f301ae08e652087fa829f049c11c806482770c940a7813b06f508e60048125004e1bca083c0090d82090411c806d042a1bcc083806484070ebc3bc877f0e1a1bac3828a5b175229c407382028343036c06b86f282170b6c44c40a38b3624dc085867714d614ca030c4010c6d006e3c386c9062617fc2b281c704ea2cdc59d897905a62c8458083e30a462d042f185e101221da400d815b148e0184051811f091e190c352411f823a047c38d40a5814a0682142c58f02cb0f642584147848208e404c814680d70f3c1be835700d615fa0a3c165028d09760c6819f011501fe03d882f013a09742de802f067a01fc17c828501ee0b2c0cdc2cf054a07da03fc25d105e14fc47681cb08be23a42de802f067a044403f88f5070205cc0ce819b022a0644265880f12aa23cc08982cb059e17b40f18263127215542e8863714fa10720ebc33101dd01fe29f88ed105e01fc42581c700f616f40eb825d022a) (ReplayFast.packedGroup 6 0x87c59e44ab937a01a20a5c14b00d11226465806880130024034402d805a01a2147c21f051d04a610f812888cf087c5a444598bbe01a2229c21f1605113e2d9806888132a7c03443fb8b1601a21f7c21f14a50f8e4ef806887bf27c40344281850201a21eac57b00d10ee610f858e80db01b40344337866e01a2148c21f052108ee11d8068873f1634034433b843e0cea0ecc1d900d10cc6198806886570cac0344353869e07ca150c2650155093e19a80bd080a0a1a126c3af0842124c1cd84390e021c1c382870d126e1bb4497877f14e619341de86f7173e0f7c127411d8c0a1284220870b0e0a1b1c3bf824d033902f630a8ae0815b0a8408e80bd085202b438b84528697030c34a433388be23f20d0c1a104ce21c2169c34b00d10936126851912d9068645183c905a6243c0d087010e1a00f422f88fd14e6130c265848112390b4e45188390396145c1e480d3086604bc501870b0d8e067400f819300d2060448d8a590a79068616987f708be068447e424d8e0a1dfc38081c303aa0444302829b12da0a2c2ae856d04990b4e16f88388513001c1ea4287866a2fbc31c86130c2a2c12108c7410e16034c4fd40938b821624318875501262ea426c41fb842201a2012c623004a10220d9c115070106ae12e8bf50a8212ac0fd40a580021002035c2d50fb500fe2c68333051206ac54f400180ba1f6c000803f00f600f43fb87f314fe029416985ed0bfa184c30b898f0fc20d4c3f68467042e06cc0348555066601ac14082870c9d0d4e1ee87fb06e601743ca87e50866116c27084ad0fde29a43ec84cb04e619d40344273882615941888261129e1d6c3b387650b2e167c36487870d6e1cc41a3827304250b4e02e8001007e01ec3fb80a50ff6104c01e8a7f0fe60dcc3ed87950fca0f440d987ed095a116c3ec87ef189229a426587e10c16253c2cb859f03ca01a413a831104c21d6c3b3875d0eca1b243c386b70e721cc41a3827307c6084a0f2c33304322bc20d9c05d0826281410b873f00d21cc40eb85b70fb205cc62140a58c2206cc1ad898505a20b2416782a708ae2bb201fca0d0fc5000601f8a0d0fc614fc3f98a7f0a060b4c30b898f0fc216045f787d905360c3400087ed179e0d4a000c2d30c2e1f8450687e3131e00fc2c08bef0fb20c3414d853f0fe60f7430985fd0bda017405283ef0ff6140c3ed87950fca116c27087ef153e0ebc2658069058a109c0b481e303ca0b24000833d0abe0ee2169c03f141a1f8c29f8a7f0fe60174169845b0fda144439f893d073e280c3ec439f866a274a169ca0d0fc600fc4b9806900ba02941f787fb0a7e1fcc28187db0f2a1f943f7846718920ebc26589a10fc21f64305831105360b14213816903ca08dc000855f0b422e32000c0010cd508de206823680030004068839e858b179c22740a58c2206cc4c283e502e204e45b4403f8fb61fdc01f83fb0fe6001c05282c505a50f0613181f684370ebc51386570b26130c19c85e104350b163fb87db00ba0ca419983350fc201a43ec81c504ea0a1422d87ef0dc61fec05a8984850b119c5e783e5033a1fec361859b0e9d029600387db00ba0f0414280e506962d6431c87ed08ce27641da80690aaa14943ec847508e609d45ae84590bde1f8c07e82c506fa02941bf43fb8a2e1d0a169c2db0fc509862b288b68427104c1808a3d0c621a8c33f8bc1030903ee2bf837c81470d443f6405d8d360e941a887ef0fda03ec3f9800707f60cd419483330fb21f840348bcf00ba18dc2418a710e161b1c0ce81c50fb5017607d87f307f60ca43f0829b06a21fb408883350fb22f3c1998069060e0e943f782130fee15542c38577076a11a43ed81c509120adc02f805d0d7a24a438686c908421e543f2803d075e29cc0f7845302be0b4c130834301461f7a07dc0fb0a262654034451381f60d443f683a50fde084c3fb8513131e084c3fb81d10c9602ec06987d917de065c19a89ea8a271fb431d833503a21f645e7864a81f70d443f6839b074a1fbc21082130fee120c28980fb087208643838069125e14043ed43fb850a0394289421384261fec58a87e307f60ca43f0829b0c160cd43ec807b074a0d443f787ed179e14fc33887f288030dbc3ed43fb87f618fc2c0898f0c750fee289857307f61fb41ff87d90802263c10987fb162a1f8c14989730fc201a45e7807b0fb607140ce86c3125e144629f8c3d0fe513fe23587368427084c30889910b0215cc2e583b508c2194a109c3fb0a261fb427f87ef0a7e01ec2d487f30fb614441d784c30736084a289c4a50a250d6614d83588a2710041da43c1850a039427040518a66014429642478b92091c2e04019878200641de450d93b21f62284c33d0686312c1be44f584ea2992077c0ef00d10d2e003896883df14242a4415d899a1d62095c4cb0f0e24dc2cd850313a204ac575838903de057430583c70daa0d2a271c4971621135628581e5178908b61168a90899305cc1c0833d135112ee2db8068895b075c06e447d8ef613b223dc6110eb611ec4b284c088f7104c394875b09da2e0c5464059879e0f640728059066a12c2235c5f7075e1c3449b899314e502d61ad84810ca205c41d983d901562d4c4be82c9016a03fa0b8c35b010a05c40cdc19b16250d8e32c83630ca91156388867e88a3158426040518a12))) (q (ReplayFast.packedGroup 6 0x16841758630807f16f4017836108b60074624801f00f620c41d7879d104e140c1e784b3088a00fc2f685eb0622031c14d82c506b2109c1ca8169158e11220f3c085107506be042883b035202142de802f06c206bc28985110a12185401f840a835f033c03d85030b7a00bc1b081d1073630f41ac873f003e24f438e83b10ff906a6042801d0fb5021600e82df0ff200041b74031803a003433d402f801a28e400ec53f003a0ae400685bd079200c404281a9003e082411781af09f608ac41d891f068600bc141807a835f00342de830f035e11341c1837d03220cf40f3802f0faa2314103881c845f244c4888343005e0c3c11742098352007c04280310792007400685bd060e08244898911068600bc117c29508be23e2104c3070352007c04280310792007400685bd12f606bc19881e70faa231440e8235040f0e6c0cd41e7868600bc4c4877f0e0a0b5450187fc835f15bc30282350736124c34c41a9810a00c400e85bd0e3a064c23181b70572299c5e482d510761ff40b8c56f0a790216231801d010a03de16a8834810b16f401881b708be01ec1e4801d001a0b54418883d09960ebc0b885f914ce1ff41988a368063007400685bd06c22c54597401d879201ec081800d0b7a021407b801f035206bc43a846d10da182c281846308be06dc434839b0842132c1d7817114e62d8c162801d0e260a7c01841af801a0824231845f046a20f441a830710620cfc41d817114ce0f2a0d4c085001a16f40d440f7810a00342de80f703530d8458a883c81ef0214006819303520ca407b887510da21cc28184dc8353082441040858b7a06a400f8085162a0d840d782930652110a0d7c5bd010a2c541b082350352007c0c981af01ef0d3c07b41af835e21b207bc99b01ee0be40898380835f0fd44394085801a079c042823a83530b8c2de823b045e06a40d781e704562c54309861506c2117c47c88690e66140c1cd8209040e00fa11dc00d0b7a08d41b08b15141108d6231807e845f16f40d481af0456079c58a83610a22117c47c88690a060e6c104820786b20cd4069881083cf00340d9c45f120106be14d8111061e124c302846b08be23e43de84368353044400685bd075e021458a854703520d842ec886d00560c1c1044085810a244a0d4c3af022216f458a84cb0a8e0d842fc85d9102a21b419a820882fb0c3c14a402b82fa244a006c1b300560034103853f03ce01ec30881a9045e20c411a8171090612540e884e10eed00362de81a9035e00341b0845f14c506be03d81b3005608ec00f861d0a7e079c0d78493046906be0d7883a847716f40068361005606cc11d84210a7e079c3cb824d035201ec042883a849b0c2414d81110c0a124c4a4423b8b7a00341b082db106208be22f81a88457117c47f42078b7a003416d836083cf16f40068ad706c106ce0d484630b7a00345678360835700043ef41a9801a1a6a0d2cb6d03ed025602e87f8810b072c0b8402b801a00a61e4869a801b003429f8085106a1894573400d805200340e5807b00560254231807f02e206944344171987a1cfc37787370e1a0e6c1d7842114e60f241de84e9045d025604a802b0052003403d850303961fbc3ef82a703ce0d440cb807f0fb2034c144409580520b7c006402b80520b5400640298056184422f809502e200a2015c07b03520f94014c82105be117c3ef400d906201ec006882100521f6c153835103ce01fc0d584210aaa262a014c00d10421894014400d80f6140c41883af05320f6c3ed8463005201fc146844d08420eac0e8800d187a17f427f4029906201ec231802b00fe08ac1e480291076184419a8235092a1ff20d4c45f02e1066e069811c82e30f6c0354085810a20d404cc2df0fe50216015835b179100ae0d9802b010a16b422f8362805316f4320837300520b5404c80fd8a7e20d204cc827106201ec19e85bd0c820dcc01483db0fb60934017402986c2188c29f802902e2025405a82a70b5a04540f3409580f60d6c04a8b13059e066c2f68b50812b03f417c89cd1796081c2d685cb1556025404c81a8840f115c10341a986b60f942f6861d05920cec12d81a904750a9e1ad80b500f616b4008819b1662079a0cdc35b0335004600882a7068905c641e891300f6072c16f87fb08c6117c03f89010926108411740298a7e21b41b08029161206da014c821039600a4249807b187a08bc39f85dd127a2cac501817080530c1c190802882e3308c014408d86420c3c40c808d003d02d61ad887d06d1005624080b502e20da2009c015002511ae5798701161d09362fb824c87f3301c3fc40138026002c2a2875285830ebc210839b0a0610e4380870d126e13e41458a5b14220b043ef42358842140c1cd846b11bd00362fb86fb058a1d14261800d0a5908b61cd81e911ae0ebc11a83f90e8a08b42ec856d0db224b439c8045037d1426309821885130e6c5684069851201a201fc03f00d107960f28068879b1424034421f843e0f320c0c21f0301082e10f820a81bb087c06e43c5878a01a204bc09700d102e605c806881c3038403445158c7a01a2086c10d00d1075e0eb80688a27160c0344147828e01a223fc21f08fd023604680688327064c034416b82d601a210cc21900d10bd617a8068800b00140344027804e01a2288c97300d1138646d806889b3) (q (ReplayFast.packedGroup 6 0x216198801481070c5c18e806581ba0052028c00d10710096012883c809b0914026402585b6014443a8a0f002a229c0eb8065004a247a03cc2750ad21302012c025001a247423183c911ea124c20987f480cb003448e88a7066a03bc50584ad0c722d6405e863b00ca0ffc2bb82171225014643a8051060e01e448f82db114e0ca41e5801f038a0a6c16f87fb0792118c22f88f5034e240203cc079093612841a888f480f3020c16d800d123a15642b3856910ea014418388c50faa229c192801f0536181451787790f0a021436486c70d3a06740e481bd023e0ba41738133026a09240a9808f069a01e4369408390ea0144183862d0efe1c1404282df0ff6020c47a8a710365021606980c7134623d2028c00d123a021448f80511226072c2b082df0ff6282404fc3210942034c1194051810a247c51a82df0ff6118c1e488f501a61284190800d123a04bc46287d5007a0144209801f152a2f5c30186050dd21cac3ae820103fe07240de8a19046213dc1e18b67084a05d42cc4085810a027c003863b01ca271a04fc085000e003448e88f50c722d6431d82d301ca09d40e2831d00ca129423a847905b6229c01e81e10a4a007c11182df050a069c0d940859226020c47a80d30396003448e82df05b61fec453845f003a192c480408385be268a03fc275038a0aea02cc19700290146151834f013e266c12d82fb0166276a00ec3cb097604541ab828106f900560068819002a207400e814f00fd005600a801d8792020a00ac7fd00fe007440785b908b61f6400a82e110090076006801d103601fc3a187fd08660144402805905be1f6422f80a3016a0212051c00d0ffa01fc055853b06ba098c1c0811312fa0212028c433001a2064209801d103618443fe807f100e1e6413d847b05ba1c3449b87d908be204425f83af14e6086c26186530b2609944bb80510a6e02ac1ee81650c6d01fe3fe80a3003a206c07e880f0ffa00f440a807f0cda0e6c16f87d908be204421088970f32201c1e483a70eba003440c8413103a0f441e582750b8a0b542c980b5100101fe58a8805003a206c01e881501fa203c1cd87fd001a206416f87d908be0f2440884130842132c1db89530796120c03f889681fb1ff4231865e803b1ff432f801d102a118c407800d103200ec1e4408585aa200200ec083003a117c408401d807a007440e808308960034355401d8106003440c83c908261ff401e81110f32117c40885b9075e124c21088d914ea130c042801d0326120400f88010c0a07a424740158fb21ff40068015164502a62ac81f081470b6c4024085900a0b6c3fe40838fb20b7c3fe407f8c2a0f7c1ea839f101901ee149832902520b62023c38b0baa181402389890ef21c3429a8436808f145c1c585d50bc6181447887b911d223d409e8b770826132c3bc8781142a2e9436487870e3209f424b848702b613f2018c91111f223b40be8912805f0f64218808280470fec1518150803b0c7c0c98a7a801b00341d2807f003a16f40178361001a14fc3f9845b036e1f943ca8023006217fc3ed8437061e046a006c01d00fe1fbc02380310996008c2ff85bd005e0d8403d800d0fbe14fc3f9850309ba11340eb87d90e9225543bc878709910036018801d00fe1fbc01180470fb62a2c2d085a3075e132c0068a690fca1e542ff86230b7a00bc1b081e912a2149c6068349003e1c743ec83f9010a0c8c23e840d082a2b343184085889a0f32023c07f003a028c03f801d0fb6003453487ef004600c42ff8421008e02141d784210fca1e541cd8503045a17643ef8a5b09ce13e416080a90e021cdc24e81cd037d011e0b4801d00fe1f943ca80230b7a00bc1b0803d0fe60e6c0e580fd089a011c08687d90336007a07ec39b0046007403f8795006217fc2de802f06c215bc2be8b2b07e61f6424e848b0e6e1d0439f871d0d8e24f400f8a51044e18ca042c53f0fe501fe16f80fd0b7a00bc1b0811d00fe116c042803100461ff4295883081fb16f4017836100f6008c01880fd0a0613740eb8c46823b01ec01180fd006202142de802f06c20e6c24985ff019e06344fb8b27089a1c1c3828555125e1dfc61e86d103720c1c1c1814706f903f616f80fc810b16f40178361023a02120c6c56f0736033c0e8818d057a17942f08931184106360e8856f0e161c1c363892f0a42308208ec53f023a0b7c41a411d80f605a401185bd005e0d841cd82df019e209c3ce818d089a011c08687fd023a007a0c6c0cf0a060e6c0e8856f130617944c54169804616f40178361060e0c3c0c6801f05e6067c337411b8642007c38e87d8810b0d4403f40478b7a00bc1b0844d06620efa01fc0010ff1008e011803f003a011c16f805c808f0074577403f80f620ec02385bd005e0d840118351036e0e9401f801d001a0174624883d1062007c30580cf09cd011e011801d008e2a5c02e4047803a2fda011c023007f03f400e853f0131008e0188085035206bc0f385bd005e0d8403f845b1062132c3ce882700f617c4281801d075e0b5c4108c49095a007c3fe860b023600fc01184a70816150c3098219018e074411b819d0d7a1b1438686ef008e0eb2011c3af0996046c305879d104e17c428184090622031c0e8829b046e0b14011819d0852109c35e86c50d8e05a4364870d0dde137c27284db008e) (ReplayFast.packedGroup 6 0x29c4473843914ea03541cb84c3098a08843298593067104ae24a8341083904a62318a288247118401240a789661452009c0a70252048c18c801506360c2418b830716ca18e41ea839f002612a456e412982460c2418b8307003e185c09483d50c7104a6053831706120c6400a8123003e0384005800902520e3c1c9839116c104a6091830715b9048e16d841e80ff125416f80d3063a09d40e281110536067435e86c50d861b243c387350e621ad438c834704961974118807f0ab6084a08ec32b0029046e1e48a28821b07ec17e410b821620ba082c1110c0a0a6c57940cf88ba0092032c0c7019e0192080c54f08ce1f9a07ec14d002903262548014816312742b6862a811b0b0c0d2406f8192183a015c5ed0c6d009e00687f680170aac154800b0dae002c15482ab05460b543a8400b81b6023401580b1004e0aa415185ed0caa0fbc00582fb064e2f72031c27108a6228a005c063005617b406d808d0162195c1778123024e022c2d8800b00de053407e843e80c717b401580db011a02c432b83c900c603f622f816c80c717b403e80db011a00ac05883c900c6195c0a2845f027102c61f482ed05e2307a013c463004e02c41ea8366804f0cac03680db011a050c151814d08f22a3c1e484af004e234a06ec97b10e502f60378156816317b40a584ab0015029e58a8024811b0644046409b8636024601d8360811b0a8c5ee4077907220ec033c835007620ba029c3131311012e2fb8202808f1c643ab403983a205c2018c39b056e260c36285e1127a0412016cb15001a00c4451402b804a011c0168b15001a228c015803183420054018891b162a0034451845f011a0f22018c191001a20e419a845f050e093c1bf838311fa095c23f84210522026c1cd88970c5e05240a680b1033100b60158025008e00c4348802d03960f2410b8193003e00e400a80d304221b1c0ce40398d220094023802b0062012c01683c9042e064c00f83cb003a0e6c22f811103220f8c1bf8371067a05ac3138039022e02ec4fc82d510d100b61e4845f0222145c006883108260e6c21084cb12a6120c24a832d002a007c03d8337005a02f41ef839f0815012e1e480250b3600ac2818031008e2c5402586070c16182400f842f00a60bd42418067039607540e180910e8a24dc49687390eb6074c28d89b70b860e8420c85890d7609fc03b88e70e3502460158025162a011c018804b0c16007c3038609085e014c17a848300ce072c2ee845f106217c42cd8a790a060a7403381c303aa132c5b983a10e36239c380870d014e04aa033c59b0a0617c44e7842d0e6e1cfc39d89370f0e1cc43af829d14f2090c4db8a3f08321044267867302a613c2029c59b03a2014a025c59b0a0617c458a804b0f161e3c3c6892d0e721bfc4fe80670842154c37e801505360cdc00f8933085e120c4e782af0875019e22f889b003a21a41d188308097166c59c804b08be1ef2025c59b0be2191426783891672068c2ab8563085e007c14d804b039630f439b873b15e61d7c1368b668097117c4184031879200ac018803b008d00c61e48047005600c4012804700560f2441d8b15114a145c00681030326007c3a188c10fa2044458a83a708260e6c374872b0eba1e2c1e185f30ed22b9402484cb012100c610b883a80571a441e4845f008e009458a800d0206044401587cd121e23f40d0803d075e132c00a85470e1a252c394878d0062246c2ff8493168a16ac0334031801a0a1c19a80bd0cc900ae07e804708be044434883c9001a0094015803111f2104c265804b003e01ec054c01d179101ee14d860b0996188c2198a670616069c00a8191066a02f41c1837f08fe0cf412b8649011609bc04d84830259012e149832d0326155424182750b922b0427640318d220f24012804708be003401e800700d2166c13a81c500621b8c45687bd16ce1d6c3b387650d9224dc3c386c709aa0e2416a89b50096016e00f832906a5012e209829b02b61da415b80d501a6030c334866302b21a0c1e3843d072e15ac02d8688806301a4003830706160c7431d8b5901ca007c00a84a9009601ec399800b027500ae07e804708be1a441e48025005600f405180a9063e00c2054c4930b361b4414a87810f0622b43de87190e622ebc5b380a9178d00c61e4845f014600341878321003e00540c883fb05aa26d2015c3c9004a011c22f8691086623e44888031082600ac06e801f063e0fec5e440fd906a0f24012800d1072117c05a803c81df034c49681250aa623fa06ec1730322257c00a872b12761d22046c00d11fa0a5418f808c816b1b8c41840a38dc623fa023c463008d025e449830305f605bc0804047808e009458a889908be23a4088800d11e223cc2eb8103012e00f447683c90396132c05188c303260074241801f10ce25044b08c0c8147003447888ed162a226445487b901ba0edc00a81810732007c3058272812f00342c8404788c620bc0128b1508c622641e485ff001a23c422f85a70dc600f42658413027a2e9424d80150322120c47688a90f72188c023830713c60c7c04b40478396003401285ff16ee231c0518047003d028e20981cb02221de43bf87810f061e1c39d87190e622ba45dd807908a20e64192826915f2293419e837b02e6064405184f28167003413340a389360052012cb2f0049)))) (q (q (ReplayFast.packedGroup 6 0x22d43e28463032623b444380d30c0a04943018a1917ae28c43958425153613dc276872102ea135a0bcc70116f6010e2618143024e164c021415f82be00ca07bc089122203dc18f883505be1fcc0068463121e2964476816b10061e0438c807882d720d416f816a82d30164079813b06fd03de56b80f702fa05e4006846302d2243a07dc08501f505f6006890f0112244407b817911da05f4443830f052a23e422f816882fb003448780f702f2227c0c9816882f3227c04281770fe60b5c07d886c82ef02140b7c14707060dfc08d844e81ef03dc042805908b205bc4364089811204fe56b889e81ef227c16e816a81db0bdc1be405f893e017c1cb83e1081e1c141f340d788422dec162848d093e0882037c3af0222013c21086bd0d8a24a4319893d03de142c037896f07c20faa054c0f30251022641a80990152299c06b800d08be118c1e488f911da03dc436874301da022409a8329034e0a6c44340ed822607d2044c0f710da118c476845f11f20f2400680a9022202241bf888700f603a2054c8350152026206dc44f0705035e183883505be2f243f9801d01da101a050c0f3025501ce006814707520dfc12b82910142045c06d80d7027e01cc1eb410182a204020b7c2d702d70f243f9416980aa1fca091c1230285058e22c83ed02ad03ee22c814f029a113c07d415786fa0dfc140825c821b087c09740ef89b20b22067c0e90251021e067812a8027118c4798087107600341e4891b002603bc10b803d1221021e23183d3021a20ec4798087007a1b6a043c2970792117c0d388fe80270f4c0a3857f0bda004c0438129070203d41484087810e04a2009c147002503be0ab80ef0027004c22c40ef801a246c086846308be23cc47f849501de1cac4a041578afe0ad20a5c0e9070104365c3831d061a008c446408b82360434045414381d204aa0a0c2c702c504b60e880d314020c744cb411d826a04b431f4101826a18fa07cc2a306520bfa075c32d005d02de24d80af88262362048c08101c204a2046c0eb02ee133422a40638b26130c012402f805e2092024c1450c7500be0178647021500be02485e906c22094048811111221eb434d8bdd0792117c209889b0dc602dc496893b0aa600bc452849300c628bc43b811d02dd00be017889f0092143c2f485250c6e04b40ab4063863e124c3fa404980520124048802f113e2094088836111221eb434d845f113602dc496855300c6054c1694063805e227c057885d0d36117c44d87ad11220d840888825012202dc49685530d620ebc3718421082610cc0248007001a0a3c03181c5011a130c5398a230e260e5c1ce86ed0dfe2ea45ab81fd0a66164c09480e101f221dc1d98139061611a431b85550be90236003812b02b2040407c83cf07b215dc072808d0116106c31b81b5029605042188a93180217ba05bc70f0dd229cc11f8397013502be16a8824809320945ed816b01220d844128403082622942498111086622443d6889b08421b8c1d7804914ea29742618397013624ec3148a2f0bfa05a443b409b875e1d14374859511762122024c307088e020415180e100910246017803d113d01262f780b705fd00be4128361001a22443d681cb015e1f8c0b5809b012222941cd83a70826076c37483c3008a01240bc87410e7e1adc49e8a03005e117c44d8421112e10e40a981430922159403185f510ed05e61cd81cb0a02281428f85550bc618e401880d302a50246048816a82e300343a1409b860e05ac41281cb013622940ed86390c76155424182b3169905be07081f282d702bc1e487e282d3038409541658596115c0954159804a0a840954157819224d2049c247012504be09784b0829304bc19d4015829200520a9c337002905461ff8014829f062400a41418282005209fc13f0029036e06d801481bf037c00a414d832a00520a5c18f0029051e0c88014828b12dc00a4143865e005209dc327002904d619a801481af035c00a40d981b20052096c4b90029009632980248257195c01241298caa0092093c65900490486232802482370d7c012410d86ba0092080c36b004903e61b6802481eb0b3401240f386aa0092074c35b0049021e043802481c30d9401240bd8c360092056c6190049020630e802480db0e1c26940438bee010a019c03301e5013e07480ac808f17c426a402f88460942009c3cb08ed002e0db810a8013046c004812b008e28a422f8463002a05fc0098acf092a03bc395870880130b745718025008e28a408d8121151e002407a800b16e20d9407c8463009e02040178841016e0402027c61d04b60c14093816d16da0f0432d400988c6002c30e832b01c2002408685bb030e076403680db0b0a050c0a6808b024e013c05e84ae8243011c544801f025e04ac08d8a2905ba2b8c009811102522b3c4c487790e1a04b400989890f061cc43bf87050ef2041436484930c0a0a6c209870909da060c473817906ea0b9c172846f02421a5c34983010e3e083c26b834b146104b622f85348257003416d8838808f0dcc34d8129159e0b7457180250c220034088803d05b6117c1e488390f3a20c420983af084204ac00a848904ee04d453a812d09861c1c0238652826b104c16e8ae3004a18440098111090626442aa84c10eb61d9c38686dd14e6086c27589a4825b10841d784130222) (q (ReplayFast.packedGroup 6 0x4c026808b810a022c1bf814f089e0df2045c0850236113c045409192761ce44f340038122003c0128013009a00a408881cb00061e5401385610132126c190818304b218b411987ed0e2a1cc43bf80c108b61cec3f78ae90f122c0407e409981f60dba001c00f03960094009804d0052026424d8321015215840c1862d0d021dfc3ae873b03a6222c28e85db08c6064c3dc888108262c941238002815302640268373014f118c03e4091804a00a4048849b001e004c02683730642029c3ca80270ac218b43c0878308261c64398823109da091c3d584f702aa1ae2053c0a70bad000e2b0893f0182158449f8ae90a3a034400140a7804a00a4007800d007620e2048c013009a02140b787da804b00940488463016d0246009804d1416118c0f28a0b07960b7c053402580260134014800f0122009447980a9016f2d1c3fc40a981a6064c00f883b039601ae0ce86c5127a280a012c0250026013404880b7002601341e58a0b015201ac04440a98052004c02683cb14160034071839f07aa02a431d40b7816e2b641e58a0b00d703a422c814300d603b205bc3cb016d02a6054812e816f282c00680e307aa038431d80a988e60562012c04d002600740488029001e009404e800d0396282c1b980d3092a06841e88b4c804b004c02683cb1416038c0b880e10c7611cc012812b01ea046c08a80da8123004c0268091015205ac0bb8aa68153282c009804d010a18e431d80c901f60b5405c4099802605dc0264091802620ec505815280ef0204054402b81d2042a009c029001e01dc009831d005602440cd856504ea0b7c3fc849b08261eaa048c00f03a201341b9802908c601f42b28091092a034c5a64091816e23ca015c0770332282c026800d002601dc0b88029001e118c22f810d0652007c14d82d5025a219c07480cf02860b4411c82c9076604e410f802a80fb003404c4013809a067c007802900ee02fc009830b0336159413a807d15dd004e05f8077001e05c4026802908c6059c00f84070122159413a801300fb18142098a14802709d42b288f31836104c16a875f0b8a21cc2c980e90026033c093807d0bda02f44fa83b2817f01dc02680291416003409a863b0312033c0128129023604e422f808985be0dba03bc00f03a200a40ca80bf063a014441d80770aca126c23887db0f0a05ec06386c70d3a24fc16b82b70266007c410829702320222001c507000502fe0ca800f03a20134014879d00a220ec2b28167003e1d8c3b5877f0f061cec39880770fb602fc08480cb0a3a104c0d882790de901de006802908c601da0cac00f03a205c402680291416003441c8565034a06543ed8967105e116c16b882101d2033c0a182d112b106560d2804d001a282c09a87db031206520d2c04d001a282c0d2801f01e60ca41d480a906fe11fc1c641a5834a00a4007829b08c606a6096882e834b01340068a0b0052051c09a837f0c76062422f811b027200920d1c1ef0e8e1652045c37d07060534045419f82ce007a0cdc00d0d1d066616a82df0355065e09d81f2832b033c6234167810203cc09d80a902560dfc1be81670719024600684630016246c249839b0ade0c7c0484191817a0eca085c13506fd038e5058638812318b434c877f0bb6285a026c091104a00a40078051009a038c085404d812220940268029001e0644085cb95021503861cf80e0814f029c31c8b5b01c10646505815303be01420a9c1530c721edc31d410d96b218e4086863a831f054c31c863b01921012090c00d123501364d880910fb6118c02640fd95321b7a043c00d10e1013601480910073003403b4029805200e4505804d0286048406780fd010e0f240c6800d0d0906361648c27059d03f601480e9009b00e41e48c4700b900560a880fd009a00520c4c63916b2152c1dc418185262d641dc417d96b20ab2056c0ad0a75055e15282ca80730d4401c883b013f0f2402bc2df012900e60ab8057001e027c16f8039105d027e02b8157001e15bc0e8809f03b9055e02b8029001e05f441d88f30396034c4bd887301d20e940ab88ff078a0674362893d13f105f60068029001e0c840c08189105e20843cd84a101a603a41d2815710620c9400f8605127e05f46188a7e83130b7c006837303ba061e0c181a1004d060e0e58561013d06060068029001e0b54417879b02fa2ae2050c081014105f606984a1001a20e40c9801f0c0a05a64b6877f0e0a1cec1bb4099834223c202bc35100ad01ae07a812880af01ac0078057013220ec0c6882e81330b7c02bc06b00ea02c40ee8057013102c61e4809480eb0f2401340578052003c0b4801f0c0a0a6c13a856f063e0744088839b0a021cdc3a0873f0e76041436386b7127a1dfc02b80b10c56035421a848b0bea0a2c03a822682d703ec439406b805201ac0b5817c82ff03ec623417d81f631120b5c2b9188e01ae014806b02ee041e07d87de80d701ac0bb802881ef074408340ef894a102a070c3d5081502661e487da81230b6c01740898102024407080ef0609003e006890f01ee0224488816b01321d243c187310f021c643bf87050ef21e1c2ff883509360c8408888b50f8a0b7c3f9846311da034c0078441048216ac118839703fe291c5b3413f82e606c204cc835013205ac006890f106a022448880f70936104c46c813f0642) (ReplayFast.packedGroup 6 0x49c056814280d70b3c15283c080d3008c1d78771021d019e011870d01e207b40f582bf00d9018606880608057051c015405d804603a402e4061839e067202ec081032d012626180a0807715a418f8b24802b062c00a401d800e04d431d863901920072019c0230b3617fc088885f007621a424985bf0996108459c870512961d1c3c8843b1386011c3988b1f006500f62318051067e20c441785bf08421c141598a20807305b412f82fa8063311c2004017800e005c030402f800e054409a863a805b001c09a802500cd00a60828878801300a40284001805e0024000401980d20002001c003003100960728000800f001c0004023807a000200ec5af0001006e2bb8000802f161c0004013817a048a007c56906462722001c5170003000c00088a908c601cc3f24003801a1d0c03580010036000c01880130072005c00788f3003a2b7a007c0130002006c088800f0072005c0e5800b000600343dc806b006201742ff849b06421d2416f813d04b2231c51687790fda08cc2f085050a0e008c06880c1003e00b437a842b023e1a3200dc06b00e2118c012800308c6003c03881cb00ba000401c8073004e006c2b0849b01221cac4a0804880e70b7c038c0030062118c02880130fb601cc41d83cb00e22d6c284840a80e7017401c800f06422de2035c001007201ac04e801680e3000c0188013073e12cc1ef406b8006000401c806b00760154043406b85aa0b5c23187da80bb000c018806b00ba00e4001805500a101ae16f805d80ba004c07d405d80ba1f6c01c8463002d017600082d50075012622d87ee8077219c23187de803723cc23187f8800300ec0018b15002600bc00680011236006c0538822803714240c78615080a04745824001807210cc01d801b05be000c58a802f00260174024801d0001012602e80130092034c0078039086600ec00d81cb00062c5401787f9000a01ac00f4005800a008a02ec00f007210cc01d801b03960124069805d003e0674361892f15d2000c08886bd0f0e1da4391830d0d92056c3628731127a1cd4305849508d6216c118863105aa1e9202ec00308662c540178013007200ec00d819306dd01260018b15005e004c07d8039086600ec00d82df007210cc01d801b001e004c0e5811100062c54017804900ba0b8c0388385071603141584071886600e401d801b05aa000c0098433162a00bc024805d010a00e401d801b001e1f7c3d2814708be0dfc434833d074e08a2033c63b019205f202ec509010a007c49981930a19013606483b4809300e4219803b176a006a01dc04905be003c024800d0072000c58a8187009a00ec013404d80062c540178049028e0b540268003162a00bc009800d00720fec00f830f052a0ccc007803b0071013600780390076021a024c433002e00e601c8351105e0d44106803980062c540178013079200e404a82df1076311c1e5816280730f240098003162a00bc00785ff007201442b0804901a612840b4404981f62b6201cc3c90026000c58a802f001a003c16a82df030e041a016c56d005900c658a802e802f000c00b886100a1006e00b8003162a00bc009800f00a220ec41787db0e0614240a9861501c204742054017802e188c01c4017802604440018b15005e003c028879d107620bc1cd8193003a117c00f8723104220c430583430842132c606807515fa1e2c242892d0df6089c4fc401588fe0e02009c003162a00bc0188013002e003c00a85ff04ea071c2b284dd063e0b541c589c9166e1b2c1a8877f0d5e1cec1f984bd07761ee443382050036078c1f84031802e000c00a85ff00260c7c2098b36804b0b7c0004015802a027c0094015802a000c00b802508c600c402a87f88063005c00180550355009600b801304ea003c0018111002a071c58a85650826085c13087b911e6219c3ad87670eba1d7c3b280830e1a1e1c35b87390e620134112851d00aa176c2f0800108be169c2658941135219fc5a280710262057434f401585aa004e001800f002e004c2ff801506a201cc41740158006005c00a801300ce005a009c01306a2000c00b8013002b118c4304013802620ec00b800f002a0e941e4805d105e03dc5aa40139076005c0078013105e12f44bf8a028027000c58a802f002e004c0078565026a104c4178821097a1cec3af85c904d20092009c01305ae02c200ac003162a00bc00b85bd00b2054409a8101065a18ec30980150771004e14c800f035220ec009879d0061004e0018b15005e04ec15c80170b7a185c14980eb0302153400988608063209c2038003003e0d0c30580170532003c0e88111009201ec47984bd0e6e00c43648787018603540ad8b3505ce26e4330407b80062c540178017003e04442de882f0fb6117c03d8830802b248400a4075935225844a0407383a20c7c540404d9252250a024c01700aa000a00ac3f7002900b6251839906f218aa012c37d070605342bf4017802e00940284017802e000c58a843300a201f40cd401780a2005c012c00b08c6066a00bc01700a2009416f807480530b54043402580060fd4007401780062c541b08121026a02cc0438025001a002c231804908b605142f586130c7e0ee43a187bb026e037c06c8016804b01440cd8003005a003a009c45f012e01ca001c003004a00a4007801305be0c845bc80508027))) (q (ReplayFast.packedGroup 6 0x3601180050006002c1a8882f074a20c41d783c90fb600245e780e9022212840bc8b748017000c1e4803080070024002800b001e03a4001800d0bda001c4d58a83059605240a0400d8046001400780e9003a003400180150022050c06783b307b202ac29d82630702044c167400380460dcc004801d014e118c0018011001600640c988f311fe007c2a983af05360c3438381a70dda08044f2401d8006003c005802e8007008c0088005001e03a400580090222014441d879d104e20c4003801908260ebc0a180cf098605b42c985f901f2137c417801f0d8e118c3ed817b018e013c030819d038219a4370801d0dce1ca4001849909dd0076011870d126e2e5a008c00f0016117c0088007016d0046011800501d2050c067816508ae01aa007c0230012001400e800f0022118c010831d038a0b544348867075e069c2fc80490e450086007800b00322ed2008c089001f008c00e800b00120014088883b1062208400383af188e1f6c231882f0aa617e4380806300d1002e0118009000a00341b9849b002203a400580a7001e104c0578193003e0c543c1873109ee13b40b984c300da0e02007c0230016118c008800f00120c840028831105e0ebc06985f9154a130c2fe81428017008c002801101d2003c00483210936020401082df0fde104c057800b003e0c543028779008611f2010c0090102003c190849b0fb605ec5d587090ad21cac005893b062a007a008c00f0012126c1b9803108c6029c00880af0326007c18a877f0e0a0b54434855310cd00460118321093604443ce8831104220bc20983af0532034c09281a71462154c52e872b0042180438083970462019a005c3250015003e01180090642126c002844b08be116c5e78081001e00443ca87ed08260494301872b0eba08c44af84ed0eea05d40d6401180120c8422f845b179e020416f800f8fb620bc59681250e55002600483c90062008c00483c9004a01640078005001a03a40a5847f031a095400881f701fe055a012c3a50013008c0078005001200340138029038a104c012810308c6117c0a38167003e101c14d802d057203a401580150fa2230447988ff00660adc05d80730dce2ea402081fd022e039c4d68593019e064409340338046108408886bd0d8a1afc3868073127a29cc1f0809a805b00140b38027005200b45da4025804e00a4012802f85be00fa012c027005e1fe40038135005a0cb40128b59009900be01382df005320ec00381350c7600945ac80c90815009e00780050012009c017805d003e07e43c087190066118c0a38028806700240078005005e017400f81f90f021c6403c80230012003c002802f00ba007c0fc87830e621e0438c877f0dd6044414d86050ef22bcc0748027063e15a43ed879d1062104c26083af04d2023456681a3070204fc049402f804e003c00280090062118c0a38167003e07e43c08719005301e40118831105e104c249804a804f003c004800508be007402e845b003e07e43c0871900f2008c2b481f90f021c6412987830e621dfc38286050fb620bc2098493158a2e942a8895f019a239c0e0815510f5007622f8030801f0014045400b8046001400680f300ee00e40504009801a014400483c90d1d00260068051003a22f4002800f038a0c7c00482b900ba007c14d82df004e118c22f800b11fa124c5ff805300e61de2007c00d000a05dc07d84b4800b008c1b9802f08c60f24002802908be00cc053800f016a00ec00386e311d222b43de807f00b500ce011802f08be00141e48033016a01c401d8007026a00d2019c02f08be00141e48463001a002c00e821511f900a6011802f079200341b98029014e117c4da82d50169003e011800f0ad201d2014c023005e0f24019801d0052001c09a845f006b1b8c31d802516b20324399402988be00ea00ec01d02410016011802f079204441b98019006a117c002801f0536182c01d830f006e28ec053849b0ef21e043c1859b0d921e1c01487190e62056c1c48b39049608c43de857900f62ebc2ac83c68077008c0518120806f03ec01ac01901ba00ce01783c90066117c01e4033801200bc1e4810305aa117c019402f808a0204023802f012a01c43ed402f8046011c040804502220dcc01a8b47005e019418e82df06a20e94417879d104e00dc418801f075e108414d860b00de013c0d182b700c2070406b866309a214a42b5805e806f005c194832d004a03ba01ac023008e02042cd804502220dcc31185ff063e15a411e803b150e1de420b826904d624dc3c38aeb15520cf40b082d704160b8c3438037006a14ca023c045008e01545e7807d012a1fb42ff8321154a0e943f7407d80322d1c022804700aa2f3c2ff832105be20bc55283a51061015607d817f0801011e1a880458102104c022804700aa02943fc40478046166c2ff803a808b008c04084130b3601f40888373003201543f287950ff21fb42ff807b092608744b185590fb6133c2638af90b1214a45b386a10eb61d743b2892d12761cc4473874912be011c54d8185008a0e7406a808f0ccd015602a808080fb008c22d807d01030034411407d8dc601543f7407b804617fc271856700eb1e0438c8bae808f008c2cd89370f0e011c1c4871a80e7008c1d781110e1a06ec52d815f14e501a649b806880e3008c18f84f480db) (q (ReplayFast.packedGroup 1 0x2f3c0748111001a0ebc00787ed094205e4538400f85be001a006c00700060f243454007800a002c0018013001a20ec00380170286102c1fe801b0c6d) (ReplayFast.packedGroup 0 0x400183c9000e015c01180050016002400183c906a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478545 : (runProg 6 (evenMask 217) (s2478545,get4 s2478545 0) p2478545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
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
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h26 h28 h36 h58 h64 h84 h90 h122 h123 h124 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u116 := (R (R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have good : Claims4 f s2478545 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3963,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u28 Z984 28),(R u37 (R u7 Z1974 7) 37),(R u57 Z3110 57)⟩,⟨⟨(R u71 Z327 71),Z4056,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1210,Z2325,Z3382⟩,⟨⟨Z545,Z4146,Z545,Z545⟩,Z1497,Z2488,Z3707⟩,⟨Z776,(R (R Z1657 u92 92) u128 128),Z2793,Z3877⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3982 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1077,(R u57 Z2067 57),(R u121 Z3150 121)⟩,⟨⟨(R u71 Z366 71),Z4074,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u57 Z1254 57),Z2348,Z3470⟩,⟨(R Z621 u5 5),(R u26 Z1519 26),(R Z2566 u58 58),Z3753⟩,⟨Z806,Z1729,Z2817,Z3901⟩⟩,⟨⟨⟨Z141,Z4001,Z141,Z141⟩,Z1128,(R (R Z2143 u44 44) u58 58),Z3211⟩,⟨⟨(R u26 Z446 26),Z4099,(R u26 Z446 26),(R u26 Z446 26)⟩,Z1355,Z2381,Z3566⟩,⟨Z698,Z1562,(R u116 (R (R Z2696 u84 84) u100 100) 116),Z3783⟩,⟨(R u26 Z869 26),(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R Z2880 u52 52) u64 64),Z3925⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4037,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u71 Z1172 71),(R u124 (R u108 Z2261 108) 124),Z3321⟩,⟨⟨(R Z489 u90 90),Z4128,(R Z489 u90 90),(R Z489 u90 90)⟩,(R u28 Z1411 28),Z2427,Z3641⟩,⟨(R u7 Z725 7),Z1590,Z2764,Z3829⟩,⟨(R (R Z916 u84 84) u90 90),(R u37 Z1910 37),(R u57 Z2926 57),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3967,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1025,(R u101 (R u71 Z2000 71) 101),(R u57 Z3117 57)⟩,⟨⟨(R u71 Z332 71),Z4060,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1223,Z2333,Z3388⟩,⟨⟨(R u28 Z558 28),Z4151,(R u28 Z558 28),(R u28 Z558 28)⟩,(R u26 Z1501 26),(R u57 Z2499 57),Z3713⟩,⟨Z787,(R u37 (R u1 Z1677 1) 37),Z2797,Z3881⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3986 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1105,(R u57 Z2080 57),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u1 Z389 1),Z4085,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u121 Z1279 121),Z2365,Z3486⟩,⟨Z644,Z1530,(R Z2592 u122 122),Z3758⟩,⟨(R u65 Z840 65),(R Z1759 u100 100),Z2834,Z3907⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4007,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u7 Z1143 7),(R Z2168 u122 122),(R Z3234 u64 64)⟩,⟨⟨Z453,Z4114,Z453,Z453⟩,(R (R Z1389 u92 92) u123 123),Z2386,Z3589⟩,⟨Z702,Z1572,Z2722,Z3789⟩,⟨(R u26 Z878 26),(R u101 Z1889 101),(R (R Z2885 u52 52) u64 64),Z3929⟩⟩,⟨⟨⟨Z288,Z4042,Z288,Z288⟩,Z1182,Z2276,Z3327⟩,⟨⟨Z497,Z4132,Z497,Z497⟩,Z1472,Z2437,Z3653⟩,⟨(R u71 Z742 71),Z1595,Z2768,Z3833⟩,⟨Z926,(R u101 Z1933 101),(R u121 Z2939 121),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3972,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1051,Z2025,(R u121 Z3132 121)⟩,⟨⟨(R u7 Z338 7),Z4065,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1231 u84 84),Z2340,Z3439⟩,⟨⟨(R u108 Z576 108),Z4156,(R u108 Z576 108),(R u108 Z576 108)⟩,Z1508,(R u121 Z2525 121),Z3719⟩,⟨Z796,(R u101 (R u65 Z1703 65) 101),Z2804,Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3991 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1111,Z2112,Z3193⟩,⟨⟨(R u65 Z418 65),Z4089,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u28 (R u26 Z1299 26) 28),Z2371,Z3528⟩,⟨Z670,Z1540,(R Z2618 u52 52),Z3762⟩,⟨(R u65 Z851 65),Z1791,Z2847,Z3913⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4011,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,(R u7 Z1149 7),(R Z2193 u44 44),Z3251⟩,⟨⟨(R u26 Z457 26),Z4118,(R u26 Z457 26),(R u26 Z457 26)⟩,(R Z1393 u123 123),Z2394,Z3610⟩,⟨(R u7 Z710 7),Z1581,(R u101 Z2742 101),Z3805⟩,⟨(R u26 Z882 26),(R u101 Z1895 101),(R Z2909 u128 128),Z3935⟩⟩,⟨⟨⟨Z293,Z4046,Z293,Z293⟩,Z1193,Z2299,Z3335⟩,⟨⟨Z509,Z4136,Z509,Z509⟩,Z1485,(R (R Z2458 u44 44) u64 64),Z3661⟩,⟨(R u71 Z749 71),Z1605,Z2772,Z3854⟩,⟨Z956,(R u101 Z1938 101),(R u57 Z3010 57),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3976,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1072 u69 69),Z2031,(R u121 Z3142 121)⟩,⟨⟨(R u71 Z362 71),Z4070,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u57 (R u26 Z1239 26) 57),Z2344,Z3449⟩,⟨⟨Z599,Z4161,Z599,Z599⟩,(R u26 Z1512 26),Z2548,Z3733⟩,⟨Z801,(R u36 Z1724 36),Z2810,Z3897⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3995 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1124,(R (R Z2138 u44 44) u58 58),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z436,Z4093,Z436,Z436⟩,Z1341,Z2375,Z3545⟩,⟨Z679,(R Z1547 u90 90),(R Z2646 u123 123),Z3776⟩,⟨Z864,(R u36 Z1822 36),Z2856,Z3921⟩⟩,⟨⟨⟨Z261,Z4016,Z261,Z261⟩,(R u71 Z1165 71),(R Z2222 u123 123),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z473,Z4122,Z473,Z473⟩,(R u28 Z1402 28),Z2408,Z3614⟩,⟨(R u7 Z719 7),Z1585,Z2755,Z3824⟩,⟨Z909,(R u101 Z1901 101),(R u57 Z2922 57),Z3939⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4051,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1198,(R u101 Z2311 101),Z3339⟩,⟨⟨Z529,Z4141,Z529,Z529⟩,Z1493,(R u108 Z2462 108),Z3670⟩,⟨Z768,(R Z1630 u64 64),Z2786,Z3873⟩,⟨(R Z968 u84 84),Z1957,(R u57 Z3014 57),Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3964,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u28 Z987 28),(R u101 (R u71 Z1988 71) 101),(R u57 Z3111 57)⟩,⟨⟨(R u71 Z328 71),Z4057,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1212,Z2329,Z3384⟩,⟨⟨Z546,Z4147,Z546,Z546⟩,Z1498,(R u57 Z2490 57),Z3708⟩,⟨Z778,(R (R Z1658 u92 92) u128 128),Z2794,Z3878⟩⟩,⟨⟨⟨Z61,(R Z3983 u84 84),Z61,Z61⟩,Z1098,(R u57 Z2070 57),Z3158⟩,⟨⟨(R u71 Z367 71),Z4075,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u121 Z1274 121),Z2349,Z3472⟩,⟨Z628,Z1520,(R (R Z2567 u52 52) u58 58),Z3754⟩,⟨Z809,Z1732,Z2824,Z3902⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4002,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u7 Z1135 7),(R u108 Z2144 108),Z3231⟩,⟨⟨(R u26 Z450 26),Z4100,(R u26 Z450 26),(R u26 Z450 26)⟩,Z1378,Z2382,Z3568⟩,⟨Z699,Z1566,Z2700,Z3784⟩,⟨(R u26 Z873 26),(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R Z2881 u52 52) u64 64),Z3926⟩⟩,⟨⟨⟨Z284,Z4039,Z284,Z284⟩,(R u71 Z1174 71),(R u124 (R u108 Z2265 108) 124),Z3322⟩,⟨⟨(R Z490 u90 90),Z4129,(R Z490 u90 90),(R Z490 u90 90)⟩,Z1447,Z2430,Z3645⟩,⟨(R u71 Z736 71),Z1591,Z2765,Z3830⟩,⟨Z917,(R u37 Z1912 37),(R u57 Z2927 57),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3969,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1028,Z2011,(R u57 Z3118 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4061,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1224,Z2335,Z3390⟩,⟨⟨(R u28 Z560 28),Z4152,(R u28 Z560 28),(R u28 Z560 28)⟩,(R u26 Z1505 26),(R u57 Z2503 57),Z3715⟩,⟨Z790,(R u37 (R u1 Z1678 1) 37),Z2798,Z3882⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3988 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1106,Z2086,(R Z3183 u58 58)⟩,⟨⟨(R u1 Z398 1),Z4086,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u121 Z1280 121),Z2367,Z3500⟩,⟨(R Z647 u69 69),Z1534,Z2594,Z3759⟩,⟨(R u65 Z843 65),(R Z1760 u100 100),Z2837,Z3908⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4008,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u7 Z1145 7),Z2170,(R Z3235 u64 64)⟩,⟨⟨(R u26 Z454 26),Z4115,(R u26 Z454 26),(R u26 Z454 26)⟩,(R (R Z1390 u92 92) u123 123),Z2388,Z3594⟩,⟨Z703,Z1574,(R u101 Z2729 101),Z3791⟩,⟨(R u26 Z879 26),(R u101 Z1890 101),(R u116 Z2886 116),Z3930⟩⟩,⟨⟨⟨Z289,Z4043,Z289,Z289⟩,Z1186,(R u37 Z2278 37),Z3328⟩,⟨⟨Z500,Z4133,Z500,Z500⟩,Z1473,Z2439,Z3654⟩,⟨(R u71 Z745 71),Z1597,Z2769,Z3835⟩,⟨Z932,(R u101 Z1934 101),(R u121 Z2940 121),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3973,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1054,(R u36 Z2028 36),(R u121 Z3136 121)⟩,⟨⟨(R u7 Z340 7),Z4066,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1233 u84 84),Z2341,Z3443⟩,⟨⟨(R u108 Z579 108),Z4157,(R u108 Z579 108),(R u108 Z579 108)⟩,Z1509,(R u121 Z2529 121),Z3721⟩,⟨Z797,(R u101 (R u65 Z1704 65) 101),Z2806,Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3992 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1115,Z2117,Z3194⟩,⟨⟨(R u65 Z424 65),Z4090,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u28 (R u26 Z1300 26) 28),Z2372,Z3530⟩,⟨Z675,Z1541,(R Z2619 u52 52),Z3763⟩,⟨(R u65 Z853 65),(R Z1813 u100 100),Z2850,Z3914⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z4012,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,(R u71 Z1158 71),(R Z2194 u44 44),(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R u26 Z459 26),Z4119,(R u26 Z459 26),(R u26 Z459 26)⟩,(R u28 (R u26 Z1395 26) 28),Z2395,Z3611⟩,⟨(R u7 Z713 7),Z1582,Z2748,Z3809⟩,⟨Z883,(R u101 Z1896 101),(R u57 Z2919 57),Z3936⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4048,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1194,(R u101 Z2304 101),Z3336⟩,⟨⟨Z514,Z4138,Z514,Z514⟩,Z1487,(R Z2459 u64 64),Z3663⟩,⟨Z758,Z1606,Z2781,Z3861⟩,⟨Z958,(R u101 Z1939 101),(R u57 Z3011 57),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3978,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1073 u69 69),(R Z2058 u100 100),(R u121 Z3143 121)⟩,⟨⟨(R u71 Z363 71),Z4071,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u57 (R u26 Z1242 26) 57),Z2345,Z3456⟩,⟨⟨Z602,Z4163,Z602,Z602⟩,(R u26 Z1513 26),(R (R Z2562 u52 52) u58 58),Z3737⟩,⟨Z802,(R u36 Z1726 36),Z2811,Z3898⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3997 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1125,(R (R Z2140 u44 44) u58 58),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z440,Z4094,Z440,Z440⟩,(R u28 Z1344 28),Z2376,Z3546⟩,⟨Z680,(R Z1551 u90 90),(R u124 (R u116 Z2675 116) 124),Z3778⟩,⟨Z865,(R u36 Z1831 36),Z2857,Z3922⟩⟩,⟨⟨⟨Z263,Z4034,Z263,Z263⟩,(R u71 Z1167 71),(R u124 (R u108 Z2252 108) 124),(R Z3263 u123 123)⟩,⟨⟨Z477,Z4123,Z477,Z477⟩,(R u28 (R u26 Z1405 26) 28),Z2411,Z3618⟩,⟨(R u7 Z720 7),Z1586,Z2757,Z3826⟩,⟨(R (R Z911 u84 84) u90 90),(R u101 (R Z1904 u69 69) 101),(R u57 Z2923 57),(R Z3940 u84 84)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4052,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1200,(R u101 Z2313 101),Z3341⟩,⟨⟨Z535,Z4142,Z535,Z535⟩,Z1494,(R u108 Z2468 108),Z3674⟩,⟨Z771,(R Z1653 u92 92),Z2788,Z3874⟩,⟨Z973,(R u37 (R u7 Z1962 7) 37),(R u57 Z3015 57),Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3965,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z993 u52 52),(R u101 (R u71 Z1997 71) 101),(R u57 Z3112 57)⟩,⟨⟨(R u71 Z330 71),Z4058,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1217,Z2330,Z3385⟩,⟨⟨(R u28 Z552 28),Z4148,(R u28 Z552 28),(R u28 Z552 28)⟩,Z1499,(R u57 Z2493 57),Z3710⟩,⟨Z779,(R u37 (R u1 Z1666 1) 37),Z2795,Z3879⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3984 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1102,(R u57 Z2074 57),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u71 Z368 71),Z4077,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u121 Z1276 121),Z2358,Z3477⟩,⟨Z631,Z1528,(R u116 Z2568 116),Z3756⟩,⟨Z811,Z1737,Z2830,Z3905⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4003,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u7 Z1137 7),(R u108 Z2154 108),(R Z3232 u64 64)⟩,⟨⟨Z451,Z4101,Z451,Z451⟩,Z1379,Z2383,Z3569⟩,⟨Z700,Z1568,(R u37 Z2710 37),Z3786⟩,⟨(R u26 Z875 26),(R u37 Z1885 37),(R Z2882 u52 52),Z3927⟩⟩,⟨⟨⟨Z285,Z4040,Z285,Z285⟩,(R u71 Z1175 71),(R u124 (R u108 Z2268 108) 124),Z3324⟩,⟨⟨(R Z492 u90 90),Z4130,(R Z492 u90 90),(R Z492 u90 90)⟩,Z1469,Z2432,Z3651⟩,⟨(R u71 Z739 71),Z1592,Z2766,Z3831⟩,⟨Z921,(R u37 Z1913 37),(R u57 Z2928 57),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3970,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1032,(R u36 Z2022 36),(R u57 Z3123 57)⟩,⟨⟨Z334,Z4063,Z334,Z334⟩,Z1228,Z2336,Z3410⟩,⟨⟨(R u28 Z563 28),Z4153,(R u28 Z563 28),(R u28 Z563 28)⟩,(R u26 Z1506 26),(R u121 Z2516 121),Z3716⟩,⟨Z794,(R u101 (R u65 Z1692 65) 101),Z2799,Z3883⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3989 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1107,(R u121 Z2093 121),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z410,Z4087,Z410,Z410⟩,(R Z1282 u90 90),Z2369,Z3505⟩,⟨(R Z651 u69 69),Z1535,(R Z2615 u52 52),Z3760⟩,⟨(R u65 Z847 65),(R Z1761 u100 100),Z2841,Z3909⟩⟩,⟨⟨⟨Z162,Z4009,Z162,Z162⟩,(R u7 Z1146 7),Z2187,(R Z3236 u64 64)⟩,⟨⟨Z455,Z4116,Z455,Z455⟩,(R (R Z1391 u92 92) u123 123),Z2389,Z3596⟩,⟨Z704,Z1578,(R u101 Z2736 101),Z3792⟩,⟨Z880,(R u101 Z1891 101),(R u116 Z2892 116),Z3931⟩⟩,⟨⟨⟨Z290,Z4044,Z290,Z290⟩,Z1189,(R u37 Z2285 37),Z3331⟩,⟨⟨Z503,Z4134,Z503,Z503⟩,Z1474,(R (R Z2456 u44 44) u64 64),Z3656⟩,⟨(R u71 Z746 71),Z1598,Z2770,Z3837⟩,⟨Z935,(R u101 Z1936 101),(R u121 Z2941 121),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3974,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1058,(R u36 Z2029 36),(R u121 Z3137 121)⟩,⟨⟨(R u7 Z341 7),Z4068,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1234 u84 84),Z2342,Z3445⟩,⟨⟨(R u108 Z581 108),Z4158,(R u108 Z581 108),(R u108 Z581 108)⟩,Z1510,(R u121 Z2532 121),Z3722⟩,⟨Z798,Z1712,Z2807,Z3895⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3993 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1121,Z2124,Z3204⟩,⟨⟨(R u65 Z427 65),Z4091,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u28 (R u26 Z1302 26) 28),Z2373,Z3531⟩,⟨Z677,Z1542,(R u116 Z2624 116),Z3764⟩,⟨(R u65 Z854 65),(R Z1814 u100 100),Z2853,Z3919⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z4013,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,(R u71 Z1161 71),(R Z2195 u44 44),(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u26 Z460 26),Z4120,(R u26 Z460 26),(R u26 Z460 26)⟩,(R u28 (R u26 Z1396 26) 28),Z2401,Z3612⟩,⟨(R u7 Z714 7),Z1583,Z2753,Z3820⟩,⟨(R u26 Z884 26),(R u101 Z1898 101),(R u57 Z2920 57),Z3937⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4049,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1195,(R u101 Z2307 101),Z3337⟩,⟨⟨Z522,Z4139,Z522,Z522⟩,Z1489,(R (R Z2460 u44 44) u64 64),Z3665⟩,⟨Z762,(R u28 Z1612 28),Z2783,Z3866⟩,⟨Z961,(R u101 Z1940 101),(R u57 Z3012 57),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3979,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1075 u69 69),(R Z2059 u100 100),(R u121 Z3144 121)⟩,⟨⟨(R u71 Z364 71),Z4072,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u57 Z1248 57),Z2346,Z3458⟩,⟨⟨Z605,Z4164,Z605,Z605⟩,(R u26 Z1517 26),(R (R Z2563 u52 52) u58 58),Z3739⟩,⟨Z803,(R u36 Z1727 36),Z2813,(R Z3899 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3998 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1126,(R (R Z2141 u44 44) u58 58),(R Z3209 u122 122)⟩,⟨⟨Z441,Z4095,Z441,Z441⟩,(R u28 Z1346 28),Z2377,Z3563⟩,⟨Z682,Z1553,(R u124 (R u116 Z2678 116) 124),Z3780⟩,⟨(R u26 Z866 26),(R (R (R u36 Z1839 36) u44 44) u52 52),Z2859,Z3923⟩⟩,⟨⟨⟨Z264,Z4035,Z264,Z264⟩,(R u71 Z1169 71),(R u124 (R u108 Z2255 108) 124),Z3318⟩,⟨⟨Z479,Z4124,Z479,Z479⟩,(R u28 (R u26 Z1406 26) 28),Z2414,Z3619⟩,⟨(R u7 Z722 7),Z1588,Z2758,Z3827⟩,⟨(R (R Z912 u84 84) u90 90),Z1905,(R u57 Z2924 57),Z3941⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4054,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1201,(R u101 Z2317 101),Z3357⟩,⟨⟨Z538,Z4143,Z538,Z538⟩,Z1495,Z2470,Z3677⟩,⟨Z773,(R (R Z1654 u92 92) u128 128),Z2790,Z3875⟩,⟨(R u28 Z978 28),(R u37 (R u7 Z1971 7) 37),Z3105,(R Z3960 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3966,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1023,(R u101 (R u71 Z1999 71) 101),(R u57 Z3116 57)⟩,⟨⟨(R u71 Z331 71),Z4059,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1222,Z2332,Z3386⟩,⟨⟨(R u28 Z554 28),Z4149,(R u28 Z554 28),(R u28 Z554 28)⟩,Z1500,(R u57 Z2497 57),Z3712⟩,⟨Z785,(R u37 (R u1 Z1672 1) 37),Z2796,Z3880⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3985 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1103,(R u57 Z2076 57),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z386,Z4078,Z386,Z386⟩,(R u121 Z1277 121),Z2361,Z3483⟩,⟨Z635,Z1529,(R u116 Z2580 116),Z3757⟩,⟨Z833,Z1757,Z2832,Z3906⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4004,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u7 Z1139 7),(R u108 Z2156 108),(R Z3233 u64 64)⟩,⟨⟨(R u26 Z452 26),Z4102,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1384,Z2385,Z3570⟩,⟨Z701,Z1569,(R u37 Z2719 37),Z3787⟩,⟨Z877,(R u37 (R Z1888 u5 5) 37),(R (R Z2884 u52 52) u64 64),Z3928⟩⟩,⟨⟨⟨Z287,Z4041,Z287,Z287⟩,Z1177,(R u108 (R Z2271 u100 100) 108),Z3325⟩,⟨⟨Z493,Z4131,Z493,Z493⟩,Z1470,Z2435,Z3652⟩,⟨(R u71 Z740 71),Z1594,Z2767,Z3832⟩,⟨Z924,Z1931,(R (R u57 Z2929 57) u58 58),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3971,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1034,(R u36 Z2023 36),(R u57 Z3124 57)⟩,⟨⟨(R u7 Z336 7),Z4064,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1230 u84 84),Z2339,Z3424⟩,⟨⟨(R Z568 u44 44),Z4154,(R Z568 u44 44),(R Z568 u44 44)⟩,(R u26 Z1507 26),(R u121 Z2519 121),Z3718⟩,⟨Z795,(R u101 (R u65 Z1698 65) 101),Z2802,Z3884⟩⟩,⟨⟨⟨Z87,(R Z3990 u84 84),Z87,Z87⟩,Z1109,(R u121 Z2106 121),Z3192⟩,⟨⟨(R u65 Z415 65),Z4088,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u26 Z1296 26),Z2370,Z3509⟩,⟨Z652,Z1536,(R Z2616 u52 52),Z3761⟩,⟨(R u65 Z849 65),(R u36 Z1773 36),Z2843,Z3910⟩⟩,⟨⟨⟨Z178,Z4010,Z178,Z178⟩,(R u7 Z1148 7),(R Z2191 u44 44),Z3237⟩,⟨⟨(R u26 Z456 26),Z4117,(R u26 Z456 26),(R u26 Z456 26)⟩,(R (R Z1392 u92 92) u123 123),Z2392,Z3608⟩,⟨(R u7 Z707 7),Z1580,(R u101 Z2738 101),Z3803⟩,⟨(R u26 Z881 26),(R u101 Z1892 101),(R u116 Z2898 116),Z3932⟩⟩,⟨⟨⟨Z291,Z4045,Z291,Z291⟩,Z1191,(R u37 Z2291 37),Z3333⟩,⟨⟨Z506,Z4135,Z506,Z506⟩,Z1479,(R Z2457 u44 44),Z3658⟩,⟨(R u71 Z748 71),Z1604,Z2771,Z3840⟩,⟨Z938,(R u101 Z1937 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3952⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3975,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1067,(R u36 Z2030 36),(R u121 Z3138 121)⟩,⟨⟨(R u7 Z343 7),Z4069,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1235,Z2343,Z3446⟩,⟨⟨(R Z593 u92 92),Z4160,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u26 Z1511 26),Z2541,Z3724⟩,⟨Z800,(R u36 Z1723 36),Z2808,Z3896⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3994 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1123,Z2126,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u65 Z431 65),Z4092,(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R u26 Z1313 26) u58 58),Z2374,Z3534⟩,⟨Z678,Z1546,(R u116 Z2627 116),Z3775⟩,⟨Z859,(R u36 Z1819 36),Z2855,Z3920⟩⟩,⟨⟨⟨Z247,Z4015,Z247,Z247⟩,(R u71 Z1163 71),(R u108 Z2203 108),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z467,Z4121,Z467,Z467⟩,(R u28 (R u26 Z1397 26) 28),Z2406,Z3613⟩,⟨(R u7 Z716 7),Z1584,Z2754,Z3823⟩,⟨Z897,(R u101 Z1899 101),(R u57 Z2921 57),Z3938⟩⟩,⟨⟨⟨(R u7 Z312 7),Z4050,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1197,(R u101 Z2310 101),Z3338⟩,⟨⟨Z525,Z4140,Z525,Z525⟩,Z1490,(R (R Z2461 u44 44) u64 64),Z3666⟩,⟨Z765,(R u28 Z1623 28),Z2784,Z3868⟩,⟨(R Z966 u84 84),(R u101 Z1941 101),(R u57 Z3013 57),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z3980 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1076,Z2064,(R u121 Z3149 121)⟩,⟨⟨(R u71 Z365 71),Z4073,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u57 Z1253 57),Z2347,Z3469⟩,⟨⟨Z609,Z4167,Z609,Z609⟩,(R u26 Z1518 26),(R (R Z2565 u52 52) u58 58),Z3752⟩,⟨Z804,(R u36 Z1728 36),Z2815,(R Z3900 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4000,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1127,(R Z2142 u58 58),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u26 Z443 26),Z4096,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u28 Z1349 28),Z2378,Z3564⟩,⟨Z685,Z1557,(R u124 (R u116 Z2684 116) 124),Z3782⟩,⟨Z868,(R (R (R u36 Z1842 36) u44 44) u52 52),Z2862,Z3924⟩⟩,⟨⟨⟨Z267,Z4036,Z267,Z267⟩,(R u71 Z1171 71),(R u124 (R u108 Z2259 108) 124),Z3319⟩,⟨⟨Z484,Z4125,Z484,Z484⟩,(R u28 (R u26 Z1408 26) 28),Z2418,Z3620⟩,⟨(R u7 Z723 7),Z1589,Z2760,Z3828⟩,⟨(R (R Z914 u84 84) u90 90),(R u37 Z1908 37),(R u57 Z2925 57),Z3943⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4055,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1203,(R u101 Z2320 101),Z3372⟩,⟨⟨Z541,Z4145,Z541,Z541⟩,Z1496,(R Z2485 u128 128),Z3703⟩,⟨Z774,(R (R Z1655 u92 92) u128 128),Z2792,Z3876⟩,⟨(R u28 Z981 28),(R u37 (R u7 Z1973 7) 37),(R u57 Z3106 57),Z3961⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478545 ok2478545)
