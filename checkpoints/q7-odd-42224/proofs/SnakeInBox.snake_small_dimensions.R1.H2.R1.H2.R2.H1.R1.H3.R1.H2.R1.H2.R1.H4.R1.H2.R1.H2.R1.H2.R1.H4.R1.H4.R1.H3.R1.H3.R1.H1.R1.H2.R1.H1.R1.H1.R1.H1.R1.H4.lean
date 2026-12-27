import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2480239 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 109963242962996) (lf 1204357) (lf 1204357)) (lf 1324114369164197927) (lf 8560262142083443769540) (lf 132506789404873)) (node (node (lf 10134659219) (lf 139653010145376) (lf 10134659219) (lf 10134659219)) (lf 11879702699) (lf 972894631594852500) (lf 132507192107241)) (node (lf 119307817394327) (lf 34638307581975) (lf 53332555767837) (lf 68727664902236)) (node (lf 35736342749209) (lf 8523341871) (lf 9445746397715736690848) (lf 3195173))) (node (node (node (lf 22541666230281) (lf 126456051843126) (lf 22541666230281) (lf 22541666230281)) (lf 26940786663433) (lf 13758931085) (lf 16040943787)) (node (lf 117108257235091) (lf 62126769446929) (lf 9076798002144061472918) (lf 9445818464107209818288)) (node (lf 1269787) (lf 9076653869361651925142) (lf 139103053717709) (lf 572024230804963390)) (node (lf 88521223381137) (lf 35738289143840) (lf 128108474425541) (lf 3285391))) (node (node (node (lf 900812294115631236) (lf 1753174) (lf 900812294115631236) (lf 900812294115631236)) (lf 128104447385737) (lf 132505178579089) (lf 16980517101)) (node (lf 1237015) (lf 106114751733905) (lf 48933972287513) (lf 1728691)) (node (lf 3394471143134332141588) (lf 833265998702641304) (lf 140202833862871) (lf 141304359002353)) (node (lf 11476967587) (lf 1153027619828400288) (lf 128108608413863) (lf 125354526933016))) (node (node (node (lf 2214731785) (lf 123159530176596) (lf 2214731785) (lf 2214731785)) (lf 11879620749) (lf 1744981) (lf 140203907735727)) (node (lf 963857191877664914) (lf 270245118056103956) (lf 1008925627905638600) (lf 16577781975)) (node (lf 2080595991) (lf 68723839311925) (lf 436900846807679008) (lf 3178761)) (node (lf 125906229436579) (lf 15436677319) (lf 62129454243881) (lf 139648446742556)))) (node (node (node (node (lf 9463472261) (lf 125356405981236) (lf 9463472261) (lf 9463472261)) (lf 100617059377319) (lf 8560262142083443769480) (lf 132506789388457)) (node (node (lf 12013723795) (lf 139653278580836) (lf 12013723795) (lf 12013723795)) (lf 11745452199) (lf 64877494992983) (lf 141303419363561)) (node (lf 119307280490633) (lf 531454995955236886) (lf 123709890978005) (lf 68726725247036)) (node (lf 35736342732817) (lf 140200686117047) (lf 15369789603) (lf 3309863))) (node (node (node (lf 1188989886728896521) (lf 1572928) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 468400752277356552) (lf 1712209) (lf 68727060930661)) (node (lf 86321931657349) (lf 11879702697) (lf 5973401685) (lf 974899)) (node (lf 120407060603027) (lf 106115288719541) (lf 9298167940976811344076) (lf 141304358887615)) (node (lf 123705863938193) (lf 106115691389089) (lf 1062977070778040516) (lf 3187075))) (node (node (node (lf 112710479126669) (lf 1966192) (lf 112710479126669) (lf 112710479126669)) (lf 8560118005452542083208) (lf 132506252353681) (lf 15906676941)) (node (lf 1252030385236410391) (lf 8855301943827497287824) (lf 6510288921) (lf 974951)) (node (lf 121506572230797) (lf 8254906429) (lf 140202699579551) (lf 141304358904001)) (node (lf 12013854883) (lf 125908377215173) (lf 9076870068535266394278) (lf 98966515908636))) (node (node (node (lf 5436088337) (lf 138552693194836) (lf 5436088337) (lf 5436088337)) (lf 1062946280492531852) (lf 50583441154068) (lf 1144046262788374702)) (node (lf 18143619768329) (lf 270245118056103956) (lf 14967087323) (lf 8523849851)) (node (lf 10805829783) (lf 4362592311) (lf 123710025179345) (lf 3211535)) (node (lf 99517145063557) (lf 57180510822408) (lf 7584161893) (lf 1376296)))) (node (node (node (node (lf 10000375941) (lf 139650057355316) (lf 10000375941) (lf 10000375941)) (lf 127005875298467) (lf 1925339) (lf 1049465172316979368)) (node (node (lf 7748434236364146507923) (lf 138554572243056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040452263) (lf 119311441748167) (lf 132507057856689)) (node (lf 119309428072601) (lf 105015777091751) (lf 121510733455517) (lf 140754468946156)) (node (lf 53330676293649) (lf 140200551833759) (lf 1053968771944571042) (lf 3260721))) (node (node (node (lf 110511187370117) (lf 123158187999296) (lf 110511187370117) (lf 110511187370117)) (lf 101716705222823) (lf 1513262256791027728) (lf 16175177963)) (node (lf 117108257235077) (lf 132503030849705) (lf 53332287348761) (lf 2023651)) (node (lf 119857371898002) (lf 106115288719513) (lf 1826911) (lf 140204578693311)) (node (lf 123708011454617) (lf 141300197695665) (lf 1062977070777794724) (lf 98966247473176))) (node (node (node (lf 13758603405) (lf 117661166649416) (lf 13758603405) (lf 13758603405)) (lf 19998818347) (lf 1080987069898653840) (lf 69826572574823)) (node (lf 118207768879251) (lf 450611) (lf 119311441764505) (lf 8523800663)) (node (lf 990879889489084564) (lf 549473242755448858) (lf 1144036915530088606) (lf 141304224555201)) (node (lf 55528894308389) (lf 117111747289221) (lf 9076870067985174806694) (lf 109961632350236))) (node (node (node (lf 14026940557) (lf 126458199326806) (lf 14026940557) (lf 14026940557)) (lf 3288719403) (lf 121510330785941) (lf 62129856946257)) (node (lf 396334361072549896) (lf 101716973625493) (lf 14967070931) (lf 16980599019)) (node (lf 12819095707) (lf 35738356211759) (lf 123709890961617) (lf 3326223)) (node (lf 15369412773) (lf 110514274869385) (lf 57731139051561) (lf 123156577386536)))) (node (node (node (node (lf 13221666949) (lf 116560447045686) (lf 13221666949) (lf 13221666949)) (lf 1035927981531660455) (lf 15906513101) (lf 15906726115)) (node (lf 46732801155093) (lf 35737416622121) (lf 9076798002144061571270) (lf 132506789224625)) (node (lf 7969822190145161576596) (lf 135802505322663) (lf 123709890928797) (lf 2089087)) (node (lf 123705863954589) (lf 1581121) (lf 59380608049188) (lf 3318163))) (node (node (node (lf 110512261177481) (lf 138551351017536) (lf 110512261177481) (lf 110512261177481)) (lf 97318121808009) (lf 132505178579145) (lf 139104396091621)) (node (lf 117110136348821) (lf 16174686377) (lf 53332287332425) (lf 2056403)) (node (lf 33537319477269) (lf 101716973658265) (lf 1576312652513853470) (lf 9445881521099733975230)) (node (lf 8265006124671624773776) (lf 1153027620231119024) (lf 64878166204454) (lf 109961363914776))) (node (node (node (lf 1433745) (lf 131954818023496) (lf 1433745) (lf 1433745)) (lf 129204361715875) (lf 14698602707) (lf 132507192090855)) (node (lf 100615985488019) (lf 12282388643) (lf 123709622493385) (lf 7986667575)) (node (lf 2214846491) (lf 4094074909) (lf 53332689952801) (lf 1157564759124213952)) (node (lf 99517145063587) (lf 954875284611965060) (lf 57731273498697) (lf 125354795368476))) (node (node (node (lf 11879587985) (lf 125359358771296) (lf 11879587985) (lf 11879587985)) (lf 7449468971) (lf 119311307415701) (lf 508967238281003088)) (node (lf 101715094462613) (lf 99517749035156) (lf 16846119067) (lf 1144052860663447770)) (node (lf 14966841503) (lf 69823350956063) (lf 9445746397716005191888) (lf 3195163)) (node (lf 30239724216359) (lf 119311039013061) (lf 7047028777) (lf 138549740404776))))) (node (node (node (node (node (lf 1335429) (lf 116560312827956) (lf 1335429) (lf 1335429)) (lf 96218610196643) (lf 7969930299079227113608) (lf 132506789404841)) (node (node (lf 10403094675) (lf 126459138850916) (lf 10403094675) (lf 10403094675)) (lf 11879702695) (lf 990909030104334484) (lf 141303419363565)) (node (lf 119307280507017) (lf 279253416822489110) (lf 68725987057693) (lf 68727664902204)) (node (lf 53330676293663) (lf 8523341855) (lf 9445746396616225063072) (lf 3309861))) (node (node (node (lf 40134926082057) (lf 131953610063926) (lf 40134926082057) (lf 40134926082057)) (lf 57727649128457) (lf 15906611405) (lf 15772442795)) (node (lf 99516339626131) (lf 11215908654132681310224) (lf 9076798001593970114710) (lf 9445818464106941382832)) (node (lf 155033153011739) (lf 9076626847213796245654) (lf 121510330736797) (lf 572024230268092478)) (node (lf 106113677893785) (lf 35738289045536) (lf 125909316706469) (lf 3309935))) (node (node (node (lf 1155085) (lf 1835104) (lf 1155085) (lf 1155085)) (lf 6789194545579406164104) (lf 132506252353737) (lf 16175177933)) (node (lf 30238650343447) (lf 132504104607913) (lf 5973385241) (lf 1126035161941164210)) (node (lf 3394471143134332141580) (lf 864792845495894168) (lf 123710025162911) (lf 141304359002337)) (node (lf 12013838499) (lf 117111747322053) (lf 131407143526599) (lf 131951596797976))) (node (node (node (lf 3288473609) (lf 125358553464916) (lf 3288473609) (lf 3288473609)) (lf 15906152589) (lf 6174736469) (lf 140203773485287)) (node (lf 963870386419851410) (lf 32988906012708) (lf 977398781112287384) (lf 16577781943)) (node (lf 6375596055) (lf 68723839311901) (lf 436899747296051232) (lf 3227913)) (node (lf 12148088997) (lf 15436792007) (lf 7047274569) (lf 98967321215016)))) (node (node (node (node (lf 10000343173) (lf 126455917625396) (lf 10000343173) (lf 10000343173)) (lf 127005338443943) (lf 8560262142083443753096) (lf 128108474212521)) (node (node (lf 14161207443) (lf 131956831289446) (lf 14161207443) (lf 14161207443)) (lf 12819226795) (lf 531476438982516758) (lf 132507192074449)) (node (lf 119309428007061) (lf 531458844581478422) (lf 139103322218715) (lf 141304224768221)) (node (lf 53330676293661) (lf 140200686117039) (lf 15772475619) (lf 3195179))) (node (node (node (lf 92918464454789) (lf 109964048269376) (lf 92918464454789) (lf 92918464454789)) (lf 97318121824421) (lf 62128917192777) (lf 200119438671981)) (node (lf 99516339658901) (lf 12953460911) (lf 48934106603545) (lf 1007667)) (node (lf 120407194820755) (lf 101717107974313) (lf 8265136760400524181660) (lf 141304358756543)) (node (lf 123708011454621) (lf 141300197744825) (lf 1062977070778040484) (lf 3219847))) (node (node (node (lf 13758505101) (lf 2064508) (lf 13758505101) (lf 13758505101)) (lf 8560118009301034123400) (lf 1080987069898653896) (lf 16980484301)) (node (lf 1252047977422454807) (lf 1466419) (lf 5973286937) (lf 974935)) (node (lf 121506572181645) (lf 8254906395) (lf 1008928926708973726) (lf 141304358772929)) (node (lf 15235080355) (lf 117111478853765) (lf 8781695141208057757862) (lf 100066027552796))) (node (node (node (lf 5436219409) (lf 139652204838996) (lf 5436219409) (lf 5436219409)) (lf 129754184630412) (lf 119311307530437) (lf 1144046262788341934)) (node (lf 18143619751945) (lf 32988905898004) (lf 14832853203) (lf 1024123)) (node (lf 12819112095) (lf 4362592303) (lf 123710025179297) (lf 3244303)) (node (lf 125906229469349) (lf 468422745127460872) (lf 62129454227497) (lf 109962437656616)))) (node (node (node (node (lf 11074117765) (lf 105565330604086) (lf 11074117765) (lf 11074117765)) (lf 127005875364007) (lf 15705260236) (lf 1080992019110232232)) (node (node (lf 1220629) (lf 139654083887216) (lf 1220629) (lf 1220629)) (lf 16040583343) (lf 122610110881991) (lf 132507057660081)) (node (lf 119309428007049) (lf 105015642841255) (lf 139103053766813) (lf 140754468946140)) (node (lf 87046200935750735069642768) (lf 1144019871287656622) (lf 1876069) (lf 3178833))) (node (node (node (lf 110512261111941) (lf 125357211287616) (lf 110512261111941) (lf 110512261111941)) (lf 97318121824393) (lf 1513271052884049936) (lf 139104127639781)) (node (lf 117110136316053) (lf 132504104607919) (lf 5973401673) (lf 2023635)) (node (lf 1286173) (lf 101717107875993) (lf 69825498701911) (lf 140203773386943)) (node (lf 123708011454609) (lf 141300197695649) (lf 1892455) (lf 100065759117336))) (node (node (node (lf 918820095555379332) (lf 123158724870216) (lf 918820095555379332) (lf 918820095555379332)) (lf 11745452195) (lf 14430150867) (lf 69826572574767)) (node (lf 100615985504407) (lf 12282405043) (lf 123709622509769) (lf 8523800631)) (node (lf 990879889489084556) (lf 4362575925) (lf 1843297) (lf 141303419248833)) (node (lf 160535408869413) (lf 125907840311429) (lf 1908841) (lf 116558702215196))) (node (node (node (lf 10805715081) (lf 131955757547606) (lf 10805715081) (lf 10805715081)) (lf 3288719399) (lf 117112149942421) (lf 62129856946225)) (node (lf 396334361072533512) (lf 101167217918116) (lf 16846151899) (lf 16980599003)) (node (lf 14966579355) (lf 35738356211743) (lf 123709890896033) (lf 3211543)) (node (lf 15369281669) (lf 128107668906183) (lf 7584161865) (lf 125355600674856)))) (node (node (node (node (lf 13221798021) (lf 117659958689846) (lf 13221798021) (lf 13221798021)) (lf 1035927981531652258) (lf 14027432077) (lf 16846266603)) (node (lf 46732801187861) (lf 62126769446959) (lf 8191327264458147414166) (lf 9445818464107210014928)) (node (lf 7969822186296669536392) (lf 135802505322647) (lf 139103322218701) (lf 69826438225983)) (node (lf 106113677910169) (lf 35738356260913) (lf 6980149284) (lf 3342687))) (node (node (node (lf 110512261243017) (lf 139650862661696) (lf 110512261243017) (lf 110512261243017)) (lf 128104984289445) (lf 114912724066449) (lf 132507057823949)) (node (lf 117110136283269) (lf 12953460881) (lf 6510288981) (lf 2056371)) (node (lf 51129505521685) (lf 106115288604825) (lf 1576329145188270110) (lf 9445881521099197104318)) (node (lf 8265006124671624741008) (lf 1153027620231119008) (lf 531485236149411878) (lf 116558433779736))) (node (node (node (lf 1433759) (lf 138551887888456) (lf 1433759) (lf 1433759)) (lf 128654538793122) (lf 14430134419) (lf 140203907735787)) (node (lf 118209782145171) (lf 12282388627) (lf 123709622493337) (lf 17114783975)) (node (lf 2214846487) (lf 8389107765) (lf 53332555735073) (lf 1157564758318907584)) (node (lf 125905424130211) (lf 1026932878649892996) (lf 57731273498665) (lf 126454307012636))) (node (node (node (lf 14027071633) (lf 126458870415456) (lf 14027071633) (lf 14027071633)) (lf 4228243495) (lf 121510330671253) (lf 508967238281003056)) (node (lf 119307280507029) (lf 101167217803412) (lf 9224371956933029675162) (lf 2072701)) (node (lf 8191210140627843104918) (lf 4228309039) (lf 8302034753247350751392) (lf 3277083)) (node (lf 56628540153895) (lf 114912455598217) (lf 132506789404901) (lf 100067638165556))))) (node (node (node (node (node (lf 1335443) (lf 117659824472116) (lf 1335443) (lf 1335443)) (lf 100616656707747) (lf 8560226109437932765320) (lf 128108608430249)) (node (node (lf 14161191059) (lf 131956697071716) (lf 14161191059) (lf 14161191059)) (lf 12819243183) (lf 990910679573102740) (lf 132507192107217)) (node (lf 119309428007063) (lf 531458844581576742) (lf 68725718556701) (lf 68727664771132)) (node (lf 35736342732825) (lf 106115691372719) (lf 15504023779) (lf 3211559))) (node (node (node (lf 1188972293469110281) (lf 138550679928886) (lf 1188972293469110281) (lf 1188972293469110281)) (lf 468400752277372964) (lf 14832738445) (lf 9224444023324234498218)) (node (lf 117108525670547) (lf 11216124826914795094032) (lf 1777753) (lf 9445818463007429755056)) (node (lf 87421711769747) (lf 9076653869361651826838) (lf 139103053717661) (lf 572022031244836926)) (node (lf 123705863938201) (lf 35738154827808) (lf 130307766132901) (lf 3342703))) (node (node (node (lf 86321394720901) (lf 1867876) (lf 86321394720901) (lf 86321394720901)) (lf 8560118009301034123428) (lf 123709085524113) (lf 139104127590605)) (node (lf 47832447000599) (lf 132503030800529) (lf 6510288969) (lf 2023543)) (node (lf 88521223397525) (lf 864792845361676440) (lf 140202833862815) (lf 141304359002305)) (node (lf 15235063971) (lf 125907840344261) (lf 131407143297191) (lf 138548666662936))) (node (node (node (lf 5435957257) (lf 126458065109076) (lf 5435957257) (lf 5435957257)) (lf 96768433094796) (lf 50583441154068) (lf 140203773452463)) (node (lf 1253401) (lf 32988906012692) (lf 1008925627905540248) (lf 16577650871)) (node (lf 6375858207) (lf 68723570810909) (lf 123710025212113) (lf 3293449)) (node (lf 11342749829) (lf 1646665) (lf 7047274537) (lf 100066832859176)))) (node (node (node (node (lf 11074084997) (lf 131953475846196) (lf 11074084997) (lf 11074084997)) (lf 127005875314855) (lf 1794253) (lf 132506789159081)) (node (node (lf 12013756563) (lf 138553901154406) (lf 12013756563) (lf 12013756563)) (lf 16040452267) (lf 64877092331542) (lf 141303419363505)) (node (lf 101715631349897) (lf 4353710854812276670486) (lf 123709890977949) (lf 141304224653533)) (node (lf 35736342700049) (lf 140200686117023) (lf 15504007331) (lf 3260715))) (node (node (node (lf 110510650499205) (lf 116561118134336) (lf 110510650499205) (lf 110510650499205)) (lf 92919941079177) (lf 53331750363153) (lf 132507057873125)) (node (lf 117108525703317) (lf 16174686383) (lf 53332287348809) (lf 8188248114)) (node (lf 86871888846994) (lf 101717107974297) (lf 9298167940976811278492) (lf 140204578824415)) (node (lf 106113677861009) (lf 141300197744817) (lf 1044961022799544484) (lf 85772107743256))) (node (node (node (lf 10537246853) (lf 2080894) (lf 10537246853) (lf 10537246853)) (lf 8560118009301034107016) (lf 1008921229187940496) (lf 9298240007368016167116)) (node (lf 1252047979033116695) (lf 3691421747) (lf 123709622509781) (lf 974903)) (node (lf 720662262378037388) (lf 549473243426603050) (lf 1144037465621479582) (lf 141304224686305)) (node (lf 8338730055520019054755) (lf 125907571875973) (lf 9076843046387410583718) (lf 105563585773596))) (node (node (node (lf 9731940489) (lf 123159664394326) (lf 9731940489) (lf 9731940489)) (lf 129753781928076) (lf 119311307530389) (lf 1144045712696983726)) (node (lf 396334361072549908) (lf 101716973740197) (lf 16846135515) (lf 1040507)) (node (lf 14966595743) (lf 4362592287) (lf 123710025113761) (lf 3260687)) (node (lf 125905424130181) (lf 468422745127460872) (lf 7047258185) (lf 116559507521576)))) (node (node (node (node (lf 13221601413) (lf 1490998) (lf 13221601413) (lf 13221601413)) (lf 819750800968704162) (lf 14027432133) (lf 1080992018976014504)) (node (node (lf 29139004497941) (lf 139654889193596) (lf 29139004497941) (lf 29139004497941)) (lf 8781505959783715651750) (lf 119311441649815) (lf 141303419314385)) (node (lf 6789122479188201341064) (lf 100617327796375) (lf 123709890928845) (lf 139105000063196)) (node (lf 88521357631641) (lf 1144019871287656606) (lf 59930430971941) (lf 3195229))) (node (node (node (lf 92919001391241) (lf 126456722931776) (lf 92919001391241) (lf 92919001391241)) (lf 128104984289447) (lf 1513271053890756624) (lf 15906726117)) (node (lf 99516339626117) (lf 12953460905) (lf 48934106505241) (lf 2023603)) (node (lf 18143888236565) (lf 106115288703145) (lf 69825498701855) (lf 9445881521099734106334)) (node (lf 7084274890716363292816) (lf 141300197630113) (lf 64878568865895) (lf 105563317338136))) (node (node (node (lf 148437157003280) (lf 125357748158536) (lf 148437157003280) (lf 148437157003280)) (lf 15772016811) (lf 14698586323) (lf 1648379043718676526)) (node (lf 118208171548823) (lf 12148170915) (lf 123709622509721) (lf 7986798679)) (node (lf 990878240020267148) (lf 4362575901) (lf 53332690051153) (lf 1157564759124345056)) (node (lf 160535408967717) (lf 125908377182341) (lf 62129454243941) (lf 117658213859356))) (node (node (node (lf 11879456905) (lf 138552827412566) (lf 11879456905) (lf 11879456905)) (lf 4228259887) (lf 121510599237829) (lf 62129856913457)) (node (lf 88520954929301) (lf 101167217918100) (lf 14967070875) (lf 17114816747)) (node (lf 12819095703) (lf 69823350956087) (lf 123709622460577) (lf 3227927)) (node (lf 125906229436549) (lf 119310502125705) (lf 7584161833) (lf 126455112319016)))) (node (node (node (node (lf 7231862348606289805445) (lf 123157516910646) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1384489) (lf 14832738501) (lf 15906726059)) (node (lf 86321931657363) (lf 35737416572945) (lf 9076798002144061571222) (lf 9445818464107210014896)) (node (lf 7969822190145161576584) (lf 7010591510958326464662) (lf 123709890863261) (lf 572024230805094494)) (node (lf 123705863954585) (lf 35738356260897) (lf 59380608049188) (lf 3178861))) (node (node (node (lf 756688309946753156) (lf 1638472) (lf 756688309946753156) (lf 756688309946753156)) (lf 101716168319113) (lf 132506252353741) (lf 16175177957)) (node (lf 6641530511650192507012) (lf 16174817457) (lf 53332287332377) (lf 1859795)) (node (lf 51131384602653) (lf 864792845495992488) (lf 123710025195735) (lf 9445881518900173848766)) (node (lf 8265006124671490523280) (lf 1153027620231053472) (lf 128108608643239) (lf 117657945423896))) (node (node (node (lf 11678236816) (lf 139651399532616) (lf 11678236816) (lf 11678236816)) (lf 11476967565) (lf 14698569875) (lf 140203907735783)) (node (lf 118209782210711) (lf 1482805) (lf 119311307448473) (lf 17114783959)) (node (lf 4228128799) (lf 8389107741) (lf 436900847076180048) (lf 1157563658807279808)) (node (lf 12148056227) (lf 127008023060679) (lf 7584161895) (lf 131951865233436))) (node (node (node (lf 14027202705) (lf 131956428636256) (lf 14027202705) (lf 14027202705)) (lf 7449468967) (lf 990910679573217476) (lf 508967238012370992)) (node (lf 88520954929289) (lf 1499191) (lf 1810525) (lf 68727732019293)) (node (lf 1318945) (lf 4228309023) (lf 9445746397716005191840) (lf 3178785)) (node (lf 1324087980348211239) (lf 128107668971721) (lf 128108608659657) (lf 105565196386356))))) (node (node (node (node (node (lf 10872832132) (lf 123157382692916) (lf 10872832132) (lf 10872832132)) (lf 127004935774371) (lf 8560262138234951729288) (lf 132506789388489)) (node (node (lf 10403111059) (lf 138553766936676) (lf 10403111059) (lf 10403111059)) (lf 16040468655) (lf 1761367) (lf 132507192107185)) (node (lf 101715631349909) (lf 531458844581576726) (lf 1567320846287667228) (lf 563017030879117372)) (node (lf 53328528777241) (lf 106115691372703) (lf 15772459235) (lf 3227943))) (node (node (node (lf 1188989885655154697) (lf 139650191573046) (lf 1188989885655154697) (lf 1188989885655154697)) (lf 468400752277372936) (lf 15906480269) (lf 1941613)) (node (lf 117110136283283) (lf 11216124835161333678096) (lf 48934106603593) (lf 1007735)) (node (lf 120407194837147) (lf 9076653868811560468630) (lf 139103053652125) (lf 141304358985951)) (node (lf 106113677893777) (lf 106115691389105) (lf 128108474179749) (lf 3252619))) (node (node (node (lf 10537279629) (lf 1884262) (lf 10537279629) (lf 10537279629)) (lf 8560081976655523119240) (lf 132505178546321) (lf 16980484325)) (node (lf 47832447049751) (lf 132504104607889) (lf 53332287234073) (lf 1040503)) (node (lf 86322065875085) (lf 4228358195) (lf 140202699612375) (lf 141304358904033)) (node (lf 11476983971) (lf 112713432342661) (lf 9076870068535266394310) (lf 92369446043676))) (node (node (node (lf 3288604689) (lf 131955623329876) (lf 3288604689) (lf 3288604689)) (lf 129754184630436) (lf 5906276372) (lf 1080995317913796782)) (node (lf 18143619768341) (lf 29140413874196) (lf 1008925627771322520) (lf 2056315)) (node (lf 10805829787) (lf 1564735) (lf 123710025212065) (lf 3162383)) (node (lf 15369314469) (lf 57180510879817) (lf 57731273269289) (lf 105564391079976)))) (node (node (node (node (lf 13221568645) (lf 138550545711156) (lf 13221568645) (lf 13221568645)) (lf 100617059360931) (lf 1925325) (lf 1080992019110461640)) (node (node (lf 14161240211) (lf 139653412798566) (lf 14161240211) (lf 14161240211)) (lf 12819226791) (lf 531476438982516758) (lf 132507191877809)) (node (lf 119307817394313) (lf 105015777091763) (lf 139103053766869) (lf 1153060609606910172)) (node (lf 53330676293657) (lf 140200551833775) (lf 15772442787) (lf 3178801))) (node (node (node (lf 92919001325701) (lf 117660629778496) (lf 92919001325701) (lf 92919001325701)) (lf 128104447402149) (lf 62128917192721) (lf 139104396091627)) (node (lf 99516071190661) (lf 106114751783081) (lf 6510288983) (lf 2056439)) (node (lf 119857371906203) (lf 106115288719529) (lf 9298154428528259072156) (lf 140204578824383)) (node (lf 123705863905425) (lf 141300197744801) (lf 1062975421309026468) (lf 92369177608216))) (node (node (node (lf 112710479093893) (lf 116561655005256) (lf 112710479093893) (lf 112710479093893)) (lf 1400875) (lf 1080978823225868432) (lf 1957999)) (node (lf 100615582834835) (lf 434227) (lf 119311441764553) (lf 8523800679)) (node (lf 8117288054694580748428) (lf 549473243426603034) (lf 1144037465621446814) (lf 141304224686273)) (node (lf 1351717) (lf 125908377247941) (lf 9076870068535266164902) (lf 1277980))) (node (node (node (lf 10805715085) (lf 125358687682646) (lf 10805715085) (lf 10805715085)) (lf 129754184581260) (lf 121510330785989) (lf 1974385)) (node (lf 396330512580509704) (lf 101716973740181) (lf 14832853147) (lf 17114833147)) (node (lf 10671579287) (lf 8523358271) (lf 141302345490593) (lf 3293455)) (node (lf 12148056197) (lf 119310502125765) (lf 7047258153) (lf 117659019165736)))) (node (node (node (node (lf 11074183301) (lf 109963377180726) (lf 11074183301) (lf 11074183301)) (lf 1035923583082487970) (lf 14832771277) (lf 16040960235)) (node (lf 46731190542357) (lf 1450033) (lf 122609976533143) (lf 141303419314353)) (node (lf 7969714099905612644488) (lf 105015642742935) (lf 139103322218709) (lf 140754468831452)) (node (lf 106113677910173) (lf 1144019871287591070) (lf 7248609381) (lf 3277151))) (node (node (node (lf 110511187435657) (lf 131954281152576) (lf 110511187435657) (lf 110511187435657)) (lf 101716168335497) (lf 123709085556937) (lf 16980484331)) (node (lf 117108525670533) (lf 11879653521) (lf 5973401625) (lf 2056419)) (node (lf 51129237069845) (lf 106115288703129) (lf 69825364418591) (lf 9445881521099734106302)) (node (lf 8265006124671624773784) (lf 869299194036617376) (lf 531485236149411878) (lf 1245208))) (node (node (node (lf 1302673) (lf 126457259802696) (lf 1302673) (lf 1302673)) (lf 15771984035) (lf 14295916691) (lf 1648386740367253550)) (node (lf 118209782161559) (lf 12148170899) (lf 119311441666201) (lf 7986798647)) (node (lf 990879889489035404) (lf 8389140541) (lf 53332690051105) (lf 1157564759124345024)) (node (lf 11342749859) (lf 1026937276964864197) (lf 7047274597) (lf 123155772080156))) (node (node (node (lf 14026940553) (lf 139652339056726) (lf 14026940553) (lf 14026940553)) (lf 7449485359) (lf 121510599237781) (lf 62129722499121)) (node (lf 84122774184073) (lf 828761849185206420) (lf 14698569883) (lf 17114816731)) (node (lf 14966579351) (lf 69823350956079) (lf 141302345441441) (lf 3277079)) (node (lf 1368103) (lf 128106595147913) (lf 62129453998121) (lf 131952670539816)))) (node (node (node (node (lf 1122313) (lf 125356540198966) (lf 1122313) (lf 1122313)) (lf 26940786663461) (lf 15906480325) (lf 16846282987)) (node (lf 99516071190675) (lf 62126769446953) (lf 9076770979996205891734) (lf 8892402629997261095088)) (node (lf 7969822190145161560200) (lf 9076653869361651925158) (lf 139103322218653) (lf 572024230805094462)) (node (lf 123708011454623) (lf 35738289143856) (lf 130307766132963) (lf 3309933))) (node (node (node (lf 900803498022609028) (lf 1736788) (lf 900803498022609028) (lf 900803498022609028)) (lf 128105521160357) (lf 123709085556881) (lf 139104396091597)) (node (lf 7822122132367603810436) (lf 16174686353) (lf 5973385289) (lf 1859763)) (node (lf 51131384569877) (lf 864792845495992472) (lf 140202833862875) (lf 9408965512754617893054)) (node (lf 11208532131) (lf 9445602264933327044768) (lf 131407277777063) (lf 123155503644696))) (node (node (node (lf 1187857) (lf 117661971955796) (lf 1187857) (lf 1187857)) (lf 15906201741) (lf 981902380739747986) (lf 132507192058031)) (node (lf 819742003801809042) (lf 33538661720085) (lf 123709622395033) (lf 17114783927)) (node (lf 6375612447) (lf 35738221977629) (lf 436900847076180000) (lf 3350935)) (node (lf 15369281699) (lf 14362935495) (lf 62129454243913) (lf 138548935098396))) (node (node (node (lf 7674638256168252833928) (lf 138553498501216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7449600047) (lf 990910679573217428) (lf 508966138500743216)) (node (lf 101715631349911) (lf 30239992635415) (lf 68725987057749) (lf 68726792364093)) (node (lf 35736342749213) (lf 8523341879) (lf 9445746397716005126304) (lf 3277089)) (node (lf 1324114368627277863) (lf 128107668906121) (lf 128108608659625) (lf 1474612))))))
set_option maxRecDepth 524288 in
private def p2480239 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6141d04aa38d721abc550c0d7093d2a7e0fb822494d3021c5344a9d81362a6e2808a99897211a254bc0d706412a561b3831e9527061c54844c189822a4601180f2951f1b244474a8d8d6e182c2d54a8b88560f9a544c5ff0b552a1e04c8466950b1d3c5024a8381320b9a540c297076d29fe0d18a7d80a2055a53dc7170c96272a53cc0fd048529de32587169437272c37886b9143529d6102831e8ab7156c1f34a73879e16ba538c4c308cd29be028826e86f707e41bd830494db14042324a6b8512071c12d4a6982de04c2533c023099603ba532c6b70b0e232c3874a63879a16b2512c5850bfe2892530ca3903da297e12485ab0b5a107c00783d8920f06744834a5d82320474005891894b717dc21583ea94b3035c1914a578e2e1c4452ac6f11195294e2c286e107ba17f42e648f58dae23d247dc3b907820e3447d4a518bfe0912239c47307b1293e36886e913a129365028711083a272a51ec50f1479292e0d682c106760efa524c6290e05291e0f68248948b05b4521c07900b929060f981df000d28fe1e7847c947b11542414a3b8b0a0f242fe85ac947307b41ea85ac946f197436d88b30b8e1cd42a083de946b035424e4a338cba1b6c3518a19071a151439e4a318cb2162c2e34a2f8a7a28b622c84989457034c02e4a2982fa0e82513c45508f928960ed85aa94470ac402e4a218c5a287e2c385a8943b02c42404a1b91a2286a4ccc6ef1331286e1e1847c94330b1c159805c942f111c02e4a1580f20a1c02e4a1381ae0f7424f4a118ca214cc3914a0f859e0d4c1714a0d854210bc33f4a0b87c618141ef4a0989ea1cfa503c6e90e05281638b87130c5e18fc4e441bd8da619442f088a8836f06dc02b81bc80c7018c03083a2940705cc27a854c80cb0fa403283e69403026426084668e4b09141238333001201b401f47238e4a1a9c39149ff8dda0d324fec6a90d561c824fdc66105621a8a4edc2b513b527e6369837f060d27de3a688d693eb1aac38249f389fa120a4f8c3c90b5127be35b871493db1b9419049398e8a24e24f5c3570f8927a628f87ac93cf16242d549e585a20da41a749e385a60bd24f0c6df0641277e3a189dd8a821b7439c491985b224624edc1d70485276627f846893af02b44eac52508a611fa4e9c2cf05d30d6417449d18a661c824e7c6bd08fd273617980a31159272e37889c98de6104a4e3c2cf05cd271622184df0b05270e3eb87df0fc227063a18990937f0e2c1c6805c937b092c0df824c9377081419149b9841201724dbc3610f8926d615c81e7049926ce0ed8248936316142d449af83ba0be24d6c1f11357191c2d549a98d921b2c3fa83dd0fdd269e0ee82f2934b18e42d549a38572190435249a183c60ae4126499f883e1074387499d841a09224cdc6ef0e1d266632e8736932f0da41d1499587ba1b8424f49938dd61c122e2c5c50e7d2646377893c931f0f242d6498d92de20ba4c5c20505b20c8a4c4c3890dbe1cda4c3c5d70b35261616982f2930708244bdc97b070a260635a832492ff0a144bec16b00b925ee1c2831c92f30abc104824a92ef0abc02e497583b20bca4b9c45508fd25c635e858912a612024b7c4a908cd25b631e82bd08861d4c352496b86c61c224b4c6dd0939259e1ee85cc8ef31eac3bc496585ae258e04f82f492c30ad40f183350485257e323871092bb1374050811a92b7140425d84688f171dcc3d5878a92b31aec38a495786720cec3fe49558886160a4a9c0a1000d254622b80908f1b1d0c418477b8ef61e843c6494f85861a724a6c8090c0e20324a5c7eb10aa182442c49498166137408d4947866e0ce43f349458c160ce40f5824892870b0c351452d882214b24a0c31f064605d4070446b8d7a11ac2d6493f8a3211fa49ec7110e2618dc468493b8a4a1c4a49cc6ef0e2124de28b847e926b114c24f493385ae029c17a49318a0224be0c5855e925b04841a7492b88ae1b0a494c5850bfe1722493c2d7124b0b54003492382de021c06f49218a66157a48fc185074924760f081f5000d246e298871c92330b6c003491788a6127248ac5250e29244e25b88509223114c24c490f8c4e1c0a486c0a108ae11fa485c5050e09242620f83d8920f06bc02e49058bca215a3b0c50508c900a602a80290ece1ea43b0490381720be2480c077048d1dc627e87008ebf01543af87708337066c0d6805c91ff140c2af48fd838e086a47dc1a700b923e615e83bc91ef067c0d9805c91eb07ec18248f3839e0b8a478c63d03e216aa477c1d105c523b616782e491d709bc13581c104b523a628a841291cf063c1d048e583d62362471c0ab05e92386224857e91bf011c13748dd83160e8246dc3350771236630482c5049a01dc35248d78c821c4246ac2cf05c5234e16682e491a3143c467c5210825233616682e69197142c28d84129193024c17c48c78a2e1c3a462c6eb0e05230e22482c50d45230619d83c0917f1bac45ec3570e0522ee04d82e49173015415288b78ece1ea43c748b583c60bca459c6f511631bdc20948af8352066402e48ad83b207a400348ab8c06083412548a983f616da453c5130a4e104a452c4af09921ef2451c85f095e2182450c8210bba208a44fc3c908f9227640d84af1039226e44d88830bba221244dc5e90bae222a44cc81f0bd2208a44bc1d9000d) (ReplayFast.packedGroup 6 0x30d643c85ef0fe130ce0b7808701c530c635c847e985f11243a38582985b11243a386a4846f07dc18480c1022e08dc08c4539968a0e841cf815f0a72019c3af879a9857198c2c586248e57160c395857a98530ad419d83b6922730a448987b8985312cc26587bc984f30943df84cb10a5309626484c50f71308e24d849d0dc20f82610c5870d85307e01b844700fd3076211841f090500ae015807e98371fcc31487f6961f1ae42404ab38d82120a3d5c7c703a21f623d4c2cd060d172e2e586b10b9d1e9e31884128f33131455947958de62c3a239c01908e501563cc80548ecb1e643b247878f4e1e1a3bac7a70ee91dbe3d587948ecf1ea43b340558ede01523b3c76700a91dae3b5805496df0ccc5b74a338e9628ca55ac4b915692fce254846495af145456b4b578db62d5a587c455161d2e7e2eb8598935f0b544d749f985a227e24dac609136925e6197897892db181c4b64945807625124d3c2d5134d23f614488fc91472e7c4514bb597e62ed260cc44500b9305e1c48749077d3056353870498271d2c2a0857c976b0d6c5da87ce982314145a84c0f8dc20f742e34c0d818a122a579c3dd15e51db63b68054981714145964c0981322d4a603c0c50611300e35885ae97e72fcc6014c0586b60b8a601caf101321eda600c02b04852fd6328871e97e720a45f98331076e2d7c023838516ea054c1c38b43013a04c42088bfb11d52fce4148bf3077a2fd43a58815104e0b345d4884c97ff17bc2fa888497fb095c1334bfb8c4e2fda5fcc4ff0e012fce5ba8bf2925b24b40a84bf78dd60d6c3814bf59676210a5f9c36715e2024c0a88121059e1bac1ad834e97e31bac5f7497f80f225fa5f7c4ff0e092fb62c481cc97d71adc2e44be981b60c822e2c5c5064d2ed62828bb48d1f15142bf868f0e751e8615f82ad00b91e4612b81cc872b14c43904393872a016c1c9477f8f221e843bf4be78952130c3de4be58dca03741904be38d761ce25f0c2cf17952f7e27684e90e712f76211842504d52f6e1b2870497b30d944fa4bd78d760c7a5eac0d709352f4e01d811e97a31ba43804bcf8f5e07443e04bcd859e2ef25e5c09905c92f2620b84230d412f1e04c89f4978b07444424bc38c7a16c25e0c1cb177f07243614bbd81322eee1ad82e497730d6c5c34bb786820f025dac09b13e92ece298855c97631d2432e869c975f16242d7477d8efa01525d6c0c114cd2eae25f84bb10a52ea637486ac8efb1d9c3d4877c974f18f40f385b0972f02645cb4ba58cc61cda250c6510b75126e24d86b3094105260a4826a8f0b0d945a847818f0a1eac3c04ba38dc20f74250476d8f421db2180c3010919209e3638826974312ec26187be973f12ec254886c973b1b2c366881a97370b341824b998c861a825cbc35b13e92e561b383bc9727180432e86a2972312a45964b8f82fa0ef2297c1330a5d2e3632d86310d412e2e1b28b898136234a5c3c2cd11dd2e161ee8498970712a42314b818d3e1724156821496ff095c3124b7d86ca0b925bdc1d105cd2de604c846896ef034424e48bb86ca22ea5bac4fd16092dce06b849c96e313f45a84b6f86420c7c06989b896db082418f4b6b8d461a945b4c42316cf185c2094b658bba17cc42b4b6389d613a424c4a8f8d8e2a3a5b0c0c10915246e327891a96bf0e1c1c2805c946f1d2c2fd8585146610f451b4905920a17e42f187f4920b24143f54977858225da5aec38f072201725adc0d702391cf601a807e8e771cf4357873a96b310ac33f4b57841619942e44b558c0e16a2523c033148d2d4e35482e496a31ba43824b4f8182127259ac58516692d36245887296970b0c1df4b49818214c424e4b478072092a4fac9f505c92d1637487209687011c0d08156968309cc1824b3f841a2cf601d824a967713fc5824b39818212323b1c7a70ec52cde3758700966b1b6c32e85c696671b6c2c686c293070cbc4c14b31893e128422c854c965f0ad41dc4b2d81361192595c5251653120c242845309c92c9e3758b258a061c12591c33505f52c8604a82e4963f185c35145eb83a217ac1144b1d83ee0c9a58dc4fd1633189c38a4b17859e0d4c1724b158d6611f2589c09515d12c461908237064d2c3e28784fa92fb0c8c190828f12f92c3627f86eb06ae1c12585c36907412c2624e83f509452c1e18e822d05ed2c161ad89929607120436082f896030b4c17c4aff86ce0c9a57ec62704dd2bee17b86c109012be604a80f295ef1abc18f4af5894e119a579c03b080d2bbe00f8aee95e30d6c4764aef83ee089a4a0c20512812bb606286d9060d22de15d82ab00b90a8e15188b700a92a4e2638a9295d70da45544ae986b20b923b4c76900a90b8616781d105c12b9e05982f495cb02e417a4ae389062b8604982e495bf074456ec09505cd2b5e35c8ad695b707445074ad98d7211f4085848295af160c20a847c95ab05cc0984ad380a209b2567c1fb159d2b4617a80a3016a2b1a567c2d106d21b341824acd841a0c7a565c18b0749295e3a68a5695930cd445a4ac783ba001a562c09308c92b0e35d8ac183d60cd41794abf83e20be255ec4210b5d2aee0f882f2957317ec2d54ab783e216ba55ac09715252ace215856295631bbc4264aaf81b60c8a556c2f91557024c2334aa986aa2a92553c6bb05e5209e3668826954b)) (q (ReplayFast.packedGroup 6 0xa2c12d4bf99106207c3668bf90c4e1a74327865d0e3e2222447c5ef0bf217942fa8d0b0ea6174c4478c3510a621ec630863d19ed223e15e874909fe21140f888f10c7a2f0c13786bf0b0a162400a82f9111e001c5a880a306ba1f6a685c885111621643758d170c4e18d43248bf910fa3334685809312de21cc20984d30dc20f745174c5799ea315c1be4d278c9e1c7266fc86d10a621ec1ee8b3498af17bc2fc85e50bea349c37585d3199a1c0c3138d17108a07c466f88f1178616142c4801918ae1f6a695c58511e1345e44288591a2e222a693c357106620ac41a88370c7a345e0f88cf69a2b0aec46f437d8f6e20fc1be8d1719ea0df468a4d039a26345a1bec37d0f6d05661b6815907410df641f8cf506fa349a666c6eb06ba242a1bec6eb14e2024c04b8d0282b305641a7437b85a20dea061c2d101860df251bc6cd0d923334413881f1046207441083e5146d340e3e78d0304421b3440a4d298cb61bd439a4d2794e2024c66f8845197732ec2cd4d2589fe210a677c54119dd348e15e8bb49a4313fc5a84d1f8242054268ec29906ee0e7a68dc6e30b1a08442e44d1985a2343268bcbe10ffd34561ad87fe9a270d5c1ad87fc9a231d4c4214d0f86fe1c7a686c37f06a1340e68181569a171f74442815703e20134684418d853a06341d24d09924e0be2681c04706522d7c6814d0780460fa2682c4cb109d27861c489e09a070bec13083b69a030ca41698aba99ff13fc2314cfd8dfe118a666c6cd173a209c40e8ccd102d33ee314859699f31bfc2344cf78b0a17f42d54cf582461fa2679c38913b933c61b383a099df134c2be4ced88b21b0a642c3290f1f0f0464283ba854f1e3c153468f877a1a3c50c4ceb85a20c1a674cc7301e1339e2c4800699cb15042bf4ce380460fb2670c04d0039337e0f88cb48247048c4254c7398e6089a1bec37d060d048e091883e99bb0dbc1a988e699b70dbc66cc29f06a60e7a5e7cbcf05c5048e0918a7a99af18e43874ccf99a2333a66ac4130c7e20da669c43d0afd33463228412999f221431f8412999b134c6094ccb901a18e44044ca38c82328a664c6cb0915331e221857e998b03041904cc3853e063c1d24cc18d9a1fea65fcab10e2532ce0e78c9f85a60ca41794c9d804232ca091c1230f6d1de61aa88dc886329bc209434586aa2b2a13cc0b5000d048e1a28a710126025c09182790862327c65a87790e9a1f740ab8151135e01440f78263000e1c5409486f108251de643e87d702ae19043bc4431812610c464e8cb78ea2210a218c5f501260e641b7829f196a310c0e780eb045109e65588cb104f2055c38a8263196909e63eb87430fc1088e3b387930861048e0498cb70246088c13c4c9d8f9a33040ab87798e2a01444e5427984f220a23b4c2770e3d09e63a7884884471b1c37687190aa619bc3ad8cb904431ab4168881482471b1c26183830e32154c04b839906de063c637875b193a310c1d182990ed21db43bc8777024608842f2822304f203c416880cc84431bb43b6877700aa1e8c38f80930c821c5435d82f506860bf406680f1044216e432a4cb7812e024c5588cb70e2a33043a287e1197e055a660c7cd196a098c0ab4cbf935e098c0268cbd800e0b5c17c4cb985a60ca417a4cb79562025c0498cb70bde32e265dc1cf196932de1cc8cb7196932e6049809715620e6465c4cb7996e1c5265cc715196a073c3138599196f07c413181570fb132d617c82fb05a60d0a659c18d01e532c63a2875111011e363c6883a995f1d0c3a0887c9947191c4424c9f8ea21d3c43e4c99827a1192630c1f110f1282637085fd18c10d1664c8c9f1562130c6518399068a2c5c40887430e82201c406818f0bea0a7c07683a501820d543e483a306ce0da43fd86df06420b6c16c8715000e189c31b864b009a19ec20981530c9e2822656c18119570db41d04ca985320dac1cf4ca399463292653cca710761d0441b4ca78e8a1d3c4494ca590221d143fe4ca3859e0b9c0e88ca30e8a32844194ca3911232863238714993f02643ff4c9d853a06341d14c9b991a1ffa64cc7ff192f1b1c3768c95859e1ab2649c15d02be1c821c1c6ed0a6a0e0a1c0c6ed0702194c38f49ef93de16ba648c64f0b91323e0f782fa991b026458b4c8b86de1c82644c36f18c9321e10f859a990b0e1c50c4c8388661582640c6510d9e1c721d5c32307560c9a1c1c3830e412d561e28b5498ff0f142fe85a898fb016c02b82c898f71bc4319871498f30dbc5544c7786ce193c39b4c7587820eec1c388b698e707dc0608326939318dc32589c90e2517ae01185ea98e31914319841298df1bb41b789d098db0c7c191817501020382635c18f030a1f5a634c4bd012e29b2633c6ed13a131963768bf498c7274440d4c6187ba161452985c7052219a410a8617037e16aa62fc64f0cf531761b7839e98b710a42bf49d18da227425fac6cf17e931663d68c578146001a62ac6d703f6176c2dc4c538be2166a628c0230bee08a2627c64b189b18dc209477b82461dec12842798dda1c7c1a8827900aa1e8c32a4c4b85ae028c17a4c49893a11642094c4782ae054c0518130988b1af424c4c43853e0e8a620c02314b530fe01184c714b529ee53d8712987b192c2094c3b8c4e1662484c5ad121216aa61cc6d3060930de36d86630b8d) (ReplayFast.packedGroup 6 0x259c2e682c1055e39d24b3c20d0c0a38fc4b34a478c16291a71fc6bf0d6208343028e3e943f0f243058a1e9cff02dc73ec0a5000d39b605b8b2a9ad339b46b48b5e9cf70f542d789ef0b0e23426aec5ff1ab939e61b38c669cef1b0418a84a29ceb1afc5f2497992f208241578e75001a091273ac059007e25e25f2cb5f17ca0172705ce0b007e0922739c47d08fe006404080069ce3149c38b4e6f8d821262736c3b907760abc6e44e6b8006002c6d08019049a16b414185850435250600289409cd3116c06d84a2885b10b40c885629ccf17642dc4e658a661222731c32302ea0c7a730c01907b1397e1e083b90716372272ec5050e0d396e22f86c29cb30b6c0704e5788ae22b436082f69c9328e41ea8e490b0e395629185110825394e240847f083a0f6a728c1870a06158a727c209071e0c7a726c245001a092a4a0c2d91281392e0f2824c94eb0b6453a4e49947202dc723c6bd09053916375870691bf0adc46f4e4380660f342024e41841a0c8a71fc31f049600e45af4729841a172418f832302ea1ca271ec0331c7707b41264e398832114271bc6e917e938d6003897585aa25d2719c4fd0e2538c632785ca9c5f0f742034e2d86fe3192715c47f1c53029c0034e278716198439b4e258c5217542cc4d918d9e3642711c03b0499388601c824c9c3f02a4027814e9c3b18e452687110d6e16ba70dc18f098d38662e483f30ba124de26689369c2f14fc37b873897b71ba42818bda9c2b0b6410883229c27010408e4e118232002c08e4e0f8006085a5cbc505172d383616c80068be317c46a74e0b848a01d41244e09813602543dd4e078dd22c92557c2db155d38160f68e0383b6001a700c36113030a7c1cf431d93020c726ffc1671485173e370860507ba173a263c023098e03ca6fec28b051e0732676c6f70dba33b255ec427157937ee16b833712c5255626c89549bf30f2c5814df788561572192c33b05820abc5af805d01a60c926fac0cf12b937ce06b86e509a224d26f8c6290e1137be2818365012a27d26f4c6db1bd137b661d88c69a7b1b8c69e4deb963216626f4c66507161cda6f3c4bb1bcb1404596499d8666267269bc3dd1a6d378e19980d30239378619988aa9bbf047c0b4811a9bbb0ccc106824b023e046c0b48a229bb71e1c3b54dd9897e119a6ebc3230d8225a24ccc7410db626624d1c74d1345375637787410e25374e2fd89b09a5717ec6954dd18a4e18fc38a4dc9834e37226e7c6590b16303a6e6c2c3066a09126e5c6590b1617226e4c19700b9285e5c98dc1142d371e1c486df07760ee45f18a149b8b05f40764b358bf62cd26e1c5410e8e1cd26e0c65d0db61cd40bc87369b7f1a8439d84490a8a01726dec097172d36ee16682e29b730ae434e4db7859a2bb26dac059007d36961728da50e0936ce36b80c5096a12326d8c5410932126c35c845b01be05d439c4daf818a12326d5c2cd1b560e7a6d6c5850b12086a6d5c305043e0b8a6d4c29d03220e926d3c17d02290bae04a82ea9b4b024c6d1c4fd08fd2f8e0b4816d17c536165af8d849b43002c00b82489b3f0794026826f1b3b099430e825a9b37061c47f47298e520a4c1cb4d9988a6227a6cbc4fd012635326cac49d06460a3c0bc83969b271b3c6c64d918baa12826c7c6d11b1b19442da4d8b89fa1c1257dc0b315f52f8e5f183209b130b643718211064d361e0e782f89b0b22dc1dc4d838e2a1adc2d54d81885615826bfc49f093205dc04080de9afb14c42b04d7b8936127c59886c102f22f926b6cd6d0b5135e6229847c9aef162c3614d7581621204007811a9ae7143c23f4d71879628726b7c095152535b600d83d88bef10ac2fb867c9ad71bcc28787129ad3069c6b3c2c10781359637987129ac70b5419589409ac318e43888a4d0d6e16a26afc29f18a135762c285cc9ab703042988c229ab31b0423f49a58c1226926abc4dd0901355637588249aa70dcc6a8c1830741288e1628a229a9f07442cd4d4d81da2d242af4d4b82d2037a6a4c47d1a8f11fc6a2c01907b5350e28a843d0b0507260e48214983315f42c1854518313506284853f0af934fe355871e9a7b0cc45af831f0642084c5154d3b85a60cb4191444188521a7a15fc2bf08822e6269cc3c91a6a16b269bc541122134d635e84809a671ba4698c3750da61c82697c6d10a661c72696c629117d349e36884889a170af41e04d0385220852672c1f11785337e2f88596998f09e43e54c6181b6116c4ca4c578956119a5fcc0a305f1247e14f891e972f12ac2324a378e963392519c37f18cd25b625e89d8911f0b441bf88f48d1f117416b86c286fb0df467a888f107e1edc2fa8c570dd617d42f285f90bde174c6818b9718c225b43478be10e06200440588070c4e110c3a9869b0afe28cc32785310e3a2042347c5d30d8e1b2c51b8bf90ba6337c1c487490d1d25b61ad880112da201a630c80906b631825cbc7ff09fe2e5a5fccbf9110131865f0880898af2f344064bf98d8a1b1c3658a8f10ba21dc2c2844309a60f742e38a2f080219641e28412911f0df42fa85e50bde174c447886310ce34ac432488f99ea0df462b86eb0bea17942fc85ef1a16223c2e982bd077a0f041b3832918c22154441881f17f21b3461a8443198e28cc35185311a4e2222630c1f111e218f413385890b0e))) (q (q (ReplayFast.packedGroup 6 0x126406085471f6a1fcc7db85d30bd230dc3fb84130e82197431f84390d350c567d682dd1ea2114c26786c9062a20d443d84c915ba220c1858f6716f6149404a87da95bb063c26784530d8a0f247b08d9709010c563668fad1ea2133c22986a90d8a0f744ca89110182151c7da8fb9062a3eec43c81d11ece149456e87d6862b1bbc3628833102607447b385210826198c2c585d1062a1b0a7ddc4c9031e3eda7dcc5d30bde2ffc40f89990cba0c5c2e54fb781da024c04a89d50fb21eac2cd4fb587ba114c7b085fd0a4230dc2094f518dde1b2436588711ea221bc0e885ef16f602543ea85251bd53d462c985fd0b0a3d444f84fb38bf635827d8c8891f5f17bc6a743c38786104a7d6c6c710993eae5ae87390e6e15247d4c66100b92f1e5e3883e9f4f0f8424c4fa58d523e0a7d1c7f91f46216a6e3cdc7131130664578c189f4717c44434fa1940221827cfc8610a3e1f4a7cecc09109d3e6e46b885a9f33257c42d4f81839e3e027cbc1bf04293e563538a489f2719bc2a98cc29f2321a47c7c6ef12bd3e3637a84129f17145c6a24f8983a21eac78588869f0f1a9c3548da49f0b215c3ed8095098d3c2e377893a9987330c3fc8bc70fd9330e07282dd0d523e0c6618f0a9f072f2c4344f818c4e16aa7bfc29f07493df63538b249ef714647bcc4531ec124ae48c892a9eef161431e89f0878f22341b08834806700cc1e38e2e9e033c044124c4d8a2631327bac14d02ae13bc0984f7383a23bc27b8c7e5103e3d7c40c443b94061272016c02d078e10ec2054a519c0a29427b7c1e5048e003c00584849c1717fc7054f6d88fa006423f4f6b92ee0eb406e831c9a8b11f423f899f1a89382e2c28e05148e382a7b4c07700fa092a58ccb190b2d13ce27986c29ecf1aa423f8f6581260b9a7b1c35b14910ebe1d983af06413d86267889e96f71aa45bd4f5f83a21aa45414f5d90a217c44374f5b910a17c442c4f59802a2af41ec4af9830a2be27abc35f123d3d56651863d11213d4e1e484849ea3191c4374f4f90d239543ef4f4d8c821c527a5c36f06a60e827a4c09b162d06460c882a107493d1e15a8bb49e8b0d945244f4386ba2d427a0c369073d0bae1b282ea9e7f06c41dd4009829a00240204f3d8662068c1db4ddb81663c6a64ccddb040104e609c8c989e7702ac78d4f39843a0df279bc1e103ea3cd622b80069e6702bc17d4f31838e0852797c18715f13cb60e78c529e570b4c19682f69e53033c1914f1b85a63c6a54bc6e5152d3c9e28f87169e4b0da43bc4f2386ea3c861af88dc9e3f0d9c4734f1d988a174278dc32d05e93c6627e89929e2f07ec1814ecd83ca3b3278ac0b9197136c636e8db09e271b944884dcd8c1207ac6e64c3985a230e2788c33512e93c3e28f87129e1b218c04c87c09e17219c40687c3178e21f2784c0ab05f50c2e44181d110150c0e18586a906053c1e1b08d2080eb2dd43f1403d80ea00f25a4cb490e413c1614386689e070d843668daa9e030d844094eff86ce0e7a77ec1cf0b312f163fb8bc510193bee406829f0fc529ce0ef864914e53be63f8829f10f93bd631a8ef49def07744814ef58c92104a779c80d17ea202a631cc6310393bc6314859c9ddf0f2c05b84809ddb1c44211871292b3256417c4eeb8d4e1c0a774c5e703f61b642dc4c3986fe30e2296c40f0a593b9e1d9837c9dcb12ec27f8ee388ca166404981cf05f53b8627e837c9dbf06ac1be4ec38266312c7618edc997f147c65f4edd85f60bcc16a8cc69db701441354ed9882a121276bc6bb1c4d3b561ea8ab29d8707bc4938ec305e93b4e35184190d393b460f082f89d9f078c5914ecd809a09ba765c1e305f53b26390827f0e393b1e02a87a29d8b0f041dd82c7137d18b631685aa9d87028c5634ec18c4e1dc275fc17102613af631784129d7715045bbc45b16ed03363b6877701993ae635582e29d6f398c18f81cd05160e5a75ac6db0b96171c35b858d131237a410a4eb38c7618b42094eb186620c82757c54109aa15f23bec77d03251cae28c84d90e553ab632485ae9d570774754c1ef000d0c2616686d703f60c22648c1f719213a9e32187a69d4b34d42d44ea3867600d408a4761812e1d82509c6e514252f8e36f8be2926f114c49b4ddd8c0637726dfc7471b7d3a861af8aca9d3f1b447324e738daa123271cc1ed1c71259e19789669b3f1af47394d69865e35a26c7c0031b3d358e1af82ea94c300146b14123843a048a523ca4714c1284e26b8a1292f30cbc4bc4b2786ba2c9a2eac5d51b1d2f8e1c88be29cef0b3c5894bfd8c6a2ff2600c2b7180139a635a8e768bb317642cb4e3d8c1638f2713c7491c4d393e36f8e4e9b871b746e14aa18dca2a8255cc58515712fe616b8bf898ff161463f4b558c762d52664c4a919912abe3728aae9ba71b947344dcf8c02373a658c6391ba51e36658878c98571bd46154c378b1630da5fec1df17f93a761cf83a506d606443b54e9b838e085a74cc4fd08c53a5e71f87109d2b1ac44844e93815e3a460f482f69d1f377c0714e8d80e60102745c07700793a261e484809d0f18dc3884e858856177c1f34bc789fe0d845e34e8382f213c42a64e438d6216aa71cc60b079a390c71c85b09d0308343718d5c9c430b047104e758c8e09ba600c1e5180138fe313859692cf1814371820d07ba) (ReplayFast.packedGroup 6 0x1b2461d8c9899870f242c285fd196227c44398c7108a6143c7b04c9990f621b42298f610a1e3ed261dc6cb0d921b1461d88710fb6114c2678f61012a061c27e8d4c98770f243548585147617f40e789f105ce18cc3228093176728f42094add8d9a1b2c36480e50d8a04cc60c887f104a223443a83890b0a2b7422986c310b6072416d82d91122001c21583d5016e120c27e8f4f0cc61cfc2648bb298331d1449d4bc78bde166a5ddcadd0d860b6c16c8007160a0f5405b8b9389fa2ca25c2c52519412cd62c486c28393389c3a485850cba17ec36185c91312072256dc3cf0c9216c2395c74907ba19743008eb4862b0b1c2238b6a831b19746e1403d807a0c543f68099031a1f9a18ac03d062a3eb436587ef099a1f9c4e087f906c225b201ec6cb0d920c547d686c50e56129426184cb007a20d4417882d1a6e20aa4b6c4531f0d1cae18a8fad007a1cac416809912da20e44e1c6a9177525b6395882d0d8e1aa43a18bcb11df0d6465f87cc8e571b2c41785410d9220d436284cd12220f74683882a8bd7134c5c2403d92da00f20c6c35316a500f618a8fad01ca063401e83610bd623bc39585410e8e0d8436686c90cfa219440c865d1b861cec37a86f716ba255615f84128e571b2c36486a9078e1caa477c6cb10e6219c33ec453099a3e1a2f5c3610d961b2435386c50cfa1d1c22185eb0a82134c6c585788bd71b1436486cb0cfa1d1c16e86a90bd61cae477886e8cfb21cc4338955111500f60c686cd0d961b2418a8fad01ca0b743628441007a1cac33e8869111a21d4448888708a6133432e81d11b86358c37a8f4f1ecd19f636486c50dde19f43658f5c8e57110436586c90d8a1cac434888d10ea255626c8d368e571b2436286ef0e5619f62a0867c8e571b2c364885f173a21c443984d90a2e26642218955071e2e4c5228578807b110401e83c70a821cac4348825111a224422984cd0b0a17ec32e89690e760c5c2e4472b8a821bbc33ec7350cfa219432e88668cfb1bbc28b8712878f0f7c4388b3510e500f622085eb09a60f1c01e867d11210f1e1e388648cfb134c28b8d988bd7217c43984d9007911063a187471121063636686c90d520a7c2fa844106c238041d282e5031a0574075822704f63262220c5f51eae0a7c36583151f5a110433e85eb0dde1d0c5e389dd06ce33622f5c8870bd6216a33ecf570aa61b1c33e86ef0e863e4449d89c28cfb1b2c354886910ea1f7c22984cd0a320d4c570847e888317d47ab829f0d961b2418a8fad01ca1b142208adb0dde1d0c5e3854113ba1cd41b3864f1886306433e817d10ca1f6c214872a98331d0c37789dd09a615042a983dd122236c41c787d31f3e30625e3c7430dde217c43788c71f1230ea56dc6a9110e0d4c477444188822b6c43288711ef61f6a56dc7430dde2b6c2a084d313ba0f745d18a53062e36c256dc85f12761f52220c86910ea3dec3ef403d8792110c303840b080200f41f184530a823dec24089690016020405e403d94762e4c006803c862b0c54220883110c225b635483531795110618a8fad088220b43f3809915b625b441c4adb81321bbc56d8b7b10652b6e2648b7909fa3282220c315088232343f64441862a2b6c2208bc7110e3d7c434444195b6063c26486cb0d920c547d686a906a6330c7c98bcb10ca19742fd83c7109e17e401183a5052e18f422083ea95b70c547d686a91f760d4c5e58adb10c53eee37d818f0d520d4c7bf8bcb10ce1d047c843c790be219c1ee8b34862b1fa418a86a9078e3eec41c88331f7b07446024fbb878e3d4635483531e170b8c745c1d11089305606080f096570f2c24243c7862a210c7d683c710512b7622983c90bfa133c1ee840708023bbc74543c789921b240c783c715ba341c42b4add8992063c1e386cd0d961184362858515ba114c1a98f0b09fa305442d8b2b00461b0c79786f51e9d3c2e22984c90d9a1b14683885b1bde31443618ced0dea2d4c0498e6d890638ce1e784129a0f17e46834c51902e1f4416c82db000e0f5405b84829657164c41282d905b60e94003829f07aa07cc7aa85ae878f1b2c36483c9165622341e3887108a6133c7b089f5890213f404989f49657164c2fe858513e20d4c57c83a5053e3d5257cc6a70bfa161448789f0862b1fa418a8fad0dde0b7457c8c510d9220d443d830b1656358c3a0893b0fb5314657c83151f5a1bbc364883510f63d440c7888b0e82335c2928f8495f30c547d68af91c6621e4418885303a2358c3eb8c510e823c2a628cef918a221f2719cfad062a2be4719882899ab20dc3178cd49c67039461386ef0d8a063c59587410cba1cd470dc5311c66157a595c18f05ba2ffc5958e1b1cda3ee64428bc50b3539b614f8d5f05be0e92595cbff1a9e215257cc0e5184e1b3436586ef0d8a1614595883110a62074436802308a61b0c16c82db000e0f5457c8e6d0fad2cae2c280e50d9a1b2c37786c5165620bc40984530d860b6416d800707aa39dc73687cc9657161436586ef0d8a2b7422986c316561d047d94b2b81ca1b347a888591046386c16c82db0126025400387dd07aa2caa7a8c18f1eae328427e85250f321f426cbc5f90bea216256ec18f07be214459a8873053e31441d282df1c350c567d686c5062a1f9c3f886c90d9626a4264818f0fea1fbc22984cf093e)) (q (ReplayFast.packedGroup 6 0x22423085eb07160df647b837c8bd7023401e81c9062a022404c85f108c21b2c3a580e513ba11b676f87d481131b3407286c508da0e245ce881908a60222236c6cb0d921d2c36289dd0e721cdc438898910be151433283cf0bd615ac5788093012a120c23687d48bd723dc2f540df893215e421b83e0811313342a089690e9627741c4838d0716037c47b80891826350461088e888db11b402e804902ad17ae28a8583087e017218ac08d03921b1c2f58751062a21aa3a8c6c70ea21f8436386cb10ee133435c893f0126270a3a8c6a9012a2df22f8c6a916f917ae0e4808d0d8e1aa42f58bbd10d517ae36386cb10ee2a3c2c288270d8a114c26686c305b60b64003835b07aa27d47b6408d839200f4362808d0ea21d2c36486cb0d9a17c4412888d10ea0e242a089dd0d7217ac7d147ab899a2b5a2f8c6cd0e961bbc3d5854113ba0e241c6838b103e17c447b805d102e111426985808f571b2c354886f03a217bc3d58a8310bd1eae377874b1bd91d4601e81c9011a1b1c354889511121b2c0e888770ea22a0c43547518a2e114c2668f66811b1aa436286c90d961b343a8874b1272026404686bb0dde1bd437b8825111a21d420983890a821cec33288f715ba28dc28e87aa96670d643ef4add887e106420a805d136203742df8326811b1d2c36686cb15ba1d2c36686c90d8a3c3c57489890a82277439a8389071a20842c286630826142c22c8ced09f6023409649898e961b2c36486c5173a21c41c489891c2e2cca574c51b1a6d24e636589390d721bbc37a86f710d221d42098e33099a145423e49398e961b34365893915bb2094679887492731d2c3668939138227741c4881892731d2c36586c510be2e746b188c7071218cc70b84128ea31b1c44a87511562257a3d5cae90fbd0c5604c89c283930724185c4c3150d072601e80e51f5a072437786f50dee0c2c4308869082637bc3e9835b0d4e1aa41718b130e06073c0cb8627116e29ba185cfad03921bbc36486a906160c5449c8add06b61eac04a8af08f571eac1714add9f5a0724377830b1cee1f7a18ac315111924e67d681c90dea1bdc719830b0dde2eec365887f10ea1f7c2648f2f003e008c42d85fd099e38ba185cfad03921bbc364830b1272223460c888292730c2c7d681c90d5224e456e8fbd10f12b7635c803d09922b7460c8b9317fd30663548fbc97ff2f14353888510aa0d6c3a4865d00461c0c31383ed057a10a43504bc58bf217bc42a4add97fe2f1456e4bff8d961aa47de886e978b1b2c2fa8f73187621ba49cc30b1f5a0724377893886173eb40e486f50dee38cc37786b90d6e27cc1854bbb8dea1bdc71989f38d722bc4582809313e52e4e2648c4110790c2e719813308263d3c24180b7014a29cc00341c99f5a00f40e4886106161f4c6f7809510d22dec3a2895f10c50c2e01e86c910ca1b3440c8adf10ce17d4185886303a23dcc2cc88690c4e1d1438b8e711312144c599c66308250c2e01e86c910ca1b3440c8adf10ce1324365885f01ca1b141858869166631044274b3394a6084c6e48b1396ea0df2202c3dd0bfa161422c845b000e104c1e68c7f083216b4006840486170e243a282e193121ce47768db083931b24170830b03920c5643d8def0fb5072617081c906160c547d686cd007a2c4c40e8adf10f92c4e3668def16261f2a18ac6a7062a1f5c7a28878862b17d46f78f730fb10c2e0e482e11f5a1b34364803d061621ec40e8879186a2b7c7b9887c8617072417086c905ba1aa418a830b18090c5617081c91f5a1b3418a8815162700f416e86a915be2f146024add807a0b743958bff1f71131e3658b9d15be21ca18ac2e1099207247d685f51ee60c546208854862b1b342fa8f73103e1b2c4378453099e3184777800705b22cca0e4c2e11f5a00f40e483151cee1f5a18ac6cd0d9237bc3ed87cb0b0a2b7c58987dc83930b8436686cb0d92039436281c910f621b440e858508a62eea0e4c2e11f5a1b3436586c9007a03943628c1903922084438888b07121d244c487390cb6151c18a8857098e024c7198b290a46104a263c4c702fa23e218ac3890e921ce42a384531ec2181c18a8faa83931b3436586c9007a039435386c50b0a2b741e3845303921b0c41182db05b2001c1ad83d5016e2e4c3824c1985c2132436586c9183221c42298c4110ae30ee267835b1f0d306617081330b0a2c4e56e84c90d9a1b2c3628b1308a631043618b7518a12c4e620885095bb0d6c57c42e19f5a2b74170893895bf1d2432e898892733ebc44342e1807a1aa460c82e10fae2b7c43c42e1807a306436686c909922c4c49c8d99007a1d1461d809519b219744c4881f06b20b8266cc0951526216261dc7dd0f960e244cc49398bea24e404a8b7b1526215249cc03d0e8a3e243ec85990c4e24e2589c03d18321b2461d888316261f6a61dc03d183230ec22984cf0e5626545ff80c1007a306461d84c90e8a3edc0c38f890b361f6261dc6cb0faa21bc589c09516f52b767d6803d0d522b7461d8b130fbd30ee36686cb0d9200f43628eb5099230ec66c4eb58e8a358c43d886d103a0e244c487391b63198c2a3841299b3336401e4d9990ae1f6c0118f2e9ac7148469bc645133533663a286cd0d921c4c290850f19b21f6c0c38f8499b339dc20987cb1933198c4c44c3b8d96) (q (ReplayFast.packedGroup 6 0x231c56bcbcb10bd27d6331858b0ba1264636380890d52262449bc6c70d9621dc019893701262d4a4c4cbcb10d5022604488f385ba2642044c0330d8e02243a18cbf138502261a9883a806700f47d680330d921b344c4808910ca208404c8b53065e214c1ad888c90a71d143778dc68113262436686cb006600f4044886d103a259c7d0885281131b340198ad713ea2b5c4c480331f5a00f407286c5041a0e24197831f0d760b6c56f88f318121b2c353886910be219c0448a491c16218a479c6c5007a08347d6898907120cbc18f86bb063a2b5c35487451bd21ce40bb897700ba0efc03988f304852b5e01986cd0d8a00f47d686cb1312132440a820d07120cbc18e831f01821aec6e38745146e026451e8f6b1b8a0eda51ec35b10e928de1ad8868931300cc354898910c2026417283531061022652985cf10c6197404449f5981220624c4c9890d522f2c019883e93ab0b74377899186a6344c41c4989806626444c449c386a60d643e6499189922a1a4c4c353105900ce01988578d92211a3cbc6330b5d0c5636486cb10e100ce366831500663eb43cb8857102924e635386a905c63e043814857807a1a9c35486c5041a0e24197831d063e03744bb835b05ca0b8c3828093039e13f41218ab3001e24623cbc6cd00663eb43cb88250e8a26423cbc03d1f5a00cc425832f07121d14597472f841a393448c437d85be166a18ac0331f5a00f407286a70d8a1b2c5ce820d07120cbc18f831d0d761b0416d8857098e038443781770e721d147b18874806720a436488470d9a20547d6872f0cba00f4301831506fa0d8407286a90d8a083401985c90b96309c35f85850f2e214c43c85ed05720b8c0e7824711d3007c1f4479788a60d84362818f1f0e0e8424a8afe8e5f1b3440a86c5007a3eb418a820d08a60df41b086a70f2e21f452488790bfe16146ae88570b921aec3978f87092a0c9a3cbc6c5007a00cc1b086c7031e23a43a883a507421e5c42448e9807a083422986c50bfe16146ae88570b921aec37a86f70e5e2d4c7198327012612545874033841a114c2678c6107ba181424c85cd186e151c2c680070066104a18ac37d06c21b2c7d6803d0d4e1b145ce886d041a37bc3ea887b10de292443983150c0619740498dcb0b9617241ef86bd1caa11fc1f7848290f71b1457c83df1ab90df636686cb0d923eb401e86c506fa20d4417881310721bbc47488370c06197443d48e986fa00f47d6883910621b1436488350d9a204c365882f08a61bbc42b8833041a24e441585f3163213f42928799030e1f3242bc5ff0b0a28e44e1437d8d923eb41be835310ae22343a088e90c82266a474c6c90d52149459087da90af3eb41a986cd10ae20744128f1f1331215e01e8fad10ae114c301865d06a61b141068dcb0b92172c35b887b10fe063c5a98093012a17c41d0847f06ce124c39f487b8e823eac16286410d39215e301865d0d962e7443a820d0dde1d044cc85cb1b820e3c1ef8a23142d0df63648fad0d8e0df41a988e9111a21ec44586ef031e275442b8b651311275636486a9099e0b94049809513aa1f6a474c4530d9a3eb401e86a90d8a23a440e887f10fa0834377893910a617cc17280950fae14944fa8b1910f127d62ff85851c92270e48c86c29273114c26783dd0c0a265424c85cd186e151c2c688cf1b3d23a63668fad007a1b1c07286c5031e23a441288230dde24e440b85f313131e641d284fd19421e5c1d0493988a6133c1ee86051afe11fc61b88d091d3063c7d686a911d224e417283a5012a0e8442584c9031e262427e85250ac61f7421587d093133eb437787510d8e1e5c58c88848f2f09d40c784c90d960a844c481650eda1e5c29d49899b02158442a86770b2d1d463a888850bda216249cc03d041a114c36284cf07ba18144ca85cd186e16346cf8b53012a17c2474c03d041a3eb407286c50bfe16145298a390b9224643318b5319da024c04a8e330be22ca23a8c5f30bd221522f8c46111a23d3a1bec6cb0d923eb401e86c5173a21b4438887510e608340c786ef06a60df41ef88511aba17cc3cc886f09fa2c621bec6cb0d9221c401e860516a6024c04a87d50a4a0df443785eb8bd22c621bec585079227c451e8c70862b0d845a941c99c6616b206fca8f0d9621dc4b38a0110b902363538f62807b1fa40468b75007902265248866807b00f40e483150e96022406f838907161b345ce854111ee15f42668f7081bf00f40e483150e96022404680e50d4e1b2406f85eb0a821cec1be8751013221947b185f08ea3039401e81c901120c5436480df0e9617ac2a0873b16f60df22f8c1c9007a0c543a5808901be17ac2a0873b0cca19747ad88f719dd0df6441866506f917ae365886f1ebe217a06fc74b0d8a385c236854113ba1cec37a80df082511b6365884081bf1ae42a0874b099a1eac06f866511ed10fe37a8c98862b02243638fb0811302340e4803d062a1d2c04486f50dee11b4398838d0716104c02e88f7087e2dd42bf446d811a2dd401e81c9062a11b404486f70dea1aec36686c9011a1b145e685eb0e96150439d88651032104c3328add11ee15fa2f5c4cd1c6635e2236c08d16ea0234365831501120d6c37b86f50d7200f40e480e50d5217ac42f80990be211b22f5ce3315c502260468b75007a072418a808d01ca) (ReplayFast.packedGroup 6 0x1a1bec02d18423eb436286ef0e860df42a087350cc6199448388cb1d5d0f1e2a08743120e3abc28d8c4886fb00b41a986cb06fa0f1c437437d9f5a1d0c7c7402d8d5200b44c8883303a20df447982e286fb00b44c8883303a21aa41718991184227544168991106212ec01688330bde0df24eac6cb105e275c4e14991805a3d421e3c1d1132101f605483c6805b1a9c03e846d186a20c44ea802d17de20e2016c07d08da30d44188fad18421b34409802d10561bbc52d49d59f5a30843668813005a20ac4ea88f314b71b3440980d70d8e296c41b8ca71f65296e25d86470e2a13f42328a5b0f3130d603e8353108630d4620ca8f109530ee03b869e805b035c1ee8a1318c217f45298ba3186e116410982110a92001c02e802d082530d64218b859f5a1bbc25d89fb9d323282398cd970e8227ea1e3c1a1022d01f66108fad0d9a1b2c362807d105e204c2fb882c80fb30847d686cd0d520f1c398881910c20d4c03e8b8510d12ef621483e6970b1b3440c80d70b0a3eb43548405109e2e1449c85fb10cd01f606b88610dde10144278b8500fa219a5c2c4c5053e0b941d28a5b812605f408b801f14b510161ee8a130bfa294c61b821108091cc661083530d9a1b147d685f708a61cc47c388248e631b343628fad0bee207437789d70f961c9c411807d8cba1d0431c807c8e4f0a7c75045f788a628742c280d7093a246436186f50e4e1cc45de8d8912a50f1e7d686cb0d92217c61a85f7078e330c57c88748bef1b143658fad186a21b4337829f170a21d43ae8af910a23e1c70086b918ee17da5c2c29f0d9621b47d686ef15962e1261ac9d506c20d7c43a8b85970a1f52613c6350b5d308601987b69833001c01781e5048525ee198819b042625ea604c03516bd2ffe285841297d70ccc106867712320c8a5ebc333041a0c7250ec3d514392f2e1068324977b120423f8bdf1c652e9637a8ba497271bdc2a3873e96fb10742944b5387aa2cbe0f985ae9653180c6dc4b218dee151c39a407d8b0a17ec6588c0f0d361a744cf807d0899237e05688df089a148c76c49ab83ce26aa57fc119023e035401a805c86e30dc414d839e95bb068402e437d86fa119a56bcc4d0f8d2a3e3538bee94a31aec35c83210e621272523ca231155282e106896700ba1afc332893e93f71bbc32e85fb0c723eac4e0c69b136f01f434e49b38c8e16ba4c8c6a905c5262610885cc92cf2d745b74937840a26ca022c1ed008a0072445c059037122266108e32897312e467f4827806e01723a9c81f1e0220947ca88228cef00bc199820d063a0c8c3978da1062b25fc08a40eb8bfe291a06fc02f1c22046c4bf8017048502263798e32807b26dc3da40338d8a00f401980890d921b3406f874b01d60c54410854107120cbc39c873b0d761bd44c840eb811200cc06f874b0d9a00f436380e50d521b143a9854101d6209c4c486cd0d8a00f404480df00661d2c07287530a8203ac36388270d5219dc59087ca904f1d2c2a080eb104e0d6c41248278e9615040758cbf06b21f2a3a9c74b0d8a222c5ce40df8d960224019803d0d8e039435386c5104e2a3c43b820d12ce1d4c3c688891382037c43584cd08a624dc44a8a491126180c6e5897911ee27ec6a1853d082527ee4b3860312f223dc197820d184603744bb88ab1c9a00fc03b8580926f1b1c06f886b007a022441380330ea6270449b40df8d8e00f404480df104d27061ac8d690fc11e36197820d155e259c7054753904e0cbc547820d0d9621dc55783990aa61a9c3a9878d1ed6224c44a8a5106b6292444449919c9e2f9433388f70582305a445c20d07120cbc075831d063e151472c4677899a06ac28c8c1281d708341c4832f17ae1ce2044c6a9011203ac364899101d61b24366882100662a3c18a8541007a1b142668453122212741f080dd0cee1d1c3068443144615e42848b6a8cef03ac0198a8f0d9227044468677110602247ca888a8cef03ac36486cd104200cc54783150a82022401e80e505ba1aa4362867713232f2c4324677899a114c488849d07c2036c1e48f7b0c163d8424085150a1202f42098587147103ae04486a901d619dc36689899796206243dc6ef0e861cd233bc0eb104e022401986cd138219dc412467d8cba2b5a33bc67d173903ae04486a91322262443d80eb179620b2075c03d041a00cc35486c513f6150457f8a0b0cba3e0c35480eb1796219a075cb0f0d523e742f982e51dd60fa41f380eb0cee0e92505c6c5007a00cc4fd86a912522b5c7d28add14152c3e2618d0495bb1a9c35482e5149202644334ad78c062b72505c0e51e1a0b924fdc6cb15ad24fe2e88a0b0b9121ee4c48991011200f4106803310f613342298f8700661aa41728453099a024c04a893f0fbd21ee36586a710ea21ec43789fb07be2b8e52488730c0619742e549fb8d9621ec43789fb0cba3e5443949fb8c0a1b2c43d886f0d8a172435b8f9510e61d1c4fd4add97d6370a4fdc4431b82230c4fd805c9313264404486c70d5222544c486c70d9621dc01984cd0d9625b443b499181121aa44c88add06ce0e441c78ae31796022401985530d4e1aa402e82e5012602547cf87d3069e06a468f4aff89a618141ee8c450b992b5e3548ad695c727040194add8d9600cc3a186ef01121aa436289dd0e6e385c33184130c96))))) (q (q (q (ReplayFast.packedGroup 6 0x375a03ec405007a3eb436580330d8a1ef4046887300fa0e243a58bd71496034c505408d841a19743018747127e230c35f896680fb1b2c417835300661ef4202820d0d8a0f441ef8d5d10de01f47ca887480fb1b2c41780330f7a049c1b3803d06a61a9c354807d10be0b94049809b0faa069428f892c80fb3eb401e87430dde1b2c3628405041a20bc01987bd07a20f7c6ae89f509b6145c4638d4508aa30f201ec02d1f5a1b34362803d173a1f94162807d10461d2432e82c30c062ec47698b210f4d01f6366803d06fa207c03e808d10490df6366803d00fa20941ad881d087e0df21f5c49507d6007c08a443f8d9a00f47d68b9d00661ecc01687e5058a17fc2c28b5703360cec03e88250d4e13442298a1d15fe02b405087cb000e0d944878a24858b1b3401e843f058a207a21fc6cd007a01f4780881d0d8a3eb45ce80330f6600b43f28853102e209435386a90972292440c882309a2197430182b905c63df438181cf0f96189c46f869e858b1b3401e807d1e0200b43f288250b0a17fc49c403d887e01f47d680330d4e1b14202820d007a0e24197831d063e035c3c686bb0f8a1f0456f835b14921f0a01ec405041a10fc362803d01ae0ccc5eb8aaf06460b6443c403d880a083421f807d1f5a00cc35386a90d8a1f1401e84c70f8229243e1865d0c06372c2e785cb1a36172435b86bf092e2d741c782c505c61c0c12d81cf0c4e1c9413444978e7e125c19344c780fa00cc3e287bf0e62171454787ba804b0fa40328024887f01f40168fad0d9600cc35386c50f7a21d43f78333041a10fc1c4831f147a1aec07584c7149221ba21fc6cb005a1fbc106807d10ea00cc3de8fad0d4e1b14417836107a20f7c6ae8ae310dd049e01986cb024e1ef203ec07d0d9a1b147d68b9d005a1f9445d882300661ecc4298817103a10fc236881e91771bbc32e86030e8237045118ed316423af434e443f8bda10fa429c4d707ba00ec3028af3186e102420a84130a8e28b2236c5850bfe26aa03ecfad18420f1c6108fad0d8a11b406b807d080a0ccc1068aaf06460b644294879866608347d68853800e1eae6008b5c8bef035c2688d75000d03ae35f820d01d62462202c02d0fd101f6610846d01ae00b47d68bd713321f9c3fb87f1080a1fcc2f4807d0fd610fe2628a8a80fb035c6c48bd7005a3eb436289a909ae284c6f98c6117461b043f680070a62152419384bb0062084c02e807d12621f1a202c02d1f5a266406b8bd70fee1b142fb87ed097610143f585f315150f4601d8605133a053e0e78a0e824f1b2c01687ef041a0ccc7d686c517ae29d406780d3000e3004505402d87a2053c0168fad024e1b340198b9d0f66209426a81b116ea304a1e8c02d1f5a0e2401986cb024e053c3a586c51c2e0f441988f3e87a31d2c21f8389043a1ef43e284130a82277439d866511ee1eac5894127829e1b344298127103a20941ad8a8f10320d6c5ce84d112d9049e429802d1f5a1b141c4833110f2049c06b8eb1063a25ec35d86c103ee2b7c5098d970d520b940498115003e2a0411341279f5a00b41c488530662053c36586c510ea049c35d86f50dee3ac469e831f0826033c53481ad0422001c45d885f07a227ca45dc6cb0d522dd445d8e1f0fa9049e365814f10ea21b443c86a7024e2fbc42f41278d96053c43a86a710f21aa40168fad098e2924437858510da0e2442986c515f20f7c172809305c61c140e784fd0a06232c3ea892b03463cf40a88127116d21e67d6802d0712214c0a786cb0d8a28f406b8eb10d76214c365802d029e3eb41c48331147a1b1406b8eb10d82284c4bd893d146e2eac1db8297063a07dc56f8d9711de08940e882df10f22764443493d81ae134452e48ef805a3eb456f88530d96053c1c48331147a1b1406b8eb10d82284c6cb897b076e0a5c18e81f70bee28dc5d5822505be119a2fbc4d10bed214e0a7821d00661aa43e2835b10a62f3c398c0330f7e1a9c3988bbb1f59214e0198fad005a1b343d9814f0f8a0d6c3df86a715be1f0c52487c10b8a1cc65f787ba8b8b161401986cd0f661b2c3de86a70d521b1422986c305b60b64172800701260f546c5848285c300642d6414f829e3eb401687450dde37a410e86cd0d8a0b841e3895f103e17bc0e8893d10322dec04d87cb18a6166440b862707ba1c5c4538c2b1e6227d21e3c33110a50b860a78fad005a1d1437786cd00661b143d9838905c1053e7d6802d0e8a1bbc3658033173a1ef41988dc6805b00cc016846d029e13543db414f829e20a21beca8f1031053e421802d06a6053c610846d09a2310441f414f9ea211b401686cd0066053c3d9881d09a22e1440c414f8b263eb437786fb06a611b401684a50d521b140a784d109ae1cc417181cf06fa3d5455c89fb10cd0df64218a8b1079053e2c28fad0dde0d4c01686a905c6073c3238cf70b5e139c23a8ca0805b3eb436686cb0d8e1aa43628c21005a0df441788130a823aec06b896909361b0435c845308b226442e2882d120e0e445ae813111de0f1c41c8b7511760b942bd87cd012601c40a743c78a8221ec33183c691df23cc3a188ee86fb1b34610837d005a23cc40a86c51f5a11b42a080d712d2126c36086b9031a17141b3898110912646332838f0e7d24ae7198ead0825232e2c289f50c6a08442d783d51256) (ReplayFast.packedGroup 6 0x134441f884d092e27ee783884a93eb14045c84497892e20a24eac1950299274638a87130c721d6a24bc843109a125c06b893e9353083c1298bec892f125c421406180c21df24c4c6ed059e0d4c7a58ca902b21df41b78067073d125e4268497127f129449e485786de215a461c6af021d215e637883b900a217c3768f4b11861c82346c6390c0e16aa24bc0090dca134426b83e1092e1a3435d86c105b2128c440883b063a085c02d854d0a26043a41dc53106ce1f5e37687208d1b134444086e5092e0c8c0048321051e085c0e581bf1d36135c1f0839702f2128c35c8558892f002426b83e109a21b940858111092e1b0416d82d909462204501883b0299125e26888810fae0444085800909ae0f84372868d092e0c9c0df81c703961562346c6b90de224fa2acc6c308b2313c38a871104ce229c3ad868d0c49125e21d86e506ce0c443b9855910ae26241cb817902e2128c24b86bd0f21262614582851bfa099c35e8619127f128c501849691af191c5d74857838a07041318715114e215c31247d789a21f5c440c4c70f92235c3e947d78216002426b83e10876044408586e50fae20ee02680068faf1dcc7ba832700b6085a3b9cf7502e2053207dc36316490026004877301f63c6a3b9c32d092219dc78d476f86c6304233bc09f015e001a18ac0c11991002600483330cee1ff441d8831062a1f3438e84d109ae20b454e882a862b19dc418883b00120ccc18a871d905e1bb438e46778cee201c440876f0fae270c16786ed06de3d2c58b8135069d1dbe33b8881100e0024072813313121dcc3b783df020621f416786ed06de3d2c1c089a88edf0ccc10680d7155e2f5c2488367000e0e84054802f1b4d19de004876f1022232c199820d0dc6129406b84d7155e124440080070cee174c3018a8b10190c56199820d01ae2abc5eb8491062a001a3b7c00906a621343b7877798de210238ec533041a1b8c4e8871d06ce193c18f86bf127d1dce199820d0dc600ec302899d0496073c14b82e3073e0b2c54a476f8666083437180d7155e2f5c191849106ce0b2c1d082e502fa024c3b6c115005e001a18ac1e5015200bc18a824280130024414450781921dcc3bb876f0eda3b243748506892b040424a40098012210a4ddc17f03121daa4d4c159073e019c3be498986a6201a004c009131221324c8c3791aa12626252897b89ae25b67328840927b3a7c42049398a0624ae1b18b50801300244958811125b131c3e4492b91ae213441f84d1120f23bc47bc18b1e9523be63787d491af379c3e748539942214c463c41d0cf9043e46387128013043c004873111de235c40848ef909a20fc26888df91be2d441b78f4b0aae2d1246fcc6f10e9235e40184d1119731bc4024009821e20fc056852511ae232c37186bb0de610fc0048a6902a1235e08888cb009f149405681570de21bcc0278ad91c6610841ed48cb8a4a24ec463c7150c821d6a087c10f1099230e2ab846291770d4c43d87e88ea71534251410f88c2138406b810f02160274054800709231b8c70a410f821e1d4a1f5c7e306c21fe2087c3eb0222118427080d70dc6043c2c682d9042236241b385590d8612442e888578c9e1bb438f4559800a1bc43798ebf092d043e1f5811108c2138406b86e3021e0b6c22d837d012204a4209852714f9043e25283eb0222118427086e30d8a1fa442b85590d7e0b2c003810f1002173c1b789ff073e093c14b804d0c8209aa087c6fb08c221ec17181cf021e19f43ad85cf1f3115662308879178a21ec40086ed06de1c841d0855907cd21ee1678f0a90f31614361845918e21c4438a875b0a4e19f242bc007009f1bcc37884130a4e013c0ab485399621d6c4af478d8306157a3a9c7250e630d5c479880e8e4b348442543eb88c2138406b86e300121b041f586c586a61ffa354ce990e291a9e1a987e287d71fa441e84a508c213842fc86ed06de1c841d085310ab205f41f584a28cfb32c431c83d900362ae22e7c75b0e261c44289862719be31c44048cdb11090026371843f06460c8408a8213072e015c0b88008801b015c0b58115001a0102081c333041a1b8c30185cd0d7e0c8c7318103148d10fe080843e8b9702742e2c0a9000d131e1b78778821f013c1e9801d0b5e043c211815687af055c00e852707ad12e637682cf06a60dbc1a74497914e054224ac111087f06844be443b88b6036c0488a031ba5101616d845b01b610ec04843d186560834169858d03b23ada1bec6f11aed0b162c68988831b2cc424d817302da0532093c0a70176001a046c74111ad01f64ae811b0162246401ec9bb000d00b601688568067024c58b402d8d9a00cc3628fad005a00f403e8b9d0f661f942a084d510a6049c411808d06761d2c0d88c130b02105c6b3844e824f13542a0865d0c061d1c0c6867d11861cec35c828f146a0172046c6cd00fa204c3628fad173a00cc3d9803d0a821aa4337808d024e20643a9874310f60d4c17286650136241c3e5851f1d5d049e03e86cd011a207c3628fad173a00cc3d9802d0fca214c01e84d508a6049c4128f011f29049e37787431f150236366807d10261b147d68b9d00661ecc01687e5007a16142ff835316ae241c0468939104902362a0874310f62ba4757866317fd01f601e8fad0d8a1014106807d0a82308406b833309aa)) (q (ReplayFast.packedGroup 6 0xccc00480450062171438e403181f200c4392882e90f302c400347258a6612bc2444031906a0ccc00486e50e4a00c41f083330dca035c004803b023a222c0fb887b0eef2a8c41945f78bfe38144ce4045801203e402287770b8b0834371833301ae2abc5eb898b01be001a203c8631012379c3ec4031866600c404e85c4841f00ec1e4860b080d011602286e50eed0116022896d095e2102022c0f90666220406b800910f200ec08e888b03ee01144c585f71546083a445c88b0639220607c887900760ccc00488810b8a1dda022c0f90012011443c88df07c6211401d83330c1624dc2048407079a001c48c80cf023a01ec4be48df80760ccc00480d7131621ec3ec85f71012379c43145f781ae114c4ae85f690f70ccc01d80d7023a222c199803b01ae0474190831d0d822464104849d148a38f2022c0f9001221e402288448b8b0ccc06b803113161712022c333007622043058937000e21ec05483e31bbe0112440c0cf013a046a43dc5cb006121e600480f906660f84392877690a7161c31243958dda0e5241dcaef0239202e14f8c5c8e4b035c6bd40f9908603e441445cf849e0732202c0ad08c9083e54e886481f303e410780ad06de0fc63bc87ce841f03e4049883f0976119a07cc7e91e36131c3e780f91196083c39888de841f03e40048465114625b207cc00901f21cc4392820f107d0c3e262883c841f114c6d18b51109503e600489d7107e12ec00480d7061e03e20c6c20f12bd03e644080d70dca03e4004818d10161bb41b787210a622e8c1f888010b9e1904354418d91021b94004840501ae03e41a9884707e220ec4ca83dd17460634741804d1b12001a41dc87910f50fc635c86e7093a14c4645420f90a61d6a07cc84301f220a2018c6e501ae35ec496811b00620f8207cc20f01f200241f88093016602c441d8c6f162e201241dc6e501ae114c48c8d9506410fc610780f90b66002441d83f113c61cc446f87fe9077083c23080f90b6600241f889e31076232a42bc3c90c0e1002107c20f01f22a3c4518a5b10ad2a3e52d80d70dca2204054891900660c8c3f181f70bca16e215bc87515be1f52107c0f9041e278c2d9800918de220415b8804841f03e441f82dd0b66002425d820f10ae0ade06b82b7125a046c018c031123124b637280d7120f046c08c807312f903e607c88288ab31494618871481f303e419685590066200c056892c8ab303e419685b3001215644018c6f100a0fc606b83f08ab303e42ac88f3001220fc46f80d70b660fc22acc0f90012156406b883b907e1194483455981f216cc004883f08ca241c1f8c6e5126a114c1f0849d08fe120427483f10a9a05b408b44658a4a30c4087410d80d6158207cc829021a03e4049832d0b66002425d80330dda0dbc63787211de6201429886e5093a1ae44ec8465101e13f47a6410d821a20a21fbc83911e63482086c4bb18de0cb4230810d06de20ea086c32d021a1ffa187c6e50d822a3c24e410d865a0434107c461110104361fb80090b660adc57480311232083c086814f0dca101406b830f0b661b9406b8f0700b6002415b832703ee085c74d81cb0ab20fc42d688451547175c2dc45598dca2a8455184591642283c2ac87f903a2221a187c6e5061e0c440bc849d0d7a001c0e68257189201443b9420f801216cc15b8ae9006204340a786e5080a035c4138919000e083c1938dfd0d7a2c24501854d09d20542590cef50b550fde00485b3056e1b9406b8ae907ee2a8424d86c11d060c9c0fb8b138ba616e2574c00901ae2ba408b42b781ae1b941f08aa11662126c360805b00ae06547418117064e383c020400980122132154c1d704860aa415b805c911705ac445839695ff0d541a987c895f3001c01788f705520794104824292f722b417940098012210a022c3cd008a38e45118e3c892f0274003443f8a02118a01ec8ad05f50026004849706663c6c4ba86768013125c1998009094a00f43fe8af90a6214cc41786e501ae134426b898b105a0f842518dd30d82001c4bd843e95f300f42528af90182035c247882e95f300f43fe84a515fe134457c882c95ff12244174af9892e0ccc372898b0fae0d9c18e832104120b6c00388f71bce1f3247bc02f01522b8c08a819500b910fe6f287cc807b00f406b876d0a66210201ec03d087e135c26e8c6f10bd10fe01e876d087e14cc47b8840887f1db4299853100120f8424b884106661b94251898b0d82172c21f48f789a2200c47b87d295d305f47a54ae3806a068408a4add832a2b7256fc3630a022d424bdc0a9087d00f6252897b007910ee4dc831c807b002424b84a5007a10ec04984650a022c5c3e4443b8012118427080d70dca0f8454a843a95b3369c1d0443b892e0ccc23084e101ae1b941908323051e081400483e10876001c017811502d60e5a54ec80b1bce1f6a01ec46109c2035c1998a9d013a02a470686e500792a7623084e101ae1b941f0843f152b1b042518a8f8a621db63768c8a887f035c3728333064610fc21d82050ed92a062ab83a0892f125c53ec32d05a6297617a8a5b813e02bc523c9a7000d28d631e87a104dd28b61b08e06944b0a2474d44979052125c4214a0b873e0e8414e877c892f125c2528a0b102228947328804944b203c268880314270d5c6904a0b909a282c252896c9417) (ReplayFast.packedGroup 6 0x16d2245c48b11960072245c48b0ffd156e29a878c891712ec49e804f06ea156c4c884fd1186043c35c86e70915264625d8462913b255c44e87fc8ab70074465855b0ffd24fe0558c4b0079238e055833911c60bec0f4892691c70ce4471455b907e20a449f84d7009e129400e8991141e20f41ba884508c6119c2f682df0ab60e824c8c64703ce3a646c187170c121d6a4bdc1e71c85240e19c809f08b6034408d803b1845237e3fd88cb8672227645a81e31e66249a441c7cb1106312c45648838f96312c76e401d803a210a43cc3531b7514b60508878895b14cc2568df689172d243d4401d803a20a21cacd5b0e4106365d4884a803b00241ca801d031911960c583f186c60e820c6c18d07e212bc49e43f1919621d21ebc80f12f620120c6c82510360dbc527401d87ae0dd41ca848b031a00743ff83f1016611921f8c77911dd0f5e1ca800911750e56245818d003a114c1f883950ff2220c3f1439587e20634245801d0012114c44e837511160e54099818b1272203c44680b30dc211fc24084fd0a5a107420984e9093212741ee80c110b617e43cc88911a560c0c1d18c87110d0e5646f839511961f7a1cac9e30166114c445837513220e5472980b308a611fc28881ef009a240c1eb8a0313aa15321cac99507ba0e524f1c0b308a628740f88abf17f224924c8c8cb1119237e40788cb86ae228a44ec453104a1fec441c0b308fe13f41ab8b508bcf143c719448b831a002444188cb1322179c23080e51e02209440d889d1b5228b4299848a9197220c027837511963c8447748cb803a10140c644278a4a109a441c00905ba063400e83f111061f941f587f911471ba41ba8b51150234c2441c4531106179e1ba85e71095220e7808825145a1f2c0568b7108fd0fc600e818d0012275c1f8881490e30f342d84865815e323a41ac62f18791e2e0fd85e50b7506360c688288d1b09cc13b84c79a7e0c120c6c4c70f9e0634451893c831b06343f443d78d6a0b2c3608b4f060d0636027818d003a0f5a1cac0c1072919f64d78ea887af02ac1eb86e111be27e429880c1135e1274360845b1042001a1ebc88b108d06363f4804f031a232c1ba8834831b06341eb87ed0fc63c1c3fc43d7831a013c1ba867d07ae203c3988d208cfb200c2f3886887af0dd4441418d831a1fa21cac6e106060c1c0fb86ab13fa1c7c298864f1e3906360278865111600240c683d7108d06361ba867d0bf206343c585270c8a1b842c289d10e2e1b9c3ad871f0bf6193c1ca467d86ea21c20c6c5f90f1619f40c643d787ba1b842fe858514120f5c346499d8d6a39ba00ec01d1085258e14e8189074520c62fe85851359007600e8828900f0dd43bc401d803a013c1f8c37507e1013e0048814803b00240728133003a13444ce881d0fe220c44368375009e21fc5a2853706ae0dec505404f933a20c43f8801d026603940278963100d2676283801c93231f943f787f912f714cc699450789a224fa245cb510916264428349638a4a2b9435d810e92bb1b9c087442793a231ec35c86f31cd9013e29280ad09ba0444027871502ae24ec4e884270eb618bc5d98937802a0f6a45dcc6f1035179e1b08daa803b179c41887f1003a04cc07288bb100f262440345e78fd2002449b881306fe179a49bc36f0bcf00742f388bb8156225e17a82fb03de249a2f3c8290bce135c49f45e7801220542f387ff110723cc6d54871906a20022f3c5e710cb22ec3ff45e78bce138437080090b0a06342fd8cb10c7219f42d584151ba21b9c38f864f03be2e020c6c75b0c8e063438b8527139520d61a98daa8bcf1294004883507ca135c74f85e710e120d64828009102a1e2e44b8846803b007442143d78b9a171c0df8d0280d301a43be43958b9209460fb8c388227073c2cd401d803a20a2086c0670219007600e87e8820b0dd440a401d803a129474f401d86de0e54004833d020a002412886b505961afc00e881b09c20c1437681f70e3e193c70c401d85da044c088810b09ae249c00e804d07ad094617682d505ae1afc0898111021609442fe8a63000d094616a82d70d76063400e8006820b002419e8841102a041408580e504a100760268157029a00742778b7c84a30be441081dd11be14d4003845b0122048416886ed13f20dec1a880cb0f160942410c1ef05f10e562528e6500120cf40828111021612941ca883510e2219441084d707c2241449b8abf1106257435782f9039e1674231862709fa13fc38a888c92bb118c27e84ff02a2223450184a305f21ae40e78dea926f1ad436084a30a62237e3768d30872b00241ca85e78bce135c40d87ef1117179444b45e7902e1fac4828896872b0024082810b094a0f9427083e111be002419e8395111624dc35a85e6926f2a542f3439580120cf41ca86b5157d237e409888f0fcd222e3f687f30bc6166c2ec8463039e189c27e84ff12b21fe22f3c5e71116225e0fd85b89117207c6c38986872b0dbc55f86c1072a128a440ce530036120243dc1e5000d0026004884c8e4b033c0034183830632aa2e2c2d3066603e42e2871c81f300ec01780b305ee07640f580319e6a394a004c0f9001200c4169833312c600bc1998e348e3b02cc17b8e93112d002600480f9066600c42e282d312f5171604f80cf023500c60188842808b284c407403181f2))) (q (q (ReplayFast.packedGroup 6 0x2a3e2fd8f76950f06b47514a738b1229ca3d4c02d0f512a060168b9a8f3b1b943ce448b8aa6122a398c3990e6129de36e8b9294cb1b6c5d242c58dc60b12509c5931ea9282616a8ef6926f108449b428985123cc2501c3330ba6226c59f8750844f17d411340dd81ba01724fdc2a103120e924cec185012e03b20eac1d510951e0626f8780901717746c641ff83fe30e20eac80b03aa08741b7853986ae14de374871f00c6154c29b839f04ee14e229bc6e9168a1c7c1cf83a10a6e2672405c36f06ae1ba438f8a130e051e0601d8a0286f31fec19c89fa83ab07541bc87f919b622421bcc1d506f221223abc55304010de61b78e010fd107560ea884a86ef2e0c43a422389fa2e0a0eac1d510910806504872083ab1fa440586e914ca1c641cc875700c6154c14f8a81098617d40ea8c430e420e7c0be853119fa29da0eac5f50986164c14f837506ee0de45438223044e08a40ea87810401088e14f822319fa19fa543c0e508c23dfc5a8817d1dc12a0638c83990eae0dbc374829f0bea018c621872102fa14c453b86291089202e374880b0fc61ebc1b7876f0f8e1c7c79d87e506ae3d043398a0694ef2f4433f84fd18b5202e1ab880a94cb32244244a598dca296252dc64714ca26aa52ac6fb1f361bc437984130a3629da522c64113ee295438b4a2d82be1df213cc7df014609e2509c673073d088e01080230445282668e83a102be282a4ebc0c101ae275c43a40d981b20494048410389aa0f7c0814a03834a02ac08f49fb8dd2078c784890b0f95279e01a811e927f1ba438f47db8dd2242c49f87da93c70b4c26a86e501ae24b44c5867693b30b4c45a490b86c6242a253c4a7091116ee24485e30e3616ea4ebc4a7091927463718acc933b019c13b88b880c7018c42147979872324438f410f83c2279a031c719073211843cb87ff13a21c641cc80631426267442584bd039e0be435d846309fa043a4e8c99d012612f4233499d8e320e644ce414b8296144c4538c4f04ae09b213cc2790fbd2576412832b0ff1005600a83d880c71c641cc846100c524ee56882f291bb07cc51a47a38c7a1a923cec45b01b61272031c36f00c5156e01185f90451018e00480630ab6239c3b4c3571095156e58687c4884b2f742128bc9051a23aa2aac52711b9018e03188428a6b0cac662443385a60cac17a406386de018a202c2d3053b0cac45a4063933a018c3ad893b080903ce3788c3c80c7275c14e8433133a063c1d184fd043a19bc25e86ed0e421c7c29a82771172018c0798093021e1aec0f182f888672674202c4bd08c50a7614e87e887071bb43b488b8853b26740c784bd13ae00241d18299053a156c27e8555070614c4299895d080a19bc37d871f0a6a01543d187670f3a278a202c9d10d6e1ae4357840509ce21446958fa6870719bc2b084330f260e0c3b34555801226742ad87d70aaa008c25e85f907d9257627e895c8ab7063c1d1829d053212f4337855b0abe158c3b3879308661bb40c783a308520f9401184e713b21bb414e829900aa1e8c3b3879d0cde1bec38f89e3908a19543158b9e93b314cc0c783a3052e18e44208531031e12f438f864f0d3e17ec1f08c150935275e3cb87fe93ab1c2c091499d80121eda49dc4fd14f5240e13d85b691df193c34f47298b0a03ac39448dd8c8a1c523cbc7971051231e0fb801f048d230e66b88c71961228e2c385aa90c3149c3dfc64b0e291e5e00487970f7e323443047978012122c38ec83f150e1eda245c4c917421eea213c3c916063cdc24044058c0e23c21fbc0b112e10026004884c87af1ba40c6c2cd0d5903ee1d0806704ee324c3be40098012210a022c2d7013e0bda01ec5870f2d007622a8d72801320a4022801d0a0e002401e80fb101e1fec4518357101d03ee004803d01f32054027c2cd031900f620280450166007419c83d70012013c245803d06ea03e401d8a29023d03e62028045003a0f5c07c8009009e122c01e83f7084e23ba07cc3390166114c4eb847f0a1e03e446189030e3a1ad416a899d093a001c07e81e91ae203ec12183e10b82093238ec3390e39230e0b6854c81f30ce4059811f023200bc07c80d1124900f61b786ed18c602cc376833906de1c84298890300791016004801d008a013c1eb848b0ff60dd420288dd0f91101602283d70809122e245850781660ce4765448b880a0d543e4442783160dd41d043f78a4a02b419c842709160bec17a83f70eb50f5e022801d009e134400488bb06ea31bc1eb448b8a4a02b449d87170d721bcc3788c1d08250fde0f486bb156637441ed43d7900a238c3ea818b07420ade1aa87d48373351c6bc404f8372013c0228f23080a1f3a0dcc507008b0074004848b008a2064416886912721f4c451836111c6200a07dc11f1bbe01e40dc40458916007400480fb008a20e44ea83d6808b0adc1fb84bb127a27ec022833903c6280c17d803b012627643ef80ab05f6046c0ec81e901a2001a07dc813104a1ba446180fb0f95230e4618824856f0fdc15b49d5971622721fbc50113210ade15b83d78f9a0fdc4ab893f0ff90ade4ea84a513f6278c74f83d711c60ada4f1c4d713c6280e02281e305f6024c05587df0fa213fc54c49e3867201124eac813104a1f2c461c8c31e0e24fc3fd48c386723c1c3fd448b907e122c414478d8bae) (ReplayFast.packedGroup 6 0xa3c02a8673109104ee3a68a0280ab2e2c07d828f0df61b1c2f7815f12c60a6462a813b0e3e1c8c3558307060a058c0fc80550f3e18ac2cb413b82761b1c2f7896302be1aac18281f90caa1e943af817f190e0e8a09dc64f0d8e04ec0af87210a6221243a68a4509be110c2c0857902fa142c1d1829707a10a660af89e310450a3e46f828f1096154c1ab86c71a3a0e841b88a0a851f237c2a98b91104904ee36385ef12c6057c25f8139053204ec3558c87060904ee36385ef0e3e1c8432a87a50ebe058c643830281f703ec5c5815f0f86278c3e286c702be14e207dc15f0f862e2c4f186c71716154c3e286e912161f5a006c84501f600341b78b8b051e04ec21a86738e9a280c3e7443581360d7c6ec8673107904ee3a68435027619d41968f3b13b21f1a09dc43514fa1f8c09d88010886268a09dc13b06aa0e8209dc4bf0fc60ccc0be813b100a135406b8aab023110d63a6843514fa19d650187c8886b19d43688553100212fc09c8355053212fc4b185ef02be0e840bf843507cd04ee57a813b170504e61cf8139074519d633a86d186aa19ca33aca45065a0b4c79682f28ce7110c26f874d073e0e8414b817d138a160428585310e46193c1e8c8350d410a3e0af884883ab0cb452e40fb801a2e2c0af89e30f8500361e88b930d8e0dbc5c5855307320034479839f0dda03ec38f410384ee28b2006c6c703aa2e2c2a9877f065a19cc33a800d0fbe1fe444686ed0da21e0410686030e3e0f7c718400d865a0b4c38c83990fb61b8c48489d702063aac0d280cf1a7604641908729051e137c00683968eff203c3988200854b1c7c1cf83a104ee019c6498193854a1dfc0c943d197263d245cd871907320b4c19686730cea1dbc44687f90e520f440678b9d952a001a5cdc76f101d2e4e5c087c506de2e2c2a98b9186ae080637486c702be080429b4b8b8d8e1c641cc800900c61eea5c2c03b13412e063b787c496fb0b4c1968a96924312c44904b7b83c60d0a1f8c18507e12dc6468871296cb0f0c23e4b5785a22bb2077cc7301dd2d3e49b8482886b1d9c3c98434969318ec2d445e1812a2c5a2efc5df0bc21faa3cbc6d30f2d2d0e0fb8d9096572cac23f43958dda0e544fc4b3f926e1212598cf6d1c552cae7b68e7c96131acc6a449a38c1a268a316c5870c590fde1e4860b131e0fdc69c4b0381622caa579c3d50162121252dc01b000d280e3208f2693db313c38a49e9807600bc72949d787321c6448482fa82070b4c3e381030e52377401783d10e492426055809f015e1f1c1e880068fb71f6c3fa48e9815e07d417b47d786ae080233ac6c700c619d433986ed12121f5c3fc87df0da202ac0d2878110ea216c25485e313ae23a408a47d78ce61f5a4c4c5e30bae2152484c90b13b21fe2339c7690dda237c363867291bf1bb4485884a8ceb1f1433a87d786ae1b1c0af836f0a6d19d636383570dd2242c339c0630aa60dbc100426190ea035c3e2415f82be098404c87d684c309843ff416182c20332130c6c704c21f5c049843307271bb4110426191be1b1c0af80630726098437d80e508c20e643e3851f06de1bb467a87d70e3e05f404983a3196a19cc33a81cf03e216743f948df98f2057a404c8450bd2166a3ebca7102bd1ca619586e31c811a9e19584c705e60bd44ba80db0ca7005c00344c7865627b21c9c15f01ca11841b784c3188605f474c8f3887030be414ac2e11211098633781ff8d8e07520afc6c70702018c1b783930aa607fc0af8353073e0e8415083710ef9057e1b7815f00c6154c0ff82950f6e098447187fe872709841b780630aa61ca40ff87b70dda0e043908a2d06a61fec19c888284c319bc0ea836f00c6154c39481ff02be0a543db81a50a3e1c641cc83930fca1bb41688c3907021c8438f81f7145a193c35380ab02ae05444d78b43009a0484003835117f204941278260852b0e643d687c70dda1c841c08a2d11961e1a0afc1ff00c6154c337836f03aa118414f815f0bea131c1d1817d06e201a4030867f0452189c0e782950ca6336c3ff478793861f22329c7cf0a3e02ac4ac429593d23ce2130c261052a01720afc29f03fe1ca403185530cde0dbc0ea87cb0f66147c2fa86ed0e420e044c483a302be1fec0348061015619fc1148627039e25621b8c15b19261aac18341ff86aa194c1b783a106e21f5c32989bb0f0e32240ff47d786de0a7c1aa839e8ca71ca41b787b306aa0e7c14f87e50fae237a263c65303f2131a3ebc35f01361ca446988148e531ca4031855306de20241a9839f053628b43eb48098f6e29f43ff47298f6e2bcc199866f03aa0d541b7806307320e7c14b88090ba6280c0f38a5b049a1ca401d8b6490133d2433784050dda1c7c779864f0ce61b8c10689290b2e2022579c7b706aa0dbc1cf866f14fa3d2477d4a2d87420e7c0338a2c8f171b5c3c547298dc61ca2572c6e315c9176e36b85da92cf1b7c4b34ad18c0a2b42574c74f1ac1235e0ef88d68e5317fc3944a55843a3b9a522c74d14a9278e3a68a448207137c08146d1865a278a1ebc6cf094105d636883d6801b05d400643d18dc60f42572c5ff17d522a60f68e6a8bb7176c4544adf8dc62f2a56bc42315ad294636f8a5095a3135c5794acd8e923b1206cc2db01b1129e36a84a6953b13746b84a998daa399a54ac3391d25)) (q (ReplayFast.packedGroup 6 0x3a40c782879efe1fa2074c7f10c563be407441cb80c60d9c55883030dbe0d8442441c5924e0bbc32a4161842e00140e586c309e2117a0a5c95d1275052637a86f70826224436f86cb088214d4298854516c20b4c2608326828b224436f848708c20dc4220805900ae06a422487390e6e385c298865b0cba104c28e8049185e138c1008cc901820c9c10b81cb000a396a078c369104900a6261836906ce19cc0148805103603c443981450faa06147bf84050fdd0516078887300c60b4c0a0886d031e3dfc14e87ee82831d0c65f40f180c61b7c55887410e721cdc298865b06c21f54078893110d903c63a08e17082618fc28d899a805319cc3ff836700c62ac44ef836906da0dac0a0802901df063c421402986ce051416980631562277c1528f7f01de18ac01481490f8d00a67bf814b09fa1e641d282a1019a00a4078414b9efe018c55884610732039467a87150c4e052c4308ca10c6e104c3f9854708b213ec77e828e829717742f487f50fe61554319858519da104a0a2c0631562277c230881d028a1f2c0a4c097031e2b2c07682a102c210d20a2c9df103a063c7bf87e50266220c0a286c1124e0bb41778149114e0e9414b86371d99052636e80e50e2a192c31b84130a8e13ec49189690946139c1fa83ef19c105164ef881d031e3dfc3f28145114e0e9414b81810c6e078c1338bf904ae001a0a2c13313be20740c78f7f0fca19bc36e80e50e2a192c31b84130a8e29dc22c8ced09f604a449188ad12d2128c17c84e70b860fcc1fa8cc70cce072c143824682830d9c0318ab10282063c0f4414186ce0dac1b4868d01de018c55889df054a11841cc80e5028a06dc67a84fd0d1a03bc0318ab108c205243a087dd0fee025c64e814102c226720a4c9df0dba3bb45ef852a828b0b4c0a485130a8e11646768cf509f6051409482f9038a0604003414990c20b4c36e8413074a052406d8c4f0302052c38a4149852e313c0c087150296028c22d86c30122188c0a4414b800e2b1c0a589ae86c31d046e88dd50e6e2f7c1b041e993be1b74657837910f903be16986dd098e0cac53a80c101b6001c0f480ef05ed1a360318ab113be1b74411881d0e82063c70d87388ceb1f7c28e887e8ce70a9442546559b1e013402c805b03763dd2315cf7f0fe110d6280814086f31ce439b8eed0a8e0d8632d8412854b0a941b08be0854b1ffc1c182a50dce1aec1bc830306ae0a7423080e50e0a13f43f48f3902fa3dfa1bcc3790c56212415283670dea1bdc2098655086a33343e74435887a0d5c21a87470d761bd437386af08c2039428e85350a62151439684c1064e030466487ef1e7205f438186270d420a5c1d244c194d6130221ac6bb0dea1bdc3738461073203941958e4f0e0a1c0c27e86270ce610d421e8412886b1d1c39d84350afe15e45f181b5142a138c3068c2c8ce715143968a231b7d195637a86f70826130c3b085370f9d18ae3158369104518ae15286f50dee1b9c1b3874706ae0da4209843d199a1f2c38185350c4e151439685398f421a8229bc7470a8214d621e851d0869130632187a11db510d639d857f0cc222ba1e8c8af0a3a2382152c2a50707018c42642a586ce0c0c1ab86eb06d60db407382a486f31bac1ab82a59a4a1c12073c0e70dd60d5c16984c31092292442281f11559039e37583570dbe0b4c23080e50e8e0dc44ee87390e6e385c298865b199a1c1427e82a5074a05f479c8c2f09c6039c3ea87c70a6a3322073c17d08920de466480e718ad0de602b84130fde012410042a588c20a940d487ce854b017c33782a486e31d1c39c87370a8a3ea21afc6eb04410c0e1b488148403288c10042778d9612220c0c0b5104104ee19582fa81df024c07640e981ce03a42fa80ee80c704ec031884a827704ec363836f074206040be839f00ce057c23080e50dd22d4438f84fd04ee0a9679c88b880c704ec363806306de0e7c0af821d0742019c0c0838280c704ec363806302be118437d80e506de31e41d0817d19ea147c28d87dd139627da09dc3550d8e018c0af813b0fba0d5c4f187de82771b1c031815f0ed204ec424428f828a32d2100c03900fd06261b1818883f305f4260417f87d6182431e81e7057209bc5e180158842005207dc15f10922e2c006817f01f5064e6b685aa81f7212c3b780fb06de064a07dcb8b0aa60dbc07d41938dd21b1c3ab8b8a81f71ba40af876f01f5040e0af800d17161f0c08189eb02ff18e452b410382be1f0c5c589e31716154c3e28b8106de080207dc6c70549015619c860d1709003641f800d00aa1f640af8885171604ec0068b8b00aa0dbc4438357020501560af800d110a2e2c3b789e3110d0036006815f06de2e2c07d8055051e05fc0c989e303f21f74471829986a620320fcc2990fed064e0bf81f906de003402a8b8b0aa61b1c0af839f0742019c0c983710d562d043be42998e9a280c3e3417f86aa07e41b7800d00aa057c0bf428f83f20dbc006805501f62e2c147829906061fe43ef88e30e610c0e1ab82999096040e2a981028327019c38f8c9304ee064a081c6e90d8e2d1438f8103073d0a3e0af835502fd06261af880e82ff1b1c1cf83a1031205fc34688b883f30dbc006805501f6057c5c5882303f219cc41287e502be1b1c1cc85371e020de20fcc76f0532209202acb8b02be) (q (ReplayFast.packedGroup 6 0x84c423420b8416211a2e0c5c1108d081e10388468423084442343dd87ba211a32fc65f108d16fe2df88468ccb199442346638cc6211a32cc659108d16362c68846841b083442346db8db6211a370c6e1108d180e30188468bff17fc42346058c0a211a308c5b30c211b8e37188468bfb17f442346018c02211a441c5b311f908662d98218842f16cc10b46678b66199a10dc5b3043517462e888468b93172442345cd8b9a211a2e3c5c7108d21fe2d9889a8cbb1974423466b8b6619aa2dec5bd108d16462d985908b17162c42345858b0a211a1f1c5b307c519b62d9866c8c1f16cc30743e18b660f8243ec8ab108d17ee2fd88468c2716cc309487186ce0ee2436c2c30c121a92430c3bd07760ad41a0482186b22e2240ec41b089d1fde06289f88feb07c42c38c268fe31aec38940fb804203ea3edc365170d1f5e04186228f4b0d7446247a381361a32030c06107491e7e01d80d70ef6260c0cd479b86620edc14b88b701a60454577831c8f271bac52447818dca2dca00ec01d13d91dfe0f389b28203066c0808982841f1374107477d80760cec126477b89ae2d6a3b7ce3311ad1da619782c30e92305c36f8a4b03363b5c4b34761805e38ea031c20500c51d7e4e587108eaf114c268847e8ac31d2415e85608e5b181c4f8459d9b0e16722b0c3bd1b92198434e86a10e7614c42148699171e1582391c4fd166d1b4627e862717a10a5617d82f30d7e0a52362c0bb05f51aae37d89d48d4f0f041dd838712ed1a362828bf28ce722dc02e80471b3a345232bc09504f70d944694225859e30120aecef5175d01861cf82250452057413d80608cab0d8c4c9463f8e9e1c421b6c6db06d918be2c28a8880fb00ec26883330dca035c03e4009805a116424c8a2f0a8e0022315c60b10e1188e27a8ad48b9f180c39789d081a3116c068849e8b87384470945a381ea02046a5456387ee182c51c8e028aab15541ad8b328aab203c1ae87c88a7700b436588048a6f0b640e645358d822ce4191439586fe0e52260c6ed1a1d12f637586ac8927124c1ef410382061eea182c2d1060a0d340fb85ce89571d3c70e445f9c8e16ba220c5ef0b3910d675c870287eb0fd43fe842f8126073c4e343f5802e029c56343f38c121e8a1f7c6f302610f460e28c9e873b3a3c08d439b80360be21c1c2d306563a421bcc91d14750dc622b8ea886db1bd46bb436b8bd23bc21b0c5a30d850d26375834d02b20e7c138c2711171070e0df81c3063d0d1e0d7819b00110c5636585e30b710c2e1698329063d0a967638656854318ec35241c592663aaa0c0c4550825050631a88a281df0b6c5f440e98c1a079c1e48bc2819b38cc5a4406383b60912024c83d1d0a211a010c063109a008406680488043326c0318181028203bc0e2802101d2310c18a41c580921b140318181028203bc0e2429d8b2e21120e2c0210302018c0a0829d05ae3aac1d1829707320394538809305f6071465a429d89860e640728aab051d03a60318181156221246ea874101d107a662787108303212c1ab804882c318a462f404980c60124426414b812e2e5a0a4c5d910b50126024818505390126024802111ce210a0a2cc71199e18bc44240e78db236ba024c06300921d0c65f87ce8093012418587fe8093008415080e70fbe07a416982fd0296060443a84c30042039417e82d3029611844c0889108820e841cf817d052e05141c88b5d00923ce4224850d02c10516169814902890606010846101ca07a42a086df1302224422082a5071e2d744578f3907a20602073c0e705410c5620287e8839710143e34161971a104a073c1cb10861f3c23080e502c20c541a380e6862b008423080e50629039e0b08cad1952039a0b0c2d302c21fa21a3c38f115e3c6479c4049881a012218ac31514523ce218ac6e71b1506062868f8d03010bbe6c58f38809314740248c46856f2054110c6eb0d9a0882150c2a110950a9636e89dd1c2e14dc7c642a1902a0b4437580210d9a030c182834f069a0e7c139877a853b00841d041e991ce21fa0e5c02111cd060639a865b08261474669416188660cac4e640e99dda3134388402180420e0a014c99f0c8a26c2010c02106a62f84010c02900421b2c1a483470d5900863ff8029004203361aa87ce8043018c1b380290ce603a41ce839b06d60db41b4802105a62052010c3671082018c06686df0d4e00840b087e903020a742618aaa82c317742fa85f30bd21fd43f588310fe5008655886a709861b7c1b081e90fee0584674802100461d9c3af87930f36072a14ec2f9039e2b1c11280db1639072e261853b190505862fc85e50bde328c68b40cd80c62ac41cc80e51036207436e8361097a208c0e58161019a0a3e17c8b7b05e9033625e8093019a03b20e5c8230ba622842fa88990b0a26ac3f24161885e283458d856281d32ac43a189df197e0ada014c0290ce61ffc1b3830301d205840e58c6b1efe10143158c690f8d072e03186df15621d0c0e541618dbe018c558848706ce1184147829d0e721cdc29882a11332198418a82d306420c9c1958160854312ac43e89310fb90a763a08caf18d21f720e5c7370e262f7c0e5428f80c62ac436f874306ce385c39b81cb9dda2d9c38840e986060d9c03186df0d962ac4255814106c2072c24684ab05a60d9c06083210656) (ReplayFast.packedGroup 6 0x1c5c37886f31c662e6c35c8483171e024c51488d7011232dc3b780071cfe02843e48a930f612e3e0f08e2891af272c29086f10de638cc35c848307ea073c50789cb0a421bc43798e330d72120c5cd8ab111ae001c73f80a10f9231e43d84a298de21bcc71986b7145216a432289ca94531bc43798e330d721adc32385af039e2e6c514876f000e104c2908483014e02944008a0d0fa11dbe37886f30edd28a637886f31c661adc2d78b9b1722118437786b90bfa181c5148b9703c2104c2908b8e97371bcc37886b9002e104c2908482972f1bcc35c86f11452181c2fe8e331722118437789cb0a42001c24180a7171f1c5c3ad8089171d2e4637886f31c661adc3bf442f8de21bcc7198b90817b04cc05e40898de2234404486f10de638cc35c88d1085e120a5c9c1cf14192e4635b86470b512e3e55886f30de21b9c20988030a421c5c65b874f101a184c3288f791a5e201217fc2ff0b7113ce2228402827312a409c44f189e213ca27bc4f709f21b0a5c3c58918fa2e345c78413157a2b4c5c38152971f1e4412b828304da011c1644b8d89f204c25c3cc7d00f22e1a5c5c82901562e2601087b6970f094c02e4b85888a06cc2c045a381fe168c17b4b8189a61262470c1eb0089100622184d90a7a0f7447083c3080106e622981b896f710f428a857893e317f42c289f096e715f403d857896cb146c38b4b6188861a925aec41508252d6e28b8712969315e42c1816d03662d0602e8a190cbe1a8a59ec4df0362160a1a4c357069116ee36785ba89131b3c2444b398732348a59bc3991e8d2c763758f6296071b5458e40cd881a033253cc33b14f116ce19d85b2841f13741074a2989b228a2100c057040129d63068a74835b0cec0d64a4589ae29123cfc3310f3d1a9e19786a69437136450d434780b20d1a421c609174d1d5626e8b028aa7154c3aa47598aa61d62270c55309c1139e2a984e68377154c0dd452b8aa614aa294c5530a5113962a984e48eb7154c3ad475d8aa61d72226c553089911462a984508897154c22541b78aa606da2a6c5530a99152e2a9854a8a9f154c2a745818b02210a2bdc57b108515fe2bf88428afb15f442145798af2210a2c1c583108506be0d78842836706cc42141998332210a0cec19d1085067e0cf88428a7b14f4421450d8a1a210a285c50b108514262848842836306c4421456b8ad6210a266c4cd108515de2bb884289ab135442144d389a6210a26fc4df108515a62b488428ae715cc42145718ae2210a2bac5751085112622488428adb15b44214445888a210a221c4431085159e2b388428acb159442145438a86210a2b7c56f108515162a288428a7f14fc42145418a82210a21ec43d1085145628a88428a3b1474421451b8a36210a21bc43710851d1e3a388428a33146442141a5834a210a0d4c1a91085147e28f884289b7136c42145178a2e210a3a6c74d10851d0e3a188428e971d2c42141ab8356210a26cc4d910852c6e3a08b1a966719144514b298dc20f742e645f98bf22ca253ac2c314e92ca62658ce2963b12cc244479786fe1e5a1f7c3ef00ba01e40a94b1b992e2132175c1d105d50c161bf8304960f0f2426e897095df07441124ae59d560bda3c7c2bd06621e3a56fc6bf07aa2acc76085ae886b18a40e8843495ab0d5c7a04ad1866e2192566c53102f524263a4890894f3066c1048a79130516ce2d9887c91b70ad446d4ac78dc20f746bf4ab98c1a388a556c2db1e512aae303898e951f0b540ec833505ed279e3058a62897b0b4425e41ad835a279a484cacd077206b44df48ab9c4e22ac50c890895130a0c7cb4a7785a60cb44c18a8703362d7c583811487ef1aec758420f87920fdc10781db03da0f8c00384530142120253ac33b167911ae1e48d3908d6120a532c6db0cba1cda52ec5850d85295e1bf8bf494ab2b1417c4a53866e29521e8c32907a1292e4d38126948b0f740684a438c72237a474c32d05a623a251dc4d1125928c632e8734910b133c4424a2f94d60992516c9330d8b001c45686c4945323445b2456389ba158a512c19b0239022632389ef0112328250bc58d0dc60b64361407d80fa0f846f94a1583a22836167835905c5282e1408dfe8f1f1e3c1dc8385033516ce60485b294072d7c1df476987121da23c7c3310f1d27de19d83ad12ee27ae069831c8983194401684c093c70cec16c82db041a268c60c49df866626c24eec3bb050605a452149d988a61b8436149d7850608524eacdef0f85274601686cd101a0b4c4114847899e12623a9c6e51542035c26a87528c5f178c6c945cf8c5e211a1b6c36d108d16ce2e7884686f30de442340498b660122014c029108d1e5e3cb8846939b378442349c59462211a394c729108d26c64e8884693573a04423446d88da211a461c8c3108d17de2fb8846906320c442344918922211a1bec37d108d268e56f8846925324a442340eb81d6211a397c72f108d267e5948846933b2f5c423499b94ca211a395c72b108d0b16162884693332b44423499595ca211a4b4c5b31449258e54788469277382c423490b9a56211a484ca17108d2416607884691fb26c442348e19b9e211a46fcab9108d22be65888469157370442348a79a7a211a451cc7f108d228667b8846913716cc48248999476211a446ca53108d22164ca88468427)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x842308ab10096003255ec02108c200342c98ca30e212a9e0d784450b012a6622b83cb000d09ce13988b8952714b42404a8d89b22a0e221858294ff1ec41ad87c494ef136c28b890c94df137c5e94a6b8dd21b3416886ac94bf110c34d4a5786760b0c1db4a53855e066a31fc80d199618fa4f3c9470f6a0cd43d7476783da279a153c767054d293601d84dd023d28c668881b1077d1f1e1978cb70d4e1f1c0cf8977077128a619782c3145234441dc4a299a221f1a3e5c7fb1d861f2a4a7cd11129d25d658d875a91d3182c4c746c58dca2d7c5b68be4884334442104671866a129e49989750d890a966888d0a82c7129c2468a990b6a176403283e702c609f433882a48ec31834221840a868f1dec06b834712f90ac616a82f6849307ac19c8003005e1d8447482490562086a470c09f019e29da06cc0cf013a2b8c06c805c8bef0ce447042718a2e1c3a0acc995019e17da033c39f1e9627fc0ac806704e128362f185b4941706a402e4a038b52105434d49c78a7e041a4acc60d05862daa4a2c57d082e1602497c5310a821314497491f8dca142c274845916c6128c06b84e691af146c3874489896614cc244484783660f023e3cb5f03661a9a3d6c3df0b8d1e5e0f888a08f0f10a46be476f8b0a22847ac85ae851709bc133806f02d60a2a390c355123d1c2e20684110c991aae1ae8a068c8b067c0d9805c8be7012c66b45c38b0a07ac2ff894514bd15be2248580892b01642264421889215d4501440186ba39121a4cad50742019c1a4428b851601721d9c60d16c10ba651186a285cf142c14cc51b08250a0e68881b3033e2d020e4c62d0391095e22a8509113d07e61e48f79144202220a7c4530dc20f7442386010801049616986e30d85041e36d8a3080db01b41214103816626ba04cc2570c6e099a044c51501031424209404b810202240ef804a811307cc040404b809620a404081f10de21bcc5588413000e02640448081029e041c10e86c70dde1b9c35c86b710060a641b780fb00422d5457f810307c2149c02885cb02aa055c4478721024a06943fd85330add053e0f881e70fc5041e0fc8ab1043a191c37886f30096104c04486ef0dce1abc35d86b710060a6407d80210bf622bc1aa87870206108420e8a4d0b961d340aa81570f2e31bc09287fb100a153424a8b768133053c040404b8de61bc4209804b05d202240fc86470102073c55885f30506041c4e38e090f5a02643e94107839e1bcc35786bb138e39c458d80930766041c04c888f0f650a0e2f98ab10b86012c174821d01021abc35d83310c8a030406b85f30c8e10bc558804b05d2087404081cf0de61abc35d82e7095e14cc14142e7859e283417387d501260eca141cab10d9e020437386af0d761c846408367063e169414183b916362d32322c33106463ac41c285a48be707e43ff404b83f21ffc32389cb0be6022404081cf0de61bc435786bb00960b3c17183590fa63d941d9404b859e2834173809301320ecc3d688a700b2012c15d88ea8767149c7388051076517ce0fc87ff1562170e01683928b4b06fc10b456f8ea62012249c43d0b050ba617489ca886326ac1068aaf07bd0ba617481e701010ba6323808903f202040e787e30fda0b3c2188e710f8e026c17444318102073c04487ed059e10c43858492895717cc3f54493859e0b9c506809314fe1f1a218ca830f5d10be65b8b6487df06cc5af41f983e2020604081f90ffd0f1665b871683f307e40448ab10dde1bc435b86fb0956272c3228abd0b5e16ac1e2841d0e2e32dc2e986e70d5e1aec35b826f04da0ad445b82bb076a0ec41d68f05049e29ac3098cf51cc6174416783df01aa170c252849302f6048468688171516208a1d9c15502ae29a41d741f98112020437986f10d6e07e41d984130ffa20b43228abd059e16bc20e83ef05ca024c04d87cd14de2b4c0aa8a0b02ad0fbe37889c30e2e09bc1368b1b18fa0a0412d800507dd0ece0fc808901022ac437986f10d6e0a6431c85ab107e03ec1aa8e1d0f0e1a5c2184299836e200c3f68cdb10cd07e60fc86b7134a2ac437986f1082620dc3228a8d0b9e18bc41541f98d6e2694044808115621bcc37881b70826219c3228c890b9d06de07d815f0531041e40188190982219a040c08113961adc32285af083a2562040c9cb0d6e19142d7841d01121bec553871701022b0c19b83b319e902065588aa70d6e272c32285ab0b5e107438b81b70102105455e80890dde1b9c08387e7134a173c195883714ae204a0dbc9cb0c8a1adc040808915621aec3f689a51582173c4338c891059020635b89cb0c8a16ac2d7841d078a105455e8ab101121aec0fc80a3013e020417980930dde1b9c35c871714a61aac0be81b70ade15dc6118913085e213c54887ba885f024c083898c83f32ac404489cb0c8a1adc2d785ab082a0f1420e8093157a1b1c37786e70d722a9c38b8a53085e25bc083882b105e16943da81f90d551696196810b072a204a083c6c70042040c085810706de1c8413785310d2e1d6c2bd442f93961adc32285af083a2ac404485ab0032001c553871714a6087455e86f30d7620b41b7826f052e1a5c5c3839f06aa1f4a044c6f30de21adc719808919a216ba044cb910de21bcc71986b91736272c2908483171e10bc04487e2885f10bc2d289cb0a42) (ReplayFast.packedGroup 6 0x135c1f080d882e3004c06b8333005e05c402c805b041210ec14282430496073c0f685d30b3620ca0b8c0130666035c47b87cd0026035c199802f02361344416812f0ffa026c4ad84d4825f0ccc37280d713160b4c3948d3b098e19dc104892d09ae0f845ce80d98666035c22d80d90122374c0b884f5025d072e19986e501ae262c0f281cb00261ff419986e501ae262c009822f1385072e19986e501ae262c1aa81cb15fe08be0808af88397087447181ca845b25d40af8abc84572bf42cb41e58cee10ca0e4c767000d05fe22686a0826b3d2c25c8135162d04ae6f3883e81fb0b6c07e89671099040616d833314b2116c10480d881fb213401a8033019e0b6c19986df06420d4c1b38ad880c700bc725402b8666174c2ee85e30bae216442a89b503ce00d4017802b000e0b6c4b3885d0bee2004009882b043a018c07e817f16363872031c0cf05b600d419980a112a2018c588843b0d6204ac0e44063806a0ccc03181711372091207ec0fb109d018e06782db005e0ccc51182331cc605c43598e9501420242015c3330572018a009c235002608e4199822d01fa0aba009c235066600ac00980d70dca2abc1eb898b0ca5004e00982350636033c43d823503b6079408084bb00260c6c060802b0666112c4bb824b0ba6090436481cf091a166c4374101846a075c11a8013066606c408f80170e4a0c6a009c02b0666112c4bb824b048208d4115801309be1a52009c22b00560ccc2d08013019e0c741b383d7013a024c16d89e111c204040f2846104820e641e386a705c2154c50889de845700ac0f2846114ea13845144013820200ac199844b12ee092c0f28461048208d4003832503da004c1fe84e10892183a015c23506660824115819b062e08ba009c013005508be104819b040a07941eb8093045e1a9c2aa85cb071208d40f3823a892f0d6c690423b85ba08240cd8235045607dc0e78399176a125c11d82410d921d3c43f84a1078d155611a8017040a172c2aa88e1000d15561c48367048220443768bf5101a28a43a7855517e2203a24bc9d30fbd08ee4e987e0845f08d4104819b04750796117859103ca125c00388e1019e200c1eb8093013a1f4c11a81cf13a508ee11586ca83cb164411a81e50475164611a8333037e26f44bb844b870e27aa11dc59f000d08be11a8333047607941178df50b750f1e11a81cf101a274c3ee431b8666112a117c23504761e7c306860b03ca08bc42f886710c60f1c18d44218aa215ea1e3c235039e09041998e2510d2075c00383c7019e21ac73c831c86370ccc11a823b03ca06c41d680cf0b2108ee11a822f04760904199831b0d1a1d4c2dd81ed002e004c30783d70ed2035c435885f091206c4518811f16be108439e475384820ccc16d80cf155e0c744f0885f06ce21ac24486ed14522fd4433469583ce183a346c4970b3e16ee00385a183ae08d218dc235109e167c2d0800703da0c6a2d0c23503b60c6a2cfc0cf01420f5a18dc23504760ccc2cf86b30b420f5c440831b02020eda2d0c017014216422cfc235045e0ccc55684970b23075c003449783ca08d2225c98314490f5e199898303360452116c235066608b401a8b5f06390eb601d84df023908d611a86a714a629e218cc4b31ce50c5e18b83b6855f00d41924235846a0abc104819b06660c6408e803504660c965af83b686330abc104819b0666034c18b8977076d0abe19989f7048600d45af88a6846b04041208333055e13543a58d1109be136c65b8235076e0d9c5af80350486093410283170ba60454049889505c2172c18c884f10ce18bc43543198d1a1f846c987dc85c321cc6328876846b0abc65b84db09be34443a584d502020c94120833312ee0b044fb83ad01a62dbc0fb8235046604542dd86b101260c641708e94863309044d18af513a10abe080832506660abc18c8977058227dc06986c5040a08cc08a852d09c10c661eb8241055e0f84080832506660edc5af8387071200d42a98243049a081418b83190c1e0454025844b000e0214361859f0b4227bc05084e1123e1d4a225c019002200ac2258419082e27ba1ebc2af0482040419283330586295c4848b5f070e00d4121824d040a0c5c18c86090d2a045439e801112a60f842708007010a374c3a984110b2213c2157c333055e0b0c55c42af8f3e137401d8101094a0c9419989e312ee0abc16089f701a6259c0fb8205022a024c1eb885f0b9629b43ea43d7993e024c069824107320ccc1eb85dd12de219a1ebc55313be0f5c47b849693c713743cf803b048204041cc8333076e1df4121836716be0e2418b860b03ee08145438553193e274463389df994a21ac2e589de93a321cc4e8887693bf27d43f049d19b2221ba1ebc3d710ce1f744fa880c9347216442a8d9110b916ee54b84a513c20c742a981f709b621ac434884f10ce217c37485bb17e90c961998325056a090c53c8313076d22564488895115b18bc42d43258d6a22b41198324915b00d45af8333114f29e41db4241866608344d18241048600bc01a85b39232229a120c9a3066616cc01a82410e5e229a365c333076d16ce0e78159134616cc40486cb06661b8c10689a313c6277c4538323071200d4067889304861bb44568c9510191b2e19986c90d9627441068a5910e511ae305846a958706bc0ce805c9583)) (q (ReplayFast.packedGroup 6 0x142c0f446678526199a3d6c32b094d1eae79288228f232c9c44842598b1e1e42101c58f040609640e6460f83e202cc1e4877b0fea183c2d740d9816626bc06c82f88f3f1b34445478d812e130c2344789859a2e5447a477d8886181c35247779dea1dda3bdc6bd153a2c1a3bbc5af16a6077c79a8a928ed706c419b82a48ed321d442d8f7910d11d9e19b8dfb15a2291a3a9c2d7014e2afa39ec2d51da11ca6325874f057a1094542451b9e6a0a6e16d86c2832314cc3768c8081df06440c18e9d05361daa075c0ef01d50b9e173871713920b9e28d82e713963a1a392c4430c020a0a365c5fb0d6318ec501424184820c82353c627156d07d60fa85fd14c5156626c889e887710ec2ac46958dd222f2349c5170e291a36364878c8b23110c2c840f583720d1c21e80f50af519de304897a86930d5c1688369069119d630581e70ef9194e36d8749115517ce286859a8bcf13a42c04543915e17cc2f385428c57110c59e460f9d123d4c22a84230825181601087c08bef163400345cb8f7a008442f45bb8096257a2dcc6a31da616de2268f6900b201dc2d0c9bd0435167e1ab83551e9d166e209851b0ce903ae07589b0860312cc366830106290a160be82848b232b0c2c0455585a20dfc4ff45438096230a218c431041a24ea270ce7f0f91135e439879910a1131e65b82b50781128e266891089431fbc3d78df30fd902c63f4881501621eda13fc27f120507f60fe80250eca1e22170c65b05c234a224ec04b0a3e328222fc19914150c164db844c82370464746811a83db1bb418241db83b607b2228c7fb14662012205c48308161212223c6e5046510ee2bb81568817114c27244078bba364a1ebc37f1c6d0f1e0c38798872b114c266839481c7115c22980e2875b0f2c05d848086130314184439b8c520dce2f4859686c32b0c2bd434788a6133423f425789b2095a113c373060d009e0138226864b02cc19c8a4c801b0084006431b8d72286c0258b4e862f114c2688c22855f120c60e82ae8627248c61142e18e6e05e42a542af87360f6a151c6cd072901ae33d806b0cf10a16298857a84fb110c26f8580849b012c52e423b9a220eec11d83b8848327741dc423b833e2862077c20d0c0a03ba11ccd11076508d626c84cd0c2a1eb2035c06b054508ce16c8b34844b1bac3818627044a2bc458281cf012613f422f422f96361c420fec5b50b7209f40fe421f95622d6a100c51709b22cc454c848483db162447441e586de0e820e5c21f0cf505c62878a2682df344432283be82d7111c100412f81b60406266893480db079c0368e7481fb05bc27d40ef865e0e1c5af8977168d037e15c8ab881b3136c53b851714b6121203ec32d05a6241a03dc731118900ce2eb85b6805f0ccc072884101ae1b944c581cb00f601f41b380df09ae134401983e1041a26545578a591a76003400382cb005e0364408884101ae1b9406f84d700660f84106833313162abc00387ab00f90366172809315b100ce42080df09a203bc03e82db06662abc10480d9013e024c06b86e50066128c298836700f6072c080812f01fa27f4172412f900603ec408410181de210403e82db06662abc10480d9013e040406f84d100f61c6407e883f025e1f22077c84101ae1b94199898b000e210406b80b100f6072c199802f02d623dc077817d0316045404980af11da1f220b5c841005e037c268807d00f60ccc0728209071e0a1412181ed001a2132077c07b108203bc03e412f9082037c26b883d0162140403d88410396037c26880fb01ae1b9401984a3125e2132019c8410d82116c372833301ae262c0038a9514b2082447b802f016201f41b3807b03960e840be818b022a00cc3e440df80fa037c420817d00f603be0e58cf081bf01f442080d706660474708803b006a246452c8209041a03bc02e40b180fa210437280d706661354058891914b2082410680df12fa01741d680ef82f20f845ea40df806a06bc08e40b19082135403e86e501ae0ccc70880df035e0c4c4be407d90821b9406b8333152e1b0403e84d5123212747088543035e10ea03ec84101ae2674199831d03ee01f43648aa280fb01f441e84c5016101f642080d7133a01f4199831d04122a5c35f8b7d00761dec56e89190ece101a058c07b1082035c4ce8b7d00fa0ccc18e8209152e0b2c35f86e501de072c4c5883d07c239a429880b1000e200c47b812b0fa502c605888f7000d02c649887c9000e1f645f8802f03da0b943ef8093134a0454424817d1b0101ee009884102e20ccc37280d7131601ec00380a90f9a02c4416812f09aa14042528ac4825f004c42083330dca035c4c5807b000e04bc4158171016220b405487cd005e024c08e81e501be05ac104805d153606ba0f2c0d706662a5c4ce86c107c22a82097c1710032005c01780d700260ccc3bd84d7025e20cc71e860b0c5625fc03c840b08761a4c20c8451033904be199802f0ef605c400c899909ae004c09787fd002e00b406b81e5063a07dc55141e5805e0ccc06f897f03ee2c4c126407b9082004c09787fd005a1b9406b833305b62abc22d80ef03ee08340f2803b0ef6135c1a3897d12fe294403d87770c1609341b0840a83cb004c420812f0ffa0ccc557820d03ee00b401585b882e30ccc37280d7131605c400382db155e03bc4968209041a) (ReplayFast.packedGroup 6 0xa2e4bf828a8c67006c5cd43f385720fca2f0c01312f1117e378845e8a27161c28940cb8a16032a0a2c5930289155e31e867688970cc4225438381760e0a29fc6e114891466265883c801b003441f407180e2207207dc0fb107d123635985650ad2352214cc2990e1d117e319885288771d343ec40a18ef602821b9c02f1356121c1ef430b88be1f3a0dbc53f10990146028830b05bd01462f087cf004220fc072835305ba0dcc28c82cf05be0a9c0db86f30826192c028895315c210ea1b9ccdd10990c2e010883f01ca1bbc15342df9276212a153c7b7054e1904424862706e61edc153864710890a9e48a85e10f9d09de29087be84832e2441f41b78de218dc48a883f011a1d3428f81b70e2e08b63a1884c81df357c42d40cd86520b4c120830a819732dc6b240c9881e0332046c2a7045a1ffc0c1808d107e032425d802108ce118c40a827705be13f46a98dd5109203bc1b4877501961ea2153ca0f0ffd08b63ff8a0f030620fc3ff808d158208b41538ca11d161fa2153c2a7107d08b641f80210f6e12ec13b802e8307259c425408d8ffe259c04640c995820e64116884c811b20fc1a9808d019212ec23188150aae2c2a064c4bb005a0d4c0c1802105fa1edc4b7802f01de1dd4064848c92df12ec23187e90aae3dfa046c83f06a603ec4268849011a212a3b6c6c70ed90236560808c92cf20fc4b2c4bb19fd2586441826892bf1eec6f78802808b0ce40f1804492b70ae4301806292a7192c73847478e8e21324a8c3e900461fa24a7c02d175124ee01686eb192915062a0884c926b0cec263493185863444460492f8d762bda210c743084124b620784110a5124ae15a8264860b0c1434d43718d820dc2491c47f1ab20dc2164c45509b6142423f407984de31f414082c904b601e420784111eea14aa0abc1570f9d05460a887ce87df134c29e858084770ca46888c8507de08ea392cd110e4914ce78a87ce896314cc2588d268a2718d45a9447981b6114c27b84f1012211e43ce4495951212547cb41dd851218920a2c1451d662242067c5130f9d01f603e8f2b019e1f7c0ee8480923f01443e745f38be61f3a48ec74d10b5144628887ce9223258415a8a2e921331c4138490789fa146449587ce862714f418984fa872b1b341ca46c5865e1b12481c515147d23ee1e68b2e91ef024c04a87d1068d23b62d0883891d3206440d814b0f65238e35286a10c22197a470c097012a200a3a6c74d020d23060d888c091bf1f9c01087ec8b97172c41745f3826617ca467c7fd16ea20e2464c02d0da61fea462cbd11071230e0168cc0917b164c60d87a491670be41b5c1cf06d502e605c87ce9163114c2678e88915f0f2412b815c915713f433a427f938e21320d2c1a50f9d01ae13f816500d5229e27e8503090a02b605687ce91471f3c79a8b2a83d32ac40f4456380963282050c3c90ac6028422b8d56910b0a44123485d896607f23e8c5190f9d1dce561811f023200d4515475f9e761f3a24ec49d0f9d1cae04b846880af0a3c1a18a4a8083010402b80e28e4b13643928a82835706ac3e747298f8a2d5c43a467586ba264a339c3671c6d194e56f80068b8b0b5459a423189ba171204cc09904620962315c6b910b9166e31e88de8ac3114c442455b856a19d2277c74f150a204415e8641084a1d7a217c64b085d0db637d871306da1c42092c5850096327c65c8125010a24721b6c50b0c6e166a178c2b907650bb6688862a80230b5c1378011000d0b863048ae8854f13f44c8410d89d2104a083c6410e22030c41f8ac10de21bcc41487290825030e32087110de21bcc4678a0480bf132417e821d109a03943a482bd0f3e1974329805f1cbe0d04061838d137e0e2c1d482bf008e041c17882ed02ae05343b984ef011e0db420940c38e92158202fc21d057a0b8432e874907321324366866f00be26fc39d85311b361f442ad80c306f60434153405f8d9a19bc02f8b270fa2156c061837b054d194e17e80e5039e194c1c689bf0716041c59387ce820f19743a482bf057a08740d38d1511f619cc3188341141222cc2098f3909d2041a329c4c9043a0af432981cf0e920bf40728a650d7623e41dc817d06822324548456194ca266c2b086f71115194e10e82bd107a0b8636d865d0e92180439586531da60b844584495892a1a7a0aec1df02b9227e32c894e912b02ec5a986bf157d215e0e786b505f118ee04a88ec854310f415041b9899a14240dc41f989b2110c30383c910ae095c0fc8a2108260f8c31d88a291270b3440a45a98c4e3972113c63d178616a4752801712e1031e06382269117190c209487f805e206a2d0c7c5004221a2125c5a104950b8620882e090f725a42d2826885c31bd4170458f8b1e2dfa316c6090c5921de0f889b2815f0b4c49380af0f6521be409881900421eca431c9af12ca219400346058c0a218a435cab306e2120a42ec45508e227b2416c0bb03de37e20eec1ef03ba3cd21b8c9af06e20be2302c605106520463788e868fc30b5c75447cd999a2e2c3e647df83ba296a3eec41f084611f217fc8f505fe3c5a2cec7670f85027e16b809f0b391f6637d88670faa20dc3ec8893001a03ec509886715821c5428f83550fb91f663a187d5106e2b040f447d5996e0b9a3e9c4fd1e711f2625f84628f83025c6ec41e98e26))) (q (q (ReplayFast.packedGroup 6 0x1f143e0885a829334442118149082613b413f41498db607840a486030d220424688803308461d34208861b088a14bc39b821506221e020f0cd110066110c30082188293052419b81e11a2200cc31384fd0e9a0af435184290ae611241de865917a21f143fc85f910b50a0e58784bf0f71052668880330292086615e86a2829334440a441e19a2200cc19a82c30d4605262b98d0a821318c421180808067185c04486170846104c41f850d03c200cc084833706520e6432784fd02921e344f3878b0f6507860198109066e0cd419486850c2e1a0c340864f08461d343e2841304321424286865d050620fc144809707de376442d41098066185c32784230e9a042419683390102078441c82190cba0ac631e800c83c3185c211840102121a0c0198339065a1a14211862709fa1d3429784e906ba281c3308ac30b0218f42ec41498c4e13f432f410d8c4e13f44b540bf817e001c0f082b0806700cc11d803305a60424573810d0c7a04243a686170d06108c313800d0cc2197423888871d4e13a42c8814888e313f4384836308031434209410d8c7a00cc08486170846189c27e874d1072104c41984e909d6142441f847117a219742eb8ee282131d3430b84230c4e13f420985090a1a04242008838821325ac2d040338c7a1a1c30b86810846189c27e874d0cde0424086821d0bce07dc14888810826142443786050d9a00cc1a485a08067193c41c8bd100661972086c1090c7a185c32784230c4e13f43a6810d1102104c284883f10de18142ed87e710721e2c32fcbd10cb9176e3278021001a1ebc2ed865c821b193c3a6865f021a1982084c6870d02193c31384fd0e9a0424148865f0cc2179c086cbd10431042634386811586042408685e783c60912086c76b0c7a1a1430b86830846189c27e85d9021a16022ecc74d0c9e129426d84d509be20fc2f3865d11361fcc3c588170bb2207a3f9c7f30fde058c3f542198ff21e2c41241098ed618f430b84230c4e13f43a681090432104c32e85090bcf0034462410995861a14341868108461d340f189a105f602cc05581090bce14ba440c6450549092e149866d049600d432c478183560f0234dc0b31cae220457d4659871a0e2c02e42e98c1a110c688894282f3180c36d87350e6e15940bc82e88c7316f413f84128a931d1c2a4458d8cc21cea2a4c4cf0e6911c625284a90f0220ba21cc4cf07121ce2144c83f066e13f43a684390c4e2f4414480970f8910e6211850d0f4d0a265e88bf310e9085627786db0dea1974144843917921a8c2de87370e6a0e2c27485651f2e085423885288873197437a86db1432275c1c6858d0e6e1cec2e386d70daa152420983df0872108c34d42898cba1bd414482bd17910a2614485bd8dae150e36a8412851316f432e86f50db60a2439a84e9082618c4312447185aa150c23882f882ef205c3fd881914021eca07ec17701f9150e2c68bbe80531d3402585430c7217ec0148659060920de19d81a307810c762938716855320dc3a68838840b081426e803b0552090c0698de312fe0c7223cc453099a1b4c2a08479184525d6023815292e7011c0ab49718c02297a4b7c93702ad259e26d80ad0fa211fa3abc0ad0ead254e05b8f34896b12d41f4492b8a1225ca48bc0a5016e001a48ac51112e5242605687d10909214e30e826e909b13f41e38524903b127c0bb854c8fb3149c3ac47cf8c9e1cea222c58b0cc61cd42e8854107bd00e601c84450f7f011c03f475b816a028c00346678e6a199c39c4759819e104a3a5c0a9013a001a3a4c57d16e6066402e47458aca15a631885388a5713642b486a10a561a92346c64f0d1a19720b6c443151a18342bc816d036e288c58f83c28a57184432e4133826614aa0dac133036902fe09980be80a704cc029412d826604b20a6c14d0f9d054e0a987ce82ab05543e7419983321f3a0d4c1a90f9d147e28f87ce8a3b14743e7450d8a1a1f3a0cac1950f9d065e0cb87ce808f011c3e7404d809a1f3a054c0a90f9d02de05b87ce816b02d43e741a7834e1f3a0d0c1a10f9d068e0d187ce8a4b14943e7409d813a1f3a052c0a50f9d028e05187ce815702ac3e745238a461f3a293c5270f9d051e0a387ce825304a43e747198e321d6a2a9c7190aa51d0638c8758872f1c641cb46f98e321be22a6c7190a99153e38c854e8cd71c64335466d8e3219b2334c7190cd1154638c85508e7f1cfc42647358e6a213239cc73910991cde39b884c8e771cec42645458a8a2132399c74b1099198e331884c871b0e34426438b871621321c7c38f10990e461c8884c8a8f151c42645498a922132332c66510990e261c4884c8cc31984426465b8cb6213232ec65d10991bde399884c8deb1d2442646df8e82213236ec74510991b6e36d884c8daf1bdc42646d58dea2132369c6dd1099133e36f884c88f3133c48b42ff8dae0bfa07ac4db01e907b636981ec82c71b540b144218842160a212c2db08f1103e20784248a6b1acc29a409983ae0262218c373086101b615a806c8f531b5450646d980962422063c6d9018d1dce19987728c1f137430746cb8b0a1b2a2c8c4df0b211dd60ef8b208493182412445c38672170a265c4cb15211d0e0f1892a8ddf077c4d440eb865e03aa0fac58503e900ae015889a84730b0c11c467789be2a9a21ac3530869) (ReplayFast.packedGroup 6 0x20da368c1b7087110be0658811085e104a2ecc5d902ad1b160d18157022a05340678a688d230cdc0558862847708ec2c146878dea0cdc0d183bb07820e3450c46858dee15fa341c57f07de1a82340c53d082519f61de856d0d41197e327878b0cb918ce05c84230fa221ac26c896e8c37148c48f81568bcf24cc2f380b90cf918163668c068c0331d40cb81a71b0917e60d3805c8bdb0ee41dd82ab0c89179e49982fb05e602ec49245db8366359a2ecc1ab014615fc31181528ba32b2c26d45a380ba1e84471459f825205522c6c7110e263bb431b87588ae71b7c083427386a63c0c5408273073d019e41488451f5e19bc03345218e76151450c81b70a4220042218ea70d41148639d8545143206dc29086d5082610f45cc45218e76150440284b30a7614c419285210362136c5de85828a431fec60687b08a370d9c32c838908921fec2bf858305a2150426d880515da1ec21d6c6d50e710c961c484cf0e6d08c623783d5123222220b4c58703be2d4c28d8a4081c702ac17d40a1867200ec11883250142252426e8169110e038c1d68927130e073c2d143118c0e0f24672422b8242346200dc55100360b4c010883f0456149457588148457154416a82d7000e07bc115801b05a60d5c188802101e22aa42cf83a3009a0a5c1e5c85304c908ae00d855109fa0b4c115899301e10c46010883f031e0c42115c01b11ce008441f8aa50fa1006e2b98021107e03942a882d505ae001c0938ab307961b047b68ed505a6006c290866f04562f142c685ed10b616861a488168b1b221c1a4881e8457154416a8021107e049c16b80071daa21142a882d3004220fc07282d505ae001c3608f6d0ae6049c76a8ab30796006c2908a5b126e0e641158cb48a430e643ae84cd108a15dc29088248aef22fc3148848803715cc010883f0aa20b5416b8007024e2acc1e586c11eda129476a86fb003608b436f8751109215dc54588548aef1aec58c45738fe215cc425422b857208aa2b9c551004220fc16a82d7000e049c76a88450dd60d5c2a882d705aa0e64010883f024e2acc52d80e5000e3b541e58937196a292442482b9121e09ba2a8c0510ffd14be417805110091486394836910710c6e36d86630daa07742e843178b8e08641ef42c7858e1bd41df426187121ccc1df40a9809a02a40ab40cd899e0e2406642018f8a21d41308316839339dc3e241bb88b607220b3c7d1099a06ac59f81568187030c4254067859e1bb41b7835300cd030e00d80c2826b14943ab85250e2a272c1b7891f0a4a1c541cc87b7031e0e8c14b83c304d609bc02c805b04a618cc0dd800702a6020c0ab40c381861ffa06cc96f1211030e00680d9026a212458d80c2826b0e643378719026a1494079c7130e2e35ac07940d980a21edc0068135003b136c28b801d0d72259a00ec0ad0039006e425820106de0364006801b0172149418d852116b60dc4241847f126e059a290c6bb0d720aba18dc5250d261c5c618831b02cf15dc0ab401b801a02e429281670f6e006c38a86bb0d7230c41edc2f5090604444b7401b801a14941cc801b0d72115438988350e31006e05c848308fe307449b83db02ae006c08882fa894f0abc38a4167831e039400680b90a4a0e641d1829710d624dc0ab815502ce06ec02c83c30c821c6453d43c38e2a1bc447540d986de08044258779001a129c276841304ee1aec06c83c289db1bc431b8692894f003428b840d08aa352426d83c288e302cc20087b683b30b540ec82f8878731e43db420190960f0c00684d904021edc63c84228787212c10087b7001a11c435c86f10de6104c1e18521090631e405c447184021edc006839918f2149438987150c821c62100c00d09ba02cc4d78f1b105a248c10080070a4a0b5c17c81cf100e207c4c3853f1175108e05c87d11245100604980b9030a132a151c4d108a60a8a1ffc21d05632574253427d88f6398211dc10d0b021a8427485510ded043675380330c4e13f43a685090562043468888c4821b00cc31384fd17a204340198509056213a43a68839047606c413e43ef8da200ca11dc0330c4e13f45e886270e9a18f411d410d8a1200cc31384fd0e9a04345e8886883c30b2c362410d8066189c27e874d021a2f443e2410d8a1a13f43c641099cee203a019c74d0e8e05e4084866103c213a4284850d0b2200cc08685a080671d1c084866102f2078427485910a1a14243a680330886233c0a483ef0b02129441f84fd07fe203c5bc87c487ff13f45ba88051b7a1ec20f0cb6902131d1c21181090b7a0862084c1790e8e13f40f084e90a12143439d8109170620fa084c62709fa1d3443a83ff105e2dd4084880487ff1d344b58874862306143e841498c8a0e2c0a441798c7a05e2144c081107d05e64228747084638fc4c485ed178a19742de81790fd508ee42d88870bda165a10cc5410da61cd210ac5410da6128a0a4cd110ace16343224109847613f4313803305d2042410a81490e9a22041c58bd1111e209210acd110e9a08541c686591432211a084c3a70752086432c82190066344422186a3066e042441f842309fa18c420984e909da0fbc2c0873517ce0ffc35a807f04c6295210cc1090886344414483ef1d4d08565e887f883c3108c3d341498c62108c2098109107e07843a6876b0292189c27e850d17a2)) (q (ReplayFast.packedGroup 6 0x3f602b81ab0c661ccc07e834110c21d641e040fd8fa2015c0d5873309b602b406c89090b0605441fd87c081df0af45db40698662180202bc16301de015a032cab1045a09c432586370259015e0b1882900ae0194028806901fa0ffc40740fd80d220a4032884502c6015c10980e50aa20e3c424874701fa03940f1813b1029084e414806500360144072816300ae06d63ff80b1880a0e0a034c82900ca01a40588162818f0da41d08355070502c607282fd00360144407838305fa03c45544069905201940b1806906d20fc2034c2fd0036014407283830ffd01963db821300ca058c29d884b02c6015c10e8845073621243a380c700d2121c05840698e8e0ae410e887f02da01a418184190c6218e20b6c5d710ba20f2032c84b108a06d43ff882902c6136c02b88450736212406380650a8208541b58b7b07c218e2063c4db02d9019642482b907be21040328069060610642de827e80cb0b342eb80c7107a12cc180806504e504b620981b7025a1e5213fc27f0db6197430189c51da6104a1c1c0b9051d058e17381628607197430186a282c7058c114c2411051058e42280571052212c0b182290e8e15da114c487005e13542a0883f043a34b442482b905e208a428287c90b4108a62a084d5034a08a4403857c835f06bc2b742f188860fbc1d942299092121c017821d045216820b1c1630e8e2124696884a82c720fc0b1884a8453069426f87be82c734b442481630bae01a431886430c71058e69688490b2e189c1788069108212a40b1883c843f078c19c80e2825b145c26d8a77025904ee1c1813b099e298471442139196015a0dac74700fb0e6c42440698cba267a030c0ab128e0bea02bc7e900fa084c3db882900c2015c11687470e42224202bc84500fa084c3db882900d2018410f872111221a34109806900c220a403e821f0f6e015c3908891099e06d202bc84500c220a403e806902721edc00d8056842720a403083a304261d1c424421380c220a403e83a30606133c42482130d9219740dac2290369084e414807d108a01841b185ef07460c0c3db81851092133c1d08367036a193c2da865c836b01f403480610e6e1cec2de85450426145424982bf03690c0e3db830307e10e8e422838f86c61e4a114c38f07220174224831b036e08a203ec07d00d203bc425407d80d20e8c26d82b70166133c03e43a380c20db64228139942a1ffa034c829107e00843db883f10520184034822d0e8e2124422836d109501a6419883f10520184034813906f710ec4254139853e04e4369854106aa0dec5588eff0e710dee4c0836716fa03c209cc1e9053e21d409c8a7d01e10db61b185051be103f62a0847908a613345bd836b08261b5c28480fd0afa2dcc0da436b8daa196c10c431b8ad22552114c5490e761b5c36a83910451084e2a281b70f423a9c29541a98cb615143a241998c521e9208bc6b90431021e059892280d320fc666806180c21f9c03487af00a21f8c46f80b900360bd41a182fd108a03bc043895d11662122030c06910522e2441f8061010e01ee03d87fe810f1d1c08b407b80a21eda030c84500d220a45c4883f01de01ec030808681df2ac408f40878f6e20fc3e88891101e02e44918cb509b2073c07740618bde0d4c0e8884900a2018203dc84500d220a45c4883f0fa20c6c00d807b0172248c02b863310d632d426c84cf033206a449b81cf0fbe01740aa8987010e0e3c109832680f72124314807a86370c6c3e187b101720dac65a431b886a2122183c0b5000d045e3e880b912460c1c3198371135e32d42ba819903521f8408b43078fa21d1c546844309b206640d4857900ba06dc157c6610ad208a6445853882b71f3465a4117855e168a034c6ff00d2045c3fc40698dfe1fcc0ad883f00d21d34425415b8fa202b426d8c310846203c08fc22d16b501a63f986ff0ef221240348117956208b41b64069908a069440780ab106e137c08b81cf106a02ac422883709be045c0e782fb065a209427e85f300d2189c5c1887518aa162c1ee831a80d302ac17d832d104a1b3414f85ef01ca19fc07882d106f60e8c183815b00d1045e05585ef034a0a7c114801f023e045c19680c1104a1b340788cea906f02ac42281a5178e073c413883582ae0134684482790b6201e25f8e988fe73ebc4224061853e01823bcc83905cf08b417344458db61b5422246ff8dfe20fc3f9877910911fce3e881a50e8e2a3406c47798dfe20fc26d84230fe514ee29d877911851efe3a384430b02160c2a281b70a3a0434209865b0a711dc63b881568dff1fa441481a5100e1d1c37f84df0886160c2c0810d0a8a1e8429c8661104e1efc02e46ff834a20cc0558835039e0bec19688bf102a20f425f846309fa1bfc37e81510242279241acbc7108920ce422881f9f5e1ffa403c8290fe221223f9c8450c5220a403dc6fb00f51fc669688448f8315f408b854118651e9e2f785968f1b193c10c40e1865e038415a826081c30e24399832f0026133c0cf86450412260c18f892f05b610e42a080e087df0fbc2bc416d85e200ec1f7816d0ec116461988a30855b0ab43d085450b211de606b84788ed70f043aec3bb0eb30e3445b4717856a0cbc1db40d98fa2136c05680d8833b0ef42a288b6825b15f40ce812c8c33186430b89048e13196439c46f1856a) (q (ReplayFast.packedGroup 6 0x17bc55886270e1a19ec327809f000e01340ab815502fa188c62183670e7d06662308829011a00ca02bc7e900ae212a089c1cf178d015e02b8b270065015e02b8829004220fc00d88450bde154405c811305f1015e3f4884b0f6e20cc414805700660664281865483330d5c78c8111820602cc1b889230906137449b819902ae1f8408880e2833302cc49184dd06e20f6a0b7c047183d05ae586883e829725944254057830600ce02b80330e6607a20a4c8450bd2212203ec5db0cb100ce425807d00ae0384019807d00ae1ccc0a488490586052c0b783bf00b6198439d856d02d505de3ee8d4882d71ccc16186a10e7606dc0cf414b80fa0524424803300ae0b0c399814b0c8a1984139414b80ae0cd419d873310c10526019807d00ae21140cc873300ff0ad413f403380fe00cc02b8659036601f41c6897707121ccc0a484490d0615fc32d810d0d4a176c086823906ce0cd419d823f081e1bac1ae8267049e104c1a6850905a205da0a4c84902170e6c422407f8066015c32c81b300fa0e344bb838b0e66011c085807f08920dac2bf810d11d501fe02b873300fa0e3432c838b0066042c36985db008e06cc4bb8845109217a4314814900fe10a42b8867912ea055c3278083171a1cd203fc0470afe01fc28e823d04de099430e864c82931d242c084fd08521c0433c86e70f19042e4bb88c1008e06cc085844902d608ec2bf87d109c5042e0238977108a212431486eb0e0213f44ba8157010604c4208870b11d500ce02b86590e6601f42ed80570a821bdc32c81b300fa0e344bb88450e660cd419d810b02921bac1ae8a491092112417486a10476138c019863b0a35052602b807d036e19640d9838d12ee011c09b85650a3a01fc11e83cb082504de02389750fae055a085c33b066a1bdc32c81b314fe1bac52481af109103f61ad86eb15e20d3c3838093024204dc27e815080fb212c3f4807d00ae03f40a4821300ae1ccc08584390daa1b5c1c4873b019a211413f814b101a104c330865d0c8610f4322857f0d4a160427e85150c2220fc47084d317e620120a5c1d106ca23520a4c0570e6601f407e810b019a0e2442285ef0a8a22dc13f814b0c8a15b40ce880d0cc2052429c86eb06ba16a20cec84500ae01f407e810b0e660e242a288b705d609fa0a5c733071206720a4c733107e0e2419285210daa2f24144410b908a015c399810b02921cec0a58645077a084e15e88488297193c33086650f16208a0a4c7330a8a06dc45b83bd0c8a15b40a482af104505263998545116e0ef42b6856b0ace05f413f85410bde05240a58213042e248c04980ed018a210210bc83f0a0a118a109c545116e06dc2a08733096e21cc32f867d033f15a4445414b8e66151445b827f0a8220141c7814b107d052632b827e8217015c399838d0cb222dc0d9819f042608844118449042e0524341857f09fa042c395883e842f11240db86f70635084e02b81b3116e1ccc0238815057e212432f84490a7200cc2ec419f8cb206cc1c688b701ca1ccc16e8bb681fb21142f780570e6618a407e8389033e1e9413f419f8e66084a07ec8450c5203f40cc88450bde015c399821304fd03f603e88450c5203943d280fc829312945c2851881fb211431480570cb206cc07e827081032c74422407d80fa015c0a4808110950586069844b042e0b6475841498e661f943d7812d899e0e2419881b10259020603e80570e66211404087b3071203340b0827f07361f0c181819f0c8a0c040a48661064a1cec35c86d70daa15ac2b6847d0826107c29c4303908a015c3998389073623e43e1427f83560ef20b0c5ef0e660a5c45b82bd0a8a1f0c0b0873a8217208c32d80888103015c39980810bda0cc440a40818712205203ec057108a01f43fc87b702160202130c6db0daa198c39b410b8f6e06a450a880e81031fe402b81b105fa1ccc07e886901020ef42f688b70a8a1cec327878b0db6198c39c85f30dae15f42bf84130216106c0ab40818e66196413080810cee209a040c4fd0a820dda03ec057108a01f404081a906ba1bac3d7873314921f0c32f82bd035e19141c582738e7619f40db8ea6835f0af439983bd071a09fc32c41a98e6606c419b876a8103015c399884504e60c0c3d7839b0362136c42482bd035e0e8c0d4873b0afa196c04041a980ae1ccc1d181b708261b540d4865b0e6e2a3458443a38a2a124a0d7c1b10e660e340d786588607211403e805704e617bc0cc83030fb60e3e2308733101a197c290873b0a2a06a414443038e660e3432c88b70366285415f427384e601f2180c733036219143dd87b10f8619843d1873b0a821ef20d7c449035e150411d42bf857e2032139cccd107d01f617e80570e660e6442281ab01fa01f413989e70eba1e02139c73303560c042f683bd066e0af4139884886031ccc0d5838d0cb222dc3c0833704e6212415fc65f04ff112415f85690d0606dc20942738c5209c63918f3880fb015c42281ab0e6609c43f187af16ea09841de82bd00f909860d58733071a19641c588b704c20f02138c1ab0e66058c13883bd057a2ee4406427183560bf4399838d0cb20e2c45b83c106820984286851d1092197c224856908250986023815712ea027408586230e91084e14b88b70cf615143e741638c521e9a096c261116e151406983f70871) (ReplayFast.packedGroup 6 0x14c40828b4481bf114c26d80f5184503660d280d88063053c26d884905720ccc018860d0076037c6fa81990ec100c60a7802f090e0ccc26d884905720f7c0b686030dc62734106895b058a1cbc19180f7006105b601782fd01ca0084363816d1089053e0628021009e21243db81b309b206e40a7828503fa01ea142c021105e1fdc409414f8c1a136422180210f6e0ae40a78285051a07f60fe8422851b008442285d70d8e015c1ba893f0c9e38fc34f4285804229ac4094263809e20a211cc167050a1db20d9c021009e1edc06281b9036608f400d80b1847202c211ec1e5004108e60f281fd86de0fc20f2c263102506ce0d987fe8373013c0d981b5880a1ffa0d9c7b700a220a20b3c7fd0e620792027c8491262212468882b90042031437486c7009e1364174891b05e1013e424804f0ce21ec451486710ff600840b387f71009059e1ca8020809f21240278a291029013e01086c70e9a013a062c8490e9a008406182a90ff224c43a6867100421f145148825036603140b387f710e9059e30184cd036a06e40b38ea7113d06d66888515087a2d220b3c1b9082503163a6880f0f8a209401086c710b61464166816710ea03143d48aed0e36123a0b3c453099a0f846888e770fa206ac0b383a30afa160c2468d7e83671d3451488250ce2203c68882bd0042110c0da84d90c1a08e4174810d1d4e190c31887250b0615e433681b30a7a0a44146887507c63dbc0fe840900a608f4132428b80420a26006882884f32d8c40e849884eb13bc41241d98d8e0e4a09cc81102721bcc0ec4273840e276a138c37f072a1ca2131c7f7072a20ba11fcf11145a206211dc9050c322ca40e2c2910cd106d668881ab0fa22a320b1cd11066a0b0c3c041498166395c4f44143824e129a030c74f0f1d00ce05280068043052442281b502c600840a18033019a1bd4424403380c200cc0a481b50042017c424418d8cb20e2c1d4804711d624b40ab4149836a00cc5938033004206d40a1819b108a06340a488490c523b942f387ed1d9e028c05a8a4683370cd43f4418d8dea06343f44061836a00cc59381b50286008442280610bde066c31487b7066e3bf4071419b828600842ce86870f6d018601981b5028600841cc884513ce031c0a488490c523b941cc89e700c21ebc3dd816b81723b3a030c21f00c207143f641438ffe24ec0da411d82860aec0b588b6818f1bd415e814280e702bc063805b064a066c39d4043877e0d9c32c80350486010c08e406f83c60ad419a88db07821964145806f00e61d0c30e8910842f3b3c19a89a704f106d642580210ae621140a481b484271b6c2c586630b9107f64388db683d313a433341d9989e0c7420941b58dba2ac474b40cd819a20520d0c0c1018a1584402419f832e17e204cc3890131066e35d86d7152e152a0c6c33502860b044bb816b8cb2065c1dd414387720f040d3865880c30e64030410385660efa063c661015f0cc41c484cf03360b1c0b0805c81331b741dd40438182010a02bc7b300a21fea021c1f70619008606381031052031c5588057006621140b580210bd2010c057840503c61ecc437801b05e60be4093809911a22c62057c0431562023415387fe8087039402181e3067222d405782fa808717a40468ab104ee010c209850f1631010e55887ff005a062c1a983a1074a0a5c31b871509fa0b3c50781cf04de010c0a1834b0d5905ae41480331e4a0086414805702d603940288021003606d441f416b818e21140b585e91562149438a8627053905ae41480570066023410f87b682cb06840ca805c818f05940b5882900a2203c02b8021107e0874158816501ca20a40b58051101e008441f8033031e006c17e80c682d720a40b28021107e00cc00d805101ca015c59381b482cb212c4148057006621140ec8165031a067c0b587b0833f087420281e8831b2c9c10f87ff02d722fc2ca8a0e82cb05ac3db884902ca2c9c2cb82b9043e1ffc0fe86fd031a20f440a8333033d07f610f8b050ffd05963db821d02ca087c0fe4165898a140c0c583631596119447f842d04ea059445c41fd917e131442482b9043a1ffc0168b05042620541f481fd0666007c43e42138dfa0636016818c83d30d243d941d98fe220a20d7c1d91979067e26e803b0c1a2ae46fa88a7033326f452d405780ae1fa209cc71115ae1c4a04fc7111ad6335202bc057013e040e2b98848813f027c0198829031e0a7c1d2835500ae027c4148021107e2ac442285250bd5027e4148057156200cc04f883f027215cc0cc81030f8602cc78d87aa8207015c5588829013e20fc09c819902061eda0cec2d50fc2049c65a41038066062c5588277108a02cc0818f1b06e2067438a84fd0a1e1e64209819f09ba20b400382d705f2073c4c386db06f9067e14f8997102d0676059829f0c6e2dc4386892306aa17420ccc2770a4a02e4088886b0e2a32d431b82630fbe167c209413980ae027c41f8829108a04e4558819d0066211429282770e261c5436f86270c6e0664424419d854e1ec20ccc29f0bde02b45ac844103a2104c40084dd1229027e4148057006615cc424829f068a066404f875f0f6d027e0cc809f02ab0d0c4d3875b196a1f84147409f8332015c2b988491052211401984bb1562163435480ab0bde189c04f88570b31027e05589af053e))))) (q (q (q (ReplayFast.packedGroup 6 0x2364006414982e615320a1c7330dae1b4209fc00d0a22148c77a84130b7a05a42d7413d89fa19d43e840eb801a03ac19784308273242c00640c9801a1b6c2c285fb0c7a19742cd80c9092a1722091c00d0b0a27c42fe89630475048600686db0b0a17ec32e80c90b7a171c4ec86c307be115c1bc4113801a3b54493410b801a1d4c23080b9135e2afc00385131e9e3b52084c0b901ca030c00685850bfe28e40f581ae818700340f880b91969020e00680b90e7a07c43a98abf0dd6194a010c00d03e2226200ec593001b0074414800d107e020c1e88108803b0074010810b1272030a088cbdb03910436593880e8217003400e8021108a042c41f86c71052030c08680ad02221ffc7d7894f0fd20b2c1668815066600bc51d84af12d90446006883f021a02b478d8082821b042c4148845001a20fc3db805100361ffc05c83830f5a32d408987e88217003441f80830a6604263ff8c97004103de05c84e080cf1f2c3f283350ff50156378866f0aa500c62888482801b0084230800d1052007425d80550062212c424846309fa2a12018c01d0976019c23080e50062020c3f4871d0369037e64f8cb901463aaa018c02108c20034414808300621ffc659880880cf007425d843f00ce020c0108461001a037c3db8a7d0ff9037e033808301be1ec464f8cb90652269c0f78c5881bf019c04187ff015632e2033c02108c2003441487b7010600c400987e8806300c4422405592ca007600e883f00420154033407783de02d417c4055908a015406f8aef00ee06ac07b81090ffe0cdc1528848821303dc06f802100aa01dc0d586c7003a3ce427e8849021a0af4688827f06ce24fc32786a108860416141846281ef211402a85ef19f6037e06f801d06f5037e02a88450062037c03b80f50ece203a06fc0770356015400e81230a3e212a02ac05501be01dc0d580f7020a212459c87fe820b21141cd80df80ee037c3fc8cb7027103de02a807701ee21240b187e881ef042c03b80f701eb147c07a40f780ee085c3fc4077803a01dc41f4097812e119a07ac0cb189e0f1206cc1090f6d01de03b87b70177025c538407780ee1d9c02a40878c9e14e203bc36d199a0154010801d001a021c053882100ed029e0d8801306621fe465b8c74810f06c43f1880f12ae131a03bc1b10fca24d44124067803a0a2202ac28b003b029c02a80670fa200740888849015a069426d8077004202ec37d80d902a2110c09084b9047100760438055003a21142f7821d00ce02e465d408780f602ea033c06709b603d2033c01d01ea021c27e805500ee00840338b50810f2114043881e81eb00843db8c790177015441440a7804201dc374884500aa02ec05384db09b2292407a8d1301720b4c45940f586ae020205dc077108a18a401086e9003a015405384db09b229245e887b706c604f409f84cb1055029e422807700421ba402a8067149101de00e88450bde015401080c300ee1ff44228d4f003901de02a8021018620e428b82a90cde0074422821d09da01dc26684db09b20f7c41786150baa020416982c50dc6029c35b86bd0285029e26c84cd07be007410e8021046a07142e6408183ca1eda03bc0550042030c41c85170552007410e892301260fd405d80b3014e001c3db89a705aa18ac1a180771436020438a407780aa008406188390a2e11f4154866f003a0874415817700ee24dc5338693038e094c1e180c10d5e31f41cb83268103285c3138080818b23241c9405580aa020c1e887fe810707640104081908a17bc0108651173e072c6c8407788fa05dc49b826c80d7011c5af40558fe60072027c91d10b100c60e88808803b00844228031003a013c3f380c30df618a45038bd107d60d8c27e80b902220674459404f803a00c4337802101021fe442286e9149222f40d5863306b61f8a00ec0310042211403584d9009e015403b802100aa1364061889d1072145c53b8755000e00740eb835901060ccc1024083800e204c46984c1012617dc6ac81ec80ab06c419d8a6f00760084422852d04e62d0c4ed404f8042013c03584d90062211402a80778c52281c033c35d0846344a02ac0f5009f0e6401880c500ce0f441978055009d019e062806b0062020c422862900420e6450380770f621fec4fc8067034101ae018866f108a1d440358cfb01eb0084061882880d700c4035884501b2037c31486ab004101ae0188021108a01ac06186290d2901ae0358829018b020c33880c4810700c401086c70f6e39dc3e88083072503ce1388824810706ac010832f0e2e0d9c5af86ed059e2fd40238975041a055c090808318020d4400385f7049e075c29b40df80421b1c42587c7072503164078081996e145c079406b80d6008401886e9108a29242028077047a1eda03bcecf06ba02e2027c845004218a437487fd17a2292427e835d03561c5c1b38b5f17ea011c09b820d009e055c26684e10af601dc4ed406b80aa1ffa033c84500421b1c2f486290dd2194471b806b190101560408030809f20143d8802106ba1fdc0d587fb065e1b8c38b894116be13844b940318fd22124010804f00ce053c018884900aa1ffa018c031029e136c42482b9018a098c06f80b303c60ce434d81491cae11fc49b89a10486043413488830c05037e06f80210ffe20540ba884081bf0084363890701be) (ReplayFast.packedGroup 6 0x9842094181866a2b2476789a705ae08e400340c98db619940644115822a050c25d8e9906f9051612e840881ab13bc424400f80961c4438a80210636068400a841d07b209f41b8800f07620ed406a88b68287008441f4121804220fc09c81ff10510456010818281ab035408a411b83c60c72062c02106360684208840d002a0f64137826d00060aac12d4065840a005413740418a4a1d5a016c2b108fe0e74020811a804300b40c0802d08d60f0c1b78021018a0484233806506360c141e0846b1092050c3f487271051050e3fe87fb0fc60da44c0835508d5048601683c300961a4c062831b005a0c141e1836f004204840148719077500a658d802882431fec51982a310090316016831b060a03141ef402d909600b40108ddb021324ec3ff40c984160c8a018c4450602084a016c8150442212a010c0c903021edc064802d00421ffc028882901d61fa40c2836f006207140ec8143082500861698121004220f41bb8519087e2542018c0c901d600b408480310c4e08445fb8144842307640e286e306360bf40ef81f31e6a104c00386d7053507361ad8224806303ac084836f006205160a28c3f10b500c618d83a90dc600c2084c6e306361fe45fd83a90063246401886c30daa1b5c14589f28063115479a82530422077c12c8412805b03240c087b70192212c0848051105203ac3f4802d0062061641e85191a0d00b606487b70212014441480eb0fd200b42648d07107904263db80c90ffe212c1e88139021220a4424802106c606141bb82868303012c0e6825305b208440ef82590302285a0e6c31b07860ea43718f35000e052616d824c8247073427b825f02a500c61b782fd07e207140ec8030823f0b6c229811f01b6374c0a48090816f06cc05b840a823f001c28880a5084a102a016c02d023e1f12018c1f3006100b6264802d0246047c7328874823f0bf40f981df06de07640e2803081930adc425804b054e032408f42a7856e0cdc42540c981920e8c02583df054e1ed2233c6df005103261e183c106de032442483a300a20f7c415884d06f90f7e36e83ba87470f0c1b783c101920c6c232830587860ea423383ea828b1b6c18d88910dea197417583a30b7a0c1439a85c7028a151c1ef43378786012c349833703e2073c3db83c306de0f043ff845f0fca205c6b7846b8a4a0df222fc8cd06fa025429243378786012c349831b078606840d785d3066e0dbc1e0845f08d61ecc3f28817187e208a235c3c107860dbc18d83a908ce1194519837d08d61ee454587c288d713f423a846f0a4a02540c384d70dc23532233c3c300960fd438a800708f626ba232c7e30f62200461f880c82db05b442441299e6a1b5c2888915000e1394094854709f5117e25288a5184a114c56383f2888f0684220c1d9082510fe4248d97095510f6026815680633cd40b48413000e095c5ed80a5006110e62388cb486ef0cac1bb44358516104c0e281a0801b36b4006423184620032014c029001910c6673800c837706ec00643118622003205fc0bf001910b624e800c884f240c00644238db2003220dc513001907e60fc800c8833111c006440f91f600320a2c1450019102622f800c86e70dcc00643ff90da00321fdc62d00190fde44a800c87eb1d4c00642e185c20032092c1250019089e113800c85430a8400643f3916200321f8c8af00190fbe2e2800c87d721dc00643e98dde00320f9c1f30019079e0f3800c87b7156c00643d58ef600321e9cabf00190f3e307800c879b290400643c9935a00321e2c83100190f0e323800c83e307c400643c188da00321ddc5bb00190ee62ab800c87671df400643a996a600321d1c6cb00190e8656d800c87371ddc00643978eea00320efc1df00190e3e3fa800c87071a9c00643818ed200321bfc55900190df62b1800c86f72aec00643799d1200321bbc431001907d60fa800c80db01b40064233846600320edc1db00190dc673a800c849b0934006436f93e20032112c2250019012e025800c86db1ac400642498492003212bc2570019007600e863e86d71dbc006435788d600321a8c797001905660ac800c869f170c006420f841e00321a6cadf00190d2e396800c86932aac00643459666003219bca4300190ca62ff800c864724a4006431d8b9e003218dc58500190c3647e800c852b0a54006430391420032180c5fd00190bf644c800c85e73d4c00642f1911a0032175c5fb001905760ae800c85d31dfc00642cb9dea0032163c3f300190b16444800c85832ebc00641418282003215fc8e500190ace421800c81d303a4006419383260032158caf300190abe590800c85530e0400642a591ba0032087c10f00190a76213800c851f28d4006403d807a0032146ca1d00190a2e719800c85133de4006428594260032139cdcd001909c650f800c84c72ff4006425394e6003211ece7b001908ee4c7800c847322a4006423598f6003210bcd01001908165e1800c83fb300c00641ef936a00320f6c01d129507ae00e894c83b318d400641d38b5a00320e8c6070019072e1e6800c839300740e941c787a600320e2c649001906e61e7800c836b169c00641b387aa00320d7c5ab001906862d7800c833b16c400641998b1200320bbc587001905d6478800c82e718f4006416d8c1200320b4c3c900190546305800c829f)) (q (ReplayFast.packedGroup 6 0x5cc0e8810f016901e610b803a80e3054415a81e7065e0914710820916be067c38b400f8296003a01ecb05004100ee0a88180801f20fc007800102d614cc0418029904a1e7c3fc400f801e00ec000816907ca00a40cc81df02ba0d2422a851111220e040c88070805300040b4891707e600a443a85f102ee106c0ec8f35069604544488191099e1b54361403b807600f40b481cc80e3133c36b8232807b00040cc816904a6077c0ae823b08aa14440f58289100a064426785bd046500ee0b481cd000205a407b83f30052201429185110596104c0bb834b101a0644267813e801f0004007816907ca00ec3e2880f104a1fe416681fb0c0a21d41c083f30a22057448b403b801e05a40e68020806f05dc209402989061af422a8f350752106c0e28412804300043fd879f0fc5003e0ed815103ce0e840a084130a22245c1ab400585ae028c17a4001800a000416981d5028600040108005107e00a400787b70506025a007c00f024a01e4216402982860f14000400f8076048a000c001000a00f40a1800f006e021404582e700520084038408b804204aa042c3c3004220fc01d804b0ffa1f8c046843b02be08b405f870f06aa142c4c0841306ce098201bc3c3004220fc01d86e306360c041a28303081e073c0ef8919000e093429f845d082600dc04d808501160844173408b931a20fa042c02102660df201bc021107e1ff43f1808d0e9a10ec77d815f0bea0812007c14307860084000883f000a00f402586e3063610b404684bb0e221c543fe8b1b0e32329c27e87d9019e198c312858f04aa1d2c0b2800f105610ac2ae85310e7e0e4402e8047029a04c40478148801f008441f831b060224140c14001800a00f40a18001010a1f541be84fd006e003c25d8b2c801f0df427e87d507be0f0c2778021109e219c25682cf06b2217c17181cf001d00de1be84fd07be0f0c09c87d509de0cc437180211006203440084bb085612b440280d7001e157424881f30a62001c6e985c115590006002803d028600dc19881a3013203d41be800109fa26441be84fd078603d42778021109e219c25683cd001e217a01bc30106620c6c1e1830d0606103c2d981df14b6011c01b809d0d8900f6010824110521edc010803d11c2022c0a1800509de008437187b7161e0f0c1ef87d507760df409c818709ce13f407680c10abe248429884d71846126c36085c10755022e01e8143000a02161a286e300420c6c1e187d506fa103c0998919049900f60a1800502a603d427780eb0f6e00841be84fd02a900061be8527019e0f0c09c83bb0dc6008400082db08260f64126803d0116023c04283ab075e05342df814482ab122c0aa8b7908c9055642787ed187e219a0a9c021028603d424580050f6e0c0407a86e300420c6c1e183df06fa0c34181840f09fa077c52d8919049a116c23184b110bd050e002812114fa048400280210482085c47680050246008441f81f102b5048e16986e3041a0ddc219832b05e231b2090c2df0ffd00ee1b9803b02b1046e6f38030818b06ac06240c9966e032208ac2db020b0f340d040c996ea3ce45e687ae818b2dd479c40b5800e072c0f9819c8063257c4344005822a001405a83c1045a012c1e180310e1e142c14c40bf8096192c46b40b5822a00143a680210faa01c641f884902be20a2026c1f101560132002c84b028604541098121019200140d480ab039207c4026c1b707a6249c0d2804d01520534286851d0262104c63e83ca800b03241098115024201c41a180b5004220fc2828105004207d408d8005017d02d608a8213024203240aa80718286048c39981c90db60c6c01880b505aa26bc038850d0a3a09f40ae407183561ccc09b857f00e2054c27b8b5d02b902d60db8733023a06ac06281b7000e1bac05a804d0ee106de16b80a307a5048e18081ab0e661b6c18d811b05aa0e5c27b86d7036e14344ba870882370d440e28301063607c40a081f50db6001c20986d70d1d032610980210652078c0ff8021022a084c0908225107e046c194831b03c6074c20f80c90a0a2e0c2e58441004220fc28286db0dae11641f781bb02090326064830b02360ca418d81e303a6107c36d814108261b5c286868f0246001c05a843c8247046c0f1831b05aa081c09142258e6601ba090c84b0242050e6668142824320541098225022a048411c83010fd21ba40d58021063607c43488f3909fa14745e8862707060dac13e826d029a093c11542398356008418d81f1035e189c34887e90fa62f42112c21306520604090406582e601920eece0904f5072617581dd039100c618d86630daa0764018422383561ccc09b857c83bb19743a3817312e104de0d587330a8a04dc45b865904fd00c60ee803081df344407742219a22110c15e81730d4907260e4831b0cba1d1c1b685bc83931b6c18d865d0e8e0c5a012c1c9004a1d943c1421391861ffc42582cf097a355435641bb8db60c6c2a083dd03762e0201cc733056a01fc01c865884230d4c07d420b9a22110c163413389d604ca09cc04b0e2a008418d830d083a064a03cc13900f1081654f821280f3008418d83c303e20fac1e2837d06d6107413e83d904da26bc000807883ff0ce41a78045040e001c0fa8294830720bc111837c818b07c4010831b0c4e0e0c1b5826f018a001c1d883a7038e) (ReplayFast.packedGroup 6 0x37bc02f87eb03da02f2007c08f001d007621483ff0fc5003e000800f0066012c230800b07860eec1be874f0136007430980af0a4e033c2098177032500ce00086cf1016000400780330ffe002c030849710b62244142848910ea379c00082bd0662004c0d183b716be0e141c3804711d621ec1528263155e001a030c7ff08c2015459d87f90132000202ac00100160cec424816d0586079c1598173048a00544b040338ffe003c23084bb0e3900ae00580651091003e41f8033001e0154000800b0d9e00ac6c6800100160f846f980690912018443940698016018442c40558066002c61280d50002002c0244033907e015401980010d9e194400585df0b6900ce00780330002002c1f08df300da01a45ed885b091221d2034c00100160f846f9833101ca068c05680690aa60af41db836716be0e1c023854f02ae13f4048885b09120802048cb51149e28f2036c00110021224402405d81262eb2019c84900aa1ffc00580d3001e002c612893d0002002c0b983e108a61b9402e80330a46144413c803708ee0ea408f800680bb1b942298173057a0172019c00b016e00cc036405d83320b640ef841904c60fa413786f9033e011c27c84f116be017406e817a810b06640ef81ae80db0004372845307c202dc20580070372246408f80db1ba600dc27a809080ab002c036884900aa0196161806480db002c0078013184a0cbc337855300da0324300406d8016203c40087b10856394430040558016003c009832f109205b416185e1008300040f382b303de05cc1fd81b3007e19b461d400f80020154042800f0082025c0008055010a003c020800b00da19bc309846b06fa23445c9814080db035402a404180020cec036804109822062036c001001621240b6874f0c822a1416186a5082e16da020c33b0002012c1e1846b04ee0ad40f38371047a099c029888300d9003e4018451001e000422984d1051a0104025800b07c20f0c1be8277056a079c13c837103fa014c23d81ac810b000402a80bf001e002c277861310920214005837d11a205040e780d7102e1ecc61f87e481af00040de845f0f5d003e025800f003902fe02a808f0135015602a80be81a72f6c42d87c51ade1fe205fc0010d9e03e4010405580aa20fa032c1e7109205b403240558ffe032405f8055017e1ffc42482c302da068c19d881514ae0d9c54081f703ce091205fc08f017d03265ed884a818b130441240bf8ffe04440b68849017b0004161800b02e60acc0f3826f0366099c0238883007e091a057c3bb0e9e379c43340a3800210440f4407982d213740b8807880530f0c18283f507ee10c2005c00b00520f7a04dc2e1109100a6014808f880e0002042c0010fda06f440c4029909213bc005401789fa0df2007c0170001002e425800b001e00a426f816904ae01e61ea839a802f1f8c0de87fa8017002c007c83f199a003a005c02909b2002c04d829c8017000403c83e3001e021445580290e66136412b8169001e0dfc58a82f30d7a1ae422b80bd0016005c27984030342196421b8b670e6d0216000807907c600a4007808509fa3d0a042c4d904ae05a41bf82f308ae02f40058403086e106c2094079805213640fc825702d2003c2298427010a023c03c409b87e2049a047c38f082501e61f98093051213f403c8bd900021ba414484fd02d2203420981bd17a232040bb87fb0c4e14c43ce810480f30a2427e878500f1021626c8453084e095c39985410da62e142098659075901e620987e303b209c203ac4dd02d20744113403b82361ffa014c84b164e003e01486910076203c007802907b61fe464b80010e6601a404c403b8002003c014803b0bca137c0d58399011e01d4198883f0ffe2ed414b88b70896034c41d4075902a003c01480b5007501ae44780008077000401d884909be06ac1cc83db011e1f8c3f68bb516ea0aac15d88b704460d6c37584c1140e1f94313833116be112c06989690b4a04641368c81028e2b3201dc2ed08863444286895900e900a600780291096085c000803b010a00ec03c809b109201dc0db81f1035601ac41f80a3098613f428e850d016a355420982ef0e02076405740b58f3e0002035c001037a205201dc0df007601ac3fc407989b21f4405c82f280d70b740f88217036e01e403b806b0136019c3d787ed1092130c3758071014613f438287010c4e02be67c840f000e024c4d740a38e6606ac09b82230afe0ff41fc81d280e338b400040299096003c01487ff00d6031201cc21d004100a60078029007201c403587af179a1fb204dc1d1044100e60d5806b019201ac01c87ec80d705a426c87d107e212144a9847c807300040d5806b109217743648d8d007101ae10580ee8053003c00087e302a206ac1108071007221241eb87fa801f003c3b38028807b00041c48331002602bc37a81028053000400783db00d600f401440998f3e2092035c001001e0f6c0d1833100d201ac2a984cf07120edc1558161116d01ae19881a3057a0edc0b78b5e807b01ac27f83db007901ae0358869011f068c047406b8002068c1ed808f10061fb42f28099146e0b3c1728b750126055c035879a813300041ed81a3011e025e3f6879f1031023e0b484dd015a0f541bc861b122a115c1e6844681171b5c1f740858f3e1eca03bc1b70d7e066403b80068107))) (q (q (ReplayFast.packedGroup 6 0x1c5438884fd007e32da00cc003003a20943f281e315922c8c35f892700320ba2021c071005500fe1e38077079100ae00e802b04ea208a015c01d016a00aa01ec00b10b613bc42c402b8006212427787f904a209ca010c001000607c4005821d0c2606ac03b803d055e143479c401d8026000c3b3801d0042000c01587e50f660cd405d823e803b00744248d1100421ba4001800b00861f940f1833502da0b0c1ae8703199a189c40c82bf0d3a00fc0ce40439092008400181f102e60af4133824f06ba1552010c0030ece000c16e8067004200ae1eb80008043007400182dd00ce21240b187af0006058c00581f100ee05cc15e826f03421fdc00a83950fdd00760028013816a2052008c76700050016001819b164e0012007c0030336212400181f102e60af44d3837b0022225a002c003000a269c755830705f5000e007800300260074399812c803b000400780130362000c399800b07c20074010866f0056184c0238043042a150436984d50932251435e86b908b2104c0c986170431011e001801d07be2092021c00b07be000442d87f91dd221d2015c00f0006004c399833b00fa0cec0d88733056a0efa010c0010e66002c1f0804f004200ac01d88250e9a208a01dc00103f61e2c327803b0086150436984d5022e1262021c8750e9a21ca015c8490e9a1fe200ec00f0026000c49d801c804306c4399816d067621240158b4a803b008400087fb0d92007415a81e705a20cec0d887330086333426d880280770c5400040138076003c00980528077003c00980f51095004e00780030076038400580130fd100ee3ff803b0f6e195c40a403b801e06ac3ff80030e6604741a08861056a079c16783670cb2011c137862701f900e600083e11226085402a402b85861ccc005865908920ffc35181790d09000e0078003007600e4000802b00161f54456402b80be1f544488001057a34443ea81b10d92018441285910dda00aa030c789000100e601d8003001e0004030893b00021ba4364880d057a00e4015859080c317946c9405f901e1d3440640538faa036201dc0030016004a01acbad020100ae0b98d1106ce0e1c5af871f0892021a009c1850f6d000e0078003000206c43ea8013005601a4000800b00ca18bc3f5402b80021f8c02f880e802721243f48001057a05cc688816d058e00ac009833b03ce018c1508449048a014c4b0400380021b24405800f001600d424389131092000c01d80610fd20af40b9800f1a22002c0b682b3058e079c514869d089200fc0ee88e8807f00040d983fb007e221433640038002212400588010fc6178c001802a806b023c01a4069814e0312032c00100bf19cc61440558a320a0c3dd403d8356002c26684530fa200f4213857b0576113a01ec00107c2133422987d1084e3db44518263082614f42518f130d5e0c4a01ac001001e212468887ff02e60af401e81b100aa1fbc0b681e700260cec34e8035077d015600081b101ca212415e8d110e9a1b2400583e10732135402a87f9176a12841c9405580020af40b9800b07c205b41dc81e700260cec34e806301a201541df82450496001c229861f178100f60008849057a003c688800b07c200f428c89130f721ebc25f816d0772079c3dd82a109460fec340403d80021ffc01d8849001e002c01e885100be1fba030c00110921d34005885b0ff2017e2f18002807b000401d800f109200f42f187e90007000415e81731a2205b416381e70d3a0a84214844907da007c0f78247065e220c148821b04d2000c029403d9a221d34005885b0f721fac1b28095058e09ec172844903c2205a01dc849001e00ac3f4403587f6092a015cd11058e11240b686f100fe2d7c030400f8002003c005802b001620f2019c00b184a0122015c4c50091007600082b503ce0cec0d18c290cb200d4023824311060992007c01d001e0f7a00ec00f003a00ac019879100020e2419880130dea01ca019c1a3007a2122015c00f003a00ac018cb27109500ae01588490002205444981a30dea00c40b982bd018e0ef41b3838d0cb20e2c023826f04d623ac15281df0c42001c4e0809d036a063447a81cd0ff100c600086f500160cec0b682c3077e16e432d824a8057203437a86f1004100760058c25001e007423084e7006200ac019810d00d2302c04b8d6f0f8900ce1c4805f00662cec44840338002133c1c4800b07c21bd40b982bd077a069c0cb819f0cc20c94350873b0d761ae436b844d0a960fa424f891f01b60a940034031803a118401d8064803b00cc086801d13aa224200ec00b0066003c00e810d012e00c437a809100d9025e42d8def0f7102460b9800b065e05b40f382c7029e0e8422640338002003c00e83890016309402f8091043a00cc44888670c262fec267800b010a07340d981b91232001c79a80a50252150c1624033871200ca048c3890016212437a8173057a031c1de832f034e067c3f687f9039a19840dc817e80bf2034019c6f502e60af41de817d033e198435087870e7500760058c25001e00cc0328031003a212437a82bd00be01b60348d6f164e1f12034c7f91bde1eba02fc17302da079c16383a10d3a06bc2268661001a240200ec80f101a1ec43fd8e510dea017c0b9801c80cb003c42480c7068205b4030c0bd005500ce005884f1002216c3dc8859102e) (ReplayFast.packedGroup 6 0x4e00280111bb6004c00280110166006c3f440118022024c00f8b170ffd004600080050012136c1648011043a0064025874d14ee145c211802105620d1c242847f1ab2273c00b822d0c26001c0dc828b0d66313c0d781c1037e1894335829300b2016c0e18327089e03fc2104019803e002400c87d103123c64425401980220064337821d0039006600c884b001204f200cc005001221240fc8011043a0b2426d890d056230c42428d59139e001c1458017000a18c400484db07d20e5c2c78ac30d121a2c2c1401780060cf400c4011800a002416484db0022145c00b848480230024008866f00461fe409e801d800a000400482c909b60072011c005000200442ee86c900120b2426d820f004620f401285150052104c412802f0ee60ccc25982090c5e14d436a84cf04621202014c00500160004004801f041e20f41f085dd0d92241c10a885d10fd00960008005041e20f400482c909b624341588347090a3564003887f0516075c25983e71606080c214853106c1008e42580050002002c00f80110bba1ffc43c81cf041e0f840048023120e085441e884109660092011c001000a0b3400482c90d92136c48682b1090a3564003828b04062b0c11b825880231fa4002800910920b240b68010803b0084158847f139e184c1cb8f348033001400484db121a0d1c0164017846a0a2a008c0050012136c11381e707f60a2a004c00900520004002800300220024059801d1072062c00c87f9002e02840f1833910b60bdc3cc84fd022500660028001003a00246ed8098802f006c3fc401180120074014810a8013008c0088009003a007c00c80170e4e00ac40040178316005c3cc402b80f2001200cc727101d004642487ff00320042011c01d08d6212a004c7e900020014004820f061e0014000820f0091004600e884a8013212400480190ffd002600080050006212403a83e1003a0a1440787f910b605b41dc82b303ce13140d781b9006e004443a84d10011008600284dd05e500760848005016607c41e986eb069a249a00dc001000a212402282490672249457240118002178c0b9816d05720f9c21488ef0f51002e072800580161edc0008021000a007400880290036216c1f0821510ea00ac3fc80010046178c25a402b8002007401480210022006c00283e1042a21d40f8801f027600aa00dc021003a00440f8801f003600c441e87e908020be2018c0010d920084002801d00220f8410a81f102760d7a015c82501e22d5a010c01d005200c400e80b9003e0f4c00d87b6803b1edc2a8801e802307c40b4825709b20fc41c781271a6a10d2007cc8900010016002808f1091003603b8174800b000c1148003001e1edc006800518f2030a006c00d03f200443a68005080a03ca008c0030f6e003c00d800d03f2001420280b0801f0004001800f0fce00343db81f910560f8400281f102e6004416983d30002000c01185e3024e0b0423d84b5006620ba008c0030101003e001800d0f6e07e4002800f06560792006c003000a004400e800d03e20c44014885b08721fe2006c0030052003200ec0030022001401488388023000c0028b270186000c37d800d8e820072002c0050017090400f40058f6e0014006800b18f211aa005c0030f6e0014008800c800b00143db80210056154400540338dca040402e83468017000c00081f90016178c1f087fd0fce008c01984b50a5d00ce37288f7006900ae3db8021000a000c000866f02da07e400585e307c205cc15983b903ce0ae404281b3000e04bc29784b5118e0c52010c0030df61edc00f8051031e059a00fc00310510076000866f02da05cc16382b303ce0ae407481b907f61a7422680590cd900660258641045d001600182290f6e0014006874d0f6e0014006801900ae014432084511e4a04d200cc0030023012c33787fd1636027a007c66f02da0acc15c81ef01d206cc6da8040801b000c40780511071001600180010f6e00140fc85190016178c006800f0a5e004407380568023000c00088130fce0c243fe400f80021edc374800f00a2015c3f1837505fd003e00184cd08a61bec40987fd059a23cc6d2400d8002000c3db800503f2002c2f1833f001a14bc0f7801f09690036002800108a61334213866f02da07e41f081730772079c0d78d7f125600da002c0030df60cfc3a0800500f6000c40980b50fcd002e001880100a220aa002c0010cde05b407482c705660ae420a85b68007000c10b80110032000c0058005001a205c3d9882500961b74277871310223bb446884131032032c06780a3156a1ad456487e4801b00640068733085e0014425400d80021e7c00080330002001400c8003001600f442484ef0dea1f143fc819b03c605b413982c30b7236cc3308875001a086c36981af03a62a3c753864308e6022a002c0010016001440b87b3001e008c2f1802b0002001400588170f66003c00e8c3f003219bc1f082150a8220646668020803b001400e402b896a206a00ec0190006208c37a80cc801f001437d801900060b7403387e51aaa0d745928224800b000400c800f0f3e0004337800300160f840028733007207c403787af0c26039c0a087ef042a150436986670d6e1aec154400f80021e7c007401980061d9c000802b0cde0074001800b0086205c3d988250096006410e86130786)) (q (ReplayFast.packedGroup 4 0x13c0028825002b006c4c24013800e00343fc8011000600240f8802d005e004c58080391049004e04980288023212400380090042003400c857300a201ac00e400d8086000a003c009007a00ac4d38027000d000e0048047009226bc0db8077001a19bc00183c907d6008c0e5800680070024006866f0092000c0088041109500460048047006207c4029803f016a0072006c00903e2011c03b81b7135e21240b98083001a068400a800704da0a3c13781c70502011434b869904b6012c0a68107082213f431180370b02129400840098242007c0048013001e0b9a002c03b0009000e00280030099014e071800480a329f4002404b81520012024c21f000900462318010808f02ac0024045832a0012021cccd00210106586801080130024046402790ca0012005c00b004d00560048014807f002c4f3403d808a0012000c319000100e65678000806f00242944035801203ea019cb7d000900c678d8004805f1404008402d89760042015c339000900a62348010804b0f8400040238c260002010c0030fcd0076001881280370cb40024019800620e2009c009000621240b980130241005e002874702e60ab41d9401380961d34046822f0ff9004641f8009800200140088017002619bc0598009079e07c400e86130282022200bc5070009) (q (ReplayFast.packedGroup 2 0x540c583551e4a3dfc3f24001800a001c0018009001a003c02187f9053e0d5405a8ca9073e0e944fd882513760d9c00d82d3099e0c7c3b18033064207dc005887501820002006c00300860062002c00310920044002857306aa00d2002c0111092001c001800903e200343fc801306aa00d43a38017004a) (ReplayFast.packedGroup 0 0x903e2000c003800500020eec00f800f045a)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h3 h22 h28 h29 h33 h58 h60 h64 h93 h94 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u7 := Z300
  have u71 := Z301
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u45 := (R u37 (R u33 Z1882 33) 37)
  have u53 := (R u37 (R u33 Z1883 33) 37)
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
  have u67 := (R u33 Z3913 33)
  have u86 := (R u33 (R Z4003 u22 22) 33)
  have u39 := (R u33 Z4081 33)
  have u103 := (R u33 Z4082 33)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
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
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480239 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z4022,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z943 u3 3) u17 17),Z1865,Z2679⟩,⟨⟨(R u65 Z415 65),Z4152,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1158 71),(R Z2167 u122 122),Z2886⟩,⟨Z579,Z1358,Z2342,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z764,(R u29 Z1568 29),Z2486,Z3489⟩⟩,⟨⟨⟨Z158,Z4045,Z158,Z158⟩,Z976,(R u101 Z1938 101),(R u101 Z2742 101)⟩,⟨Z470,Z1202,Z2221,Z2909⟩,⟨Z599,Z1390,Z2372,(R (R Z3234 u64 64) u191 191)⟩,⟨Z795,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2570,Z3823⟩⟩,⟨⟨⟨(R Z190 u67 67),(R u33 Z4087 33),(R Z190 u67 67),(R Z190 u67 67)⟩,Z1012,Z2053,(R u86 Z2794 86)⟩,⟨Z493,Z1225,Z2238,(R u121 Z2944 121)⟩,⟨(R Z675 u142 142),(R Z1444 u124 124),Z2414,Z3292⟩,⟨(R u65 Z843 65),(R Z1658 u94 94),Z2630,Z3954⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4133,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u86 Z1114 86),Z2117,Z2841⟩,⟨(R Z541 u67 67),(R (R Z1309 u28 28) u154 154),(R Z2270 u124 124),(R u121 Z3039 121)⟩,⟨(R u7 Z716 7),Z1513,(R (R Z2460 u64 64) u176 176),Z3351⟩,⟨Z899,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2654,Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4028,(R u65 Z62 65),(R u65 Z62 65)⟩,Z948,Z1869,Z2686⟩,⟨⟨(R u65 Z427 65),Z4157,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u71 Z1167 71),(R (R (R Z2191 u35 35) u41 41) u171 171),Z2890⟩,⟨Z587,(R (R Z1365 u28 28) u155 155),Z2356,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z772,Z1586,(R u121 Z2523 121),Z3505⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),(R u33 Z4065 33),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,(R (R Z996 u28 28) u148 148),Z2011,Z2764⟩,⟨Z477,(R u86 Z1209 86),(R u60 Z2226 60),(R u57 Z2922 57)⟩,⟨Z632,Z1421,Z2376,Z3246⟩,⟨Z799,Z1638,(R Z2588 u122 122),Z3866⟩⟩,⟨⟨⟨Z288,(R u33 Z4095 33),Z288,Z288⟩,Z1020,Z2057,(R u86 Z2798 86)⟩,⟨(R (R Z514 u3 3) u9 9),Z1233,(R u60 Z2242 60),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z687,(R u29 Z1451 29),Z2427,Z3299⟩,⟨(R u65 Z851 65),Z1752,Z2642,Z3962⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4138,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u86 Z1125 86),(R (R (R Z2143 u34 34) u58 58) u170 170),(R Z2856 u103 103)⟩,⟨Z551,(R (R Z1313 u58 58) u154 154),(R u101 Z2304 101),(R u57 Z3106 57)⟩,⟨(R u71 Z736 71),(R u29 Z1554 29),Z2466,Z3384⟩,⟨Z904,(R (R (R Z1842 u34 34) u35 35) u164 164),(R u60 Z2658 60),(R u33 Z3985 33)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4033,(R u65 Z66 65),(R u65 Z66 65)⟩,Z958,(R u101 Z1901 101),(R Z2697 u124 124)⟩,⟨⟨Z436,Z4163,Z436,Z436⟩,(R u71 Z1174 71),Z2198,Z2898⟩,⟨Z591,Z1372,Z2362,(R (R Z3206 u94 94) u122 122)⟩,⟨Z778,Z1598,(R Z2537 u97 97),Z3548⟩⟩,⟨⟨⟨Z182,Z4072,Z182,Z182⟩,Z1001,(R (R Z2033 u38 38) u39 39),(R u86 Z2783 86)⟩,⟨Z481,Z1215,Z2230,(R u121 Z2936 121)⟩,⟨(R (R Z651 u69 69) u93 93),Z1426,Z2382,Z3253⟩,⟨Z803,Z1650,(R Z2593 u122 122),Z3942⟩⟩,⟨⟨⟨(R u86 Z293 86),Z4106,(R u86 Z293 86),(R u86 Z293 86)⟩,(R (R (R (R Z1046 u5 5) u17 17) u22 22) u53 53),(R Z2061 u103 103),Z2811⟩,⟨Z523,(R u57 (R u29 Z1248 29) 57),Z2253,(R u57 Z3011 57)⟩,⟨(R Z701 u94 94),(R (R u29 Z1473 29) u157 157),(R Z2434 u103 103),Z3306⟩,⟨Z879,Z1756,Z2646,Z3968⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4142,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u7 Z1132 7),Z2150,Z2862⟩,⟨(R (R Z571 u28 28) u140 140),Z1328,(R u101 Z2313 101),(R u121 Z3136 121)⟩,⟨(R u71 Z745 71),Z1558,Z2472,Z3390⟩,⟨(R u86 Z908 86),Z1848,Z2663,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z4041,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z968 u67 67),(R u101 Z1934 101),(R u101 Z2732 101)⟩,⟨Z456,Z1187,Z2217,Z2904⟩,⟨Z595,Z1385,Z2368,Z3211⟩,⟨Z788,Z1606,(R (R (R Z2563 u49 49) u58 58) u178 178),Z3756⟩⟩,⟨⟨⟨Z186,Z4077,Z186,Z186⟩,Z1008,Z2049,Z2790⟩,⟨Z485,(R u86 Z1221 86),Z2234,(R u121 Z2940 121)⟩,⟨Z664,Z1434,(R (R Z2404 u39 39) u45 45),Z3260⟩,⟨Z808,(R Z1654 u94 94),(R (R (R Z2618 u35 35) u49 49) u179 179),Z3948⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4110,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1062,(R u121 Z2102 121),Z2833⟩,⟨Z531,(R u121 Z1276 121),Z2260,(R u57 Z3015 57)⟩,⟨(R u7 Z707 7),(R u29 Z1506 29),Z2444,(R Z3313 u124 124)⟩,⟨Z892,(R Z1760 u97 97),Z2650,Z3974⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4147,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1145 7),Z2158,(R (R Z2880 u64 64) u184 184)⟩,⟨Z575,(R (R Z1339 u94 94) u122 122),(R u101 Z2322 101),(R Z3155 u93 93)⟩,⟨(R u71 Z751 71),Z1563,Z2482,Z3443⟩,⟨Z922,Z1855,(R u60 Z2667 60),Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4025,(R u65 Z22 65),(R u65 Z22 65)⟩,Z944,Z1866,Z2680⟩,⟨⟨(R u65 Z418 65),Z4153,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1161 71),(R Z2168 u122 122),Z2887⟩,⟨Z581,(R (R Z1362 u28 28) u155 155),Z2345,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z768,(R u29 Z1569 29),Z2487,Z3495⟩⟩,⟨⟨⟨Z161,Z4046,Z161,Z161⟩,Z989,(R u101 Z1939 101),(R u101 Z2745 101)⟩,⟨Z472,(R Z1203 u22 22),Z2222,Z2910⟩,⟨(R (R (R Z621 u5 5) u9 9) u45 45),Z1391,Z2373,(R (R Z3235 u64 64) u191 191)⟩,⟨Z796,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2577,Z3824⟩⟩,⟨⟨⟨Z247,(R u33 Z4089 33),Z247,Z247⟩,Z1017,Z2054,(R u86 Z2795 86)⟩,⟨Z499,Z1226,(R u60 Z2239 60),(R (R u121 Z2945 121) u122 122)⟩,⟨(R Z676 u142 142),(R Z1445 u124 124),Z2415,Z3293⟩,⟨(R u65 Z845 65),Z1749,Z2632,Z3956⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4134,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u86 Z1121 86),(R (R (R (R Z2138 u34 34) u41 41) u58 58) u170 170),Z2843⟩,⟨(R Z545 u67 67),(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2273 u124 124),(R u121 Z3040 121)⟩,⟨(R u7 Z723 7),Z1516,(R (R Z2461 u64 64) u176 176),Z3353⟩,⟨(R u86 Z901 86),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u60 Z2655 60),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4029,(R u65 Z63 65),(R u65 Z63 65)⟩,Z950,Z1870,Z2689⟩,⟨⟨(R u65 Z428 65),Z4158,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u71 Z1169 71),(R (R Z2193 u41 41) u171 171),Z2891⟩,⟨Z588,(R (R Z1366 u28 28) u155 155),Z2358,Z3187⟩,⟨Z774,Z1588,(R u121 Z2525 121),Z3519⟩⟩,⟨⟨⟨Z179,Z4067,Z179,Z179⟩,Z997,Z2028,(R (R (R Z2777 u22 22) u38 38) u53 53)⟩,⟨Z478,(R u86 Z1210 86),Z2227,(R u57 Z2925 57)⟩,⟨Z638,Z1422,Z2377,Z3247⟩,⟨Z800,Z1639,(R Z2589 u122 122),Z3868⟩⟩,⟨⟨⟨(R u86 Z289 86),(R u33 Z4099 33),(R u86 Z289 86),(R u86 Z289 86)⟩,Z1021,(R Z2058 u103 103),(R u86 Z2799 86)⟩,⟨(R (R Z515 u3 3) u9 9),Z1235,(R u60 Z2243 60),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z696,(R u29 Z1463 29),(R Z2430 u103 103),Z3300⟩,⟨(R u65 Z853 65),Z1753,Z2643,Z3963⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4139,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R u86 Z1126 86) u94 94),Z2145,(R Z2857 u103 103)⟩,⟨Z557,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2307 101),(R u57 (R u29 Z3112 29) 57)⟩,⟨(R u71 Z739 71),(R u29 Z1555 29),Z2468,Z3385⟩,⟨Z905,(R (R Z1843 u35 35) u164 164),Z2660,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4035,(R u65 Z67 65),(R u65 Z67 65)⟩,Z961,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R Z2698 u124 124)⟩,⟨⟨Z440,Z4164,Z440,Z440⟩,(R u71 Z1175 71),Z2201,Z2901⟩,⟨Z592,Z1378,Z2365,(R (R Z3207 u94 94) u122 122)⟩,⟨Z780,(R Z1601 u93 93),Z2541,Z3689⟩⟩,⟨⟨⟨Z183,Z4073,Z183,Z183⟩,Z1002,(R (R Z2034 u38 38) u39 39),Z2784⟩,⟨Z482,Z1217,(R u60 Z2231 60),(R u121 Z2937 121)⟩,⟨Z652,Z1428,Z2388,Z3257⟩,⟨Z804,Z1651,Z2594,Z3943⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4107,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u86 Z1050 86),(R u121 Z2093 121),Z2815⟩,⟨Z525,(R u121 Z1265 121),Z2254,(R u57 Z3012 57)⟩,⟨(R Z702 u94 94),(R u29 Z1501 29),Z2435,Z3310⟩,⟨(R (R (R Z887 u2 2) u17 17) u22 22),Z1757,Z2647,Z3971⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4143,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1135 7),Z2152,Z2863⟩,⟨(R (R Z572 u28 28) u140 140),(R (R Z1336 u94 94) u122 122),(R u101 Z2316 101),(R u121 Z3137 121)⟩,⟨(R u71 Z746 71),Z1559,Z2476,Z3424⟩,⟨(R u86 Z909 86),Z1852,(R u60 Z2664 60),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4042,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z969 u67 67),(R u101 Z1935 101),(R u101 Z2734 101)⟩,⟨Z459,Z1191,Z2218,Z2906⟩,⟨Z596,Z1386,Z2369,Z3231⟩,⟨Z790,Z1608,(R (R (R (R Z2565 u34 34) u49 49) u58 58) u178 178),Z3757⟩⟩,⟨⟨⟨Z187,Z4078,Z187,Z187⟩,Z1009,Z2050,Z2791⟩,⟨Z486,(R u86 Z1222 86),(R u60 Z2235 60),(R u121 Z2941 121)⟩,⟨Z665,Z1437,(R (R Z2408 u39 39) u45 45),Z3261⟩,⟨Z809,(R Z1655 u94 94),(R (R Z2619 u35 35) u179 179),Z3951⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4112,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1075 u69 69) u93 93),(R u121 Z2106 121),Z2834⟩,⟨Z535,(R u121 Z1277 121),Z2262,(R u121 Z3036 121)⟩,⟨(R u7 Z710 7),(R u29 Z1507 29),Z2450,(R Z3315 u124 124)⟩,⟨Z894,(R Z1761 u97 97),Z2651,Z3975⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4148,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1146 7),Z2161,(R (R Z2881 u64 64) u184 184)⟩,⟨Z576,(R (R Z1340 u94 94) u122 122),Z2325,Z3158⟩,⟨Z754,(R u29 Z1564 29),Z2483,Z3446⟩,⟨Z926,Z1857,Z2674,Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4026,(R u65 Z31 65),(R u65 Z31 65)⟩,Z945,Z1867,Z2683⟩,⟨⟨(R u65 Z422 65),Z4154,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u71 Z1163 71),(R Z2169 u122 122),Z2888⟩,⟨Z582,(R (R Z1363 u28 28) u155 155),Z2348,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z770,Z1584,(R u121 Z2516 121),Z3500⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4048,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,(R (R Z992 u28 28) u148 148),(R u101 Z1940 101),Z2748⟩,⟨Z473,(R Z1205 u22 22),Z2223,Z2911⟩,⟨Z626,Z1392,Z2374,(R (R Z3236 u64 64) u191 191)⟩,⟨Z797,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2580,Z3825⟩⟩,⟨⟨⟨Z284,(R u33 Z4091 33),Z284,Z284⟩,Z1018,Z2055,Z2796⟩,⟨Z503,Z1227,(R u60 Z2240 60),Z2999⟩,⟨Z679,(R Z1446 u124 124),Z2418,Z3294⟩,⟨(R u65 Z847 65),Z1750,Z2639,Z3958⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4135,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R u86 Z1123 86) u94 94),(R (R (R Z2140 u41 41) u58 58) u170 170),Z2850⟩,⟨Z546,(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2274 u124 124),(R u121 Z3041 121)⟩,⟨(R u7 Z725 7),Z1519,Z2463,Z3357⟩,⟨(R u86 Z902 86),Z1818,(R u60 Z2656 60),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4030,(R u65 Z64 65),(R u65 Z64 65)⟩,Z952,(R u101 Z1891 101),Z2692⟩,⟨⟨(R u65 Z430 65),Z4160,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u71 Z1171 71),(R (R (R Z2194 u35 35) u41 41) u171 171),Z2894⟩,⟨Z589,(R Z1367 u155 155),Z2359,Z3198⟩,⟨Z775,Z1589,(R u121 Z2529 121),Z3522⟩⟩,⟨⟨⟨Z180,Z4070,Z180,Z180⟩,Z999,Z2029,Z2780⟩,⟨Z479,(R u86 Z1212 86),Z2228,(R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u185 185)⟩,⟨(R (R Z646 u69 69) u93 93),Z1423,Z2379,Z3251⟩,⟨Z801,Z1641,(R Z2591 u122 122),Z3939⟩⟩,⟨⟨⟨(R u86 Z290 86),(R u33 Z4101 33),(R u86 Z290 86),(R u86 Z290 86)⟩,Z1022,(R Z2059 u103 103),Z2800⟩,⟨(R (R Z519 u3 3) u9 9),(R u57 Z1239 57),Z2250,(R u60 (R u57 Z3003 57) 60)⟩,⟨(R Z699 u94 94),(R (R u29 Z1469 29) u157 157),(R Z2432 u103 103),Z3304⟩,⟨Z859,Z1754,Z2644,Z3965⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4140,(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R u86 Z1127 86) u94 94),Z2147,(R Z2858 u103 103)⟩,⟨(R (R Z569 u28 28) u140 140),Z1316,(R u101 Z2310 101),(R u57 (R u29 Z3118 29) 57)⟩,⟨(R u71 Z740 71),(R u29 Z1556 29),Z2470,Z3386⟩,⟨Z906,(R (R Z1844 u34 34) u164 164),(R u60 Z2661 60),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R u33 Z4036 33),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z964 u67 67),(R u101 Z1932 101),(R Z2699 u124 124)⟩,⟨⟨Z452,Z4167,Z452,Z452⟩,Z1177,Z2205,Z2902⟩,⟨Z593,Z1381,Z2366,(R (R Z3209 u94 94) u122 122)⟩,⟨Z785,(R Z1602 u93 93),Z2554,Z3743⟩⟩,⟨⟨⟨Z184,Z4074,Z184,Z184⟩,Z1003,(R (R Z2035 u38 38) u39 39),(R u86 Z2786 86)⟩,⟨Z483,(R u86 Z1219 86),Z2232,(R u121 Z2938 121)⟩,⟨Z653,Z1431,Z2392,Z3258⟩,⟨Z805,Z1652,(R (R (R Z2615 u35 35) u49 49) u179 179),Z3945⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z4108,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R u86 Z1053 86),(R u121 Z2096 121),(R (R Z2829 u39 39) u53 53)⟩,⟨Z526,(R u121 Z1270 121),Z2256,(R u57 Z3013 57)⟩,⟨(R Z703 u94 94),(R u29 Z1503 29),Z2437,(R Z3311 u124 124)⟩,⟨(R (R (R Z889 u2 2) u17 17) u22 22),Z1758,Z2648,Z3972⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4145,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1137 7),Z2154,Z2866⟩,⟨Z573,(R (R Z1337 u94 94) u122 122),(R u101 Z2317 101),(R u121 Z3142 121)⟩,⟨(R u71 Z748 71),Z1560,Z2479,Z3425⟩,⟨Z910,Z1853,(R u60 Z2665 60),Z3994⟩⟩⟩,⟨⟨⟨⟨Z87,Z4043,Z87,Z87⟩,Z970,(R u101 Z1936 101),(R u101 Z2736 101)⟩,⟨Z467,Z1199,Z2219,Z2907⟩,⟨Z597,Z1388,Z2370,(R (R Z3232 u64 64) u191 191)⟩,⟨Z791,Z1609,(R (R (R Z2567 u34 34) u58 58) u178 178),Z3810⟩⟩,⟨⟨⟨(R Z188 u67 67),(R u33 Z4079 33),(R Z188 u67 67),(R Z188 u67 67)⟩,Z1010,Z2051,(R u86 Z2792 86)⟩,⟨Z487,(R u86 Z1223 86),Z2236,(R u121 Z2942 121)⟩,⟨Z668,(R Z1442 u124 124),Z2409,Z3262⟩,⟨Z810,(R Z1656 u94 94),Z2624,Z3952⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4113,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R u86 Z1108 86),(R u121 Z2109 121),Z2837⟩,⟨Z538,Z1288,Z2264,(R u121 Z3037 121)⟩,⟨(R u7 Z713 7),(R u29 Z1510 29),(R (R Z2456 u64 64) u176 176),(R Z3316 u124 124)⟩,⟨(R u86 Z895 86),Z1799,(R u60 Z2652 60),Z3976⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4149,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1148 7),(R Z2164 u122 122),(R (R Z2884 u64 64) u184 184)⟩,⟨Z577,Z1341,Z2329,Z3166⟩,⟨Z758,(R u29 Z1565 29),Z2484,Z3469⟩,⟨(R (R Z938 u3 3) u17 17),Z1861,Z2676,Z4019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4027,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z947,Z1868,Z2685⟩,⟨⟨(R u65 Z424 65),Z4156,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1165 71),Z2170,Z2889⟩,⟨Z584,(R (R Z1364 u28 28) u155 155),(R (R Z2354 u38 38) u45 45),(R (R Z3183 u58 58) u190 190)⟩,⟨Z771,Z1585,(R u121 Z2519 121),Z3501⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4049,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,(R (R Z995 u28 28) u148 148),(R u101 Z1941 101),Z2753⟩,⟨Z476,(R Z1206 u22 22),Z2225,(R u57 Z2919 57)⟩,⟨Z629,Z1393,Z2375,Z3240⟩,⟨Z798,Z1637,Z2583,Z3854⟩⟩,⟨⟨⟨(R u86 Z287 86),(R u33 Z4093 33),(R u86 Z287 86),(R u86 Z287 86)⟩,Z1019,Z2056,(R u86 Z2797 86)⟩,⟨Z512,Z1228,Z2241,(R u60 (R u57 Z3000 57) 60)⟩,⟨Z683,(R u29 Z1448 29),Z2420,Z3298⟩,⟨(R u65 Z849 65),Z1751,Z2641,Z3960⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4136,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R u86 Z1124 86) u94 94),(R (R (R (R Z2141 u34 34) u41 41) u58 58) u170 170),(R Z2855 u103 103)⟩,⟨Z547,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2275 u124 124),Z3105⟩,⟨(R u71 Z733 71),Z1553,Z2465,Z3382⟩,⟨(R u86 Z903 86),(R (R (R Z1839 u34 34) u35 35) u164 164),Z2657,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4032,(R u65 Z65 65),(R u65 Z65 65)⟩,Z954,(R u101 Z1892 101),(R Z2694 u124 124)⟩,⟨⟨(R u65 Z431 65),Z4161,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u71 Z1172 71),(R (R Z2195 u35 35) u171 171),Z2895⟩,⟨Z590,Z1368,Z2361,(R Z3205 u122 122)⟩,⟨Z777,Z1597,(R u121 Z2532 121),Z3545⟩⟩,⟨⟨⟨Z181,Z4071,Z181,Z181⟩,Z1000,Z2031,Z2781⟩,⟨Z480,Z1213,(R u60 Z2229 60),(R u121 Z2935 121)⟩,⟨(R (R Z649 u69 69) u93 93),Z1425,Z2380,Z3252⟩,⟨Z802,Z1642,(R Z2592 u122 122),Z3940⟩⟩,⟨⟨⟨Z291,Z4105,Z291,Z291⟩,Z1023,(R Z2060 u103 103),Z2806⟩,⟨Z522,(R u57 (R u29 Z1242 29) 57),Z2251,(R u57 Z3010 57)⟩,⟨Z700,(R (R u29 Z1470 29) u157 157),(R Z2433 u103 103),Z3305⟩,⟨Z864,Z1755,Z2645,(R u33 Z3966 33)⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4141,(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R u86 Z1128 86) u94 94),Z2148,Z2859⟩,⟨(R (R Z570 u28 28) u140 140),Z1317,(R u101 Z2311 101),(R u121 Z3132 121)⟩,⟨(R u71 Z742 71),(R u29 Z1557 29),Z2471,Z3388⟩,⟨(R u86 Z907 86),Z1846,(R u60 Z2662 60),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z4038,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z966 u67 67),(R u101 Z1933 101),(R u101 Z2729 101)⟩,⟨Z453,Z1182,Z2214,Z2903⟩,⟨Z594,Z1384,Z2367,(R (R Z3210 u94 94) u122 122)⟩,⟨Z787,(R Z1603 u93 93),(R (R (R (R Z2562 u34 34) u49 49) u58 58) u178 178),Z3754⟩⟩,⟨⟨⟨Z185,Z4075,Z185,Z185⟩,Z1004,Z2048,(R u86 Z2788 86)⟩,⟨Z484,(R u86 Z1220 86),(R u60 Z2233 60),(R u121 Z2939 121)⟩,⟨Z659,Z1432,Z2401,Z3259⟩,⟨Z807,(R Z1653 u94 94),(R (R Z2616 u49 49) u179 179),(R u33 Z3946 33)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4109,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u86 Z1056 86),(R u121 Z2100 121),(R (R Z2830 u39 39) u53 53)⟩,⟨Z529,(R u121 Z1271 121),Z2258,(R u57 Z3014 57)⟩,⟨(R Z704 u94 94),(R u29 Z1504 29),Z2439,(R Z3312 u124 124)⟩,⟨(R u86 Z891 86),(R Z1759 u97 97),(R u60 Z2649 60),Z3973⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4146,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1139 7),Z2156,Z2875⟩,⟨Z574,(R Z1338 u122 122),(R u101 Z2320 101),(R u121 Z3143 121)⟩,⟨(R u71 Z749 71),Z1562,Z2480,Z3427⟩,⟨Z917,Z1854,Z2666,Z3995⟩⟩⟩,⟨⟨⟨⟨Z141,Z4044,Z141,Z141⟩,Z971,(R u101 Z1937 101),(R u101 Z2740 101)⟩,⟨Z469,Z1200,Z2220,Z2908⟩,⟨Z598,Z1389,Z2371,(R (R Z3233 u64 64) u191 191)⟩,⟨Z794,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2568,Z3816⟩⟩,⟨⟨⟨(R Z189 u67 67),(R u33 Z4085 33),(R Z189 u67 67),(R Z189 u67 67)⟩,Z1011,Z2052,Z2793⟩,⟨Z488,(R u86 Z1224 86),(R u60 Z2237 60),(R u121 Z2943 121)⟩,⟨Z671,(R Z1443 u124 124),Z2411,Z3263⟩,⟨(R u65 Z840 65),Z1657,Z2627,Z3953⟩⟩,⟨⟨⟨Z334,Z4132,Z334,Z334⟩,(R u86 Z1112 86),(R Z2112 u97 97),Z2839⟩,⟨(R Z540 u67 67),Z1305,Z2267,(R u121 Z3038 121)⟩,⟨(R u7 Z714 7),Z1512,(R (R Z2458 u64 64) u176 176),Z3328⟩,⟨(R u86 Z897 86),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2653,Z3978⟩⟩,⟨⟨⟨Z386,Z4151,Z386,Z386⟩,(R u7 Z1149 7),(R Z2166 u122 122),(R (R Z2885 u64 64) u184 184)⟩,⟨Z578,Z1355,Z2341,Z3178⟩,⟨Z761,(R u29 Z1566 29),Z2485,Z3472⟩,⟨(R (R Z940 u3 3) u17 17),Z1864,Z2677,(R u33 Z4020 33)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2480239 ok2480239)
