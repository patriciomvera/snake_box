import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s2479126 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 125356540198966) (lf 286739) (lf 286739)) (lf 1324087980348203042) (lf 6241787981) (lf 7315742821)) (node (node (lf 1433745) (lf 126459138850916) (lf 1433745) (lf 1433745)) (lf 12819243183) (lf 121510599237829) (lf 16577650871)) (node (lf 10256777031044749778962) (lf 549473243359494170) (lf 123709890928845) (lf 3227927)) (node (lf 12819095707) (lf 55531042054213) (lf 486445941139210276) (lf 12214919222))) (node (node (node (lf 2483134469) (lf 12885549120) (lf 2483134469) (lf 2483134469)) (lf 15637733513) (lf 909391) (lf 7449960551)) (node (lf 10805715081) (lf 4362477585) (lf 423386199232135190) (lf 8188166236)) (node (lf 13745439023113) (lf 35738356244527) (lf 105785658228184424664121374) (lf 3309863)) (node (lf 88521357631641) (lf 7822338331541218279556) (lf 495453140528414790) (lf 102264782405656))) (node (node (node (lf 1630343) (lf 13422420040) (lf 1630343) (lf 1630343)) (lf 102815948431523) (lf 123709085556881) (lf 7449976881)) (node (lf 10403094675) (lf 3959840803) (lf 119311441666201) (lf 9445881521099734106334)) (node (lf 972865490711134344) (lf 106115691405495) (lf 53332622934048) (lf 3211591)) (node (lf 7084274890716363292816) (lf 468414498119122952) (lf 57731273498697) (lf 1597596))) (node (node (node (lf 1207006482650996740) (lf 15435874383) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 130304007577771) (lf 14430134419) (lf 2056439)) (node (lf 117108257235091) (lf 34088551858198) (lf 14967070875) (lf 3293443)) (node (lf 10537361557) (lf 35738356162593) (lf 6778806307) (lf 3211615)) (node (lf 6778298403) (lf 745551) (lf 8255283307) (lf 13892943916)))) (node (node (node (node (lf 1335429) (lf 13087752250) (lf 1335429) (lf 1335429)) (lf 15503515811) (lf 7315628109) (lf 7315693613)) (node (lf 1695919) (lf 16040452267) (lf 990910679573217428) (lf 1007707)) (node (lf 118207768879251) (lf 12550824091) (lf 1008927827197329612) (lf 3244315)) (node (lf 14966841503) (lf 11953868503918762827780) (lf 125909316706469) (lf 13422878792))) (node (node (node (lf 10000343173) (lf 123158187999296) (lf 10000343173) (lf 10000343173)) (lf 15637815433) (lf 1958095) (lf 8523735087)) (node (lf 14027071633) (lf 12953460909) (lf 122609976533143) (lf 884828)) (node (lf 17593863946248) (lf 35738356211743) (lf 140202833862815) (lf 3309867)) (node (lf 123705863954585) (lf 56630687899719) (lf 495452590436827174) (lf 10201194520))) (node (node (node (lf 1188963496839159812) (lf 123158724870216) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 129205167055019) (lf 1008921229322190992) (lf 60480388137040)) (node (lf 14161207443) (lf 12550824099) (lf 123709622395033) (lf 9445881518900173848766)) (node (lf 1270064574955216914) (lf 140200686117047) (lf 123710025179345) (lf 3195211)) (node (lf 2885984291) (lf 110514274869385) (lf 860261) (lf 14228357204))) (node (node (node (lf 112711552868493) (lf 117661971955796) (lf 112711552868493) (lf 112711552868493)) (lf 1433647) (lf 51132995624981) (lf 2056419)) (node (lf 117108257235077) (lf 105015642841239) (lf 1810525) (lf 3211529)) (node (lf 1302559) (lf 4362469408) (lf 15504023779) (lf 3309923)) (node (lf 10773348923200854310916) (lf 1695949) (lf 7181459499) (lf 125355869110316)))) (node (node (node (node (lf 1335443) (lf 116560715481146) (lf 1335443) (lf 1335443)) (lf 127005875298467) (lf 15906513101) (lf 7315693613)) (node (lf 3288473609) (lf 8781505959783715651750) (lf 1761367) (lf 8523833403)) (node (lf 100615985488019) (lf 12550774941) (lf 69825498701915) (lf 3277089)) (node (lf 53328528793625) (lf 125907840344261) (lf 8707908163813707907236) (lf 14362402902))) (node (node (node (lf 13221601413) (lf 13423370312) (lf 13221601413) (lf 13221601413)) (lf 127554490237064) (lf 6510223437) (lf 140203773485287)) (node (lf 1543675923) (lf 1466419) (lf 9076770979996205891734) (lf 69826438225983)) (node (lf 119307280507029) (lf 69823216705591) (lf 8265145767599913156766) (lf 3244351)) (node (lf 123705863938201) (lf 127008023060679) (lf 9076870068535266394278) (lf 123155503644696))) (node (node (node (lf 10268778629) (lf 14227767375) (lf 10268778629) (lf 10268778629)) (lf 1053944578930204834) (lf 5704933395) (lf 59380607877168)) (node (lf 1220629) (lf 409620) (lf 1794139) (lf 17249059008)) (node (lf 102814874558611) (lf 105015911309471) (lf 9445746397716005191888) (lf 3342667)) (node (lf 6644129827) (lf 128107668971721) (lf 128108608659657) (lf 15436316774))) (node (node (node (lf 918828892453707908) (lf 139652204838996) (lf 918828892453707908) (lf 918828892453707908)) (lf 7449485359) (lf 50583239802900) (lf 1859763)) (node (lf 1237015) (lf 855784546461073558) (lf 53332555767885) (lf 3211535)) (node (lf 6375612447) (lf 17248559281) (lf 15504007331) (lf 3309935)) (node (lf 11611185285) (lf 1794255) (lf 15906726059) (lf 105565330604086)))) (node (node (node (node (lf 1089541) (lf 126456320278586) (lf 1089541) (lf 1089541)) (lf 11208532105) (lf 1695823) (lf 130307833233580)) (node (lf 5436219409) (lf 4362477615) (lf 51682885648454) (lf 17114816699)) (node (lf 7895918115861830975622) (lf 12483657884) (lf 69825498701855) (lf 3309861)) (node (lf 53330676293657) (lf 125907571875973) (lf 1892455) (lf 17046757502))) (node (node (node (lf 7231862348606289805445) (lf 15033983072) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10994736874783114616866) (lf 6510223377) (lf 1076488969238724782)) (node (lf 1812127763) (lf 417811) (lf 119311441764553) (lf 69826371108926)) (node (lf 720660063086346376) (lf 69823216672799) (lf 53332690051153) (lf 3178821)) (node (lf 106113677861009) (lf 1646665) (lf 9076870067985174806694) (lf 11544002604))) (node (node (node (lf 110511187435657) (lf 15033172047) (lf 110511187435657) (lf 110511187435657)) (lf 59926672416805) (lf 14430150867) (lf 811091)) (node (lf 5704458261) (lf 1499191) (lf 6376087579) (lf 3195139)) (node (lf 120409073868947) (lf 140200551833775) (lf 9445746396616225063072) (lf 3244381)) (node (lf 11476983971) (lf 8560262142083443769480) (lf 128108541542600) (lf 105564659515436))) (node (node (node (lf 647215) (lf 139652339056726) (lf 647215) (lf 647215)) (lf 4228243495) (lf 119311307530389) (lf 17114783959)) (node (lf 47832447000599) (lf 1107989974220062870) (lf 12839366271999406669900) (lf 3178773)) (node (lf 6375858207) (lf 1728707) (lf 59930162274341) (lf 3219847)) (node (lf 1026915284114751620) (lf 1925339) (lf 1941613) (lf 13893025846))))) (node (node (node (node (node (lf 141839281831940) (lf 126456051843126) (lf 141839281831940) (lf 141839281831940)) (lf 1324114368627269666) (lf 7315529805) (lf 7315742765)) (node (node (lf 1302663) (lf 139653278580836) (lf 1302663) (lf 1302663)) (lf 16040468655) (lf 119311307415701) (lf 2056315)) (node (lf 10256777044239291965458) (lf 549473243359428634) (lf 123709890928797) (lf 3277079)) (node (lf 14966579355) (lf 46734143692805) (lf 130307766132963) (lf 12483354682))) (node (node (node (lf 2483200005) (lf 13893107776) (lf 2483200005) (lf 2483200005)) (lf 11879620745) (lf 1712335) (lf 8523735147)) (node (lf 11879456905) (lf 11215908654132681342992) (lf 122610110881991) (lf 999532)) (node (lf 18143619751945) (lf 35738356244511) (lf 140202833862875) (lf 3326247)) (node (lf 106113677910173) (lf 8412634141899923931268) (lf 495453140528414758) (lf 105563317338136))) (node (node (node (lf 1122313) (lf 13893173320) (lf 1122313) (lf 1122313)) (lf 129204227498147) (lf 123709085524113) (lf 7449747505)) (node (lf 14161191059) (lf 12550856883) (lf 123709622493385) (lf 9445881521099734106302)) (node (lf 972865490711117960) (lf 140200686117051) (lf 53332622835744) (lf 3227975)) (node (lf 8265006124671624773776) (lf 468418346611163144) (lf 860263) (lf 13423050824))) (node (node (node (lf 86321394720901) (lf 15436734566) (lf 86321394720901) (lf 86321394720901)) (lf 11611234469) (lf 14698569875) (lf 2023651)) (node (lf 117108525670547) (lf 30239925518358) (lf 14698569883) (lf 3326211)) (node (lf 10805813397) (lf 4362584112) (lf 7181492323) (lf 3244383)) (node (lf 3020201989) (lf 876623) (lf 7315742763) (lf 116559775957036)))) (node (node (node (node (lf 1597573) (lf 109963645616186) (lf 1597573) (lf 1597573)) (lf 12282355879) (lf 6241755149) (lf 893005)) (node (lf 927837191354318982) (lf 12819226791) (lf 972894631594852500) (lf 1007675)) (node (lf 100615985504407) (lf 9224227823600260169882) (lf 1008927827197264028) (lf 3277083)) (node (lf 8191210140627843104918) (lf 11953940561512800755716) (lf 130307766132933) (lf 1105999))) (node (node (node (lf 11074084997) (lf 125357211287616) (lf 11074084997) (lf 11074084997)) (lf 96768164659336) (lf 1712209) (lf 69826438324327)) (node (lf 14027202705) (lf 11879686289) (lf 9076798002144061571270) (lf 2089087)) (node (lf 17593863929864) (lf 69823350956087) (lf 140202699612375) (lf 3326251)) (node (lf 123708011454623) (lf 1468220762757857351) (lf 131407277777063) (lf 13892780056))) (node (node (node (lf 1188989885118226436) (lf 125357748158536) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 129205167022243) (lf 1728595) (lf 60480388137008)) (node (lf 12013756563) (lf 12550824083) (lf 1008925627905638600) (lf 9408965512754617893054)) (node (lf 1270064576834289691) (lf 140200686117039) (lf 141302345490649) (lf 3244363)) (node (lf 3422855203) (lf 128107668906183) (lf 7047258185) (lf 14362574934))) (node (node (node (lf 95118293049477) (lf 123159530176596) (lf 95118293049477) (lf 95118293049477)) (lf 3288719403) (lf 46734814781461) (lf 2056403)) (node (lf 117108525670533) (lf 100617327796375) (lf 53332555817045) (lf 3227913)) (node (lf 2214846491) (lf 12953575601) (lf 15772459235) (lf 3342691)) (node (lf 11611185315) (lf 1679555) (lf 16040960235) (lf 126455380754476)))) (node (node (node (node (lf 1597587) (lf 117660227125306) (lf 1597587) (lf 1597587)) (lf 127005875364007) (lf 14832738501) (lf 7315497005)) (node (lf 5435957257) (lf 1450033) (lf 52232641470535) (lf 8255135803)) (node (lf 118209782145171) (lf 12953428125) (lf 53332690034719) (lf 3178789)) (node (lf 53330676293663) (lf 112713432342661) (lf 1044961022799544484) (lf 15033491552))) (node (node (node (lf 11074183301) (lf 1597519) (lf 11074183301) (lf 11074183301)) (lf 127555161342088) (lf 6510223433) (lf 140203773485231)) (node (lf 1812111379) (lf 450611) (lf 9076798002144061472918) (lf 69827176546398)) (node (lf 88520954929289) (lf 69823216705583) (lf 9371954918371161129118) (lf 3277119)) (node (lf 106113677893777) (lf 7896134315035445444742) (lf 8781695141208057757862) (lf 125354526933016))) (node (node (node (lf 110511187370117) (lf 14228774996) (lf 110511187370117) (lf 110511187370117)) (lf 1053944579064422562) (lf 6107619411) (lf 1007715)) (node (lf 1677893651) (lf 3355738132) (lf 6376104027) (lf 17248813248)) (node (lf 120407060603027) (lf 140200551866551) (lf 8302034753247350751392) (lf 3211601)) (node (lf 11208532131) (lf 7969930299079227113608) (lf 15638257893) (lf 17046929534))) (node (node (node (lf 385041) (lf 123159664394326) (lf 385041) (lf 385041)) (lf 3154468903) (lf 46734747664404) (lf 1728691)) (node (lf 30238247673875) (lf 1107989974220161190) (lf 6510321749) (lf 3244303)) (node (lf 6375596059) (lf 1153027620231053472) (lf 15772442787) (lf 3342703)) (node (lf 15369347237) (lf 1925327) (lf 16846282987) (lf 13087719478)))) (node (node (node (node (lf 1409359877) (lf 139650460008506) (lf 1409359877) (lf 1409359877)) (lf 15637733541) (lf 663631) (lf 130307833036972)) (node (lf 9731940489) (lf 35737416605713) (lf 51682885648406) (lf 16846250171)) (node (lf 7896026205551422750854) (lf 12886311068) (lf 69825364451415) (lf 3326245)) (node (lf 53330676293649) (lf 125908377247941) (lf 61029942616135) (lf 10470227992))) (node (node (node (lf 1122439) (lf 15302418532) (lf 1122439) (lf 1122439)) (lf 10994736881380318601250) (lf 101553310987325458780586000) (lf 1144045712696787118)) (node (lf 3422740499) (lf 3959873587) (lf 119311441764505) (lf 141304358985967)) (node (lf 7969714099905612644488) (lf 96111964126363120197550110) (lf 53332690051105) (lf 3195205)) (node (lf 123705863905425) (lf 44535120453701) (lf 1908841) (lf 12215091254))) (node (node (node (lf 13490069641) (lf 15034081376) (lf 13490069641) (lf 13490069641)) (lf 486415151055323172) (lf 14698586323) (lf 811059)) (node (lf 5704425477) (lf 34638307680279) (lf 14967087323) (lf 3227907)) (node (lf 981871590655615122) (lf 140200551833759) (lf 1859683) (lf 3277149)) (node (lf 8338730055520019054755) (lf 8560262142083443753096) (lf 1925227) (lf 13087637548))) (node (node (node (lf 1216014783430770704) (lf 125359358771296) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 7449468967) (lf 121510330785989) (lf 17114783927)) (node (lf 47832446984211) (lf 9076653868811560468630) (lf 123709890978005) (lf 3227925)) (node (lf 10805829783) (lf 1859779) (lf 486445941139456068) (lf 10201653272)) (node (lf 1368103) (lf 1053962173398220994) (lf 7315742821) (lf 116560447045686))))) (node (node (node (node (node (lf 1106053) (lf 139650191573046) (lf 1106053) (lf 1106053)) (lf 11745419427) (lf 6241755205) (lf 893029)) (node (node (lf 1433735) (lf 139653412798566) (lf 1433735) (lf 1433735)) (lf 11745452199) (lf 121510330671253) (lf 1040507)) (node (lf 87421443301523) (lf 549471593488007194) (lf 123709890863261) (lf 3326231)) (node (lf 12819095703) (lf 55530236715013) (lf 128108474425541) (lf 12886007872))) (node (node (node (lf 4630683653) (lf 116561118134336) (lf 4630683653) (lf 4630683653)) (lf 15637815461) (lf 1695943) (lf 8523735143)) (node (lf 14026940553) (lf 11879702701) (lf 122610110881943) (lf 999516)) (node (lf 17593863946260) (lf 69823350956091) (lf 140202833862871) (lf 3162411)) (node (lf 123705863954589) (lf 8412670172895966150788) (lf 468430992672604198) (lf 13087473688))) (node (node (node (lf 40133852209157) (lf 116561655005256) (lf 40133852209157) (lf 40133852209157)) (lf 102816082649251) (lf 1008921229322191048) (lf 7315726385)) (node (lf 10403111059) (lf 12282388643) (lf 123709622493337) (lf 9445881521099733975230)) (node (lf 1269787) (lf 106115691372719) (lf 53332488618016) (lf 3342663)) (node (lf 1335331) (lf 468418346611146760) (lf 7047274569) (lf 1278031))) (node (node (node (lf 95117487743109) (lf 17046683727) (lf 95117487743109) (lf 95117487743109)) (lf 11611185293) (lf 8043744303020015894674) (lf 2023635)) (node (lf 86321931657349) (lf 34088551759894) (lf 16846119067) (lf 3350935)) (node (lf 14832378013) (lf 4362584096) (lf 6913024035) (lf 3277151)) (node (lf 6778363941) (lf 876635) (lf 7449960547) (lf 117659287601196)))) (node (node (node (node (lf 1204359) (lf 12482895930) (lf 1204359) (lf 1204359)) (lf 15503581351) (lf 14027432133) (lf 892973)) (node (lf 1187857) (lf 16040452263) (lf 990909030104334484) (lf 8523833451)) (node (lf 118208171548823) (lf 12953542829) (lf 1826911) (lf 3326235)) (node (lf 1318945) (lf 11953940565911115702276) (lf 1062977070778040516) (lf 1695879))) (node (node (node (lf 13221568645) (lf 126456722931776) (lf 13221568645) (lf 13221568645)) (lf 127555161342116) (lf 53331750395977) (lf 69826438291503)) (node (lf 7674638256168252833928) (lf 12953460881) (lf 8191327264458147414166) (lf 69827243663423)) (node (lf 88520954929301) (lf 69823350956079) (lf 140202699612319) (lf 3178801)) (node (lf 88521223381137) (lf 1468229558850879559) (lf 131407143297191) (lf 116558433779736))) (node (node (node (lf 84122371432581) (lf 126457259802696) (lf 84122371432581) (lf 84122371432581)) (lf 1053937981860438178) (lf 5839167571) (lf 60480387940400)) (node (lf 14161240211) (lf 3422855189) (lf 1008925627905638552) (lf 141304358772929)) (node (lf 87421711769747) (lf 140200686117023) (lf 141302345474257) (lf 3260747)) (node (lf 6644080675) (lf 128107132035269) (lf 7047258185) (lf 15033663584))) (node (node (node (lf 112710479093893) (lf 125358553464916) (lf 112710479093893) (lf 112710479093893)) (lf 3288719399) (lf 51132995510293) (lf 2056371)) (node (lf 702645114753925252) (lf 105015642742935) (lf 6510321755) (lf 3178765)) (node (lf 2214846487) (lf 17248559295) (lf 15369789603) (lf 3211631)) (node (lf 15369281699) (lf 1794253) (lf 15906726115) (lf 139649520484396)))) (node (node (node (node (lf 1597603) (lf 123157785346106) (lf 1597603) (lf 1597603)) (lf 8486322024707295297670) (lf 15906480325) (lf 130307900350637)) (node (lf 3288604689) (lf 35737416622125) (lf 47834326425623) (lf 17114816747)) (node (lf 118209782210711) (lf 12886425772) (lf 69825498701911) (lf 3195173)) (node (lf 35736342700049) (lf 125908377215173) (lf 1062975421309026468) (lf 15301927012))) (node (node (node (lf 13221666949) (lf 14228676692) (lf 13221666949) (lf 13221666949)) (lf 127555161325704) (lf 53331750363153) (lf 140203773452463)) (node (lf 3422724115) (lf 483379) (lf 9076798001593970114710) (lf 69827176546366)) (node (lf 119307817394327) (lf 69823216705567) (lf 9371950412022486253726) (lf 3326271)) (node (lf 123705863938193) (lf 8486430125394151096454) (lf 9076843046387410583718) (lf 126454038577176))) (node (node (node (lf 13490004101) (lf 14362001487) (lf 13490004101) (lf 13490004101)) (lf 1417261) (lf 5839151123) (lf 1007699)) (node (lf 5704425491) (lf 3355738132) (lf 6241869907) (lf 3162371)) (node (lf 120409073885339) (lf 140200551866543) (lf 9445746397716005191840) (lf 3227987)) (node (lf 11476967587) (lf 8560226109437932765320) (lf 15638257865) (lf 100067101294636))) (node (node (node (lf 647185) (lf 125358687682646) (lf 647185) (lf 647185)) (lf 4228243499) (lf 50583239688212) (lf 1126035161941164210)) (node (lf 30238650343447) (lf 1107989974220161174) (lf 6510321741) (lf 3260687)) (node (lf 4228112407) (lf 1614019) (lf 1876069) (lf 3252619)) (node (lf 15369281669) (lf 1794243) (lf 16040943787) (lf 109963377180726)))) (node (node (node (node (lf 2483101701) (lf 13087801408) (lf 2483101701) (lf 2483101701)) (lf 11879637129) (lf 647239) (lf 130307430383788)) (node (lf 11879456909) (lf 4362477613) (lf 47834259308566) (lf 16846119099)) (node (lf 1253401) (lf 1564735) (lf 69825364418591) (lf 3211559)) (node (lf 10625612834976808763408) (lf 125907840311429) (lf 61029808365639) (lf 94568200896536))) (node (node (node (lf 1237127) (lf 15436636262) (lf 1237127) (lf 1237127)) (lf 96218878664867) (lf 123709085556937) (lf 7449976937)) (node (lf 3025491222364862709779) (lf 3691405347) (lf 123709622509769) (lf 141304358887647)) (node (lf 972865490711134356) (lf 96114251527134608856825886) (lf 53332555735073) (lf 3227973)) (node (lf 123708011454617) (lf 57729259986953) (lf 7047274597) (lf 12483526714))) (node (node (node (lf 13490135177) (lf 15301640271) (lf 13490135177) (lf 13490135177)) (lf 486415151055323148) (lf 14295916691) (lf 679987)) (node (lf 10182981044251920580612) (lf 34638307581975) (lf 14967070931) (lf 3252619)) (node (lf 981886983952629915) (lf 9371810785588751483038) (lf 6913040483) (lf 3293533)) (node (lf 1351717) (lf 647245) (lf 7449976939) (lf 109962706092076))) (node (node (node (lf 1187975) (lf 126458870415456) (lf 1187975) (lf 1187975)) (lf 7449600047) (lf 121510330785941) (lf 16577781975)) (node (lf 47832447049751) (lf 279255615845777434) (lf 123709890977949) (lf 3326229)) (node (lf 12819112095) (lf 1613893) (lf 486445941139456036) (lf 1278087)) (node (lf 56628540137507) (lf 1679437) (lf 893035) (lf 117659958689846))))) (node (node (node (node (node (lf 1204357) (lf 105565599039546) (lf 1204357) (lf 1204357)) (lf 12282290339) (lf 7315497029) (lf 7315693645)) (node (lf 1433759) (lf 12819226795) (lf 990910679573217476) (lf 1007723)) (node (lf 100615582834835) (lf 12819325107) (lf 121510330736797) (lf 3195163)) (node (lf 14966579351) (lf 55531042086981) (lf 130307497681093) (lf 1597575))) (node (node (node (lf 4630814725) (lf 117660629778496) (lf 4630814725) (lf 4630814725)) (lf 15637717129) (lf 1827023) (lf 7449927727)) (node (lf 11879587985) (lf 12953460911) (lf 122609976631495) (lf 8188166236)) (node (lf 13745371906056) (lf 35738356211759) (lf 123710025162911) (lf 3195179)) (node (lf 106113677910169) (lf 1630279) (lf 495453140528185382) (lf 109961363914776))) (node (node (node (lf 40133852274697) (lf 117661166649416) (lf 40133852274697) (lf 40133852274697)) (lf 129204361715875) (lf 941365585509941392) (lf 7315529777)) (node (lf 12013723795) (lf 12282388627) (lf 119311307448473) (lf 9445881521099197104318)) (node (lf 50031738707987) (lf 106115691372703) (lf 141302345490653) (lf 3162443)) (node (lf 2617548835) (lf 114912455614661) (lf 7047274569) (lf 1695900))) (node (node (node (lf 95118293082253) (lf 17047347326) (lf 95118293082253) (lf 95118293082253)) (lf 8707655931444491223180) (lf 1744981) (lf 2023603)) (node (lf 117108525703317) (lf 105015642841255) (lf 9224371956933029675162) (lf 3178761)) (node (lf 8117288054694580748428) (lf 35738289045536) (lf 13060772241828668530722) (lf 3318163)) (node (lf 6778298373) (lf 1486246157188972620) (lf 7449960491) (lf 123156845821996)))) (node (node (node (node (lf 1335431) (lf 13893058618) (lf 1335431) (lf 1335431)) (lf 15503646887) (lf 14832771277) (lf 7315693645)) (node (lf 2214731785) (lf 16040583343) (lf 990910679573102740) (lf 8523833435)) (node (lf 118209782161559) (lf 12953542813) (lf 53332690034775) (lf 3178785)) (node (lf 35736342749209) (lf 117111747322053) (lf 1062977070778040484) (lf 14228185172))) (node (node (node (lf 11074117765) (lf 139650862661696) (lf 11074117765) (lf 11074117765)) (lf 1044931881714614408) (lf 5436448841) (lf 110621361574202983892762670)) (node (lf 1204243) (lf 864788446912544912) (lf 9076798002144061571222) (lf 69827243532351)) (node (lf 84122774184073) (lf 69823350956063) (lf 140202699579551) (lf 3211583)) (node (lf 106113677893785) (lf 1468229559387799623) (lf 9076870068535266394310) (lf 117657945423896))) (node (node (node (lf 9731907717) (lf 139651399532616) (lf 9731907717) (lf 9731907717)) (lf 1053944579064430763) (lf 6107603027) (lf 60480119504944)) (node (lf 7748434236364146507923) (lf 409636) (lf 1008925627905540248) (lf 17249059040)) (node (lf 102815008792731) (lf 105015911309487) (lf 141302345441489) (lf 3293515)) (node (lf 2886000675) (lf 128107668906181) (lf 860233) (lf 15302099044))) (node (node (node (lf 918828891648401540) (lf 126458065109076) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228259887) (lf 50583239802948) (lf 1859795)) (node (lf 954848892909928580) (lf 135801968320663) (lf 6241869909) (lf 3162383)) (node (lf 4228128799) (lf 141300197744817) (lf 15772475619) (lf 3285391)) (node (lf 125905692565667) (lf 1925325) (lf 16846266603) (lf 102266795671606)))) (node (node (node (node (lf 873787397950718084) (lf 125356808634426) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879637157) (lf 15906611405) (lf 130307497500845)) (node (lf 5436088337) (lf 3288719405) (lf 52232641372183) (lf 17114816731)) (node (lf 6715326495144419672198) (lf 12886425756) (lf 53332690001951) (lf 3227941)) (node (lf 53328528744465) (lf 117111478853765) (lf 1062977070777794724) (lf 15436144742))) (node (node (node (lf 13221798021) (lf 14362894422) (lf 13221798021) (lf 13221798021)) (lf 32438613270563) (lf 5436416017) (lf 1144045712696983758)) (node (lf 5570207763) (lf 417827) (lf 123709622509781) (lf 69827176415294)) (node (lf 119307280507017) (lf 69823216672815) (lf 1843297) (lf 3350935)) (node (lf 123708011454621) (lf 8486466157489704943750) (lf 9076870068535266164902) (lf 139648178307096))) (node (node (node (lf 10268844169) (lf 14362992726) (lf 10268844169) (lf 10268844169)) (lf 59926403964965) (lf 12470404365078758055954) (lf 1007667)) (node (lf 1677893637) (lf 294932) (lf 6241869851) (lf 3187075)) (node (lf 102815008776339) (lf 140200551866527) (lf 9445746397716005126304) (lf 3277139)) (node (lf 12013838499) (lf 8560262138234951729288) (lf 15638241481) (lf 102266124582956))) (node (node (node (lf 647199) (lf 126458199326806) (lf 647199) (lf 647199)) (lf 7449468971) (lf 119311307530437) (lf 17114783975)) (node (lf 47830836387863) (lf 1107986125593821334) (lf 6241820749) (lf 3326223)) (node (lf 6375596055) (lf 1630403) (lf 59930162520101) (lf 3187075)) (node (lf 125905692565637) (lf 1925315) (lf 9224444023324234498218) (lf 12214460470)))) (node (node (node (node (lf 4630585349) (lf 109964048269376) (lf 4630585349) (lf 4630585349)) (lf 15637815463) (lf 778319) (lf 1957999)) (node (lf 14026940557) (lf 3288702993) (lf 51682885550102) (lf 8255283293)) (node (lf 18143619768341) (lf 35738356244535) (lf 105784551419033653416149022) (lf 3227943)) (node (lf 10625756950164884619280) (lf 125908377182341) (lf 61029808136231) (lf 100065759117336))) (node (node (node (lf 1368199) (lf 17047249022) (lf 1368199) (lf 1368199)) (lf 102816082665643) (lf 114912724066449) (lf 7449976913)) (node (lf 10134659219) (lf 3691405331) (lf 123709622509721) (lf 141304358756543)) (node (lf 972861642219094152) (lf 96114251522628260181950494) (lf 53332622934096) (lf 3342661)) (node (lf 123708011454609) (lf 468418346611163204) (lf 7047274597) (lf 12886179904))) (node (node (node (lf 7379382255801213173892) (lf 15302516836) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 486415151055273996) (lf 14698602707) (lf 67076786634802)) (node (lf 86321931657363) (lf 34088551858214) (lf 16846151899) (lf 3285391)) (node (lf 981886983952621714) (lf 1581121) (lf 7181475939) (lf 3342685)) (node (lf 3020202019) (lf 745549) (lf 7315742819) (lf 11543371820))) (node (node (node (lf 1302673) (lf 139653010145376) (lf 1302673) (lf 1302673)) (lf 11879702699) (lf 117112149942421) (lf 16577781943)) (node (lf 10256632915856673923090) (lf 549473243359494186) (lf 121510733455517) (lf 3211543)) (node (lf 10671579287) (lf 55530505183301) (lf 468429893160960036) (lf 11543830572)) (node (lf 56628540203047) (lf 5436448837) (lf 7315742765) (lf 123157516910646))))))
set_option maxRecDepth 524288 in
private def p2479126 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b9611c83e70dca1caa506c051028112ce50684b30fb2290c3dc4a4d8d02045417a4a4b94361b14105866d05e5292608784ac8f07203c3c14a478d0a1a9a51fc0570271264e4c9813a896728fc274830d062612ca522c51d0a36233251fc4e9147e1efa235c46b08dd290e274890d061e1f5a387c70f00f52906068813a833b01ec0ce870f8dde1ddc3874a3f921a0c444034a3d83ba228251dc6310d8512ce48687bc895b12b433284b2947307a438e87158ef21c5251bc0f1027928d606c89fa92f31b5c39c476f867a25e403d46f58ede1bd2519c2dd093928c628a89ee945f205440d8515102528b60f88234874b0dd41d2446b8cb211ac2bf491783e6245a2c8c1f30ad21642515c4e913f928a6078895292370bd4179810b1235289e10582f2944b041c06f8138944700cc0774a218b86173c4264a1f80ba050a50ec347068a022a476c2ad11d9286e33d86c70d8a10a433685f305e6083c31c4a1985da08aa50bc35906b6022a50ac10f0281284e22683a909392846068889e8d93015c05646c78d9219843634a0f8ad6163a506c4e913fd282e3528a098caa11ba503c44d09392816016822a940710cc3284a01841a18d42d8497580aa25d24ffc60d0d5127f634286a48f071e0c04549fb92820b424fcc5f5049927de0fa858e93eb09040ed49f380b608ca4f8c4530a1e12624f7c6850d6d27b63bb86d500051cf63ba873c93d703c424e46eb8eea1baa4f4c6770ae219d24f3c5c507520efa4f2c4b10966117c29949c5938a0b424f1c48d091e116426747518ea20f9a4edc2bb13b5278615989df81b20b424eec2b305c5276e18f89c293b3199424349d78a06130c24748f385ee0bd414588f293ab181435449d380ba0f5a4e8c5630aca22724e7c4f308e1273632a8470939703d407988a693670e044d949c988660f124e3c5f90b29271632e8470938703e4170472d87521692151c2a30e5a01ea4e0c99f0fd91bc6378807a937f265424648e583ca23924dec18302bd26ee18f82de84ff09fc12749ad8b7e26b24dcc44d08e126de21985448e971d2c1f349b5889a11ba4d9c55d0af526c608784b0935f0e042e58580932703144c949ad8aba18242be48e9870223a223ac38108e926ae18e82f29353079445149a78cd2175c2c749a582260bda4d1c0d908e5268608782f4933f0a741b4499d853a06341b44133826608aa4cdc20705e5266640d8997856a265606882d08eb70e6c2ca474d8eb61b7e1f386df0e99094e14281d904a5264e0bf815e93230e642c9498f8ca615f24b2c5690ba625924c6c96d03ea08c42c78593082a00b41d0498b821e0bda4c4c5690cfa0ec42e885b4930f183444c49858ba608b24c1c47f074126062be86530d4525fe06c82d692fb06e4156837292f701ec19f89798dea1dbc39949778c0a1a8a4bac1f5046125ce00180dd0daa1ddc37c49718ad20e542e8859292df173c3e1496d83ea0e7c2c9496b8216022a4b4c18d06c9259e195836292cb07b42c749638ad616324b0c0e909151d1e029839707ad12a625483d28daf1b5c3a383e692bf189428a86b892bb15742be495b887219424acc3b70baa0eca4abc6850d4517962ee85e50af525560c184e10a65254e226849a92a30f0404983be929f03644a6c2d10cba11ca4a5c55d0b45252634882fe928f195c35b494586620b824a1c4c9125d250632b86a4927f13a4246493d872a163249dc6250c9124e615882d4926f054446a47498e920f9a49ac2bb063e0c021abc67b05e90d561aa8357011524ce29286790d8924c622c8488925f06c409d492d8e0a0f9c372c6e50ea124ae15a82d49253145435b416182c20c2a493c35305e92496105834f05e1248e337848892430d2c1a6808a923f08cc0e98234923b0d0417a491b8416022a48cc1ed0461245e2b48592922b02441b44913841e08c2488c6990615243e34286110d45243634586a49217195435249098cc6163a483c3950b25241610382c505ed240e103822a92030d2433d86c291ff15742df857e91fb005c1ba837707ad23ee15982d291e3082c478834511f3199c17c48f7840e0b1417848f5850223ce0be808a91e30d1417848ef854e082c11948ed854e022a475c45b0911235e337856d11ae122a474c44d08e5239e33c84ae8e0f1de438348e58c121602471c55d0afd23860f985d7045d237e26380e1027d23760f9822a8e4f1de439348db855208aa41ac835002d23663c788530115235e070801691ab1174067480990121e0c00b48d38306056a468c3310d6d233e3138621119b01ec1f386f10ef21d22465c66f08ee164a464c4590961231e2b485d30b6123160bf80c5022d230e22c84ae9183116425548bf8bf21a8a45ec0e108ba122245dc07b00961bbc3bb86e69173168c32d82e2916f1d1437bc07b0dca1bda45ac1dd059d22ce0f282ce9163076410a48af86fa11ca456c2b505a122ae0cc83649153118c33a48a7800601ec36c87790de1229615a82b310160d4c3fa46dd80061b6e36e86da91470ad416748a185660b3a44fc2b305a1227600183e70db61dd43a5489b80061b9437148998d161a8a396c6ef0eee1cb244bc1b5034a022a1fbc3f7002d225632d82de912703e424e489183fe189c2d1488f81fa145c194888d89361974170488b872a121a444c5c90b862202443c29d06c5) (q (ReplayFast.packedGroup 6 0xe5c4b0443988722a32590c6090c952c7e30487d6963b079416b4b1b83de07dc1fb4b198ad216d258bc67309112c56263848a96271a2c3f74b1186160c3c0ad4b0f86522c360c98364961703440c68142850b0a2c14686c283b30a140ec4b09804e268a169c1e705a507660ec824c960f0acc19582e08c7f18fc1df491d85862472582c50301ce1222581c4fb0a4615524b5ca1d05e60bd4109896a9603114c22a889c95ff092c0ed4afd858a0b1c1ba4afb857a0afc36c4af9872a164c337848a95ef18cc36148cf8a2a1aca218c6510c9610e421888ce95eb0cc45504af390b22332578c27504b911ce228847282d70c8c1b2816b06012bbe317864e95db19642d245618e96158436e4aeb8e4e1bc2574c3310d692b9e0ca836895cb0a4c3254ae3839a197a3a6c74d09f10d5e1a4835695c313dc56fc60b0d412b7620d841f0a7d2b6e20d84210c912b663ef88cc95af03444574ad590ba2332569c45f0ce92b460ca86e0959f15b42ca4ab180d600e2303c18f06c90e1e55883870c0e1cea566c76d0c5d2076429881c959706641b44ac9906e1d2a563c17502492b1615a83009587106c210864e95830de41bd8674957f106c20f8542957b063c19183649577108420f86b2955f1a4428c8aae8b031a4419986290d690e1e5588581070e1cea55cc6070e952ade19286b6956b0c9454f4ab38c4a1aca558c5fb0abe15f2557c3350d6d2ab61c885d10b192076005881c9557192c18e861f0d852aa60af8166951f208c5474a8380162a0a553c32d065e1b82552c691064a24a2551c5eb0c712a863488928953f1a4452f4a9d92521ff254dc2830c712a661c0857e952f13ac2788750952b15a4328864f0bf2187c2c685af06fa2a4e1d383be95231b843a183ac950b002c5424a8980162a22547c0150026002c3bb49af8c1226ba546c43111992a2e2f3872980061ca411c4a89802600543aa4a878bf21942542c01500262022541c01500261d9a40ec01510392a0628686c4916f107445b83ae94ff0a743284a798b26163c20a83a094e319dc31885ae818b05fc062811a94c319ac2444a37853217f4466498383f628dc17149598e6e229a120c2c3048207ac10381db0cc60bdc179810b069e022c02b82ab045524460708107106a04e44928057011522c634e84e6907f12b4257867d076920f62b5867490770b0c1a98910895312a42a9483985960b241fa4837856e0ae436e40ad809e02b241ac2cb08ba04140ab80ce9067050c09c84bb023520c6339848c8b6f0acc17045b38b66198c2db415982b20fd240ec0130ef91fce33982c90fb70dd424647a593da1b74389874b0c1e07a200bc793002d1e3e3bd87a48ef31e043bc47778f0a1dda3bec78f10691dd63c887748ed31e5c3b447678efa1d9a3aec7950eb91d5e3cc87568eab1dfc3aa474f8f121d3a3e0c03513051e36212895887f71e341fd47378f161cda1bbc04106ed1e1e01f88b0876f10941db43b3884a0eca1dac42507690ebe20e83ae875b10741d643ab883a0eaa1fdc78707f5005600a83fa8017002c1fd401380260fea00bc839002d1e963d280168ef31fcc00b4777903a005a3bac837002d1da641e80168ecf1f0400b475d9076005a3abc83f002d1d563ed80168e9f20c400b47379066005a1fac3f5002d0dde1bb801686f30de400b43eb87d6005a1bac375002d0dee1bd80168e6b1cdc39a47238e6e1c8a38dc7370e351c3639b870c8e0b1cdc38246fd8e6e1bf21f3c76707cd000e3b380028e931d9c3ae44578eea115a38fc7750e3d1c5e3ba87168e031dd438046fb8eea1bea3a1c7750e851cee3bc87488db31de436c47258ef21cea03dc77700f51bce3bb87248acf1da42b344578eaa115a377c75708ad0f9e3a783e680f71bbc03d46e18de601ea001c6e100052636005898c91af0dec46b4a018cee28022c8c5d30b21260e1ba89828e8f131c3a3495d8b7e25724acc37712b124961618924928b0aec4a2462f884218ba28fc41f0a3d148620f85208877106c21d4a5186a629c21d0c3750741017e01d805e888f108c223444988461122222c4230889046601e8118823700f408d4117807a045a458c285116118e62148638842b00fc10a4533884e14ca232c37908c90e8e1ba83a28c6f10a431b463b885218ea29ac4270a6914c62138530876f0ddc1db43b386ee0eca1dac377076927e614489f892ab109c4aa48c5807a23123b5ca5114c229e43b5494b8c4a252a529c5250aa91dae3e287bd121a1dac52984f30f761f4c3e68a7d869229ee366837294f30c345284a778cfa0ec42d74a75889a03e424d49d38762274a37ac6f500f529ce30f86ca94e319ec34c86ca94df03e41714a6d8cc61652535c0d9115929a62b4858e94cf083414846d98db2000a532c04f0455298e3428a5c94c30c4c5284a5f8c4a1ad252ec4f30d4123d615982de8d9f14dc36740a7814e23d252dc4f30d4929662b681da94a7294c4fe4a5782260bd252ac8ad100d1b5600181e90daa1ddc3894a5194a2201c486882114a713dc27782b505a2036c06a84690d160ad432f86a3059e07342ef889c94a30c443df4a4f81e207ec171476b8d160acc48682d112ee13bc27b80db01aa11a432f86a3059e1b8e0e689d10bfa000c2b386e30e6e1daa395c24303b51c26279890c8db7052400186db0e11) (ReplayFast.packedGroup 6 0xc94348830100460d8c1b280b317992d9614d8b6498c3109421384b718c1316e1498c5a98d3066c37b4c4d8576313224ac4950b49319e615897298cb12ec4604c6388961232630c6811181317e14d88cc98bb0acc19582de98b70c741b14c3d863a0c7c61e86ca98b31cec14a829b0de1315e0c28c1501153156219864898a70824458475b83de185c3ad4c4f8c2a313a628c2b31385313e30b8014953b2a743ff4c4d86620b7a625c0d908e13126206848e988f0e7c4184c45856a0c1416782570d45310e35b827d0d65040e37a870302053106441832b100130fe30784f50d510a1e0c282f303b60a1c1ae470f8e1e067a4fac50d14a122c6164857103d627d20aac1551161244600689108483003c1204aff8ae62bfa61ec6990d2a1a5c5424c1f807e01042d94b49884a10a42d9461d89e627f230cc61907de1872561c2a1169110c656184309667107c5994629884218a221cc41b08712d7e20f8b5e948b107c52244a9897a12a25e7c1f5183d2d360068bce8d1f1a3c5a64c1790ca23324c6c7c5119923ce5fd88f292eb25d44c64a838ba62a0a3f9c2cb0fe529961558a649367199c60b45c18b8226ca5f4c5d717d12f962eb8be497ef19ec5fb49b18d0226c257fc2c915fd2ab62b48aac960b131458249a58d022692608c681182129c62b78a7095131f845444a85901e2a1241ac0e110691e36020878c876f01041db43b580820ed2371c69f0dc6197a61dc6a9141617e41be8a6c98730d8c1b4832103361b82614c867001630a261bc66314f1046e5d0811a986b0e542454c33875230c621985c5077d30be21983be985b01fc02b811b028130ae1c281e70afd30a6433801500261d5a582c6651609309e01180dc984b1034223417f861605fc5884c238b8a0ea45914c21812e02543264b239646127260fc5d707322fa45f08596983b083c33f8b1898370d0416182f294cb07c453249758bae25d260cc5d70b19258e2eb89629633174c58c48af8ab619644578592982f19cc17584b4876701041d94a4d943a2934045405f8146017c1184c158586082c1a782f2978717143128bc2982715c410485b09823118408984b4953317042ae8a98981f10d42a1472d8b8215743964c0d97762da2605c37f070a2272604c5151252195424c418585ee06141794c07831212d2602c6850d65300e34c83530d85300630481e512b92ffe3e583130fc92ff636186c1031214c25f7c96d073e2fbc2b5850709fe002a209c48b0912104c1d14bfb807a00fc17b4bf9845a028c1574bf784160d641794bf58ca616925f9c22d005608ca5f8c2ab009e28b24cdc2c513352fbe4b680eb17db19bc2464beb88ba02fc2464aed95da12725f4c05507320f525f3c60d12ad18b6196862d0d692f9602a8be383ea08d25f0c41108912f7e2fc895697bb209c14e87e497b7209414e87e297b320b414e87ea97af0b14163877697ab0ec41eb4bd38c0a25725e7c2c7143a2f3c0454bd18aba16f42d14bcf82220bd25e6c19b06c20bfc0e4826b114d0f2e2d883cb0b712f2e07384c7091d2f2606b804502552f1e29186970d890846162821105ed2f161628376814708b40518230934b0b1c4d24a838ad207d40f683770b6923e63e38a8285e323e41784bc3875214542d086530d652f0619586b6977f0a1c14581da95a71a5c33c8ad28183118c06084e6977b004c00580ec939b27343504bbb8d0e18043514bb98c2207944c04bb7856622ca2b0c55f0ac12ed6335848c85f30ab41538a1d0116042c17c4bb3820e237a5d8c10f0d0212ec4644ba78cee2e9a5d7c1e50c222eb61678bab8cae1a8a4b5c67f12d52ea64f6873907112e9e31a834b0d852e9607488089747042c0a04ba1828605ec09f4b9f8e3e1b825cec27104da168a5cdc20f0cfe0bca5ccc38112992e5e02e8234972b0b3c32d857e9727078436e4b9184320f525c7c0910126194200fc01f07192d765ae86a281f703ec1d486dd039a16925c6c093011e150a5c5caed09312dce0e382ce946f0ca451b84ed16e52e2634386030d4528de35286a90d1228da5c3c60512ad2e162798a34921713cc48589ce97070a8451bc60b146d2e061d4849e96ff1d842904b7d89da13d439d4b5b85a22d6c3524b7b81f20ea424e865d05c52de632e849c96ef16d40fd88f496eb039c2474b7389ea2d225b8c66509152dbe27686890d492db627a8b6b8c161aa25b4c6a50d461024276874a96cf0d8c1b48b0f064e066c4664b6583360da25b1c18702352d860c6813896bf145c28788cc96bb194c2bd4b5b81a22d66274848896af0b5c16780d7106d2d5637886e10db220dc06982d096a702a41e94b5181a2050a5a7c1dd05ad2d3628d8ab296970cb419788cc968f17f45a34b49853228dc4668b478d0e1a8a5a2c3950b2d18a6314862311992d0e22689ce9683113406c89ce805300a40198230967f10cc2e2893a967b07ec2d34b2f965e1f5a59dc0b101fd2ce60788a06966f17141d483c2966b043c4d884ad0ce61afc17a494b8b7a252a353c6530d4d2cce28a851712f52cc627986a8965f07bc0fb8808822f12c42558187017e045a596ca5f0ca616824f2c4ad09622794339818914992cae2198542964b0a841b4468d8d1a2c9255cc44d093117ee2fd8ab896530e1441b4b2788b2121a592c68f11992c8e32c85a0951b))) (q (ReplayFast.packedGroup 6 0x345c1d98b19023a0b0c41182f3026e0c746578363052608ac0ee82cf05ae195c32d82b7057224a44238c6710e9345e107867f00ba1754489823303ba0a4c1678363056226aa45bc20f0cfe1664248810f0982269467482f704220c74158836306ca0b440c6819b01a204e40218051116e1d3a0a5ca650ead02f60a580bc9a2b05ac689c363012a1c3a688c4ed09ea33d2687c32f161902ee59d80ff01760b42548c41d152133d62ee8cf49a1b1f9455287d69a17039c6824d098a6612d223ac8ad1011084633f821088d70e042358474916f173c2198299116d340609a8d009a0f037c07287749a0b037c072877c9a07116c0aa49378586041c49b439d873a00e2680c1ad11e533fe2308113019e25546084cfd82a2033a67dc3c112a20122678c97d19e21b12663c1e50fcd32b6338820f198e32b267cc381139133de01a859299eb10644664029841e00a458c8bc505ed25861cf8960916f22dc1e14cf3841e0be251dc695147533c6297808a99df083c17c823299db014402e841299d70e7c0fb859499d3083c1784ce780ae0502672c1b9034e022a671c42b07892476087891c99c30c741b24cdf81ca2ac266ec13d0286043402b808a97ab0c9c5ea4cdb835a022a66cc0b312e5335e0058013002a1d7266ac6351981334e34b8ca094e729cc3264cd197f6285c48d4919840e2462667c1f500c600e20e1c0810385333618e861f0a1a1b1a026c04d0285332602c8cc8999701640454cc9835a050a014c051041e0bc417b8bf30052029c09c4cc78ba625d2662c051141a04fc05380330455330e06f8776998316e43c685b0997f173c1df4cbd8c6215bc2dc4bf38ce2083c2da8bf3178932ee34a883c9973010c1e04cb792ee21ea65ac5d30ad225b46568674996710141df4cb186a60b0c17d4caf8b9e17244254cad841e2f1458c4cab8416022a654c52b1821329e0ee88a2978b0b1c5e24ca5875e0efa624cc490ab1327634a8c9c9947002c00980150ee924fe33588ad121a034449f4ca1873e0e6c1fd8013002a0dd264fc013002a002c3b44c9d8c62240264dc56d0ce932661cd86170b2d249e1618926992f0e5c2474c958d320b0c33a4c938bf207742ca4c91807a01042584c8f807a00fc1784c8d83e61faa645c17502513226163877c990f09bc5aa4c8581e2320e0fd8c81863a0bc2638c0cb09cd31861ba848698af1434595447b8cde11ec2ca4c4f8596005a61ec50310cf116443340898112315a476c08911d930ee0448c4e85f3022417c4bbd81122ef25a6c089169929360448a4c97df02245f749e5811227924b5c08912d5002e044800a80270224009491181122442120c089048100560448014943b022450e40a78112029a50bc089142d0d56044835492430224490491b8112246a479c08911e5022e044808a912f022444b4bd585320d8a1c9c05507262f524f4c699059227a25a4ca8313092c160f087a4934f174c4d34ae9890e00d424449a78ad22a0c4ba805e93430294055823289bf137c33a48e181a6226a433c4b91115218e27e845f02a9217e02088fc90b70e5424748578a8210042a14853864a0d92421c0f110470b0c17b480f8d222ba23fcc5c5075203e459147e1863e0d8a3e3c199133d1eae5aa86e385422b9a214c6810586268220cc19b16490fce219864e81131f1c044882308321a2c1f9442781a6035c44d43f387e61a8a212c2a90ed51066407808910460c3c3e343f38c1a31c21f4c6a30c1603ee180836302d61a9426b8ac281130224407868b01f625dc42f40fb81f6218c21284290ba615a45a485af03f6083c33b87f918ba219a07dc3e910be03ec044880f056a1a2c1af84270852170c35185f90c1617f430687e103e605ac45682cf0d4a008c1f9831d063e0c843fc867b0d9619a44d3859510860df4371836908321b4c363441988321eac4668097011e0f123d5c4ef09a613544298c6110ae1c561d484988dc7183420c82a117061bc426a87150847197c2b281e887e7022440782b50d1605ac20c830106c6135c5c143e98112203c16ec68b12ed03ee044880f156a219a044c08910ce0b74195832f065a1fe443383e910c6255c433860b0bfa03ec342841915660da435284d3170503ee433835f0832063407d885b033623341f8c4ed13f90b7604488670d0a297c43183e90ff2255c47a860503f60b7442f43e9884a083c33f8b19170e217a16ec5d3169103ee4338423084e1b445158556811310a42138a510ff21b8c14e87e105320a8414982b308320fc41f983e91142227c0118c3b065230f451b86f10dc219dc33c885b10c6215c2e1808905c6071c36c8b5501aa1eac47c8b0510a5022643180230ff2022416e80b101f203ec36c87ab108607140f0805d042a238442f4c3b804610641b285b711ea02c40b688a7838e229a371c2b306be10641f883f3084e0fa4214836306d20c741938329187a1b1c33b86790da6218c42b85370b8622840ee889f004632043d58c83012e23e43288b050c161814429885f01aa113461d84ef0dc5320e20c870e9903227c01182b30832065408f8b55038e0b8a63fc03104cd31f613a872898f718343514c798a2a254a63bc2bb05bd31d632a8ab298e711741bc4c7186261f82637c0f1093d30f621383e9085230f2636c10705ed31ae34089a0979b0ad455788a3115a) (q (ReplayFast.packedGroup 6 0x34ae60088829a4f07ac11582a50556022a558cd2311062ac411881f11a4b30043f64d13905e017467f810b020e344c3ab899b063a349444387ec9a4b081c0f5824104560a941ae4d13821601743cc8d2311062ac460087ed17e207c4045820b04612ac61e78c010fda07c45584cff9a5204e40c681a11a2511d626083b5021e1f4c23a8681021e24143cc8cff1a521d5c0288c0f0272021c0c68d1399c232aa522ca451565070e0be81c306b934465e1874e9887082c1154b8b8d221ad2145c28b1052052c43e8b8b01e2043c0838131026e0edc4398c43098e21ac22689530a3a1f344148859023a344440a8691064a214c3168d129a231abc2dd85bf10f6246469180168d5f0b0c414885905b204743578017040e09043f38d11063a0cb44cd86631a4a08ac0ed8293048a0da4157808d0e1d34960f68bb910f534461b28363012a0a5438746af8032344419686b10d5e348c43d855d0cbe168c15b82b90e39348e1cc8ccf179d344642c836506c60a4c04a8be50e1e21ec2ae8b9c988721cc42485c7075218945914b8b9716310c06888ad102a33643e68c2781ca309a66cc8f70482332e18e88870fcd310e3c98c4300ba04e40c68853102a24943e68c079a52301a621c4cb18861f32661c31d0d622cf41784c8386a223da38ec6d90e3a0802621c4670f2604740a788150d220c9415a88a3060222b417f81c919b12e2e34084c1120a0ed45c580d1115a205416187cd1a46309e06f801697171a044828cff002e014409c818d10a6205467084288a2318743e4428b82960a2c3c285110a1a14544138681021e130448283b5096a304433983791a461efa288c28b029620b428880f1021e209c5c58825098e2e0440f4b8b92a6209a288c28b0a221efa550c4990caa196435b8c830b4914461458785029620b428888250976131c0a78827103e201c2e383a915420c7417881fb17151446145814b105a119c2888827099601744af831d11ee0bc41058785181e1ddc06f8d248a231a044828511063a323c17882f504160b1c3bb87bf181f01440728d24980f06840454511829613041da86b70d22201c3df868105862fec492842906a2022c4828d291a46330a0a7c0e71a52249449b814f06a2022a145c61d02960474603828b01e2043c604841f0a22146434286a313fa14ec5c1836898133024430868513fa30144ab8d0f18863442604cc090936127c32e865508aa1074359862b16d20b3c16886fb184d302642a88470d0a27f4602862d1a1e13d4276862b119a066c6074c078982131c434886f0a2a1a14559428b8c3a052c1da828b099620d428a8d2d01ce27f429d885306ca204c18e8937029d20d616c811d125a349c66587d1124a0b6408e88351a1e1f2c05d8701180e03441688657119e2aec3158b68980f302418e88f70ece014409c818d157e150c1b48099154d24b66978c071a1e255c4fe8685180a02ec20484ed157618ac4964d2781ce24dc0a7831d13dd053e1618d2911ee323c1788cab05ea06840a7866102720c2c188805107ee0762145cd2b051614346934c758a2a31d424d4ccb8f96332c24f4a2f9a5e28bc20f8bcc9a5f301c69786b7064a202c5c088129a5f1954348849b102534b628a8d2b0f950a2e34084bb096a24143398d050515251e4a382d0906b00344888835031a022c55f808d10ae0d94197832d0d1a2aca604cd19124a00ec028805701160d4447b874f18121dd2695c4bb0f9130261d48c088fb70de43ed4d2980ae06b409c4d278d0212ec4828d0505160b0c55b88109a4b04e466dc1a119b5157e312855e9a4703941454cff858e33fa690cc790f95347e63c88769a3b0a4c1b14cab991e32ac1784d1b8c4a1ae268cc969027111d606880df01ca346416282c308e934663408bfb05ea0bdc103837907ea11d425a83510a6534060028051027206340d681a10116082c67082f0980f206455bc691156d0a2e087868117f60bd417b8d0119fe081c145813900a2015c1bc8c070115345629d83649a1b09f42d34ccb8fa2319e1d487c295d70a6c1b44aa58076332a45bc8a3101122c61478cc0908734344878875154a205a2afc6850d69052e0a5855f0f7d16064138515041e19fc49486550d22126c42188068abf052c414882f0abe209c2c088070d2224a22c0c14b105e157c107867f05860bcc18e8827146220a22afc20f0cfe043c25d84c1134a33a417b8211104a207c3bb8cad000a0394028882b0272029c11581dd03e226bc3ec414b82961f340a5887f10b2047468b855f099622c440a82b50d220c9442985811a2922c60738793041e19fc161893705e6022418e88870fce22c453280168abf083c08789a519d2084418e801706ca03940288b608297052c63387d28297083c33f811d1a2e319c43288b709960ecc43c84671632220c20c814b10360ad445188ad004607940f0897308aa02c4059849b0a2e1a2c32f8301060a157c1908aeb0471052e0738799041e19fc161893705e6022418e88870fda22c40a548b7821e22dc674819319c1319e68b820f0cfe047468788b709960ecc2338b1918ce346428a8aa5102e202c2e689290cae194c32a82d1059e30ac24d81e1016225ca494c515041e19fc49486b3063a187c1798671198134664098875056a1a4419288a3115a0c040f08cd980463362633c67f041e) (ReplayFast.packedGroup 6 0x2d9437846af906e077c16746ad81c2350a321c45916b518b6342832b13fa34545e045818732165a1a7c625069d1146226845102011476225865e821b04342564475859622a20b1c0df02c5104e0c98c68877732842464163859604240b1435d812e1c3a143c09508e9070e32f86ad0b45058e2308cfc829f104c01b848a8297058c3e98163105e052c1ae879901ce053c33f820f1a823524083810b1a2e0ecc58c8883175e1fb40e180510eae0b142b88c5303d60a1a0e1c799028606b41dd808a829f039c43f84670f3222140e18879029e213c02e8cc91a6a050c5d0808b031a082c1b48293053a08ac3f681eb03e21d5a0a7c11d0b8e0ea40a780f1093a197432c845505a20b3c2d285118046071c4b9443596fa1bc21aec16310e2058c43f879902960d7433f820f1a8210d4021805d109e0ecc58c88830b9a33e221ac16302961e641ae8d4110f220bc3e98d351226220c21a80d111d2345c42744358296058c417879902862e840c681ad01160eec4e0435d82c621fc3e9879910ca052c16c811d110a070c43c844d06ba010c02e884f0b8e0ea424c8a070786145c0788539086a11c40688b3b027a1c0c60382690de90d760b1814b10fe1f4c0e1887909e60d721ddc20b06220a9440d8ca704550d7622689b508e203441be813f028603c40c6849d0a8a0e9c1dd842b07a6213a0fbc1f719bd0d3e2d186531565058e0a5816306ba1e4c6a0851d10521f34107867f0f260d3c288810b184e266c6938cca8a3b083c33f879300a2015c28e81070216005c04588b11335147633f821105ee0b1c00b45118f262e840a1818d035a214c0458c1510290d760b1882902960d7443587cd13fa13a4342887d0386039c439848f06fa14444248395196d14462e383a9197216021aec68510fa20a4316879310b2052c3e681c310e60edc226835d0a3a190c28888488c87147416c811d0b8e0ea42c08a07008603c405d83c319861c0c1b280970de9160655083a90b8e1604078849d1646197435882d116160d922c0ccc312d20502288c05d069e144443d885f0bae0bbc1ec83d7081a2684224451180ba0d3c08587930b7e14440688c2705ae081c6938cc68a2320a402e8d3502861abc0c6885310290d3e3c9813f0282034461381ad034222b447b808b069e20521aecaa112a62124078805d027e034461388ad19b220520b1c14b02c61e142c087bf105a1a140a581c3104e145455941c38d02348a0b1c14b02c619fc1ae8d410386144433f80e71a9203c4494820f0cfe27f44d584e90a76248c602861f1981144667f851101e224a2288c20f0cfe33a410882f7198a0b1c30e877c82c7052c4f281630a22187408e87cb0a2a190c02e883501e23022321c7cb0a2a144442180f10936197432a82d1119e03440a1818d06d2190c2a14843827e050406880e901c2063416889ef05620c742a08c8f05ea23dc274866518c1058e0a588430cca058c45bc0e7145612220b1c9e502960b6408e8cff0a2a058c01d805700ba24b445b80f1124a022c0d08351027a23dc682416393ca33fc0b180f10a2a25e469648b799fe14546048d1f1542351a0b1c14b02c5210e4f2814b06ba35146a480f10216210c02b805d0116305451748439a92042c08380f101ce050c0d6808b04163054517885f1086349c152822b03ba07c445b4d4981ce04fc09e8d2900a223cc3398afd0915351667f85151a5a2a846a3805d1a8a03c44bcc49f083a25e26a2c9051a89351e30e88449a8b04fc682c61d1a0933fe30e886893cb052c340810f19fe27946918905076a017428888df91be03a41bb45819a8216026a1c0e90eed24a628a849b0caa24a2489c20f0cfe174c54189128387070c3e548b18ae222c24d5c855179a204c1b282c31355070e28a814b0cfe0d746a0820f1252195c32a82d10936034407881c302793506107867f021e27944d28ce9120a33141bb4d2399fe037c6914d3f80ba34f61ca85d707ad34ee60087e493ef00ec09f43a193ee0e842c64163827e058c0a041c39046070c1784d3998021f8a69bc05d0bae24641ec83d7073223f457e8107028202a44794d23821e33fc4f2890501ca0dda42fc05d1a6a175c48c88fd10be03941db8d2286bb00f401f8083010a323c411835c9a6b041c06f813e90bf33fc4f280e501be217a637c5151543171c1d48aa087e718941f94aa198de2a82699c09b00dd279608789e49a6305d424d4d2f97ce1f62232c4e308c934b630e886e9a271c0c05d4cff8d02043c4f280a1027e0ed40298bc481431a04087813f027a028447949f1856e273e2038ba892f31a1428a89fd09ea13b43168c051a1e18ac466819b06d211d604c854288630e5c01c428b8ce62f144d8414b851620bc43f814b08ea21e444289cf10e2131c4278431029e039c3e94431910a21c4263884f075227c42e380f1026e127c24e8b230a2e197432c85a503f622d4442884f0752171c432822b04620a4c2ec8433086230c43108575166e101c4bc801e829f0ea44f885c70fa60ea4438879910ca047467f814f0086206c1e083c3114622b41ff80271a2634ae22a80b10939344e4e889731563071c2d249cf851620bc43f814b08ea21e41db888508ce113426587d3156203444e74ab180ba20bc3cc8cff020e042c68982ef15621d5c69387ed1a5a24646954d2d8bae)))) (q (q (ReplayFast.packedGroup 6 0x32842ca41c1815207026b1c1ed0459105e2cb84170c3535863a5868916d1356641b8d589abf0b3c5ab86570e9613b43524d5d8d12356e200874c9ab30b4406986ae95cf071c36a425f9596106451b423b9712183435486a315ce102c12e825f039208ea6abc29d1727183432544f183ce2e4a275c67b04160d6417d42c189e213ac23682c09aab30ec2ca4d538cae25da6a8c67b0116285c31a86c29a9f0acc15a87ee918b117c29588c4867f0cfc06c89df06c6195c15b82b912fe2534351829d004e15e436a4d4d99ea20626a5c1770a4135261a982f29a8f170c2d14d45883a107c55c4d43902a0c7c3ff4d418bea0a2431c494f80ca099a2d4caff0ead0cfe06c85a905b202ec16889fb0cae0ad415b82b909ee25fc563894d0d46009c2bc86d9000627b439787190e720cfc1c58079129e07a2563c16f158d2c26596889c8b5327843fb80d916110ef62d485a3077a0eaa573c6890d0e2b9a697c855119934b63068b3095cf2b0c57388cc9a4f1b4c36248d389c2234a12dc61f14a1018627b8d168043097412d802100c127e64fc86c29a4719ec4cd4d1f8bea076268bc6130d512dae27b8b6a965b1a24596457f8d0a2aea160c5610afd08de16082371291345610281da9a271abc06d8d0583c60b5a357c6af0db933fe00680050f1d33f65c380bb10d9272e16f82e103fe07f44e54cf98bf2306267ac3110fd533ce4a089c299e30b2c1bb48c5896a23142734cef8a0e123266fc4ed19a1253e06c894e99b310243a64cd18c26180c3a84ccf8d3620f2665c4ef089e11c2663c69d1941158e2b185a096f303e45bc4cc5998a12225bccb79138533162438ae901c60dd2661c453093532f62698453093132e614c8ad08e070e542eb89070e062be265bc1a91745325e0748c96996b0e7c074848e996300dc1ba4cad83be22723adc45b1942123c07483790eb6005264ac66b0d361a746508486809b03a402644658b8e16fc42540cd819a1192634c35d0ca13186072876897870d941b1809517851ae60f186b898bf19fc6774c458d163112014c67f00510226161808898bb19ec66849d38baa274a48ec6811239316633c8cf086bb106c1ae4c49800a33125fdc67f196900a62e9802881132fec0444b358d022cd2607c005181d31060078d26984f19fc6794bf38cce2fca5c6c5011891013e0278cce93a713044e943938baa0e4a088c2c7022124de0718936951b131c5464b078cce32b2570c67b1929245e2e98916947f06e451f475b8ada1d6a515c681145529a633d8cb0924f19ec4934a3b8cee28ea51ac6771979268e02b822a92530ae4168443b8c96193c201843a822b00f408a808a90ef2bec17046b1960e0d9444f8b8d114118f62b2865e817725e434280bb01b20b4451a865d09ee2aec4d140bb865e0cb419586ab0176255c5f38c270bf218143ea8803188207cc28fc5d314d102ee197832d064a0c744ab8605184e02ec40c88170cfe32b45cd40bb865a0cbc61389fd09de255c5a3868515c20cac496853715761d4439d86b10e0a1d043b085cf0c7a02ec1d686b3140e147a358c685063a255c302832d065e309c55d82c313fa13bc5a38ae106561d445618b4b0e0a0da404b80bb0c9e187c3588953125210a45cd887692531ed449487b2984f27f4277868515c22aec5618c2692f31a144bc4b0985a228d432e84f71347268c584897e984f24b429b86250b860da41ae864e98131fa4188881693171a044c549b58b1e29e430b86150015253e4da8383129d28be0c78a2e980f1c7c1004bc382e21c3a568c18f15a1073e0e78202978301ac0b34b8d82da190a4d1cb471345053630687dc822304440a680ce96fb015c0a14b21853a2c825b2c4bf14912cee2268714965b13bc3524aa19542171c1d486b10b4d2c2e0d881429593323c48d80570376050a54ec4430115279614a89e4945f0654378492d8d560d7c4964a2b88c2044c25749e59712317a4e0cb8d0251115e41b84570cbd26d65c489a2935707ec4a549a393f60b442778ac892f31ad41b1864112ad25a644f87fa925b052c30e87b110b203641688a350cba0adc15c84ef09ee0b5c4d18957004e15e441b89ed0e961c4c5c481e8925319fc10788c690871b64374804a8a230ae44214259961e31645b3414b8a2220bc0a5880510fe096427a84ed0fa60acc43282d1161e22843218327063e22dc474c81b06221fb212cc87f10ca228448686a50d52206c343868904b21fb418887d2877719ac34e869b077522de5878b8918be2d9a454c051073e07da321c0230b6e02c4321425984b2184c5b3470381d2235a35cc1df0e05190e1b1836511ea025413688a68c5b189459645118a2220a40a587ff0656216408e85b718ba0d8c1b2826d012a05b438745118c5a14440a587f10d7222a415988270d0a190a454c4bb104e1ae63df8a310662201c1888d2e8a2318b40a585110c5a052c35c88a908b222dc3dd46b989761446233811d0a221fdc3fe868513fa1ae427a84ed065e0cb44678cf512ad22c63fe8bc30fe922a6233811d0a230acc1688c5d160e228405885108d73343c3fe85150fee2a7435c83630caa09c4143849b0dea344a316c14b0c3a1fec31688248b97172c304843314fd217e0c68b2a90a7172c2bd446b8b9a11aa421c0d505a120d604c854488e7035423947038db2) (q (ReplayFast.packedGroup 6 0x9f43274a15898228526d7c4c70e0536b66d68997103136b60688cf50fd618345d5cbab05a1358e132802f03f128966b1823503ea28943b44be380a22f8a6b1c2071ac536ae22c84bb091136a615a83049abf35646af4d0581ae3412643c2d1056e0b5c0cc812502560d941b481750122007464349cd8c0a2732468c68909da1a820b8c69111a103d607a8125158e05c44464da797ce22126aac68b0d0a20641a18884998f261c40c4c8d93fe1faa23fc45b08fe35524d1c2c5040e268c62e4be1820e0b1c6948c5c973f0c7c16fcb0f0c85073e43080958d160c7c15d87e106ca0b7c17f816b04da02545cf81ce927f1a0c334893f1032331c35185f90c1a32342ca493f97c20e6c49f4be18d062f8444286a31b02183441687eb1b3b0c4c3e84be18d2e1a5464f4bcf915a0ad43528409161211a46ce458180ba0e6407281f5009e16045f08bcf07b613041db4da18b9e17244308b4714b62dac6d04d5b8c1a2d1c35186a90ca21a2429e8d5a99eb1f4412a8cf49b4b30ec5674d558cde11746aa837899bf1a9466f86a287d30ad434583e88eb30cfc1af88610fd62f641b1860d0f8e35644cf86a30d521d64568868904ea097c27c46b186561ac26d1c4f116ad32e6553836519720d8a429c60510a52de62e383a916f1368627986890dae282c39c89c5004a0e2a6cfc507071e2f2a6cec5df0cbd275e1ca89d698fb243434582b5168e24a4351860b0e9a135c1828c7d060124a60698928961314445844d9b88d2197a6ccc05d0baa08c26cbc2b513be365634582b5121a2eec35184090e9a15dc6c9c4d50cbd237e02e84bb0d02043c5d8890511be04fa030cb8900c22cb43a545818bae16024dec4e11379364615a86910cbd313623081090961040617182df02ea04022f3c2770046252418086b50bce07240598728951709dc0118331128a31344a486b50162071c5454d8f9a9e0b3a57bc69515ed363638185d71a7e25b40f68376969f0e545a785949b170b4415987d49b13196c1684d8787f60054005801306ea0de42434d8580462d524f5c673089627ac17b4d838c2e18545474ccd8d16197a023c047032e04a2251c4a307652d065a0882696f303e45bc8b23199a127a663c69b198d360619289789aff1a6c33a4c738ad225c4445896d03da31ca6bec515093d3526188879c866b19ec6a44173866a0c040b986b69af3192c328862706b935d61ea842b0c9d18865c486a909ea1d2a2b1c6210ac52fb65f685948f570ad43458709114622b435181e703c225cc2bb87aa866718145d6427786660bfc13b86b49ae303445a74d5f97122da26aec207188133560cc854102f22afc2a286a90d4a100c34388cc8237046c09f49f7807a27da669c20d19a932b62468cbb19a619d2648cbbb17121fa2645c7690b7e1d72578c6a50d161f5c40b86110d5129ce22d84ff14e52bae26d848c94e71a5c27340fb8d1603ea473c1770b6d225e0dd8ce50295215e1d485c70b491d960b78c8a850f0d7c369417b82f61f543fb86ab0c1a0a7442b833f15e1097e205825c82f705ec14387e501f21f7c355825f0c0e14dc3718bd5168e1bd43b288970d461a943058c9115b10a1e0bd86ab15d614dc6ae417b8e4e05ec1af82870da6116429284b711ce03c43ef86e30c0e2f5437882b305a2228417180d701a6071c36c42878e4e05ec1af86d3096e149433c899f031a183435186a90d0613a42a9842b110e0c741b08a7282f705ec35582870fee1f5442b87fe850f05ec355828704bf2bac3ef825f0fcd2bae3038431150232b457546078652181a656c199157e35c2575c87301f232b2540c19515d50a1e0bd8679050e357c19387c71502267a6afc43111560d94540c8591ab22b42143c7e70fbe22ac565831d063e28dc3eb82870d322a023d5c0b70cbd05ee393817b1abe1f7c3ea87e5056603e416880d718a20b8c45083270652071c3d54d5f8a6e1aac19f8d5d0fee0a746ba4d5d933e063c0ca8d5d06be2f7442a823a9a1b09e46864d599ab2078c5ab4d5d81f210c4656ccad083a107c24f4cad8dea1bdc3b288970d4a1a8c6688c9188a6134c24d48978caa1a24290849a88630c9c0e0c29506c505ee0bd87d503820c7418f89330d321f5a0e0c3650f720634281843082f704741af84b70a4a116433c8c910c1a1aa435184e90d0610c40bd89330d820a3c44b417b896e149422c88e7086215440bd81c08e4f0d7c6ae87270da5215e0cc836905360a544558b8910ae1b844bd8d5917b7035c4564857833205e456388570a82357c06b80d309da32b2393c33f0e4e1f8c42886ab06be14dc5ed8d758c1a2bc64cf86e3110e063c5c486a30d521a24345874d12f6102c5784727867e1f8c428835f0e4d357619f87e31aea35e419f87e3171219ec428835f0a6e35ec408869906a61b0c30f8bdb0c1a19343518d5d0d5135ee5c4868b188a243435184d70c261d324fcc67b0d3227e441d4d798f8e21aa6bbc24d107535d619f87e310a20d7c3fd872797b608ee4c3899f031e221c1938a2f0e4e08ea6b9c31d110d35c60cc8369053628dc4554d6f841e2e6c33885b49adb059c4de855480ab07c40358054941f18545074d6b8cda1b2a52bc2c714ad35a66a982d084bf066412f83649acf18144364a538392135c36d494f83e2253a218c4b714a5015602a84309acb) (ReplayFast.packedGroup 6 0x364417f827703a217a449586a304ae1b92254c00f000a00340de84a882e70ad4345800f19fe0b444fe80d701a60bfc180817314a6228a2c0c03f0f0200f40e7803b114607741158c5b05e10e0e0e7868b0f0201040078005001a0e0c3be85810eee0cfc3bd80bb0eae296c3c9852516c916063c08041007e00f417b82f10ce60c741a484b50f3214344f74383839e1a2c3c080410f16003c002803d001a23245d884b719fe005c3b38d5f0eaa0e0c189878487071a2c35284ed0d461e2c15a816b17062b2a0e7c781010a020c03e803f007a1e0c4118781007a00fc041807d010a1e0c5348799001e0014006867f0d021e440e7831d06821ddc1c184a99462005a1c1c1050a6e1a143c8878b017627f435b86b512ae146c3158cd8839f323c3c040f38cfa19e40828d1b0f3102f6041807d010a1e0c01e803f001e0014006875714d21e0419e87310e5e1b7438380d301e602f2082c7690952179c40182b3113e0b3c068802303ba0acc0e7838310fa1d64082882d037a1e5c4c1822b0b0204f402b860d0c0a03c404582e304d2071c51c82028bcf1da4254838310fa1d64082882d037a29f44428b8711022184437838310fa04144168759037a29f44428685039e27f42c084e90c1a24b43f582c5061a368440c82d1059e2d6c2f380d10cca0c7456447698ed213a4646876909d20414416890d1a991da60e7838310fa1d64082882d037a1e1c442868510c6206415a87d10ed2200c19887b48ed301fc430886f039e0e0c43e8759020a20b40de8797143a042c50687688fa30e0c43e8105105a1d640de81cf0fa11da609e88f701c21da2431c38310fa04144168759037a073c3c3888519ea34fa430c10511b91f466d387878d9a14a42aa4581870621f43ac8105105a06f435189571aaa29ec44244a9820a20b43cb88ec839f1d641c1887d098a21bc4a68105105a06f44308163084a1faa0b1c511169904163ac810510321a2c15a838310fa21840b184c505a221bc35186a5059e036c2348ae3179d058e0828819039e200c0b187eb1b0222143e8838310fa1d640d885811a6a32dc0a18d5d18c1092e34582b517321a8c06d82cf03c22f3a0b1c105198d058616880db01aa2d32082ccf50fd635cc1af838310fa1d6408e87d119ea1fac5ec8c7d111228842dd8161187a21bc05d8105110905863ac805d070621f42648861076e28941eb886f06fa11cc4a68b4c820b0e0c3ac811d06be1f4467a87eb17b231f4510805d10fa132444485bb036204140b181410eb2037c072876903da0b2434c805d02c208c448c80c50f0e0c2a0b1c75900ba0e0c5854161870621f43ac81b10a4a218c64f8505087a0e4425441058d320e0c3ac811d06be1f4467a87eb17b231f4510805d10fa13242dd879702c2037c0a881630596250c1db830b020a0f641248a9c82c31a643e88d7b0eb203943b482c9049605826bdc3830eb204741af87d119ea1fac5ec8c7d14420174585c87d09922c2a63ec60d110e0da4325865102de09f41ae492d8eb20e0c43e84c5196a22f43b447b5915a179c4514759925a20646bd8cf5105a1d643da492d8d1631ec49687b5056a1a2c16880d708ce0e0c43088a30d461a945a3860b0e9a135432f81cd18f935ee6ce892d08ce0e0c43087eb0fa20c3c6bd88189b430ad46a6c30d103134fe5f387ea925b24b44374acd80ba043c50a88f119c92a2e3488a8a939b0b3c242c6910bcd1206240848502850e0e1c184e9139a243440c49cd870613a467a8c8c914f17e4354458180ae16041638c5c87070e0c44487d111022ee43f589770d16229a426c4f313a91dce27989cc87071f441c1886f0aea36b44308773072a2f2c24687b50896159c40c83110fd618346ac88d10c41159e15a890d0d16228c27a84ed168e197c1f381cd0acd1dce3b98861109a28842198acd06261faa5fec38d004a009c16a4acd8c1a19443248297127f23445a389570d5213d439d8acc8ee70e0c4378861105a24fc1ca877308322d1c69f8bfd086b0c8c1908435121934fe416838310de24fc1ca877310c20fa45fec8a70fa1278e14c8361136e2cac2768179119924fe1c1886f105a24fc29b86d31b5a123c246866f0cca116c22c8d3f109a28844f187730866052c5fe861f0c9217e40f985949a7f131c3da87590bae07cc4834773905a288442684330a6e21843f58bd9110e1f1c53f899f0c9e09f43da85ff0826052c3b986ab0c5d240e0f68902826b339409a88f0944b131c69f4383870624b63da833f11bb20b43e8894d1b65160633d879711b90e0e29b8383029620b46d684670fa21e5c288894d125a2894401867b17c2160446ec05100ae1da450b899a8b0314dc0a5882d0f2e16040c68cdb06d2082c14988dd17b1289643088a1161e2f5435c8b9f1a99229e18888188b0314dc4308139028603c4453880317c2043c26585d70b0224643b448a788320acc4508b0f17aa229c171492d9b4222b440c83111259253606d894d004e0b5a1c1cdad08ce1f4429b8383144a200c6d980db113d0e0e3e8804300ba21345108433078a0e0c6d9c861062614443f58b4d8d5e0182512cb4d035e1e5c09c81430216132c47685d714492d363cb8681021e28fc48288f119ca2d3409c80510ed124b63f5853710c220b45ec8369125a106444389c5113e05bc4bd853d1b63))) (q (q (ReplayFast.packedGroup 6 0x25143c28757036e1b345c68b031ada0c4c0374093807600f4497408f801e0034002808f0efa02f40b982b30f162534167816303ba024c3aa40bd801e00140068017011e1df427981730f161ddc05e8327065203cc52d8b2d0d521a1c2038b67119a0d8441a40f3801e001400680f3002d02f60078005001a02f400b40f3811e1df42798a0a817b05cc007800d000a1ddc3c582b305a20b7c1674093807e00ec46d408f811e05cc1598093001e001400682d9010600ec16880d10ece06bc419408f82e60acc047809309761e442638789001e00140068017010a020c03e8041007e1e2c3bb814b111e0b441678643173e0c9c3c1876706221dfc5db86b90f2a34ac1d487970cee2c62049c1730566003c002800d19fe024c3be89e102e5024e05e80930f2205cc0078cff011e001400680170f16116425c878905a20b3c3b3811f01e61a7c6af875506260c443bb8b9f1011047e020800f000a00f4006854113fa14343ab8679096903ce020803d1656143425a867d0cf2041459f8798817b003c67f80f3023e02f2079c00f19fe05cc0798123113d03ce0078005001a005c67f817305c20b8c13c8191032e049c06b80d316e62562049c1731422003c002800d02e6005c67f808f0922133c0b884cd01f2049424d8093025214ec0cb851702e603e4079894107f60b8a079ccf302e5024e007817319fe31440078005001a005c0b98cff01f2023c24884cf099a049424d850f0a1a224c07981710eae119c1dc831d01261e5c1d686770e821d0c36587250c3e0ee4020803f0f16175458c85b50f2a156c2e485fb087215ec32483ff0711024e0078005001a005c0b98cff01f2023c24884cf099a049424d8517112605c43c585c30872024c17188b9057a0afc15d8afb04fa256429c8a2f1229024e1dc878b04f2167c45d80910126193a092c173001e00140068017011e03cc0b88757077203e4248844b0cba270c171831d05ca145c2498471032e0494094801b0122024c2a284e903a204140fe84b119160e5424644b189d21964225878b164612341be83950f2a17942bd8409160107460478041007e19dc0e88b190c3e1e54256c5c90c9d11c613c878b00f61b9c1fd81250252006c02543fb8f1609e437a8733033214ec486833c85cb05cc32e89c301f20b8c13c845308aa19640078005001a005c0b887570772127c17281fd07960fec4ac843901ae049a21cc1730036007447d43fb958e1d9400d88428797065c4e0436792ba009c2bd42e584f20ee4020803f0f161e5c1d686770e8a1d0c39182031632071c3ca85c90bf615f20e8c67701061b2c60f8531079e2baa0b8c17301f214546be849b0cba195417188cf0b3e187c3cb85d5183d03ce0b980f9007e19a4330868301e605c43cc88cf0a2a35f430f849b07961974082859f05c505c6335800f000a003434b83fb071e33bc3b3408f8706023a079c173001e001400686950d361e6457a8808817b227c0b9408f811e05cc00781d119fe00140068017010a020c03e8041007a02f43c884ad0a1a15040cc87850ece03cc33c879902e20c3c3c140f38082003c002803d001a2324258877d0896312a05ec08f02e6003c0e88cff000a003400b878b01f202f40cc888f024a04a42a085450036143c04980f305ca21dc1b3826d0de103ce0b9832719a902f603e8085010603cc46c800f03a233fc0b980f9011e0014006801705663144171827908e210e408281fd121a02f422a853902f206442a045398f161dbc19e81970e620494094801b0db902f60b980f905660b8c0fe8c5104f2010401d889309360ea428b850f0f1202f469e879505a7035c1694439801e0014006801703a233fc047847102e6314407c82b305c609e43c585390caa126c28b850f121a1a1c3b78439032e151229cc00f000a003400b81d119fe023c238875700fa021404180f311b2010401f8a350a720fec35087670c0a141c3ca839b091d14e60078005001a116c3b384ff091111c60b98c5101f20acc17182790a2a0ce429f849b0caa114c4678623087103ce00781d119fe023c06c89b8811f003c0e88cff000a003400b84e901e61e4404780d108e217a429c86650912179a2f4c79118a205ca238c4e9001e00140068a6108e114e60078005001a005c0e88cff01e61e4404780d109d214e447585e781b21df22c0c00f000a00343b34539801e0014006801702e6074467f80f30f2203e404780d1010614c42c0831d0a721ddc1958d270ead16060b9800f000a0034404831f0f0a1a2c3b38c7b06261d5229cc4e9010a020c03e8041007e003c002800d09e62364491848f091219cc2258b11093614e428a87570d96350430f85f50b6a32842dd87950953181432440f3801e0014006801701e611c6279877c81e7010401e84ad0a1a05cc042808300fa232433c87990a6625540b883f90f0603cc330866702e60214007831d06561e14185830d0499023e0b9800f000a003407c80f5024e0494047853b0936223432e845505c609e447d801d038e25621c1ca1102e507460b982b305a203444fb41cf8162126a0b9c78102e619fc082803d007e0bc418e81cf0cf62a7c3cc4173839e16043c283830f0200fc01e82f1063a0d243cc87910076003c002803d001a05cc2548139028203445188793098a1df42268ccb08e213dc15a868b0f16) (ReplayFast.packedGroup 6 0x171442485c7050e20a4306840b11320ea440a891d10e5171642485c700061ffc10187e7094f183433d86a30d061a2c40a82c306a6220462e897d1051102e35188990ca6205420585a4894317141d48bf4881707ec19ec2c3066909ce3068bac84071ec400187ff0fce216430689291ab201844ab8b890d461aa444c886b0f9a21fc32b8689102a0d4c167874b061e07740f181df080220a444d8a7f0b86080a12ec1af06e500861ca805d0e0628940f681f500761dfc22c80e10915000e01087b10fce1834001831d05660b6442c8baf10f622844ef89291ab207740f181df10d6226c39882030b861a8c4ab87250ca61954343868910fe22740bd88910d521014200833d09d219240ba817905c6167c250887310ce0efc42442038fce2ebc43d860d10b200fc0b983b70a3e25b42c984150c36255c39285eb0bde21fc40a82150962210c66786cb094e0eca010c7e70c1a000c01088290d461a2c3e6830f1029008608e860d063a0b641af8d43053a0ca4193814b0d32008414e85c318f900861af86d3042a1b0c30f864d06ba0da2001c2b30fce216417088f5000622840f188f503fa0acc170860d0b861a8c16886870d1202c444e81630d5210044b98651053e272a001c8a10566078c0ef82d10c1a02c400189ed0e421bb41018073052e09cc12e802108161aa2401c1dd1005231e1ca8af91196123245dc383189922e63378594915f1f6c50248978252083c2e8845d0b5d224e3bc87588fa3131c3e8488f840e266c17c83450ef2247c3ca809b014a1b22446c7950281222646f800d1761221633d8c0291030a74555888690fb1de41b94877863a16de07885b686df0dbc397886f82160bc2431c65b05aa077445748618c4a170c1d48b3d0dc9210e1648c4e907f083c34d4839981e190e085808a807b00f432148358592091468a4833855a1b2230cc2550c3120b647d80f901a2318c24d481988b2074433a4005800a2b3209ac0050269200e0028dae88ff001423f47f3800a225a082c00502091fae0028cda8fb7001465847d1800a363233ec0050cf91ed60028cc48e070014381475b800a1d6a3ccc0051a6d1e5e00287da8c5700143154795800a33923c9c00519b91e460028c588b6700142d94029800a00a217cc00505f11e2e0028a4c8f13001457e4787800a2c6a287c0050a1d1e160028ac082b300140ac4783800a20e23c0c0050fe50dd6002837486f700141bd43f5800a0fd23bfc00511f90fde00283f686f300141bc43eb800a0faa3bdc005107d1de60028a1c814f0014053476f800a285a1aac00506a91da600289208eb3001448d4733800a235a045c00501151cbe00288ec817b082405e41c195020702392c68b0d46243462284d719a1070615a82cf03be0b4455e8d8506420702308c7250e5e27ec068890d0c211c9600284e9067e1df439787db01a222b439242d3977624a45d789410d4a1aa416782d30d122c12308c00507ee0fac1fa8a850eae0cfc3be837906f61cdc1ba87db15c213a43bc89fb114224a435286a901ae077434386890bf216543ae861116091cbe0028685067e1df41bd837512ae17e44fe84e90fb6034416b81dd0b2a25dc3ae47258eae00141fb83eb07ea2a14068837906f62b8444f87788e0f1a044d8810f097e3422372c3a90b8e189461180f1190218b235cc20f011d16662cc8a9a8d6316646a0410598e60412350ccd30209147e28f81048d373664082467f8b322a8a33ecd51020919de6b781048c73304c08246379736041231acc1d020918c6489810484230844082462b984e0412311c8c7020917a658381048bcf2fcc08245d999d204122eaca3b0209174e64e81048ba32fec08245b9922e04122dac9d3020916ce62f8104805300a408245b1998204121c9c393020916be5a481048b5b27a408245ab934e04122c8cc530209160658c81048ae32a0c082456f974e04122b4cb77020914e653b81048a1f25ac08244cd955a0412258ca710209124e54a810488e3299c0824439940204121ffc59102090fee4b28104876f25c408243b5930a04121d8c9890209084e1098104841b083408243ad8b5a0412104c20902090e0e1d8810485cb16ac08242df8c6a041215fc63102090af62b88104841f083c08242158cee04120e8c67d020905ce2e9810482e3175408241298cfe0412092c5d10209048e2cc8638823f166410a40f38b72041205ec5b30209024e2d88104811f16d408240858b5e0412041c5990c6d01f62cc8888808315bc082403f8ad2041201dc599076d003e2cc85d8801b16641da400582e61e2c0078005001a023c159803b0082160416882cf0d6203440118757062205cc3bf82d9010a020c03e878b02f6058c3bd803f11b101be21b864e808300ec3c28005001a003c1878766807f1314049403b801e0014006803f0f0a00ec3b3403f801e0014006880902e61e2c18f88a3115a190c2db803d82da0d9201dc383011e06dc007800d000a00fc3be8173007600f44f081390ef500fe0078005001a20240b9803f142201ba01fc005001a003c2338173011e14dc020803f0f16131426184b719fe1e243c880f913b631444a28785063a1d5c3668b790d16228c3cb86a303ba365451a86770bf21e545e385691ac901be0478005001a003c40487670a0605cc03e89310f22024c67f80f913b6)) (q (ReplayFast.packedGroup 6 0x158603a8560882701d4209419d80ea06723e6c07517991c3e03a870e854701d415147c580ea30e23d4c07518191e9603a8c0a8ea301d454b474d80ea2b0a3a5c07516d11d2603a8b548e7701d45b3473780ea28da398c075154d1c6603a88cc8def01d43a6438780ea0e1a1f3c07507cd1b5e03a86d68dbf01d436f46f580ea1cea378c0750ea11b8603a86f68aff01d437a455180ea1bc203dc07500f5139603a874a89c701d437044df80ea1e9226ec075170512f603a89d0895301d44bd44218c6a083c4d283b2883f0b3c15a87bc883b083c311441b8cc219b444943e38f92277c3cd43e188860f4a1eec4dd09bd0e4e27184e50ce90a5e3ce833f0fb1041631382970c9d01e62798af080eb1c6403a841a80ef12f4255407580ea12a44204075824a0f8c1f083dd00f201dc03a81051a5e07441c183b10412107425e857f10ca12c429284ab08be11841bc83930e6d04160828d4510a11076082874910a10416082841b88362172082c41f0842154425488410e320edc0ee8395007e107c20e810509d2219c3e2885517961ea4416849911461fdc2258730820b2b74082441b8842106c30287cc820b0f8c1f083dd00f201dc03a84a90e322104261882915b6172456a8105076e13a40f989ff0fbd20a625488410e320f8c1f083dd00f201dc03a85f90c0a2b54410c125007e24f22a8cc0510c902a62aa80a90aa1205615e82090e7d09de3488276884b0d7c212410582e60412406c35313f11ffe26088ba8fe706e441947e789fe340a369c0810fe514de2638c96899714dc265450b8a6e142a284c5370a11133e29b84ce8aa714dc36944498a6e1122222c537088914ce29b85328a6314dc29840038aa6000a2abc557000515562aa80028aa3154400145598ab2000a0ddc1bb000506fe0df8002834b069400141a98352000a0d5c1ab000513f627e800289f713ec00141bd837a000a25bc4b7000512fe25f8002897b12f400144c98992000a2a6c54d000515262a4800288831104001454f8a9e000a221c4430005149e29380028a5314a400145238a46000a292c5250005151e2a380028a03140400145058a0a000a21ec43d0005140e2818002836306c400141b5836a000a2a5c54b0005131626280028d9b1b3400141b7836e000a261c4c300051cde00a801300161cda3e6c5c90c911cfe0e88383011d1c860f9851e8953107420d84a906fa32fa254c71909521c8442e44a98842106c2e684a88e4305cc01f8421083616342fc85cf0c911c6620f841d08361c8432d86590e32000c39f88410b8e1c5442a83bf06fa107c20d853f09d213cc42887b188b226fa39fc73f10a21c64001874989e62b7239fc7210aba21742ad842108360e542e18cf90c911cc6570880c8043131c01047198a6e1c842ae85650ca6196c210841b0b861cc4410864f053a0f841ee82cf05a2008c0f487130e3227b43a480d509f21a92398c5c30e42159432d8421083a1cc43d485a70e7e1ec43ef83130f891ec603c82cf1252078c38e473f8b86107439887a90e42157442e85650cb60f7420d889f13be034421388510f8a1cfc4eb8bfd077e2102399c89f059e008c0f447318e661fdc0de873110ca1b34390855d10ba196c3d880870a520d3436383730b3219fc34a86c51266215445a841b14da24241be85d713ce21023d8c7b110ee1cc443287210cb61ec43b48995147d1ec639783728e6706f4398886514fa0d2433d86cd149614a439747318e42194c55d47218b86107421085a0833306641b487030d52191c2a24703883213b427a8199157e0da44558c871ac2278c56180d70dd6012c3b2464d86221e822f7c9fd09da13d468789e487d30e54263873282670aac152808a802f1e54105813311e1000e3e68003002e0c4c41440178006005c18887cc829718142788bac807b0acc45082d1007a0b8208fc107124d005e1af86d3102a1a2c35185f912ee21ec00b800305560a9404582930c9a17bc3d8881506be1f841b187ff063a042c178821f023d005e2f787b1102a1a2c4bb887b0d4a1a8c20485f90c9a21643818173029608ac02b80170ffe350c15d80fa82970d7c2f787b102962054345897710f62d1c35284e90d4610242fc864d000621640fd87210416005c046807f056a22b41f4816b01a20c8457987cd09a21fac0338be11551005e1af814b134619ec0018c5d0ede19c433682c70d86165400b86b118fd1c8640a87ff1a8631da381c35f045a08d402b811f9212147c2c786690ce215b40a58c5d050a047a125c24b1b2a228a133c25304cd1bb61638c6c8c9b329c40a42d38b92181419f83330d46079c0f086530af624a41698405175117be3e680030bde0c4440a45ef8dc6216434588ad07d22af4451890d0bde0c846c284d7039236a22f7cb470dc621641f48abd11320c843058af28b8b04a460d44a784121a6a205c5d713210a1e15d8ccc840706e45be40038fce000c5f3887e82c705c402e85b28007080c00187ff0fce058c2058107050e2ebc43d86350c6201741d9440b82c6000c3ff867b0406083c48285d905ee0d641638017181e1f32143c10f175e00a443d41638406000c3ff87e7050e058c20580051051102e1af86d30b86129a0b1c28700061ffc33d82030fce00ec0b18baf0f3221ea0b1c859098e21ac4a68162850f080c00187ff0fce) (ReplayFast.packedGroup 6 0x1a843be88930a6a0e04226846f18f20a5212ec62b04ba015c11385e70a1d09761748637069209740f582dc8e0f24ac40b42dd8c62027c46f8b8705b91ad6495881a8b671ad44c78691163d097610782e9131618dc1a4812905ee041c18e825d037202042d985bb0c620774315809f02c61c1c019802f03e202b40a1842b12b2187c31d83ef088a1314324896511062e2c40b496592ca182435a86910fad25964278871135e1fb24acc20f025216c42ad85b30b7618c404f88df127b18142be470787ee0dec31d85b085d309740dc807f0ce60b1c16282e9021e176409c834900662f141fa870685d30b14163867104ba06e4040820f025216c449e834905d218ec09c803307ed24f60948671041e16c416382c50fb609740dc80810c6218ac0b185d912fa358c364893d028600cc1fb83eb0c761114366493d8262153c2658445081e20c212ec5b30b7618c404f812902c6143c3bc86710ce60b1c16285d90fb6042c087808b0d4209740ee88cd03e21b3c18c88df127a25263ee8987101524f65c389311729237e40b89870fd123363ae8b870ead09762ec810f01e218ac1b9825d037a04b409a848b0fa634843e441158456005c02b887c805318d4318841d005217a431b83b300ae0a3c08a48c7891e3094300c0a50285171635285cd09ea1a8c30085c5116e1d2a45ac4b708b219e446648978bae231a314c1ed120d167e0fa839f17d912160dd81a98352022a229c665112e081c1d489ea885b017446f8a25007618c219cc45d06f10a56274800282fb228c46c81df0dba0a543e240a98cf214942aa80a90d8205f4319808a852b0a6c14a84e2866f132450f425784ae24cc3df425784ae255c306830d0f71095e15987bd0662228c45688991292095c24241cf8a2a0acc0e1811d0796119c6028a3106560ce419b842d09ea13b416782d112ae008c2ee86f10dfa037405b81ce885b24f40ce854087971454602861d116a22820e1ca3106721454602859f0c3a1eb407c83cb0386126c216845309ea18a22cfc59f14620cac3d183310f420c3c3cd459f942214546028a31092203e40e1849b077210b422584cf16b112560e389dc85b71e846a4879a8387145407c83cb093e145416d833706722a4424a859b0b3e070a216ca31066e0ce41958515148e150449e853f0bba067421680f919861c624aac2a70f29102e0fa840a927b24f42a0459d807e163a16dc65d05b6126a0e1c1c305c5125628a86590b3a12620e1c49503851676329859d119d250e02e84c7028524fe30f8c54927b025c29f4933865625e2498c37d070221c4262850316e917165d68601059e2e545948074813f083c2e2409b813e026c1ea491b80ba213a483c5d7120d10d648d866d086a107431b85f3051e18ea48dc35f112e10d62e18434912f04a410785d1083a05cc44b85e9030a117414181330ae22fe221ac93105b221e401d891b125a0da41b187b70336064c512884f075224bc21a8d0d095124c6444892d0f6d246e16c8879007624b43db8a25109e0ea449789310d4a246c61849318752195c32982cf05a22e7442b80231a56071c38e492f8d0e177c351492d968e06622efc5df0bba18f2490c3a9123b34ac4b9478b8d021de4513878a8c7f0ea42ae83810b4218fc2e042dd85ba206a088c10701be34a4088808a912723b4449491b880a245c48d846d10a20adc168491b880a15d4438838d11121ce443c803b0dae289426984d50e2a213a48bc027004a0b5a030c0610a22344a48ac0e501be1d5a476c2c5058e1d5a33ec625164618b464285a680f7204403d88ed10e2085448a87ad122e0c7418f87fb041e18dc2ec899b0cda0b1c2f4810b0efa21b433e8a6513521f8a48bc36311460a4c0ee803d0ff6083c4d1822b00ae01446448c5c922b2af4451892903ba23ec19088fd10da2264489c5f90a3d23f62788829164a138a47dc68b05ff0ad417f836306ca228c456892904d6072441480230db923b66c0881091bb273445646318052041c318463d8b8e0ea42d04423863e00f20b5c88703be0c8443b407b90220ad416888a300461a2c4c3890d113225dc0b5840901f60c8431e82a109ba01ec26a8713084518f640882b51132243420480fb063e1fec190831d09d21a2c0b58b47130e0b444518023156a21c41b488dd1596065437b874909aa18f246ec18d0f921f8c06887ad0cf62f84525899b137a2f043be48db883a1fea0dac1b5011523661918b0c91af0d6c29486c4919b149425548c9913220420d5c1ab037e022a45dc6790a4a1b1202dc05b045d22de27885770572197c05b82d0916b077431289570bf2147c6b3441d8252107244ec4e10a65220622d84fb111521fe28084fb18510e261c4887b8e7a139242cc85906d1046e6d588bd023521de36e84e290e7187c042407580ea35822f7c0750bdd00f603a803c849701d412542d380ea0b4a0b0c07502c121ae03a8cde90cb01d465c485d80ea24fa2b3c0750acd025603a80948e4b01d439241c180ea070242cc0751ab510d603a843490ab01d4643485180ea2c22310c0750c41018603a80608bf701d42fd484980ea365a07dc07501f50b0603a82c0847701d411d484380ea3342420c075113920ce03a89ca905b01d45a5482980ea2b423fbc0751785096603a82588fbf01d445b410380ea040a346c0750d19))))) (q (q (q (ReplayFast.packedGroup 6 0x58c00b821b0dc91e660b180170ee707d40074583837a13140a14515802e21141b5836d0e9e07d416e436d802e07b416e436b820e038410e42dd801e058a11ec8f1111908764788795027104560f6800e81df005c10c80570ef20bc200bc11503f603bc0b1836b002e31ac18e814d8b86160a00bc36b02c60b7400b8773043a04e40688115040e07ec0a6823d088e170c31288690b060c741b9821f06da218c2d1444781c203a43ba436b802e1dcc10e8139022a081c11e844685bb005c3b982dd0f2208740a6816301de08f408a81390282131428a836b046a16ec18e820703f6111c2c1c62514be194c2d1451583f60dcc17a821f0a2a160c42588611105160e39685828a2b198c28a421d822a005c0a68057043a21f23c8c05d099205023b9c115041605343b94115829a04543c5c72f06d621ba3b9c10b05da25f4045462b9a221d5a16ec017047a05340b182dd022a0dcc0fd82070ef20bb414a8a3e85bb005c11e81630e5e0dac08588f705e207ec10e8139052b170c12e8446802f255400b422184420dca11ec14d01de31741a4897c84432e8c397414d82c603bc0a6823d04161e54315803b0cb2081c14a822105ba21e2315c10f19ce1e2a16ec0d106ae1b3459a81070eea242c074886884430a540a6823d041619640688795040e03bc110862b020e0b743a7884f01d21b34485884485bb053411e820b0cb203bc3ca8295044218ac097810b01160bbc0838163092200ec10387990f221b3416e804d01ce1d9a16ec0d105ba1d743b9877c85bb039416e87c88f23124401d89590ead18ae1ab891b0281088614a8163029a08f410586590f2a081c0fd80ef0772171c23780f106ae0504506805704421d5c3bc875901c221c461b863f11050a560b1814d047a082c32c81fb0f2218ac078810b025e1cbc11a85bb052a0ea45764295847a082c315814d0cb20bbc0838791040e07ec0b1829501d2259214ac49100761d3c3cc829492cb053411e820b0cb218ac097810b0e5e08d42dd87950116041c0b18791092200ec355820703f6259442289590ef9259608380f101a22bb44a98c7913721434274800308861d3c0728c668c571aac0b1814d047a082c32c8795040e07ec0778141141a017402b82210ef21d64315874f01c230dc2c1462b8c561e463558791029a08f410586590f2a081c0778163112605045d18107021e022c01d88470eea256601a83d30d9e110a449c05d00ae1e2c42347918d56058c0a6823d041619643ca820703f603bc1dc87910282283402b82210ef21e2c3ac87750cc6038453c836c8f23053411e820b0cb2081c0878d070f9519663ca82030c8604f211ec0ef06de262c115805100ae1de43ac82f10cc6041c085808b0cb21dd441a81db102608f433ec9870fc9196616c816301de262c1b7822d0b7608ac02e805100ae31743bc87590cc60bc407881070216022c32c862b0e9e20d40ed880b047a261c3ee465984d221e442787570752071441a81db103608f434587ed15da1a9424f82011132134c39188428c5b319c31687d28b3f21e454f88128a2b33dc61b4371801a2ec42cf436d86da21e20a6c13501de0dc40a6805d098e13245cb83d10bae08ac10386cf18ba0d5c36481070a2a0c3c189806311be21343be45158f9221343e7436d929621d212ec515069d0536077836d18d6058c12e846709961b34250884f108e170c33e8c6712ae0c4c0a644a198d6058c25089570c5618345ff462b90c2058a250cb2d10f22cec1d48b6b168e1bd450387611a9509761b8816304ba128409b800f0469167e07082f88b07212c4a5884e89430db407782e902c50be63ba874f18de1d5a12ec36d06e203bc0b1825d046a04dc174425d81de0db40b182e905f203bc1b68c6b06e204d40b18107021604dc098822b120607ec10582ef0b06211426588690d9a128412e88708b07131428784810b2a136c334856b0d9e048c36544db89b614c2287c59f0f2d11be1d488570cb2127217cc0ef06da31ac1b881630bf2160c174810b026e08ac0fd820b05de19fc17c84c50d9e11bc34186a288df19d4365845b0a610be6422886909421a8a174cc6b06ae0bc436781fb098a21c442288690d0a09765508a5e81df19c416382c3058a0974077822b046a005c17582e706e6050409c82e905f216542fc846f0d461a2c5d2881088df17e416e86cd12ae111e48a87d285f3058c1da82c505f21b3a1dac4c9001d0be60b186cd001e131c16e8d0b0f910b76068890a81df097416282c3058e19b4333867102c61cbc17c81a7068e042c10f8ba302720b74174859301dd0ba601a878881df0aa41da80ef01d20ba21dac0e505d31d54600875c81df03bc01a82a70e5e0aa414982e910da0ed403c86cc876b170c1da42e9980216f43f182e9076b1e4436286c3007614a430f8d7509950ba642686cc85bb1cbc0d3825d021604e433382f9043e0aa4338816305ba039401a859305d2349444142e98cce0be40fd87cf1296058a16ec66705f2087c0fd82ad058a0b1c33881630f12224c2c982958c4a2f443ae425d858e0b1402882c310120fac1fa83f70f1219c4345897719ae1d9c2ca83130c35058e0b18129041e18ac12e822b076a005c02880570a1e1de43388673058e0b142ec875d07ee1d3c1fa83eb01e2042c087812f026e328c223808b19da) (q (ReplayFast.packedGroup 6 0x2d44f840378cf61b2c528869504a500ce087802b981e1f0a00bc051145900160b18017000a017401581ed08ca058c002805d01de03c4087812f002e088c02b87790056075c0f581ed043208840458bf7044e223c3328137029e00cc0ea82910c3e077401b8893153221d201bcb2307520892019c86d10e2243c3f1402b802e001411180ef00ae1de40978137021e041c07882190442022c015805d02c61f6c3ba83f70e9e171c1d48b230c3e281c148877d04c609445b88c1a800b005c0b18071044200dc002810f0d02262c4d2800d043a08f417889050ce612d401984bf06920fd42994037806e005c03c823d020e0454041809b01a200cc5a187748137020c03c823d020e005c0a181af013607d43b3409b80f2050c0c68017047a041c04187db006e04540b1803b00e208843978233001e0f4c21584f30a89020e08a807902c600ec03882210e5e00dc2338017001207540eb81ed0262026c32c8203068a2fdc148808307de0e9422483d2813701c4110872f0466005c0f681eb006e045403c823d020e16ec233816303ba04b4511809b061e0c741a485350a6e3492098c01703da01c4110872f05ba08ca08ac079022a00dc03882210e5e08cc00b81bd028608f4083846714460c3c0f680d10b76058c0ee87070aba24f208ac01700f206f40a18033047a041c0b1803b00e20884397803703ba1f6c3ba81150eba2a643a783d308861de41b986cd1199045601b80170066041c078807104421cbc11981630bae284c3a7407980e2088439782330b76058c08a8079058e041c10e82f106ae037c18e834102621324316859e826301c408a8079020e0884478808b000e04d43978233006e119c00b84cb0bae0f440fc82650d91045600b81ed03d604d403882210e5e08cc0b1800f0992026c18e8349068214d42cf895f1a49026e4cd83730cf61b3a03cc13500e208843978233006e058c00b809b03ea07c408a8779076a0dcc367867b183601e208ac1f5022a0f44007409b8eea04d403882210e5e08cc01b8163013603c40988a0707521d3c2eb8337109a1d7204dc16305e20c741a483410eae2a7c40440718136005c105807102c6043c01d8207020e1f6c078821b03f60f5c32c80330eea11bc3a7409b802e085c105879500e20bb41b9810f0216022c103810705de0bac01b809b02b61b340bf415b802e085c103820b01161e540bf8017042e082c3ca820702c60d7c0af853102b6074c3b5831883a70c3441d8d1f14a1057e1fc869707ea048c36581f111a635dc18c409b806e119c00b821700e2043c1768207020e1f6c105810b0116058c01d81310f2a0dcc17782eb04360c3c0bf86cd09960f5404d843f02be0fe434b81230d9626f426d816682bf057c284816682ff0dcc00b86cf0992153c250874f022b00bc0564071843a0344038816303f60c740a683410692005c0ee86b480e3087408a835700e1045600b803301a2081c0ee82c7058624ac4044071843a00dc635820703f6058c0388115052a1f2a08ac0d11686341a038c01704161e5401982070f2212843a780df0f8500de03888ef0f2a074c08a80370efa0b1c083821d02820d5c156817f05e10ab64388163063a0d0428a417f802e085c0fd835702c631ac1b98869052a1e44174403780e204544778795002e058c0fa8033005e087432c810b021e1cbc0458233015a0bb44be854f006e132a08ac1d311de1e5400b816311120dac08a87db02fe07d4019802f03e208742c180f102161cbc0458233015a07ec17682ef055a11141f683ef081e14c40918bb50d950ab6156836d9a7621d2156c46f044b1f74425890f109d074e00b81d30f16247a110c34710dd05fe0bf84c5022a0dac0b18889002e0fdc3ba8221055a085c2cc841b06de2404315422182c604540bf84c511de005c0ee823303f6088403f810b043a03441b8893918b908861b5816311121dd41fa83f70e9e14c423780f1043a0dc41a4867b06ae048c6b5417f822a0dac0b1888911de1e5411e8ba301e21cbc48f82330e9e1dd40fd846e822b058c444803b06d623bc3ca84c70e8e2e8c3bf872f123d01c60b180170b76045400285d7007600dc1b684c7176601c41e9842b047a03c4110817f044a12043ba8c750ead120600b81dd02c607ac240831d0682142c29a86090fda14de31285b28a6b220c54f88168a17257449d888289031b3c4be42258ef211241f5840f13b2266a110c163000a00ec26383d3176606f4221843d0ef208842a689d913360fdc1fa8d8682ff0d2433d899b07ee0fd41f583791b0e122c073850a80e32ecc26385d7000a005c10d82250b760df43ed8789079a0e3c0ea81eb090201c41a48d2280e32ecc0028163002e077403881b90f2a106c3bc88f10522187c04183f902fe238c4418875102e1a444674071898e250c07380710fe61de436782208903058c0de8583174612040738559000601c436685350fe60fe43bc808b01060a421b6c1150bae21b400b81dd17a6058a01bc03b006e00cc0f8836d098e14dc2c1820307a6103c224436d9a7221b208ac0170436058c1b687990ee6005c0b181150ef91e660b182c7020e0bc41ab831d068221c428aca9f10210db60b1801704360dac3cc851506da1d5c33d800f183607cc40489870ea914563cc836b02c600345d88515002e218c08a877490c7) (ReplayFast.packedGroup 6 0x23600b80cd001e21d404684c70155023600b80cd001e01743c6887507a61f2c04680ab909a21a2046c0e71b3e33242244017816a1aac0028827011a005c62e807f00ae02ac09a8d5d17e2051209ac0ab019a02d462e88750fca015c4238005104e182409a85cb0376050c26285c110d104d60688b1c815702d462e8057019a02ac43a4017811a0ecc05a867b0ce20b1c1628775002e2fc43f281350d71005e16382c50eea02341d980b50cf61dbc33b81350fca005c15288390f9504d60668c0110e902360668875016a01740468c5d0ce60b1c1628775151a21a409a803b07ae2134264413598ba19c4002820f08721a6c2f381f1055d023602e80cd10ea0014413808d0157083c11982ab175e1f92046c08d00ba0ee401d855d0b7a0f5c1ea84c7099210ac05589a110d208d40fd81dd0b46169431383ab0e821d141c386e10826144c2a140cd819a204c09a80b500ba18c401d85d70b86329c11a829302ae0e643c4814f18ba0aac3f2415787aa165c2158a86829f02d433d805d000a209c2eb891907321e243ba81071ae60bd209ac0cd102602d433d813500220b141038115030a310433e4135876618d405a86ab000a209c09a8145806e1dd209ac847016a001441381f5026a31743388673028a21a41cf896d12c216542dd84c50bf210cc3e58a7f11521f920a2c0b518ba19b43b780cd10260ad40fa8051003219ec002882705a21f2c06880d51072021c105803304561f94141817d0d961b0c2a580ee826b014404081350f961fac683804f1a52050c1be88690f96018c04087eb019a204c15a81f500a2006405a8005104e132c23982cf028a02b42a785491432286a0a2c08d05561f940b5899f02de221a09ac447073e013c3e540cd819a1f2a096cbe501562fa2066c0b5023e19ec1a9899b0eea341c1618c5d009e0e7c4348115182a1fac0a18399066a132c0668bf100c21f92066c39f00c61a64161867b043e161405686750622153c066880c816b0014413811d10f21f2c0a78875025a10b407383b3108e18d42e18157102624dc0a2810b016a1dd40f6856d106a022c3f58057026a240c262829307e502d621685c301ce01441cf81f5009e022c1058c150c4a198c05a414f8f9600144138879023a053c0abc2b5064a1a443e686b704ee1fda0a7c813175e0c443f241458f96249449b80e71a52303c0458c830ee904d60a1813500ae022a09ac207058a305412286630cca076c0f68cec825b02ec434411580a2015c08a877481df00140a1818d03760da4045803317b901e65768b23093a09ec38e865d16e501c63e9807110f2043c34089050eae245468040718fa6047416c83a900e203bc03c88ad114634ac01181df0db225cc37f8b3b140e05dc07f40ef81a2245416882d7038a196c15c81e30c7a215c04dc27b0e3901e640d80ef013601e4021805107821d5c1be82070112199409688f7124a04c61a8808a825b03c409b8a07091621c2077c2d9031a1fac0d8836906ca09a4492829b01e22ccc24f407980f204e204dc0570da634a403cc14301e2281c24e88710cba13144598435110501c63e9811d0fda01c4188881a80e30ea445688a31a56008c09640378056170c08e80af058e041c01b8c5d013601e4038881b115a228c01187d301de21e4096c09d038e1b5431f897281df0b1c4c584610416044204ec8570e5a159436a4071858e01c204dc2c7006e317403c82c7006e3174083809b103601c649280710116033c1a8866505e9026e05788ad1146008c0ef889b0e4900de02b8107006e1b4c09c807981be1f4a01bc057023e00dc03c4083856e253436a4079820e0b1c33d808305e900de06880df115a1ef2015c02b000a207c08382c7006e038403c884f0cf6317417a805701070c7468c4079858e038408388d5028a001440f86ab00f2202c48886d300e101e63488325158901c60ab8925011500de002881f108a041c16380bb109e19ec17a88a505a203445f087c2805701e4427808300561d3c16282071346317419a82ab129100ae038802b006e1f72015c08300f2213c0968033005500de030884480670a94621402b80e22114002809b00f2213c096802b006603c4085884712a6022c099850d14ca2fc41768037129e162c33f81f714a20c5a01bc6b1006d026e0418079109e04b4007884b046208d410580ef0266042c015408383ba020c3a781f503e2026a041c1dd013901c603c884f025a170c2338071010504b602880570e9e04561628c5c80e30774038874f013b07b40f5809b909626b43ee4071803207d40f8884b00e21f72041c079109e170c041820b040e1d3c04d8c5d05d600aa04dc0e901360e7c02787c28137003c4258bf117721f72041c079109e19ec1158231001e020c3a782c51336296462e8335014e0aac13f83ef0be232ec56787c108ee050a041c231001e08ac03c884f0cf603a41cf8039013a31740448831101613a44864079800a207c2e186ab0c4a02ec4228889108e01e43a7805101d22ad440580830da6026c0448663016a07d40f8884b01df30043ee40b5845608c4149800f0c960e7c4e3409b83f6082c12e81a8810704e40a180f118ea131203cc005103e02ec4228889108e18942e18ab5101609043ee8887053a0cb4197864f06d2192c20180970bfe1a34522407183ca2c7445988e512ba))) (q (ReplayFast.packedGroup 6 0xe7c0668a51110a0464126830b0306234c04580eb009d046604384eb0232154c29240cd8c3e048c2d18269014724a438e82b716e5022618a804d052e1f8c3f68011058619bc225845d08b2241c3aa87e50fba0ecc1cf86350b2a0ea438a850d093a294407884eb0cfd0046008856d03da081c57f8ae1120e20d453484590766046431a818702462942026c08903f6001c2488315009a1fa404d803b0fb2170c05187ed017618941a787e30b4e125c51280cc8147022410381fb000e124418a804d0fd2026c01d82c3023e3174493875501e204b40664089862a01343f4809b000e0b0c19a87ed0112175c37287dc811301343f483150112198c4ba80a30262042c083808b0eaa07b441a4131924a04c417840a3809a1fa418a80890cc625d416183350fda1f6402b86d312321d5405d89110fc50226376808900ae028c48c81f50ea9026e0948173041e1bb404485710145013618a82c30fb2026c3ee805d009a083c0b8863718b608ca026c09b0fba01742ba87d905b216fc02687ed19fa119c4d5894b0c4a056c0ee81e104560a4c1b48363095a025c1968c070e61056e1678b9513020adc15c8917139d01360038491007615742df809b0fba017418a82c30cf6047c1a9833518ba249c4cd81fb01e21d5402687e312a6143412d85a28137001c2e6831505860b640ae865b0cba0adc15c8c2b0dba026c094820f02b6208c19a81dd01e21fb44c0849b0a3617ea04dc72d013618f20aec00705b20b44167802303ba07840ad855d0e5a0ea431e8d2b0135056e18a82c30fb204a4107863701120c7402b8d1d0455055e00b832111f9005e55e82b505a2034c06b82ff0d260d941b181950e921b6c00b414f82e220520a2c56d120d04fe0208d7e81ef0ea465e849d0e2a1bd407b8b7e826f00143ce41358bae130c64c8a0f11022ef457c41158bae2d12088c3470ef21cbc4f9410f8726139a026c4c7072e2d4c02640ef81162a940dd83e102820e9c59c407980ae014402e80070d5619ec62e876f01be1bb4339878905e2170c01580f1025e04dc1d4848b140e01e206fc20f0252001c2488c5d0ede19c417886a10c8501e600382d910e219ec62e876f01120b1417888110efa03c445680191a5601e2066c00708de00aa05ac20101571c8c37840a18dea2dfa034c39f03ea00e201ac65b0ca60c0200bc26b05fa195c1814007800e043c3408905006a01a418e80a10982005c006820f134a262c1bb82b100a201c616880d11a31005e00380a100e201a416389a50416005c068820f021e1a0405a84b50a1a130418e8035128e00da038c069000e043c34080b5096a0624046890500e20fd42998767124e1dbc40489971a5101c6003810f014212ec01a805100e2303c066818d02721f2406880bb01561f4a038c0070d02014405084bb098201a401a820b06b20a04147898b046608ac33885bb03ea03cc67e80710055033601a8ce100d102d600380a1097619cc2308681021e241433587851316082c6078051041e1304034831d006a00ac2e18365031a04e43e480d1017601c4055c8ad124e1ef2050c069014206346708034814301a4003810f0282283402e80570516262c105820f0156022a046c069000e1a0408784bf011a0a2c4c5820b041e0284479808b0f2202ae0c4800d1491028602b81bb0281023600384bf00d21a040878a0d189206ec17388f280d3001c340810f18d619cc03484bf051612bc5068527037632aa034c069000e043c2ec85bf0aba0bc40fd8035111215d42d18c6b0ce616941d389b1098200ac04683810bca2a644d9850d19fa1a0452b8071185611cc0f08b990a5e226c0688cab0ea2015c5b08540811b001c08785d905e22224105868114ae2414046406980d2001c08782f1041631ac338805d142a13043f5828b08161f3a034c007021e176444482f1041631ac15884290d02295c482802b001a26cc2868069011b1df460787c880d301a46078709101101a63b3805105a2034442f8138806b001c340810f120a001401a80690eee03943df4069800a001c01a80df0f7d00d6340810f120a001401a8777058e269452b80a10416083c260800d002d00d60028681021e00640288139027e12fc26084bb103e209401a8081010e082c4798cab05620a04115823303ba07d42dd882b070211ac16a8473058100d6002810f181e1efa00bc0a1097e043c2308111019e30440c084e1113a249c0ae4007819a21d40348017000e081c16285bf0aba02343f2837d006901a600382c5040e02343f280b50cf6033443a8005104e0af42e48134800f033443a80b5000e02ac00b80cd10ea083c2ae800706fa16f401ac6090af5001e00b80cd016a19ec3f28035058e047c3768c5d1026015c1558007194e01a2003c00707462ecc1d2406987de10540348266806b1f9400b80b5022a1f6c1ba803504562994099876f10dd00d63f280b5022a005c01a8033019a083c3e587eb1072050c5f883cf001d005e06680ef002e0db2077c0170fca033443a80b5041e02ae0778335015504d62d8861f164103be16180ab9352204a00bc0b50cf6005c10786ed011a19c416286a10eea29943b7808b02161762046c0b50cf61bb408a8c5d030a29946ae8774802f02340668005104e005c007805d0f1a02d426483d30886317415882d1059e03440ee8ba101dd) (q (ReplayFast.packedGroup 6 0x74e04087e3072a00443ea88670fca073c3f687b91796074a110c4c311010866268822104321f5c00887d512661ee43f685230fce086a110c0110faa2c3c5ea8419168e2db456c41ff912207fc1938894843f0ca4170421d873e1d5210dc0810fc5086600884230fa9085e15f86ca818b290c06280e71b5503160d780e7042e04f40a18011018a290c0738043091e059c3ee8397071e34ca10bc4c70fba290c021420b8b6e04e2101c68b0b8907e632482710545030606087e90c0a07e20bdc17b0fd907e600887d500861e7406087e90b9a32444ab86a30cae194c32a86890af60df41bf81190dea1f943b080f9138603d624d81790a41030607a87d7018206ee34588bf009903d63dc80f50fda1a6406081bb08b219e424680eb01c61d540ebc56d059219d20ddc0c100221f54021879d03760acc4df41bb889619940acc0110faa1f9407c83b90766277424e81fb022f0ea42c040f580221f543dc830f12661f62060c0110faa328406087ed0d0a116c1cd861b03f21894559880f0a1a1f5c0aa87b88183116c1cf837d00861e7434b815901a2120c07a80c10cea0ac416840c188b600443ea80430f3a0ee401f856d001a1d5408b80c10fca143407c8b8081eb00443ea82150cf2171c3f280f907522dec0fe81ff01ea1274093895108aa011443b4159873e0044021879d11d606ec0ac821503521b340bd87d882b300443ea80430f3a23ac25b87e50d2e116c29184e7040605643eb82bb03ad080e021879d0ada32b415887810fae075e00887d51386276c18e87d90d9a1b120ddc69706fa004402183b9099e19e446283a70b9e30ba021c0110faa173c0ea81d70fca119c02187e90c0a25dc5c389810ca61a2c3f688530fae0df424784c50866280c32482710f722174187889f0aa606ea021c0110faa173c5a381d503ae1f9408e84670aea080c1be839f0086328422d88eb098a073c21987ed077e0f141d4803f042a32b43c087d70d161d2c37d88a1113e159c00e845501b9010e10183b903ae0ecc3f2820b008607e60fc851e8237231c2ac404383ae1f94101837d0022173c0ea83a918620f0426280430235082e1be80110faa173c5a385f90b16255c35486a30fda194c32a8689096222441d48715077e254424e817708021c62101c5cf168e07540eb87e5091e1234262866f089610cc0fc85950bf21aa4501864909ea09c442e8715166e2e3c5af41f9802228f43ea41f78bf2162c2c388730c910766008803d0fa9075e00887d5142236aa0eac01114221f520ddc02300221f545bc83a91a5625cc0e3809c830f008c06887e3035206ec53081c7039a22ec0c341d382f61e720ddc0d10fc600443ea81a914c222ec3f28b79124106a600887d5096e13143f28b790f39061e42b87e4830300443ea82b31516228a0aec87b0715020604080d901aa036c00887d50566057416781dd0d4a282c3548b2d0ca61a1c5b5837d0bf2181442084e50fd2071c39e87010b2e0e2c080885702e5057627784f309ee020423487b901aa036c06c80110faa0acc1678b47108213941f386f5038e073438087710ec223d44ee81010cbe05d4342868b0d3e14843eb8ab9061e1f643a68bd506d21c641ae8c210ca2166c31741378d0e03be34484e48133192c04c8648819b175c02e8791149e08c2040c0111b15016622684c9010201640778ad70285004600880cd05a20ad409840cd8022033406c8136819b03340ae87ed00220c741a087d702ff0ad446e4111841e05c4088415d819a1fb4008815d0fd2172430288990fae027c342801106be157c3128ab302f206a20aec0cd0fda004434287e306be0b640bf818102ba04a4340855f0c4a2acc3f28179119e146c0c381a90c1617f437886f50e6a1d4c19d807304f209bc2d383a9087506a6325864904de026604c82a2830f243444c8b470307102437b4181856219cc16382c505861d543eb839f121a13a44df415d82fe1fb40ae86370c4a0bcc0fd8bdf0b4e168c2ad867508b21f941d487dd072a30620bfc5c302fb04a410785e905e505ae1628c9a82c724a4394415d8cc219b4008815d026103363f180110cf60d2406687d7056a266c345815d058e1d544bb82d10d4a1fa4068815f89d2311a0aec68b056a00444cd80050f3a18dc17985c30d4607ec16885f90c0a034406b80d30fd2228c48681dd0daa13a40e6850f112e169452b87dd07521f92066c0cd002105462fc804c82631f5c066c30f0f71013645188ad121a077406884e917d90046026879d00221fa406687dd0b9a2eec494897706661814329868903c21e942bd4119896e2c9a066c3b900221fa4026879d05a61f62044c27d04e20d8a027c5a10b4a09ec100401988b21a0425b86750ada1ed2008c011009a0a5c3ce87d90d0a255c37185f90c16219400c8b5702e607742ce40198d4617f455989fd09a61c0c37b4011809a0a5c3f1879d062a0b0c3ec87ed0cf60d4c34c8011003207d4308845d15c232ec2c4804f03b209341448a69010e2944442811317d6136c2a34019862a013414b87e30fda004434c83530cf60b0c04485d11976006402781d9049a29a40788113017e1f94066828913e9033624f83a90fba175c44b8395082d013e18581510635006618a87ed0d32013414b87e30ba2170c570855b0cf60b0c65d801106a61e7416c87550032) (ReplayFast.packedGroup 6 0xe1c3dd869f09de13dc4a68511097a0dec3df894d058602ec3e983530cf61a6419f879b067a249c63580f10f96254c226850d0cbe1b2c15b828d10a2176c09143878d3e13bc27b894d0566144444f8385897a366a1bdc06106f60e060d487bc86f7119c34582b507c6296c16ac1bd05a909fe0e685610da907be0f7827e823312dc08c855906fa338a1bbc1ed041208ba1b8c15917121abc173874a86df06a440d436d892a1b521b5c9291b460d763d48c3f026d087e07e821e86af001c3fe43518f4e0cfc422434f8bc636a205bc0b70ddd005634288788027005400942438ae6090c2fb40338fe21fec19f879e8027004c00586110f1d00460198010826b04d4008425584aa237a1a3cceb0021015602a8010868b0954393434191520042099c13300210cee3908010866b16e4008432f87fe0042196c47f00210c9e2c88010864b360c008431b9aba004216ec2dd00210c665078010862f1d6c0084315936a0042189cc4100210c4664c8010861b30ec008430b94ca0042181cbf100210c063c380108483090400842ff8ed60042033c06700210196032801084c3098400842438486004217ec2550c350bbe30a801080d701ac00842a985520042127c255049d0bb630b801085d7095418c41f183e200420f5c1eb00210aae155801085d30c4c00842e78c261abc09b42e380a2160a147c28f02450b762b9872a85ab10940308010857b0ad415e42c185660b3c5b782d103be034c213884302b10af616788ad0e4a077c0f188e081030cc404042bb8fee05e405042b982c2091e2128010840b042409e41a78ae6081412381da810f021c0d38792855f12ec157423f847e0042157c459164e22f4574837484f709ec13e88f4855b05e447340218bae0082152c1d10ffe0e0c02e8171029e1d1c3bf429b800e1fc214bc605177605ec4bb86a91302245c202868903c2214437b429586220042148c39f06e90a2e46884f513190a2622784510e0a1bc20a0c141017e050a140c66f151a0fa213fcda500210246324864f0bf61d0c37583af077e0f0c1c28091009109de0cd87a284d7106446c87c50532138a0bec52302a90446088817c80870a7c021419b8d0a09ac5b786a51a1e255c26e84f506c60da40cd853b105a1774602427184ce1a142f7886b08260da2135cbe700221a14133879b04d60c94326426b8fee1ada133c32d12f10996261888a84c7255c30585fd156627f426986f684bb1a040c3425b8656297a0a2c45908ba0ce41d985710289094e3c18674849b093432842518c0a17242198233049b09c4324415d965a1a943548a0b138a1a1c203802502b9007e1e1801f077d07be0f78010848b0054005801306ed08f615e837a846f1ebc19f886883e707cc00842338b9e280a118c5171a6108961d486530caa28cc42b421d8862183414e85cf06d2280c634421b96de10c43ef84f51a2d086627a8ade83b31a641aa86ca8387108410785aa836b1434215855683530c3400841a58d1625dc3e74187896e23020c0c193033615420acc6210d461abc32b81e3059d04c60d281b482430a7c4ad40c583da0512060c1c30f5d02a643483cb0ff5020634882b3128a0c0411b86b7155e0b3c05c84d903c61b6a004c009115d010e21b86508023086c02180110faa0acc16781dd01021aa42fc8605022a1fa2040c0110faa2d1c15982d1059e008c0ee80d1008602043ec84e9112e1fa44bb817b03c21a243dc840510820314069879c808704c43f680a9042a00443ea82b3059e077402184e9121a1a9435487d70d0617e430287e9007e11ec33a85950b5a0b2c10e404382621fb405482150fba02043ec80110faa010c3ce81210d9a030434a85d5057e0c743608c510a4a1f92090c0110faa1f7444f80430f3a034c5a380d105660b3c054813116de04840ac87e903c21e940bd41598d161f5c32a868300861e743f68215007e056440c8831073e1e02090c0110faa0acc16781dd01521a8c4bb85f90a3e1fa2054c7dd02621fb400887d5056602043ec889f01a202a4366818100861e74090837d091e1ec42674181810206043ec40a981021f640548181830203143dc418188ce00443ea87dd09d21aa430282b3059e227c011860b168e1a9434484e50e7a0e343ce8121043102a600887d50fba227c15982cf02621fb4021879d16f21f9422c80a902420df44df41218b8e227c06982b3059e008c0bd89c902422b9c17140a980221f54021879d16f21f9423380c10352061c34a80a8826300443ea80810fb2227c0c0813083ab22e44df417b8c0a17245ae408180221f540bd8c9103aa076404084f509da1cea040c1d903aa05ec64880810fd225dc30285c90d12194420086f683b305ec4ea87e883ab0a8400887d502f632440ec832706521fa44bb86050b92194c34486a90af6101456c41d3890a000a0bdc7b906be074c14b87e302f6140c0ea8225044f116425b8488844b074c00887d50f3a1f9407c85751252228444f89dd00462b9a0e9c21b02f6074c3ee80430433140c3dc41d382f613140e9888b117a19bc3e841d3872a05ec10c85011512258c27488a682f702043f180110faa074c3ee822500861e74455832b02f5089600887d509d22c3c35486a50bc21a2426e860b0e75074e0e984e901021f8c1ca80110faa08643dc8507151215ac4508c930d51)))) (q (q (ReplayFast.packedGroup 6 0x226448682b516de008c2048115097a1b5432f81c7013a168c05b85dd0dbd045601188990d16000405981e9069e1c5c3a540bf80ca07cc02c87c900ca04542fc801711320e02032c60d00b21f2403287cb08b22e2444c89570d461aa43de87d30d0613a433c886703ae1f0c157879b002e22643de8343086608cc2e7824d0c920a7c30f828b0d96064462b406596de15d402c80650f861834354862109ea1cf421985cf049a192400f8c6710b9019603287bb00b21f2416088a110061e6a032cb6f00ca1e6c058c9291a0a0dc2032c005002f01943e7815702d6275403287cf06d61e6c61f8b6f06ba005c2df805909d202c434f85c5116e056a058c0650f9e2eec05f80170aba16fc02c87c90afa0d9c2bd86a309e20df41c486550162123c1dc84bb026a1f2a0b5c0650f9e2eec0ab80170aba16fc02c816b02f215ec35484050ded05e603286050f9d05ae05f80650f9e005c2ae85bf00b21f2434486a509d2134c26a865f059a23fc0ad837d0e2a123c25b87ca82af034405fc0651ad21f3a032c06501a202fc076c5f9175502fe05f87bb1422019205fc17900ca03440ab87bf00b21f2400b86ab01da19bc2b688ad0f7a02fc3b380e90f3605ac57482d113f6215432b865d096e130c35187cb0f86102449780f682d713a44fd40bf817e249a076c0d100b21f241a388ad0f7a2b8422e832d0602117423e8479062e03b209acc67093901960ca87bb02ae07cc3df80590f92005c0b587bd02f22d1c032879b033204d44948b470b8601643e487c3001a22d411f87cb01ae319c0cf86a512821aa43298689059e182c42b8069838e2102032c2c300b21f24120811f18ba015c3b3806500d108fe168865d0cae01643e48b4713f61a8c274860b0dee089c26987150f9505e63df801700b21f4c5a389570d0a099c4fe855f0c16098c55984ed02f206e620c871882d706543dd8157002e1efc02c87c9115a228c6c080230fa606e41ca816a837301640dd87c882d707cc02c87c907360e7c3c4816b08b60ce447c820705b905ae02c87c9073e1e2400687c30cf615d465d8ca10d2e05ac33a87670ab602bc36a81c710ae32a43e541958566055c3df8575002e01642e181ff007a0b44450832900462d1c0dc84e90d4a1aa4344860b09ba04dc38c83690df61c5c0ca823183d2075600080dc8373005c3df815708461ef401e832b0fa606e45a382b303e601643e4889703aa0df411f848908b208c43e5423f8f7e005c02c87c904621f2c25b84bb03321e6a118c7c30b8601646338c33044a067c35241b983e601643e485f905da0bbc35186a911f213a422d848d112e0e7c2c387c30f062b4c11287ca833f32f437b8401196505de3878d5909c5055e3df8059002e01e62e1814a802f1efc02c87c9002e01e413981dd03c6077c0f287cf0a3e05cc01f83b70bf225b43e18767015e1b7414e88870b9e0da4328864b02de025c13e84e281232ebc3e7407981221f3c03c8332812301e445187bd01fa005c02c87c9007e0b3c16b82b10cae250406886a309d20eec2fc8675068e0ce203cc0590f92077403c80910f9e0edc4b740918b9201e60ee87bf00f21f3c0f381e1012103f60948176812301643028977177605ec35486550d12101442086f70dea0e2449482510832060442e843301fa024203cc01700b21f2401f817306760c644b683110bf223e419c89570d4622643e986830f7a08541294017838a1efc02c87c9033e1f4c0dc87bd1146077400b83b70f9e108c3dd883f02ad005e00b88a303ba085410481c50f860ecc2e7858108461f3c3dd8bb9058a01e40abc79b12522af40ab4017914622b401181c50922108c3dd80070f362af4371801706421d220dcc7bf033e1f4c1048059064e0b2414e81b9029e1f0c2e7885883731efc443831d042a01643e486370f762edc45087cf03ba0edc1d98580833f36043de8be7064d05de0bb87ba82970a7442c40738c1a0a745968b6b168e0d8c1b48b310dbe0f9c0b787110ee2067c039862f1841027e0b8805d029e1ffc3bf405980b21f4c05d837b0f7d01660a5879b170a052c3cd80d9115a1ef434c833f0f7e0d0c02c82150d9a1b1445d850d0f9629d404f87ba82971aac0a587bf05aa1aac0a587bf000a1eec159805909e60ae4486816103721e543de82a90ed20b7c118414b8a222cb45a38b6b09ca052c3e783e70ee21c5c030811d00b208fc04d87bb0566227c4508bd50e66036c13f862f038e23d44ee832905121d3438c865f06d2025c610864f0d3e173c0ae423f96d62cb428880610f7a107c34588ad056a2434011827f1b3508c611f847082ef085412b87d280f3083c62e8079055608aa07ec36906ca09bc1188550814319ec46b405986f61efc19f879b070e02ec59887d311321ef407e87bb058619ec60a800718ba1214050807f00b103f61bd87bf070e1a8c32b82cf00c2144435484f7026e13c438b82d101b607a40e387cf0e022cb4598833f0f36277408080fd0922028401d84c900ba175c1ec842b0b861d3432840a186f61efc05d83870f86319c59d8a070d521a8c596817709ee1a1c050438786f61efc19f879b070e27ec28886a50c0a182c2fe80db0cae194c34482cf02ba04dc4208701038e215c08080070f750e3e0bb80a0870f1a7c1c387bd070b13bc27b82b505a2035406d8384870f) (q (ReplayFast.packedGroup 6 0x186414a40158fd609243368671001217dc0d881af002a17e405b80bb19fa01e417740b794c6209204ecc01105500561fc81a103621aac29981af058619cc3338a8d001a319435588b1039e209c00a825a80131fac0d7828d050618cc0b2801900120b0c04e80ab8fe202ec3fd409d9266209403082948013039416580091061026e22c84b91869025e1ca822103dd023602b8141185901560738016806f0ba400b401980aa1edc046803700320acc04d860502f61a8c19982d1004e0dfc344868703c2034c420408d80aa1edc00c82b313be0234438803700aa1edc00c82b3059e227c494802301a2005c281822710f203e41b6408d90e200dc02a87b700320acc30682cf113e24a401181df01a21b7400b87630a06089c43c8c5101f21a8c32a868901e900de00c82b305a201543db801901a2035c06980d910e202ac0ee82c1006e2dbc5a3882f0352206c345890d113225dc3a5821909d217e426f888304fe0cec0e3889708ae2dec4274055822a21e404e888301ee21c404b80b7011a006415982cf113e077406880cd027a260c42783b301e2015408c844b0cca045c24e411980320acc5ad84890d1621fc57f881a80ab006415982cf00aa1b4404e8883012e02dc44f80d1027a03c44ee81c701ee21c404682e3004604743ab80af12e5045604e888301ee21c404b80b7011a0064159845912c20b3c44f8b5b03ba03443458227027a260c40d887f021216a207bc0550da202dc00c82b30571027602a801706661b440f282e880ab023402a88830b920a5a02ac08d023a006415980b7012e03dc02e884f05a2034404e8871022a20bc02a84e90235045600c8423007a206c1948017043a0a5204ec01905660ae4030882f002e108c4744097816e15d404680190566132426284bf05a2213c43888790b9e0ae403080db01aa228441786d5043e2d1c5968b6b17aa071c1f3874d0e3202743b88369012e2bba07bc0b700320acc5a882d081df0e642da40dd872a1f44070845d162902de04681b10fa502ae4508018813f13040e8809e811b023400b884d10e2039c01b882f035e250c42782030b9a206c5dc81a8811b006415982d1059e008c5b7811d006e20bc5a3805509ea005c36b830f0df2206c4c3811509e6037202ac6a9121a18341b7403780322dbc20c8bd5161e2d1c5b68c168033006401b88710e12018407e881a806f005c00c808d105e201405587b7000e015424883b3109e119c05b88830c6a00dc03c8c3301de0df40dd881a81df001c24883b30c6a0d0412082f8816f006402a884f04062ebc4744055900a02ac3db801900ba10b45d98883002e1eac5d780e710360154120875681570234417892d0031023600c8805000a1edc5b7801712520ba43068158810718d41d98491000e070a022c63502e6083c01f81290ba225b40a24019811a1edc055884f12522d1c00c8883066605ec4bb84f106fe03ba00cc08d0f6e24a42ba801910e201844ef808312fd006600b80ab100a140c022803f02e618d44b683b311da12dc00c8227192a2662022c0170aea02343db80ab168e213c2e780b7008a0b5a05bc0170a06119c49480d101ae089c43c83a9033e1a94354890d05ce23a2022c503168e24a42e782d113f622b432b865d056e206c35184090c1a03dc0d486d510f21b445e48045031a0462055c017011a1edc1dc809b1106175c055882f067e21c42818bef04ca19bc314833881570ba44c3830f1035026e1698333105e21240f2836e811b201404684c900ba005c0d883371746039c48a887100c20c6a046c0b7100a023442782d113f6195c32d82b7056a1a8c40d840902a2220c04d85c3075224bc0278cbd0155054658e80fd852a005a05bc0fd109e02dc4418017126205ea05bc805011a03f442780d1016e206c04d83a9125e05444388b3b140e2dac596838e82a313140488c150cca051e24481358a06005a07ec0d101f902de05b80fd866e02fe0d88016816f2014002882f016e220c345808d0922213c1d986350d4a13a41c286a310e217e42628a61091200dc229850e816f005c12581b1066e213a048c485028604f402b8642809b06dc00bc017009a06943de81a9009a0242050c27b0c9609b413788f480cb0df454981f680b3228c4868725188a078c0ef86f7028e226a026c0a100ca005c02c87c9009a1f4c05b837d072a1f0c00685c7116a1f2c633892f033e0efc1e0890d0d521a944fd840300361ef469581370d5e06a205bc0590f92005c05b81a903761ef205bc065002e01343e986cd014201643e482eb17121a641a188bb0f96183435186a90cae13a416882cf01a20774247848d112e232c3e18c670b76067a026c0590f92005c4ab85f9016e013405f87bc816f27f427489570142019402c87c9002e0e543e185c717ce06a43de88ad01a2089c3e585df18ce067a050c01701421f4c4ab80b7017f18340d440b78f7a228c44c81dd1225028602c87c901421a0c34c86970d2a1a8c3de8ca102a1028603280170d9a03f402c87c90ade06ac05b83490ba60284362808b0a4623e428084410ab2130c2518634816f019400b87bb056602dc0d487bd113217e419d40b7859e077400b86cd007e01643e482eb068605cc28f85d50b260e6c17e4065802e01940d487bd0d1622fc05f87c300ca15d419d85c70f7a1a2c02c88ad1146) (ReplayFast.packedGroup 6 0x205c34582b5157a22b4451890d1132035c36a840903920c1426b84f902921c343af4001804e005c604802716de000201dc2ed05de004a01cc5651a8d003e00484f30d4a2dbc5988a0b12821a1c203800f0dea0b3c2bc815d09e6173c4db843306c236c40c0400f96de2cc41b2836303261372004c00f0ff600e400485c303fe00be5b68b4716de2c3c0dc400f80720d7c0078553005d003e02580190cf6002400782c306a601443d6811f0eb210a4003803b067a249c4cd81fb01e21df4237812d108901464968039807203f403c800880730024007857510221a2c15a88ad00f21a8c2fe860b01f6228c486832100461bdc26a84d70cbe0c142b2814480230acc50889828013003c0048125002200fc0258019042a102c0358071103a00e431c877d08c6094c0284071801e0024092807103e60c62038c009001e00fc20581250096006410a82bf0c721df420e87fb08720d1407380950f5a1214264881100ba0b2c09f80c9018604ea035c00f001204940258019099a0e441768411068a1eb402e83db0c62039c26440398096006410a800f00720afc004803f081600441f6806b0f0619d423185710efa147c17e832680d7012c00c8215001e00e42c082bf001200fc20581250872204402885710efa147c2c983c906ee0a4c3f087fb178a2964127826080a32044008800f007e012c00c821508c619d416380950ff500e60258019057e0024007803f0816004410a83ad0412083c3be87fb007220742318675059602544084039824a00fc266839108222e442c9402d8bf21672004c8450b9e052c422804b0032003c02885cf00120ecc0b9803f042a07cc19a851f062a17e40fb84d1168e1aa421786f68013012c00c800f02e600fc01c87ad005a1fec42285cf0296108c0f98811062a29e400b800915a500e6422800f02e6012c00c82150b9e00e4422802d001e05cc028803f085e10dc03581f30a3e0c542fc84d1168e1bdc354406b8ff60acc4b482cf17aa181c06b81df0e9100b60078845083a083c30f85cf029605cc01f81f3066a147c53c802d0bf22b941174051908a012c00c8215001e05cc21985cf0073124c14e81f3066a019428f401186be012c00c8699005e1aec00788110846236a007c00f175e21b2007c07b0f5a01fc038804b003202243fd8011001e005a008c67b03d60b1410389a3030a04ca007c77d1a1601440f8806b002200e441c87eb05560c0c05683cd001d01c6051804b003219ec163811f020e317440882f500ae0c7415a807080ff01ec3d6804b003201fc051c7fb0113108c07e881080ff085410780df0dda01fc02b830b06361df203dc02710d9012e34286ab06be1b4408d807a804f0dac6a98bbb067e0b3c01386890c0a1aa437b840502f5009e5dd86a50d46183c2bb8d930ded00763448977022e24a435185f90c1a007406b80270096022413c833b1a8e196c2b286d5059d009e34486a5003a035c26a86e306c60d9414c818f10521d245ab883715c5007634489770d46183449486a509a6135437182d105ae227c32d82b70daa0074013812b024e063c05183630532191432086471052040c1e2871f093208042d18a9081471a244bb81170d461834168865b0bf2012c04482791a8e0cea025c0d316de1a244bb81170d4618342fc86a509a6135437183df067e012c44f8ac70952098c19d404b92521b8c19f80d702a2196c15b82b3014627b43738739071a1d2444d818f02ea1d943a283690936012c32286410c8e0ef465241518cbe0b3c0e686d4828b07a411c86f30e2504e62928018822f045c40b868902371a8c30680fc822f23ec069c8a303820c841f282b50d161a9426b84d517b6197c18281cd02c5000647d88a30d1607045ed80010daa034c456400186420c8c15a80010392045c18241198306226208bc1490e161b8c2bf41138c1a044c00b4115898e0a92089c30f1132205a07cc45b098a13ec24440f785de0d1a067c11308b20e4c1ee80cf090628aa07ac685119d02f627f8016816f10743fa40ab8426024a036c06d05a101a65a389290d4a27ec35489410ca61a2406b860b059e01a42d2407d8aca2ac2036c0d1026a089a031c639017a07441d9403186a2207a017c07b1049005611b88268013002405b829501ca0b24339801501ea0c3c16187f101ee00645db89fd02be20aa00ac29500120c3c005c0611049002607c800909fa141400582c3052a19cc16480b70cda199c0558019060e085c365861f053a170c5c9400985860a5433982c901f203d405b800901ca199c3388155002a01b4017803100c6002c03e85950bd60764055801880fb19cc0aa801500da002c031866d0cce33f400c8307042e076430f807d1aad03e61af8295016e03dc138801881ef19b433383070aa61b12055c0ab04e203d2055c29d06be259c05540b78012039416582c300a202da07ac503098a1ed205bc143027212945b140158612059a004c295001206bc161899d0fe22edc4154009835e014400481ad0fd606c4072867103ea005405b82fd0a3e154c03c866d0cce02ec00c83550d860a14141822a81cf086c3fd40b781ca01440fa801503ea183417e8595073e2cc4412401580da0e72004c0150fd609243368671001217dc333820d0c4602da066cbaf105500563f581ad002a00641aa81b10cce2bdc0d78552816f))) (q (q (ReplayFast.packedGroup 6 0x12e00287fa809300043cf402781da012c000804b00ce000c0248553019a119c2e48605175a05ec35189d5004e22640f386890d0e13d43cf87a1071224fc00440cd8c0a2cc403d40498b921814426800f13aa05ec19986a3019a13d427681e70d0e04dc25d83890dd608cc219841905321924024885d022a2cdc1ab41158866181432882a1053218144688b6d17761cdc37a818106c9044e0fc865081f70acc050819d02de05b4170402792ee275401e86890d0e13d4194802680cf000c0338baf006d03de098837305261cbc09f81450c3e2e4a074c9870f4102360df84c5011902964c387ee80cf0294000800300ce2ebc07440cd82f625dc4ea837d0cae13a44ca848e80cf019c06640ed975e000a066c003019a01ea074c60511320b6a066c6050b9214444c0897716d613c409b40a5819a012a033c003098a050c1be817a8097000c3028899002f03f44034009819203a2001c04b0006002403380050f660af400b40679056000c033800904aa01e41618166811f033c098804d01f60dcc397813f02aa051433680dd0b3218da001c00300972f9c00440038006012c3d940599132184c301805880970004052882a802f057440b400380120294415800304362002001c0091002005c052882b00aa131409a8a611246050c05f846700f2052c02580e30b7604544438011063a16c4047818701da0f1c00140a582260022033c0610011005e436880105660584004c0fd102e063c004800f08ce00ea004c18f01fa205c6c0818f00021ecc0048055026a131458b80fd102e02fc00b806702d6033c5be875880cf00043d980bf01ee000c0b58119023618040454017831e00043d980bf001204d42628055028615542ac8a610a1a103407e8817002e064c4008ab700021ecc0288cd7019e05440938090802f063c00087b3017e002409a8055098a03f440b85550a1a15640c98801156e062405f80510236022c03380a51326005a0c9c18f01fa108c40b4009831e002407e8817056a1a2c0c9880100021ecc003844d0cbe0b4435280db01aa13bc27b827f059d061e65785c30992038c2aa855902a2014421e8186832701b4004418f806e20aa036c8a100da036c45640a38092028a0c6c5ed0bd614e20c3c12d19ad058e0b1808a830b04c40de805701ce0dcc39782a70452088c09f81450cfe048c48480dd02a9043625f813f021905ae2118800825f0004413412581a20e9c59c813a81df11842058378813f03bc04f411f8336042e19f800881e704e4069818681d3033c0b540e7824a047c045401380262a3a070c0e30cd2037c06e82450109029e07e8a54813b35c416c829b01d21ab45eb8207013a029c085881f05ee084443080ce813b038404e881e81c31ab410380e917ae0b6414d849101c235c41dc83b301ce04bc0948637047a03cc0ed8bbf0bea0562073c6ad040e03a45eb80cf05e6039c0a3c987100d02763568d71018a027441f412f85b2218414d410b821604bc18d40a7840e131c02e83130456042c5d180a705e1030e22c84b701a604e4061877a804b131402a81468037009400d80a28307090c17282dc82fb01546d540eb81d60ce20bcc5f90c1a07cc2c7406b80d603ac3bb4177817a23aa0bacc33104d05ae07381508287015409a848e816b182c05a40198192039c00c40e585ae0b3c06d82b71081014e02980e50285059e073863680b7022c099805a82af055c1478154802f059c00b41658346005a033c067002d0396072801681d703ac00b41638366005a0afc1af002d0576187801682a7054c00b415b8d561b420acc6ab0c750066365801882af1b0400c41558d8a00620a8c6c3003105163638018827f14a400c41318d9a0062096c2bf003104ae2968018824f18cc00c4125869a006208fc34b0031046e1ac801882330d6c00c41178a560062083c2df0031040e1a1801881f70d2400c40f78d7e0062076c6bd0031039e1a9801881c7085400c40df8d2e006206ec6950031034e33c8018819f19ec00c40c98d320062061c4b9118502e61598732816f0b1c06740ad88ba0c5a051c5cf1391025634e8474811315ac07b407f8176002203dc009104901c614080dc80db1a2c18f82b300da0b8405c893480db26ec4c38ae6805b0b3c35481dd005900ee15a800104d60b4416786fb0e2e008c11840278e9a1cea00ec131002d00064968071004e005c19f8009125200042ba811d0b9e00745a3807b00fe0b4403682cf01ae0774044803b0daa071c0e682951026215c28f4089867e052a038c027002e0cfc49480010aea134403881c50b9e01ec16882cf01ae052c36a407b968e195c4a081830d4501c619f8009026a000422d84d1168e01ec30586f713fa2504038801880f7116c4ab86a30032195c038c52314e626fc0a98290804f009c19f8009026a005c00e8b4700e201ec405807f8232243203dc45b02fa0a545f3801880e3009c000833f168e007400b811d00e2226435186a91016195c37b82cf07fa0774009807b007617ac14e823b00f202da03dc51f00f20a52038c0170c16183437b8295121a202a035c0e3002d01462918018804f0cfc00481350002130c445885b0cde03440768b4e800300043e38026809732bc0a5402780020a744cf86e3110e063c30681771ab21a8c354827504be04da000c017067e009c0008929052a) (ReplayFast.packedGroup 6 0x2dac596827f00661fbc5898d9b1219009e3fa8027101500f6403868b01de1a8a019cbd5168e173c01e86f506521db43a687190c5e01ba00ec60d00c22322008c02d00ae0142005c02d008201340718067003a015c03d80770066132402e806d0022018c00540119a9e00b403d801116261ff422682d10d4a036c06a84ef09ee197c13f8d8e802300b403d807f01020044168812503350206013881280ff201c413868b089a1a9416884ef09ee036c06a828704fe228a019cd4f005a00cc016807b13be1e8c01387a080ef03f4039c02d00c201ea031c11d00e50166071803f02720e0c04f807680af01040ae80371a9e0584016805380b22042026c02d009a014603f87f100a2201c198800b02fd0146016807f001603f2026c02d00820134029815d1a9e01443fd89df0f3d014e0268173099201740a080530efe057c253405182e601445f3824680a300b401f88110f5a0cc4628886903a20e0c2b44041808200b400787f1056601ec01f816102e607240b1813d06fa17e42798a0914b90106016804100ce01443fd8d2d00ad0146031805080cf038c083808a80c734b401b405780ce091a028c2b3005a00dc5b782d1059e008c1b880b302ba31144084041808200b403d868500c205e452e4041808205740314041808200b40e085f902a20594531881c80830fb41fc805705fa015c2fc8041005a014453180a880a305cc15481ab00a1015e01680570c3a02a2031c02d0c3a1fec040881080af0fe402b83ed005a00fc0b9818c80af00fc0b8853901da0652020c04109d2015c2fc8a4680af00b402b81c080832f7c0204051805a00fc0b981c90226061a020c1c10082014202bc06100ca1eb2028c06500a1010602b869d0081015e0e8803f08be19d41f6802d02e6068c0d0813f031a05641ba85390196187c273850d1809011640584230fe901060d181dd1b1d00b60208115010a021c02b8045005a01c46a7846700c61fd40c187f080c7038c01688a100c6077424281cf011708340d44063807e05cc0b3802d00e2131407188a105a2077406881cf00c6058c31c83b3040a0dd202bc045022a015a042c045022a021c02b860d015d015e06480e3007e05cc0b38057039e04b40af83390cea1e0c165818107d60bf409f4057807e0214016807102ce18e402b83b2810f011408a80e302ba05cc0168071007e021c1d98085039e077445080a4808b0114016803f02e6059c0e480ac808b0454022808b007e05cc07780af9132201c04ac02f0fdd022e071803f02e6059c0e481bb064e063c04a837480af33c440c404581c600b401f817302ce0724154818f046a08b422d80df00ae0834104867501ce022c3ca83f50196031c095818a808300b40148071005b02c402080af005a011406480e8816302bc0168001008202c402280c9028d010605880af005a00fc1078173008a0724020801381be004a057c02d0252083c0db8173030a0694022817b0be62f7c094803f037204fc05783b28163020c01640af816e060202fc2c70f120b0c09b8ca702d90146060879e805b00b451e80490fe207740ae8d8e805b00b408a80510332038c01f817302ce017c0b18209028a0ce41ba806307660eb406180e1018e19d2031c17301c600fc0e7808480a300b408a819901c600fc0b9816700be063c10480df08b6043c27d805118e20fd2016c115005a1e7c03281c900c501965b780b080c706643fa80e30b9e10cc0e08065037500b651e8063056604540168995015d00b615982c117122dbc3d1825902e613d4016402f97aa00ba057c199007e05cc0b3805f031e08240574063947a018a057c33901be02f40bb83f5099e054c08b84e680c700fc0cc803711420b040f18b6f06e205cc0b380af0f1e073c03141838b9e052a056c4c5007e0154012813501f219cc3358339015a063c0df8182839f05cc01f81a302c617ac0a282fc831f058c0c78180839b2f9c01b418592ae17e40d141798bf20702009c1810026054409b4003830a000a077c1790005027e077800280db027c0014027804e01b2044c089000500ee013803a805300a4001402d805a000a032c06500050116022800280e301c4001409b8136000a04bc097000507260f98002803f009c00f41c3865e000a0e0c33b000506fe186800283770cd400140c5818a000a0dcc821000506de20e80028367009c36a41b1912e000a0d7c631000506b6205800283572f8c00140218042000a05cc027017105ce0b980028353188c00141a58c6a000a0d1c51f000500fe01f800283430fec001419d804e2ff20cdc581000506661db8002832b0ec40014193864a000a0c7c319000506361d08002831332d400140ad815a000a0c3ca7900050606650800282f715c4001416d965e000a0b5c83d0005059e4b6800282cb0bbc00141638b26000a0afc1ed000505660fa800282ab009c1c5415185da000a0a2c39b000504fe2c68002827b163c00141378b2a000a093c5970005046e2b5800282230e5400141098bae000a041c0030252044404140878006074425d805502be021c09e87930e5e042410685ae821f037c02884fb08b6043a08ac003007e05cc0bc8956804f15d4001c003170e009a089c539031a1cfc076c28d02b103360c881970a7a044a049c2ad165501060718041025a024a013c0ed006e009a033c16502c5)) (q (ReplayFast.packedGroup 6 0x1e2e1800a8003001c004800b000a000400880030b862534248800f017e144405d8b6b165a2d1c42884bd001a039415b81c707520b446a3801301a2189c264805d057628a409d4007800200440028511000e0d5c15988a1113e2dac5968b4709ca036c38086dd038e0402003c001000e03f400080090016004400280030b86353c16880db1b1e02ec069800f027212fc2888b6b165a2d1c0d9827f09ca00340e38701074e04042558b130a39000e00180610021000e00a80170016004400180050002170c2888b4716d62cb405f800d09ca1bd417f83a70e021d840998169021a14844138b3b12a6207c07880ff09920174520889e802f000c00a84b302b60004008800b0d0a18942e180bf05fe0a4c55981b50c9d0056008800309e6243400b40138022211c405844d056a3332008c009000601ea004c00100aa002c2e180090026004409a401380160004010801b002203e426288bd0312089c2478489162e1e5c1ab837d0302112c0af83a9077e1c540d3842b0a1a074a004c8a103ba004409a800b0002002416c82b30042004407c84c508ce22f40c4848f162e1e5c0c081a7090a260c57f82dd03060112004c0010006004c00080030016001400880f9098a0024233803d004a04d40a188270ce611740c4818106ea0ea40e2815f034e02443f8889f1142008c48e4013942202743f840118002002c2e18467002227fc5a38b6d16de13a40be814b0006119c00488270dae1ce400e4011802200040058b6f16da2d1c2e18467002a004c36b802f0e72006400ec00b086600ca00dc0010016006601587f4802b00042338007007603f404a401380e20002008c00908ce002c0018001000a10cc2e18b4716da2dbc37886d70dfa1c6c39c801f07520a6c44f80b900360752004c0030002002c010881e800b0474000c00300160024000800f021601ec03080050b8614445968b4716d613940728701001a00441d4894d002a12f4428883701a604e40e382d10b46040430f804900321e84486868b1b3500360058b2d09ca1c7c38b851101ca01f442880b901b60032008c00b16d62cb45a384e50e7a14444a684bd106e05541688a0b08d2197c34582da8003002c004800108ce01e2006cd89009d00060058467000a0044014800d01e600043d387af05b6002c1d48899121a177c2048cbd0ded00462338001001200ec16d40018002002600180090f460014008807b00c2000c3d180050012004403d80d9014d004600580030b86119c09a8011001a207c07988270752158c0cf800b0b8601a2004c0030f4600245c2807a8013000c3d180650016000c00e881f0866154c0e487a30b86001401380cf005a004c2868b2b0a7e01340c8819709da13d42fe86f10e3224a438682690c4e0524091864f001209bc5ce8035100d00b606780dd02ca002c00180890236017c09b816b06fa11640ba40138016000c00281570cd2004a013c0030f461fc40208016803b000c0e481110022042409380bd032500165f380048023000c062806b00210016001800500f609dc06c811f014d0016005800304ee009c014800d000a0004001800b0c4a170c34286b30a1a297c233801d05b20974097868f075218f42b185a7033e1594353827901690076001800b0fe200743fc812e804f000c13b80010006002c31280f5025e116434285c30d66146428680270fe21a04016800d000a12d421980f10c9e011c01f402d80060314035809a804f002c34282190c4a170c359851907e200c42fe86f10e3600e200ec003096e11643f882b316b500160018001103d000e01b8005004e00dc0e6800b005a0034001804b0206039c021801c8097002c2e180508007002c00181bd026200b4006824705520dcc18e80e700a6010c0254053913e03441054051837a03da021c0f3011900de01b8027039a023a01bc00b0b8600b401381cd006e18344c386a300a2010c0ae87a10016195c16781e30fde20cc112805280a300b40284053801600343d0881313c203cc0294039801602e40fe8038807b04d40be4027807a00140ae8037130e009a01ec03d006e015c08e800b0b8618346968b6d168e2dbc09086a30dea01d432b86e90e7a0b3c0ce81e30145015e0168037130e01460ae880a807b002c01685c306be00dc01e8433020a01943cf860d16da2d1c5b7812101f6024c38c404d801610cc2e18b2b019a14fa020c00b05661a2c45688a314d622645b68b4716de24a43a580d709be09fc0fe8a6f08ad00fe151800b04da09bc0a6403d80ca1e9a019c3a9003d00c60508098805b00dc030860d0d461aa40ae86570d1613a4168881101a20042014c111098604d404b848f01d6121a013c0650f4100460628111036212340ac83388017002c008802900ba06ba008c0330016009c016807b0062173c0d283a7007a01845b58b470a222cb44a680e509ca21040e586eb05a233ec236837d00221aa201ec02d00f6042c01e4027806601040058051005a05c4026807b025200fc10781a5004e0e9c00a8a0700c203c40e4805705f6046402d4057835a2f12028c033005a01ec005800f0f46083c0ca8b40809b04a401f810701550106016811f006601ec13b803d81b2018405340338106002a013c14f00b100462fc81c28017002c008805700e600b403d8173007e03f46a7803d004e0b3c168802301aa) (ReplayFast.packedGroup 1 0x6001c0008887053a0da4004816f053a1834002400181fa0002004c009001d00160028d790015))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479126 : (runProg 6 (evenMask 217) (s2479126,get4 s2479126 0) p2479126).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h3 h14 h26 h28 h30 h33 h44 h56 h58 h59 h60 h62 h64 h84 h92 h94 h122
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u126 := (R u62 Z3158 62)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u150 := (R Z3528 u207 207)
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
  have good : Claims4 f s2479126 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4044,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z938 u3 3) u20 20),(R u37 Z1907 37),(R u62 Z2758 62)⟩,⟨⟨(R u71 Z321 71),Z4153,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1163 71),Z2154,(R u121 Z3041 121)⟩,⟨(R Z515 u3 3),(R (R Z1470 u30 30) u157 157),Z2366,Z3425⟩,⟨(R u71 Z745 71),Z1726,(R (R Z2567 u58 58) u178 178),Z3906⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4068,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u84 Z1006 84),(R u37 (R u7 Z1974 7) 37),(R u56 Z2807 56)⟩,⟨(R u71 Z365 71),(R u56 Z1202 56),(R (R Z2196 u59 59) u171 171),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z548,Z1555,Z2406,Z3505⟩,⟨Z785,Z1760,(R (R Z2615 u59 59) u179 179),Z3944⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4103,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1054,Z2052,(R u56 Z2863 56)⟩,⟨(R u65 Z418 65),(R u57 Z1253 57),Z2258,Z3258⟩,⟨(R Z597 u92 92),Z1580,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3644⟩,⟨Z805,(R (R Z1842 u44 44) u164 164),Z2650,(R Z3967 u14 14)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z4122,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z1106,(R u121 Z2106 121),(R u121 Z2935 121)⟩,⟨Z470,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u101 Z2317 101),Z3325⟩,⟨(R u94 Z684 94),Z1614,(R u57 Z2497 57),Z3752⟩,⟨(R u26 Z873 26),(R u37 Z1879 37),(R u37 Z2708 37),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4052,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z947 84),(R u37 Z1913 37),(R u56 Z2766 56)⟩,⟨(R u71 Z332 71),(R u71 Z1171 71),(R Z2166 u122 122),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z523,(R u94 Z1479 94),(R Z2376 u126 126),Z3445⟩,⟨(R u71 Z751 71),(R Z1734 u33 33),Z2577,Z3916⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4072,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z1015 84),(R u101 (R u71 Z2000 71) 101),(R u56 Z2815 56)⟩,⟨(R u71 Z369 71),(R u84 Z1219 84),Z2214,(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1559,Z2418,Z3524⟩,⟨Z791,Z1773,(R (R Z2620 u59 59) u179 179),Z3949⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z4107,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,Z1064,(R Z2061 u120 120),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨(R u65 Z428 65),(R u121 Z1279 121),Z2267,Z3262⟩,⟨(R (R Z621 u5 5) u14 14),Z1586,Z2466,Z3663⟩,⟨(R u1 Z817 1),Z1848,(R u60 (R u56 Z2658 56) 60),(R Z3971 u14 14)⟩⟩,⟨⟨⟨Z289,Z4132,Z289,Z289⟩,Z1129,Z2124,(R u121 Z2939 121)⟩,⟨Z481,Z1379,Z2329,Z3352⟩,⟨Z705,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u121 Z2516 121),Z3773⟩,⟨(R Z887 u20 20),(R u101 Z1889 101),(R u37 Z2719 37),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4056,(R u65 Z31 65),(R u65 Z31 65)⟩,Z958,(R u101 Z1934 101),(R u62 Z2771 62)⟩,⟨(R u7 Z340 7),Z1177,Z2170,(R u57 Z3118 57)⟩,⟨Z531,(R u94 Z1534 94),Z2385,Z3472⟩,⟨Z765,Z1750,Z2590,Z3924⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4080,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R u84 Z1020 84) u92 92),(R u56 Z2025 56),Z2843⟩,⟨(R u1 Z389 1),Z1235,Z2220,Z3231⟩,⟨Z576,Z1566,Z2430,Z3609⟩,⟨Z797,Z1799,Z2642,Z3953⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4114,(R u84 Z181 84),(R u84 Z181 84)⟩,(R Z1074 u69 69),(R u57 Z2074 57),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨Z440,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2276,(R (R (R Z3312 u120 120) u124 124) u126 126)⟩,⟨Z631,Z1591,Z2482,Z3670⟩,⟨(R u1 Z830 1),Z1861,Z2676,(R Z3975 u14 14)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4139,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u7 Z1139 7),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2943 121)⟩,⟨Z493,(R Z1388 u92 92),Z2340,Z3384⟩,⟨(R u7 Z714 7),(R u94 Z1647 94),(R u121 Z2529 121),Z3824⟩,⟨(R u84 Z902 84),(R u101 Z1895 101),(R u101 Z2736 101),Z4035⟩⟩⟩,⟨⟨⟨⟨Z35,Z4060,Z35,Z35⟩,(R u84 Z999 84),Z1958,(R (R Z2801 u120 120) u126 126)⟩,⟨(R u7 Z344 7),(R u56 Z1191 56),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3144 121)⟩,⟨Z541,(R (R u94 (R Z1551 u90 90) 94) u126 126),Z2392,Z3495⟩,⟨Z777,Z1754,Z2594,Z3938⟩⟩,⟨⟨⟨Z87,Z4090,Z87,Z87⟩,(R Z1046 u5 5),(R u56 Z2031 56),(R Z2855 u120 120)⟩,⟨(R u1 Z398 1),(R u57 (R u26 Z1245 26) 57),Z2251,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z593 u92 92),Z1572,Z2437,Z3632⟩,⟨Z801,Z1818,Z2646,(R Z3961 u14 14)⟩⟩,⟨⟨⟨Z185,Z4118,Z185,Z185⟩,Z1089,(R u121 Z2093 121),(R u57 Z2926 57)⟩,⟨(R u26 Z456 26),Z1341,(R u37 Z2291 37),Z3319⟩,⟨Z644,Z1597,Z2487,Z3745⟩,⟨(R u65 Z849 65),Z1869,(R (R Z2694 u120 120) u124 124),Z4002⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4146,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1146 7),Z2147,(R u121 Z3037 121)⟩,⟨Z503,(R Z1392 u92 92),(R Z2351 u14 14),Z3412⟩,⟨(R u7 Z725 7),(R u101 (R u65 Z1703 65) 101),Z2560,Z3868⟩,⟨(R Z915 u90 90),(R u101 Z1901 101),Z2753,Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4045,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R (R Z940 u3 3) u20 20),(R u37 Z1908 37),(R u62 Z2762 62)⟩,⟨⟨(R u71 Z327 71),Z4157,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1165 71),Z2158,Z3105⟩,⟨(R Z519 u3 3),(R (R Z1471 u30 30) u157 157),Z2368,Z3427⟩,⟨(R u71 Z746 71),Z1727,Z2568,Z3908⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4069,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u84 Z1008 84),(R u101 (R u71 Z1988 71) 101),(R u56 Z2808 56)⟩,⟨(R u71 Z366 71),(R Z1203 u20 20),Z2201,(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z557,Z1556,Z2411,Z3506⟩,⟨Z787,Z1761,(R (R Z2616 u59 59) u179 179),Z3945⟩⟩,⟨⟨⟨Z141,Z4104,Z141,Z141⟩,Z1056,Z2055,(R u56 Z2869 56)⟩,⟨(R u65 Z422 65),(R u121 Z1274 121),Z2260,Z3259⟩,⟨(R Z598 u92 92),Z1583,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3645⟩,⟨Z808,(R (R Z1843 u44 44) u164 164),(R u60 (R u56 Z2652 56) 60),(R Z3968 u14 14)⟩⟩,⟨⟨⟨Z284,Z4123,Z284,Z284⟩,(R u94 Z1107 94),(R u121 Z2109 121),(R u121 Z2936 121)⟩,⟨Z473,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u101 Z2320 101),Z3327⟩,⟨(R u94 Z690 94),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u57 Z2499 57),Z3753⟩,⟨(R u26 Z881 26),(R u37 Z1880 37),(R u37 Z2710 37),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4053,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z948 84),(R u37 Z1914 37),(R u62 (R u56 Z2767 56) 62)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u71 Z1172 71),(R Z2167 u122 122),(R u62 (R u57 Z3112 57) 62)⟩,⟨Z525,Z1499,(R Z2379 u126 126),Z3446⟩,⟨Z754,(R Z1735 u33 33),Z2579,Z3919⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4073,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R u84 Z1017 84) u92 92),Z2011,Z2817⟩,⟨(R u71 Z370 71),(R u84 Z1220 84),Z2217,Z3211⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1560,Z2420,Z3525⟩,⟨Z794,(R (R Z1787 u3 3) u33 33),Z2627,Z3950⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z4108,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,Z1067,Z2064,(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨(R u65 Z430 65),(R u121 Z1280 121),(R Z2270 u124 124),Z3263⟩,⟨(R (R Z623 u5 5) u14 14),Z1588,Z2467,Z3665⟩,⟨(R u1 Z819 1),Z1852,(R u56 Z2659 56),(R Z3972 u14 14)⟩⟩,⟨⟨⟨Z290,Z4133,Z290,Z290⟩,(R u7 Z1132 7),Z2126,(R u121 Z2940 121)⟩,⟨Z484,Z1381,Z2330,Z3353⟩,⟨(R u7 Z707 7),(R u94 Z1634 94),(R u121 Z2519 121),Z3774⟩,⟨(R u84 Z891 84),(R u101 Z1890 101),(R u101 Z2729 101),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4057,(R u65 Z32 65),(R u65 Z32 65)⟩,Z961,(R u101 Z1936 101),(R u62 Z2773 62)⟩,⟨(R u7 Z341 7),Z1182,Z2181,(R u57 Z3124 57)⟩,⟨Z535,(R u94 Z1540 94),Z2386,Z3488⟩,⟨Z768,Z1751,(R Z2591 u122 122),Z3926⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4083,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R u84 Z1021 84) u92 92),(R u56 Z2028 56),Z2847⟩,⟨(R u1 Z392 1),(R u57 (R u26 Z1239 26) 57),Z2221,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z577,Z1568,Z2432,Z3610⟩,⟨Z798,Z1813,Z2643,Z3954⟩⟩,⟨⟨⟨Z182,Z4115,Z182,Z182⟩,(R Z1075 u69 69),(R u57 Z2076 57),(R u57 Z2923 57)⟩,⟨(R u26 Z443 26),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R u37 Z2278 37),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩,⟨Z632,Z1592,Z2483,Z3690⟩,⟨(R u65 Z840 65),Z1866,(R u84 Z2677 84),(R Z3979 u14 14)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4140,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1141 7),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2944 121)⟩,⟨Z496,(R Z1389 u92 92),(R u62 Z2341 62),Z3385⟩,⟨(R u7 Z720 7),(R Z1657 u92 92),(R u121 Z2532 121),Z3825⟩,⟨(R u84 Z903 84),(R u101 Z1896 101),(R u101 Z2740 101),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4064,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u84 Z1000 84),(R u37 (R u7 Z1962 7) 37),(R (R Z2803 u120 120) u126 126)⟩,⟨(R u71 Z361 71),Z1196,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3149 121)⟩,⟨Z545,(R (R u94 (R Z1552 u90 90) 94) u126 126),Z2394,Z3496⟩,⟨Z778,Z1755,Z2600,(R Z3939 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4092,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1049 u5 5),Z2033,(R Z2856 u120 120)⟩,⟨(R u1 Z401 1),(R u57 Z1248 57),Z2253,Z3239⟩,⟨Z594,Z1574,Z2439,Z3633⟩,⟨Z802,Z1819,Z2647,(R Z3963 u14 14)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4119,(R u84 Z186 84),(R u84 Z186 84)⟩,(R (R Z1098 u30 30) u150 150),(R u121 Z2096 121),(R u57 Z2927 57)⟩,⟨(R u26 Z460 26),Z1353,(R u101 Z2304 101),Z3321⟩,⟨(R Z647 u69 69),Z1598,Z2488,Z3746⟩,⟨Z859,Z1870,Z2700,Z4004⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4147,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u7 Z1148 7),Z2148,(R u121 Z3038 121)⟩,⟨Z509,Z1393,Z2356,Z3415⟩,⟨(R u71 Z736 71),(R u101 (R u65 Z1704 65) 101),(R (R Z2562 u58 58) u178 178),Z3896⟩,⟨Z917,(R u101 (R Z1904 u69 69) 101),(R u56 Z2754 56),Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4049,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u84 Z944 84),(R u37 Z1910 37),(R u62 (R u56 Z2764 56) 62)⟩,⟨⟨(R u71 Z328 71),Z4161,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1167 71),Z2161,(R u62 (R u57 Z3106 57) 62)⟩,⟨Z520,(R (R Z1472 u30 30) u157 157),Z2370,Z3430⟩,⟨(R u71 Z748 71),Z1728,Z2570,Z3910⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4070,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z1009 84),(R u101 (R u71 Z1997 71) 101),(R u56 Z2811 56)⟩,⟨(R u71 Z367 71),(R u84 Z1209 84),Z2203,(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1557,Z2414,Z3517⟩,⟨Z788,Z1763,(R (R Z2618 u59 59) u179 179),Z3947⟩⟩,⟨⟨⟨Z156,Z4105,Z156,Z156⟩,Z1060,(R Z2058 u120 120),(R u56 Z2872 56)⟩,⟨(R u65 Z424 65),(R u121 Z1276 121),Z2262,Z3260⟩,⟨Z599,Z1584,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3651⟩,⟨Z811,(R (R Z1844 u44 44) u164 164),(R u56 Z2653 56),(R Z3969 u14 14)⟩⟩,⟨⟨⟨Z285,Z4130,Z285,Z285⟩,(R u94 Z1119 94),Z2112,(R u121 Z2937 121)⟩,⟨Z477,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u101 Z2322 101),Z3328⟩,⟨(R u94 Z694 94),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u57 Z2503 57),Z3754⟩,⟨(R u26 Z882 26),(R u37 Z1885 37),(R u37 Z2712 37),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4054,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z950 84),(R u101 Z1932 101),(R u62 (R u56 Z2768 56) 62)⟩,⟨Z334,(R u71 Z1174 71),(R Z2168 u122 122),(R u57 Z3116 57)⟩,⟨Z526,(R u94 Z1528 94),Z2382,Z3449⟩,⟨Z758,(R Z1737 u33 33),(R Z2588 u122 122),Z3920⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4074,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R u84 Z1018 84) u92 92),Z2022,Z2824⟩,⟨Z386,(R u84 Z1225 84),Z2218,Z3226⟩,⟨Z573,Z1562,Z2424,Z3545⟩,⟨Z795,(R (R Z1788 u3 3) u33 33),Z2639,Z3951⟩⟩,⟨⟨⟨Z178,Z4109,Z178,Z178⟩,(R Z1072 u69 69),(R u57 Z2067 57),(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨(R u65 Z431 65),(R u26 Z1296 26),(R Z2272 u124 124),Z3300⟩,⟨Z626,Z1589,Z2475,Z3666⟩,⟨(R u1 Z821 1),Z1856,(R u60 Z2661 60),(R Z3973 u14 14)⟩⟩,⟨⟨⟨Z291,Z4134,Z291,Z291⟩,(R u7 Z1135 7),Z2135,(R u121 Z2941 121)⟩,⟨(R Z487 u90 90),Z1384,(R u62 Z2332 62),Z3372⟩,⟨(R u7 Z710 7),(R u94 Z1636 94),(R u121 Z2523 121),Z3820⟩,⟨(R u84 Z894 84),(R u101 Z1891 101),(R u101 Z2732 101),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4058,(R u65 Z33 65),(R u65 Z33 65)⟩,Z969,(R u101 Z1937 101),Z2786⟩,⟨(R u7 Z342 7),Z1184,Z2185,(R u121 Z3142 121)⟩,⟨Z538,(R (R u94 (R Z1548 u90 90) 94) u126 126),Z2388,Z3489⟩,⟨Z775,Z1752,(R Z2592 u122 122),Z3928⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4086,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R u84 Z1022 84) u92 92),Z2029,Z2850⟩,⟨(R u1 Z395 1),(R u57 (R u26 Z1242 26) 57),Z2222,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z579,Z1569,Z2434,Z3612⟩,⟨Z799,Z1814,Z2644,Z3955⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4116,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1076,(R u57 Z2080 57),(R u57 Z2924 57)⟩,⟨(R u26 Z450 26),(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),(R u37 Z2281 37),Z3317⟩,⟨Z635,Z1594,Z2484,Z3701⟩,⟨(R u65 Z843 65),Z1867,(R u84 Z2683 84),Z4000⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4141,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1143 7),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R u121 Z2945 121) u122 122)⟩,⟨Z499,(R Z1390 u92 92),(R u62 Z2343 62),Z3386⟩,⟨(R u7 Z722 7),(R u101 (R u65 Z1692 65) 101),Z2541,Z3854⟩,⟨(R u84 Z906 84),(R u101 Z1898 101),(R u101 Z2742 101),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4066,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z1002 84),(R u37 (R u7 Z1971 7) 37),(R (R Z2805 u120 120) u126 126)⟩,⟨(R u71 Z363 71),(R u56 Z1197 56),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3150 121)⟩,⟨Z546,Z1553,Z2401,Z3500⟩,⟨(R Z779 u14 14),Z1757,Z2606,Z3941⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4094,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1050,Z2048,(R u56 Z2860 56)⟩,⟨(R Z410 u137 137),(R u57 Z1250 57),Z2254,Z3245⟩,⟨(R Z595 u92 92),Z1577,Z2450,Z3635⟩,⟨Z803,Z1828,(R u56 Z2648 56),(R Z3964 u14 14)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4120,(R u84 Z187 84),(R u84 Z187 84)⟩,(R (R Z1100 u30 30) u150 150),(R u121 Z2100 121),(R u57 Z2928 57)⟩,⟨(R Z462 u14 14),Z1358,(R u101 Z2313 101),Z3322⟩,⟨(R Z649 u69 69),Z1603,(R u57 Z2490 57),Z3747⟩,⟨Z864,(R u37 Z1873 37),(R u37 Z2703 37),Z4005⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4148,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1149 7),Z2150,(R u121 Z3039 121)⟩,⟨Z512,(R (R Z1468 u30 30) u157 157),Z2359,Z3420⟩,⟨(R u71 Z739 71),Z1712,(R (R Z2563 u58 58) u178 178),(R Z3898 u14 14)⟩,⟨Z932,Z1905,(R u62 (R u56 Z2755 56) 62),Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4050,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z945 84),(R u37 Z1911 37),(R u56 Z2765 56)⟩,⟨(R u71 Z330 71),(R u71 Z1169 71),(R Z2164 u122 122),(R u62 (R u57 Z3110 57) 62)⟩,⟨Z522,(R u94 Z1474 94),Z2373,Z3443⟩,⟨(R u71 Z749 71),Z1729,Z2573,Z3914⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4071,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z1012 84),(R u101 (R u71 Z1999 71) 101),(R u56 Z2813 56)⟩,⟨(R u71 Z368 71),(R u84 Z1213 84),Z2207,(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1558,Z2415,Z3519⟩,⟨Z790,Z1765,(R (R Z2619 u59 59) u179 179),Z3948⟩⟩,⟨⟨⟨Z159,Z4106,Z159,Z159⟩,Z1062,(R Z2060 u120 120),(R u56 Z2875 56)⟩,⟨(R u65 Z427 65),(R u121 Z1277 121),Z2264,Z3261⟩,⟨Z618,Z1585,Z2464,Z3661⟩,⟨(R u1 Z814 1),Z1845,(R u60 Z2655 60),(R Z3970 u14 14)⟩⟩,⟨⟨⟨Z287,Z4131,Z287,Z287⟩,Z1125,Z2117,(R u121 Z2938 121)⟩,⟨Z479,Z1378,Z2325,Z3351⟩,⟨Z700,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2511 u33 33),Z3756⟩,⟨(R u26 Z884 26),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u37 Z2716 37),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4055,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z952 84),(R u101 Z1933 101),(R u62 Z2770 62)⟩,⟨(R u7 Z339 7),(R u71 Z1175 71),(R Z2169 u122 122),(R u57 Z3117 57)⟩,⟨Z529,(R u94 Z1529 94),Z2383,Z3469⟩,⟨Z764,Z1749,(R Z2589 u122 122),Z3922⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4078,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z1019 84),(R u56 Z2023 56),Z2832⟩,⟨Z387,(R Z1232 u120 120),Z2219,Z3227⟩,⟨Z574,Z1563,Z2427,Z3608⟩,⟨Z796,(R (R Z1791 u3 3) u33 33),Z2641,Z3952⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4113,(R u84 Z179 84),(R u84 Z179 84)⟩,(R Z1073 u69 69),(R u57 Z2070 57),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨Z436,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R Z2274 u124 124),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩,⟨Z628,Z1590,Z2478,Z3668⟩,⟨(R u1 Z823 1),Z1858,(R u60 (R u56 Z2664 56) 60),(R Z3974 u14 14)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4135,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u7 Z1137 7),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2942 121)⟩,⟨(R Z491 u90 90),Z1387,(R u62 Z2335 62),Z3382⟩,⟨(R u7 Z713 7),Z1641,(R u121 Z2525 121),Z3823⟩,⟨Z897,(R u101 Z1892 101),(R u101 Z2734 101),Z4034⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4059,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z997 84),(R u101 Z1939 101),Z2798⟩,⟨(R u7 Z343 7),(R u56 Z1186 56),Z2188,(R u121 Z3143 121)⟩,⟨Z540,(R (R u94 (R Z1549 u90 90) 94) u126 126),Z2389,Z3491⟩,⟨Z776,Z1753,(R Z2593 u122 122),Z3930⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4088,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1028,(R u56 Z2030 56),(R Z2853 u120 120)⟩,⟨(R u1 Z396 1),(R u57 (R u26 Z1244 26) 57),Z2250,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z581,Z1571,Z2435,Z3613⟩,⟨Z800,Z1817,Z2645,Z3959⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4117,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1083,(R Z2086 u33 33),(R u57 Z2925 57)⟩,⟨(R u26 Z454 26),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R u37 Z2285 37),Z3318⟩,⟨Z637,Z1595,Z2485,Z3703⟩,⟨(R u65 Z845 65),Z1868,(R u84 Z2689 84),Z4001⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4142,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1145 7),Z2145,(R u121 Z3036 121)⟩,⟨Z500,(R Z1391 u92 92),(R u62 Z2346 62),Z3390⟩,⟨(R u7 Z723 7),(R u101 (R u65 Z1698 65) 101),Z2548,Z3866⟩,⟨Z909,(R u101 Z1899 101),Z2748,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4067,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z1003 84),(R u37 (R u7 Z1973 7) 37),Z2806⟩,⟨(R u71 Z364 71),(R u56 Z1198 56),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u62 Z3166 62)⟩,⟨Z547,Z1554,Z2404,Z3501⟩,⟨(R Z780 u14 14),Z1758,Z2613,Z3943⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4102,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1051,Z2050,(R u56 Z2862 56)⟩,⟨(R u65 Z415 65),(R u57 Z1251 57),Z2256,Z3247⟩,⟨(R Z596 u92 92),Z1579,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3641⟩,⟨Z804,(R (R Z1839 u44 44) u164 164),(R u60 Z2649 60),(R Z3965 u14 14)⟩⟩,⟨⟨⟨Z189,Z4121,Z189,Z189⟩,(R (R Z1102 u30 30) u150 150),(R u121 Z2102 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z467,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u101 Z2316 101),Z3324⟩,⟨(R Z651 u69 69),Z1606,(R u57 Z2493 57),Z3749⟩,⟨(R u26 Z869 26),(R u37 Z1875 37),(R u37 Z2706 37),Z4006⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4152,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1158 71),Z2152,(R u121 Z3040 121)⟩,⟨(R Z514 u3 3),(R (R Z1469 u30 30) u157 157),Z2362,Z3424⟩,⟨(R u71 Z742 71),Z1724,(R (R Z2565 u58 58) u178 178),Z3902⟩,⟨Z935,(R u37 Z1906 37),(R u56 Z2757 56),Z4043⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479126 ok2479126)
