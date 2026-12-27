import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2368561 : Store4 := (node (node (node (node (node (lf 286739) (lf 35737416622125) (lf 8389501035) (lf 17047347326)) (node (lf 2214731785) (lf 1581121) (lf 2072701) (lf 2214731785)) (node (lf 981871590655615122) (lf 1712209) (lf 3342667) (lf 981871590655615122)) (node (lf 3020201989) (lf 139103322218701) (lf 15033761888) (lf 3020201989))) (node (node (lf 9463472261) (lf 417811) (lf 1957999) (lf 9463472261)) (node (lf 14161240211) (lf 125907571875973) (lf 572024230268092478) (lf 14161240211)) (node (lf 2214846487) (lf 6174687300) (lf 12214919222) (lf 2214846487)) (node (lf 127005875298467) (lf 105785658223678075989245982) (lf 139649520484396) (lf 127005875298467))) (node (node (lf 84122371432581) (lf 531458844581576726) (lf 549504032302579762) (lf 84122371432581)) (node (lf 47832447000599) (lf 1695949) (lf 3252619) (lf 47832447000599)) (node (lf 53330676293663) (lf 9076798002144061571222) (lf 105563317338136) (lf 53330676293663)) (node (lf 15772000427) (lf 53332488618016) (lf 117660629778496) (lf 15772000427))) (node (node (lf 112710479093893) (lf 105565532782744) (lf 974903) (lf 112710479093893)) (node (lf 13745371906056) (lf 15906513101) (lf 3178789) (lf 13745371906056)) (node (lf 106113677893777) (lf 14698569883) (lf 13423050780) (lf 106113677893777)) (node (lf 1062946280693907620) (lf 9003074083391570215076) (lf 14362935382) (lf 1062946280693907620)))) (node (node (node (lf 1335429) (lf 3288702993) (lf 7315497005) (lf 138552827412566)) (node (lf 11879456909) (lf 35738289045536) (lf 8389607516) (lf 11879456909)) (node (lf 121506840682651) (lf 114912724066449) (lf 3277151) (lf 121506840682651)) (node (lf 125905692565667) (lf 1135030266232520908) (lf 17047027838) (lf 125905692565667))) (node (node (lf 10000375941) (lf 12282388643) (lf 140203773485287) (lf 10000375941)) (node (lf 1677893651) (lf 127008023060679) (lf 17114833121) (lf 1677893651)) (node (lf 6375596059) (lf 6174572564) (lf 1105999) (lf 6375596059)) (node (lf 8486322024707295297670) (lf 140202699612375) (lf 12214460470) (lf 8486322024707295297670))) (node (node (lf 110511187370117) (lf 1107986675685277862) (lf 2007219) (lf 110511187370117)) (node (lf 10256777031044749778962) (lf 1794255) (lf 3350935) (lf 10256777031044749778962)) (node (lf 53330676293657) (lf 123709622509769) (lf 13892780056) (lf 53330676293657)) (node (lf 1417261) (lf 15101305049) (lf 138551351017536) (lf 1417261))) (node (node (lf 647199) (lf 1458330) (lf 17114783975) (lf 647199)) (node (lf 6789122479188201341064) (lf 15906611405) (lf 3178821) (lf 6789122479188201341064)) (node (lf 123708011454617) (lf 8389369947) (lf 15302098972) (lf 123708011454617)) (node (lf 1433647) (lf 1071983720075411622) (lf 16913072252) (lf 1433647)))) (node (node (node (lf 1335443) (lf 106114751783081) (lf 139104127639725) (lf 138553498501216)) (node (lf 14027202705) (lf 1614019) (lf 16980484317) (lf 14027202705)) (node (lf 121506572181645) (lf 712787) (lf 3252619) (lf 121506572181645)) (node (lf 125905692565637) (lf 1826911) (lf 13423181868) (lf 125905692565637))) (node (node (lf 13221666949) (lf 409636) (lf 1144045712696787118) (lf 13221666949)) (node (lf 204821) (lf 936859236700815496) (lf 17047716064) (lf 204821)) (node (lf 3468267126628559306774) (lf 122610110882003) (lf 1867911) (lf 3468267126628559306774)) (node (lf 828759099802173604) (lf 8265145767599913156766) (lf 15302311990) (lf 828759099802173604))) (node (node (lf 110512261177481) (lf 1107986125593821334) (lf 1859795) (lf 110512261177481)) (node (lf 100615985504407) (lf 1925339) (lf 3211535) (lf 100615985504407)) (node (lf 87046201075363972919820304) (lf 123159866687688) (lf 15436283928) (lf 87046201075363972919820304)) (node (lf 97318390292645) (lf 15504023779) (lf 14362894422) (lf 97318390292645))) (node (node (lf 1433745) (lf 35738356211759) (lf 16577781943) (lf 1433745)) (node (lf 7969822190145161560200) (lf 663631) (lf 3211591) (lf 7969822190145161560200)) (node (lf 6644080675) (lf 6510321693) (lf 11544100908) (lf 6644080675)) (node (lf 11879702699) (lf 1925227) (lf 15034081376) (lf 11879702699)))) (node (node (node (lf 1089541) (lf 106114751733905) (lf 139104127393965) (lf 17047519358)) (node (lf 10403094675) (lf 1613893) (lf 69826438225983) (lf 10403094675)) (node (lf 990879889489084556) (lf 14430134419) (lf 10201653272) (lf 990879889489084556)) (node (lf 127004935774371) (lf 69825498701855) (lf 123156845821996) (lf 127004935774371))) (node (node (lf 1237127) (lf 1499191) (lf 974899) (lf 1237127)) (node (lf 86321931657363) (lf 647245) (lf 3162371) (lf 86321931657363)) (node (lf 999887088878043286) (lf 122609976631447) (lf 85772107743256) (lf 999887088878043286)) (node (lf 828759099802157192) (lf 53332689952801) (lf 13087801408) (lf 828759099802157192))) (node (node (lf 95117487743109) (lf 106115288604825) (lf 16980549861) (lf 95117487743109)) (node (lf 7896026205551422750854) (lf 7315497029) (lf 3227927) (lf 7896026205551422750854)) (node (lf 106113677910169) (lf 14967087323) (lf 94568469331996) (lf 106113677910169)) (node (lf 130303739125925) (lf 1099008066820260036) (lf 16913031292) (lf 130303739125925))) (node (node (lf 1695903) (lf 69823350956063) (lf 8389615707) (lf 1695903)) (node (lf 120407060603027) (lf 1712335) (lf 3195211) (lf 120407060603027)) (node (lf 11476983971) (lf 105181121531399715726917660) (lf 1638568) (lf 11476983971)) (node (lf 16040452267) (lf 15906726059) (lf 1884367) (lf 16040452267))))) (node (node (node (node (lf 141839281831940) (lf 4362477615) (lf 68726792478765) (lf 123159664394326)) (node (lf 3288604689) (lf 35738356162593) (lf 68727732019293) (lf 3288604689)) (node (lf 1286173) (lf 6510223437) (lf 3178845) (lf 1286173)) (node (lf 1315075282931302404) (lf 123709890863261) (lf 1867944) (lf 1315075282931302404))) (node (node (lf 10000343173) (lf 3691405347) (lf 8523735147) (lf 10000343173)) (node (lf 7748434236364146507923) (lf 918844288368394372) (lf 572022031244836926) (lf 7748434236364146507923)) (node (lf 4228128799) (lf 6174687252) (lf 12886007872) (lf 4228128799)) (node (lf 127005875364007) (lf 140202833862875) (lf 105565330604086) (lf 127005875364007))) (node (node (lf 92918464454789) (lf 531454995955236886) (lf 2023669) (lf 92918464454789)) (node (lf 47832446984211) (lf 1679555) (lf 3260675) (lf 47832446984211)) (node (lf 35736342732825) (lf 9076770979996205891734) (lf 13087473688) (lf 35736342732825)) (node (lf 15772016811) (lf 15101321437) (lf 123158187999296) (lf 15772016811))) (node (node (lf 112711552966797) (lf 12013887643) (lf 8523800663) (lf 112711552966797)) (node (lf 101715094462613) (lf 14832738501) (lf 3227941) (lf 101715094462613)) (node (lf 123705863938193) (lf 999920078253867162) (lf 13892812828) (lf 123705863938193)) (node (lf 1062946280693907596) (lf 1099008066820014244) (lf 15034024032) (lf 1062946280693907596)))) (node (node (node (lf 1597573) (lf 4362477585) (lf 68726792233005) (lf 139652339056726)) (node (lf 10805715081) (lf 4362469408) (lf 68727664902236) (lf 10805715081)) (node (lf 121506572230805) (lf 123709085524113) (lf 3318163) (lf 121506572230805)) (node (lf 95119098552453) (lf 1135030266232520860) (lf 100067101294636) (lf 95119098552453))) (node (node (lf 11074117765) (lf 12282388627) (lf 131407411994799) (lf 11074117765)) (node (lf 172051) (lf 8486466157489704943750) (lf 17114833089) (lf 172051)) (node (lf 4228112407) (lf 531476438915366982) (lf 1695879) (lf 4228112407)) (node (lf 97318121824393) (lf 122610245099679) (lf 13893025846) (lf 97318121824393))) (node (node (lf 110512261111941) (lf 1107986675685277846) (lf 2023651) (lf 110512261111941)) (node (lf 87421443301523) (lf 1925327) (lf 3178765) (lf 87421443301523)) (node (lf 53330676293649) (lf 123709622509721) (lf 117657945423896) (lf 53330676293649)) (node (lf 216197523944275980) (lf 15101305041) (lf 139650862661696) (lf 216197523944275980))) (node (node (lf 647215) (lf 1392794) (lf 17114783959) (lf 647215)) (node (lf 7969714099905612644488) (lf 14832738445) (lf 3195205) (lf 7969714099905612644488)) (node (lf 1335331) (lf 68725718605853) (lf 15436316700) (lf 1335331)) (node (lf 3288719399) (lf 1108012517094375590) (lf 14362001487) (lf 3288719399)))) (node (node (node (lf 1597587) (lf 106114751766697) (lf 139104127590605) (lf 139653010145376)) (node (lf 7674638256168252833928) (lf 1630403) (lf 139104597410012) (lf 7674638256168252833928)) (node (lf 720662262378037388) (lf 745555) (lf 3187075) (lf 720662262378037388)) (node (lf 1026913085091496068) (lf 53332690034775) (lf 11543371820) (lf 1026913085091496068))) (node (node (lf 13221798021) (lf 409620) (lf 60480387940400) (lf 13221798021)) (node (lf 1946329093) (lf 972888033719779464) (lf 17047716032) (lf 1946329093)) (node (lf 10671579287) (lf 122610110881991) (lf 1884295) (lf 10671579287)) (node (lf 792726454291169416) (lf 9371954918371161129118) (lf 15436529718) (lf 792726454291169416))) (node (node (lf 110512261243017) (lf 106115288719529) (lf 1859763) (lf 110512261243017)) (node (lf 118208171548823) (lf 1053962173398220994) (lf 3244303) (lf 118208171548823)) (node (lf 88521357631641) (lf 123159866572952) (lf 138548666662936) (lf 88521357631641)) (node (lf 97318390292621) (lf 15772459235) (lf 15033983072) (lf 97318390292621))) (node (node (lf 1695889) (lf 35738356211743) (lf 16577650871) (lf 1695889)) (node (lf 10671595675) (lf 647239) (lf 3227975) (lf 10671595675)) (node (lf 6644097059) (lf 8389369933) (lf 12215189558) (lf 6644097059)) (node (lf 11879702695) (lf 7449960547) (lf 1867855) (lf 11879702695)))) (node (node (node (lf 2483200005) (lf 1466419) (lf 1135037413930598604) (lf 16913318012)) (node (lf 12013707411) (lf 178125984538628) (lf 572024230805094494) (lf 12013707411)) (node (lf 990878240020267148) (lf 14698569875) (lf 10470088732) (lf 990878240020267148)) (node (lf 100617059377319) (lf 69825364418591) (lf 15302230060) (lf 100617059377319))) (node (node (lf 1368199) (lf 34638307680279) (lf 1007699) (lf 1368199)) (node (lf 86321931657349) (lf 745551) (lf 3187075) (lf 86321931657349)) (node (lf 1318945) (lf 122609976533143) (lf 11275534360) (lf 1318945)) (node (lf 1400875) (lf 53332622934096) (lf 13423345728) (lf 1400875))) (node (node (lf 95118293082253) (lf 105565532897448) (lf 2023543) (lf 95118293082253)) (node (lf 1253401) (lf 7315496973) (lf 3277079) (lf 1253401)) (node (lf 88521223381137) (lf 14832853203) (lf 100066027552796) (lf 88521223381137)) (node (lf 130303739125901) (lf 1099008066820260004) (lf 17047249022) (lf 130303739125901))) (node (node (lf 1695919) (lf 69823216672815) (lf 8523833451) (lf 1695919)) (node (lf 14698127515) (lf 1695943) (lf 3244363) (lf 14698127515)) (node (lf 8338730055520019054755) (lf 139103322218715) (lf 1376335) (lf 8338730055520019054755)) (node (lf 16040452263) (lf 16040943787) (lf 16912449615) (lf 16040452263))))) (node (node (node (node (lf 1106053) (lf 35737416605713) (lf 8389501005) (lf 15302574166)) (node (lf 5436088337) (lf 4362584112) (lf 68727664902236) (lf 5436088337)) (node (lf 88521223397525) (lf 6510223377) (lf 3277149) (lf 88521223397525)) (node (lf 95119098552483) (lf 139103322218653) (lf 1884328) (lf 95119098552483))) (node (node (lf 11074084997) (lf 3691405331) (lf 8523735087) (lf 11074084997)) (node (lf 1220629) (lf 1630279) (lf 17114718431) (lf 1220629)) (node (lf 6375612447) (lf 5503483924) (lf 1597575) (lf 6375612447)) (node (lf 6715398561535624495238) (lf 140202833862871) (lf 13087719478) (lf 6715398561535624495238))) (node (node (lf 110510650499205) (lf 531458844581478422) (lf 2007267) (lf 110510650499205)) (node (lf 47832447049751) (lf 1794253) (lf 3285391) (lf 47832447049751)) (node (lf 35736342732817) (lf 9076798002144061472918) (lf 13423018008) (lf 35736342732817)) (node (lf 15771984035) (lf 15101321433) (lf 15302393920) (lf 15771984035))) (node (node (lf 918828891648401540) (lf 11946770586) (lf 8523800631) (lf 918828891648401540)) (node (lf 101715094446217) (lf 15906480325) (lf 3277119) (lf 101715094446217)) (node (lf 123708011454621) (lf 1810525) (lf 117658213859356) (lf 123708011454621)) (node (lf 1062944631225090188) (lf 1108016365720846534) (lf 1867976) (lf 1062944631225090188)))) (node (node (node (lf 1204359) (lf 97318524526761) (lf 139104127639781) (lf 15302656096)) (node (lf 11879456905) (lf 12953526449) (lf 8389492828) (lf 11879456905)) (node (lf 121506572230797) (lf 1008921229322190992) (lf 3285391) (lf 121506572230797)) (node (lf 125905692598437) (lf 1135028616763637916) (lf 105564659515436) (lf 125905692598437))) (node (node (lf 13221601413) (lf 1466531) (lf 140203773485231) (lf 13221601413)) (node (lf 1946361877) (lf 972891882211819716) (lf 17114603713) (lf 1946361877)) (node (lf 6375596055) (lf 531476438915366934) (lf 14362402902) (lf 6375596055)) (node (lf 101716168335497) (lf 140202699579551) (lf 117659958689846) (lf 101716168335497))) (node (node (lf 92919001391241) (lf 9076626847213796245654) (lf 2023635) (lf 92919001391241)) (node (lf 100615582834835) (lf 1794243) (lf 3244301) (lf 100615582834835)) (node (lf 87045020344130017658339344) (lf 119311441666201) (lf 123155503644696) (lf 87045020344130017658339344)) (node (lf 486415151055323172) (lf 15101272225) (lf 1638595) (lf 486415151055323172))) (node (node (lf 1216014783430770704) (lf 11946770586) (lf 17114783927) (lf 1216014783430770704)) (node (lf 7969822190145161576596) (lf 8707854109071898083468) (lf 3227973) (lf 7969822190145161576596)) (node (lf 2617548835) (lf 6510321741) (lf 138548935098396) (lf 2617548835)) (node (lf 4228243499) (lf 1108016365720617126) (lf 14362992726) (lf 4228243499)))) (node (node (node (lf 1597603) (lf 97318390276241) (lf 139104127590573) (lf 1884388)) (node (lf 1543675923) (lf 1728707) (lf 2089087) (lf 1543675923)) (node (lf 8117288054694580748428) (lf 679955) (lf 3219847) (lf 8117288054694580748428)) (node (lf 1368103) (lf 69825498701915) (lf 13892943916) (lf 1368103))) (node (node (lf 7231862348606289805445) (lf 3355738132) (lf 1007735) (lf 7231862348606289805445)) (node (lf 237589) (lf 972891882211819656) (lf 17047486656) (lf 237589)) (node (lf 14966579355) (lf 122610110881943) (lf 16912539772) (lf 14966579355)) (node (lf 828755251310133384) (lf 1843297) (lf 138550679928886) (lf 828755251310133384))) (node (node (lf 9887797112474236461060) (lf 106115288719513) (lf 1728691) (lf 9887797112474236461060)) (node (lf 118209782161559) (lf 5436448837) (lf 3260687) (lf 118209782161559)) (node (lf 106113677910173) (lf 1794139) (lf 139648178307096) (lf 106113677910173)) (node (lf 130304007577771) (lf 15772475619) (lf 1867971) (lf 130304007577771))) (node (node (lf 1302663) (lf 69823350956087) (lf 8523849851) (lf 1302663)) (node (lf 120407194837147) (lf 778319) (lf 3342663) (lf 120407194837147)) (node (lf 11208532131) (lf 8389369885) (lf 12886278208) (lf 11208532131)) (node (lf 16040468655) (lf 16040960235) (lf 1867983) (lf 16040468655)))) (node (node (node (lf 4630683653) (lf 450611) (lf 1135037413930598572) (lf 17047535742)) (node (lf 10403111059) (lf 125907840344261) (lf 572024230805094462) (lf 10403111059)) (node (lf 990879889489035404) (lf 981902380672499858) (lf 1376391) (lf 990879889489035404)) (node (lf 127005338443943) (lf 105784551419033653416149022) (lf 15436447788) (lf 127005338443943))) (node (node (lf 1630343) (lf 279253416822489110) (lf 1007667) (lf 1630343)) (node (lf 83572884127876) (lf 876623) (lf 3195139) (lf 83572884127876)) (node (lf 35736342749213) (lf 9076798002144061571270) (lf 94568200896536) (lf 35736342749213)) (node (lf 11745468587) (lf 53332622934048) (lf 12885549120) (lf 11745468587))) (node (node (lf 112710479126669) (lf 105565532897432) (lf 1040503) (lf 112710479126669)) (node (lf 144128933447761928) (lf 14027432133) (lf 3326231) (lf 144128933447761928)) (node (lf 106113677893785) (lf 14832853147) (lf 105563585773596) (lf 106113677893785)) (node (lf 130304007577741) (lf 1062975421309026468) (lf 1638479) (lf 130304007577741))) (node (node (lf 927837191354318982) (lf 69823216672799) (lf 8523833435) (lf 927837191354318982)) (node (lf 14698143899) (lf 1827023) (lf 3260747) (lf 14698143899)) (node (lf 1351717) (lf 123709890977949) (lf 1695912) (lf 1351717)) (node (lf 1071953480082866342) (lf 1071986469458690218) (lf 16913129596) (lf 1071953480082866342))))) (node (node (node (node (lf 1204357) (lf 4362477613) (lf 8389500973) (lf 15436791894)) (node (lf 5436219409) (lf 4362584096) (lf 8389607532) (lf 5436219409)) (node (lf 88521223397517) (lf 123709085556937) (lf 3211615) (lf 88521223397517)) (node (lf 125905424130211) (lf 139103053652125) (lf 16912810108) (lf 125905424130211))) (node (node (lf 13221568645) (lf 1499315) (lf 13503584176538449985582) (lf 13221568645)) (node (lf 1677893651) (lf 21878128711) (lf 140204243271902) (lf 1677893651)) (node (lf 2080595991) (lf 50583038361620) (lf 1638535) (lf 2080595991)) (node (lf 8486285992611741450374) (lf 140202833862815) (lf 13423263798) (lf 8486285992611741450374))) (node (node (lf 92919001325701) (lf 828762948696850582) (lf 2007251) (lf 92919001325701)) (node (lf 10256632915856673923090) (lf 1925325) (lf 3326211) (lf 10256632915856673923090)) (node (lf 35736342700049) (lf 9076798001593970114710) (lf 10201194520) (lf 35736342700049)) (node (lf 1053937981860438178) (lf 15101321425) (lf 15436611648) (lf 1053937981860438178))) (node (node (lf 647185) (lf 1458346) (lf 7986667575) (lf 647185)) (node (lf 119309428007061) (lf 13758931085) (lf 3350935) (lf 119309428007061)) (node (lf 106113677861009) (lf 6510321755) (lf 123155772080156) (lf 106113677861009)) (node (lf 1062946280693858444) (lf 1108016365720846502) (lf 1884360) (lf 1062946280693858444)))) (node (node (node (lf 1335431) (lf 106114751783085) (lf 130307900350637) (lf 15436873824)) (node (lf 11879587985) (lf 106115221553312) (lf 16980549853) (lf 11879587985)) (node (lf 121506840682645) (lf 1728595) (lf 3309935) (lf 121506840682645)) (node (lf 125905424130181) (lf 1135030266232406172) (lf 13087637548) (lf 125905424130181))) (node (node (lf 11074183301) (lf 1466515) (lf 140203773452463) (lf 11074183301)) (node (lf 1677893637) (lf 7969930299079227113608) (lf 16980385985) (lf 1677893637)) (node (lf 6375858207) (lf 531472590289027094) (lf 15033491552) (lf 6375858207)) (node (lf 6789194545579406164104) (lf 9371954918371161194702) (lf 123157516910646) (lf 6789194545579406164104))) (node (node (lf 110511187435657) (lf 1107986675685179542) (lf 2023603) (lf 110511187435657)) (node (lf 118207768879251) (lf 1925315) (lf 3162383) (lf 118207768879251)) (node (lf 87046200935750735069642768) (lf 123709622395033) (lf 15302066200) (lf 87046200935750735069642768)) (node (lf 486415151055323148) (lf 8302034753247350751392) (lf 1695939) (lf 486415151055323148))) (node (node (lf 1302673) (lf 11946770586) (lf 16577781975) (lf 1302673)) (node (lf 7969822190145161576584) (lf 1695823) (lf 3342661) (lf 7969822190145161576584)) (node (lf 3422855203) (lf 8389402717) (lf 139648446742556) (lf 3422855203)) (node (lf 7449600047) (lf 9076870067985174806694) (lf 15033172047) (lf 7449600047)))) (node (node (node (lf 873787397950718084) (lf 106114751766673) (lf 130307497500845) (lf 16913301628)) (node (lf 10134659219) (lf 1859779) (lf 69827243663423) (lf 10134659219)) (node (lf 990879889489084564) (lf 14698602707) (lf 3277179) (lf 990879889489084564)) (node (lf 100616656707747) (lf 69825498701911) (lf 117659287601196) (lf 100616656707747))) (node (node (lf 1122439) (lf 294932) (lf 974947) (lf 1122439)) (node (lf 172037) (lf 972891882211803272) (lf 16913268928) (lf 172037)) (node (lf 14966579351) (lf 119311441649815) (lf 17046757502) (lf 14966579351)) (node (lf 828759099802173576) (lf 53332690051105) (lf 139650191573046) (lf 828759099802173576))) (node (node (lf 86321394720901) (lf 101717107875993) (lf 1108019663920054450) (lf 86321394720901)) (node (lf 118209782145171) (lf 6241755205) (lf 3211543) (lf 118209782145171)) (node (lf 123705863954589) (lf 6376104027) (lf 11275567132) (lf 123705863954589)) (node (lf 95119232770189) (lf 15504007331) (lf 1884355) (lf 95119232770189))) (node (node (lf 1433759) (lf 69823350956079) (lf 8389615723) (lf 1433759)) (node (lf 10537361555) (lf 909391) (lf 3162443) (lf 10537361555)) (node (lf 11476967587) (lf 68725718491165) (lf 1597608) (lf 11476967587)) (node (lf 11745452199) (lf 15906726115) (lf 1884239) (lf 11745452199)))) (node (node (node (lf 4630814725) (lf 417827) (lf 1135037413527748780) (lf 139654889193596)) (node (lf 14161207443) (lf 112713432342661) (lf 572024230804963390) (lf 14161207443)) (node (lf 1302559) (lf 6241804309) (lf 11543830572) (lf 1302559)) (node (lf 127005875314855) (lf 105785658228184424664121374) (lf 138550008840236) (lf 127005875314855))) (node (node (lf 1122313) (lf 531458844581576742) (lf 679987) (lf 1122313)) (node (lf 1237015) (lf 1486246157188972620) (lf 3227907) (lf 1237015)) (node (lf 35736342749209) (lf 8191327264458147414166) (lf 100065759117336) (lf 35736342749209)) (node (lf 11611234467) (lf 53332622835744) (lf 13893107776) (lf 11611234467))) (node (node (lf 95118293049477) (lf 101717040758936) (lf 974935) (lf 95118293049477)) (node (lf 17593863946260) (lf 14832771277) (lf 3178785) (lf 17593863946260)) (node (lf 123705863938201) (lf 14967070875) (lf 13087506460) (lf 123705863938201)) (node (lf 792728653582860428) (lf 1099004218327990436) (lf 1695944) (lf 792728653582860428))) (node (node (lf 1187857) (lf 11732696719070564040734) (lf 13946306041455445885018) (lf 1187857)) (node (lf 14698111123) (lf 1958095) (lf 3293515) (lf 14698111123)) (node (lf 3020202019) (lf 139103053766813) (lf 14362673238) (lf 3020202019)) (node (lf 1450033) (lf 1941613) (lf 17046683727) (lf 1450033))))))
set_option maxRecDepth 524288 in
private def p2368561 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xd161a286948cbf197c24446958d2a197e23a84ad0b410d163598365068a1136256844c868b0d14107821709021c2c06d83650cbe12b436a465f8206149432f46d580fa1cc436a4345868a1ace1b284ad0d661bcc2db46b3843a1c34359434581b6040c1a285250a56197e390863702160704135444d8de618021a2c4810e160f2c1478259095a197a19fc33f089a0d1232fc57d06ca197c398c6f30bb5197e1a78637038209ac133810d0cba077c0128033056d191e23782a90689013e37f834106ca013c32385930b1614f4058862b06460ca421d8313003e121420084f7880a13dc15f464789021c941c5865f0e6205543238213041e147403e464789020e2c398810f0cbe1cd4323851c8e63197c1b2848107161c9437c87310426083c28e801980fa03cc135826903a207540e98453089219740898019006202941f08323065210ec189848505b217cc14d8401097613a2398c65f051e097c3988647806e00ec32385308cbf12041c58161042e016c39c873a809f120439286f907161bfc1a0870b009e147c39e873f0ae2084412c805300fa03cc258826b04d2197c227822d01d21bb409b84a68e7f08642b8473d8dfe1204385828f04b215c232fc10b0176197a027c48106821c2c027873d0426083c28e84810e4a1be41c5807d0dab03cc13581bf03a61b54089473d86821204385828f04b214741a084810e16013c33544d58a1a1352027c48107161c2c10b804f00b61cee04982df07120d7424581128e730584028873784be0a3a39ac4810e591cce0be86ca8e6312041c5848b0e5b0e2c392872d0212055403e872f837a09aa245c365014a0444365832302fa10ec24581e68d7b117435e466b8df20e2c39680b9021602ec00b865d0cd51cb637c838b0e521cb417483888e5b1c9437c838b0e520e2417581130e5719d40f1472986ba1c9c089805f0cb91c9e1ae82688e4b0b0416483888e47117c23085ac871b024c175805b07191c8601c80370a3619a428c471f816a18b2336c26b041e085c336471d81621afa38dc17d0d991c5e188832086830d042ba470f8cba099a1a0c5a306ca1c3c38886ff0b1a148c2df85b9068218b405a855d07060df416987170382197402f818b03c91c6602f810d0cba09b238bc5bf0b7202d42ae837d05a61c560e0826686830d9438886ff0b1a12042e2818d07c60d0414c854101620ca2389c43b09090d061b2818d07c60a64171832107120c3c1ae83590a4616e40c683e305320a84190865d062209b42e081bf069a11ac00b80cf06811c461ff836509190f760c683d107b91c3e37985ca8e1b0d9437946618496092406886608e1705740b4838a8e1302ec07847078aee18dc2ab470585220a4c156464984321922381c69101d11c0602680928dff0d9437b46fd8912111621d832087c70f8c22283dc8df70c4419746f985860b341c4438f833a10bc1f3438b871e0b141c5469f80961a7a37bc40709191bd621c82328de711d424446f186ca02c436446ef8cf208ca376c3fb038d1bae22c818f07b51ba60c286e7837e077a372c1bf02f51b8e0be8185031618ac00b80a501ee045a370c05b02b6047236fc5130972000a276c51109d91b760cf86db80a606da36cc0b50d931b2411945018a020afa36bc21d04851b5605d80b9002d1b4e02982b28da30dbc19146cf88760c8a366c21d04611b2e11a86c9887e0c8a363c0c108ce0902362c217041e01f2361c20705151346268806c8d83067c12446bf86220c8a35ec4610b6d13ee27d82be8d77050c14346b9876e037a35bc0d504ae092a35ac0b106491ace313856e8d6302c411a46af840e04ec14544fd832e0922262c2bf098a13f2356c06303cd1aae15083de8d5307040f2469787a21a5a013c18f036a0f6c1ef82e5004e0a8a353c3d108de0aa41f546a5816208da351c22704d11a8617483f905a5139604c835d020109fe036827f09aa1434272469f831e06d234ec1910312005a34dc31706791a6610e82408d2f061c1ed469586ca1222349c47509091a46052862c8d1f0f4c1ec468d805200b4075833b86760aba345c485087611e423b832306420afc05b84f7853613dc28984e8897712ec27b82be8d13035415483428d0f11d4243468587ea10c40fc82668d070c44196468183ae06f408e815b02a601f2251c233094310fc1924435894610d4250467f887210f424f467d80b619ba33dc15d02be170a334c34f0cd119e621e84888cdf19bc33bc1bd04cd19d60de866c8ce7084414744f989f20afa338c0f3027119be134866d81e601f2335c1bf04d919a60af80ea8ccf089c31a4665872e127a331c36f078119860cd807c8cbf09a432ec22f045a005a32dc1870369196620a83da8caf067c0da4655855211bc1a14653802e0a4414982b28ca31184327c21d047d1936123844f049d192e17c82fb05691926108807c8c8f06340d94645831a06ba321c3710651190612c8213035d18fe18883248c7b12a42e1463b80da0afc268851509f118e61e883e68c6f0e0c1be82d28c6b03cc134463382f206a2245c3ff091518c61b784888c5f0c6c22b44c1800601b425e851509a112fe00184c1097d18b610e82328c57087411a462980060afc25f851109f513260528232898f000c26484c68c4f02d4119462582c6055c03e4623859e005a310c2070509) (q (ReplayFast.packedGroup 6 0xc6e0ea80190b9e0c6c02f865d071606fc22680168717173c387431b8232047407b80bd004600c417d82f90562177a0fec19d03f90b3e25e800284bf075403a8019051e097c16785a507f213840c5818503ae005c07b826a859f00640ea848106360a5c14882c300260b3c0058543017a02c408e81170c56016c079817d00fa06f40f0841b011e0f7a18dc6e307f1075600c831b03a90d4e1e785f086370be417e831b079e0d3c2ef431b8b9e0bf417f84810962129c335844f023a045c133805f01ee0d4a0eac075051e096400c81d50aee0c6a0eac5770c4902461b78484811f1124133407589ee18dc048808f00ea148c2df8340812313dc2dc8075011a16fc00c85230c6e0e2c08c80fb05a603dc08e82270cbe02f4018834101220bb40ea82668cbf148c31b80190b720e2c34046378c6e1504345855d0d2a01d429185bf044e197c1b785c302c619ba32fc0750c6e1504345855d011a089c34a85230b7e16e4087817d0cc6197c0ef81bf04d203ec07b810505a6005c1728035011619ba34ac6370a8201d429185bf0b720064345855d04cb089c04683f909c2018c0eb82d301f609921fcc6630cbe0fe2345c0b106ea1bba270c11d023200bc07b80bc8973000c0c184b90a26138231bc63700ea13dc11385230b7e056c337463789ee148c2df85b900320c6c312c65f0d0113de2ae81f186ea13da03ac5a300ea1c7c2ae40758b4607c42a085230b72006431b838b0d1616e42df8523071602c4315817d00ea07940de86250b860dbc194829907c6171203ac5bf0b72075413580fb00e91a2e29185bf0b72047408c80f301f603dc05e802f00621a2c0f281bd038201f4169809105d91a2e07d85bf0b7201d603a85c48c6f150405885230b7e16e400c862b02fa198c1ff865f03be0fe40de86250b860dbc38986d087f318dc08e811903be03ec07b83f9017a0b4c01182e10125198e0f081e7037e017c00b865d089b03dc13441f18b4616e42df8523089a0e2c2de8695027619ec047815306de01f40f8826b01ee198c18185c50d161a741ff81e48717074c1c546958a4616e400c86818cd6047233ac36f0de5113629185bf0b7211340ad815300fa06f4135810701ee077c34e85c48cd702e405d80170cba164e0df826686370c6c2c9866b00be075c387466b8e5604622c9c05b0dc2078c05c80bb06a5113610e85230b7e16e400c85930cd605f422682348b27148c2dc80190b2519ae18d86370cbf017c0ed870e8c6f046433a81de8b27016c37080a5017202ec315801702fa1b9a18dc1e700b60c6a226c0a5023a1a041c5c05f0e1d0c6e0f381e10d5a017c0de81bf0382197403e801705a603cc05c80cb0636028a03ac417081e0b4a027c30b079d006637f8019009e16341b2865f00ea0a3424084b108da089c393824904ce0e240f98179058e071a03ac36500ea12043858255051d01d6382853c809f013c1c5807487930ba417581e287171c34240838b06ca12b427b856e80eb013c1b284f70ab9013e00c804f0c6e01d41b2844c80eb01d4292859280eb19ac03a82550e6101d60b2866b041e085c1e483c30d6601d434a87308d6701f4350c227007200ec123469581a204e408580ec8cd7059414782530afa040c04687068c6f006402785bf0b72164e31b808d844e1c52027c019011a013c1b28593007200ec113824704a2095423985190e3a14b22c9c21709021c941a0c2270cdd013e00c8481009e00ec01c822704a211b4258404f811a013c00c4193816208ca087c0b10d95013e24082270e4e0e2417483650d5a05f4087828f04a6013c05286ca809f043c1c482eb05d2078c356817705be1be43968341009e064a1c6c04701d1023624080190a4602321a9c1bf002d023611387250df2099c134866f0e4e06fc35081090216043407b8389002e0b8c16f804f03a2023401a404f83ce00941c640198dfe00642c6869506a500661b28019009e0d4c2c9866b0db21582335c3650bbe151429385cd01621cc431b81c10e321ccc0ef459380320d94382854089ef02d43774019890213dc3858353009e0d9436c85df0a4e17342b08593041e085c00c45938bbe173431b85270b26103c2f245938c6e070438c81e289ef013c2dd4353809e1bfc1a9859089170964147410f82c2043c3964345868a01b21a9c04f09be120439286f907160d941a98527042e083c03e815500310d4e02784df09021c9427b8353091600e401e80750a5e146405886d1061e0c44296833f06860d6423583b2891712041c5848b0df21cb40b0805b051e1ca4089825f071203dc37482e90d5a062c00b44f789be013c29384810716122c38586f90cd61ca402d838902260b7c07b838d00820ba400b81bf03c5137e24084b6829b01b40a68345899e144c26f43418226079c07b869c809f1bfc1b28341009e0d1435985930b1e165429e80b10e4218dc1f886cb06460ca421d8313003e13dc24246b386ca1acc390c6d90a7202c43658323065205f421d8299090a0ffc1f185688d670d943598721042615f4398c217041e059403e80f304d607040e986370226004c00580bc8d670d9435987218a321c1605886ee8d67059435987368dab02c42aa46b386ca1acc17c82fb0a9202c4191832906220a642f6834905591ace1e483cb0e0a18dc0e0826b04ce043432e818b03bd) (ReplayFast.packedGroup 6 0x3ec08c449b893e07bc24d469f837a077a344c0fb04d119960b08057023917562248268868b186413a85b0829f0d140a74185845a0f5c0c286e486c703ec1b1439d88e60e72008c00d0021107e17d82ff07d1107620e82c7083d06b610581ac80db0bd403645cf843a1ac219dc349067511e60c7873c88a311a4228417b84ae05ea013c69f004d0e761a6868886d311e41b4437987a219920e7c459039d0bb61ce837884db0f542e742658b2a17520ecc03d04c903fe08e811700be03dc28540338c02002c0194059838209b2019c601002a004c285400780b2001c019802503a20764134809305da04240804011845e004400380fe8e8b021404184328e7b0a8439e873507c508660cf84710dd1014610c80508e87089c1244741817e1bea39fc0390076093227ec22909f91cf602582a105611cee0bf84be8e73101c3434737831e06e239ac2e10619165e2e082070b2d1cce2e382070b391cc601b803b036d1c66103853c80a301440dc45d384520a4a242c3d1031e061c14983ea849f158c2e942118d9e1212068c2590432084403e80d1049d0dae1b587188e5b0dc436c465784ae195a395c3d107b311641ec472582c21c92394c0cb01d11c960aa807c85d7045c08982eb00c91c861e886a70caa106a173c02d05ce0a8a283c4230865100e23b8403090d0e7e283839e88a30aa4228471d887e0cba054c0a9015e0b3a38cc47909111c56142828b0dce09c40a5863a8e27052c145470f826e0362053c4d109860b3c2c780a704651c3616d817d046d1006200870c835b080c0d6863b0e1b11dc24346d1862202c4368470b804600bc0da4707812a031a37ac6f507b11c16188832a8dff09dc10182888df311f424d46f580660a8a376c1890322188a374c3d107d51b9e1398141050d1b8e26d80c88da7111c19e41f783ee1b4a2c9c22d0b251136117844c8d97119436546d382f2071a365c21d04ea0902125c2270495089621e849c8447088c11282ce8d67118c1cb849a8cab07ec0d2436986d2122206bc0d706321952356c36f0e091aa61ba86f28d470c54192469d824204b41de4695828e0a2a346c17108811a2e1b9840509091a1617882f507750b6e1e883da839b17cc31d41cb839a072c16d80548c7b17f400a800b0026150a282c45f0d05140e13e827b09a10d5e16b8356898b0d9c1de439d895612bc30943798c7a172a14bc295052e115a1b6c2f105ea0efa191c30306da0eea16bc32305ae0c921abc4c50a0a0de2036c35700da0c6c2818509073a0c4431f832305ae0de2340c4150cfb1164249413f827e04b406f435786260d5c19146778246049424f4151868a0542337c2f705ea126a335c57d0016005400984fe8ccb0a741ec41cf881a124a0ddc1bb039d175e2df85d68ba7002c2e9466384ee09e426146618b56005400580130a35197e1f283eb03f60eba32ec4630cc918de26184eb054d176e1b883bc8bab002c2ea45d9862a0c8a2ebc0150026002c28b4451867e0d0c252845107c91756009801509f1174e00a80130a2117461ef83db05ca0a8a2e7c46908520f92245c57b0981112e099809d01b103960d980e5036106b610184010c7503b60ca8243017e03ac0d680ec841f10a41ea83fc82f7089c0df8185032e05ec2258248834f0954123828f041e1b1406881a6848f084c24541a7844e091c125847104ce06fc0d345cd845e1c5400943cf87a6115a19dc33b079d16e6117822d0599169607d86a28b1f087c11084be81ff03fc1344577844e099a2afc44f04d114be03e83ed81e609aa1f4c3e908960fb207fc0ff0599139e0de81bf09ce01f227bc34d09ed0fe623383f8802f14bc00b45438a6a15da292c5190a85146e290855e8a2f148c28b45158a5a1452289c5330a25144628d85108a1b14c4286450b8a6e142a27fc51d09fd13e628f84f889e7149c27942d38a560b4a149c03d05250ece01d83b284cb0bec13244e78a56139a153c2f3054d0b4e29282d2802b0054169400b80160b4a009c01305a5005e2e980168aef176400b45438a86005a2afc5a5002d145e2dc80168a2b174400b45138bae005a288c55f002d14362ea80168a17176c00b44ff8aee005a27cc58f002d13ce2e6801689cf173c00b42cd859a005a149c293002d0a5614a801685870b0c00b42918522005a14bc297002d137627384dc857f142c15f40038a1a000a271c51109c5136628884d889d7144427944d38a2a13e2167c515059d133e28a84ea80db144c036447f8a2e11fa15fc4ff057d01b6267806c8987134c03640038986000a319c2cd0e51189612b866089ef008434640278016009a272c2ff0d091386234838e89ab10443544431844e19da213c2f7084d0e8617a83a0873b0bd41ce439f85ea0e7a151c29105450c3617c830c81b300e406c43b383ee18ca0d3c03b034d069601d81a4835300ec0d443b185fa0eca18ec29506390ebe17f843086a70bf41d842ab85fa0eba132c293055507e60fc86ec8217042c27240bd85fa0be41a9407583e2099403a828f04a602f42ab4265817a07c42ad81f1017a099429c84bd843a064a20dc46f05520f921fcc31101820cb21c5c2a90da50c6e26a806c84cb02f403a81f1051e09642ab40bd863602f212fc46d094d075605886f4817b097c0ea801904ca089c009800b017a19f408e425f84be))) (q (q (ReplayFast.packedGroup 6 0x193e20881c103c119361bf86b08c970e1c1bf81a088330e1c20c84928c93164c34085db070e0dfc2ef85248c8f11c40cf8638812b006c34c80950c8d18de31b86fa8c4b05fc3124647850a0a1c327808303d6130231bc4f1054d11ce1e9847287cb03ec1bf83e4810f021c1e0463581561a8a17bc2f705ea10d2300c18f0c0118ce03e862f841a1a7a312c2cf0e261342300c1870a3517f62c7817f046117e613281cf0b3517d615083e28be30c4418a80c88bb302ac2ec45ed845e18ba2efc22f01ee016400945db8d020dfc1c3805f0322135400543e581761d5a051c0b9045e033c05141a983520a9a1cec0fb073905d61f583e502ea19521dfc083077d1656210819507d100d602f811d022600d41ae859481470c6405143a186260e822e9c2210ea917360cf8471090a195a1b0c6150566065c1508512863b0d8418e43ad81e60eb21dfc087077d13161ca84c48afb11641ef4549817602e400b445b808e02ec02680e902a601f2026c04d02b603a220fc1530a910eb60a9811287530e1c019417984a205e4133439d86fe045a16ec3970a0909261cb870483ab0bcc31b40b3816608c20dbc38700c204720d1c63500f9009e013841f08c216cc0ea855101aa116c0d182570495068e0138584814703dc0514027804e118422d81b70e46075429f85730b4e0d341548053071609b415a82dd0cc20ea434d40278346009c06a84e90b0606dc06a84e90af201161a68044804f068c22f857f033e095c22d84e9049213f406684530892145401386048347075429d819f08be152c2a786a70a8901761c3805d0239068600580150af9035e1b28680808b0354154839d01ae1a9c323826d062e00ec0d181a1075a0a5403e8045001516fe05d804102b603aa0dbc45f08ba075435e85550c1603540db45ab8032187a0dbc4e90b1103460cf80d1036d1656171838882cf059c0ac807c88a311640c68658814f0d3415480530d4e11441598199019e029a2bec0130a49158e1388203050915260ad807c8a5f002c00980150a19083e0e0820e8a5718cc1b143e1882a0f82156c73f0559065e0cb865a89eb063c02b803489e702ec02080f089d3095c0cf864c853f1b8414f44e781b60914119448788520f541f74473881a0f8220fc45f0c0d0f361138250879308ac2e943418016004c00a85148613004c0058015002d0bfe00980150016144a17ec01509e50bee30983850add0be61e8818d07bd00260048648831300240c440d180120342177c0090e49002e004800a8027002400942cb80121732164c0090d890b06004866c856300242974015801200520d3c009034d0ab60048624853f00241a0407d801201f2144c06303be0f24017811c808b011414f8309056d06c600487270026002c169829682df12140d8410186fa0c5c1b140a785420a42004c74b001101e60c986a5087e05bc192801f014e082c34a403f88e6089c35b4009801217b42fa852b0bf1002601f80790b7e17f4188800905120c841b2862102010a2603c85bf050a081c2ca8299007e17f42be85f5031a10541f140bd84160a22004c31100120b5c05e83248203165434085f4817b08cc11b816f0442027600f86df00f713a414d4009816a158c05580b105fa0bfc00486010eb2129a039c14b04160a2a004c549014a00fc16080790b7e17f403d8073059609d42d5822704ce0274145813b017a17c42738385038e04740048064817b09e413a82ef072e052c282866309b21c1a04ec03f04ea16ac113826704f215242fe82ef040e082c2ca866309ce13642f880c70d0501e601f85fd017a02743008079095e0ac408082ad0b550ac603c8549017a11cc3ae4079813a01e4300410188e217e204ec03f095617f203cc0bd089e0b2c133826900f207dc15840798afa00fc2fe82c900f2091c257813b02ba17c42b18101013a0be42f683970bb50be617d82fd067e0d342ef40bd817a0ac620f85f8855b17b42a485f103570e5c1fc41a9898e13d206ec15d048d02f606e81a9076602f42fa41a985f601ec17f826708a608b41f281a881bb15f412985f90afa0bec17f819f0492114c1f740bd85f60bfc3b2403f807e1d44300403f8eb616fc2408495096200fc0b48486807f125424084b101ba0f3405e85ed062215f42ef85490eb616fc17d82f90ebe02c435a8299056200fc07080bf018216ac32681ab051d03762ef82fb05f20ab414c80bd0bda0c4435a8548817b0bec2ef8549092a1204258875b0b7e0bf41a4833f0c9602fc01f80bd0276059406e80ad0ac514ae17d82ff0ecd121e23a875b0b7e15f42958487080e1d8a3b3c46f0ecb0f441f240bd892a120425883b50eb6006405e47638b2a1d8610980748ebf1d6c2df857d04b2094c2a4875d897a16aa3adc7510502120425944c182da13023a8c7510eb311a42fc4405880a12323abc05f02350dde202837709191d2e17e82ff08ba11843a586008d070e5c34144e78a5601e4039838502be11343a984e6816702cc11b4755815608ca3a9c05f017604723a8c2fd05fe129a3a7c43f04611c4e10287128e9b095423980d504951d2e12f85aa88730dbc24642458162153a11ec245087208f2197c31101820cba3a4c0ab059d06160cc8184831306240f2840f082e0052059c0b30b1d1d1e20a84928e7b073c24984130cc11b961b786ee8d63) (ReplayFast.packedGroup 6 0x1bc402640b38b2602ca026c04d0c2904ce0ae825900a60d340784129831a0f82026c585009a1544058872d0ad61ab4316861b0b66073c33e85a508260bfa026c4870e5a15ac2fb85330266171c02685b30ba61b343738563058a05f42ce86e102520eb4319404d82661cb42b58487076a12d402682370ba6007c0cd423788da095c02384fd0a25066e12b83b5096a171c29982370276107c145819b03fe19143994237876a17dc07480f1017e08dc2d9804d01aa0d441bb81970a2508de0398027043a1b3437385630982090a00fc0b70946007c11b4133890e1cb42b5853302ba096424e80e9022e0a3c0998008893b014c2f3448b80a609640dc44878c2a0294372861b08b2073c249841305fe08cc364821d06e216cc2d2856a820b04141f3420b817202ec1054479808e1cda059c05f01650ab617783e7037a041c0f1422b858a08c2094c59d0a66017c03186570251013612b80cd0456013415644638dce025222fc62d0b65100e1f3811886ef014c15080bb031e010c2fa873508f20adc1a681d88447174c111436b80a606d21a1c5d3016e051e0a38277880609dc1b484fa819f0c640678342828b090c11f812b019104f62b18377028a09cc09e414588020dac1bb863b035a051221bc233043a162a218c6d10b81026604c8268884b09d4212413d86d60a14143813d0359102e0e082c103c50f9e39782ee835311a41f340c38622141419580c303510316196832b018a0752202c46902e904b6096837a86e709c4100828486db06341b0412788da089c19381cf0d121134093435787461b3a16bc38306fa0b4a0f5c1eb050908862da84590b61013e1a4804e815b119c056409d816208cc21f821f04421ad416b809d0d490d1618283c0863b15b41c18610829305241b6422386d218a20b9c22302e6110217bc5eb0c7509e622f870484ef0dcc13b41f787f607da13bc40b091905ce21b8173048509361b98404847b19bc23a85fa844b1bd41ed420b8b26144a101c22d06fa00540e2c1c504cd06ee0a381b3816e060411b41478bfa12fa0a1c00d000a1492094c59d0b26177c28940bd8b16164c2ef851a815b030438e86c680f303040948595047901b600980ad00f202c4036407984f209dc009845d032602f403c40ad80261aec00980ad08ba050c37f827900f208cc05ec43d0cdd01b6009845d017a0bdc34a83b50e0e1204036412988ca089436340a181420c72093c00b002a0a5a059c44d0a25004e22e81290d2a1c1c059801302be0e143108147024e16742cd8591068a0c9c029839d0c9a004405d84f9030e066403280890365051e2b8844d0b261d4c27f40138e0e02cc00985570c4215642b584510ad104a600985390e0e04a429e86490a9d04a60598620824f11342c986810ea61432090c1210cee10f412041258252049c33f824081af0ffc0dd40138166188405a80130e0e18b42c585730b6611442d840138e0e004c05986210d2a051c06b822704ae0ed4142820305ee0d5c1c28667024a10c41058471033e1d0a105c2f70a66020c03e867f09921b82092c2850406082c143825705021674238819f0106053c126812101aa14142cb40d780261c1c06b869481070a1c14280830249051e3838695092a004c0a3853a858b06043124007858a001a1e6c0b70e91034623880d0855b11b4156422988b20f32003c06f000d034612980d082f308a40bc40ff8b2603fa22dc00508b509262318248855b095c1564043808613d21c5c34d071511ce01386d687c70f442be43cd86fe1d1a1bdc0270d310d8622c8472849711b41e6417b88da092a09fc469090d004e05987070d2a0a0409f83610c420a1412b81ff0e62122c0bd849d0d0210540c6838106f60f8c327800b00260a4224ec2570c2a1b742f2448b83fe095c39986dd0b2111461e8845086c315442a783d108a2196209fc5850b06116405a86210ae2105438640b38e0e1a541da827504ee09e4059813f0a7e16a42ad838502be11342b983610b16081c14585b10b66053c2d384590c0219541e8857d00fe1cf4150865a86c311342c987530a3504fe09f80b30e0e1a5424a8227028e095c01f86a303b2179c2b5834f00a611341b04147844e14e40a3854f070a139433e4357844e095c351856a868b17e42cd832788b2195209fc6950e0e02cc06bc2270aae160c1c2826908b219540e7866c81671c1c06b8357016a08cc21f82750b521254331813f01660d142c7832703020d94340858a81af127411380d7007e0d5c24e82570d4602d4119843d0cde198c303813f0c7d035e05a8707046610f43378357016a08cc110821f087e08dc13c82770cc6122c09f81810b060c9c06b8570893b0d5c2a38663016a08cc09f84a086af082c0a2c145051504fe05986bd046501b61ab849f027e01b203cc0b100f1109636582870c5a1ac436641478aa2191c2a740bd828e02f21abc47b08fa0d5a036c49d093e1094036435788760d5a383c495050212ca367c37d06c51b16209826485fb004c00582fc8d8301040494125824a053a35bc0f70d6e045a35ec01f0b1d1ade1be83830bbd1ac609080948093012438446a388e21b0234dc30b00f91a5624a82810969076e0ed826a8d07007c194466d81f619aa32ac3870ca90d5e1ab86ce8cb7019432646598e320a1232bc0fb0b7209a232ac4130925)) (q (ReplayFast.packedGroup 6 0x1532068c6110612178c30685c300a603442d7821d0506096438f862d0462159c052817d0cf604cc074826f00a2112c15082ea8613184404e86950a9a184c04383310c1a00342c085e3014e0c2419dc457014209a2184c21b046205f413781b505ca0a8420682c90611095e12b82868663184422c860c860f0cc42df410583921072002c0050209068e00281a2855b00141564301800a100a17fc00508150be600283e685df001420f42db800a1d82093c005024d029e00280a6853f001414f42d7800a14aa0b3c00502cd034600280d08013001400442d3800a0bba166c0050dd90a5e0028296859300142dc42c3800a0b22148c00505210b0600282cc856f001432942b5800a188a14ac00505290ace00282c08563001416142af800a0ac203ac00500e901f6002807c83e707cc0d2410986ea1232003c00505be0ba402f80f302120b2414481e7037a098c003807c85530e6433b83bc809b1014026429d871e01320d4c1a9009901e603c804c850f1a8c026421984320132141c451009909be1f1804c84db1734026417582ea0132053c0a700990116022804c84ab18e4026420f841e0132121c2f9009908de1c5804c81a30344026422b89d201320b7c16f009906160c2804c84171ba40264203890a01320ffc41b009907f632f804c83b71cac02641d98e4201320e2c379009906d616d804c835f09b402641a783fa01320cfc4e1009906761ee804c83371a5c02641998d4e01320cbc19d0099050e0cc804c827f0aa40264115885e0132073c4290099038e215804c81970f5c0264095833e0132043c469009900f6237804c80770fbc026403987d2013201bc3eb0099003e1ea804c801b0f44026400581961184294800f000a0034043821d0072025401e82d7046608c421280a50036142c01b81430952147c29480b30a6900de0658039010e025410e823102fa0a0411c803b006e04ec0af828b04ba07fc0d7851c807b00e406584610a5200f42128536807b00f401d813f00990256065800f000a003438f85108073148c065821d010e00dc00780050072003411980a5016a14440b284bd032e1462043c00f001a001400b872d010d023e05a8642810f003c0068005022a021c047853501960874294801f046202cc0be84f901ce1472043c00f000a003400b808f0a6a0dbc06585290a2e0254138827301c618c41b4848d08ee0b6438a863b0506021a071c00f000a003400b836f0df902560078005001a005c0658461001e003400285170a52087411984630461023e06586910196038c0078005001a005c28b85110a52023c09d80950a3e0a1c1388273043a174c1154095811e025422c8530812b106404a82d306fe03ec24981db0235025620881c109260424135408f819611840078005001a005c28b8529043a023c28f82330ba608c4373809504e20b12047c19b034e0474031839d05a610440e0808f0925069e1bf838705a613540e0810d04d5066e38d80ca81cf00ec01b864081c7032c0718115007600dc0cd80a501ce18ac0be81b50a39066e002800d001e144408a815d006e00e40cbc0e904b214720a3c40d07b5050e08e811700c603ec16941158196087400781930285038e00780e3013a050a080c3f901821ae2071c0cb006e00e4071869101d5038e007800d000a005c01e8037007204ec07183bd07820e44180833f0a5a1c5c14c82af0a4d038e09d800f001a001400b836506e20dbc288853502ba145c29886810d86147a065c521013a1a8401c803b049614dc0078005001a146412a809f80da145a027c471009b0134307804f0b8e12bc30d804d0c1e066c02785c702d214cc00c80cb0b3a069c04f85b30e3e15aa065c407009a183c02785c70d0e12b430e40b38ba6051a04fc04d0c1e066c02785c702d2082c059811c80df0d0c119404f80da1874026819b046e090c2c285e700a6183c1a7861502be013c03780a5013e03bc12b845e813f066c05c80bb0a26061c116805301c6032c0da819708960ecc137406f8336014c026860f069e057c33480f104ae027c06581d90896036415a82b300de0f2c183811481970134307819b02be0e9408082ff07060c1c14e833a813f0134307819b069e028c04f81d906ae0ad418382fe809f01340cd82370b0a179c029860f069e14cc02780b901ee028c117866903b209bc06582b503861a6a027c2c7009a066c11b82430b0a179c029860f069e18540af81c50cd2013c03780f301a6076415a82b3079604561508065022907160cd80bb0a26053e11681c4809f0b1c026819b050208dc121859d0e6616142f380530c1e0d3c0af85330cd203c412b85b301b2053c23583a50a26129c101842d009e01f20a7c19b009a183c2998585029e011c03e842d0c2a179c0c783d3069e0a841ef82b708860f1c253414f8206066c06d804d0bee01fc3108373051609cc0a74243809a183c0cd823702be14cc10585930d6e144c02f811d06fa0e0c036800b0c3a07041e18267089e129c1fa81e50dda185211bc56b046e07c430d4237809a183c03684a90c39066e04e8550809b161430a819b0c36116402683650db215ac1bf838705fe10341e9868f07b60a640be874f0641066e026836503361bdc2ce419b83360ed426f419b8336154411b8243031a1852121c2130a6607840de8167048d08de388804c8337) (ReplayFast.packedGroup 6 0xb4c3404017802e0b6a01cc0390a95003e03f82570b160874007858d0b36116438f862d046212f42ac80a502fa14f4193815d073a08ec13283d307b5026e1a7816901e1003e007807f80fe167a026c16b0d11003e12b858b001e166c11d806d0b4201342b8871f0ab203ec134855f08a605ac14e82ee801f01b42d08287001e124c22c859a801f095c2c5872d0ab201b42d0836506fe0e1c0cf8265001e039c0d48461043a090404e865104e206bc26d809a835306540d4409b810e11842ec821d028a026c1c8813484db176416783cd0d0618aa120c69d04e609020cfc14b068905ae1ce80bb059104d607384a6825704d4162407f84ae162c230826d043a01fc2d0823108ea1a2c05580b706d2100437982bf063e1a3203fc57104ae162c136821d046202d42ac80b10a7a02ac05b82570b160da41268401057e05ac0b6859b0ca211cc006812b017e067c177844d09f2116c12c858d0ac606b413f82bb00fe09d403e415182a20a6a13ac3750ce109b612b84368203040435f4257809a075c2b8414d872a11f4262849b010a0aa40a6423f88b20c2211dc40d0d89081600783fc84030a943a041d183a20e7a0ebc22704ad075610d82308357014c1a780ee83030024147411186720c1a083c205040201aa07fc19508e5032e065814304a5038603780df892a0e12068c0d1054e1acc278847b03a1034624b80d1088100e601c806f072e0fe42a940d187e60a9c061c4eb014d00e601c827b04fa0e5c1b7809b84f202140ea4029822e00a408c406f807209d4068839701c2037c1cb80d10356030c070809b08b201ba04dc17d0bca122c109809b0b3501be068817d001a0f7c0da829907fe01ba062c143058101be01c827b072e0c4413c83230e2e0314153836700de0c14278850703a103860be85790b06003422c81c507be06d4150840d0cd61cb416486890aad037e2e2828301361632061c53b0a9e0a0c29e809b830205fc06140998136026206bc18f0d55021604283bc81a300e42308397046210fc11d832c80730e5c230865d086a19fc21d8421047e0cac0ca82a50071021604283ba80df0e5c1df40638926035c133402381be01bc07040058b26001416382d10bbe142c02f82ff081e1862002c11105d603440028023006603ec180805f005f0b2413440238b26018c08c80f701e6142c01782890046079c0de82e1012601f2068c1110b2603fc17c810701ee034428581910c31044617982f903ae0ba4019835b06b20b5c17982f90502044413641d785e60be414081d705ca09ac0e9826c83af0bcc13581d705590bce07d82f300650ab605982ad050209b2179c59301ee001c28542e58b26079c02f844d0a1509de1bf83a884db172c180826d00660e1c2d5426d8c9a16aa0ddc2770ba606ea115c2710509033611580cd04d90b6e0b1807c858b0d7c1a9415189da029a040c4070d2501be0408150802b0054037413d802a04f2111c015044509de00a8276857f00543144083802a020a15ec0150589053600a814c835b00540d642bb802a1c520a8c01502a10ae600a850284ff005431d423d802a0afa106c0150975074600a84d2839b005428041af802a0c6a0a4c01509a1029e00a84fa80d700542614069802a09fa033c06d0bad013604e853c808b0d2419e40158292009c0e8801504ba08f200ac2bd00ce01ac15c82bb00d207440e685dd029212cc04e8547069e011416d82f706e211ac09f86d308d604fc053800d035e0cf402681d907b60f7c18b82e50029011604e854705ea0bcc10682bd00ce01ac15c82bb00d201140e641d18292074211ec23d0bfd0b6e17a82f304f105260a4857a8187119c06140c588ce0312091c28105b504860918120824b119409240cf869a033a1c2c3b509610d461da835087070ed41c44381876a12d21bec3b5096d0c361da830c86a70ed41d842ab876a0d4a0abc3b50555005e0ab801686f30df400b416982d2005a1a5c34b002d0d261a48016869f0d3c00b43778796005a185c30b002d0dd61d3801686e70e8c00b4371874a005a1abc3c3002d0d0e1c1801685e30e0400b415f82be005a0b1c163002d0b4e1c2801685670f1400b42878952005a12ec4ad002d05960b28016829305242ee85f304ba073c0068286853f12bc00b428785ea0bcc13c85eb007a04fc25581fc84bb05241b284af0d0a005a0e2c459082607120a4c5dd0b7a097400b81490a8e12d42f982f505e609e405385ea84bb12a403685fe84a700f409f8036841b09e42f541d18bf60bd4178836f0775060e31682310036060a084c2b303bd03460aa82d305861a7a00bc0170b0102ce0e882b2807f0854106807c806b094c1138286802f02742a680d1016617bc2008369049a13ec271860d031a005c01f8375006a159a01fc0d10ba617bc2008369049a13ec26c84ed004e02742a686ef0cf202dc118862902da04243018145007d042614d8716806b02cc2c98549004e03440e4836509060a7c2d7821d0c5a1b3405b831f0d1a060a00bc0b301a2120408485670b2615242268017008e017c01a862f05dd06e612e81b8867f070420781e48167166406885ef003e02ca198c2590db50c26006845685d70acc16181d301e60c02067c13f019d00fe01f85ae81a30c242e1858101a2153405882eb0b5e094c119821b050d0bae2c080d1097a)))) (q (q (ReplayFast.packedGroup 6 0x9740594021844e08bc05d813b01660124003844908a6008401d80f301f6098c09581090cca047403e8061005600b4005842d07fa0f7c08241098032161a01dc02902260d6403083828043089c11780bb027602cc024822d089e114c0b581b7001612ac095835302ae044c03b83ed026e00840d283fb01d60ccc01d404984b2011c02440b38b7615d4224845301ae1712024c0f101d20cd43874025869e0122003c05f017604ec003827304260aec08e82d3041e0e02003c05f01760eb409d811304c603bc113812300fa0424012811d029e009402f80070166060e00c85c8816702cc1bb8092800f0d741c180070ae9053e03e805f0176044c077828104b613cc074844b06fa0d2a091c05f017604ec08e811306ba048c139800b0686001c1be4123827602ec02f811304c6053c1098122829f114c0f083fc824702ec02f813b023a044c0848123000a06441b283ff0d26185a091c2c704c60d742278453085a048c1fe84910705042602f80bb02760474089835d04c6113c0f1810907fe0ba40058215029e0e0c1b28123000a01b434985c882470d5c091414f80be02ec09d811d02260d7413181e305d2002c10a8109075a03bc113807d0082096c07480f108960e0c1a540ef807e062c077413b85de060c11b815d029e057c09d86c30b9207f62038438829f060c0ae844908a6053c2e280d70b75053e0a786af04e5060e0a7818304e61abc0fe427388920a74154800a83fb05742ba41e183ea07820d6c06d0009053e0d682ef0386114c0a783fd089e07f40cb8255020a08de02f816483fb057417781c308a6053c1fe813b0b06079c3618574835b0bbc0e18453029e0ff40ae813b081a084c36185c48307057c0ae837c82cb062c156414f85de057c0ae842d070104f603685a2824710b425340b781c215fa047c15f0141003e225826a800b048c10e82330daa162400784b3000a187c091821d029d00ce1508236800b003c30f80050246057c0b480a1027a172a007c619000a003c0de840d082600cc091821d05da081c119828b014a02d409d839d0141003e007867c809b0d3401e80b6801f0014091871f05f500160b2861f0c32060c14c808f01420134002800e809b059430f86190246060c14c808f014218d40d385cb04b205740268327039e0d941948717014a182c0998151071a0a8a0d3c21d03fa08c20c1c1230c32059430f821d034e02840d681830b9608f611885d303fb1b9c0fbc5630579060e0b2861f0c3201342068182809b059430f8619064e00cc0ae804c835b04940fb8276834f1c7c091418387a60f620b2c481070900761b7801c8247048c04e8554824716dc0eb8588801f0e0400740cf82ca028205bc0530196033c15b40a183fa15b4050856f0e0e157405b85570306048c29c41838aae07f4050856f0e0e157405880350c5a156a05bc1fd0ada028433a856e8143028404e853881431254050855d0aae00d42ad821d03fa15b40a7801502ce079408a81a6814307f42b685d306d2100412680a7047a143c27181bb01b6009c2ab81d70ab6087431686cd0ac6060c05b82db084e05b4328847304e602840d6827f08820a2c3a284830039048e0b48122834f049c0d3424f824e01f20fec09d0a7207f42ad81d70aad07f62ab81fd043a15a422c828300da08c42e981b30ade05f40bf8087036a12fc16783ff082610343108207049e158c139828b00d608ec3a283730842129a0fec5570aba12ac14f856f00de15942b4803d03fa063c0c38511045e0c6411f41fd88b2003401e81b5081a07f409f856085b705c425c42d9813a154a16bc09d0a890b362bf853b0da2161a165c09d0a7d01fe04e8524801f01fc0074005800a003a162c33f001d0b0e175800e82130424007403f807e003a059c0b3001d090e121800e833b06740074185830a003a107c20f001d04a6094800e800f001c00742bb85fe003a156c62f001d07de1b6800e80b3016400741c9839207da141c283001d0aa620c800e853b0f9400742898bb6003a13ec593001d06260c4800e84eb0b3400742618596003a123c247001d097e161800e80eb01d400741f9839207e2046c08d001d085e370800e842b1354007405b80b6003a0eec1dd001d074e0e9800e8383070400742138822003a0f3c40f001d017e02f800e837f06fc00741e58426003a032c1c900c9071e0e481c683c7079400741e183c6003a0efc417001d07460f0800e839b079c00741bd882a003a0c5c18b001d06460c8800e82f7085400740ad842e003a03cc0ad054a01e2091c1230376003a0a8c0d30301037606e800e8107020c09781d0829f0054096c123001d049e0de800e821704bc09640ef83be003a050c3130be213740e6409781de025c07840438086150401a853a8087153c113806d0aaa0a0422c81510a72199c2268269024e15dc08583650c96070c0a783cf07f601f4292830f0142097c1908339053205ec021826082a31cb4143829f0aaa04c60368540824b1a04007401d86d2122424686fd0dde11dc16c801d02a104861cc827d0d3a0494090813081530304054863684830de412042298452003a132c09d0a9d095e04e854a831b0634007424184820bc418e42418c7a0b4c12740d1872e1acc1208435087a10ec068832a84830e5437c423b8282052c0a441a986420c5418982be80ff) (q (ReplayFast.packedGroup 6 0x65c129860901c2015c031825481e7017c13e854301e308bc038826881db128411a40e980ee02840e9826a81ab01c428b4093810a03a202cc07100b1012e2ea807700e200fc13e85170096017c0b2807d01aa0c2c04940e9804a175a073c2a5027e0cbc2e040e38156021c28b40a18232028206ec11b0141036608b80a081ab058c05040c785a6028205ec343014102ee1bc80a08173054c05040b382aa028202dc05b0141017e02f80a0815702ec05040a982c20282051c15b0141027e0ae80a0810f02e40504085870e0282040c0f5014101de07980a080e703e4050407181ee0282037c495070101ae24a83ae800b0974002406981ce0012031c11500090176255800480af021c002405588ce02a2010c46502410076118848d02fa015a00bc0170141001e143800480030074000802100ba01bc03585d302fe06cc0be872d014201a436f82cb0b6208842658007064e0c8c103807300aa1a24031866106ca0fc41b08299035101ae037805d0042000439680710102009c1de81410bb20eec042809d043a007c03b865104e208ec03584cf09b2051438b82d5053501de0b6826d047609c40f5407180e20082037c05d00421cb403786cd010101c6396809f014101be39681b30ba601c403b405d80421cb4050800100de0174000802101461cb4050806f011a0dfc1c3866a814702740d6846d03ae010a04fc36500b901be037807182821b0a037c5d3036602740d6846d008608e439680a100ee05fc03782cf0516135c11d80c703d214140eb857f0b06028c06a8459000e068c125857702f2072414b800d00e101de118821f0b1e0b3c266810705160a140a5823b03da072a034c6e700d10006140800106f901a636682bd00de08aa000c09d035a00042368043047212541c880770c421b0c1038073025e01a40f783b9094e07a421983ff01ce075c2c1857708b206d40bb81c680ef1cb405081ad000211b402e838704fa089c046848f036100060d68495003a1cb400080770102042c39680a100ba0d940cf826d0ac6052202ec12504ca09f4003804900b9020604080a080ef188436181b3040e174c039812f07720edc0d380690006131c0f7850909de10cc03b8409053501760928265000e099422681a30a1a02ec10b4001843e1cb4050823102fe020410f823102da11cc085817102fe08cc000872d014202740398563035e1b8c05284950722009c1888393088211fc1f88087094e045404f8245000e068c177868900ba14ba04fc22905060c9c33540818b6208a41938289017901de38b83a1064101c623584a70222115a037c73b020d018610e80270d2203b202bc3ff036901260938266808f0704102404186e2001201bc0dd014100ae34480a080530474050402586fe0282009c0570141003e07d80a0801706ec2a94007845a08bc0038013000a027c117822d000e004c002800b004a057c10d800e804b0ac415a82c10a860a7c03340138016001c117822d002608b4003822f09fe1124148821b002a090c2864013850e150a005c22d000e08bc00584fe801f0a0400c8015058601d2005c00b045e08b4003844908a6003c00e8542801f0a44094850c801708b4003822f0436089c28d80150a86002c00284ab0a2e174c0d3400b845e08b400382270a360ac415a829305821154227849500ce01bc0ae82590a2a05441a3835300ee00a2003c44908a602ec09d800702d606dc0058025002612ac002803704b2011c007802b01d2035c05f82dd0c0900de224845303aa05f40a38582805702ec099800e80270094003813b02d602ec0db800b0026113c09a8380804b00ac003813b02d602ec0db800b05a6073c14f85c4801f0964023828f01d203c400480d306a1001e1168007089e004c03084a703f202ec09d8025009200ac0c183ed04d603ec086800b05be003c14686c1022a01f2007c02b017604ec00980250092113c0308183045a001c25381f907da089c229828f001207cc0fa82af008213cc074800f066e00da030c0bb0276004c0128049005600641c2805782060902024c45506c60474030800a8053071c1f6402580520ffc05d8007002600ac02480050d0e0092014c02500ae04ec015845307fa098c00c8028804b01c401585c90276020401285e8810309642c340718176001c009802b00920e1202bc3f500ae185c038818f0b0d01c6224845307b5015e10d8007002600ac05d804900ae00140388365010101c6116800703f202ec33280e3055d015e00a85c8809308b422784a703f210b402481bb0b91012616882c704ba0abc1c18664805700ac02b83790686002c009804880af004c09d80bb08aa0d8c08e806100160126227806d026a001201dc287035900ae1408381027600840b580bb036e002c009844f02690086140837c8027086c113800700260084015803b027608bc11e80bb03760dc41ba80d90b0e011c15980ea807700542da402b835a0082009c02101b600ac0098004805702ec09d816b036e002c22984a5007600ac08e81130922098c1fe402b850e02ec09d8021000e089c0b581b70016086c015802d00ae0d8403e811f046208cc2d880ab03ed00ee05d813b02d606dc00584a5050e114c038807703860c3415583fd0922103408e84f70bc90086003813b017608bc11380b30092008401d829f000a1ce42c3403b8042) (ReplayFast.packedGroup 6 0x44002800b002e06ec2f44017804a005c092801b0b6a087411980a5003a02ec00980b9008d006e013801a803b003404d8085089203da00dc0db0b4e16ec00ac21d0ac61b342e9862d049a0da420080830036029c11184eb09b205b415382790289002e00880090596087400582cb05b2009400b8185043a064c11980a500be0d9405e80b508920072002c009000a004600c80090022008c047802100da168c2e4821d0029008638385c903060082011c011026212f4165402180ea00fc03b80a105ce077408e4019801200640068021006e014c1a7827d00b6112411780d7056d0086165821d0042002e0c9800a804309f400182cb043a0b640128017097a152c1198369003e029402f824d08020d94106807b0e2d000e02b800d008204fc001804480330024008806d0b92060c0138019011e06ec0c2806a80330034036813105960b6410e8475002a006402585c101ae04bc0884019862203041fc80790df60e6c13d82a7004613c4057817300a9004600480110e720132008c0cf0502079403a804c8013004400480190e5a00042ba80010b760094000802700ae01c400680d70226168c010854100d200cc2e0802d0d7e1c5c052829901f603fc06a80c90126175c28b807301b100b6034811f06ca03bc2eb803100e200342f6800f05920a5c05080d90192050c04480e48043039c083814301e2145a00cc0110002168c10e800d0b9215d400a812503e20064224804902f601d4051808b03710066066807f05320ffc1b7844501210046004805d002215cc0088587002215e40f8821d002a0a0400c827d020a0b3404f80aa8023002401280210b6a06ec008402180120084016803783760132016c0250022182439680370aa602c4080402580ae018c0714021804207f40264021804203d41ff802503e20132012c04d06de04b4108809f01621512010c00d03fe018c026801183e202cc096400980de037c07580ad01aa00b4004866106aa00442d681330b4d004622e839704920c8c06882a70846030a004c00d001215e401080b68013038409080d5015a01c4006872d00120d0401285e1013e096406b86730062014406480110a2900c6032807d01020282004c03d0066096403882fd00c2034c00480c4805b037c07580d5015a00c429f866101621cb4012800f0056086c164823502fa00b407f403181be03ac06a80ad01c203b401c83410e5a02c4012862b02fa003c01580ff059200b6018802d01b903b60758133097a1512075c0df01d602dc06f80eb00e204a42bc40eb80e20034075810902160434148817d053203b407e849306ca0b8c38b80f9006616b207ec0710e360422076c0fd0a7e02c407640fd81fa173c01c40fd807a0c64117811881eb04940f2812b0239034e0ac80d3075603f409c40c5822a031407a4133801a0082097c00d024a008407b412b85ce0732094c03d001a04fc0ba81088223049408440b7816e15ca071c197022102e605c80e30c7900e601c853e824f003c0504061801a17b2001c061000500ce0198002803b00740014125831a000a091c275000504860de8002823f0a0c001411d833a000a08dc1890005046611f8002822f0b1400140d781ae000a08ac4790005044e0e2800282230954001410f8432000a006c00d000504360ed80028217066c0014109836a000a083c20b000504160ec80028207066400140ff84de000a07dc3d9000503e6112800281ef174400140f582de000a077c1cf000503ae375800281c7079c00140d5881a000a066c3df000503260c380028173077c00140ad8826000a03fc3db000501c622c800280d7038c035405f81b200a4038805f00fd01ae01480d900be0352010c1ff0042094c0fd806a8153089c02480ad015201d205ac26904ce003c0e081a0816702cc0754059845e0162034c0a3017201f2023c069008d021604280a300930334024807c80b7023c0668049007e01f402d830b0e01026604e853a810b033402480b50051000e001861703e2000c30b81bb0132000404240998b8a000c30b8019010a000c30b836f0132153c122810f042205f41ff8583025a079405480b3049e074204cc27d013e026406440e9803202ae03a80e904bd021604e854f011e09f404c80c9010a160a04cc09901561432064c0d9005201c407a4085817602f4297826103821434135805f00ee03ba001c0030b8a0004001803b0b89000e14f872d000616c401a858280070874273800280430fdc1fa81fe8007017414f80f701c2153c0138583043a0a0411982310ba6007c052817f00060b3c07c84db06ca00940428021029a14bc06483f106f60afc15c830308120c8c1048499086503e612c809f01b201dc0c040f7843a139c2a7809f048e160a07ac05f0a1903ae054807c819b01dc13440b580b601f204dc05f015600a204bc71f0b69013602682d880c3111c18c80d7052901362f486170b0e00cc3048053019a16d423080f5069e087404b85c900da015c11980a5016a023c03080eb0402082a019c0330099025e02980cd0b6a0d3c12c8169013606ac04b80bf01fe0dac38581870a8503d62f485870c2e03dc16c800d04a6182402980cd0b6a000407a80e10b92015c12c816706621cb41b580090406021c39440f78bd2161c0ca8197012a16d416c80530002172412c816708e602fc38140f5801a))) (q (q (ReplayFast.packedGroup 3 0x7c400281bb050202a2003c06d000e003c35485c8801f001c00286a90011001e003809d0261001e06f8005000e002601a8586800f033c03681bb01d100160048005001e001a001c0cb0005003e0048005002201b42ba806d0b7604f410e862700e2003406b8113018e03bc033800f005d0046004829f0009002e05e866a800b00140f88096800b002400280110016161c013809d0aea00542b94011800a0044005c005001606ec2c3400b8012033c140800b01d216d2005c009002e033c07984bd0aa6002c009811700b2048a00bc0cf050203a2008c06d0ae9002e079809b024e00a40438543037e046a002c0090032) (ReplayFast.packedGroup 2 0x75c00381f10b0d001e002800303ae0024003804d03ae10041b4824d0376029c00f858f04660294113808d0056002c0424007800215d2001c2d7000e00140078099004e013c0068095021e000c15282570df602fc128844901ae0f22007c00905b2001400085750a82025408184308013003c0048004801f)) (q (ReplayFast.packedGroup 1 0x75c0018575000200ea004c005000e000c038804f001a089c3a6833a800f000c002804f008602c41138119061e0c9414c86a502fa03fa001c0050006) (ReplayFast.packedGroup 0 0x48005000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2368561 : (runProg 5 (evenMask 217) (s2368561,get4 s2368561 0) p2368561).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h3 h26 h28 h30 h33 h42 h44 h52 h56 h58 h60 h64 h90 h93 h94 h95 h106 h125 h128 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u51 := (R u60 (R u56 (R u52 Z2652 52) 56) 60)
  have u50 := (R u60 (R u56 (R u52 Z2658 52) 56) 60)
  have u36 := (R u60 (R u56 (R u52 Z2664 52) 56) 60)
  have u20 := (R u60 (R u56 (R u52 Z2665 52) 56) 60)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2368561 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1184,(R u56 Z2755 56),Z4131⟩,⟨(R u7 Z339 7),Z1606,Z3158,(R u7 Z339 7)⟩,⟨(R Z647 u69 69),Z2011,Z3670,(R Z647 u69 69)⟩,⟨(R u26 Z881 26),Z2369,(R Z3992 u20 20),(R u26 Z881 26)⟩⟩,⟨⟨(R u65 Z62 65),(R u57 (R u26 Z1245 26) 57),Z2806,(R u65 Z62 65)⟩,⟨(R u65 Z431 65),Z1754,(R (R Z3235 u64 64) u191 191),(R u65 Z431 65)⟩,⟨(R u7 Z710 7),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3906,(R u7 Z710 7)⟩,⟨Z958,Z2408,Z4016,Z958⟩⟩,⟨⟨Z178,(R (R Z1364 u28 28) u155 155),(R (R (R u57 Z2929 57) u58 58) u185 185),Z178⟩,⟨Z503,(R u101 Z1889 101),Z3322,Z503⟩,⟨Z768,Z2219,Z3945,Z768⟩,⟨(R u93 Z1058 93),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4071,(R u93 Z1058 93)⟩⟩,⟨⟨Z291,(R (R Z1446 u90 90) u124 124),(R u60 (R u57 Z3003 57) 60),Z291⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u101 Z1934 101),Z3488,(R (R (R Z570 u28 28) u44 44) u140 140)⟩,⟨Z798,(R u101 Z2320 101),(R Z3968 u36 36),Z798⟩,⟨(R Z1124 u94 94),Z2592,(R Z4106 u36 36),(R Z1124 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u56 Z1198 56),(R u56 Z2769 56),Z4145⟩,⟨(R u71 Z363 71),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R u71 Z363 71)⟩,⟨Z682,Z2050,Z3754,Z682⟩,⟨Z897,(R Z2376 u106 106),(R Z3998 u20 20),Z897⟩⟩,⟨⟨(R u65 Z66 65),(R u121 Z1276 121),Z2843,(R u65 Z66 65)⟩,⟨(R u42 Z444 42),Z1799,(R u128 Z3293 128),(R u42 Z444 42)⟩,⟨(R u7 Z720 7),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3919,(R u7 Z720 7)⟩,⟨Z969,Z2420,Z4039,Z969⟩⟩,⟨⟨Z182,(R Z1389 u95 95),(R u121 Z2934 121),Z182⟩,⟨(R Z515 u3 3),(R u101 Z1895 101),Z3328,(R Z515 u3 3)⟩,⟨Z777,Z2254,Z3950,Z777⟩,⟨Z1076,(R u128 Z2473 128),Z4077,Z1076⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R u121 Z3036 121),(R u7 Z315 7)⟩,⟨Z593,(R u101 Z1939 101),Z3632,Z593⟩,⟨Z803,(R u42 Z2335 42),(R Z3974 u50 50),Z803⟩,⟨Z1129,(R Z2643 u116 116),(R Z4112 u36 36),Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1213,Z2788,Z4151⟩,⟨(R u71 Z370 71),(R u101 (R u65 Z1692 65) 101),(R u128 Z3198 128),(R u71 Z370 71)⟩,⟨Z696,(R u57 (R u42 Z2067 42) 57),Z3854,Z696⟩,⟨Z909,Z2382,(R Z4005 u36 36),Z909⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R Z2856 u120 120),(R u65 Z70 65)⟩,⟨(R u42 (R u26 Z456 26) 42),(R Z1867 u116 116),(R u128 (R (R Z3311 u120 120) u124 124) 128),(R u42 (R u26 Z456 26) 42)⟩,⟨(R Z728 u143 143),Z2197,(R Z3928 u50 50),(R Z728 u143 143)⟩,⟨(R Z1018 u116 116),Z2430,(R Z4044 u50 50),(R Z1018 u116 116)⟩⟩,⟨⟨Z186,(R Z1393 u95 95),(R u121 Z2942 121),Z186⟩,⟨Z525,(R u101 Z1901 101),Z3384,Z525⟩,⟨Z782,(R (R Z2270 u106 106) u124 124),(R Z3955 u51 51),Z782⟩,⟨Z1103,(R u121 Z2516 121),Z4088,Z1103⟩⟩,⟨⟨(R u71 Z321 71),Z1558,(R u121 Z3040 121),(R u71 Z321 71)⟩,⟨Z598,(R u37 (R u7 Z1962 7) 37),Z3644,Z598⟩,⟨(R u1 Z821 1),(R u42 Z2342 42),(R Z3980 u20 20),(R u1 Z821 1)⟩,⟨(R u71 Z1158 71),Z2700,Z4119,(R u71 Z1158 71)⟩⟩⟩,⟨⟨⟨Z35,Z1225,Z2799,(R Z4157 u50 50)⟩,⟨(R u65 Z418 65),Z1712,Z3231,(R u65 Z418 65)⟩,⟨(R Z702 u94 94),(R u121 Z2106 121),Z3896,(R Z702 u94 94)⟩,⟨Z947,Z2392,Z4010,Z947⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1341,(R u57 Z2922 57),(R u71 (R u65 Z125 65) 71)⟩,⟨Z467,(R u37 Z1873 37),Z3317,Z467⟩,⟨(R Z754 u95 95),Z2209,Z3939,(R Z754 u95 95)⟩,⟨(R Z1022 u116 116),Z2444,Z4066,(R Z1022 u116 116)⟩⟩,⟨⟨Z285,Z1437,(R u121 Z2977 121),Z285⟩,⟨Z545,(R u37 Z1911 37),Z3425,Z545⟩,⟨Z790,(R u101 Z2304 101),Z3961,Z790⟩,⟨Z1109,(R Z2588 u116 116),Z4100,Z1109⟩⟩,⟨⟨(R u71 Z331 71),Z1563,(R u57 Z3111 57),(R u71 Z331 71)⟩,⟨Z632,(R u101 (R u71 Z1988 71) 101),Z3663,Z632⟩,⟨(R u65 Z849 65),Z2353,(R (R Z3987 u20 20) u36 36),(R u65 Z849 65)⟩,⟨(R u71 Z1171 71),(R u101 Z2736 101),(R Z4123 u51 51),(R u71 Z1171 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u56 Z1191 56),Z2762,Z4140⟩,⟨(R u7 Z342 7),Z1614,Z3166,(R u7 Z342 7)⟩,⟨Z652,(R u56 Z2025 56),Z3742,Z652⟩,⟨(R (R Z887 u20 20) u50 50),Z2370,(R (R Z3993 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩⟩,⟨⟨(R u65 Z63 65),(R u57 Z1250 57),(R u56 Z2808 56),(R u65 Z63 65)⟩,⟨Z436,(R Z1760 u106 106),(R (R Z3236 u64 64) u191 191),Z436⟩,⟨(R u7 Z713 7),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z3910,(R u7 Z713 7)⟩,⟨Z961,Z2411,Z4035,Z961⟩⟩,⟨⟨Z179,(R (R Z1365 u28 28) u155 155),(R u121 Z2930 121),Z179⟩,⟨Z509,(R u101 Z1890 101),Z3323,Z509⟩,⟨Z770,Z2220,Z3947,Z770⟩,⟨(R u93 Z1064 93),(R u128 Z2464 128),Z4072,(R u93 Z1064 93)⟩⟩,⟨⟨Z293,(R u93 Z1490 93),(R u57 Z3011 57),Z293⟩,⟨Z575,(R u101 Z1936 101),Z3491,Z575⟩,⟨Z799,(R Z2325 u125 125),Z3970,Z799⟩,⟨(R Z1126 u94 94),(R Z2593 u116 116),(R Z4107 u36 36),(R Z1126 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u56 Z1202 56),Z2773,Z4146⟩,⟨(R u71 Z365 71),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R Z3183 u30 30) u58 58) u190 190),(R u71 Z365 71)⟩,⟨Z685,Z2055,Z3756,Z685⟩,⟨Z902,(R Z2378 u106 106),Z4000,Z902⟩⟩,⟨⟨(R u65 Z67 65),(R u121 Z1277 121),Z2845,(R u65 Z67 65)⟩,⟨(R u42 (R u26 Z450 26) 42),Z1817,(R u128 Z3294 128),(R u42 (R u26 Z450 26) 42)⟩,⟨(R u7 Z722 7),(R (R Z2191 u44 44) u171 171),Z3920,(R u7 Z722 7)⟩,⟨Z1002,Z2421,Z4040,Z1002⟩⟩,⟨⟨Z183,(R Z1390 u95 95),(R u121 Z2936 121),Z183⟩,⟨Z520,(R u101 Z1896 101),Z3372,Z520⟩,⟨Z778,Z2256,Z3952,Z778⟩,⟨(R (R Z1097 u30 30) u150 150),(R u128 Z2475 128),Z4078,(R (R Z1097 u30 30) u150 150)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R u121 Z3037 121),(R u7 Z316 7)⟩,⟨Z594,(R u101 Z1940 101),Z3633,Z594⟩,⟨Z811,Z2339,(R Z3975 u51 51),Z811⟩,⟨(R u7 Z1135 7),(R Z2644 u116 116),Z4116,(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1219,Z2796,Z4152⟩,⟨Z386,(R u101 (R u65 Z1698 65) 101),(R (R Z3209 u94 94) u125 125),Z386⟩,⟨(R Z699 u94 94),(R u57 (R u42 Z2070 42) 57),Z3866,(R Z699 u94 94)⟩,⟨(R Z914 u90 90),Z2383,Z4006,(R Z914 u90 90)⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R (R (R u56 Z2883 56) u64 64) u184 184),(R u65 Z71 65)⟩,⟨(R u26 Z457 26),(R Z1868 u116 116),(R u128 (R (R Z3312 u120 120) u124 124) 128),(R u26 Z457 26)⟩,⟨(R u71 Z742 71),Z2201,(R Z3930 u51 51),(R u71 Z742 71)⟩,⟨(R Z1019 u116 116),Z2432,(R Z4045 u51 51),(R Z1019 u116 116)⟩⟩,⟨⟨Z187,Z1425,(R u121 Z2943 121),Z187⟩,⟨Z526,(R u101 (R Z1904 u69 69) 101),Z3385,Z526⟩,⟨Z785,(R (R Z2275 u106 106) u124 124),Z3958,Z785⟩,⟨Z1105,(R u121 Z2519 121),Z4090,Z1105⟩⟩,⟨⟨(R u71 Z322 71),Z1559,(R u121 Z3041 121),(R u71 Z322 71)⟩,⟨(R u93 Z628 93),(R u37 (R u7 Z1971 7) 37),Z3645,(R u93 Z628 93)⟩,⟨(R u1 Z827 1),(R u42 Z2346 42),(R Z3982 u20 20),(R u1 Z827 1)⟩,⟨(R u71 Z1161 71),(R u37 Z2712 37),(R Z4120 u50 50),(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1235,(R Z2800 u120 120),(R Z4160 u51 51)⟩,⟨(R u65 Z421 65),(R (R (R Z1735 u33 33) u36 36) u50 50),(R (R Z3232 u64 64) u191 191),(R u65 Z421 65)⟩,⟨(R Z703 u94 94),(R u121 Z2109 121),Z3898,(R Z703 u94 94)⟩,⟨Z948,Z2401,(R Z4011 u50 50),Z948⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1353,(R u57 Z2924 57),(R u71 (R u65 Z126 65) 71)⟩,⟨Z477,(R u37 Z1879 37),Z3318,Z477⟩,⟨Z758,Z2214,(R Z3940 u20 20),Z758⟩,⟨Z1023,(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z4067 u36 36),Z1023⟩⟩,⟨⟨Z287,(R (R Z1442 u90 90) u124 124),Z2999,Z287⟩,⟨Z546,(R u37 Z1915 37),Z3427,Z546⟩,⟨Z795,(R u101 Z2307 101),Z3963,Z795⟩,⟨Z1112,(R Z2589 u116 116),Z4102,Z1112⟩⟩,⟨⟨(R u71 Z332 71),Z1571,(R u57 Z3116 57),(R u71 Z332 71)⟩,⟨(R u93 Z635 93),(R u101 (R u71 Z1997 71) 101),Z3665,(R u93 Z635 93)⟩,⟨Z859,Z2358,(R Z3988 u20 20),Z859⟩,⟨(R u71 Z1174 71),(R u101 Z2742 101),Z4128,(R u71 Z1174 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1196,(R u56 Z2767 56),(R Z4141 u50 50)⟩,⟨(R u7 Z343 7),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u7 Z343 7)⟩,⟨Z679,(R u56 Z2031 56),Z3746,Z679⟩,⟨Z891,Z2371,(R (R Z3994 u20 20) u51 51),Z891⟩⟩,⟨⟨(R u65 Z64 65),(R u57 Z1251 57),(R u56 Z2815 56),(R u65 Z64 65)⟩,⟨Z440,Z1765,(R u128 Z3245 128),Z440⟩,⟨(R u7 Z714 7),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3914,(R u7 Z714 7)⟩,⟨Z964,Z2414,Z4037,Z964⟩⟩,⟨⟨Z180,(R (R Z1366 u28 28) u155 155),(R u121 Z2932 121),Z180⟩,⟨Z512,(R u101 Z1891 101),Z3324,Z512⟩,⟨Z772,Z2221,(R Z3948 u36 36),Z772⟩,⟨(R u93 Z1067 93),(R u128 Z2467 128),(R Z4073 u50 50),(R u93 Z1067 93)⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R u93 Z1494 93) u94 94) u95 95),(R u57 Z3012 57),(R Z296 u69 69)⟩,⟨Z586,(R u101 Z1937 101),Z3610,Z586⟩,⟨Z800,Z2329,Z3972,Z800⟩,⟨(R Z1127 u94 94),(R Z2641 u116 116),(R (R Z4108 u36 36) u50 50),(R Z1127 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1209,Z2784,(R Z4147 u50 50)⟩,⟨(R u71 Z366 71),(R u128 Z1650 128),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R u71 Z366 71)⟩,⟨Z687,(R Z2061 u120 120),Z3823,Z687⟩,⟨Z903,(R Z2380 u106 106),Z4002,Z903⟩⟩,⟨⟨(R u65 Z68 65),(R u121 (R u93 Z1279 93) 121),Z2847,(R u65 Z68 65)⟩,⟨(R u42 Z453 42),(R Z1865 u116 116),(R u128 Z3300 128),(R u42 Z453 42)⟩,⟨(R u7 Z723 7),(R (R Z2193 u44 44) u171 171),Z3924,(R u7 Z723 7)⟩,⟨Z1004,Z2427,Z4042,Z1004⟩⟩,⟨⟨Z184,Z1391,(R u121 Z2937 121),Z184⟩,⟨Z522,(R u101 Z1898 101),Z3375,Z522⟩,⟨Z779,Z2258,Z3953,Z779⟩,⟨(R (R Z1098 u30 30) u150 150),(R u128 Z2480 128),(R Z4080 u36 36),(R (R Z1098 u30 30) u150 150)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R (R u93 Z1498 93) u94 94) u125 125),(R u121 Z3038 121),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z595,Z1957,Z3635,Z595⟩,⟨(R u1 Z814 1),(R u42 Z2340 42),Z3978,(R u1 Z814 1)⟩,⟨(R u7 Z1143 7),(R Z2645 u116 116),Z4117,(R u7 Z1143 7)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1220,Z2797,(R (R Z4153 u50 50) u51 51)⟩,⟨(R u1 Z389 1),(R u101 (R u65 Z1703 65) 101),Z3211,(R u1 Z389 1)⟩,⟨Z700,(R u57 (R u42 Z2074 42) 57),Z3868,Z700⟩,⟨Z917,Z2385,Z4007,Z917⟩⟩,⟨⟨Z87,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R u57 Z2919 57),Z87⟩,⟨(R u42 (R u26 Z459 26) 42),(R Z1869 u116 116),(R u128 (R (R Z3315 u120 120) u124 124) 128),(R u42 (R u26 Z459 26) 42)⟩,⟨(R u71 Z746 71),Z2203,Z3936,(R u71 Z746 71)⟩,⟨(R Z1020 u116 116),Z2435,Z4048,(R Z1020 u116 116)⟩⟩,⟨⟨(R Z269 u5 5),Z1426,(R u121 Z2944 121),(R Z269 u5 5)⟩,⟨Z529,(R u37 Z1906 37),Z3386,Z529⟩,⟨Z787,Z2276,Z3959,Z787⟩,⟨Z1106,(R u121 Z2525 121),(R Z4092 u50 50),Z1106⟩⟩,⟨⟨(R u71 Z327 71),Z1560,(R u57 Z3106 57),(R u71 Z327 71)⟩,⟨Z629,(R u37 (R u7 Z1973 7) 37),Z3651,Z629⟩,⟨(R u65 Z840 65),(R u42 Z2348 42),(R Z3984 u20 20),(R u65 Z840 65)⟩,⟨(R u71 Z1165 71),(R u101 Z2729 101),(R Z4121 u50 50),(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u57 (R u26 Z1239 26) 57),(R Z2801 u120 120),(R Z4161 u51 51)⟩,⟨(R u65 Z424 65),Z1750,(R (R Z3233 u64 64) u191 191),(R u65 Z424 65)⟩,⟨(R Z704 u94 94),(R Z2112 u106 106),(R Z3900 u20 20),(R Z704 u94 94)⟩,⟨Z950,Z2404,(R Z4012 u51 51),Z950⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1362 u28 28) u155 155),(R u57 Z2925 57),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z490 u90 90) u106 106),(R u37 Z1880 37),Z3319,(R (R Z490 u90 90) u106 106)⟩,⟨Z761,Z2217,Z3941,Z761⟩,⟨(R u93 Z1051 93),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4068,(R u93 Z1051 93)⟩⟩,⟨⟨Z288,(R (R Z1443 u90 90) u124 124),(R u60 (R u57 Z3000 57) 60),Z288⟩,⟨(R (R Z568 u44 44) u140 140),(R u101 Z1932 101),Z3430,(R (R Z568 u44 44) u140 140)⟩,⟨Z796,(R u101 Z2311 101),Z3965,Z796⟩,⟨Z1118,(R Z2590 u116 116),(R Z4103 u36 36),Z1118⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1572,(R u57 Z3117 57),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u93 Z641 93),(R u101 (R u71 Z1999 71) 101),Z3666,(R u93 Z641 93)⟩,⟨Z864,Z2359,(R Z3989 u20 20),Z864⟩,⟨(R Z1177 u95 95),(R Z2748 u125 125),Z4129,(R Z1177 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u56 Z1197 56),(R u56 Z2768 56),(R Z4142 u51 51)⟩,⟨(R u7 Z344 7),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R u7 Z344 7)⟩,⟨Z680,Z2048,Z3752,Z680⟩,⟨Z894,Z2375,(R Z3997 u20 20),Z894⟩⟩,⟨⟨(R u65 Z65 65),(R u121 (R u93 Z1274 93) 121),(R Z2832 u51 51),(R u65 Z65 65)⟩,⟨(R u26 Z443 26),(R (R (R (R Z1788 u3 3) u33 33) u36 36) u51 51),(R (R Z3263 u95 95) u125 125),(R u26 Z443 26)⟩,⟨(R u7 Z716 7),(R (R (R u42 Z2142 42) u58 58) u170 170),(R Z3916 u36 36),(R u7 Z716 7)⟩,⟨Z966,Z2418,(R Z4038 u36 36),Z966⟩⟩,⟨⟨Z181,(R Z1388 u95 95),(R u121 Z2933 121),Z181⟩,⟨(R Z514 u3 3),(R u101 Z1892 101),Z3327,(R Z514 u3 3)⟩,⟨Z775,Z2222,Z3949,Z775⟩,⟨(R Z1072 u69 69),(R u128 Z2469 128),(R Z4074 u51 51),(R Z1072 u69 69)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R u57 Z3015 57),(R u7 Z306 7)⟩,⟨Z588,(R u101 Z1938 101),Z3613,Z588⟩,⟨Z801,(R u42 Z2330 42),Z3973,Z801⟩,⟨(R Z1128 u94 94),(R Z2642 u116 116),(R (R Z4109 u36 36) u51 51),(R Z1128 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1210,Z2786,(R Z4148 u51 51)⟩,⟨(R u71 Z368 71),(R (R Z1653 u94 94) u95 95),(R u128 Z3196 128),(R u71 Z368 71)⟩,⟨Z691,Z2064,Z3824,Z691⟩,⟨Z906,(R Z2381 u106 106),Z4004,Z906⟩⟩,⟨⟨(R u65 Z69 65),(R u121 (R u93 Z1280 93) 121),Z2850,(R u65 Z69 65)⟩,⟨(R u42 Z455 42),Z1866,(R u128 Z3306 128),(R u42 Z455 42)⟩,⟨(R u7 Z725 7),(R (R Z2194 u44 44) u171 171),Z3926,(R u7 Z725 7)⟩,⟨Z1017,Z2429,Z4043,Z1017⟩⟩,⟨⟨Z185,(R Z1392 u95 95),(R u121 Z2938 121),Z185⟩,⟨Z523,(R u101 Z1899 101),Z3382,Z523⟩,⟨Z780,Z2267,(R Z3954 u50 50),Z780⟩,⟨(R (R Z1100 u30 30) u150 150),Z2483,Z4084,(R (R Z1100 u30 30) u150 150)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R u93 Z1499 93) u95 95) u125 125),(R u121 Z3039 121),(R u71 Z320 71)⟩,⟨Z597,Z1958,Z3641,Z597⟩,⟨(R u1 Z819 1),(R u42 Z2341 42),Z3979,(R u1 Z819 1)⟩,⟨(R u7 Z1149 7),Z2646,Z4118,(R u7 Z1149 7)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1222,Z2798,(R Z4156 u50 50)⟩,⟨(R u65 Z415 65),(R u101 (R u65 Z1704 65) 101),Z3226,(R u65 Z415 65)⟩,⟨(R Z701 u94 94),(R u121 Z2102 121),Z3870,(R Z701 u94 94)⟩,⟨Z945,Z2388,Z4009,Z945⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R u57 Z2920 57),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u42 (R u26 Z460 26) 42),(R Z1870 u116 116),(R u128 (R (R Z3316 u120 120) u124 124) 128),(R u42 (R u26 Z460 26) 42)⟩,⟨(R u71 Z749 71),Z2205,Z3938,(R u71 Z749 71)⟩,⟨(R Z1021 u116 116),Z2439,Z4049,(R Z1021 u116 116)⟩⟩,⟨⟨Z284,Z1428,(R (R u121 Z2945 121) u125 125),Z284⟩,⟨Z535,(R u37 Z1910 37),Z3424,Z535⟩,⟨Z788,(R u37 Z2278 37),(R Z3960 u20 20),Z788⟩,⟨Z1108,(R u121 Z2529 121),(R Z4094 u51 51),Z1108⟩⟩,⟨⟨(R u71 Z330 71),Z1562,(R u57 Z3110 57),(R u71 Z330 71)⟩,⟨(R u93 Z631 93),(R u37 (R u7 Z1974 7) 37),Z3661,(R u93 Z631 93)⟩,⟨(R u65 Z843 65),Z2349,(R Z3986 u20 20),(R u65 Z843 65)⟩,⟨(R u71 Z1167 71),(R u101 Z2732 101),(R Z4122 u51 51),(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u57 (R u26 Z1244 26) 57),(R Z2805 u120 120),Z4167⟩,⟨(R u65 Z428 65),Z1751,(R (R Z3234 u64 64) u191 191),(R u65 Z428 65)⟩,⟨Z705,(R u42 Z2124 42),Z3902,Z705⟩,⟨Z952,Z2406,Z4015,Z952⟩⟩,⟨⟨Z141,(R (R Z1363 u28 28) u155 155),(R u57 Z2928 57),Z141⟩,⟨Z493,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z3321,Z493⟩,⟨Z764,Z2218,Z3943,Z764⟩,⟨(R u93 Z1054 93),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4069,(R u93 Z1054 93)⟩⟩,⟨⟨Z290,(R (R Z1444 u90 90) u124 124),(R u60 (R u57 Z3002 57) 60),Z290⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u101 Z1933 101),Z3469,(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨Z797,(R u101 Z2317 101),Z3967,Z797⟩,⟨(R Z1123 u94 94),(R Z2591 u116 116),(R Z4104 u36 36),(R Z1123 u94 94)⟩⟩,⟨⟨Z334,(R Z1579 u29 29),(R Z3129 u29 29),Z334⟩,⟨(R u93 Z644 93),(R u101 (R u71 Z2000 71) 101),Z3668,(R u93 Z644 93)⟩,⟨(R u26 Z869 26),Z2365,(R Z3991 u20 20),(R u26 Z869 26)⟩,⟨Z1182,Z2753,Z4130,Z1182⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2368561 ok2368561)
