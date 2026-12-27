import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2477828 : Store4 := (node (node (node (node (node (lf 17314365458) (lf 15101305051) (lf 17314365458) (lf 17314365458)) (node (lf 6375596055) (lf 128108608659625) (lf 6375596055) (lf 6375596055)) (node (lf 16040452263) (lf 140754468831452) (lf 16040452263) (lf 16040452263)) (node (lf 56630687899719) (lf 3252619) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 110511187435657) (lf 140202699612375) (lf 110511187435657) (lf 110511187435657)) (node (lf 15100813471) (lf 8389501005) (lf 15100813471) (lf 15100813471)) (node (lf 4093943829) (lf 141304359002337) (lf 4093943829) (lf 4093943829)) (node (lf 5436448837) (lf 1835104) (lf 5436448837) (lf 5436448837))) (node (node (lf 1677893651) (lf 55531981545509) (lf 1677893651) (lf 1677893651)) (node (lf 6778331173) (lf 140203773485287) (lf 6778331173) (lf 6778331173)) (node (lf 69823350956079) (lf 3162383) (lf 69823350956079) (lf 69823350956079)) (node (lf 679955) (lf 139653010145376) (lf 679955) (lf 679955))) (node (node (lf 7969714099905612644488) (lf 127558852591782) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 15772016811) (lf 974951) (lf 15772016811) (lf 15772016811)) (node (lf 35738289045536) (lf 3350935) (lf 35738289045536) (lf 35738289045536)) (lf 119311441666201))) (node (node (node (lf 1351829) (lf 16980386013) (lf 1351829) (lf 1351829)) (node (lf 1318945) (lf 128108407095464) (lf 1318945) (lf 1318945)) (node (lf 4362477615) (lf 140754468831452) (lf 4362477615) (lf 4362477615)) (node (lf 1646665) (lf 1245208) (lf 1646665) (lf 1646665))) (node (node (lf 1433745) (lf 53332622934096) (lf 1433745) (lf 1433745)) (node (lf 12953329817) (lf 15906726117) (lf 12953329817) (lf 12953329817)) (node (lf 4026826772) (lf 141304291885280) (lf 4026826772) (lf 4026826772)) (node (lf 14027432133) (lf 2080894) (lf 14027432133) (lf 14027432133))) (node (node (lf 1237015) (lf 468429893160960036) (lf 1237015) (lf 1237015)) (node (lf 1324114368627269666) (lf 60480388137040) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 12953575583) (lf 3326223) (lf 12953575583) (lf 12953575583)) (lf 6174687300)) (node (node (lf 1302683) (lf 7047274569) (lf 1302683) (lf 1302683)) (node (lf 11812552868) (lf 8523849851) (lf 11812552868) (lf 11812552868)) (node (lf 141300197630113) (lf 3227975) (lf 141300197630113) (lf 141300197630113)) (lf 4501428942933745877018))) (node (node (node (lf 22541666230281) (lf 69825498701915) (lf 22541666230281) (lf 22541666230281)) (node (lf 35736342700049) (lf 15906726059) (lf 35736342700049) (lf 35736342700049)) (node (lf 11215908654132681310224) (lf 572024230805094462) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 468418346611146760) (lf 125354526933016) (lf 468418346611146760) (lf 468418346611146760))) (node (node (lf 5435957257) (lf 141302345490653) (lf 5435957257) (lf 5435957257)) (node (lf 15101075617) (lf 15906676941) (lf 15101075617) (lf 15101075617)) (node (lf 12416516248) (lf 3195139) (lf 12416516248) (lf 12416516248)) (node (lf 6510223437) (lf 125357211287616) (lf 6510223437) (lf 6510223437))) (node (node (lf 118208171548823) (lf 129757741613220) (lf 118208171548823) (lf 118208171548823)) (node (lf 1384489) (lf 1007735) (lf 1384489) (lf 1384489)) (node (lf 17114325167) (lf 3326231) (lf 17114325167) (lf 17114325167)) (lf 1761367)) (node (node (lf 120957017735316) (lf 7047258185) (lf 120957017735316) (lf 120957017735316)) (node (lf 15839133860) (lf 8523833435) (lf 15839133860) (lf 15839133860)) (node (lf 9445602264933327044768) (lf 3244363) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 6510321755))) (node (node (node (lf 10268844169) (lf 12913153249393756520478) (lf 10268844169) (lf 10268844169)) (node (lf 10625612834976808763408) (lf 8389501035) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 12953460905) (lf 140754603065566) (lf 12953460905) (lf 12953460905)) (node (lf 8560262142083443753096) (lf 125355600674856) (lf 8560262142083443753096) (lf 8560262142083443753096))) (node (node (lf 936845490254913672) (lf 9445746397715736690848) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 2617548835) (lf 7449960495) (lf 2617548835) (lf 2617548835)) (node (lf 12752076954) (lf 3326211) (lf 12752076954) (lf 12752076954)) (node (lf 123159329734856) (lf 138551887888456) (lf 123159329734856) (lf 123159329734856))) (node (node (lf 13745371906056) (lf 61029808136231) (lf 13745371906056) (lf 13745371906056)) (node (lf 8560118005452542083208) (lf 1007699) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 35738356260897) (lf 3178801) (lf 35738356260897) (lf 35738356260897)) (lf 122060287959238)) (node (node (lf 2214846487) (lf 860201) (lf 2214846487) (lf 2214846487)) (node (lf 7449468967) (lf 68727664902204) (lf 7449468967) (lf 7449468967)) (node (lf 6778593349) (lf 3277149) (lf 6778593349) (lf 6778593349)) (lf 8389402717)))) (node (node (node (node (lf 1220745) (lf 16980353243) (lf 1220745) (lf 1220745)) (node (lf 6375858207) (lf 128108608430249) (lf 6375858207) (lf 6375858207)) (node (lf 8781505959783715651750) (lf 17181941996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 179227241021511) (lf 3187075) (lf 179227241021511) (lf 179227241021511))) (node (node (lf 110512261177481) (lf 140202699579551) (lf 110512261177481) (lf 110512261177481)) (node (lf 106113677910169) (lf 68726792429645) (lf 106113677910169) (lf 106113677910169)) (node (lf 491556) (lf 141304359002305) (lf 491556) (lf 491556)) (node (lf 6241787981) (lf 1867876) (lf 6241787981) (lf 6241787981))) (node (node (lf 172051) (lf 59930162274341) (lf 172051) (lf 172051)) (node (lf 1384613) (lf 140203773485231) (lf 1384613) (lf 1384613)) (node (lf 69823350956063) (lf 3211535) (lf 69823350956063) (lf 69823350956063)) (node (lf 6241804357) (lf 138553766936676) (lf 6241804357) (lf 6241804357))) (node (node (lf 7969822186296669536392) (lf 130857387475110) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11879669925) (lf 974935) (lf 11879669925) (lf 11879669925)) (node (lf 35738154827808) (lf 3178821) (lf 35738154827808) (lf 35738154827808)) (lf 123709622395033))) (node (node (node (lf 1613973) (lf 16980353229) (lf 1613973) (lf 1613973)) (node (lf 35736342749209) (lf 1925227) (lf 35736342749209) (lf 35736342749209)) (node (lf 35737416572945) (lf 2089087) (lf 35737416572945) (lf 35737416572945)) (node (lf 468418346611163204) (lf 105563317338136) (lf 468418346611163204) (lf 468418346611163204))) (node (node (lf 11678236816) (lf 53332622934048) (lf 11678236816) (lf 11678236816)) (node (lf 15100813465) (lf 16980484331) (lf 15100813465) (lf 15100813465)) (node (lf 106115288604825) (lf 141304291655872) (lf 106115288604825) (lf 106115288604825)) (node (lf 14832771277) (lf 109964048269376) (lf 14832771277) (lf 14832771277))) (node (node (lf 47830836387863) (lf 486445941139210276) (lf 47830836387863) (lf 47830836387863)) (node (lf 127005338443943) (lf 60480388137008) (lf 127005338443943) (lf 127005338443943)) (node (lf 17114341567) (lf 3211543) (lf 17114341567) (lf 17114341567)) (lf 6174687252)) (node (node (lf 1794203) (lf 7047274537) (lf 1794203) (lf 1794203)) (node (lf 129754184630436) (lf 8389615723) (lf 129754184630436) (lf 129754184630436)) (node (lf 869299194036617376) (lf 3342663) (lf 869299194036617376) (lf 869299194036617376)) (lf 14832853147))) (node (node (node (lf 40134926082057) (lf 69825498701911) (lf 40134926082057) (lf 40134926082057)) (node (lf 53328528744465) (lf 130857723322538) (lf 53328528744465) (lf 53328528744465)) (node (lf 11879702697) (lf 572024230804963390) (lf 11879702697) (lf 11879702697)) (node (lf 7969930299079227113608) (lf 138548666662936) (lf 7969930299079227113608) (lf 7969930299079227113608))) (node (node (lf 3288604689) (lf 141302345474265) (lf 3288604689) (lf 3288604689)) (node (lf 106113677861009) (lf 16980484301) (lf 106113677861009) (lf 106113677861009)) (node (lf 1564827) (lf 3227907) (lf 1564827) (lf 1564827)) (node (lf 6510223433) (lf 126456722931776) (lf 6510223433) (lf 6510223433))) (node (node (lf 14362591383) (lf 1062977070777794724) (lf 14362591383) (lf 14362591383)) (node (lf 468400752277372936) (lf 974947) (lf 468400752277372936) (lf 468400752277372936)) (node (lf 17114325151) (lf 3195163) (lf 17114325151) (lf 17114325151)) (lf 531476438915366982)) (node (node (lf 14765260954) (lf 7047258153) (lf 14765260954) (lf 14765260954)) (node (lf 3288719399) (lf 2072701) (lf 3288719399) (lf 3288719399)) (node (lf 1153027619828400288) (lf 3260747) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 68725987057755))) (node (node (node (lf 11342585993) (lf 12913288357382577635358) (lf 11342585993) (lf 11342585993)) (node (lf 10625756950164884619280) (lf 68726792478821) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 11879653521) (lf 140754603065534) (lf 11879653521) (lf 11879653521)) (node (lf 181426532859980) (lf 1572928) (lf 181426532859980) (lf 181426532859980))) (node (node (lf 1543675923) (lf 7181475939) (lf 1543675923) (lf 1543675923)) (node (lf 1351717) (lf 8523735143) (lf 1351717) (lf 1351717)) (node (lf 8389140541) (lf 3350935) (lf 8389140541) (lf 8389140541)) (node (lf 114912656949392) (lf 139651399532616) (lf 114912656949392) (lf 114912656949392))) (node (node (lf 17593863946248) (lf 4353927054535982596134) (lf 17593863946248) (lf 17593863946248)) (node (lf 8560118009301034107016) (lf 811091) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 35738356162593) (lf 3326269) (lf 35738356162593) (lf 35738356162593)) (lf 122060287959190)) (node (node (lf 4228128799) (lf 7047028777) (lf 4228128799) (lf 4228128799)) (node (lf 7449600047) (lf 68727664771132) (lf 7449600047) (lf 7449600047)) (node (lf 6778626117) (lf 3277151) (lf 6778626117) (lf 6778626117)) (lf 8389369933)))) (node (node (node (node (lf 1351817) (lf 139103322218701) (lf 1351817) (lf 1351817)) (node (lf 10805829783) (lf 128108541542568) (lf 10805829783) (lf 10805829783)) (node (lf 1450033) (lf 17181941980) (lf 1450033) (lf 1450033)) (node (lf 179227241136199) (lf 3219847) (lf 179227241136199) (lf 179227241136199))) (node (node (lf 110512261243017) (lf 1843297) (lf 110512261243017) (lf 110512261243017)) (node (lf 123705863954585) (lf 13429788191944845590604) (lf 123705863954585) (lf 123705863954585)) (node (lf 491540) (lf 141304358772929) (lf 491540) (lf 491540)) (node (lf 6241755205) (lf 1884262) (lf 6241755205) (lf 6241755205))) (node (node (lf 204821) (lf 486445941139456068) (lf 204821) (lf 204821)) (node (lf 15369314469) (lf 140203773452463) (lf 15369314469) (lf 15369314469)) (node (lf 1432213954964602910) (lf 3244303) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 5570600981) (lf 139653278580836) (lf 5570600981) (lf 5570600981))) (node (node (lf 7969822190145161560200) (lf 1908841) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 15906250923) (lf 8523800679) (lf 15906250923) (lf 15906250923)) (node (lf 141300197744801) (lf 3227973) (lf 141300197744801) (lf 141300197744801)) (lf 123159866572952))) (node (node (node (lf 1613989) (lf 1135030266232520908) (lf 1613989) (lf 1613989)) (node (lf 53328528793625) (lf 7449960547) (lf 53328528793625) (lf 53328528793625)) (node (lf 4362477609) (lf 69827243663423) (lf 4362477609) (lf 4362477609)) (node (lf 468414498119122952) (lf 109961363914776) (lf 468414498119122952) (lf 468414498119122952))) (node (node (lf 1187857) (lf 53332622835744) (lf 1187857) (lf 1187857)) (node (lf 12953329809) (lf 139104127590605) (lf 12953329809) (lf 12953329809)) (node (lf 12886417576) (lf 141304157438144) (lf 12886417576) (lf 12886417576)) (node (lf 15906513101) (lf 117660629778496) (lf 15906513101) (lf 15906513101))) (node (node (lf 1252017190694215698) (lf 129757943210148) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 11678318759) (lf 60480119504944) (lf 11678318759) (lf 11678318759)) (node (lf 140200686117039) (lf 3227927) (lf 140200686117039) (lf 140200686117039)) (lf 5503483924)) (node (node (lf 14832378011) (lf 860261) (lf 14832378011) (lf 14832378011)) (node (lf 15839133866) (lf 8389615707) (lf 15839133866) (lf 15839133866)) (node (lf 1153027620231119008) (lf 3162443) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 122060556427418))) (node (node (node (lf 1188972293469110281) (lf 53332690001951) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 53330676293657) (lf 1941613) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953460911) (lf 572024230268092478) (lf 12953460911) (lf 12953460911)) (node (lf 8560262138234951729288) (lf 1376296) (lf 8560262138234951729288) (lf 8560262138234951729288))) (node (node (lf 5436088337) (lf 141302345474257) (lf 5436088337) (lf 5436088337)) (node (lf 123705863905425) (lf 1957999) (lf 123705863905425) (lf 123705863905425)) (node (lf 12819194011) (lf 3252619) (lf 12819194011) (lf 12819194011)) (node (lf 6510223377) (lf 138551351017536) (lf 6510223377) (lf 6510223377))) (node (node (lf 1253401) (lf 1892455) (lf 1253401) (lf 1253401)) (node (lf 468400752277356552) (lf 974931) (lf 468400752277356552) (lf 468400752277356552)) (node (lf 1581121) (lf 3178785) (lf 1581121) (lf 1581121)) (lf 531476438915366934)) (node (node (lf 14765211796) (lf 57731139051561) (lf 14765211796) (lf 14765211796)) (node (lf 4228259887) (lf 68727731888189) (lf 4228259887) (lf 4228259887)) (node (lf 1613893) (lf 3342667) (lf 1613893) (lf 1613893)) (lf 8389369947))) (node (node (node (lf 13490135177) (lf 140202833862871) (lf 13490135177) (lf 13490135177)) (node (lf 10805829785) (lf 8389501029) (lf 10805829785) (lf 10805829785)) (node (lf 12953460881) (lf 140754602934462) (lf 12953460881) (lf 12953460881)) (node (lf 1925325) (lf 1638472) (lf 1925325) (lf 1925325))) (node (node (lf 1812111379) (lf 6778806307) (lf 1812111379) (lf 1812111379)) (node (lf 2751766563) (lf 8523735087) (lf 2751766563) (lf 2751766563)) (node (lf 173731159212093) (lf 3178761) (lf 173731159212093) (lf 173731159212093)) (node (lf 712787) (lf 125358687682646) (lf 712787) (lf 712787))) (node (node (lf 17593863929864) (lf 130857454854342) (lf 17593863929864) (lf 17593863929864)) (node (lf 1433771) (lf 67078128943186) (lf 1433771) (lf 1433771)) (node (lf 35738289143856) (lf 3277119) (lf 35738289143856) (lf 35738289143856)) (lf 122060220711062)) (node (node (lf 6375612447) (lf 7047028777) (lf 6375612447) (lf 6375612447)) (node (lf 11879702695) (lf 68726725247036) (lf 11879702695) (lf 11879702695)) (node (lf 1459221259950293061) (lf 3178861) (lf 1459221259950293061) (lf 1459221259950293061)) (lf 12839492374438441861196)))) (node (node (node (node (lf 1613961) (lf 15101305037) (lf 1613961) (lf 1613961)) (node (lf 10671579287) (lf 128108541313192) (lf 10671579287) (lf 10671579287)) (node (lf 3288719401) (lf 16980476124) (lf 3288719401) (lf 3288719401)) (node (lf 127008023060679) (lf 92369177608216) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 148437157003280) (lf 53332555735073) (lf 148437157003280) (lf 148437157003280)) (node (lf 10805780625) (lf 139104127639781) (lf 10805780625) (lf 10805780625)) (node (lf 294932) (lf 141304224555201) (lf 294932) (lf 294932)) (node (lf 7315497029) (lf 2064508) (lf 7315497029) (lf 7315497029))) (node (node (lf 1253525) (lf 486445941139456036) (lf 1253525) (lf 1253525)) (node (lf 1876133) (lf 7449976913) (lf 1876133) (lf 1876133)) (node (lf 12953575599) (lf 3260687) (lf 12953575599) (lf 12953575599)) (node (lf 6241689621) (lf 139653412798566) (lf 6241689621) (lf 6241689621))) (node (node (lf 155033153003538) (lf 860263) (lf 155033153003538) (lf 155033153003538)) (node (lf 15906250917) (lf 8523800663) (lf 15906250917) (lf 15906250917)) (node (lf 141300197695665) (lf 3211591) (lf 141300197695665) (lf 141300197695665)) (lf 6376104027))) (node (node (node (lf 1122313) (lf 1826911) (lf 1122313) (lf 1122313)) (node (lf 53330676293663) (lf 16040960235) (lf 53330676293663) (lf 53330676293663)) (node (lf 4362477585) (lf 572024230805094494) (lf 4362477585) (lf 4362477585)) (node (lf 468418346611163144) (lf 123155503644696) (lf 468418346611163144) (lf 468418346611163144))) (node (node (lf 2214731785) (lf 53332488618016) (lf 2214731785) (lf 2214731785)) (node (lf 15100813457) (lf 16980484325) (lf 15100813457) (lf 15100813457)) (node (lf 12886417560) (lf 3187075) (lf 12886417560) (lf 12886417560)) (node (lf 15906611405) (lf 123158187999296) (lf 15906611405) (lf 15906611405))) (node (node (lf 1252047977422446610) (lf 127558718357668) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 15436415143) (lf 59380607877168) (lf 15436415143) (lf 15436415143)) (node (lf 140200686117023) (lf 3277079) (lf 140200686117023) (lf 140200686117023)) (lf 6174572564)) (node (node (lf 10738679956) (lf 7047258185) (lf 10738679956) (lf 10738679956)) (node (lf 15839084708) (lf 8523833451) (lf 15839084708) (lf 15839084708)) (node (lf 1153027620231053472) (lf 3195211) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 1810525))) (node (node (node (lf 1188989886728896521) (lf 69825498701855) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 53330676293649) (lf 7315742821) (lf 53330676293649) (lf 53330676293649)) (node (lf 106114751783081) (lf 572022031244836926) (lf 106114751783081) (lf 106114751783081)) (node (lf 8560262142083443769480) (lf 105564391079976) (lf 8560262142083443769480) (lf 8560262142083443769480))) (node (node (lf 11879456905) (lf 9445746397716005191840) (lf 11879456905) (lf 11879456905)) (node (lf 123708011454617) (lf 8523735147) (lf 123708011454617) (lf 123708011454617)) (node (lf 1400987) (lf 3285391) (lf 1400987) (lf 1400987)) (node (lf 123709085524113) (lf 139650862661696) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 17593863946260) (lf 61029808365639) (lf 17593863946260) (lf 17593863946260)) (node (lf 8560118009301034123428) (lf 1007715) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 35738356260913) (lf 3211559) (lf 35738356260913) (lf 35738356260913)) (lf 122610110881943)) (node (node (lf 14765260948) (lf 860233) (lf 14765260948) (lf 14765260948)) (node (lf 7449485359) (lf 68727664902236) (lf 7449485359) (lf 7449485359)) (node (lf 5167980613) (lf 3178845) (lf 5167980613) (lf 5167980613)) (lf 6510321741))) (node (node (node (lf 13490266249) (lf 140202833862815) (lf 13490266249) (lf 13490266249)) (node (lf 12953329823) (lf 7315693645) (lf 12953329823) (lf 12953329823)) (node (lf 106114751733905) (lf 140203706269886) (lf 106114751733905) (lf 106114751733905)) (node (lf 15705260236) (lf 1753174) (lf 15705260236) (lf 15705260236))) (node (node (lf 1220629) (lf 1876069) (lf 1220629) (lf 1220629)) (node (lf 6778298403) (lf 69826438324327) (lf 6778298403) (lf 6778298403)) (node (lf 1564735) (lf 3326217) (lf 1564735) (lf 1564735)) (node (lf 745555) (lf 138552827412566) (lf 745555) (lf 745555))) (node (node (lf 6789122479188201341064) (lf 130857454854310) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1925291) (lf 1040503) (lf 1925291) (lf 1925291)) (node (lf 35738289143840) (lf 3326271) (lf 35738289143840) (lf 35738289143840)) (lf 123709622509721)) (node (node (lf 4228112407) (lf 128108608659657) (lf 4228112407) (lf 4228112407)) (node (lf 16040468655) (lf 141304224653533) (lf 16040468655) (lf 16040468655)) (node (lf 15369576645) (lf 3285391) (lf 15369576645) (lf 15369576645)) (lf 139103322218715)))))
set_option maxRecDepth 524288 in
private def p2477828 : Prog := (q (q (ReplayFast.packedGroup 6 0x5ca1a0c34106e110ae161831a88530b9c109830e8847073c130817707ad103612282db03910fd60fa82fa87c306d404983e087e30a3416e41c18382073203cc079010208aa1f6c23b04890f961fa807907f10f8e1b8823d06650f760fc841c87b306fc0e443cf83f60a8417b40b981aa02e406940c98192034a1dbc29f052e090c0cd8001038201040e6437985c60c5a0fec1a503f90dde191832707810d8e1ec83b6866f05f41ee40f9820e004c0d980d301f20b3210cc1b103ee08a20d2c1cb034a07320fec33706f207f20f3c1e7004e0d1c1bb837b043206f41ee81cb034a07f2080c27f02010cc615783068117022c040805683cf06fc0f381ca83d306fc0f8821103d1013e0de81c10662013a09ac02706860d8c09a81c1039607340d2817c80fb01ec03e8312877b0a7c1b84339852e08ec1234261837e07c40e5425d8282050c19c4101830e098412e810101990e6602183d0872307c40fb819a85cb0b9c1f1429185ca0a421c2c3390682060a1c1c27502f20ff21c0c211042e0f5a1bfc011012601721b7c01304f603521b4c1c103950d860d883d686bf04340b0435b80260fc219dc33b0309021e160825c80a7021c029435982120a641eb414985820a4a08ec119025605aa08ac115023a05240158069027100061b0800086ab0d841af435186c20d6a1a6c36106a10cfe1b0833e868b0e041a6434187020da20a9c38502a504d61c28134804f0e0c1a0802686730d1401340018672000205ac2ab01690d2e192821d046d06560c38194868f0d1c013433180020fb41a5419983f2066209ac3310001000e144839b001a04d40b581310186000a194c2e904010a4615d831085130034142420183f20bda0d6c1f905f5000e00180f0826b04d4004c00900ed000e100807700e603a40358291033e000c0d68038850b011c03b420180e60dbc074413580e604d407441e3835e03b20edc2e905ed066620a82d905ee0a8414c828482db0114092400d82da00340cc839d03c6080406f81db01d20a5415480bb08020e8a142c127039602f40f2c1c1037e0f420edc20101be03b20ccc16d001a07bc1d5820101be0664077829505520bdc1d882d704ee05e412241998176049c06383b104e205e40c9c4230391008e011802682db00341cd81ef033204640c983cf0262079408e811502320bcc015809f00d205b409c843b0652038c037803f081a073c1448179077a0e441cc822303b601241fa4199873606641798435079e10ac056816b085204c410681af018603c20ccc39b05e610d4054842f085208340d5801900710266013809900470d041c18354801b0e6c011800d03de0e241008045024e06640f1c11d022a00ac0a480690272037c100419981be072c05d80eb05b210ca006c00d0327045408e80a9087900360548359079a08d40b5812b086a078c10080df027201a40748005018e00341f281930332014c0c3828486b3052405481b7004200e2011c39b06fe0f3c011843f013e0d64216443f879e008c0f78189085a045421dc02b00d201bc01f81270396073c16c81bf05ee090c0d3817d053210e61978362885b0f3c21c802385e602b408e802308590f3e0a482f3015a04741e7437f873602a421d837f022a10f60158069008e01ba1bfc39b05e602a421d842e868f0dfc1a3443b85e602a408e8021085b00e40d5820d03d610d40374023815a008c098816a879f10d403781eb085a0f3a21cc2f3086a10ae215806d013e10de01580dd027110d60f7803f024e072c05d82d901e210ce14a82f688630b7c1d4442f808e10ae214842b085b06bc106442b80de0dbc076442983d601ba1dec1270396073c05d82d9037a05d417b829504860ef2213c2e3073d109602281ca88470b6c0e28248878f0b7c1e343bd84a60ef208bc11f022d108617d841f85b2072212fc0cb058a097a20ec2e905f5106e053807686cb0e041b2441983660b321f9c17503910dd617e82f702420fca0cdc3750335105e022805c832b00940ca441583f2072a206c40d08270b640e544118182049a207c1b3032110360e782f702ea0a54128440b823a0d6608a802a822304441ac802686870d0c0134409856603c2203c1bd039510160d9822e86e30dc40cd4403837a0722200c17904de092a1ffc09500ad0ff612482db03990fee0bc81ce87f3004c02e43c785c20f1a1fbc04503990dce0228126866f066c19b837287eb004c02c43f385ae091a05ac0df01dd029605280b487e309ec0d9818e84c3061c13f826082e302cc08f812b02e10d760138145068e0dfc1ae436d853a0be2197c32f06da066a1f7c2bb04260c521f6c38506610fae08781b5059d0f9e17482f8862f06f40ea4315862e0b4418a43e583c60f921b7c0dd07cd07760c381dc82a70dbc0cd415182a2054a1f4c21d06390f9e034802a87cb02ac0304149828e05221f1c21306250f860fc822e87bf0abc1264149829200aa08bc11700550f760de81cc86a70e141a943db855e0c0a1ecc321075d0f5e013819b06860e141b743d58502097a100c2070402067a05ac0b50055016e007805a8693009c00b834107060cf219dc36b004e0cec1a443358182048a199c001066a0cca1e9c17b07a300040cd833307020dc20a9c15300550d661a0838306b10f3e09a80ec879b02c40b743cb82f207221e4c26d0745) (q (ReplayFast.packedGroup 6 0xe8a05bc0b70312034c1f7809a816f0e94066839c804700d401140a38146060c1c28367012e02da04dc0a305ca060c17782f101360d9c0fb815281a70e740f0839e819b0aec13a407f80fe075205bc0b70199029603480fc8077028c1098379037a0fbc0a1814101b202940fb81f10076110c072811d07ad00ee0f881f704d6060410980d501a6030412c830f05de0e441b8834d06ca00ec19b40a58286042c0ab80a504b9047615f8428822f02741a940a5868a029207ec09d00dd00be017802281cb10cc1a381a5069e00ea06cc1430426101c1bc822b0076025c1a2825c819b08ac0d181f102a502de17783f10851029601d81248147084c21a409b84260b9413d840304520bbc178818303420d02043c1ef010b0cac1824025818205e4124801b070608ec11e8398803705e40c983fa802b0cac1ed400f811e08aa000c0d9003610c40008015084e0e241ca821d03be0094007812b064a02dc1a582390356047c0dd400f8862109c00d8389002a08740078263064203f416280a50412026a007c431084e006c1c48001072a005414083bb04be029400782ad074d003e10e832101fa093c04d82c1001d0056218842700360e240008395004a02141d08015076e0e9a042c43100360e240008395010a0a0412f80a302960472042c08505aa0e8a042c015074210c4213801b071200041ca8025073a0f2c1d340158862109c00d838900020e5400a839b0646021409580a3010e053c08b8172810f05c4111831c802b10c42138001072a006c1c48025073a0e8400a804d07450056138801b05c60b840d98179039a11b400a402583c2061c0128283032a021c0cb81a9033e08840ec404d85020db200ac18b0322061419f8014801f07fc0cf4001801e0ccc1d38001007f05540548288801f109c21880010646021406882d307b60e8c13980c1009a091c1ce8295030e0c2406d80cd01c9000600d8001084e05240ef838880030e6c0d683f707820ccc0d68149046e0fdc06882e305c20b4409683a7024602f4080839d04fa0494055803f0086019400082fb001e0dac0e38185031908de17183bf05a204ec1808376835b0ccc0a484310642109c10e831905820b1406d80a5046d05260a483a107ee06b20a4c2d508620b4c1d182730182091c14a814901b60c1a1e0c33507450b5621883a107760b540d6c1ad074d0b5616a812301760abc198825103de0fca1ddc3f7055e0cc40a480da8667006c1c44301824a010c19983008447088c01540b3818e0942051c0b3014600aa1dbc3a307960e721b6c0c507bd0c0617d81f506010d4e053802a839b0b5416981cd024209220a4c0df029106b616881ac86030b4421e83cf06e10be6023801900c9008601080a700c909d6086842c84c70e8c1fb836d074d0136169804c81f30c141db8353060501360bc82750491006e00d804d086203e4192814b02320f3207ec32106310396160826281b30b841d2404d85c20e941d082d501b201341d340d981f210c400d814b06460214213831d0446045c01580ad02dd006e0b682e1074a0fdc21880f900aa0b5406c812f02a203941ce801b050211bc1d140e582a20a0c00d40d981f2015416a812f018602d406d833101b20e8c237839c81b7080c105819e81b3030c141801f0036036c06c80fd005601a409c80e5060d0a9e1538250855b0b4409183ff05f103e61ca84610862052c23080f908620c941f48426849f081415640f9874203e402282d5082903e613f80f908c20e9c19183da81f3011416f80f908220f1207cc2df0782011417182e1049e03e41dd424f849e0f1a07cc0f907f20d6a156c2ad06010fe61bf83f9011a0cea230c395008a0b542088125084a07bc1fb8331074509fe02284110745093e13f824e87ff02ec1ff436d85a20db21ffc29504990f2e16a81f907950fde23083a686a7080c0f1c2ab033d002607481e3001108b602283fe834708ac0d1822c80cf0d4c033424f85aa01141fb812702ea093a237c17907ed043e087816088db025c087816288d70d4409e44698232000a233c2a105f91196021812488c70ccc1b8425b85ae096a1eec13b07b9118609d839a88bf04ec1f343b7860606bc1824381808a0edc093436980820da2163c2c7057a08bc1148093070111761788211061e0b1c1144147828e04e222dc209060911660bc82da88af01ac0394451862603ec187443f80260e721fac0dd01d10dde09d8122866702f4199433f867e0daa04dc21d03be08da011c02301350b9e087843e84f70b9c22840f984f603e2176c2ed07e907a617881e886c70ddc1b1445585560c0a229c2af01e10ede05f83b688a3084c17282d903a5006e08d801b0186036a227c1ef060900c60188348889b0a74100403781ae00dc06c444b88260bda14dc2eb05360be216dc1cd05b609121dbc243076e06fc0e64449836608a21f1c23b07c50216162814d0635018e032808500c5111e05f8332888b02b404f802a888700c4017822c86b3043c1508358849f02ec127444183f208aa0f9c1f305da0bea21ec299087910fe084835907ae10f617582f884d30af415b83d6809b011420a403b807601320c7c2690302063a21dc1b3045910ce1778432886b06f40e943bd852e0ef2219c2f107ad10be178830e86c306d41b0439983e207dc1cc442d836609ec166411f823e) (ReplayFast.packedGroup 6 0x540cf402581520e6c012802307510096053811702a2009406e8094804b055c070811701ba031c01280ef0562067a0abc0a902ad03b607f80ec82b30544215415787ee0e8c19a839481c3045c070815705260aac08b80a702b20ea40a880ab085602a408d4159822e03840ab8293015602a41558295001e0ca41da4157822e02a4161814987520516007839a81bf0b0c06f413f802e0e5a095c2690255009603580248227005c1c9407d8736005c1c440318672092c1fe8249053e00c411e8144807b084417882df03d201f40a4803d04c101ee197807a81fb102c0b74067860a115408980fd033d00f601e8066809305ec20f804881ef0b3c07b82c881170bb417d82fd08420bac0d3813e80bb0034100808b052a01740014147887e0e52095c2130852051c18a82d90256074a0a4c451006a0d0a0a3c211085d025e0478097068505160f281c8828703ec1984125814204920a0c2c901ee044209fc43902f904e60e282dc826b0b8413382bb04b60a42095c12b030610a41b382ef02a504ae18682dd02560a341a08182806b00d4115412b85ae095c2144035806a08a2013c06b004d0496057802a81c7038c184411f82aa11a208ec2250419046e112832c822b08940dc40a181420e82089c1ff0741043e0ef83a0821b08d41d0410b836e0e82084c21f0741041e11883a08203081c1d040fd840a0e82055c0ab074102be05783a081f708241d040eb84660e82072c325074102c605883a081c70c9c1d040df82a20c7a02cc46502460bb402c843d08c5036e08a80e881b3038c08a402f823600ba06bc0750889026e04d83e281ab07e417e406d80d201b42058137001101f610b807d0455013602683a481a70f541d240cf82020e92065c0cb074903360c383a481930b141d240bd85020e9205cc255019d027612a8286812b01b409c40918006022e2058069004d012e0fc829d06ea012a03ac0c300e9012e0fc804a810f03ec1664083820e10b202ec44500af0374076404b853a112a013c02700e50106232809080770aac05e403781be04540764027888a03740a34021806e00bc06b40178172005c04a83a1013a022a00bc08b0076003c0b0835f010e0424022841700ae027400a83a1002e012c03c839f03de020c0f18306802f0984010802700ba0cf40428295055e0e8c0208016806307dc0f881c70061013e0fb804e807700ec05cc00f07510216042830680ff0894195403b807605b40228001080e07bc0ab81bd00fe003c0458331074602e418283210742032407d8381059500ee1cf808b008a020c09380bb002a00ea045c08b074d03260ac835d028a06d41f58355045e0a5c1c840b984ca09e41e4836d07290276190845a8107088404e405d868e0dec130805d043610ec1a4407f810601fa048c2ed07a1022e09d816c80b307ec233403187c6092200ec401077100460fa83d8801f016400780450039003e16f8059001e008c0a18141008a0044068808b02ae056420b820906620e8c1e48381059e1164018408b82da0162008c059008a05040a180110729007602c82df010e003c112802305e60072042c1ef080d008e16f802280b30b7c011800f071202ac1048284803b0074189808b0109008e1d3813b00460162017c1130055008e09d816d0286050409d802f08be008c14a829d074a0e8c06282810499008e20e81f505d20f3c1738022810f0244087402f805e0e9a00ec2ef05e20072042c31106260af40f3401d85b20072008c16d02b2105c0088126805f00bc09d805985d210741e781f502ba057c03e82e6805f00bc1ca4023801e089415d826702c6008c166402f827605b40868143028204ec007822504f20f9c14c82a102c6107401781f500460b3415d805902a60d5a03dc37d054901260fd8048808305e413782db048a01041f1405981720322007c30b02aa003a024c2a305ed00760fe8412801f003c00e838b075e01640428049076a011405d81f905d2080414a829905420a7416383b108ba073c1f0807b06e205d41eb836504a603d40be8265083101261da81f9009101ee10b807b0881016600780870656113c02c40bd8566067a043c00f010b00741b9838a80b300741c583af008a09840e78369010a036c0ba80bb05160a9c1d880bf07a5012602282610396101c16c83ad06260c44148820f042e0af415b83b306c208bc0498423010e0eac02c804903b902de15580df01d5021e02281cb039e0b640df8311057a09a400881770691013e0bd81ce804307dc0d8822e802b082c1598306801f003c00e8015004205b41c7402182da0f741c94015801e04ec1d34011808a03040088013017a04d2007c3a1010e00740078389045a0dcc2128015009e02fc1d1401d87520e8400e80210735028e035820300490276035820303d9006e138801a801f085c007409b8086070200ec01d0186011c05a80db00ee106c04e802b00eb044c1fa401d803a0e82031c213089100ee05a819e803b00741cd4025808e01d200ec01d00430f741d3401d813604fc1ca803b025a009400e804700c60194010802b01ba04e4036808481370e5401d812d01360074023806501120d7a04dc025072900ee1d083950736026c0a0814300aa00940c481e1073e084c0de803b0145026e1cd80b7004a07840c4825501360e7a012c39d07ba09f401283a7002a))) (q (q (ReplayFast.packedGroup 5 0xc601881210086000416f83a300ce09b400e844700820ef411d82ef02720fb2018c043006101de1d180c10062010c093403180ce00041d1826d003a0ce4034800f006205ec0cd846b024501c61d3806980020ba4033844d0745019e000800f0736000401d80b1001e0e8c14e81db03de0242029c03b0162047a01dc3a701f602c41d380e308ae00ea025c0ad02ca10da00fc08d0126089c00f40018746014c00083c90095014e1d380370093014c07c404780f2085418b404188ca048c05f844707a20ef40fb817b0819007e0a082ce802f005c1cd4001800202c403e805d02de102c043808a80230ad40474001807a019c03483a300220eac136829d05e6019400f8047071601141b9844b00920b6c05f82410386000414d80408003000417a82dc808f02ac023807080d301a4002813f070d01a601e800504fe0e2a014c06900e5004e009802880eb0ae4041406f80ee01bc0154011876205e414e82710092004404d824480cf0ed41b18066803f01a4017801f00ea00ac057810b007101fe185807e811f0c7c1d4408b863a0ea2043c109075101f607283a880ef053c1d4406f829a0ea2036c2210751018606483a880bb052c1d4405386460ea2024c1fb009100a613b840e802f00a400b8005072500f60aa8037800a01f2014c13b03f20bec0f980d508420bac0d3802902a6048c121808b03f209dc20281b302b6021c04b402983e603540af815d011e0d6200ac0b1002900960aa82e900b900760f8803c803705fc059401982260ed200ac155001300340484005808e0294012806f026e025400e8015055600dc03b80090056006400280c7017607bc09682f900be014c0f083a300360e7200ec047014a00940378137001200ac00c800500ee04cc00e800500520184032c00d0769018606c80fd021a00e2014c1eb023a01b41cd401d8056011c037809502aa003c1d4812d05f2017c02981d7021e046c18e4009808e009403b806f03d604dc099801d002a067c080800900da03fc0a4811b06350076012804700de04dc01482ab003900a60768292803b011c052802500ee01bc00c80290752067400280c7017607ac09b8095026607bc14a80e7051e040c05c811d014603f408380eb00c2014c0ec80cd003a076c1e1401d83b60072014c19d005204dc0f582c302b2019414982ff02390066023802500ee01bc0f5813701de036c14a81af033e02d400c811d014707bc03283a9001e076c1da40658052037c08381588033011c012807700de07ac09b80ef035e067c05a80db014a02540158019025a017c0328053023a043a04ac02f018603a2012c11700ea038401280158146) (ReplayFast.packedGroup 4 0x194001400f806201ac003800f003204bc032807b0006028409280cb0041000e0018029005d00c60038052801702ec0ba804a800f00dc003804902aa002c1d38395001a0664022838901520242005c007003a002c1d3401d80c201a200bc1f9023e112c04480a9008a10141c6400b888a047a003c0070082005a003c01700ee0b7c00b8031003a001c1cf821304320c1c0f78063008e00d4095400780f20c0c025800b00e2001c0b3816900a2102a018c017009a0bcc1c48045003a00c4042839e80630e54022837f04f20744033839d03660d6c00983e5067605dc07b80750061005e012801680a3014402f407f80f604640784025804a0e9a034c0cb00d101f60278057033d00060a180008037006c000407b818a000203cc0c7000101de1578000809b01340004031806201ea039c331000101c6229800080d702f4000406981a60002033c0cf0001015e1548000809f0ac4000404b84a20002021c253000100c611f80008057027c056840b00ae00aa000c00100ce01a4007804300ee00c41ca811900e20dcc05d8409016e067c101806b060a115c04f804a80870ed4020c07f01f100c6000814500ee01c4018804101760e5408c80b70812067c101806b071202a403940418746019c000826d04c2013c034800f0672066c1a8813d0251)) (q (ReplayFast.packedGroup 3 0x1bc01680ad01e20a5402782cf01ee003c08a811100720234040805a802301b40084015800206cc068826702aa01fc14a82c9056a003c107808e801f00040d982670876007c1144009800a0ee40aa80d70011002e012800b00aa055403981ef001a000413382bb03661124166822f042e00cc04c800101e603d409a400d800a0e72005c02500160e22002c00500ee006a005c04500ee01cc0f783730016073a003c03f074d00161d3800382aa0034004802700fa00aa000c0070002000c00283a7072a0fdc02c4005800e00541d34003800a00c4007800700320074092803d0005003e0038031001e02ac01183b50007) (ReplayFast.packedGroup 2 0x3d07360004001803a8003002c02480070002002c0028009026202741c48009001a017400081b3000a0e540a38013031e05d41cf800104ce003c14a804f00ae0b24008819e801f010c01580bb02d604141b740098012003c1c9807f000a0a5400b400f800206cc08c807b01a2099c0028155002a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477828 : (runProg 5 (evenMask 217) (s2477828,get4 s2477828 0) p2477828).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h3 h14 h22 h27 h28 h33 h44 h56 h58 h60 h64 h89 h93 h94 h106 h120 h122 h125 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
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
  have u90 := (R u121 (R u93 (R u89 Z1268 89) 93) 121)
  have u91 := (R u121 (R u93 (R u89 Z1274 89) 93) 121)
  have u81 := (R u121 (R u93 (R u89 Z1279 89) 93) 121)
  have u73 := (R u121 (R u93 (R u89 Z1280 89) 93) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u67 := (R (R Z3906 u27 27) u91 91)
  have u78 := (R (R (R Z3963 u14 14) u27 27) u91 91)
  have u86 := (R (R (R Z4000 u22 22) u27 27) u91 91)
  have u26 := (R (R (R Z4017 u27 27) u90 90) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u39 := (R (R Z4039 u27 27) u91 91)
  have u103 := (R (R Z4040 u27 27) u91 91)
  have u42 := (R (R (R Z4041 u27 27) u91 91) u106 106)
  have u66 := (R (R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81) u97 97)
  have u2 := (R u66 Z35 66)
  have u70 := (R u86 (R u78 (R u66 Z290 66) 78) 86)
  have good : Claims4 f s2477828 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),(R u78 Z2359 78),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33)⟩,⟨(R u7 Z723 7),Z2677,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u71 Z1174 71),(R (R Z3205 u122 122) u125 125),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1773,Z3854,Z1773,Z1773⟩⟩,⟨⟨Z185,Z2420,Z185,Z185⟩,⟨(R u78 Z788 78),(R u56 Z2767 56),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u26 Z1305 26),Z3293,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u37 Z1906 37),(R (R Z4043 u27 27) u91 91),(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩,⟨⟨(R u42 Z444 42),Z2551,(R u42 Z444 42),(R u42 Z444 42)⟩,⟨(R u26 Z879 26),Z2843,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1562,Z3382,Z1562,Z1562⟩,⟨(R u57 (R u42 Z2074 42) 57),Z4152,(R u57 (R u42 Z2074 42) 57),(R u57 (R u42 Z2074 42) 57)⟩⟩,⟨⟨Z594,(R (R Z2644 u113 113) u123 123),Z594,Z594⟩,⟨(R u93 Z1064 93),(R u60 (R u57 Z3001 57) 60),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),Z3613,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩,Z2258⟩⟩,⟨⟨⟨(R u66 (R u65 Z69 65) 66),(R u78 Z2371 78),(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨Z758,(R (R Z2699 u120 120) u124 124),Z758,Z758⟩,⟨(R u56 Z1191 56),(R (R Z3210 u94 94) u122 122),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z1818,(R (R Z3943 u27 27) u91 91),Z1818,Z1818⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z2456 u44 44) u64 64) u176 176),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u78 Z796 78),(R u86 Z2786 86),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R (R (R u26 (R Z1313 u25 25) 26) u58 58) u154 154),(R (R Z3311 u120 120) u124 124),(R (R (R u26 (R Z1313 u25 25) 26) u58 58) u154 154),(R (R (R u26 (R Z1313 u25 25) 26) u58 58) u154 154)⟩,⟨(R u101 Z1932 101),(R (R Z4049 u27 27) u91 91),(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩,⟨⟨Z493,(R (R Z2565 u58 58) u178 178),Z493,Z493⟩,⟨(R (R Z943 u3 3) u27 27),(R (R (R u56 Z2880 56) u64 64) u184 184),(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,⟨(R u93 Z1582 93),Z3390,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170)⟩,⟨⟨(R u93 (R u78 Z628 78) 93),(R u56 Z2653 56),(R u93 (R u78 Z628 78) 93),(R u93 (R u78 Z628 78) 93)⟩,⟨(R (R u86 (R Z1123 u70 70) 86) u94 94),(R u57 Z3106 57),(R (R u86 (R Z1123 u70 70) 86) u94 94),(R (R u86 (R Z1123 u70 70) 86) u94 94)⟩,⟨Z1652,Z3645,Z1652,Z1652⟩,(R Z2299 u173 173)⟩⟩,⟨⟨⟨Z158,Z2385,Z158,Z158⟩,⟨Z775,(R u101 Z2736 101),Z775,Z775⟩,⟨(R Z1203 u22 22),(R (R Z3233 u64 64) u191 191),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R (R Z1844 u44 44) u164 164),Z3954,(R (R Z1844 u44 44) u164 164),(R (R Z1844 u44 44) u164 164)⟩⟩,⟨⟨(R u7 Z341 7),Z2464,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u78 Z800 78),(R u86 Z2798 86),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R (R (R Z1444 u90 90) u91 91) u124 124),Z3319,(R (R (R Z1444 u90 90) u91 91) u124 124),(R (R (R Z1444 u90 90) u91 91) u124 124)⟩,⟨(R u56 Z2025 56),Z4073,(R u56 Z2025 56),(R u56 Z2025 56)⟩⟩,⟨⟨Z526,(R (R Z2592 u113 113) u122 122),Z526,Z526⟩,⟨Z970,(R u57 Z2919 57),Z970,Z970⟩,⟨(R u93 Z1594 93),Z3430,(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2170⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R u60 Z2661 60),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R (R u86 (R Z1128 u70 70) 86) u94 94),(R u57 Z3117 57),(R (R u86 (R Z1128 u70 70) 86) u94 94),(R (R u86 (R Z1128 u70 70) 86) u94 94)⟩,⟨Z1657,Z3665,Z1657,Z1657⟩,(R u42 Z2330 42)⟩⟩,⟨⟨⟨(R u66 Z178 66),(R Z2404 u39 39),(R u66 Z178 66),(R u66 Z178 66)⟩,⟨(R Z779 u14 14),(R u56 Z2755 56),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u86 Z1219 86),(R (R Z3258 u123 123) u125 125),(R u86 Z1219 86),(R u86 Z1219 86)⟩,⟨Z1870,Z3993,Z1870,Z1870⟩⟩,⟨⟨(R Z386 u70 70),Z2486,(R Z386 u70 70),(R Z386 u70 70)⟩,⟨(R u1 Z814 1),(R u56 Z2810 56),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z3327,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R (R Z2058 u103 103) u120 120),Z4112,(R (R Z2058 u103 103) u120 120),(R (R Z2058 u103 103) u120 120)⟩⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z2613,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,⟨Z1020,(R u57 Z2924 57),Z1020,Z1020⟩,⟨Z1609,Z3545,Z1609,Z1609⟩,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨(R u7 Z710 7),(R u60 (R u56 Z2665 56) 60),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u42 Z1726 42),Z3746,(R u42 Z1726 42),(R u42 Z1726 42)⟩,(R u42 Z2341 42)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R u78 Z2365 78),(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨(R u7 Z725 7),Z2683,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1177,(R (R (R Z3206 u94 94) u122 122) u125 125),Z1177,Z1177⟩,⟨(R (R (R Z1788 u3 3) u33 33) u39 39),Z3866,(R (R (R Z1788 u3 3) u33 33) u39 39),(R (R (R Z1788 u3 3) u33 33) u39 39)⟩⟩,⟨⟨Z186,Z2427,Z186,Z186⟩,⟨Z790,Z2770,Z790,Z790⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u58 58) u154 154),Z3294,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u58 58) u154 154),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u58 58) u154 154)⟩,⟨(R u37 Z1907 37),(R (R Z4044 u27 27) u91 91),(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩,⟨⟨(R u42 (R u26 Z450 26) 42),Z2560,(R u42 (R u26 Z450 26) 42),(R u42 (R u26 Z450 26) 42)⟩,⟨(R u86 (R u66 Z902 66) 86),Z2847,(R u86 (R u66 Z902 66) 86),(R u86 (R u66 Z902 66) 86)⟩,⟨Z1563,Z3384,Z1563,Z1563⟩,⟨(R u42 Z2122 42),Z4156,(R u42 Z2122 42),(R u42 Z2122 42)⟩⟩,⟨⟨Z596,(R (R Z2646 u113 113) u123 123),Z596,Z596⟩,⟨(R u86 Z1103 86),(R u60 (R u57 Z3002 57) 60),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R (R (R Z1632 u28 28) u64 64) u160 160),Z3632,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z1632 u28 28) u64 64) u160 160)⟩,Z2267⟩⟩,⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R u78 Z2375 78),(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨Z764,Z2700,Z764,Z764⟩,⟨Z1199,Z3211,Z1199,Z1199⟩,⟨(R (R Z1839 u44 44) u164 164),Z3945,(R (R Z1839 u44 44) u164 164),(R (R Z1839 u44 44) u164 164)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R (R Z2458 u44 44) u64 64) u176 176),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u78 Z797 78),(R u86 Z2788 86),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1437,(R (R Z3315 u120 120) u124 124),Z1437,Z1437⟩,⟨(R u101 Z1933 101),Z4067,(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩,⟨⟨Z500,(R (R Z2567 u58 58) u178 178),Z500,Z500⟩,⟨Z950,(R (R (R u56 Z2881 56) u64 64) u184 184),Z950,Z950⟩,⟨(R u93 Z1583 93),Z3424,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170)⟩,⟨⟨(R u93 (R u78 Z635 78) 93),(R u60 Z2656 60),(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨(R (R u86 Z1124 86) u94 94),(R u57 Z3110 57),(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨(R Z1653 u94 94),Z3651,(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R u101 Z2311 101)⟩⟩,⟨⟨⟨Z161,Z2388,Z161,Z161⟩,⟨Z776,(R (R Z2748 u113 113) u125 125),Z776,Z776⟩,⟨(R u86 Z1209 86),(R (R Z3234 u64 64) u191 191),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z1866,Z3958,Z1866,Z1866⟩⟩,⟨⟨(R u7 Z342 7),Z2473,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z801,(R u86 Z2799 86),Z801,Z801⟩,⟨(R u93 (R u89 Z1485 89) 93),Z3321,(R u93 (R u89 Z1485 89) 93),(R u93 (R u89 Z1485 89) 93)⟩,⟨(R u56 Z2028 56),Z4074,(R u56 Z2028 56),(R u56 Z2028 56)⟩⟩,⟨⟨(R (R (R Z545 u67 67) u73 73) u91 91),(R Z2593 u122 122),(R (R (R Z545 u67 67) u73 73) u91 91),(R (R (R Z545 u67 67) u73 73) u91 91)⟩,⟨(R (R Z995 u28 28) u148 148),(R u57 Z2920 57),(R (R Z995 u28 28) u148 148),(R (R Z995 u28 28) u148 148)⟩,⟨(R u93 Z1595 93),Z3443,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R (R Z2191 u44 44) u171 171)⟩,⟨⟨(R (R u78 (R Z702 u70 70) 78) u94 94),(R u60 Z2662 60),(R (R u78 (R Z702 u70 70) 78) u94 94),(R (R u78 (R Z702 u70 70) 78) u94 94)⟩,⟨(R u7 Z1135 7),Z3158,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1658 u94 94),Z3666,(R Z1658 u94 94),(R Z1658 u94 94)⟩,Z2332⟩⟩,⟨⟨⟨(R u66 Z179 66),(R Z2408 u39 39),(R u66 Z179 66),(R u66 Z179 66)⟩,⟨(R Z780 u14 14),Z2758,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u86 Z1220 86),(R (R Z3259 u123 123) u125 125),(R u86 Z1220 86),(R u86 Z1220 86)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R Z4035 u27 27) u91 91),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39)⟩⟩,⟨⟨(R u1 Z389 1),(R u57 Z2493 57),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z864,(R u56 Z2811 56),Z864,Z864⟩,⟨(R u26 Z1513 26),Z3328,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R (R Z2060 u103 103) u120 120),Z4113,(R (R Z2060 u103 103) u120 120),(R (R Z2060 u103 103) u120 120)⟩⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z2616 u179 179),(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨Z1022,(R u57 Z2926 57),Z1022,Z1022⟩,⟨Z1614,Z3604,Z1614,Z1614⟩,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R u7 Z713 7),(R u56 Z2666 56),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u42 Z1729 42),Z3754,(R u42 Z1729 42),(R u42 Z1729 42)⟩,(R u42 Z2346 42)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z2369,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨(R u71 Z736 71),(R (R Z2695 u120 120) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1182,(R (R (R Z3207 u94 94) u122 122) u125 125),Z1182,Z1182⟩,⟨(R (R (R Z1791 u3 3) u33 33) u39 39),Z3868,(R (R (R Z1791 u3 3) u33 33) u39 39),(R (R (R Z1791 u3 3) u33 33) u39 39)⟩⟩,⟨⟨Z187,Z2435,Z187,Z187⟩,⟨Z791,(R Z2778 u22 22),Z791,Z791⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u58 58) u154 154),Z3300,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u58 58) u154 154),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u58 58) u154 154)⟩,⟨(R u37 Z1910 37),(R (R Z4045 u27 27) u91 91),(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨(R u42 (R u26 Z456 26) 42),(R (R Z2562 u58 58) u178 178),(R u42 (R u26 Z456 26) 42),(R u42 (R u26 Z456 26) 42)⟩,⟨(R u86 Z903 86),Z2850,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R (R Z1579 u27 27) u29 29),Z3385,(R (R Z1579 u27 27) u29 29),(R (R Z1579 u27 27) u29 29)⟩,⟨(R u42 Z2126 42),Z4157,(R u42 Z2126 42),(R u42 Z2126 42)⟩⟩,⟨⟨Z598,Z2647,Z598,Z598⟩,⟨(R u86 Z1106 86),(R u57 Z3010 57),(R u86 Z1106 86),(R u86 Z1106 86)⟩,⟨Z1642,Z3635,Z1642,Z1642⟩,(R (R Z2275 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R Z2376 u106 106),(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨Z765,(R u37 Z2712 37),Z765,Z765⟩,⟨(R u56 Z1200 56),Z3226,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R (R Z1842 u44 44) u164 164),Z3948,(R (R Z1842 u44 44) u164 164),(R (R Z1842 u44 44) u164 164)⟩⟩,⟨⟨Z334,(R (R (R Z2460 u44 44) u64 64) u176 176),Z334,Z334⟩,⟨(R u78 Z798 78),Z2796,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R (R (R Z1442 u90 90) u91 91) u124 124),(R (R Z3316 u120 120) u124 124),(R (R (R Z1442 u90 90) u91 91) u124 124),(R (R (R Z1442 u90 90) u91 91) u124 124)⟩,⟨(R u101 Z1934 101),Z4071,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨(R (R Z514 u3 3) u27 27),(R (R Z2589 u113 113) u122 122),(R (R Z514 u3 3) u27 27),(R (R Z514 u3 3) u27 27)⟩,⟨(R (R (R Z964 u67 67) u81 81) u91 91),(R (R (R u56 Z2884 56) u64 64) u184 184),(R (R (R Z964 u67 67) u81 81) u91 91),(R (R (R Z964 u67 67) u81 81) u91 91)⟩,⟨Z1588,Z3425,Z1588,Z1588⟩,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170)⟩,⟨⟨(R u78 Z682 78),(R u60 (R u56 Z2658 56) 60),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R (R u86 (R Z1126 u70 70) 86) u94 94),(R u57 Z3111 57),(R (R u86 (R Z1126 u70 70) 86) u94 94),(R (R u86 (R Z1126 u70 70) 86) u94 94)⟩,⟨(R Z1655 u94 94),Z3661,(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R (R Z2325 u105 105) u125 125)⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z2389,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z777,Z2753,Z777,Z777⟩,⟨(R u86 Z1210 86),(R (R Z3235 u64 64) u191 191),(R u86 Z1210 86),(R u86 Z1210 86)⟩,⟨Z1868,(R (R Z3982 u27 27) u91 91),Z1868,Z1868⟩⟩,⟨⟨(R u7 Z343 7),Z2475,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z802,Z2806,Z802,Z802⟩,⟨(R u93 Z1487 93),Z3322,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u56 Z2031 56),Z4077,(R u56 Z2031 56),(R u56 Z2031 56)⟩⟩,⟨⟨Z546,Z2594,Z546,Z546⟩,⟨(R (R Z996 u28 28) u148 148),(R u57 Z2921 57),(R (R Z996 u28 28) u148 148),(R (R Z996 u28 28) u148 148)⟩,⟨Z1606,Z3469,Z1606,Z1606⟩,(R (R Z2193 u44 44) u171 171)⟩,⟨⟨(R (R u78 (R Z703 u70 70) 78) u94 94),Z2663,(R (R u78 (R Z703 u70 70) 78) u94 94),(R (R u78 (R Z703 u70 70) 78) u94 94)⟩,⟨(R u7 Z1137 7),Z3168,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1712,Z3670,Z1712,Z1712⟩,(R u42 Z2335 42)⟩⟩,⟨⟨⟨(R u66 Z182 66),Z2414,(R u66 Z182 66),(R u66 Z182 66)⟩,⟨(R u78 Z785 78),(R u56 Z2764 56),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u86 Z1222 86),(R (R Z3260 u123 123) u125 125),(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨(R u101 Z1892 101),(R (R Z4038 u27 27) u91 91),(R u101 Z1892 101),(R u101 Z1892 101)⟩⟩,⟨⟨(R u1 Z392 1),(R u57 Z2497 57),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u26 Z866 26),(R u56 Z2815 56),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R (R (R Z1524 u14 14) u22 22) u29 29),Z3351,(R (R (R Z1524 u14 14) u22 22) u29 29),(R (R (R Z1524 u14 14) u22 22) u29 29)⟩,⟨(R u57 (R u42 Z2067 42) 57),Z4141,(R u57 (R u42 Z2067 42) 57),(R u57 (R u42 Z2067 42) 57)⟩⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R Z2641 u113 113) u123 123),(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨(R u93 (R u86 Z1051 86) 93),(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u185 185),(R u93 (R u86 Z1051 86) 93),(R u93 (R u86 Z1051 86) 93)⟩,⟨(R (R (R Z1628 u28 28) u64 64) u160 160),Z3610,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z1628 u28 28) u64 64) u160 160)⟩,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u7 Z714 7),(R u60 Z2667 60),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z1735 u2 2) u33 33),Z3810,(R (R Z1735 u2 2) u33 33),(R (R Z1735 u2 2) u33 33)⟩,(R Z2353 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R u78 Z2370 78),(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨(R u71 Z742 71),(R (R Z2698 u120 120) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u56 Z1189 56),(R (R (R Z3209 u94 94) u122 122) u125 125),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z1799,Z3940,Z1799,Z1799⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z2450,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u78 Z795 78),Z2784,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R (R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58) u154 154),Z3306,(R (R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58) u154 154),(R (R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58) u154 154)⟩,⟨(R u37 Z1911 37),(R (R Z4048 u27 27) u91 91),(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩,⟨⟨(R u78 (R u66 Z477 66) 78),(R (R Z2563 u58 58) u178 178),(R u78 (R u66 Z477 66) 78),(R u78 (R u66 Z477 66) 78)⟩,⟨(R u86 (R u66 Z909 66) 86),(R u56 Z2862 56),(R u86 (R u66 Z909 66) 86),(R u86 (R u66 Z909 66) 86)⟩,⟨(R u93 Z1581 93),Z3386,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u42 Z2135 42),Z4161,(R u42 Z2135 42),(R u42 Z2135 42)⟩⟩,⟨⟨(R (R (R Z620 u5 5) u14 14) u29 29),(R u60 (R u56 Z2652 56) 60),(R (R (R Z620 u5 5) u14 14) u29 29),(R (R (R Z620 u5 5) u14 14) u29 29)⟩,⟨(R u86 Z1115 86),(R u57 Z3011 57),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z1650,Z3644,Z1650,Z1650⟩,(R u37 Z2278 37)⟩⟩,⟨⟨⟨Z141,Z2382,Z141,Z141⟩,⟨Z768,(R u101 Z2729 101),Z768,Z768⟩,⟨(R u56 Z1202 56),(R (R Z3232 u64 64) u191 191),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R (R Z1843 u44 44) u164 164),Z3953,(R (R Z1843 u44 44) u164 164),(R (R Z1843 u44 44) u164 164)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u78 Z799 78),(R u86 Z2797 86),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R (R (R Z1443 u90 90) u91 91) u124 124),Z3318,(R (R (R Z1443 u90 90) u91 91) u124 124),(R (R (R Z1443 u90 90) u91 91) u124 124)⟩,⟨(R u101 Z1939 101),Z4072,(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨(R (R Z519 u3 3) u27 27),(R (R Z2591 u113 113) u122 122),(R (R Z519 u3 3) u27 27),(R (R Z519 u3 3) u27 27)⟩,⟨(R (R (R Z967 u67 67) u81 81) u91 91),(R (R (R u56 Z2885 56) u64 64) u184 184),(R (R (R Z967 u67 67) u81 81) u91 91),(R (R (R Z967 u67 67) u81 81) u91 91)⟩,⟨Z1589,Z3427,Z1589,Z1589⟩,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170)⟩,⟨⟨(R (R u78 (R Z699 u70 70) 78) u94 94),(R u56 Z2659 56),(R (R u78 (R Z699 u70 70) 78) u94 94),(R (R u78 (R Z699 u70 70) 78) u94 94)⟩,⟨(R (R u86 (R Z1127 u70 70) 86) u94 94),(R u57 Z3116 57),(R (R u86 (R Z1127 u70 70) 86) u94 94),(R (R u86 (R Z1127 u70 70) 86) u94 94)⟩,⟨(R Z1656 u94 94),Z3663,(R Z1656 u94 94),(R Z1656 u94 94)⟩,Z2329⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z2392,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z778,(R u56 Z2754 56),Z778,Z778⟩,⟨Z1213,(R (R Z3236 u64 64) u191 191),Z1213,Z1213⟩,⟨Z1869,Z3984,Z1869,Z1869⟩⟩,⟨⟨(R u71 Z366 71),Z2484,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z803,(R u56 Z2808 56),Z803,Z803⟩,⟨(R u93 (R u89 Z1490 89) 93),Z3324,(R u93 (R u89 Z1490 89) 93),(R u93 (R u89 Z1490 89) 93)⟩,⟨Z2055,Z4078,Z2055,Z2055⟩⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z2606,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨Z1018,(R u57 Z2923 57),Z1018,Z1018⟩,⟨Z1608,Z3500,Z1608,Z1608⟩,Z2203⟩,⟨⟨(R (R u78 (R Z704 u70 70) 78) u94 94),(R u60 (R u56 Z2664 56) 60),(R (R u78 (R Z704 u70 70) 78) u94 94),(R (R u78 (R Z704 u70 70) 78) u94 94)⟩,⟨(R u7 Z1139 7),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u42 Z1723 42),Z3742,(R u42 Z1723 42),(R u42 Z1723 42)⟩,(R u42 Z2340 42)⟩⟩,⟨⟨⟨(R u66 Z183 66),Z2418,(R u66 Z183 66),(R u66 Z183 66)⟩,⟨(R u78 Z787 78),(R u56 Z2765 56),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1225,(R (R Z3263 u123 123) u125 125),Z1225,Z1225⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R Z4042 u27 27) u91 91),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103)⟩⟩,⟨⟨Z440,Z2541,Z440,Z440⟩,⟨(R u26 Z873 26),Z2817,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1553,Z3359,Z1553,Z1553⟩,⟨(R u57 (R u42 Z2070 42) 57),Z4145,(R u57 (R u42 Z2070 42) 57),(R u57 (R u42 Z2070 42) 57)⟩⟩,⟨⟨Z593,(R (R Z2642 u113 113) u123 123),Z593,Z593⟩,⟨(R u93 (R u86 Z1058 86) 93),(R u60 (R u57 Z3000 57) 60),(R u93 (R u86 Z1058 86) 93),(R u93 (R u86 Z1058 86) 93)⟩,⟨(R (R (R Z1629 u28 28) u64 64) u160 160),Z3612,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z1629 u28 28) u64 64) u160 160)⟩,Z2256⟩,⟨⟨(R u7 Z722 7),Z2676,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u71 Z1165 71),Z3198,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u66 Z1754 66),Z3823,(R u66 Z1754 66),(R u66 Z1754 66)⟩,Z2358⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2477828 ok2477828)
