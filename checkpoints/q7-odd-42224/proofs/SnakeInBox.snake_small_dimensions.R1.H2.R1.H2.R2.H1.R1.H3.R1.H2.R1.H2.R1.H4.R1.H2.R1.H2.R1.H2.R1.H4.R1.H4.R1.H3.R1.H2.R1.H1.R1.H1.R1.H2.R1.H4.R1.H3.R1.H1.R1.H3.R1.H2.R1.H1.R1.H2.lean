import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2425204 : Store4 := (node (node (node (node (node (lf 286725) (lf 26391030841352) (lf 14698569875) (lf 2007219)) (node (lf 112711552868493) (lf 1369155862660448272) (lf 6510321755) (lf 3227925)) (node (lf 1677910035) (lf 55530505183301) (lf 59930162274341) (lf 3285391)) (node (lf 999903581552459926) (lf 1794255) (lf 13429734148749317144652) (lf 15033794656))) (node (node (lf 4630585349) (lf 11745468587) (lf 1098997070630109380) (lf 8523833451)) (node (lf 1433759) (lf 8855234388183685070992) (lf 105785658223678075989245982) (lf 3326247)) (node (lf 18143619768329) (lf 117111747289221) (lf 1892455) (lf 14362402902)) (node (lf 12013854883) (lf 14027432077) (lf 69826572574823) (lf 15301640259))) (node (node (lf 1237127) (lf 130304007577765) (lf 135804116066455) (lf 1153061708850118846)) (node (lf 936845489248239752) (lf 11946770586) (lf 53332690051153) (lf 3342661)) (node (lf 155033153003538) (lf 1646665) (lf 128108608659657) (lf 125354526933016)) (node (lf 125905692565667) (lf 62128917192781) (lf 8855513644349823500462) (lf 15034081376))) (node (node (lf 110511187370117) (lf 7449600047) (lf 123709622395033) (lf 3293443)) (node (lf 46730922074131) (lf 140750240546992) (lf 7181475939) (lf 3277149)) (node (lf 86321998758028) (lf 8560262142083443769540) (lf 7449960547) (lf 11544100904)) (node (lf 6912532515) (lf 132506252353681) (lf 132507057856689) (lf 139653278580836)))) (node (node (node (lf 1204357) (lf 128105521160359) (lf 46734814781461) (lf 1859795)) (node (lf 918820095555379332) (lf 11879702697) (lf 6510321741) (lf 3326231)) (node (lf 5838659603) (lf 55531042086981) (lf 59380406452260) (lf 3187075)) (node (lf 1297089471455674392) (lf 1925339) (lf 132507057823949) (lf 17047060606))) (node (node (lf 2508919334607006007301) (lf 15772000427) (lf 1098995421161226388) (lf 1007709)) (node (lf 1187857) (lf 294932) (lf 140202833862871) (lf 3178801)) (node (lf 17593863946248) (lf 7822338331541218279556) (lf 60480052543558) (lf 16107233392)) (node (lf 8338730055520019054755) (lf 1695823) (lf 69826438324271) (lf 16107724912))) (node (node (lf 22541129293829) (lf 1062946280693907620) (lf 9076770979996205891734) (lf 141304358904033)) (node (lf 5570224147) (lf 1432213954964602910) (lf 53332622934096) (lf 3162443)) (node (lf 120407194837147) (lf 44535120437257) (lf 128108608430249) (lf 1278019)) (node (lf 125905692565637) (lf 53331750363153) (lf 62129856946257) (lf 16107044943))) (node (node (lf 110512261177481) (lf 16040468655) (lf 1008925627905540248) (lf 3211529)) (node (lf 5704425477) (lf 17181376688) (lf 7181459491) (lf 3293535)) (node (lf 4228128799) (lf 8560262142083443753096) (lf 15906726115) (lf 13892911144)) (node (lf 127004935774371) (lf 5839167571) (lf 9445818464107210014896) (lf 127004935774371)))) (node (node (node (lf 1335431) (lf 6789194545579406164104) (lf 46734747664404) (lf 16443547861)) (node (lf 647215) (lf 132503030833321) (lf 53332690034775) (lf 3211553)) (node (lf 118207768879251) (lf 97926681115943859833552900) (lf 128108474179749) (lf 11275395112)) (node (lf 6644080675) (lf 6241787981) (lf 1080994218402152652) (lf 1695811))) (node (node (lf 10000375941) (lf 1053937981860438178) (lf 52232641470487) (lf 69827243663423)) (node (lf 3288604689) (lf 311318) (lf 122610245099679) (lf 3211583)) (node (lf 119309428007061) (lf 56630687899719) (lf 131407277777095) (lf 11543969816)) (node (lf 6778298403) (lf 909391) (lf 110621361574202983892762670) (lf 116561655005256))) (node (node (lf 22541666230281) (lf 1062946280693858444) (lf 119311441764553) (lf 141304291786976)) (node (lf 12013707411) (lf 17114325167) (lf 141302345490641) (lf 3293515)) (node (lf 10671579283) (lf 43985364631560) (lf 132506789159081) (lf 1695900)) (node (lf 1026915284114751620) (lf 101553901283135817486237712) (lf 62129789829200) (lf 117661971955796))) (node (node (lf 7379454313395251101828) (lf 16040452263) (lf 6241869907) (lf 3162383)) (node (lf 117108525670547) (lf 680003) (lf 15369789603) (lf 3228003)) (node (lf 6375596055) (lf 745551) (lf 1941613) (lf 131952670539816)) (node (lf 1035923583015338118) (lf 5839151123) (lf 9445818463007429755056) (lf 1035923583015338118)))) (node (node (node (lf 873787397950718084) (lf 8560118009301034123400) (lf 117112149942421) (lf 139654554501334)) (node (lf 1433745) (lf 11879653521) (lf 69825498701855) (lf 3326245)) (node (lf 963857191810515078) (lf 125908377215173) (lf 8707908163813707907236) (lf 13422878792)) (node (lf 11476967587) (lf 7315628109) (lf 1957999) (lf 14228676692))) (node (node (lf 13221666949) (lf 95119232770189) (lf 51682885648406) (lf 69827176415294)) (node (lf 9731940489) (lf 12013887643) (lf 9371954918371161129118) (lf 3350935)) (node (lf 972878684850667668) (lf 127008023060679) (lf 9076843046387410583718) (lf 10201194520)) (node (lf 6778298373) (lf 1958095) (lf 132507192058031) (lf 14227767375))) (node (node (lf 9740061028098951421956) (lf 7449485359) (lf 119311441666201) (lf 3227907)) (node (lf 14161240211) (lf 17248542905) (lf 140752589668560) (lf 3227987)) (node (lf 86322065875085) (lf 128107668906183) (lf 1925227) (lf 15302099044)) (node (lf 3154452519) (lf 132505178579089) (lf 62129655382064) (lf 131955623329876))) (node (node (lf 86321394720901) (lf 62125695688745) (lf 14967070875) (lf 3293455)) (node (lf 117108525670533) (lf 1728707) (lf 1876069) (lf 3244397)) (node (lf 12819095707) (lf 1695949) (lf 7584194661) (lf 1409103)) (node (lf 26940786647049) (lf 14698586323) (lf 8188084306) (lf 26940786647049))))) (node (node (node (node (lf 286739) (lf 26391030824968) (lf 1744981) (lf 2023651)) (node (lf 95118293049477) (lf 97318524526761) (lf 6241869909) (lf 3211543)) (node (lf 2080579607) (lf 55531042054213) (lf 59380406698052) (lf 3309935)) (node (lf 53328528793625) (lf 1925327) (lf 132507057873125) (lf 15302230116))) (node (node (lf 2483200005) (lf 129204361732267) (lf 972894631594852500) (lf 8523833435)) (node (lf 1695903) (lf 1466531) (lf 123710025195735) (lf 3195179)) (node (lf 18143619751945) (lf 125907840311429) (lf 61029808365639) (lf 15033491552)) (node (lf 15235080355) (lf 15906480325) (lf 62129856897071) (lf 15302418532))) (node (node (lf 1368199) (lf 130304007577741) (lf 9076798002144061571270) (lf 1153061708849987774)) (node (lf 1204243) (lf 1564735) (lf 53332690051105) (lf 3211591)) (node (lf 155037179559963) (lf 44535120453701) (lf 128108608659625) (lf 131951596797976)) (node (lf 95119098552453) (lf 53331750395921) (lf 9372026984762365821102) (lf 15301640271))) (node (node (lf 110512261111941) (lf 4058562945784431853606) (lf 1008925627905638600) (lf 3326211)) (node (lf 5704425491) (lf 17181425848) (lf 6778806307) (lf 3211615)) (node (lf 10537304204) (lf 8560226109437932765320) (lf 8255299691) (lf 13087604776)) (node (lf 6912598055) (lf 8855446076609906966728) (lf 141303419347153) (lf 139654083887216)))) (node (node (node (lf 1335429) (lf 128105521160357) (lf 51132995510293) (lf 1859763)) (node (lf 918828891648401540) (lf 132503030849705) (lf 6241820749) (lf 3195163)) (node (lf 5838725143) (lf 55531042021381) (lf 130307497681093) (lf 3219847)) (node (lf 1297089471455674384) (lf 1053962173398220994) (lf 132507057823917) (lf 13422362691))) (node (node (lf 10000343173) (lf 11745452195) (lf 1098997070629994644) (lf 893021)) (node (lf 2214731785) (lf 4228177943) (lf 123710025162911) (lf 3260721)) (node (lf 17593863929864) (lf 8412634141899923931268) (lf 60480052543526) (lf 17046757502)) (node (lf 1351717) (lf 663631) (lf 69826438291503) (lf 17047249022))) (node (node (lf 22541666164741) (lf 8707655931444491223180) (lf 9076798002144061472918) (lf 17249067249)) (node (lf 369309464572100627) (lf 1564847) (lf 53332622934048) (lf 3195211)) (node (lf 10537361555) (lf 43985364631620) (lf 132506789388489) (lf 1597596)) (node (lf 774711505958748292) (lf 62127843385361) (lf 62129856946225) (lf 16107823216))) (node (node (lf 110512261243017) (lf 11745452199) (lf 1008925627771322520) (lf 3227913)) (node (lf 10182981044251920580612) (lf 1597507) (lf 106993846205060452603936802) (lf 3318163)) (node (lf 6375612447) (lf 647245) (lf 15906726059) (lf 116559507521576)) (node (lf 127005338443943) (lf 6107603027) (lf 8892402629997261095088) (lf 127005338443943)))) (node (node (node (lf 1335443) (lf 8560118009301034123428) (lf 414377900465750036) (lf 17114783975)) (node (lf 1216014783430770704) (lf 11879686289) (lf 69825498701915) (lf 3244321)) (node (lf 118208171548823) (lf 117111747322053) (lf 130307497435301) (lf 1409159)) (node (lf 6644097059) (lf 7315529805) (lf 1080994218402152620) (lf 1597519))) (node (node (lf 11074117765) (lf 97318390292645) (lf 47834326425623) (lf 69826438225983)) (node (lf 5436088337) (lf 12416524441) (lf 140202699612319) (lf 3244351)) (node (lf 119309428007049) (lf 12027664488512367419458) (lf 9076870068535266394310) (lf 10201096216)) (node (lf 2751766533) (lf 1712335) (lf 132507192090855) (lf 117661166649416))) (node (node (lf 40133852274697) (lf 1433647) (lf 119311441764505) (lf 3162371)) (node (lf 10403111059) (lf 17114325151) (lf 1153045214564909264) (lf 3342667)) (node (lf 14698143899) (lf 43985364615176) (lf 1080992019110461640) (lf 14228357204)) (node (lf 1026915284316102788) (lf 132505178579145) (lf 62129789829168) (lf 123159530176596))) (node (node (lf 7379454317793767399558) (lf 16040583343) (lf 6376087635) (lf 3211535)) (node (lf 86321931657349) (lf 811075) (lf 15772475619) (lf 3309923)) (node (lf 6375858207) (lf 876623) (lf 62129722712165) (lf 1409091)) (node (lf 1384489) (lf 6107586579) (lf 1007715) (lf 1384489)))) (node (node (node (lf 1089541) (lf 8560118009301034107016) (lf 134704738771141) (lf 1040507)) (node (lf 1695889) (lf 16174686377) (lf 69825364451415) (lf 3211559)) (node (lf 1253401) (lf 117111478853765) (lf 9003056068993060733092) (lf 1105999)) (node (lf 12013838499) (lf 3984911095072614285324) (lf 62129856929895) (lf 14362001475))) (node (node (lf 13221798021) (lf 130303739125925) (lf 47834259308566) (lf 69826371108926)) (node (lf 14026940557) (lf 12752142506) (lf 9371954918370892693662) (lf 3178821)) (node (lf 972878684850667656) (lf 7896134315035445444742) (lf 9076870068535266164902) (lf 13892780056)) (node (lf 10773348921001831055364) (lf 1712209) (lf 140203907735727) (lf 14228774996))) (node (node (lf 9740205143287027277828) (lf 4228243499) (lf 123709622493385) (lf 3252619)) (node (lf 7748434236364146507923) (lf 17248542897) (lf 140752589619408) (lf 3277139)) (node (lf 86321998758028) (lf 114912455598217) (lf 7449976939) (lf 15436316774)) (node (lf 56628003282983) (lf 132506252353737) (lf 141303419363537) (lf 125358687682646))) (node (node (lf 95117487743109) (lf 62125695639569) (lf 14698569883) (lf 3326223)) (node (lf 702645114753925252) (lf 1859779) (lf 59930162520133) (lf 3309933)) (node (lf 14966579355) (lf 1679555) (lf 62129722662989) (lf 1695916)) (node (lf 216195324652584968) (lf 14295916691) (lf 2023669) (lf 216195324652584968))))) (node (node (node (node (lf 1161964990027153412) (lf 101716705222823) (lf 51132995625029) (lf 2023635)) (node (lf 112710479093893) (lf 11879702701) (lf 53332555767885) (lf 3227927)) (node (lf 5838675991) (lf 46734143692805) (lf 59380406698020) (lf 3342703)) (node (lf 53328528744465) (lf 1794243) (lf 132507057873069) (lf 15436447846))) (node (node (lf 4630683653) (lf 11611234467) (lf 1098997070630109332) (lf 8255283293)) (node (lf 1695919) (lf 1466515) (lf 140202833862875) (lf 3309867)) (node (lf 17593863946260) (lf 125908377182341) (lf 61029808365607) (lf 15301927012)) (node (lf 12013887651) (lf 13758931085) (lf 69826572574767) (lf 15436636262))) (node (node (lf 1630343) (lf 130303739076749) (lf 8191327264458147414166) (lf 1153061708313116862)) (node (lf 1543675923) (lf 8523341871) (lf 53332689952801) (lf 3227975)) (node (lf 87421711769747) (lf 40136939708425) (lf 132506789404873) (lf 11275567144)) (node (lf 125905692598437) (lf 62127843418129) (lf 9372022478413690945710) (lf 15302516836))) (node (node (lf 92919001391241) (lf 11879702699) (lf 1008925627905638552) (lf 3350935)) (node (lf 1677893637) (lf 17181425840) (lf 7181492323) (lf 3244383)) (node (lf 1302559) (lf 8560262138234951729288) (lf 7449960491) (lf 109962437656616)) (node (lf 10847144907794660253730) (lf 8855378520966094717072) (lf 132506789224625) (lf 10847144907794660253730)))) (node (node (node (lf 1597573) (lf 128104984289417) (lf 50583239802948) (lf 1728691)) (node (lf 647185) (lf 16174686383) (lf 12839366271999406669900) (lf 3244315)) (node (lf 10256777031044749778962) (lf 97926090784102505085681668) (lf 134706081112293) (lf 10201653272)) (node (lf 1335331) (lf 1679437) (lf 132507057627309) (lf 13423370312))) (node (node (lf 11074084997) (lf 15772016811) (lf 1761367) (lf 8188166236)) (node (lf 3288473609) (lf 507942) (lf 140202833862815) (lf 3309873)) (node (lf 101715094462613) (lf 8412670172895966150788) (lf 56631426072614) (lf 10470227992)) (node (lf 2751766563) (lf 647239) (lf 110620845065368920025317422) (lf 13422420040))) (node (node (lf 40133852209157) (lf 1062946280693907596) (lf 9076798001593970114710) (lf 17249067233)) (node (lf 10134659219) (lf 1564831) (lf 53332622835744) (lf 3244363)) (node (lf 120407060603027) (lf 360328107062231048) (lf 132506789388457) (lf 13423050824)) (node (lf 1026915284316102818) (lf 62128917192721) (lf 62129856716849) (lf 17046683727))) (node (node (lf 6198790635083801870468) (lf 12819226795) (lf 1794139) (lf 3326217)) (node (lf 86321931657363) (lf 565315) (lf 15504023779) (lf 3342687)) (node (lf 2080595991) (lf 745549) (lf 16040943787) (lf 117659019165736)) (node (lf 783718705347707014) (lf 5704933395) (lf 9445818464107209818288) (lf 783718705347707014)))) (node (node (node (lf 1597587) (lf 8560081976655523119240) (lf 50583239688212) (lf 17114783959)) (node (lf 1187975) (lf 16174686381) (lf 69825498701911) (lf 3277089)) (node (lf 711652314142883974) (lf 125907840344261) (lf 9003074085041039229124) (lf 1105987)) (node (lf 441375855776923683) (lf 6241755205) (lf 1080994218401956012) (lf 1695939))) (node (node (lf 13221601413) (lf 97318390292621) (lf 52232641372183) (lf 69827176546398)) (node (lf 5436219409) (lf 12416516248) (lf 140202699579551) (lf 3277119)) (node (lf 828746454143238280) (lf 12027736546106405347394) (lf 9076870068535266394278) (lf 13087473688)) (node (lf 6778331173) (lf 1695943) (lf 132507192090799) (lf 125357748158536))) (node (node (lf 40134926016521) (lf 3288719399) (lf 123709622509769) (lf 3195139)) (node (lf 12013723795) (lf 17114325151) (lf 123709958062288) (lf 3178833)) (node (lf 14698111123) (lf 119310502125765) (lf 1080992019110232232) (lf 14362574934)) (node (lf 1368103) (lf 132506252353741) (lf 508967238280806448) (lf 125358553464916))) (node (node (lf 1155085) (lf 8781505959783715651750) (lf 4501428942933745877018) (lf 3244303)) (node (lf 117108525703317) (lf 1614019) (lf 15504007331) (lf 3342691)) (node (lf 3468267126628559306774) (lf 876635) (lf 7584194667) (lf 1597612)) (node (lf 26940786663461) (lf 102157552558725185994768402) (lf 1007699) (lf 26940786663461)))) (node (node (node (lf 1409359877) (lf 58827026554915) (lf 119311307415701) (lf 1007723)) (node (lf 1302663) (lf 132503030800529) (lf 69825364418591) (lf 3227943)) (node (lf 18143619768341) (lf 125907571875973) (lf 9003074083391570215076) (lf 1695879)) (node (lf 15235063971) (lf 14027432133) (lf 69826572574827) (lf 14362894422))) (node (node (lf 7231862348606289805445) (lf 130303739125901) (lf 51682885550102) (lf 141304358887647)) (node (lf 14026940553) (lf 12752142490) (lf 9371950412022486253726) (lf 3195205)) (node (lf 972878684850651272) (lf 8486430125394151096454) (lf 9076870067985174806694) (lf 116558433779736)) (node (lf 95119098552483) (lf 53331750395977) (lf 140203773485287) (lf 14362001487))) (node (node (lf 9740205152083120300036) (lf 4228243495) (lf 123709622493337) (lf 3260675)) (node (lf 1220629) (lf 17248493745) (lf 1859683) (lf 3342675)) (node (lf 10537353364) (lf 128107668906181) (lf 7315742819) (lf 16107405424)) (node (lf 6912548903) (lf 123709085524113) (lf 132507191877809) (lf 131955757547606))) (node (node (lf 95118293082253) (lf 1369121227842846736) (lf 122060489244826) (lf 3178773)) (node (lf 954846693886673028) (lf 1613893) (lf 59930162520101) (lf 3211631)) (node (lf 14966579351) (lf 1794253) (lf 7584194637) (lf 14228488276)) (node (lf 26391030841380) (lf 14698602707) (lf 2007267) (lf 26391030841380))))) (node (node (node (node (lf 1106053) (lf 101716168335497) (lf 51132995624981) (lf 2023603)) (node (lf 112711552966797) (lf 132503030849709) (lf 6510321749) (lf 3277079)) (node (lf 2080563219) (lf 55530236715013) (lf 55531914428452) (lf 3252619)) (node (lf 1297054836638023696) (lf 1925315) (lf 130307900350637) (lf 16107536496))) (node (node (lf 4630814725) (lf 129204227498147) (lf 9002984002601856041108) (lf 1007725)) (node (lf 927837191354318982) (lf 303125) (lf 123710025195679) (lf 3326251)) (node (lf 13745371906056) (lf 8412670172896167502018) (lf 61029808136231) (lf 15436144742)) (node (lf 15235113123) (lf 15906480269) (lf 69826438324327) (lf 16107044931))) (node (node (lf 1122313) (lf 792728653582860428) (lf 9076798002144061571222) (lf 1148553160883421374)) (node (lf 5570207763) (lf 8523341855) (lf 53332555735073) (lf 3342663)) (node (lf 10671595675) (lf 44535120453641) (lf 132506789404841) (lf 1409180)) (node (lf 125905424130181) (lf 62128917192777) (lf 1974385) (lf 15436734566))) (node (node (lf 110511187435657) (lf 11879702695) (lf 977398781112287384) (lf 3178761)) (node (lf 5704458261) (lf 140750240546992) (lf 6913024035) (lf 3277151)) (node (lf 2214846487) (lf 8560262142083443769480) (lf 16040960235) (lf 11274936360)) (node (lf 96218610196643) (lf 1728595) (lf 9445818464107210014928) (lf 96218610196643)))) (node (node (node (lf 1204359) (lf 128105521160329) (lf 50583239802900) (lf 1108019663920054450)) (node (lf 647199) (lf 11879686313) (lf 1826911) (lf 3178785)) (node (lf 87421443301523) (lf 97926681079912863791333380) (lf 130307766132933) (lf 1278087)) (node (lf 2617548835) (lf 5436448837) (lf 130307497500845) (lf 647235))) (node (node (lf 13221568645) (lf 15771984035) (lf 52232641470535) (lf 2089087)) (node (lf 5435957257) (lf 507926) (lf 140202699612375) (lf 3326257)) (node (lf 101715094446217) (lf 1630279) (lf 60480052314150) (lf 92369177608216)) (node (lf 55528088969251) (lf 778319) (lf 110621361578709332567638062) (lf 13893173320))) (node (node (lf 40134925950981) (lf 1062944631225090188) (lf 123709622509781) (lf 17248952545)) (node (lf 10403094675) (lf 2089151) (lf 53332488618016) (lf 3260747)) (node (lf 14698127515) (lf 40136872591368) (lf 128108474212521) (lf 1278031)) (node (lf 1026913085091496068) (lf 101553310987325458780586000) (lf 62129722499121) (lf 17047347326))) (node (node (lf 7379382255801213173892) (lf 16040452267) (lf 6376104027) (lf 3244301)) (node (lf 117108257235091) (lf 581699) (lf 15772459235) (lf 3195235)) (node (lf 4228112407) (lf 876621) (lf 1071986469458690218) (lf 125355600674856)) (node (lf 1035920284480454790) (lf 6107619411) (lf 9445818464106941382832) (lf 1035920284480454790)))) (node (node (node (lf 1597603) (lf 8560118005452542083208) (lf 119311307530437) (lf 16577781975)) (node (lf 1302673) (lf 132503030833297) (lf 53332690001951) (lf 3178789)) (node (lf 963853893275631750) (lf 112713432342661) (lf 9003074085041039229092) (lf 1597575)) (node (lf 11208532131) (lf 7315497029) (lf 1080994217999302828) (lf 14227767363))) (node (node (lf 11074183301) (lf 130304007577771) (lf 51682885648454) (lf 69827176546366)) (node (lf 2951695242168969035784) (lf 12819194011) (lf 8265145767599913156766) (lf 3309887)) (node (lf 972861642219094152) (lf 12027736550504854511682) (lf 8781695141208057757862) (lf 109961363914776)) (node (lf 55528088969221) (lf 1827023) (lf 140203907735783) (lf 131954818023496))) (node (node (lf 40134926082057) (lf 4228259887) (lf 123709622509721) (lf 3219847)) (node (lf 12013756563) (lf 12819308721) (lf 140752589668568) (lf 3342673)) (node (lf 981871590655615122) (lf 110514274869385) (lf 1080992018976014504) (lf 15033663584)) (node (lf 2751782947) (lf 123709085556881) (lf 62129789599792) (lf 126458065109076))) (node (node (lf 147339658502148) (lf 1450033) (lf 14967070931) (lf 3260687)) (node (lf 117108257235077) (lf 1630403) (lf 15772442787) (lf 3195245)) (node (lf 10671579287) (lf 12175328519692063703106) (lf 7315742821) (lf 13423181896)) (node (lf 22542605918217) (lf 14430150867) (lf 811091) (lf 22542605918217)))) (node (node (node (lf 2483101701) (lf 163834346455083) (lf 134704738771093) (lf 1007707)) (node (lf 1433735) (lf 16174686353) (lf 105784551419033653416149022) (lf 3309863)) (node (lf 13745439023113) (lf 125908377247941) (lf 9003074085041038983332) (lf 14228185172)) (node (lf 11476983971) (lf 15906513101) (lf 62129856929839) (lf 15033983072))) (node (node (lf 1122439) (lf 97318390243469) (lf 135804653084887) (lf 1153061708850118878)) (node (lf 14027202705) (lf 12752076954) (lf 1843297) (lf 3227973)) (node (lf 1269787) (lf 8486466157489704943750) (lf 132506789404901) (lf 117657945423896)) (node (lf 125905424130211) (lf 62127843418185) (lf 140203773452463) (lf 14362992726))) (node (node (lf 92918464454789) (lf 7449468967) (lf 119311307448473) (lf 3285391)) (node (lf 1677893651) (lf 12752191664) (lf 6913040483) (lf 3195229)) (node (lf 10537353356) (lf 128107668906121) (lf 7315742763) (lf 17046929534)) (node (lf 3154436131) (lf 132505178546321) (lf 141303419347177) (lf 131956697071716))) (node (node (lf 112710479126669) (lf 1369155862660497424) (lf 53332555817045) (lf 3195157)) (node (lf 1237015) (lf 46734412161093) (lf 55531981545509) (lf 3244399)) (node (lf 14966841503) (lf 1925325) (lf 7315693645) (lf 14362706006)) (node (lf 22542538801160) (lf 14430134419) (lf 2007251) (lf 22542538801160))))))
set_option maxRecDepth 524288 in
private def p2425204 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xddc1f5849b081e038c086498187d2252446a830501c60a9c10181fd00aa0d140ec843b02161fb63f68092927f24fc206428d859e0a34325888b028e0afc15e86070546248c320497b87d2252424a897a92ff0acc17482df0ca20b0c425854d055a01940ea821892fb192c2db85e88d1f1a3c049469181c618b42ba82a706ee1b3436587070e16196434880051212075c02a81fe92f713241a1843692f31c84247844492ef13b430b853c92eb075c0ca49738b3214f2355c1dd0562074c0fe8055021a09fc34387010d5525c60ec88ec92df024c0c3868f8ce21c24347496d8b16071428f466592da1cb43ae87490e9e1d1407382a9081e06cc0d685f507da0fac002862d0cc615d42be866492db1cb43ae80e70552103c20a81ab0bea0bf431685710af21d642a7851e92d7184c2de864092d319344a7444b83ba16842974445888a181422549678c2e0ce4225496581ce103a4b1c1dd0fd60ac40ff810b0592016c33586b292c309e413d889f8592227c04946778e0219da4afc2b505bd25760c7802711d9256e0da8782928b251420a4959892a24524abc8650499255616189150e56212a4a9c0e70e590cb617a832c92a30b0c172494f859e0b92439c041007e21cc386494d836a221a4a5c2b305d125261f4840c928f214c15d46bf88120e5c2fc830f0aba1af435d86bf0e161c2438386690ca61be4002858103ae07f40ff827b00b5251617e851e9207240c1548415081e14044a1c5f50c59240e153893f12061034313894189f617e249fc5f70812141a49ec111088d24ee2b8851e8a33071427685189273153428f4937858624d62cc863690471664411493385861faa144c299051124c603280c0925f0ee41d985ee925b0b3c173451f8a3e17f428c492b87d210ea494c3c70bb1249e07f848f088d249627684ef0b89248e2b68230924306f448fc225048d247611281a8923706ac0de81c30552006406e89198296057248bc3ef092210da48ac61b0c71244e03e81629223187c30e8376921f1c243298004921b1c1c35f490b84aa174a484c0e7030d241e0828126920b01ac10c46c9890e17641e3838f0d9119ae383866a9207121c47888a78c5a0a9c45349018c2613d430748ff8852108c1fb846891fb1b4c1bb48fb836a080a47cc3c906a123de304853c8857039c0954423884617fc21548f586061042479c4e509ce1fea478c487081d239e47388ef8bea103a476c10302021ffa475c1b50551232e18188ca91d30f1c1a948e7882a18b417e85710a3923962bc88c691c7041415748e1866214b246fc293050a029a3f8c27d0fe2024a46ec5990bd9195e32b88db8ce6024a46cc4df0a51235e08880da91ab0fa420748d3874a1472468c53f0a2d233e1e384ce919b1b341bb48cb89be140a464c4c30249231e1818508918b141c2fb841091870c0c20a48c180ae04aa45fc0dd117b06ac15448bb8a86145a45cc08702c522de0738410916b039c15448b384ee0b7a458c3a702c51b862a885f08d9f1b8432fc3770cbe1b3a457c08704a122b60ee852c9157015c09348a9863a146a453c5f30a0922961e38350914713b430b83390a8214e2450c1dd03f9074e0ee81fe839b073400581d2913f19dc38086b48cfb001407586530e1219f244ec1c90382006244dc31f0841226627683190a82146a44bc611038e0c9428d4895859e1902145c28b014d224e30d862c91230fdc3f2c6110fc9223e2c184ef0a29223607b842691170a7c14680a68d9318b42fa861f0c3a103c206837701d20c3c36487090d7522262fc84050a05221e26f8504910b1c2c32a433f867e152419d4883857a11e432348818ace170c139826f057521fe1d983b90bd521f617a82fb0a3921ee2ad85610a0521e60bd8479097121de1f4843890eb0d3c057834a90e7118409b486584422192438c3190a2921be2d085d090db0ce4226486b8d960dda434c23d02bd06060a3818090cf12a430a864290cb051c0534863890e1052332c3770cca1b4a425c2cb1095218624a863890bf1824212485d87b6118426d42d585a20b5242dc219032e086a42cc487099d215e112824890ab0b0c15e4853854a0a8c00c485189da1452427c3390c2e1122426c6110632146a425c2cd014d0a2614480a690930b3c15e484787f2109241bc6110c1213c441b8426908b1854223468b8e161a2a421c28f05361e1a420c28f107f07142a782148d471c2c351483d85660a3c10847998f32006241dc4df0a0d20e638f87bb014d20de0778018906b0fa4208483387f6036a418c17b02ad20be2d1859b105b024c1bb867310571c2c365482987ee1122413c17701a60452412c4950995208e2478634904305e423e481f83ba14aa40ec58b052e094405d85f090370fdc221481981de0fec212481785360b9a40ac0470251204e049805d0ce21c243334811828e0af2407c07d04a12036363880b8126199433d4809833e07c2403c29505c91fde15982d30536029c03287f6900b0bf420848038b16145a400c4010c1d1ffe00280930caa1ff638586728cb7001432d86588ff700141bb86590ff31c1c36647f78432086c0cb81f08feb0f8414e85ee8fe70014332866285ab0b5405347f18ce21c2435447ef870e00623f6c6730cae19540eb80048fd7077415647e9820a10ea3f3c1e30b4614aa3f2c3190841) (q (ReplayFast.packedGroup 6 0x1e7c39a80fd090e039c0b1815d116a103c03e81470356029c11085f5049215c44344245923626ca087c99d109500a6087879107521e541d983b710ae136426a864d0c9e118422b87cf0f961ebc3df861b07d204bc2fc887d0ed2247c16182c505be04c40b1815d00ea020c0a58853003208940148245049206ac44e88e50f89091626e8571048a224c0d48483091607544d282b1079604242748092805303a40d9804f060a00a248fc76907d2186c2fc84dd0f961e441da83a907720ab415787eb122a18dc0ea81d70f8e126c2ce85370aae13e427586f50de21ae438386630d9a268c43fc48b06ed21f61db83b310ae135426c864f0f9611843d7864d0f9e186c22b87bf0f2a0acc48d82df05860ab415789150c6e075421a85a1042608443e38543008e1f14181834e90af1e541db83b90f82215c43e82b30ed214343e2887f05ca194432389570c0e058c0ae82bb0106052c4c7487f876a0ee416182cf055a1fac3e781d50f8e24544bb84950f7d21f617482df059e194242bc487076a1e541d983b7077221f43b4850d0f8a162c43f85ed0a9614fc32587af0f8e1f3c4bd87eb03ba1efc16182b105be03fc222813102c60574041814b0032227442b487d890e1e54159891b05be0b0c15681d50426153448187c483df168431b410f933e0b9416f82b303de1934327810e90cb0bcc2fc412f858e0abc0b88914821f04bc087800d002e1eac3b189bf10fa0aa406e815d028e029c1108249039e13e430d87a90ec6270c16382530552038c07480dd0f260bac08d867b0c5a15f42ba88650d7e10342fb83eb06ee1b3436987070d7219643538005043e25d2432c7630f521e4c175800d06f60d044c083e500e21e7422b84d5026e123c07f863513820ac233dc61b0906122c3158407134a19ec2fc412f8ae204bc48f89990916120c2b8891f05d61e4c3d487ab0ec6186c43280dd01d2038c153840702c605742fc823d028e029c12989c3058e269433dc4e9012609ec057820289d319ec33a86b90e0e1b4c32c837709d20012432c91f0f561e4c1c282f705d60be42b882a9035606cc0d68865047a0afc0a380a704a6270c16389a50776258c26a848f097a18d42cc85a104ea1e940ea8617056203fc22449638f260bac23084570f1a1e741f48963106926962e885d90b3a09ec416496387960d0c049843b0cea042432d491f934a269c473c8bf02c50a5e06e82a8825f15c4489812f01ba04c409683bb09a20a5c3d588930916120c48f82a905d60bdc3c987a90f561d8c0d681b50c5211143ce85d107d216842ce85f906ee13ac36687070de11aae11382488a1b121c481438782d61322097c07d122604bc06041ef933e0b7c15982e502361aac317864b070e043c17d82f505f2005c17b879f0f521d8c24389bf120621f43d182a901ba03a40ae8147014e094c11082bb0c02181c28a88e7068215040f787a504ea077431e82b103fa03fc13d844d12c61e721c3c50d052e1e7c3b1848706f60e1c2c8801705ea0bec2b888690be617d447880dd02c6057411e8245028e0aec05386010c0e146c473854103de1e9413a89c583ba166429548e78f521e342aa83c70b7e1324247864690d3121c316450d80fa244c06e8957026204bc17d82f506f60e1c17b879f0182164424382a907c606ac1b2850d11cd1aae4cf82df05660b9408d865110d20bec17a800d002e1e7c3d58763090e186c4498571137e21f415480dd01c605740a380a7044209240e789c3058e1aac3c6854b0a2a180415d46ab84a60bdc17d85c712f61aac3ce87a50c2e16e429f853293870ab431b89c183aa166413a487d835606d412487a3044221f40538601102126fe03e8913117e09424dec30306951a460748690937704c426b499f933e212a4dcc237057526d627881a8936726cc4d289b4933b01f44ce816302be00dc0a580fc936f009c329c0050376194c3848696852f269414b4943890e250c47849b590ca058c0af8247029e052c2b580fd071600ac1cf80c09367092412882250106006442989b182960af24d7c25f031e120c245849f0dca1b8c383870b0cb21a74365800506ee06cc2d381e4852f255c0b14287852e0a1c053486990d2043a4d6c0ff03aa0ac24d5c00509d6198c35c86f492af03b4079801910a608e611282ba821f043c4d58957010608e44a3495792ae057a4d5c07d1226093407680f3131d26a62da856e934f043c43289a5810608f44a3486582be2194123491f80fa244c06e80ed01e60aa400c81ab123d21a62c685850716053c43482be821f094403e8251049222bc0418221044a08a442980a700320e2c0a380ed021e100406d49a391aa0424074800493430ddc2d686cb0e161bf24cfc07d122622fc4cec15f056e091a4cdc3a90f221f2c3e7873b0ed2039c4c8c9911125266644987aa932f08a415d49958af218b24c9c8f10bea18b44c8c57d0aea261a4c7c225003126362c5851e9317150c19e84429307001433186b90da61bd41bb84eb07d617e24aec61b0586212c4c182af055a18dc05480e704be0aa44ae841491bb193c17282c3109618dc1f088dc851b0a344a74989859e19124c3c2a9081e06cc0d683ed07d61fea4c0c98104f209ec2e58635130b127424d882c9307186c161884b055e18dc48a80a90b4a05c4049867b0cea1ae438386d30d0a) (ReplayFast.packedGroup 6 0x94e38582528db71c2c36f46bd8e161af233fc70b0cfd19c6384867089d71bcc27546d98de213aa368c6f509d51b2637784ea87eb1b641fa46798dba0fd233ac6db07e90dde3688376812719e404946718ce2024a330c6750125001633080048cbb1974002428d8d920a323fcc3b113411fb617988f28def0ee444046d385f620da365c2b3102d1b2614a891e8a33150c28c46bf87f211f219fc2f7067d0fd617883f489d70bcc27545af876216ba1e8c3ab07a10c3e176830e8b5b0ec42d645b1876216c2250c3af0941127e1d7849e86230bb4188430d85da0c321e7c3ab079d1a9e1dc89248d23184444c432985ea0ca2038c03f00e101b601f806c80df00fc0374073807e01ca1f2c3b307c90f8e1d983e28233010408c41158082045233dc26b101117061dc85c083db010c0f641f1808607c225cc3b709710c9e17a832686570bd419545c38772170a25ec3b7097912de1db84b689770edc25d433b85ee0cea2e2c3b90b890cf617b833c822f010408b467784de248a339c3b710f1196602088268cab0eec2eb455f89be14aa274c44d0f7d04be32684a909ad00a601487510052157c3a4874f0e5a039c1548659025e0ad43a282df036606b4161884b055a0abc0548970825f00a43af812f0c36157c39686550eba039c15481ab0e9e1d242748893081e10544ca85710afa15d41f483eb05fa1d644ae83770a3e0b9436585430ca21c2c3ad84bf0dc6168424f863489d307cc09780e705521d3c3a484870c5613a416281f30c361d3c3a4888910fa1d642cc859d0b4218cc43f875b0d96150c276870b0ce6024c415874d0cc61d54332c617067214ca331c3e9020a10e232cc72d0caa1d7407382a903561d2c201894f059e193416f8757056a121c4788665082a0f9c2fa83e908d61d3417e899510d21d541e387590ae21854264851f091e262a32ac0e7055206ac48f875f025e1b243a28655112610542b882fd0a0224e43ac46558c361d3c3a484870eae193c4a382e48abf00a4348861b02361d243a7812f0abe1d7435387450caa03a4071866311260a9c2be85750af2260c32c82c50bf2103435f89810cee07740eb89aa8cc71d3c3a480e301d20a9c33d827903b207f232ac12f0e9e1d244bd82a90eae26440d681b30e9e1d2430d8483091618ac3f682c5134a0eec32a80050cc616742d086f68cc718d42e9848f03ea1354158845702121d5232ac6630caa1ae438586d30ce621fc049859d04f6174a3f6c61b0c6e1fac2ce86f790a61fe443f46a785660b7c161884b0d130ab4157806503aa03fc10888bf0269157e097874f0e9218bc35387450d9203a407187ed05ca157c32787568abf038c07485c7025e1d3c30d811b090e21a428682a70d120b142e3874f0abe221431984cb09920e4c059858101261ff437b48858abe1d643a787490c6a263c24a84930eb61d5429f84ed0c2e19dc0ea81d7114614e4002874d065e198c32a86b90e161b4c339837701260e5c43a4677856207f40ff810d015a1a1c32bc6770125157e3ac874f0e92156c2af855d0c6a263c2fc84950eb610243aa853f09da185c44281d503ae228c29c80050e9a0cbc32a834f00aa195a442c2b1032a043400288850d051a2630d89150c6e0ab415787eb092a156c0ec810d0b5a1a2435c87048fdb0b0c42582ad01521b360ec87ec8d931d3c3a4861b055206ac0da87590b1623743ab848710d223c420a85f705fa0e5c28f89870a7e156c40f875a8d4f0acc174864f0eae25fc24389030eb11a46014895702361d243a7875d0ebe253c167864d05be1d5c15987450a1a25ec07480e30d22189c24385f5081a1b2413c86a712c205cc0b484ca8d4f187415687eb03ae001433186b90da61c1448885b107821742348c7490e9e25ec07180e90a1a121c3af862d054e15f42ba89830cb2103435f83c7119e13240b48691091e12443aa89610c2a175c2cc86468cb317dc1f583770d9a1b4c38386b90cb21a9c00281d7032a096c10f498f83ba14bc29581ff0bee10341a286be93070ab43f581d7130525ee243899292af1d7c48fc64b129d21fe241887e90a71bc432c82a9036606b40da800509d6043e1f685f8805300a408783b707660ea43c8873b01ce0aa448f87c109b2193432787cf0c3604bc42982b513360b7c4a3c2c311c60ab415789150c6e04044d74853821e00a439d80e70f220ea4154891f0f820edc1d984d90c9a1f3c097864f0f9606ac3ca840303e613a416182c512ae020c4298947044a26c400c49478f2a251a4b1c1050561255e0f987cb076a0ea41c183790772057c0b18251029615c42c880fd007221f42d087c70a8613b428d85fb0a65247e0d583b50f2a0edc24388f1082a0f9c2fa83e905fa21a43df85710a02092412887c5044a020c00c814b02ba033448dc44d113b180c2fd851c911322242fb84ff116d20ae1e580530bb202c4215469b893e0ddc41586e289d3039c30d82ad055e18dc48a88e3031e040412f85a103ca26bc34d84150e16009c129c655000909162478914821f13a40148403021e0b9416f864d0c9e0ad40f984030052043c1228015001a1e4c39a87ab0f5203f4073812f02c60574154807d028e06ac0538253044209242b8887d0b32168413a81eb0f4921f62e985d110af02d43f844e98052100c08782df056a100c1228015001a))) (q (ReplayFast.packedGroup 6 0x289421b4aa581ca037c1294aa3813201ba550c33108792a7e082812902d2238a54ec18502512a6e0fb8126953305f408a4a97890e132a54ac577035e1fea549c3c91245287650e8128952303d409c4a8f89022332546c497092220b2545c57912992a260da8508950f06d40fe4a8585fa10a2541c5a50b3a20b2540c3c710dd29fe1f388f094fb168c2eb4a7b86620d4253cc5a111b129de2f9862c94eb015c0ee81d3056206cc0d688ec94e70bf42814a718186094a537c3c7099929b6224844302fa29ae066811494d30cc42974a5994b21452532c62114c9270e1f484368ae715cc4e14a6787ee1082532c6231059298e07f844494c317dc2944a5f89e6183a52ec6230c69223618d888c92e30f344b84a5b865e10f252cc03b0651295e3f986c094ab0f1c2eb4a538bea28da528c29905d1293e0ee8962949b13b429c4a4b8c1a1092524c2b1055a19740b786870219291e12986c3066529160dc82a884730a8c11c428b853a0a2a521c3330d8a2332406c52b0a52076c4068332948303d42124a3f884a00e41954a3d87de0fc43fd4a3b8c220c6428d8a398bfa18242134a37892a18d24d0c437134218d251ac27103d928ce1e6818510b128c62b085f8905f17642e983cd078220ba517c5ff0a2928b60458162901f0a4c4074a2b87da1042514c16702e2132a513c4e10a0528962fb852c8b3f09e42cf4a23919a138c32d4a218e9220b250fc29500512876155820093df0c2c0db88c48d5b236c04982530d5a09fc4f74a1b81261ab413f46fb8b020ddc37d4a1984fe080250bc0b1025528561f5840c9427060c08181289423167431b46cf8d9e1232507c05706a128362458a0b8afa18b2504c0b30bb1281e1d583af0991281608f81fe94070eac1d885d093cf138c4f34a0189da150428b49ff8ef21dcc41649fd87fa183a4fdc18500a604aa436c61710d927e64e887fa93ef075c0fe49f5855a248c15749f389e214724f8c04b036e080a4f7c203031e08022cfc59f0ba51e363dd878c93db1f2c00b800d002a00624f5c27705c927a616382c511b5279e0d7850493cb060c4f1c16f024926662ec8999079a236a4f0c1fd003e08024efc05703fd277623f84ca93b70eac1d885d693b30e441c7841493af0be417d860e93ab0eac1d784cc93a70e5c20a49d1881e0e5420849cf9396127a4e6c2f105da10424e5c3eb08de103a4e4c3eb08fe124c23a468f8ce2236c35d825307da103c2088395061d05ae0b4816b0c71062e347818a938f0ec41d7863490cb0bc443249998bb2174c1e0899893831da44e049c38af623324e0c00d002e005437849bf891e26ce2d086349363033c07e49af8ae6138428249a787d611fc207478d801a1e324d1c1830249251e0068946933b267432049a1865e1664299499f8a6614e413885c2933b16642e9499b87920ef44c949998b3a1b724cbc6610d8a0cd24cac1dd09be14b24c9c493093220b24c8c051030a04aa4c7c057040523de47b844c931704ac092805111d9261e02581fe93070fb408080ca92af00344ab498187da103a4bfc659088d25c61e0882c92bb123c197844492af005400b86ee928f005c00a87009273015c452478d802e1e32491c1d912452496373849e9247075c4764911875a203419b49038c2616f429948f382ee034c08c420783aa0ac407f8137040e04e246ec5bd09e615ba3ffc2eb0d721ffa42fc5fd10bd235e14782b305bd2266192803b0b220942444c2950c9e0b92442c2a5132e0052440c2a5136121fe152842310fb033c15e4879856e0b6c126486b888a111c30b833c90a71844277860e906f0a9415183849057019c1ef80c0847703bc46b403d847a08ec01e4827902e09341d28428902f0e8c214435f8f260af2039c3250c22147c3d4803d0c1201cc1af84269013017c06047fd850a0a4c3d147f78c0e0af23d5c493092a23f432f86750fe6138c2fc47a98c2214723d2c2a510651e8e42580a7028e0afa3cfc2a305811e7609e813508a604623ccc6010c1a10a23cac745036a1d6229bc5370c0614ea3c9c15507091e3600a870e8eeb0b0c16789590f9d1d8e300860d05461d2e17a84288e6b088411286e9014d022601a80888e47243c32d8697119a15fc0dd471f85a21fda146c64b0519006639480188e2f1c8c39a470b8e1a1c2a387c71f0f311c2639087088e0f1c9c38347018e1e1c0237ac7250de91bce39586f28de31c4437846ef8e261bba375c7190dd50cfe1da833e87171c741c546b98e361ae217bc04505ed0bae38a82ea8cf7010c33d433b876a0cea19ec3b506791ba638e86e8866f0eb419b4335875a0cd2199c3ad06650cde1778336866b0bbc19a433385de0cca1c5c7170715005e00b838a801b00341c54015802a0e2a00cc7a900311cd63cf80188e171cd400c47098f3a0062383c7a500311c063a580188deb1e8c00c46f38f560062378c76300311bbe3ba80188dd71e3400c46e98f2a006235cc79300310e161c2801885ef0bdc00c42eb85d6006217cc2f900310dee1bd801885eb0bd400c42fb85f60062357c6b90d5d1a8635c86a08d331ae434c466d8d7219b21bbc6eb06ed024e3758092800b1bac00246df8dd61ba232ec7010cb91b6638386d887eb1c1c1fa469d8e0e1a72342c7070d091a0638386808d8b1c1c36246c98e161b2236ec70b10d5) (q (ReplayFast.packedGroup 6 0x75c0ee87c70a7e15143e287af11d61dec497873b00521eec4a687bf10c2125415584390bee0fc4584867c929b0ed41db861708a6206a497c8eb03b207740eb87910752015c56280e514261fcc3668aa50d8e2c8447c45e1876a0edc1dc87eb055a0abc3e381d501fe23da102c64f16c217b20d1c7cb125e1f2c2b882050346177c3e2894d0bc226243e745e183461f2c2b885df0c3618b45ac87c10902068c3e585450f5e15c410289e70bc2177c3c883a9036a141428484e1060e0c043fd82a9018a2d8e4a882ae96bf0ecc1db886909b21f024a6c7c5129a1f1a5acc3b3076e13625aac08301f2058a0d1c20516aa15c43e58b5916c6193c3e08b5f0f8e165c0f983b5014a0ee40f681a3034214cc30b82bb0eea1efa5afc7c5036a2d7a5b1c3b3077217bc5b0c2950ef52d7e44387c496b31f2c497c58b0ef51e7e0da81fe8523192c4c442058f962d543b4877b070208142c587c516b21f1c26f82910ae20e0c1d983790772221c0d582470a060bf449785ef0aa21ebc46587bb128e262404187cf0f3e186c2fc83e716bd1e7e07881590f3e1ba25afc4290f3217f40d482c102961ba2497c76903561f2c3bd8291040a177c10a80470426162c3e28b590f8e15c426f8503004e1e441d481b1054e24bc0f1864f05661f0439d81270256061447642058f961dec3b48b5f052208140ea82ad05860b825afc1d5125f15c43e5877b0b161f1432587cf0c3618b432787c1090e12043b482ad05620b0c1628b6109c217e4064850516be19e4082892e96c30de41c083830f961dec2c587c50ae2251c5aa82bf0296186c3168489090e12043b48791075223f45af888705521f1c3fc80c5123a18d4374801b0f552d7e3c881b103721fcc080892f91ae1cea104c0c5056108161048205125d2d7618c836096b3151c2cb4b558ef61f2c2b8838107060de41128237047a2d54497864b0c9e1f3c3e0861b10d22d643dd4b558f9608dc2ef823d16a926261db83b913112d6e08082b096b3251c5abc15f02c6052c07c86e891ef185c47b4b5587020e0c1bc82e5056e057c4a34a5194a2212c1714b53878e1742493c9270c712d4609a8b4f81fe0aba5a6c2c3047124760f4891c91cf08e45a68225169e239c1234b4f802208943fe4b4b8b0e2d2a5a6c01100fa212a5a5c58f002d2d262bc8508968f0c4c2104b45863603e421348f980aa23e25a1c1dd06621fac296852f0bee18cc21b4aa5962a049c55288da81c303844c04b418c46124c31a85c909912cfe16782ba967b0c943cc4b3b8c2210a447f854b145d2ce61618914966f0c0c5614b3581ea0ad2599c08304a12cc631c82610c692cbe0498702965b0b2c11682ba9657160c28b4b298442091a593c14f05792c962b582ba80f301e40b1493d87fe24f2591c1b3035a196a55cc6130a6e14cc27a8ab903d92c860828336923b0a8c27a81bd12392c7e0ee82b0963b053c0b04b1b845216142d9856e9633053c23e4a2f8c1228ba58bc2b300ca04d23d5c8650f552c560288a9c91330c8444c4b1380a623e2521c2ef14852abe1488aae930703844c1426d801e09b24e6c043008a14da2cbc3b5077214da2c9c59306fe165a3d5c3af0f551a3e4e6868e934b280c4d2482f93b620ba55bc9d5156d226601a889895e70bb4579499b875e266a541c3b1150525c61d58970951b0ebc5464985875e26124c9c3af1325290e1d78a42955f14fc55746bb85da1aea51ec2f1147928863a78a2095df18445774a7d84f229f2559c58d15652ac62a08ab08ec70a943b146ab8b0e1aaa575c54f15d518fe30a863e91a313b446849c98c46272211dc3ff0475290622e8a40920713cc48149578ef6255a044c3a501110cfe022833e867b011419e46ab83821aaa588c16302ba020c0a586f2960f1f3c0068b06961f088415d4b0d84520b02585c3c706952c2618381b90a0d2c1e3e78017002a1bca520c6050bf62902582c39d07c90d7e16582c1033208c2136c155054a004c004838906be09b41604b0386622986530843a9603180c2fd851686b311341ac8446948712542498a4295ff153c28a4a4d8a862932402c4dd0bee201428d433b808a0cea565c5a115952bf627a81e90a692bee1e484cc95f3052c0b04af789be238257ac3c906a52bce18083070ff52bc630d863495df0c9444b80f915db18242144aeb80c60c741b14ae98b4228da573c61b03dd2b9633b864695c70ce41b2426d84da08c2570c579110d2b7e4f488db15bb126431c4adb8af221a256cc5670b892b5e034821a95ab14d41ac853c95a703d422f842295a30394026812a959f113c2124acd80e204ea09cc139005604ea196c02f0659251e3a8894695970cc424a85290be618d229dc6170a920ce429d49fd8c2a27f2469c3a711a5100620080cf08f92b2600a800d01f52a6e54d82b0958f23bc3164ac5836a037c1544ac3882217dc2814ac18926132a55fc8cd0cea18842fc4abd83aa084255dc3c70991288e2708a229573184c55c490f852e109235dc90f0d760c3255cc5bf05a2190255bc257099e132c05a81730cc12ad60d8865a95670a444574ab189da228c51a8664955f13b42c581c50a32145c1288aad806a18441d28328955702b405785d895530084188463f8952192431f48718c2221c20bfc5b70c2618fc0bf8640954f02bc05584cc944b) (ReplayFast.packedGroup 6 0x3543dd80730f9e068c27482b30ea203d4548845308be04d43df87af008e0f1c53d87c70c260812118c0730f9e19345ac40738b2e068c2e3862f00e6194411883b3076e117426a42318462165e06a87ba846308c41da80a3076e184437487910f5e165c3e3869b0f7e0fdc2228a6b08491e4627483b50766153c5ae46e98462068c2e3862f00e61944227845b0f7e1ebc34d85970f8d08c60d185c70c5e01cc32884e90e3a0e0c1d983b706f216443bd8751051e135401487bb089e116c3df87af0d361f1c48e8b57010624bc108c0f1123101ce03980d589d21c743bd80a5851e00a2039c61b034613a4039879107521eec37487bf01aa1f1405282b30e76084422784510f821ebc1e385970f8e168443789b303de175c2be85750932124c16287f1119a014c0c2890d06a62b44188421187ee0ed41db8445088603fc32c82af022b0b0c3fb40a58dd21efc06a87c50c36068c27480a50c2e1f1c0f782c30f4a0b82052c3f709d20ed405280a301360e0c1db881b089a114c22880ff0cb20454004801300de0abc15887690586075415f8211051e08c23d2c28f0ef503560d185790dd21efc1fb861b09d201cc1d4877b051e252c06a87c70b42137c0f785d10ba61f9c3bac2c710ad03561da80a3076e185c22680ff0cb2045415780d510a91ba6274877b051e252c39d810516c5165e27484ed0a86225c2cb81d503d21ba41568751058622023b4c4e9038a1dea34dc1a30b42186c2f0c331160614bc15581ee89d301cc3b443c581560d4a1dcc331086d07b608287be80e7068c0f680730e3a0ed4051809b07721dec27482c3059e1fac15685e1055e1f3c3e387bf0216186c31c86370212126c218859d0bf213741e281d50a7a006c3038a1a878b075c0d187910752196c3f986cd119a09ec368857f078a1762274c1a300e607cc1da83b7057a1fdc3068aa5040a1f1c3e781dd0b42186c15886350a5e03fc21a84e8870300d421441ed83da0e0c1c08379128e01cc0ae41ed87060e041bc82a500e621243e7861b0ef6251c0d180c30e3a037407680f10e761eec50681ed0c562d7c014815f05b608d415f41ed83461e441d48893116a103c2ba8b2307d62332039c07303d908161db83b9059e191a0f6c38106f20e0c4a3407380e61c741da83b3076e0ee43bd81ed05861fac15682af0bc21f1c0ea87bf059e1dd43e787c10c3618e421885f909ba14f452087bb00520b6c26c41ed8ef6052c0398b0904721ba2039c1ed0e7608140398b330f9d08160d1877b0af21f141c0838306f21e940a5894680e7186c31781a30ef608143e38073169a07ba039c1f30ae2068c2bc87c50ef601cc3e385c707020e0c1bc869b0aaa18ac28f894705fa052c20a86e9064a1eea039c73b0702026c1c1837901ba039c4a387bb02961ba404180728d370d040d1861b03de26cc0b985790f8a15d42be857107020e0c1bc82a9035a06cc315894702961ba418e869b09ba17dc3d4840f0f751a6e0d185a10c361e441d485290bf2290c2398a3d0d3508160d1877b0af21f142b8873b0f9e07cc3c883a911ee17ec44e861716420bf43df87af020a015c093812906a6039406f80b3040a0b1c36682b091ef068c2bc87c509da14842ba857d0f9e186c2e38791076a0e0c1dc853d133e07542a087af00ae080413d82790b96173c31b863506a205cc4c2891083db0de41c0838303461cec59987cf128e052c449877b03e60ea40528659056a081416182c7058a08e40f686e900362d843e388f70f7e041415881d71166174c2ec859d0c660e4451e843896c3186c0d18791075207742d089b30a56174c2e8846f09ca09ec1c8882c96670edc1dc82050586191c30a86130f7e293c3e3435f86be0af247bc3b5076e0ee447b4b21814a28042a081c103da165a584c08301e6058a56fc4e303292a961da80a50772182c15181ed0a791f2e0cf81ec840b178447187be83471dec3e5820503460ecc1dc82950bd5286e39a82c08f4b07240e086e88d5b094404187348523016c3358660840b068c3e583b3077208143b4854d0a8e154414d87c50f8e1ebc2f6864b0c9e1f3c3e084df0ed20e041c1837905221eec3568b090ef6286c4a387a5125e070c59947a586f20e041c189470f76137c3c883a90186052c3d280ff055206c4129865b0cba2a942408489157e12545504aa58c360ea4449857f0aee1eac48a8b31099613240b480b311b5286e1c0838306f2253449780f1128d25360e1803104a124be38e80a301361ba439a81bd04911ab6356862b054e221a356c61b09be1e441d488930afe15dc58482a70bf220ec06387ab122a132c26480b3068627a429681e104a50a46243830311860a9c41d420583461f2c1d983b9052208143e04291925e0ab44a6873b0f960a443e782b102060ea416286ad03fe07f40288a1a93131aa413f46ad8f960a443e782b1058a040c4c486ad054e2642356c10102061f2c3c883a911da06bc35687c500ae152c3d749898752008c4f08991143525363e58b61129a1efc38e83b5076e0ac407f844508a626243dd494d96c20a443e7861b10c20b14158894d0f8e2d0c3d7854b0f8a137c2fc8433886614b24a6c11b0e3a14fc2a287c50f5e25344c4c0290ef5253630d83a911d61e7c158804f00aa031456f867f01d524be3e58b6105221f3c30d87910e3a)))) (q (q (ReplayFast.packedGroup 6 0x79a5eec7690a392f6e0d982a897b317fc2fd8045089a1c82408c811014d2f5e53b85048dc30f7c3704359889a0d6419e4bbb87fa12bc5dd44b38966190a2e0c56d04de17024ebc38b13ad2f561f5840e93af00544eb4bd3875e2f3a4f1c16913c52f460b7817310ed2f263de8bc8979f0eb45e6c9c30f7920c623c88309797004411580a697931e6c4164bc784c2174a5b6c61f09062db25e2c48f0cc52b7e10f8ade9787186c4e341e79446141a0d4c1e703512f0620585f909f618b254aca151446141c54a8502977f18ac20a4af995f2021c5b84329874a0ca252cca590a2d0c8e1918946954b1df43a8893f02c624645524a1589062852463c303118e0a9c5614369801e001c3854365855a0abc0f181e111d901b61b4802b01f500b618c836506c202f4036802d005628ea5dec56b05812eee2268bb98cb211f25dbc4e50a512ed607880f90e2d2ece3e5842297631094210803901e20bd25d7c3ef08712eb63e58162975711bc1f78436965713bc595424b8f960cac1d1824a97530c9407b8422974f00ec17a4b85809e2e125d2c0f101f21c2a3d0c57f0a050bce17682f30a0e1e824ebc00d002e275a0b3c167055d2dde0ec82ac82db05b41574b6d87d611d236bca070dad2ca65948b7687870ec41e14a2385e6288a588c7511621018e2a48062911b117c446477b8a7e1dea3ddc5430f750c5e29f831694a31854528492f8c2624ba3e5c3a516d909ae13587ca974715c42e94b9f8ea22e7a5d0c48b0afe18b23e2c015001a1f125cfc15d02c6052c0418018973b0bb4179850295af015c100428b8aa20a2c56b80a6973714f4197843a97330bbc1798528972f0fa41dc4b958ac21fe2194c03506512e4e27886ee909709bc2e246d79016264c36b884a93b309742954349882a133c09580af13b20d241e8805d172319b436b4b8f954e04a25c6c3f50bf12e2e27785168d1f007c07381b500a2015c0d6868e8cd3094c334805c9713038459188b4970f188c249863896cf0e545b34b8580aa1b320dec1bd03d208525c1c3c509992e063f9867895972b2c3aa4a3f947e299a5bfc18f03c92df60748a449457038c5154b2987620ebc31d428385062ca2512c3311449249e49382ae96f71d4430683f907f60be415d83a904520032432c61b10c92dce15d8b7305810f0e4b885ad0ff21c141e1880a96f30c7428f4b5d8b422d725bbca8314ca18da5bac3e907da04324c0c0e313012dce0bc815690030a944004ac983ae2b225b8c2a502962c3400a4a6383ba14bc158832f14c5157e0ee855e96cb06dc5b24b6f8402278402d4b6d806a0caa5b5c61b141a2a0a06dc2a501b52da61c7840c96cf0e642844a35829e05720cbc5390a66065c51a4b4781622d1a5b2c30b0a0d2d8e3c183030eed2d862fc86310a552d7e293863a81b70ffc06d4b5d8a5617cc4d94b598632153c1b24b57858618e25a9c3e7086d2b2e3ad875d15961d325a6caa70401056e0a3815a96970e5c35d4b47816a13324eec49313b91d2e17c874a96672a9c1014b2185de0bc43cd8495086d2c6e51b85230bf12c2624b843c95d70cc43a64ae38ce60572564c0c50cf9050e0a180ca957312544e14997875a265a552c0830e1d24fe07a8aa491870c0c49f88c2954b03b4079870e95330fe458c4a918362094a06dc14b01b5286e0068017143529ae02a835094a312bc32348b991720ca2520c32503921ea250dc0150e1527960cf856e817f179c05f85e8933f0b0c2cc848f0c892576033813c90cf1934433412f889e04ba19fc53d067e14d24aac1b10fe524be2de84f30a7924062cc8b5291ef03fc4ae4355884a0d5421448e7872a0d2a46fc8030a35222e1fb8451168d221607c807890cf0b3c4334857801a005400b870890ab192c403484b87a21322401c325063e0e2c00a801705e91ff62fe84288f9f0c7c2c7851e8f8f192c19c85b70a8a2ae231fc5b70c7d1f1600b86ea8f8305bc09447bf81ba0de23ddc4ed038a146a3d7c5b70a691e964ad87608f470c9438047919532110a250c4cf08de12823bdc1c509da200a106c3f7041901ce0398a50851301cc144476980e62d2a3a8c07311cd1cee0398ac8851701cc145400d80e6003200ac07300291cd603988848e3f01cc46f471d80e61ff2374c0730f45005e039801685ab01cc16a428d80e60a32356c07312a90a1e03982868d3701cc445459780e6212a274c0730e3d029e03980a6862f13b42c5887080c7018c18b8ae2876f0a8c48043b3810e091c01b81628707163c1c143a981f20c84211438383920c8c28f437985fa108a01cc42100721092118c26f0b85083622887e4840b184421241ed89e62c6a0d1c3190845035626583910999028e1988b0a813702bc2eb40738ea203543dd80730f9e068c2e384e901460e0c1bc8205059e181c4408b3f076e07b415980f50f3a026c16f88d7041a165458041ed876e01cc3e78751040a181c59f82cf110207b411887c107521cec15782b104ba026c1d980dd024e04944f283b58156227a04dc1a30b8e13a438e80a301360e0c1bc85910ef60a3c35643b38e3a028c04d83b30e6a1dea1d9c0730f9e185430285fb046203543dd84e9076a0ecc575832508d2109a1dbc0730f9e081430987c7034606ac3b48ae10f8907b61db873b00e61f3c102861503d90ede07f82310f82) (q (ReplayFast.packedGroup 6 0x44003800f0e2e011402187150e361c9c19a86130d8e1b1435081430b6e1ca418f871103ca29340c787250ae6141218fc6c50d8e097438a871b162a075c33087f300961f020a1c6130086273456a835d0ff904b61a08105092a238c5fb8439058a0b1c2fa82b1146e149c2cc8727132e273458a85490e2104560a180dd098200440968369000e003c38d80fd022a18bc18f8721020a305c47182b1024e049412e83b4863f185418f4115898200440968369000e003c38b872b104a04543904143898200440968369000e003c022804102861c842228701063e1854571431f808a00440038041001e20a4224870f07ce25920a1c095013e02742b68839002204b41b481050982001c007871711c60ac412e8825063e08440f0814307e2268c0b981830995268e38a871b113e0b240c286b3024a04a400e865a8287041415881dd0e220784471825d008a00fc3f484390662125c248871902862d64392897181ca291218fc011000e003c38b812d06d2130441286f311c60414158825d012a027c04e856d10721c5438d89a30b6e1ca418f85f50872125c248861d113e25c40c284ce863f0044003800f0e2e04b41b484c1104a1bcc04a809f013a15b441c88e30586268c2db8729008a010c4978b29071618b42bc8725063e108a594c011000e003c1fc8701164e180421249a38c260114021885f0a79209647181050562097438a849517ee0b1c41284c9087206142fa83ef146e166429387270786265c4e6859d068621ec394853f0e4915b6008812d06d2130407388d4898300440968369000e003c38b8b290e42268c06e8c29184e130430284250ad9309e471872089830044003800f0e2e04b41b48b290e4230a44d180dd0982211c2b6c0e70e1d13060088007001e1c5c096836916521c8408289a301ba027425b82c31852027c04e80950022001c00784871072108c212860d07ce0aec21c84c1092a1bcc61386470e5216642b688030e4a30ae2bc85d09853268c06e809f013a02540088007001e180407388390846238c16187010dde2c9c15d822907160e940b14c278c96190a594c011000e003c38b8115090e1c3a08ac0450082111424788290c2a1cac33981151229268e0088007001e041460b8127024a02ac2618439055e0fc4158825d0552007c0c787fe92f3011402083f7105217ec21246638cc6041446448ef8206268a096c011000e003c38b8b290e1e121c0038b29001e00fc020813701ba04ec008870f02361c5c022871b12f2235420788ef0e420f9c222812d091e1854264872b016605ac598896e92f3011402088d512f2132a594c011000e003c01f804116521c025dfc0dd026d2ca607a813692ef05c402280430e2a1c6c4bb89cd0a861504390853f0e221c6424d8109086a1ca45c28b2906a12cde29e87268eeb1214392468b87f20e2a0a1c71505921acc358865b0d16037c0808142848b1c6c30d85a103de17443ba85d2825f011402088e30e42113c0978445048a1caa561c7430ee2293c3ee47d7856601ca3c2c6410c861e1433b82bb057e0a94418478580260a8c41882bc8eb70a6c172470781ce0c0c5df8b36842308443eb87270eb61e1401487070e3e13fe0a3815e880b2b0c27f84050bf130960e4851c98470f3413d85d88e0f1d443938706914f121c2bc88a71843121c2bc8ac695b3198456c882c843701ac159821a95b312144d74a9185522a444f44811890a2332370c2e905c60a4c2cb45ef8c02165c587881087bf0b8c174829f0b2d02661ef80990aa217bc56c86e08e0f01f4041859711021c1a60fc3f708a6109260eca13162a049c15880e501be1b3260dc54b10e1306630f84810c592dde1628b76982f040c4f182ae97bb265c0ec82b088330fe420c8bdc84231e143ad875116aa08443834c1586322b4a609c3c909911da63b489f297bb184430483fb17ba0be2566c5790a05267e198899e950b061402884cf016a080a512ca850a1123860ee8331144a238448b852f092e139c27282ad056209840848acc94bf184c52f4acf87ee2b3a45dc4ed117504b6098812d08912de62a78b78982309e413d8656959b23e441688db077a094c0278350827304e456647a187e20fbc51e8af30f41303e15882ad02de0432606c1d50559302e3c1883b0f092dfe1c58017001a005417a82f9084107de0fb8b7e83b7168c0ed852e98130154603c27b0401301607c832508452a760298a9c98070ab408182c8969704140da88eb01be039415881d703ba094c3618335087617dc2828b4b0a0d3006055818a933f04144718a61133e10f25ffc27b04f220b25fec61d0aee18b25fdc3df0bdd2fe63a8873097ef125421e4b0f8c020b2c5874bf58ea2021c03e80830b2e1d2c3b18b270e69195632a8362976f166c5db4b258b2e2c92576caed0f512fce22d8bac97e308bc15d47af8c261eba5f7c3f90fc92fb62c7858700292fae2e588a097d3097444f4be7889e299a5aec439086e042c4cb48f78b42230e0ee8b1f16ba23dc29741e78606231407180e903ce230a5f2c6130a7214f42db8556965f05c415747c182d21f02594c3bf07962ca22d7c3b1165e16ba063c0c70bf12f8e23784389717161c5c54be18af21f525efc551038a0c644c64ab58c0a10a23c5c2ef05da2c2c3c5448583722ad223fc01f00b9079e242847f0816) (ReplayFast.packedGroup 6 0x18cc155852a839f039c0e7848f152d073e3908011000e003c3798615008a010453f844c8243048403a8007001e004438b8701025a1c8408a84510e320fdc37781cf0ae230641a781f704961ca42c6838b1532123c26580d50c520c7a125c045008229bc247844d0c2e18541088a810e5507de38c872107ee0044003800f0e2e011402085850452161c3948247049629bc2478bd9089a23fc30381591779073e0088007001e1c5c0968721022a114438c81f709121204314862b063e073c1a7c71904ee0a544948728863f02542288719008a010c38a871b1532123c21f84af0d5a13343958b27079224545788b310c160b1c2cc882d0a7a169c10841f78996233c247872915320a540e7c8af049208a41c5412180ea00441b4812d0e420454228871915a2001c007871703560aa406f8121001e004400381ab06d21bbc15480dd025a1c8408a84510e321c5c38a871b11fe0bf40e787cb038a1c4402b8c1d03fe2a4c1a941cf825a1c8408a8451002206ac15480dd11fe001c007870102c207dc28981ce82431c6c0208bd90c22123c39284cb01aa1204315812083ef00441b481ab05520374003800f0e02058458e86ef025a1c8408a84510e3223fc0e78803038a08a4388824d04ee263a0e7c2fd0356003c00880070dde0aa406e83f70e4a073c195883b1692210c2838727104e137430b82b90c1d050e02b81d28243288c282407580220da403a8121023a001c00787170e02060c0c28115008600fc15481ab02861c3c23580fd063e0ab40fb8711071e1c5438d85490a9e08443928b7d06c90c7e008836902020aac1618011055204b43908007001e1c5c02187150e360d8c1a7872b063e0b14393866111461dd21b1c711056a22cc100434f869e010c01f8011000e003c325872918421c9442086ee869f0d8c172431f868206ac38a871b00821cac57182c517b2202c33086c71646121419987110e4a14b42a78804828700441b48075023a0aa40d58121000e003c38b8701030a04b43908115008a1c5438d804107ee114438c8143089a185c30a82110e560c7c16182c514ea0e64388431f830a1c5438d82ad06ca009c1a9834f098a2d7a0a1c12d0e420454228871900220da403a811d055206ac0908101000e003c38b870103060614021803f087e050c15681f70e220c7c1c7c21506c70a3c389431f855a063c38a871b063e1c9452283650fe61c9c3638547066e2294394431f808a010c38a871b149a08441b2802706a615341e3872883ef1c5438d81b31245050e08a812d0e4210fc22883f700220da415481ab0202001c007871705860aac0a18257058a098437984af0dde07dc59f860b063e1c941b182010e210d8e02280430e2a0a3c52682e50492084432585710e523064417431f855206ac0228043007e13e44758711051e0b9410a863d0c9614f42a941f7855206ac114838b010e058c0af841f0572183c0fb872511d61c441478ab3115e2e8c39441f789ba13b4295821082870b0c0d5809d012a1c5438d80070cc20d8c2428ae30ce612e4392841d06fa057c15e82bf0116182c11e87a880eb001c00780110e2e0da43808183030a04b43908115013a011438a871b00820abc15882c304ba19c404986970d3e050c38c846b07ee0c7c388838f0246013415481ab031e07dc1b1872b073211342478673097211b40af807503762bc42d3882d077a1224180857f07350e660088007001e181c15d8b270dde0a3c11482e507162acc32843638e360d8a1c7c011000e003c38b8369055e0ac40a1812d04ba0454235872107ee1c040c18185008a1c6c020812701ba039406f87ff03c21c9c30b844d15c60d8e317889e863f1c5438d80571839050e0088007001e1c5c1b48185030609740968721022a0d04228870f0e3619c433386570d2a242409382a90d1e11fa096c01106d20454003800f0e2e1c6c216810508d204b40a180dd182e04940c288e317d20ac20a1c011000e003c38b8369022a10b4234812d08ca04140a18439063e04a40c28497020a238c1da82b0863f00441b488e30022001c007871706d2041408a842d08d211940a184390922125c24787e9025a1bcc201834105860c7c39383350c261b0c36286470d7a16642db872906c61c4458a8bdc86c70d0402280430e2a1c6c2a48a4d0a721c9426e85730982140c2e8838f06190c7e0088007001e1c5c1b48105022a10b42348465028610e424b848f0fd204b4379831f0e4a2c7c26082b10e22137c16183410e36097429388130bf2061405680af099e175c394855106c60bf4312850286c7011401f836307320f4e2fd8ab48733190c2ed8646863f00441b48105022a10b42348465000e003c38b81430fd210e424b8341008a00fc38d861106320ac412e852703ba1c44260854f10260d8c05686550e522cec214858307a61a2a0a1c011000e003c38b812d0de604141f388e305620b0c18f848f092e10bc1da8185024a04a400e80ad015e133c0a1821103c217dc1f3871b14c2166432385fb08520bf418c872510f6140c1cc8a3c828704540a185990b6e175c39443b58e362fa218fc8e3020a0ac412e83ef07e217dc1f38011000e003c38b812d0de60d0421e831f03ba07841ae83b50ffe130407281268983007400f82a8876b1c544f187c1003a19a21aec185171d0c7e12e8341022a))) (q (ReplayFast.packedGroup 6 0xaec39282290af204b42e180dd0a7a23ac1228210811701d404a809f013a00fc41c801100820da4097800f000e1bbc16180fd0c9a1cac16282c7097e1c5438d808b05be0a3c388812101ba0aa40ac81ad03660aac476805106c504860078011000e01d404a809f013a00fc41c86ef00820da409782c301160b7c147871104ee03f4326872b058a0b1c25f8acf02421c8422d81050e320564153898e811701d404a809f013a00fc41c801100820da4097800f000e1bbc16180fd0c9a1cac16282c7097e0ad416e808b089e1c84082815901ba04b411482bb0f322fcc0e285870491056638d81251802049a045c075012a027c04e803f1072003c00880070dde01041b4812f058603f4326872b0c362224394808b055206ac09081cf0452170c0ac815f04a2053c1c5839f074613545f384bc82b301140218159010e1fdc1c58a99164e123c30589b3166d073e1238159057d048609684250452183415d40fd85ca0b8c14782b48083117407a81f6807f01d401f80dd0e361c540e7872b0c36048402082a90806003c00380fd047e0b0c15782ad0c72063c24789cb09ae115c23087210e320fa441a8109060a27e211fc075007e037438d8715039e1cac30d812100820aa4201800f000e03f400882e505c609dc09882b309b61c441dd81ad03661bbc4038729026a28343fd85d90c5626020e7c121008200fc06e82a90806003c00380fd00ea1c5438d8867059e1c8417183e9106a04c415989d1004e135c388848f035a21dc08481350ff50486020803f0806003c00380fd00ea00442ac81210de60b3c17282e304ee04c426b84db094a0eec1c583d50e5215d42ec412180ea0104201800f000e00fc07e80450086186c09085990b4e16742ad87270e5214dc42e853f0e32231c39241218c6e18d4161848f13760b8a020c03f01ba0aa40d58403001e001c07e807500221934327872b0e52186c3778a0d039e1c4447581ad03661c9409a804107da28ac2fc82fd047e15642ce81210c6e181c44e82c30b1e2c9c1c5423f8e2a1c6c46683770dba13ac48687eb03ba0c3c60489e88243137404f80450086156427285c3166d01060d981ad0c361c5438d8b2304a623342ce85750c6e17442e980b513d100fe03a87150e360044003800f007e039c15481ab02421934327872b0e52186c0ae81630dde283409f814f010e260c1c5855904520104124828f0e222c8c466813589062f52090c03f01ce0aa40d5811b00ea12fc04a87150022001c007815d02c61bbc09f814f010e260c1c58229008209241478711056a2a6c59182e3020a040c37282cf139e1ab2020c5590e2a1c6c2b88587158e1c942458483102100fe389807510e600fc020870d026a0acc38881210e421c6438a871b05fe2224394834f0e4a08fc326872b02ba058c5a18b770c36053c0438727141a0e2c27685590452161c2b785990c6e18d45e8849b130a2ffc121c3cb0bad08fe03a88730e321c340908721007e010409a82b30e220bfc4448729069e1c9420180071172027404a804500860b940ae8163029e021c08a8243047e0e2c26c851f097a24bc2aa434f836a239217fc7150e360b0c16782af055a1fac3958109021607645c2872705fe1c945be830311f61b3405a835285ff245430d893512ed022e00880dd000e003c38082ff06d205740a78163012a108c4bc83a50e420e2c04588e304520b0c15d831f8c02292a17fc45d03ef00fc020813683cf0f2c2e84121807e010422b8136822b0e841f2410d83ae303a03ac011001e001c090870f00ea046c08a8717012a1c5438d84871302079c16182cf055e0ab439586ad1452256430d889309261c84086863708b21a0c343825f0ab61c6436e865713360bfc1e284ce83cf003c008800700ea1c04377809d0e2e04843878487022a011438d804103ee252420684150e420f9c2fa80dd054e1164316815d02c61c6445c8571029e021c0f3838b0e4a08a4277856f05761804303851d089a08fc25c863d05c907de03a8007001e0044380871702421c3c37788d70e220114021804105fa0c7c1a781f708da187c60c89a707d615c406e85f902ba058c26e84fb027e021c39289c916da0e2c379848f092208a44978bd90e420aec28a86150c1a0d621a7c075000e003c00887010e2e048438784870dde235c388804500860e3418483970e4a21a456388930be60374379815d029e0e2c114858709de24bc2b789c504210c7e17e800f0022001c03a87010dde1c5c090870f090e0454022804117fa1874392862d0ae215742ba85f90e520f9c1f48409052a201c39082a905be192c0d5813115c6246a0fbc011001e001c090870f00ea1c5c24389810236045438a871b0cbe23343438b23055203a43fd81d7181e10b4231834103ed092e0fe80ad03fd07de38a866b0cb6075c0fe81ff015a016a0e7c043007e20f2090c11500ea114c390845f0e320044003800f0e2e027404a8045008600fc38a871b0e021bbc07a879d05661c444708727024204b449784f304521cac35682bb0c3618d43038972825b058c0ae8087029e0e2a090c04500860044003800f091e1254379892f02c62a64043838a80eb04b4390801106d20454003800f0e2e01d4090870f08d6039c21581250552007c0e78a97090e123c38a871b0082133c4b280af07ce17dc436821106ca) (q (ReplayFast.packedGroup 6 0x12b438b44a7894e1c5a252c4a50e2d12a6254871687ab0f5438b46498c921c5a327c64f0e2d117622e87168c9b193438b445b88b61c5a2edc0a1012e176a35cc017002a003435c44fb860a0ce404e417f82fe1c743b381bb140615c43bc84fb0f721e042bc87c28f0318440e2821089f70eb41d5834b05fa0c0c1da87c282ff1e0438b871d0ece0d040dd87c9048a2f0c3e6808b0c921fd427d833b024207ac0bf80a68f032f0c1d683ab0f020bf41a547818e3a1d9c0dd879d0f721e043e1861109ea1de23c0c3b107561dd461587c88eeb1e043e6471d86820eb41d58a0f0e720d441a58047009e1c743dc8bd30eea1eba3c2c1f905511dd65e188670f991c7617e878f06d60ebc1d6840317861f343c2871708ba1c7421b843d07e203fc3c981b5035a1dd23c9cbbf05511e161d683af0f0a1ef421b85f707ce0eac264874f01ea10a430887c3036a18ac282478588a6108c07a874e8e3b06ec3de83f7060a12a42e280ff055e0b0c38e87c913b609dc32682e48e3b12a4324871c8eeb295c1884699820a10f20ddc3af075a0eac3ba85f709be139c3c287170f261eb41dc87bd06960d4401082fd0f860dac1d783ab0992121c3dc83110c220fdc53386c10852114c34c80dd0e720aa402b81ba8f271e4c3dc87850f5f1c5c3cec487140d1e4e3ba84df0f8613741d883ad0756184418c87930f9214bc2e8857115fe07743b347939836162c3bc479193d6175a3c2c3ad076214bc3c287cd03ba1de43b3828f12d11e163ba85f3138d1e06146874e8ef70a6c38a45bf8a9616fc4384775875a0ec4294476393aa2adc2448a8e8cd31d44334866a8eaf0ef424484ce8e97278c56e472b90221bea392c6370c6a0b144c241d383a620ea2dfc31908be16fa0e9c1d3068a2652005c013001603ea38bc7250f021d5c3a887168e5306d4562898f04a609ec4f489f4848709ec12146138c26091a393c2370c251c963e987810eae1c8627f80288e2f2ed448c8b550e2d09be0e2858b0a9a092413785e8849f08a42c3824e8e3f192c14687848e3b110c322804101151c6e2a788a88e3327f4401469785be1a5c0ae42fb89e20bea38ac2b3120914ee01f80450a751c4e022860e89ff184c312823509fd1c46228839689670b5425980a68e1b019409d46e9858a169448582ac8dc30c1419c8a6c8d37165c15e4697828e0a22345c2c3181916de11080a68b2b1d4400c80f1173d0a460ee82b10fd605bc450879f04ae02b414841a9854608ac0d44593853224c22b5c2a305ba0b6415d80c117950e9e345856b0d2e165430885930b220df41d385bd00321a6c2db45bd802608943a88b728b2b1a2c2ca85bb803216e62de875c8b2b1a5c2b5801307f616ec1fd8595102e03c43ae45958b2a16e416045bb8032195406785ba8da70aa408280dd08720f9c21446bd87ee0c14307456b8d2e2ef42b583890d3600642de8b728d37052c3ae469785460a9400c468b8d361a5c3458325007600d42c982470c261d72345c6d30eba1e6403c868a8d2f1a6c35e86970da703e43ae46978d2e1e6415d46bd8b2e22143ae46a18182029a34dc75d01f215ac34b80790f32165c59388b113d91a5e19283a30b211a562cb82de800f001c50f4691800e1f5a347c0070dc117be00385ee87bf001c1ef4419800e1062345c007164919ee0038bf48ce7001c5d340a5800e0292335c00717610a2e003828a8cd3001c5bd4665800e1d2a039c00700e50a2600382888cab001c3c9463f800e20da312c0070e3d1866003876285eb001c17a42fb800e0bea1c2c0070709185e00387ee85f3001c17c4613800e1c721bdc00706f5176e00386e88b8b001c4354029800e00a216ac00705a90a36003828c850f001c14345c1800e1a6a2cbc0070b2d16fe00386d285ff001c17f40a7800e029a2dec7510f0d16ee40b89ec8b7308f42dbc15f0eb916ce0f481208adb2f843ec4555893205ac265455388a2110a2a4c1050e11151e3c884488a4316ec16886448133148404c45458a42212a2a1c5210b81084645d82108a83297c108453f97ca084229ec521181514ee3d782108a732bf41084537973608420dec1bd042114d62908aca832f065c10845338ef60842298c96b042114b642882108a3324bc10845078f8e084227dc63f042113d63dd8210867f0cfc108406380c60842279c96704210ede1db8210862f0c5c10841ed83da0842276c91d042113a629d8210898329341084491955e084223fc665042111ae558821088cb2344108417f82fe0842231c9a1042111665008210881b25f4108440991ba08421e2c90304210ed628c821087371a441084399914608421cbc84f042107ae0f5821083d307a41084339867208421c7c5b904210e2e2df821086d316f410843638b6608421acc4f504210d3e2988210867b184c10843058c2e084217fc52109d109162a38210847f150c10841f78a9208420f8c5410421073e2a2821082b3148433d412f8a4207c2096c53d0421048629b8210813f14d4108409d8a72084204ac5330421022e2db821080eb13cc108404589da0842021c5210b890106290833c807f14fc10840118a421552007c5210c31001e0088007001e1c0403a809f013a025402280430022001c007803f10721bbc0208369025e0b0c07e88890c9a1ca439582c5011617f430085fb0c22) (ReplayFast.packedGroup 6 0x12544ac842d16420b1c3b5873d077a015c082812702520d7421c82b1098e0fc41a980250d990ee624a8959085a2c8431882c5077a1204244842507ce0ee45ca85f8877b256416282c7092a224c26583c30992156c39183bd020a2ebc32f46d5892a25642b284330556149c21e43d1892a0dcc1d78a830cbe1b5436385a707a20cd42668bf7020a1c8a427c61b12b20b14163849507d2121c55c8b1b13860f0c4cb474f8e9e2562068c0d110f91c6e0e3871a87870f0c265484b83aa0aac52d8120908312542168b21107a265c5ae891714a62a0c39180d4907b12543918a6e9073156c2d64837892a204c599482786e626223fcc5ad0ab614143fc876f048a1f7a3fcc23f007e1dc23a7c1dd0aca10ce21982b08acb12542fb8565086d10ce2198b608acb17cc2918a36827b01ac22f813c878702cc26441b7892a1d243d081b710c20abc31d86230c42042c08482ad04be075c3b383c309920d4c1ca874f0eea1fe40138048836f10b41a0833b0e921e8424a82c7058a159421c88770bea0fc41f782b1146e07540eb87670b3204840db83c91026304c1a98203072a009c3f986c1036a0c420dbc7490ece0dcc36686a9036e0f1c55d8a83072a0d4a0dbc75d04fe00fc10181b70eb1159616282c70e921e8424a810502120aac396882d0e460dcc049836b14de035435487030e9e28dc41385ad0bee159450c804f0cb62c8c0ca482790c20b1c16184951662046c21b84390556209c3a2882d0e460dcc26686a9068e2862416c49510262d32413c75d104b0acc40bc29b05bd204e24a8b4685c3193c170472b8586165c48a8637055a02a42ad825f13251bce092872b024d1a9630d89150c6e0abc2ce817108ee2492350c0ab0da500ae3c4802b0ebd0c260d980e50551087e152869b02a2029a0d7cbfd061215fc1bb83710eea1a940d781d7043e096c15641af8cb61ce40d7897486132ff44f3862d0be6140c5b283090ee91a26159868886ff0a4c03d8250849f08a42c3861109de093c124851d05260222015c75100560dfc1c48b710de608a40418613006e2c42015c4ff162200ac58383b3829e057c03e80830c7e1a6a015c751010e057c0a581470de600dc1d9802b04a208841cf86a0902306dc4c3480d80a2301a405c3db0e3d17262a7884c85330a2414c81470d3516be19884df06062e5c4958af70a52232c43a834b02e2097c43d85c90b5d1ffe2bc8a771599012613d804904051ff624783bb09a51fee2cb82ba853b0b341724099853a02623fac2c306cb02a41b245ed86760252143c2c3059a165c31b83e10b320a1c2f647f18af22f5a3f7c3e109a51ebe2a887ae8fdb185425486428b0701a410a40c786ee1dd427580c6801301141b18b2b111e160c2b781ed0012066433947d788f212e23e9c6111656237a2a9c30507ee154a3e6c30d0f9324341b8449786620f1c53d843b087a01341f884970f8f196c1b547c38b320252395c0ab0315018e031872a8e53018c394429180c60a423dec06315211ee6031897a8f5b018c56c47a180c623823cec0630f411e4e0318c108ae7018c2b9477b80c62ffa0b4c06302d11de60318a948eeb018c3fd436580c60d923b3c06317091d3e0318a648e73018c511472380c625ba38cc0630fe11bee0318abe8dbb018c57946cd80c61b32369c063113d1b3e031880c8d73018c4cc418b80c6062a338c06313e9198603189e88cbf018c416465780c61bea283c0630d9d0dde031837688ef018c32f445580c61b721d8c06311f90ebe031880a875b018c32b43ab80c6236a049c06301250dce031867086e3018c466436b80c619821b3c06313150d860318722865b018c4b0432780c61fb20e5c06311d906ee031881282ff0f5426d40098012004c0e5408f88ee183a031c1bb00c61f0c047871881230f6c26d408f80c61f0c36987b9075a0eac04789bd0f59023e04786d30f721e741ed408f812205fc04787ac81231ce404881cf0f25024603186d30f720ebc1d68091064e0cb43bc86d30f720ebc1d6836706722f32048c74f0746179c04587c6811f1ce41ed81cf0da61ee41d78bcf011b0ce422a836080c71e4c1d8876703e20dcc1b8836b0122023c046877517920c1419c839903d21ce422a8bc30f9a0f14254844307fa0ffc17c80630d710ec63e38373011a0244047836b06e21dd45e48339060a07cc36987b903e20ec41d58507078a1f243ce85d108aa12a42b88443145e0ff418a86b88eeb1b4c3bd87b88e9f1ce432687c68e731b4c3ce87b88e331f4c3e446d38da61f0c3e987c917861dd2369c17f0f5a06ec1cd81ab063218441d7820d0e9e1ef456986d30e7115061fb8541008a1c623e9c3b1075630aa3e3cbc30f991f061fb8a3e8f7707c402288708aa70ce42a947af87b617c23c9c17f0f591e3e13581208ef70ebc1d689c28ef311545e6471f88c2136a356c257178d05a60b4896e82cf05a40b342d585aa1ab238ec2cf0e3d1c5e2a8877a8a43192c29046518a9a25b225fc4bf0ca111a625f846887c712fc1f144b9897e12e225bc4bf096d12ee25f84ba89ab135438b44d989b21c5a26bc4d70e2d134e269871689b7136c38b44a389461c5a227c44f0e2d115e22b871688ab115438b446188c21c5a1ebc3d70e2d0f861f0871687bb0f7438b43db87b61c5a255c4ab0e2d13462688716895b))))) (q (q (q (ReplayFast.packedGroup 6 0x8de1ee80a684670d640f484fa83f713ec4d684f2834f03fc158406181ee018409b419f89b2135c1ed84668167035432780b307b61364247871f0c360f7c15a8b57050902ce04780b30f62001c3bb40b3885a0cec04780d50c9e0f7c059864f056a119c142812189b602e61f085968167193c1ef861b085a18bc15980b309ae136c24783e10c6a0b542cc880705ca1df42e085e5172e1e3c2ed40b38c9e0f7c09880b302ba025c1f0814f097a1362059c64f07be165c09882e510ba0572048c45b0121023e317842d01aa003e327808f05360a14007829d0b2e0f8426c84db097a107c51a408f8c9e0f7c04785c1028e2cd40ae408f8c9e0f7c172859707c2136c22e82b4801f193c14d8285053a165c1f084d9097a0e240a7815d02be03c407c807d01720e1431f835f0582069c0cf808f042a003c12240af81aa07ec3968105055e0b0c16382c50de6037c072823704861d1414281fb0e5a0414059812901aa0abc16382c50de6037c072823704861d141198753056207541618749085a18bc3ae80af03760dac14383410cb61d6419d818d03c208fc26081210c0e1bdc15d87810ced02be05680af00a6175c3a685990c6616840fb884a850f0dac32d81930af21412059c0d503f61cb408282af058e0b1437980df01ca08dc121874505620b0c0c580b101660a143ae85d90bae166431985a1109608fc2bc8758850b193c3ad42438e5a0ac43a486cd00a204a40588202846f07ec39680d5020a0abc16382c5054e1bca119c10507d222dc073892b0552049c092802715360d1405581ba843f126c21c41fb83f61d143a3828f11ae0b0c344859683f707ec1f4821f0e92035430d85f90c6a1d1c247800700521d7413b8a0d0bae174c1dd855d09aa1c9423083cb0e9907ee10f874901aa1d4c22e8233046e07ec3a6861b0c6e090c31a82c70bf2123c1f8842f08620ac43b3835107761352121c28503ae17cc06a875308ba08cc10f823703f61d3427c86370c6a123c24d82430eba193c26b4243850e090c33042878db61b241b78575091a224a142c5f301aa1d4c22e8233043e08dc0fd874d02361d2415682b1058e0b140848635091e135c327875d181219841b5867f16460aa40ff804f01d508de0ee852f0a560ac42f984350c69087e10f81dd0fd618cc21985f70a4610da10fc74901aa087c3ac88eb04661d4c1f48b7d01c608da13fc621146108de30d8ba117821de2119c75911d603740f9879508ba1d1c1bc861b15122d242b8875d0c9e0a1c403421f81aa09fc3a985990e8e0a1411b861b07d2011432780290eba09dc16d862516ee059410f823303e2027c23181d50c660ab211bc5870b1e251c01482db0c4a08dc0a982be850b03543a987470c360fa421683b90eba1a3c01482d704ee18940b282850c0e26e410f428596ee0114119846103e2135c247846284671d24216833b0e9a04b40ea82b1181207f40848b2306d5087e1498625050a181c3fb82390576087c0a9823304521c04191889c8773011401f858b0bce0f6c1ea833b14b217ec04a427f81aa117413f81ab0e8e18445d488190e020a8c11282390d1626d213fc7470c22035422e82a901ba2ea440c88470c3216f433241fb873606ac15481b781ba068a06ac49512b20b1c16281eb02360d544328343090218ac161862f06ba0f442e3843d0552037406a81b70ec21d445aa89190de106de1548495077207ac08d83430806256416382c5106e19841b9867f0d5203ac13f801d0405035624a8af10b3207ac08d886512b206dc3a280d50e9a1d3c5538813039e212c0fd443d92b20b0c16382c510ca12540f5811b06aa12041a1862b0c5e0d741e8843d0e8e06dc3a287950e9a1d3c18b443d8c5e256416181eb092a219408d8343058e0b141aa848106ba18ac1e880f502c605741a181eb01ea053c21e89130bde19ea21ec1ab06861d843d2874f008a00fc3e943d18c5e12fc17282770d720ef63ae84ff0f0d0ee61f8810908710d761598825097e0b8a1aac3c30e46132a1a1c1eb0686213c19a4343892a2bc40f58865077a121c19acaa50ea507ae4328959058a0b1c24a8af10b3207ac19a873d020a0d7442882b1087210f40498631077a07542fb83ef065e149c34f870303e6122409081e51506063c3fc4335892a121c1a1884e83d712545788959058a0b1c216886710da1cb40f5834108d2108c17e8335077218445d64335892a0f1c5c1883c83d7125457886d5092a219c436873712b2219457880d50e5a02a41e8835505860cd40f54355865e2d4c1aa43d18bde1cc20f5c599024205740a380a704ce07ac4af40d5858a0b1c24a85650e46245c06a83d0866b256419a82ab10da0b1416381f7039e1cbc3a1882d10810cd6436849515e216644328959056210e421e81d507de0cbc293812110c2159419a873707861b140e7848906e216743a14861892a2bc4158843d0a4e0cbc21c83e703aa219c2cc842d06822182436c867092a2bc42cc8959085a041442882b1087210f41a0833103aa0f9c197886188d22182433c49515e221944ac80dd055221ac0828867031e0ac2435c72d17f22e92433c49508720fc41ae8851024e1984026825290c3109442f85fb025921760a385c090a31254082835d087a159616282c7132e159429384328687270c4a48343099106de0db87448c63) (q (ReplayFast.packedGroup 6 0x8c09d82af059205cc43b819e82771dcc32d802304a61a0c002813b02e2042c0cfcb6d0efe1dd42ba88690ac904ee1b58b7504f617e410184eb0aba2aaa08bc2ad0562032e0fe816f065902fe035874701ce1cc406e82cf05661a5a011c61d0c3e0dc200ec01d004607fa035c0bf1286032c3a3806b02761e2432682cf05ca22043f68289022e12b40c0413b80d61cc405f819f0f0e2b1c2458135019607cc3b9807313c60b1405a8b6b1556041c21540b58ba602d42e8407391c61a92035c19f0f0e0aa405f8ac70c52122c09a80cb056601cc3268789080a06ac15981f30ee61e0c0358777042e099c15782c3058e04ea133c18f0ee60aac3528835021226da10bc2ad05620b0c0b7813b85be09dc2ec85d307962daa035c54f00d604ec4d68216833f067c3c480cb03eb193c14d82e501730b0c48a848f017213620cfc1f50efe192420182670e622f140cf426781960a6c324894a83eb185438e41318b822542065c0cb0f0e1d1c098828d0f1104c605f87610c362b1c2458773026a04c41b8890d08aa121c065878711d60aa433d81b31646193c0ee87eb14560b0c330830f05ca015413b8200826302fc56384870e8e04c406587870ab2193c146878901661dfc22b84db09ae0f542518956826302fc563848701961e1c070c64f056a0f7a065c761017e1dcc065873101c2167c18488b5035a2a6c1b381cb020f02c450440e1817e2b1c245813511d618a408340cb8ec2032c4758782819702fc3b08ac7090e1d1c245813509f218a408380cb01c203b448c4107855206b40d9877306e219ec3ba890d03ba1fac51582b10d5a05bc1878c0913fd032e2fd82a90ee6032c2e985990b3a1e24167864d0c81032e2cf860104f607d415682b1058605bc15e836b027e032c59140e18ec20aa40d681b30356171c3b980e10ab206bc07986ef020e174c2e8827703ea0eec15682b1058605bc19682df0c6a04c4087c48f09a9041e2ce859b0ac21e242fc83e7076d032e2cf83ed021e032c2b08109020e174c0fa8793055a1b9c35a8535059106be0b1815d029e255c46980851725038627c83710cf61dd4486810f14560c3c4028341002102fe3b980bf0aea15f40708761026a0dc4154862b13022c8a070c0bf0afa15d42bc80e10ee607cc2a8813506e21a14154862b11aa10544c08027181e07841b040bf835e15dc3c1855b0c3a1e1c0708731017e153413382b305fe1e2440b82c30c6d0bfe32582ff0d95099e0d785770aa202fe0d780bf10c60bf434540bf835e15742ad8761103e15dc3c185590f0e15c405f83030f1102fe324808b0a7600fc19e85e9017e179c13384b2860706bc2ad855d0c3a0dd43c380e10e6218d4247864f06061ddc1ed846109a50c0e31b864f058e0b1431a848f103e17e41f383e90efe14d422b83050dce110c26983ad065e0eec53541af8f0e03843988773026a1a2432b84f906061d844f781af0c9e202c3bb8b6311ea0fb43bc41af93de04d43b9848711e20fb40d743038606100c07081350ee61a241b886850f0e1cc42b88843061617b438b834311e207541f68c0e861704d43b986890cae13e43bb8b6311ea23141f680628607103424387890f0e03843b981350d12218c47888d506e2195c181830b07da1dfc34287770cb6303c0ea81d703c21d8404584e8881b1dcc3c481350d12195c07087310f0e1924475876110860acc49640e1881a04d4070440d8ab215d430e855b0d161e1c17e840d0f12218c3c3864b106a14843bf440d8c6a1044431848f07ce193c3a38b1909b20f544ab40e18d1215c43b9840d0ec203843c38657108619fc2f686a88cff1a243b980e10cae218c28082a881c310343b080e10c361dcc34484770dce11542bc855115ce26cc16282c70cc219fc519849e8cff046c0f581050cc7305c379440f8cc219c2070c0e1081b1dcc344867f06e103863c4840d0f0e1d842bc85510ee61a241bb86b7055218ac070840f082a17dc01387e706c2078460182b08aa31e0c2b8823f055218ac0d58944881b1d84344877306e215c42e3829b0cae1544122840c8aa31d8432586630aa21aa638387768cc7137c3b0829b0d8a17a42f885990a521c1c3bb833307b6198c46a45358c6a18dc163849e8a43185425485350a420f84259c3d50966255a345c5770f0615d43c3855b0aba15c415481ab0a3e153401f881f0ec11a2624589d28cff18ac5c4467b855206b459186d9021d18c62e082e48c47058c3a3409981321e1a2f7c64f05c517b632787ae88670fdc22884328123193c04845e588b6113c2ab85ec8b93174c2e88257016b02d438c45658c9a1fb2218c579086114d632584d88a570a343a34527889e299a291c1c70ddd08ce0fb823289ff13c42e444678926188c4ee8b3107861554391443386720e5c219881a88c70af415d8147033212dc572443d81be1b3221bc2fd127510ce0be84b888632b141e8850913ce25c435d43f58c362ba21e8c579158a279c54489af18321b721dcc0c9020a0fd21cecb470e310de6308854f08b61f3c5c58bef0e7628ea1acc0750add0d1649f87528647166404f42d781de20ca160c5350ebd04ee035846102750a760328abc850f184414386648233183c32383f9096d02f6211839d160a0cac04b80bd0c2204dc40c8c1f02310a1e30881c7064a2bb2121c3fb05f1) (ReplayFast.packedGroup 6 0x25c420183410ee60fdc22780bf12ae0e341d481170c9a1e2430d8893010a135424784ab122a26cc31a82c3060a16642ce850708e217e426e84e30e521d8414482df027605740af82bf01e201fc5e586ee8277052c37785390416083c0d480a700fe15aa042c3a109a202140af411789ae136c24783bb07ae176416a89ea809b01641a0864f022e02fc227817f12ad00ce3a3804d0f1200cc308813b07ee185421480f901e21bbc09fc4f10546183a09dc04d0f1200cc30880590e620d043bf813b084210a423480f901e21bbc1db864d133d04ee30483e70c0a1dfc082834106761e2447182b1087610e40ea8331091e05cc29b84c10a7604ec2cc87610f0e0cb452a413b91c60b0c3268642809b00cc30880590e621d1c02685270efe041409d879908520f9c21d83310c0a0f9c304877f020a18bc47182b10586075415d8537001e08c209dc10501ba305c092812700a6238c162818a809b016439880330c361d1c308877301aa1dfc1fb8a670852037407c80f10e961bbc45e84f1054627cc28d857111263064244804d12ae16243c383c715021ba411f89a50ec101361fb8a99087e183a019c8030066013430387890e8e2a642478b39164d02fe1fc80be8233128c5dc85c4817f113c25186bf010b19642e2404d864a0fe431f86110c1e13c413686ee80670fe419282fd0c220164398803301ba10740268085017b18fc307408587f201643988341008a13c402086ef14da10043bf848f020a2a82026c773067a18543bf81050662258c0f081e3182e10ec093887507e201343e34033864a18444238085017a0cf43268032817b0fe4252847d0caa1844278813e810b0fe419282fd0c2201641a08469095e185423e8bbb065e01042a080d70dde068429d8b0b0f0d016605f877f02761e1c04280590c2202f422e80d5078e1e2408c82fd064a105c1a58331008a0cf409fc6190c1d046608c80bf0efe02f422e80d50f12016430880850f3210a430283fb07f21d1c1678463035d046605f877f017a117406a878902761e1c1e380590c2202141a0833b09de05a43cc84290c0a04fc59f82cf109219dc323817b023105a617e834b066214641e2833d031a08fc1358408827f08bc59f40bd80b2184409d8787010a0d0405f833b0efe2ea442f84231032109442382fd0dde181440180bd01aa0f1c3c4834b06620da428c818d13c902f63778085063e1d1c05e822f09aa2cfc2ed84bc80b304ec3c38085068202fc19d877f0ee61e0c2bc819f00b2117421182fd159a2d2451385f3027e16642e883bb077e0f2c392878909aa18f426d413f88ba217c09f85fb012a04b41038556827f117442f84250c0a1e94103812c80b302fc3bf813b0f0e02140cf857902361dcc06a83c7125230642e8825900b215e43ff813f144e12240b440598af20f1c2e887731252096460c80d50602016427085b102d30ddc381405986020c1c2bc83c70ba224a412c850500b2079c5378b4702d2042c39141e78ee610bc0f380b1099e18a42fc41e7951a18742fc416994de2d1c0b482ae80b30f1c2e8825906a22aac0fc80590cce0dcc0858b08833f137c57b8331159a07845db82fd060e108c3ce845d0876245c08486dc831b15c4287850b0f8617420c3c33d012904fe2818a2709be16c209dc0bf022f1dfc047c52b0e8e023c3c440bf817e18440428c1e817f114c1a08085017e108a08ac29f018102fe3e58622810b03d43a3406b933e1dfa019c44f08ba1dfc4cf8730800b0454019818d000a1e1c035874701ba186c0b1815d029e052c0a386ef0b8201e40428597014e255c172822d0b6a193c15d88690c1602ce2b8856e806700143c3806b0e8e039c07180e901ba1dcc32d86930dca00cc1c6836d091602fc3c4861b112605740598ba10ae20e4c0a781470f06255c27781170aaa133c0c380a9014e08b44d44117828e170429a864f0b320b9415b856e806700cc08ac789017f0014295878680671dcc03580e301d2196c01182530d061be437280050f0e1d1c073873101ba00cc316815d02c602cc0a7814b028e303c05f87750b020fac4a08a14817f07542e0862f0ee615641ba855b12ae14d4042807f0e560d7437780a70ec208ac0ee838f04e900ce01186e5080e121c24185f906e215840598534800b01ac3a380e70e62038c07480dd0ee602fc3c4861b141a05740b1814f0066196c1298005080e121c241862b0bf20dc42b085590c6a18dc4ab848f0cc20e8426a846103ce1dda002c06b01c603a43b980330fe61b04002825301ba039c3988747017e1e240ae813f02c6186c50685c70c5a15e42ba877507d628542338b6d0bf20c3c247849b09d60d043bf8ae708ae198426a80a9022900ce035874701ba02fc3c4815d054e051c0a5814f02c6186c506818d0dde00cc03c8035010a165c0538957045a0aec3058601022e18b42b885790a3a1e0a08bc06b0e8e03740ae814f02c6052c0c686ef010a255c03c8597028e029c11682bb0c02182c2ac80350066186c07180e90ee6102c2038483169217e422a8783064e064c28d82ad047e19841258760817f01ac15380bf0ec218bc08b81dd00d6038c3b980e9017e1d84317811703ae196c37f81d901ba039c3a3815d027e067c09d877908161fc20cfc36f091628342be85b10bea2da42e8413b8ee6196c35982cf0c5e))) (q (ReplayFast.packedGroup 6 0x1363a380130eee00143be804d00f2021416182cf00fe1e22042c74711020214377407f8c361d1c002877d00b21cc403f81ef11c606fc3bf407981f205740b18079028e00d40538799165902161518bf080d71d1c0098777000a1df402c87310ee607cc02b82b500ce00cc18480850ce20b0c03582df0f1209dc5bb8a1d058e062a042c74700261ddc002877d00ce00cc277805903e60ad405485970bde0b7c3c3827705420f2c2ec826504d202ca009c085011a1dfc06a80050efa023c3a3878700b21cc4471810505620974009878312e215e460c80a18076026647781250d42049a01dc2a701be2f5c28284890e71004e046877f000a1df43a380590e620414308803b0ec22c7c1cd8013117900ee046877f010a03543c48747059e2204002877d0076153c27f8aef0ddd021604c8789000a1df422d808d0efe1dcc04787470f0e016439888e3020a0b1c16280850de606dc3c14099800a1df422d864d059e079c050874700b20b941718289056902360468451035102360d4874700b202341fb81a101320b8c15a829905c9026616182cf0b2e1e2430d808d037e1fac57380990ec102363a3808d01b61e24002877d07ee192c3c386150ee6016439882cf034222040e882bd0a8e184432c832f06721e0c42284df132a2b842bc848f0fce0a9c60c88ef073a20ba06dc08d0c5e00143be83f70e8e01640d080db05b207442fd82bd031a25fa0e8c3f703422c9c5a2888b12ae220415d822f0ddd068630082a3054a2d1437740db81b61e1c002877d03421d1c0e883891532053c59384b106be0b2c14541d1811a036c002877d03421d1c02c873111221e0c4b888430c5e1dcc0e882df0fea1a520d0c0050efa1d840d088910f0506860d08746834f2a1c104801d04f6067206dc62f011a171c25f408d885a193432787890f0e186c04680db060a0ce40fb81f10ec21e0c2bc889303f6166410589150586069c09684dd0f4a14120d3c1d504d60aec30681a7072d082e216861b0af2224c0fd848f0c662d3c27941fb8c6a18dc2e9817308de1e4c373853481b7168446185a10ec2153c3c1857915ce0b1c16280b4811b193c3c3864d0f1202342d080db0416083c19784dd0a51036e046864f0f0e19343c480db03f6111407f8b1f01fe181c3b08ae705860ac415e81d502ee1964144871481b7181c2d0832f0882112c3b08ae705860b1c16280b514f20af42b88783160200ec06780db0e8d083e046864f0f0e19343c4820b065e112c2d08ae7058e0b1405a8a790ae21e0c43881a8841702340fd881b035107ee32787870c9a1e2430d89be811b19343278339060a1e2430d878703f61374304804508861e0c268857914e602320fdc47f104607ea0cdc183058e066a035c64d0a621fb4035420788f205ee0bd84b6840b0c640f8852c83cf135c26d84ad046d07461828432839b094c20741bf87ee0c1449341af88b62fba0d1c5631461067615882ad02de0eac1b586a304a6121456f419b820605b424c817483330bf43cc407f88ba113c39888e30efd004e02c81ab0e62037407280df00261dfc22883f7084e2d1417e831903a214f40ce819b0d79004e39888e30586023c3c388810e6228d408288e3058610b4009845b03d61e2403f8761039a2c7c18c833d0f32118a03fc1ab00761e0c2bc8b4900fe2f5c28283950e7100ee0df852280270164398801303320fdc01d4199833201643984199884a17ec0d1878308460bf40d5811b0076151c41d833880771dfc211867303320c7c15d82c311c5004e211803b00260fec10281d0834313e403381a10e6201640d4c0050ef906863bb84f903e61e9415480dd0ee6046c45a877d16961dfc22883f708460bf441d815d0cb20e5a033c1f30f4a1dcc002877d00b21cc415a8309131e09dc16f82c30b2e02a4338405981ea06840d482b30ec2019c02c84230eee0bf418c878312b618ac284406783520acc3b081a101ea0164211885f0eee0bf4189831906361e0c4ad883b035e04dc0338a2c835f03fc3bb82b103aa057447984fb0fe2073c3c341a981ea068402c84230eee0c6c189895d1459068622f80590eed067e0328596831b05ec3eb41178e8e060c0c280050efa13e401181170f1207cc1468787027715e41e389290247174412c871880471dcc002877d09f2045c0f9818d12e2035430d813b17fa18b42aa85790afe1e1c3d583c30992132c598891515e20ebc1d581230e0a094c011883903c20ac209dc4810c5604ea0c6c00301be2d6c08088ef024a0abc54e825d075e024c369869f0c36079426f85f907e605a424484c30cbe169c578416997fa18b42bf83b0824725c402981230f7904ee30d889309121ce42fc850512aa19e2011c97108061dcc080813b023a05a432d865d0396008c29587891662124c0bfc7390df505a60d884e30a0a14ac2bb86270c561e243d584ca827704044b88773055204ac29581b1090a13143c481cb00462cc208bc78312e21dcc3b087a500ae1e7c562814307a2284c0eb82530d9a1e1c3618b13011e0cda05fc69d06d501fe30f83ef17c618b2026c0590e6200cc3c1804d0f0e15e4201877300fe1dfc08288e305620b0c12e80850f121934172899f04ee0cf44ce4085820a15e444982c70de60a9c4d7850516ce141c2fb821e80ff1d1c02c873100661e0c02687870af2) (q (ReplayFast.packedGroup 6 0xa3e1478004849b09340024087810e0012040c08100090a4e2c7800484930924002425184a20012148c58500090a362c680048387070c00241c98392001213ec293000909d647187dc8497092c3ae425f85860d942cb424b814a1f640028b550b29091e07382a9090e10ac00f8348833f0b0c0cf8b50814b02940024221844200120ffc25f04c20ab20fcc173165d047e0ee811f11d5062e123800482b7168401341318c422842058c64f091e12ac098863880d7041402584cf00b21b943718489090e0ee403540ab8e4602ac0588200821330642448a20818b193432284ad0c4a0b9204dc72d020a1d52013c09b004e006400e84570fd60b0c40f8a630be6123c25484ab0c6a1f8c32786308137009c00c801d08ae23dc531805b895200aa00ec15b0032009c08d81dd0fd614bc158816f021207fc3c98687003a0cc460780c5031500763f581dd056205bc04d852f004e046c00c81ff04f20dcc33381f900b6007415441ff8136174c2eb857d068e0f3c5c88b6e813709ec04d418b868e1e142eb4109804e00640ee87eb0586157c1008277000a04243ed80290fa21d5422e86110cd104260ee815b040209e43f582b102de09ec1b581ff17320424591415b82b600143ee80190fd60b0c14c407180e200bc51c8a4082b7056c0c581a18fb200141de80288317009c0ee8a690abe1f7c3db8c150eb906062c3858f13d9056e0a080190c9d050600287eb0586201a08fc1b5003a0a42042c7690009012e25084cc8033207c27387eb03ba0ac40b78b99004e046c00c81ab03fa047c3c986870096303c06282a8809705bc084818080330214002804b103e139c2fb84dd0fd60774158816f0a5e2e64013811b0032056c0848181028207f20c0c25704f60dac32d801d17b5056e0f9815b04ee095c13d83af0d8e0ccc1a083c7002217442b882510a2e2ab428f4141903e13942f987eb03ba0ac40b7852f1732009c08d81410212056c0fb832d00ce1dea0adca550bae0ccc1e686c70cda2dba0a0c1b3103e139c2fb85f30fd60774158816f0a5e2e64013811b1646094c3468683181e07dc21a83270282120423a4019800a077408f82a70b7223c43ae87d9127e24641d38a41003102163f581dd056205bc2e3811f0356021208fc1fd0496095c4134085800a012c2c5881f09ba077415880ff004e0a54124808504520894003875314821ea43808803054a055416b40858096162c14a82490fd60b0c0ee82b101fe203c42a802b15e2123c11081808097157c3f582c303ba0ac407f802703e6021402580a9049606ac3d287590e421d4449f88810dea020c0ad85b70c25021616282570fc207f4100804703e61e943ac87210ea224fc14687d5026e1f7c22f8a550f69012e40f84e50fd60774158816f0a5e2e64013811b075e0eb436386b505921c8c06a806706661d5c32f402783ba0ac413a8b99149e02142978b5b0206207c27387eb023e095c13e83330286015c025811d11d2009c0d0408584ea02140ee8b5b05622e6440f852f0fd6139c025c1dd023e095c081818b06661b0c3638253075e012c00e8a168317095c0818143104e047605882a7118102160ee82b11732207c3f5880d010a040c273805715ae04740958279031502160ee880d16b62e6440f852f0562139c08f8333020609e4042429f800a0a66327880685170ad4173427d8d861b1c12983af003a264208fcad713c2291a08ec11f023a007450e8257039509d613a855f0e8109d60f982b50fd60b0c40f84dd04ea1cf4002872d11021d4438582df0e4e2902104c01d041219f213ac72d04db1c840024269857a0aec2a1817b910605ec323426789be168453c87e700ce0ccc36386c50d5e15cc2e885d3079a09f2132c809014d09662c58004846f2074002423181b2033c214421b8bb209642e841c58a9e071410d41db8b420f1c1e683c1092a126436784e51326290c0ed422f8eb200141d9822f0e421f52117c75116aa1bd40788af882eb0d44554834a82db12641638a2902da059c0ba422d862e0012115c64f0be2136425385c083830704002421f802e003400a82f6842f0714002420f90b604ba0c0c181014d082e2408b41183107ee30d85a50c6e095c2eb41f78912282a0f3c3c708aa197c361833710ea0d4405680210156036c42c807e83a30fdc38886e10cb20c7c15e41b796620f0c1d541a9931a00120d1cc25000906860ee881f0562139c0e5411786622c4c4b1810503c2078c24b40db8af224a2059c2950009023e30d85d10ffa18d2046c3c316621b5a042c6c506d501fe17687c9062101e6227881a80d7068c22a405980b2133a033c49314b9016623784cc809b09844ec4033890e0aa40d58ac7086e218a011c3430fa1004e21480670845003e1e585d8800b1d1c002877d00b21cc4007801309f2008c16182cf0b2e238c15682af0f1202a408081030c36245431b849304be0ebc33c85f904fe14940c986d0804700cc009c00f0e8e004c3bb80050efa01643988783009a008c3c3852b0f1100ce007874700261ddc002877d00b21844019808501f20c94602842900cf0fdc234404d80261ddc00783c7000a1df43a380590e621e0c03389710af2045c4948c190ba200ec12c88ef0256014c38c400f80d61d843a380050efa01343c3864f0a560a143c4800f05862454227848f09ad) (ReplayFast.packedGroup 6 0x1d7201bc0050ea6085c0e481c10e8a1c0412182a5006e24cc06840378356085c3a281c103921c0415280050ea6090c01b80cb80c21d7406881dd163e1fac0ad80ca81a300143a9861102ae1c4a01bc00b0e9a06ac10b87450e5a263c13b895e801700143a98611063204e40aa81510852037400588bd000a1d4c18c86110852081428f854b0a9e00dc3a28701126603420a8c0050ea60c640aa81390c2210a400580050ea6184418c8155085208341498295128e096409c80370e02195431f80d10802212416684ba806f00143a9820d0eaa184418c84290eba00dc1cd83f50ebe0b3c0a886030c1609a20a8c0050ea6184438d81510e89055600287530c2218241fc83fb010a1c041c18293052a251a0a8c09b163d04e600287530632117c21180c5800a1d4c22f80f701de1c040e080c4826b0ebc3764081854a0aec15e822102aa054405382ff0512020412840e99756141c1c888e681cf096423240e388a61d5206cc3f70e2101ce14781c480670b3c326864302ee253a002c0a500660364071875f0c3628343a48745000a1cb4073813516ee01cc18482a9035a2a6c0e582ab1019001601980e30ebe001401480af05ae09f43aa84ab0226115c26b84f3018f0b7409c403381b2038c3af861b141a00143a4848704162b6c43489810aaa15d41b880330e8a1ee43bd8b2301d227dc063403381c61d7c30d80d915b61d642e384bf000a0a3c11f894b12a600ca071c0e3014a1d12071c005067a03643a482cf02fe121c0c887b91302229c15380e9032a038c1f5861f0bf226ac0c9818f03f906562be83c10bb2063e13b802881c70364002833d0e920b3c0bf8487130206441b88b2301b2001419e82cf02fe064415480e3031d064630e857510d1063e15480e90e920ec43f9802904ee27da0bfc64d0052190c0bbc4ad05ad055e19e83050ebe02bc3aa4153836a138c0eb82ad032a096c0d34005814a00143a2815b01b3001c3ae40058e8a24cc3af802703ba2c7c3f5859903fe05bc36982c90d6624343428005023601845ba875d065a2a2c604820103fa278455582a70c5615f41878412800b1cb400280e71321032616380b480db009c5f5888680a70aa43df8a88803f0a9c0f9875d00c21cb430d8247024a04ac00f806d0e9a1d5c02980d501261204560409383e61d2404985f90202064439c86528127032433c86750d5e1fcc1d78477050208740c782c50b52098a036c2a70eba0184396812b003e07cc1238753024a186c3a483410eb201740d8862d183212240578101090a19740bf406784aa209a02ec57f0aee189c31585790e92155403180df158a0aa427e85010bf20fc41f980c902d2115409281270cda1b0c0db8185098a0174510834b066e16ac026863680c715540318b870926019c13081b70786024c1298703033a07842d640638aaa11540db8063116a1eaa02fc03b11d500f605982e50c9600ac2b880610e5a193c148828d128e001c3a983f90bc6177c16f846d04b21d640f582b512e21d54036803b055206ac01e82bf057a11f411e863f0962017a01ec3f90472054c0aa8655007a017c018838080bf0a0c132403d8c02107c20d8351057600f402f80a680db0fe403687c101a6196423c85c480db074426f850305fa108c43f806c80c3018416182cf055a0abc01581d501fe186c0578915000e1d54247875307ee0362030c06101660b9415f864b044a001c0158753015e1d541fb845301a6055c38082a50475055e07b842481a7180415e4061816601840a9815502ae0b9411c80d30c961c04003802b0ea602bc07b8755183e114c1a88423014e19cc1bf415780c211ec23c82c3059e0ab4157802b03aa03fc30d80af000e1d543a980d988a606fc2e281dd0e2e1d12069c2590eb215c4059882505ca1d1432588eb000e00ac54480dd0ea602bc17e875508a6108a030c06101a60a44146894680c302cc4188157059a05dc172864b000e00ac3a980af0eaa0fdc22985c500c208e438040d38166034c06c8151046209341148221056e251c05382e505be0f64415864f0c9604540c6802b026602bc2e287548463034c06782310586165c58b80810e8a251c3f581ec8463054417f8081074a001c053875306a208c21d5c1b5086102160e08084806300c407d42198d4e17aa107c20f04310ea60d582508743092c3b8422789ee089c2b7439d8a9a2caa1b3c1850cc103161b387e4800b0314002407180e200120c0c181000907160e2800487270ecc002437986f20012127c24f00090e0e520800486ff0dfc00243778b7a0012137c26f00090dce3c0800486df13d4002436d876a00121b3c419000906f60de800486cb13b400241ed83da0012003c007000903f607e800486c32d54002435f8d1e00121aec49100090d46587800486932fb40024283850600121a3cb8b00090d0e328800486832f7c0024333961a0012193cb7100090c7e3e78004862f14cc00243138ea20012185c94d00090c1e1c1800486071aac002423984720012180c807000900f601e800485ff1cd400242d991ae001216bc62500090b5644c8004859721e4002402980520012150c92100090a6641f800480fb01f4002407b80f60012111c223000908f611e8004846b08d4002422984520012113c227000909061208004852b161c002408381060012112c2250009)))) (q (q (ReplayFast.packedGroup 6 0x2c0f98759000a1d4c3a482c3059e165c3af80a9015e066c0988b8704be0ab4157875501fe04041fb87110e9a0f1c00f857b0cbe077c3ba4037803a00143a9828f057e1fdc0698229044a0af4152870100ba00cc16a875f015e00da02ec2bf044a0af4152870104520884069860d023600143a9803900ba1d5404d8469015e238c158831b04ba1e6406e809880bb183400287530072007414781f308a21d3402e894707c611f425880a700f6202202ec01d0eba002c3ac80050ea60c843cc80dd11de27ec09d403d8b3a079a01ac28f05bd00c608d80050ea600f415282a305721c0414781c3031600c401a8798807b00f40ab805d003a1d74005875902ae137c3f3811b03e615e460c805f0ebe18543aa809b0142238a02fc01d0eba002c3ac8749015e2a04133405d803a1d74005828f0eb2137c3f381f300f215e43af8ae70b42032201ec11b0cb200f400e875d00161d640028753051e00cc3af80af0eaa0fdc2278447105211e4418832f05fe033c53c839708460bf43e583a307522d2201ec01d0eba002c3ac803d0ebe15e460c804100ba00ec477405d803a1d740058b3f045208843ac8579183207cc3a480b50b3205ec3238883096a20c44a380a701860e3405487ac808307fc2e9825504ae0ab201ec11b0cb200743ae800b03e61d6400287530c5e02bc0cd818d0eaa0fdc2268447065e11443a683c7162615e400fc6e90e32176200ec00b0eb200143a985c7003a1d7c30d803d0bfa17ec2ff80a301a60a7c0c680610e5a017c3a2806700ba18b460c84890cb202bc0cd8755088e1134228832f00821d34122803b16260aa400f809309860ac457881d50645019e030872d001625c43ac405f81460a7c030872d003a1d7c30d85c700161d6402f80e5102227c44c8874b00cd017e030872d01460a7c00e875f00161d6402e8c1900bd00f605d8745014602cc00e875f0c36171c0058759000a1d4c3a480af0eaa0fdc06280610e5a25c40cd80cb08a200f402e862d183200ec15481ab0362007c128818509861f2c48a84290cc20c2c53880fa8197031400e875f00c21cb40cd800b0eb225c40028753015e1d541fb861b019601740c2862d1832130c01c8425166203ec1b58109018613845c640cb818a00743af819b01761d140028753015e1d541fb85c7003e243a062c0bb0e8a0a14051c01d0ebe00143a985970146123c0578755018a193c22787ee818b165c054801d0ebe028c0fc861b058618dc0ff836b075e0abc0058759000a1d245c3816900c218ac3968109077209fa05dc0bb000a1d4c00e875f015e1d541fb800b0eb201fc0da88eb01ba0184396830900ba289205dc061011307cc15a402188ba0acc386401d8166247a005c0050ea61844005801d0eba193c05982590042085c13780888043008400e875d00161d14047c64f028101e6326894e803b0084005801d0c4e01e4047828f1296253c07e875f015b0b0c573408f8ae2171c00287530c221d140ee802702b616642e5875f112a07f41678603035602b4008851680f30084005864d0ebe2b9c4d982c3091e00143a9815b015e1d143aa821707ee113c16c83790082171403c86590fed0076010800b003a19343af861b15ce16844d985d302e6095c0ad80b4803b008400580050ea602ec3af861b15ce16844d985d3011e05cc12b844f003a02d205dc021001600143a482cf0fda1d54056874d15d6267c5db872d01d20b6453b88ad0e8902b600287530c220c6422d8155084e031407e40a385860b3c48a875e80ff193c1ef4021800a1d4c010860d07f20fec0aa83770f450086010875f008a055c00580050ea6184409f860f054a1c040578325006f149c3aa402182ae00cc005c0050ea6184427c800b0e9a00dc12780cb0e8a0a3c05d82590526251c1fc8021015a055c1b78045064a02f2010c00b0e9a02ec12c875d0ae20f1c2e88599125200dc0028753049e0a4c4a38c1901961d1427c82cf14a21d5419d8021047e01140c34021878e174410d859b014629ec0108aab00fe1c6424483870ead02ee0658745051e00dc005874d000a1d4c30884f902720dcc1248221019a022405682cf01020a1a056c75d078e00143a4875f097e186c437820b136616840fd894b03ee15d42eb89930e5a0dc40c280ad121a2b4418888e881130a3c12883430a9a022411b85170176192c10c40cd81961d14147803704920944002875306e604e4127800b06161c0412182a5019e0334424854501a21d741a1854d011202ec2f540d18ebe186c02085c715ce26cc16082c3091e1fdc22640cb8196002c3a68037000a1d4c12787490ae20964149875d128e0f1c2e8859901a22a043af82cf14a21e843aa40d184b21d742b8800b0e9a24a413d83c7043600dc0028753049e0a4c4a383f90c221d240ab80450c1e18fc00d80d10e5a015c49c86711426244406a832c81a300143a983250c2203dc21440cb806e002c3a6811d0272046c00287530e92038c380824301860a9406580d1036606b43d081dd1491038e00287530e920e0c19280f7008a28e43d080e28273089415187fb04fa092208ec03700161d34396811d01be0404455411d80ae00143a987490612284c09c81ad0286080415682b104ae04740e5414383ba1b340228af505fa1ea209cc0050ea618443a4898f13be050c366846504f6) (q (ReplayFast.packedGroup 6 0x16c00e828f0af230645ce85c702aa0a944b88265035606c408f80a704420a0c12480870106185c2c8411f82ca0104035c0b5023e06141e68aab00d604a208fc1cb04d9022608d808904de0e8201ac035023d04ee09d83de823f050412b4035806a07cc15a822f006a016c0da811f114e15e45a487f1151626bc1798c19091211541b882a90dfa2434012830d12520f1c13c85b10ba1047e1178035036a0aa406e809f023e04ec16e80290fb208941d382630019047e0a080f705c9027e0da811e806b016c117809f02c2096c09d813d006a1cba09ec3a10af20e840cc813d0282091c16f876504ee24a20ccc04d0ed504f616c805d027a06fc11283e300fa164a0b0c09f045e06dc39e872f051e21ac0a0801d04ce0e842bc822503a60a940cc870b0356020c0b082b90315074e15e82bb029e08a450d41b785661dac02e81b70196020c30c409f845e143402d40598e721412019c059030a072c0194059824a04040e5865b00620f3402c857280eb04e403a8163013d05de1568ac9055d047e0e9811e8117022c059817684df02cc133417d827204ec045817c84db1b4c157426782760504172413d80ba04f2019c8ef006506461528190801b017413381b7001a1862135c13907fa054c19c844c84d305240ae4267829e06dc0b080830c7d099601d82a88247048c2ec426382c6033a123c01d00ba117c12386010c1a0a9444686f0848f25740aa4199833214220bdc1a71362032a02dc05b0282091c144816902f5091e0b382e484570a3c172417b82ce098c0bd86070455016e02d811b00cb0ad412f405b80b6059c0ab81af0ed61cbc0a082e505ae05a426b846108ae01920d7c167004e16640a082e5048e05b20abc16702720504172826505ad017e22781ae80b7059c02d82b501fa055c174405b82ce117402e81cf00be136c0ae835b00b5083e0b3814101f908162cc802a82ab08140aa80a6825b0cec09641b7840a055410780ca80b7135c09b805b11e505de09d81b702ed09960b4817a84c70504142425f82ce096e0a082e284af0b7c127c24f05ad055e0ab82d684ab00a416b82db049f051c0cf41cf88ba01740e7424782d20b5a122c5690ace11fa005c2b302ba051c144800a847b020c065423b829e069c0028597047a0afa11bc60106a2053c0d38218846b186c2408493011908c60a3810502ba03740b5422b82da0aec0bd85430271089604380ca82d71bcc0b58124843b052c0b042198d36051c053420582ae08620aac155040908660a382bc841f01f4053420d8c9e134a046c555011905de09c81bf02ed04b609c8163017604b20bbc08b027605da104c08301e6032a102c221057507ee0a082de806b050401a41eb86a2029a0f0c44f03bf2ecc06541cf80be1f2c06541c7829605720e2c44f060a151a032c76f0eda16bc3b2404384e6010c1078065037f055c0aa80a682fb05040bb40d981b205f42a941b7839e2fea0d7c05b09ad069e03e8004834701f4065419f800a08d415f419d81f2090a0cac44902fb05f40c3419382960dea0c8c14b0665063e0a7815c82bf072c331406980d20f7403e80c0800b057c002416182c200120aec15d000901f603e80048107020c00240f381e6001207cc0f9000903b6076800481e303c40024087810e00120a7c14f000905260a48004828f051c0024145828a00120a6c14d0009052e0a58004831b18bc25f41878c5e12e20c0c62f0975010e317804282ff18bc2e1402b8c8e00aa0bdc643005505de320802a82db19140154169895a00aa0b3c64d0055058e1b4802a82af0b4c015415585a200aa0a9c4af0055054625a802a82870e2c0154141859e00aa045c08b005504ee325802a82730cf4015411d8c2a00aa029c1b500a5002601f80088213070409c40fb85da1f3207bc0b3077903d630d863681d3092c561406d8c2201b2071c2a306ed036e14d85ec818b13bc06240d384b20602068c1c716f1033e1148358809b013401540cd8c36193c1f080b109b1032e0b18004818b0a541c140938c9e1844296838f06c6200c1fc822b07c2177405384a709ae117415a809305c102ee135856e815f09b400240a3800a0e4c1898361064e1baa050c6111135026e18e81a2813304143e84093894e208203dc5390b660c1419d404d859e0b6200cc16d0032013431987ea809b0d5459885ab0be6013431d40798512070c0c5406d863206bc042406783f2059c5374061809a05cc05a405f8846017607a8004806f0014121866a806706ec0934031830a2aac095401f835a075c1548a050561007618980048017067c16f400580161d6400e875d003e1e544d78745000a1d24475806d02ae00c43968ac506122d243f88153072a0eac35d80330e521d7a018c0050ea6002c3ac801d0eba007c3a2879500621d7c057875508a615e40294031803e1d14005875911d600743ae8749000a046c3ca89af02a608240ea806d02ae0b3c01980310af22d243f88c19004a0e543e689eb01b500c600f874500161d6447580dd003a1d743ca806d000a1d4c2bc8b490a0a0bf426e842308ba114c22f84bf067614fa00fc01d000a1d4c00f872d05660d7c16c802185860b3c2cb82af097e03fc010401f80161d644b880050ea61d2401882c3059e007c3af80af04be1d540ab83f7089e186c4934031806200da00fc01d0eba) (ReplayFast.packedGroup 6 0x12095c50f0009049e2a58004824b0c74002412385260012090c513000904562888004821b0c9400241018a2a0012072c5170009037e28e800481b3147c00240bf89de001204fc2590009024e2a68004811b0c5400240898632001203cc54f000901ae308800480270014308801280c716742ba85d080c3001402287bb03e208b406c4059800a193c01f82590166024c2f4403b866e244436281850dca012a019c1d904f2080200bc4f9000b005c4328004804303740d1401780b2005c00280210c3608bc05780d5033625c401984df00c202342fc8063090212243158887007606c45c0810116b6049454e81e30986197c2d3863480c7001430d822f0042137c2fc80af011a25c40cd889317fa018c2bf810116b60fcc54e81e30cbd00ce019822f000a00844b8819b01aa02bc035808900c61204244862b04ca1ce40d8848500f1018e11780050042186c4498bfd0afe018a044c021000a000c08080bf058a0aba035c005045e00844b8819b01121204244862b007601ac1324089845e001401089710c36224c5fe857f00c608d406f810108aa04941b382ae80d706c40354059800a005c1178021036a2b141848089150a1204244862b00b101e632e86fa80d700840028079020204941578127030a01aa03cc0af045e1ce435d8502807b165c16680788067008400280d5045e15e4105803d008225c4072803b036200ca00bc017021a045404f872f00c21d0c435810f051e0e24148822901c6092412681c300fa1c2c15287fa822b005c08680050c3608bc02e822509be17e41f38209019601f4064832b019a10a2064c05d08be032204fc017013e08ba086c0af045e1cf404f810c80b700740994017815e005c39e886b000a008406a873f015e1cf402d8737007a1d0c0f6810f844a04840ae403d800a186c010822f0af20f1c105804103ee019c01e85d080b7008402d8004802f005c002802101aa043408a876d0d2206342e3810e822b01740108115000904360578021000a1dac09186910b8e0632048c0f901e21c2a00bc017015e1cf40f9809110d60ad43a180b3021904860a78a1a821b058416f4017821a005a08ac45300b6077a00bc0170122043e02e822501920574229814f0fba07b442b4091845e06d40484017845e02bc0da82a901ba005c04887d8802f02bc0f680cb02ba04cc043814f002d0246002861b004208bc2bc8b77135e07dc1058c2313260242086c02101aa0012083c685021a196a066c60106a2086203cc07d034e05ec15b807881730b0c2cb891507ba043a010c22f019a00840578797000a02e408a87d90ada224c0da82a9135e2d9c06e8507026611b407140b9845e03340f98021015e1e5c002873d01721f642b6889313ce06d45628a89135e2d9c283846f12e2245412986bb001e1982066c021015e1dac066800b801622fc09040cd815e00843b5873d019a1e5c117812b0fb201841b2813301ba041a099c0cb02ba020c0a5870e820f25c415481b1020d04ae147864f023e0f8403e880902f5041e020815f1556041c09540cd800a02bc010856d050a0b0c47187d1019a165a08ac0050c9e01fc180811f05860f8403e8115122a04cc247820c81730014059864f01720a2a0a3c27d05ae051c2cb819e82430acc14782d90586165c14e82ac804303ec010411f8b2e0c02081c1210601024622a811e80a7032c0ae807d028e0ad42cb82d705bd003e13d800e8043014c010809108b616e40b580f901e216ea010c22f004207cc02980f7056a0ba416f88eb0c9e0b0c06e874303c209d2029c021045e001430d81b503e6100c2e387f10af22d2454582f3135e2d9c28282fd0a0e137423782a900a618d406e859907a61792010c02101f7117402e80c9803a05aa010c0210e5e03ec002822f00c2032422d85790c36100c15a810300820b0c0e882df0eda08c416b40c9804203ec2e3872f0806155c0b2844f0eda018400280c911c6258c2cc8633109505960ef80f901e20074378402181f600840b280fa819308bc002857900820324081416b8196108c0ae808302960bd2081c22f0af200145ce8893055e245409888e30202040c237849f0a0e1b942428b6680430a3c2e382d90042252a0b2c06106ca0594065815d010601f40a5814703d619920b2c22f000a186c2bc80dd10d603c407c82f705f201040e2854902d5018611780050af2186c26f85a115ce01844d940fb874202440e780fb01c20e8207dc0fb074105860d1859681f707d4002408d800a08bc4b884df011a1204244862b110e00ec28181b101f61aec2d3810111922bc2046c0050c3608bc26f85f911262ff42bf8235011a0dc452183b911b218cc1574123874202bc3b582b30166048c12b413d832a110a091c59700fa068c1508344823f198448a40d988fe091427d827102fd02fe5ad810103ca2a7405f4089803e0c240e6405b81b2016c2a9406b858a06ea02dc47902b900d60c18185098e048a002c035045e016c002806b036a2b1407281b502761e9c0fd827705ae07f447d89f102ca0144366406b82760e842bc8b9d01ca05040dc81b105be09dc16b85d302ca07fc035400580b600d41178089000a06d40724005845e016c01a808901ca06ac2e3811b056a0a3c00e811f00fa09440c582290b220e7c0028809032503962bc8c1905520394132411f845e))) (q (q (ReplayFast.packedGroup 6 0x238c1618256808f0b0c2cb82af0c6e02a40ff81ca8067059c147822b00d206fa009c00900260a3c091815f047600a43c64021811a036200ac0150042050412780288043005400480210ed6011c3d8803300a610b43cb830900ae02644b18a9f120e2c5421e4033801205f43ec803300a71cf400483348077007402d80ed0e1d00ce1e380571272284c019803a808f008400a81cf00121dac09c8031008e1cf4004820900a603b400e870e80a700240ae80cb040e021c03e81bf00a6058c0a1878d04d2029a029c1390055011e00487d10f2e0114184809912c62c540ea809d065e1a643f481f907e21b32018c01d038900860528020804705bc3694021802a00840ef81390012011401187b10676014c0dc80950ae224041254023851e00243e881f302720114039808b0e7a092c47180990562075412e816103a20cfc023832f06ae166454f81290d3208440c284c50ae21c642ea402182fa092c09c8009004215c4091815f0f1a054c01187b1078e17442cc81410055008e0e189ad04d500860ba80090422014c11981250e1e05040404015806200240328023085a00c400a80530012186c05787970f621dac01087d9041607dc03383c716ee018c0f34021801200fc05980210336017c04381ab03820aa41bd80dd043901962b8812302be224c243878c80a700240ba828f00a6084200ac0e3038a05d4147821101a2092404682f504520052018c0090062008e057802280430024022803f0166017c0d181ab019a0084154403187fa0c140188045046e082405e401382ea0a3c009806184a201f40664031847608dc018405f8316014e194825080630df4022803100a6026c0e9805f0382181432a87f708fa0b340c0405380260ad4004804500a5017e02281cf03a604040e088010ce500c600982b500120df4022803100a7068c01f81bc80630c1402281cf0672065c0e9401382ea0762004c00900260174112800d02be098a004c8650011004e009873305e20bbc03580450fd21e6c18283f70c1e04fc15282eb01f2078a016c0930495004e0168013001205d4032402d802600240b381cd02720114035825b00be0ad419d81df02ca07c40dd809d03d20bd2009c009005a06ac15481c103920374018805300c204540094061839207040ba8139008a01ac0cb82f7036e04040cf8163017601d2029c24300d6211c1c28469029a054c23e403183920704121806b011210a2016c009039a04e4022806b01ce00b406e886b01f203c42dd807b00e2014c018819f02560bd40b18226806301ac0b580850ae21bac3788041006222ac184801f0395014e00e8384805b073409c804500f601c40168061008a04e40e6807100a611a2016c1cd00d6211c016846880e301ac0a58071021a0fe405e407b808a01ac0ef816503e206ec00e82f480c301140358423084a067c09583f70259014e1fb813900d610a4086819f0256058c0bd82270cca035c0ae402d87ee011403581530d7a10a423e81e30256035c0a482f505ae06941244009801203ec0298009031a01ec02e80d5038207241128059005a215c0c88708805b07240e0824302ea01740358453060a018409e842705ee0484016407b8d22073402e80d50c360114112805900e201ec3ee87b30eda215c0fb8b770ab2082c03381e680f701ac1fb8453060a04f4213834f043e04ac067407180d6052c0d8819e80b301740c74053801200fc022806b013e039c106810103820bd407781c6805b03bc0358453060a044449e8847026e061c04b8070801300b40e081c9048606ac004806b00b2014c08a8297085101660e081c9048605d40358121085203c40f24053805a05d40e0804500d6040433980f100a500b600e800902fe00b4086812b05ea03c40ae80cb029a051403e819f05ae029c1118248805b00b403d806b03ca0fec02c41e580d6079429381ed01ba21ac07c82a90de21c240828a9a83db01ac11e866483cb0ad40dec18d06bd05fe022806b0362052c0cf810d05ea0534078815c80f7011403581df02ca0a3c0f881b100f606ec17a407b83be01ec0de8aa302fd06ee078806b03e2077c0d8819f029a0572016c06b011207940e681cf03e209040e081c9056a06ec016845b03d7063417441bb8486022403582f700b303c4214400980d607ac02c80e7038200fc022809f020219cc0dd8009060a11a4078884703da067a004c06b01ce070401f8045013e040433981eb001220040cf400585f60012050c0a10009031606280048137026c00241098212001210bc39d0009039e073800480db01b4002407180e200120e4c1c9000905d610b800480e701cc0024017802e05d2108c36d000908361c1800483eb0c7c00240d381a600120e0c1c1000907c61b7800483d70c5c002413f827e00120f2c7bb00090026004800483c72cf400241e18b7e00120efc23f000907661088004808b011400241d388b200120e8c4c10009073e0f88004839b0e6c00241c588d600120e1c399000906ee1168004807f00fc0024085810a00120dcc35d000903460688004836f0d2400241b593e600120d8c347000906a61a1800483472964002402d805a00120cfc8030009066e183800483330c0c0024195909a00120c9c0170d91062e0d4800482f7214c002416b8f5200120b2c8970009058614c800482bf0a54002414b8a36) (ReplayFast.packedGroup 6 0xc0f9800f00260ad403f87dd004a03dc00c4003801e000c002800700021684009861b003e17843b2400787420024003876b08ba014a002c0010026000c00d85a1000a1d94397810516050016001801b0002186c4d9849d093616845cc801d0002168414780a50c3605d400980150ae215d42be82510e4a0dc4043890d01460cc41e580168007003c00880050006002c3b6400381f6004c00f876b005209f400182d6803f000405682d8800b004400f80010b42186c573863502e6000457382c30eda168400a85710009007e000800f002216842e3801f0c3618d424780210026113c1fb80190142135413e83e4803f004c1478019003b0004147861b005207bc161806500090066035844f07ee028401c8019033204645bf40118002003c1d0864f013e02cc00d801d0eda00a4016817505661f442f4801105cd00761d0864f08ae186c08f80b10fdd006e1d0800f00120382008c04300d6085a004c64f005a1a44004400f8002006c2e3800f002600740268011003e003400083c7004500360a08239015e1dac02e8225005e0e24006401f8002004c3b2802703ba2c7c3f585a302de1b4c19680a9184607f40aa80cd0ae206ac30580e4803b006c00780130f16007415a802b078e007c000872f004729f40ee8b1f0fd63024011401f80261e2c00e802b028200041e380130f16045c00f876d023a07ec13b82d70bae0544102402b80261cdc00f8764803b0a3c0ba801d005600c4128800500fa06fa018c15f014a1cf4435810e80570f1c147817503e6171c009802b037e02a403e82510ae2048c2ec821b00620f8c38c80c1030605c440a402b878e07cc0028571125201042e885990062123c0fc802b0e32181c054815480630f1c53780350991001611c828f02ea0944040807d0106001417a80cd01bd00760a0828f00260074091815f04761f1200ec23902ea094404080830dd5006e00d800f0002046c009826f07421edc58f802703ba1fac130816f01560b2436986b711f20f2436f83310095006e007801b07421e9c00f8742803704ec15a802d0013006c004400f815e003a004c0130012092a00cc06b006d002614d8008801f0004007811b003a004c01887b10f2e1dac3f581dd004e006431982c7058a169c240848901562bec32f40318002004c432861b0062171c2d08ae713660634161879100020f1c0ed87648063017402c80d300020894084802f0fd60b0c17f81ec805f270406281910de1003e00e82b5001e02cc0de400f83d6027c007401d803a0004009861b051e00242e381ef031a2542004c175049600b4004401d803a00bc2e3818d00ba0acc4a582e3051205e40ae402f803a092c14d802d0566209416182ad03aa05d4109401d803a171c0c6800115ce0b0c07e401d849600b400dc0010536004c04f81a902ea0944086824900fa05640378214802b010405a40138026005400d8001019200740d780258002056c0d0401b80e60324010401580260054057801d00361f6400081f3056a056c12f401580260052010c0af0ed500760938056802b02bc00d80150ed5006e035808908b601b4211819d084100560008015074200cc30d85a115ce18d40b9801b0ae2172200dc17500f20364044801a802b038404f80da80270054057800100e603243b580130fb21fac58f802702b609840b7801d0da602a461180cd02aa15c430582a501361c3a009c09f024e004c0f0803a802b02bc00a87970e7a007c3b5801b8042006c2fe86030c1600bc012402182ea01e40918020805f053c01e82bc803f0004184801f03ba009c3f58b1f16b607fc0b781cb04a6196c02881850d6208043b185a70591006e0008079051e05d400d8351019a00740978582803705d403c81b1029603940468062802b0054044806b00360704042823b0369006e044802f0122006a017c001005e037407c80f105520bac37881b3035a2a6c3f58991004e09840e5402f8112006a012c60b017e275a00dc06b0852181403584290f3218241fc8243041a031409189d6802b01e4044806b02ea06540fa81b101b2180c305823b13ad004e09281c901b1003e1af814705be165c03e82cb034d002604f805e8003000400a8156800302bc000400388ae12ac08980c709ad000600a8031002600243b587b10c3600fc3ec8065008e000400d811b16ee0094163800f0d0200bc00181ad01d60aa2012c01b02362ddc15682af03ae042c017800e8037186c02781b304060aa4024802506a60efc2e685cf01ea18d4449866109361b6c246400182362ddc30d80090f2e01143e88457060a0184000801b058e003c0178003020d00be00487970cb6030c02d400f8cde1a4c1b5818900aa0f2c13d800f016e15f403b401b823605dc49382af055217fc03380ff035603cc09b802f01bd00061828b770036000402781b304060aa4024802500ce249c163866112220ebc0c9834d0dda17e42e6863508e6127a033c3ff003a0be2030c61b06ea15d42ce8131001e14d4163813480b70074104870e808f1dac3cb82b50e7a0c2400f804704ad00fe01f864f0166027c17289370bd100c600a803108c202bc00480650172093c030805a80cb048c0af806384761e32030c1ab03820aa406e813280b701840e940578c9e0f6c059809f0be1014e32781028063004c15a800906be00c412a873d0fa2)) (q (ReplayFast.packedGroup 1 0x32002c00f041e000e0028003001e00040ad800701f60682003c08f00010016000800302b60014216800303e6003c00080e101d10016000800302b6) (ReplayFast.packedGroup 0 0x1e00140018141009a00040b382e505ae05a40b68599004e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2425204 : (runProg 6 (evenMask 217) (s2425204,get4 s2425204 0) p2425204).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h3 h22 h26 h27 h28 h30 h44 h52 h58 h60 h62 h64 h80 h90 h93 h96 h110 h125 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have u124 := (R u60 Z3052 60)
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
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2425204 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z995 u28 28) u52 52) u148 148),(R u121 Z2109 121),(R u121 Z2934 121)⟩,⟨Z289,(R (R Z1208 u22 22) u32 32),(R u62 Z2332 62),Z3415⟩,⟨(R u27 Z496 27),Z1724,Z2560,Z3823⟩,⟨(R Z754 u80 80),(R u101 Z1895 101),(R Z2776 u22 22),(R Z4010 u22 22)⟩⟩,⟨⟨(R u1 Z39 1),(R u93 Z1051 93),(R Z2164 u110 110),(R u57 Z3116 57)⟩,⟨(R u71 Z330 71),Z1231,Z2408,Z3506⟩,⟨Z551,Z1756,Z2594,Z3924⟩,⟨(R u65 Z851 65),(R u101 Z1935 101),Z2811,Z4091⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1115,Z2216,(R Z3259 u125 125)⟩,⟨(R Z386 u80 80),(R (R (R u93 Z1498 93) u94 94) u125 125),Z2437,Z3641⟩,⟨(R (R (R Z620 u5 5) u14 14) u29 29),Z1818,Z2676,Z3954⟩,⟨Z897,Z2025,Z2855,Z4119⟩⟩,⟨⟨Z182,(R u7 Z1149 7),Z2267,Z3325⟩,⟨Z444,(R u96 (R Z1654 u94 94) 96),(R u57 Z2493 57),Z3746⟩,⟨(R (R Z703 u94 94) u110 110),Z1865,(R u37 Z2712 37),(R Z3980 u22 22)⟩,⟨(R u27 Z932 27),Z2057,Z2898,Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1005,Z2126,(R u121 Z2942 121)⟩,⟨(R Z295 u69 69),(R u96 Z1213 96),(R u62 Z2343 62),Z3430⟩,⟨(R u27 Z509 27),Z1729,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3866⟩,⟨(R (R Z781 u14 14) u32 32),(R u101 Z1901 101),Z2791,(R Z4016 u22 22)⟩⟩,⟨⟨(R Z61 u130 130),(R u93 Z1058 93),(R Z2168 u110 110),(R u62 (R u30 Z3168 30) 62)⟩,⟨Z334,(R (R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58) u154 154),Z2414,Z3545⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1760,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3932⟩,⟨Z859,Z1958,Z2821,Z4096⟩⟩,⟨⟨Z153,(R Z1124 u94 94),Z2220,Z3298⟩,⟨(R u1 Z402 1),(R (R Z1577 u29 29) u32 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3661⟩,⟨Z629,Z1831,Z2683,(R Z3966 u14 14)⟩,⟨Z909,Z2029,Z2862,Z4124⟩⟩,⟨⟨Z186,(R u71 Z1165 71),(R Z2274 u124 124),Z3352⟩,⟨(R u26 Z460 26),(R u96 (R (R Z1658 u80 80) u94 94) 96),(R u57 Z2506 57),Z3755⟩,⟨(R u7 Z713 7),Z1870,(R u101 Z2732 101),Z3989⟩,⟨Z947,(R u57 Z2067 57),Z2907,Z947⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1017,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2980 121)⟩,⟨(R u7 Z316 7),Z1221,Z2383,Z3470⟩,⟨Z523,Z1737,Z2583,Z3900⟩,⟨(R u1 Z821 1),(R u37 Z1907 37),(R Z2800 u126 126),Z4082⟩⟩,⟨⟨(R u65 Z66 65),(R Z1072 u69 69),Z2183,Z3226⟩,⟨(R u7 Z342 7),(R (R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59) u155 155),Z2421,Z3608⟩,⟨Z588,Z1773,Z2626,(R Z3941 u22 22)⟩,⟨(R u26 Z873 26),(R u37 (R u7 Z1974 7) 37),Z2832,Z4105⟩⟩,⟨⟨Z158,(R Z1128 u94 94),Z2251,(R (R Z3311 u124 124) u126 126)⟩,⟨(R u65 Z421 65),(R u96 Z1588 96),Z2469,Z3668⟩,⟨(R u93 Z637 93),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2692,(R Z3970 u14 14)⟩,⟨(R Z915 u90 90),Z2034,(R (R (R Z2880 u52 52) u64 64) u184 184),Z4132⟩⟩,⟨⟨Z190,(R u71 Z1174 71),(R u37 Z2281 37),Z3382⟩,⟨Z473,(R u37 (R u1 Z1677 1) 37),(R u121 Z2523 121),Z3769⟩,⟨(R u7 Z723 7),(R u37 Z1879 37),Z2753,Z3995⟩,⟨(R Z969 u91 91),(R u57 Z2080 57),Z2911,(R Z969 u91 91)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1021,Z2152,(R (R Z3050 u91 91) u124 124)⟩,⟨(R u71 Z321 71),(R u96 Z1225 96),Z2392,Z3496⟩,⟨(R Z545 u91 91),Z1752,Z2590,Z3916⟩,⟨(R u65 Z843 65),(R u37 Z1913 37),Z2806,Z4086⟩⟩,⟨⟨(R u65 Z70 65),Z1108,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u71 Z361 71),(R u93 Z1490 93),Z2432,Z3613⟩,⟨(R Z595 u80 80),Z1799,Z2644,Z3949⟩,⟨(R u26 Z884 26),(R u101 (R u71 Z2000 71) 101),Z2839,Z4114⟩⟩,⟨⟨(R Z162 u3 3),(R u7 Z1139 7),Z2258,Z3321⟩,⟨(R u65 Z431 65),(R u96 Z1639 96),(R (R Z2485 u80 80) u110 110),Z3701⟩,⟨Z683,Z1852,Z2700,(R Z3974 u14 14)⟩,⟨(R u27 Z922 27),Z2053,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4136⟩⟩,⟨⟨Z284,Z1189,(R u101 Z2317 101),Z3388⟩,⟨Z484,(R u101 (R u65 Z1703 65) 101),Z2541,Z3813⟩,⟨(R u71 Z745 71),(R u101 Z1889 101),(R u62 Z2764 62),(R Z4006 u22 22)⟩,⟨Z982,(R u121 Z2096 121),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u185 185),Z982⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z996 u28 28) u52 52) u148 148),Z2117,(R u121 Z2936 121)⟩,⟨Z290,Z1209,(R u62 Z2335 62),Z3424⟩,⟨(R u27 Z499 27),Z1726,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3824⟩,⟨Z765,(R u101 Z1896 101),Z2780,(R Z4011 u22 22)⟩⟩,⟨⟨(R u1 Z43 1),Z1053,(R Z2165 u110 110),(R u57 Z3117 57)⟩,⟨(R u71 Z331 71),(R u121 (R u93 Z1279 93) 121),Z2409,Z3519⟩,⟨Z557,Z1757,Z2606,Z3926⟩,⟨(R u65 Z853 65),(R u101 Z1937 101),Z2813,Z4092⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1118,Z2217,(R Z3260 u125 125)⟩,⟨Z387,Z1553,Z2439,Z3644⟩,⟨(R (R (R Z623 u5 5) u14 14) u29 29),Z1819,Z2677,Z3956⟩,⟨Z902,Z2026,Z2856,Z4120⟩⟩,⟨⟨Z183,(R Z1151 u151 151),(R Z2270 u124 124),Z3327⟩,⟨(R u26 Z450 26),(R u96 (R (R Z1655 u80 80) u94 94) 96),(R u57 Z2497 57),Z3752⟩,⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z1867,(R u37 Z2714 37),Z3986⟩,⟨(R u27 Z935 27),Z2058,Z2899,Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1011,Z2135,(R u121 Z2943 121)⟩,⟨(R Z296 u69 69),Z1215,(R u62 Z2346 62),Z3443⟩,⟨(R u27 Z512 27),Z1732,Z2573,Z3868⟩,⟨(R (R Z782 u14 14) u32 32),(R u101 (R Z1904 u69 69) 101),Z2792,Z4079⟩⟩,⟨⟨(R u65 Z63 65),(R u93 Z1060 93),(R Z2169 u110 110),(R u62 (R u30 Z3178 30) 62)⟩,⟨(R u7 Z339 7),(R u27 Z1358 27),Z2415,Z3548⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1761,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3938⟩,⟨Z864,(R u37 (R u7 Z1962 7) 37),Z2824,Z4102⟩⟩,⟨⟨Z155,Z1125,Z2221,(R u96 Z3299 96)⟩,⟨(R (R Z410 u25 25) u137 137),(R u96 (R u93 Z1581 93) 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3663⟩,⟨(R u93 Z631 93),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2685,(R Z3967 u14 14)⟩,⟨(R Z911 u90 90),Z2030,Z2863,Z4125⟩⟩,⟨⟨Z187,(R u71 Z1167 71),(R Z2275 u124 124),Z3353⟩,⟨(R Z462 u14 14),Z1659,Z2511,Z3756⟩,⟨(R u7 Z714 7),(R u37 Z1873 37),(R u101 Z2736 101),Z3990⟩,⟨Z950,(R u57 Z2070 57),Z2908,Z950⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1018,(R (R Z2142 u58 58) u170 170),(R u121 Z3036 121)⟩,⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u96 Z1222 96),Z2385,Z3471⟩,⟨Z526,Z1749,Z2586,(R Z3902 u22 22)⟩,⟨(R u1 Z827 1),(R u37 Z1908 37),(R Z2801 u126 126),Z4083⟩⟩,⟨⟨(R u65 Z67 65),Z1103,Z2185,Z3231⟩,⟨(R u7 Z343 7),(R u96 Z1437 96),Z2424,Z3609⟩,⟨Z592,(R Z1787 u3 3),Z2641,Z3946⟩,⟨(R u26 Z878 26),(R u101 (R u71 Z1988 71) 101),Z2833,Z4106⟩⟩,⟨⟨Z159,Z1129,Z2253,Z3317⟩,⟨(R u65 Z424 65),(R u96 Z1589 96),(R Z2482 u110 110),Z3670⟩,⟨(R u93 Z641 93),(R (R (R Z1844 u44 44) u52 52) u164 164),(R Z2694 u124 124),(R Z3971 u14 14)⟩,⟨(R Z916 u90 90),Z2049,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4133⟩⟩,⟨⟨Z192,(R u71 Z1175 71),(R u37 Z2287 37),Z3384⟩,⟨Z477,(R u37 (R u1 Z1678 1) 37),(R u121 Z2525 121),Z3773⟩,⟨(R u7 Z725 7),(R u37 Z1880 37),Z2754,(R Z4003 u22 22)⟩,⟨Z970,(R u57 Z2083 57),(R u57 Z2923 57),Z970⟩⟩⟩,⟨⟨⟨Z35,Z1022,Z2157,(R u62 (R u57 Z3106 57) 62)⟩,⟨(R u71 Z322 71),(R u96 Z1226 96),Z2394,Z3500⟩,⟨Z546,Z1753,Z2591,Z3919⟩,⟨(R u65 Z845 65),(R Z1931 u166 166),Z2807,Z4087⟩⟩,⟨⟨(R u65 Z71 65),Z1109,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u71 Z364 71),(R (R (R u93 Z1495 93) u94 94) u125 125),Z2433,Z3632⟩,⟨(R Z597 u80 80),Z1813,Z2645,Z3950⟩,⟨(R Z887 u22 22),Z2011,Z2841,Z4115⟩⟩,⟨⟨(R Z163 u3 3),(R u7 Z1143 7),Z2260,Z3322⟩,⟨Z436,(R u96 Z1641 96),(R (R Z2487 u80 80) u110 110),Z3703⟩,⟨(R (R Z699 u80 80) u94 94),Z1857,(R u37 Z2703 37),(R Z3975 u14 14)⟩,⟨Z924,Z2054,Z2893,Z4141⟩⟩,⟨⟨Z285,Z1201,(R u101 Z2320 101),Z3390⟩,⟨(R Z487 u90 90),(R u101 (R u65 Z1704 65) 101),Z2547,Z3816⟩,⟨(R u71 Z746 71),(R u101 Z1890 101),Z2765,(R Z4007 u22 22)⟩,⟨(R (R Z991 u28 28) u148 148),(R u121 Z2100 121),(R u121 Z2930 121),(R (R Z991 u28 28) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z1001,Z2122,(R u121 Z2937 121)⟩,⟨Z291,(R u96 Z1210 96),Z2340,Z3425⟩,⟨(R u27 Z503 27),Z1727,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3825⟩,⟨Z776,(R u101 Z1898 101),Z2783,(R Z4012 u22 22)⟩⟩,⟨⟨(R u1 Z44 1),(R u93 Z1054 93),(R Z2166 u110 110),(R u62 Z3166 62)⟩,⟨(R u71 Z332 71),(R u121 (R u93 Z1280 93) 121),Z2411,Z3524⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1758,Z2607,Z3928⟩,⟨(R u65 Z854 65),(R u101 Z1938 101),Z2815,Z4094⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1121,Z2218,(R Z3261 u125 125)⟩,⟨(R u1 Z389 1),(R u27 Z1571 27),Z2444,Z3645⟩,⟨Z626,Z1822,Z2679,(R Z3960 u14 14)⟩,⟨Z903,Z2027,Z2858,Z4121⟩⟩,⟨⟨Z184,(R u71 Z1158 71),(R Z2272 u124 124),Z3328⟩,⟨(R u26 Z454 26),(R u96 (R (R Z1656 u80 80) u94 94) 96),(R u57 Z2499 57),Z3753⟩,⟨Z705,Z1868,(R u37 Z2716 37),Z3987⟩,⟨(R Z940 u3 3),Z2060,Z2904,(R Z940 u3 3)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1015,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2944 121)⟩,⟨(R u7 Z306 7),(R u96 Z1217 96),(R Z2351 u14 14),Z3445⟩,⟨(R Z515 u3 3),Z1734,Z2578,Z3896⟩,⟨Z811,Z1905,Z2795,Z4080⟩⟩,⟨⟨(R u65 Z64 65),(R u93 Z1064 93),Z2170,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R u7 Z340 7),(R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59) u155 155),Z2418,Z3550⟩,⟨Z575,Z1763,(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z3939 u14 14)⟩,⟨(R u26 Z866 26),(R u37 (R u7 Z1971 7) 37),Z2829,Z4103⟩⟩,⟨⟨Z156,(R Z1126 u94 94),Z2222,(R u96 Z3300 96)⟩,⟨(R u65 Z415 65),(R u96 (R u93 Z1582 93) 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3665⟩,⟨Z632,(R (R Z1841 u52 52) u164 164),Z2686,(R Z3968 u14 14)⟩,⟨(R Z912 u90 90),Z2031,Z2869,Z4130⟩⟩,⟨⟨Z188,(R u71 Z1169 71),Z2276,Z3359⟩,⟨Z467,(R u37 (R u1 Z1666 1) 37),(R u121 Z2516 121),Z3757⟩,⟨(R u7 Z716 7),(R u37 Z1875 37),(R u101 Z2742 101),Z3991⟩,⟨(R Z964 u91 91),(R u57 Z2074 57),Z2909,(R Z964 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1019,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3037 121)⟩,⟨(R u71 Z319 71),(R u96 Z1223 96),Z2388,Z3472⟩,⟨(R Z540 u91 91),Z1750,Z2588,Z3913⟩,⟨(R (R Z833 u25 25) u145 145),(R u37 Z1910 37),(R Z2803 u126 126),Z4084⟩⟩,⟨⟨(R u65 Z68 65),Z1105,Z2188,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u7 Z344 7),(R (R (R Z1444 u90 90) u91 91) u124 124),Z2427,Z3610⟩,⟨(R Z593 u80 80),(R Z1788 u3 3),Z2642,Z3947⟩,⟨(R u26 Z879 26),(R u101 (R u71 Z1997 71) 101),Z2836,Z4108⟩⟩,⟨⟨Z160,(R u7 Z1135 7),Z2254,Z3319⟩,⟨(R u65 Z427 65),(R u93 Z1595 93),(R (R Z2483 u80 80) u110 110),Z3689⟩,⟨(R u93 Z644 93),Z1846,(R Z2698 u124 124),(R Z3972 u14 14)⟩,⟨Z917,Z2051,(R (R Z2883 u64 64) u184 184),Z4134⟩⟩,⟨⟨Z247,Z1177,(R Z2299 u173 173),Z3385⟩,⟨Z479,(R u101 (R u65 Z1692 65) 101),(R u121 Z2529 121),Z3774⟩,⟨(R Z728 u143 143),(R u37 Z1885 37),(R u62 Z2755 62),(R Z4004 u22 22)⟩,⟨Z971,Z2086,(R u57 Z2924 57),Z971⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1036,Z2158,(R u62 (R u57 Z3110 57) 62)⟩,⟨(R u71 Z327 71),Z1227,Z2401,Z3501⟩,⟨Z547,Z1754,Z2592,Z3920⟩,⟨(R u65 Z847 65),(R u101 Z1932 101),Z2808,Z4088⟩⟩,⟨⟨Z87,Z1112,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3245⟩,⟨(R u71 Z367 71),(R (R (R u93 Z1496 93) u94 94) u125 125),Z2434,Z3633⟩,⟨(R Z598 u80 80),Z1814,Z2646,Z3951⟩,⟨Z891,Z2022,Z2843,Z4116⟩⟩,⟨⟨(R Z164 u3 3),(R u7 Z1146 7),Z2262,Z3323⟩,⟨Z440,(R u96 Z1650 96),Z2488,Z3706⟩,⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z1858,(R u37 Z2706 37),(R Z3976 u14 14)⟩,⟨(R u27 Z926 27),Z2055,Z2895,Z4143⟩⟩,⟨⟨Z287,(R (R Z1203 u22 22) u32 32),(R (R Z2325 u110 110) u125 125),Z3412⟩,⟨(R Z490 u90 90),Z1712,Z2548,Z3820⟩,⟨(R u71 Z749 71),(R u101 Z1891 101),(R u62 Z2767 62),(R Z4008 u22 22)⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),(R u121 Z2102 121),(R u121 Z2932 121),(R (R (R Z992 u28 28) u52 52) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1004,Z2124,(R u121 Z2938 121)⟩,⟨Z293,Z1212,(R u62 Z2341 62),Z3427⟩,⟨(R u27 Z505 27),Z1728,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3854⟩,⟨(R (R Z779 u14 14) u32 32),(R u101 Z1899 101),Z2786,(R Z4013 u22 22)⟩⟩,⟨⟨(R u1 Z45 1),Z1056,Z2167,(R u62 (R u30 Z3167 30) 62)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u30 (R u26 Z1305 26) 30),Z2412,Z3525⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1759,Z2613,Z3930⟩,⟨(R u65 Z856 65),(R u101 Z1941 101),Z2817,Z4095⟩⟩,⟨⟨Z141,(R Z1123 u94 94),Z2219,(R Z3263 u125 125)⟩,⟨(R u1 Z396 1),(R u27 Z1572 27),Z2450,Z3651⟩,⟨(R u93 Z628 93),Z1825,Z2680,(R (R Z3961 u14 14) u22 22)⟩,⟨Z906,Z2028,Z2859,Z4123⟩⟩,⟨⟨Z185,(R u71 Z1161 71),(R Z2273 u124 124),Z3351⟩,⟨(R u26 Z456 26),(R u96 (R Z1657 u80 80) 96),(R u57 Z2503 57),Z3754⟩,⟨(R u7 Z710 7),Z1869,(R u101 Z2729 101),Z3988⟩,⟨Z944,Z2064,Z2906,Z944⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1016,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R u121 Z2945 121) u125 125)⟩,⟨(R u7 Z315 7),(R u96 Z1219 96),Z2382,Z3469⟩,⟨Z520,Z1735,Z2579,(R Z3898 u14 14)⟩,⟨(R u1 Z814 1),(R u37 Z1906 37),Z2798,Z4081⟩⟩,⟨⟨(R u65 Z65 65),(R u93 Z1067 93),Z2181,Z3211⟩,⟨(R u7 Z341 7),(R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59) u155 155),Z2420,Z3551⟩,⟨Z586,Z1765,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3940⟩,⟨Z868,(R u37 (R u7 Z1973 7) 37),Z2830,Z4104⟩⟩,⟨⟨Z157,(R Z1127 u94 94),Z2250,(R u96 Z3310 96)⟩,⟨(R u65 Z418 65),(R u96 (R u93 Z1583 93) 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3666⟩,⟨(R u93 Z635 93),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2689,(R Z3969 u14 14)⟩,⟨(R Z914 u90 90),Z2033,Z2875,Z4131⟩⟩,⟨⟨Z189,(R u71 Z1171 71),(R u37 Z2278 37),Z3375⟩,⟨Z470,(R u37 (R u1 Z1672 1) 37),(R u121 Z2519 121),Z3767⟩,⟨(R u7 Z722 7),(R u37 Z1876 37),(R Z2748 u125 125),Z3993⟩,⟨(R Z967 u91 91),(R u57 Z2076 57),Z2910,(R Z967 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1020,Z2145,(R u121 Z3039 121)⟩,⟨(R u71 Z320 71),Z1224,Z2389,Z3488⟩,⟨(R Z543 u91 91),Z1751,Z2589,Z3914⟩,⟨(R u65 Z840 65),(R u37 Z1911 37),(R Z2805 u126 126),Z4085⟩⟩,⟨⟨(R u65 Z69 65),Z1106,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z360 u136 136),(R u93 Z1487 93),Z2430,Z3611⟩,⟨(R Z594 u80 80),(R Z1791 u3 3),Z2643,Z3948⟩,⟨Z880,(R u101 (R u71 Z1999 71) 101),Z2837,Z4110⟩⟩,⟨⟨Z161,(R u7 Z1137 7),Z2256,Z3320⟩,⟨(R u65 Z430 65),(R u96 Z1637 96),(R (R Z2484 u80 80) u110 110),Z3696⟩,⟨(R Z647 u69 69),Z1848,(R Z2699 u124 124),(R Z3973 u14 14)⟩,⟨(R u27 Z919 27),Z2052,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4135⟩⟩,⟨⟨(R (R (R Z272 u5 5) u14 14) u22 22),Z1182,(R u101 Z2313 101),Z3386⟩,⟨Z481,(R u101 (R u65 Z1698 65) 101),(R u121 Z2532 121),Z3811⟩,⟨(R u71 Z742 71),(R u37 (R Z1888 u5 5) 37),(R u62 Z2758 62),(R Z4005 u22 22)⟩,⟨Z973,(R u121 Z2093 121),(R u57 Z2926 57),Z973⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z1047 u5 5) u22 22) u29 29),Z2159,(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u71 Z328 71),(R u96 Z1228 96),Z2404,Z3505⟩,⟨Z548,Z1755,Z2593,Z3922⟩,⟨(R u65 Z849 65),(R u101 Z1934 101),Z2810,Z4090⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1114,Z2202,(R Z3258 u125 125)⟩,⟨(R u71 Z370 71),(R (R (R u93 Z1497 93) u94 94) u125 125),Z2435,Z3635⟩,⟨Z599,Z1817,Z2674,Z3952⟩,⟨Z894,Z2023,Z2850,Z4117⟩⟩,⟨⟨Z179,(R u7 Z1148 7),Z2264,Z3324⟩,⟨(R u26 Z443 26),(R u96 (R (R Z1653 u80 80) u94 94) 96),(R u57 Z2490 57),Z3743⟩,⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z1864,(R u37 Z2710 37),(R Z3979 u14 14)⟩,⟨(R u27 Z928 27),Z2056,Z2896,Z4154⟩⟩,⟨⟨Z288,(R (R Z1206 u22 22) u32 32),Z2330,Z3413⟩,⟨Z493,Z1723,Z2551,Z3821⟩,⟨(R u71 Z751 71),(R u101 Z1892 101),(R u62 Z2770 62),(R Z4009 u22 22)⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),(R u121 Z2106 121),(R u121 Z2933 121),(R (R (R Z994 u28 28) u52 52) u148 148)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2425204 ok2425204)
