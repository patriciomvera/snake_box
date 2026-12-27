import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2440994 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 13087473688) (lf 155653) (lf 155653)) (lf 11476983971) (lf 1468229558850879559) (lf 1044961022799544484)) (node (node (lf 95118293082253) (lf 12482895930) (lf 95118293082253) (lf 95118293082253)) (lf 8560118009301034107016) (lf 1695943) (lf 1144045712696787118)) (node (lf 10182981044251920580612) (lf 3288719405) (lf 123709622509781) (lf 9445881521099197104318)) (node (lf 121506840682651) (lf 68723570860077) (lf 1826911) (lf 3326271))) (node (node (node (lf 2483101701) (lf 109961632350236) (lf 2483101701) (lf 2483101701)) (lf 99517145063587) (lf 128107668906183) (lf 8781695141208057757862)) (node (node (lf 1695889) (lf 15436636262) (lf 1695889) (lf 1695889)) (lf 837765199746654370) (lf 941365585509941392) (lf 2023635)) (node (lf 711652314142883974) (lf 417811) (lf 6376104027) (lf 3293443)) (node (lf 6375596055) (lf 140200551866543) (lf 53332690051153) (lf 3342667))) (node (node (node (lf 1630343) (lf 116559507521576) (lf 1630343) (lf 1630343)) (lf 8412490009117514285188) (lf 1679555) (lf 7181459499)) (node (node (lf 9731940489) (lf 15436734566) (lf 9731940489) (lf 9731940489)) (lf 97318390243469) (lf 1744981) (lf 8255266875)) (node (lf 972878684850667656) (lf 4228276247) (lf 51133398294557) (lf 3227925)) (node (lf 53328528793625) (lf 140749837828256) (lf 9445746397716005191840) (lf 3228003))) (node (node (node (lf 110511187370117) (lf 126455380754476) (lf 110511187370117) (lf 110511187370117)) (lf 1035923583015338118) (lf 14027432133) (lf 139104127393965)) (node (node (lf 5570224147) (lf 126458870415456) (lf 5570224147) (lf 5570224147)) (lf 4228243495) (lf 1761367) (lf 68727664771132)) (node (lf 120409073901723) (lf 33539064487979) (lf 139103053766869) (lf 3309861)) (node (lf 15100813469) (lf 11953940565911115702276) (lf 15504007331) (lf 1597575)))) (node (node (node (node (lf 1204357) (lf 116558433779736) (lf 1204357) (lf 1204357)) (lf 15235113123) (lf 8486430125394151096454) (lf 61029808365639)) (node (node (lf 112710479093893) (lf 123157785346106) (lf 112710479093893) (lf 112710479093893)) (lf 58827831861283) (lf 53331750395977) (lf 7382630448)) (node (lf 17044108140563) (lf 3288702993) (lf 123709622509721) (lf 17249067261)) (node (lf 990879889489084556) (lf 1423205656064114732) (lf 12913153249393756454942) (lf 3227973))) (node (node (node (lf 4630683653) (lf 117658213859356) (lf 4630683653) (lf 4630683653)) (lf 125906229436579) (lf 128107668906181) (lf 128108608659657)) (node (node (lf 1695903) (lf 117661166649416) (lf 1695903) (lf 1695903)) (lf 1417261) (lf 6107603027) (lf 2056371)) (node (lf 18143619768341) (lf 12148170915) (lf 14832853203) (lf 3211529)) (node (lf 12819112095) (lf 12819308705) (lf 436900847076114464) (lf 3260753))) (node (node (node (lf 40133852209157) (lf 126455112319016) (lf 40133852209157) (lf 40133852209157)) (lf 3154452519) (lf 1925327) (lf 16846266603)) (node (node (lf 10805715081) (lf 2080975) (lf 10805715081) (lf 10805715081)) (lf 1062946280693907620) (lf 51132995510293) (lf 16980599003)) (node (lf 32437673631771) (lf 4161159190) (lf 53332555767837) (lf 3277079)) (node (lf 53328528744465) (lf 1859779) (lf 1859683) (lf 3285391))) (node (node (node (lf 110512261177481) (lf 1597620) (lf 110512261177481) (lf 110512261177481)) (lf 26940786663433) (lf 14832738501) (lf 1135037413930401964)) (node (node (lf 14161207443) (lf 138553766936676) (lf 14161207443) (lf 14161207443)) (lf 11879702695) (lf 51682885648406) (lf 1153060609606910172)) (node (lf 1286173) (lf 4501284810151336165402) (lf 139103322218709) (lf 3244331)) (node (lf 15100813457) (lf 125908377215173) (lf 6778798148) (lf 14228185172)))) (node (node (node (node (lf 1335431) (lf 126454038577176) (lf 1335431) (lf 1335431)) (lf 55528088969251) (lf 40136939708425) (lf 60480052543526)) (node (node (lf 253969) (lf 17047175226) (lf 253969) (lf 253969)) (lf 102816082665643) (lf 6510223433) (lf 1007699)) (node (lf 47830836387863) (lf 11879702697) (lf 119311307448473) (lf 3162371)) (node (lf 2214846491) (lf 4228341807) (lf 140202833862871) (lf 3227975))) (node (node (node (lf 13221568645) (lf 138548935098396) (lf 13221568645) (lf 13221568645)) (lf 99517145063557) (lf 8560226109437932765320) (lf 128108541542600)) (node (node (lf 1140957193) (lf 138551887888456) (lf 1140957193) (lf 1140957193)) (lf 270242368941539340) (lf 12470404365078758055954) (lf 1126035161941164210)) (node (lf 17593863946260) (lf 837768498751226002) (lf 14698569883) (lf 3244301)) (node (lf 14966579355) (lf 12416589985) (lf 123710025212121) (lf 3342675))) (node (node (node (lf 40134926016521) (lf 102266124582956) (lf 40134926016521) (lf 40134926016521)) (lf 6912532515) (lf 1053962173398220994) (lf 15772442795)) (node (node (lf 14027071633) (lf 138552693194836) (lf 14027071633) (lf 14027071633)) (lf 1433647) (lf 414377900465750036) (lf 17114816699)) (node (lf 10404368998033204142098) (lf 12416622761) (lf 68725718556749) (lf 3326235)) (node (lf 10805829789) (lf 55531042054213) (lf 7181492323) (lf 3187075))) (node (node (node (lf 1155085) (lf 14362771542) (lf 1155085) (lf 1155085)) (lf 26391030841352) (lf 14832738445) (lf 7449960495)) (node (node (lf 15944596496403) (lf 17047715964) (lf 15944596496403) (lf 15944596496403)) (lf 12819226795) (lf 122610110881943) (lf 140754468831452)) (node (lf 51129505521685) (lf 102816351084699) (lf 139103322218653) (lf 3195197)) (node (lf 3422855203) (lf 117111747289221) (lf 130307497681093) (lf 15436144742)))) (node (node (node (node (lf 873787397950718084) (lf 94568469331996) (lf 873787397950718084) (lf 873787397950718084)) (lf 55528088969221) (lf 43985364631560) (lf 128108608413863)) (node (node (lf 1216014783430770704) (lf 14228676692) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 129205167038635) (lf 101553310987325458780586000) (lf 679987)) (node (lf 10256777031044749778962) (lf 797232803100295312) (lf 977398781112287384) (lf 3227907)) (node (lf 2080595991) (lf 12819325087) (lf 140202699579551) (lf 3195211))) (node (node (node (lf 882795696314450053) (lf 102265856147496) (lf 882795696314450053) (lf 882795696314450053)) (lf 125906229502117) (lf 876621) (lf 1925227)) (node (node (lf 3288604689) (lf 15033172047) (lf 3288604689) (lf 3288604689)) (lf 97318390292621) (lf 14698602707) (lf 2056315)) (node (lf 119309428007063) (lf 101167217918116) (lf 53332555817045) (lf 3244303)) (node (lf 8191210140627843104918) (lf 140750240546992) (lf 123709890961617) (lf 3244383))) (node (node (node (lf 9740205152083120300036) (lf 116559775957036) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 127004935774371) (lf 5436448781) (lf 139104127639725)) (node (node (lf 1543675923) (lf 126458199326806) (lf 1543675923) (lf 1543675923)) (lf 7449485359) (lf 120960776315090) (lf 68727731888189)) (node (lf 102814874558611) (lf 101716906541208) (lf 105180088500219139439820828) (lf 3277089)) (node (lf 88521223381137) (lf 46734412128261) (lf 15504023779) (lf 11275395112))) (node (node (node (lf 9887797112474236461060) (lf 16912908412) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 8560118009301034123428) (lf 647239) (lf 140203773485231)) (node (lf 46731190542357) (lf 16040583343) (lf 9076798002144061571222) (lf 140203773386943)) (node (lf 3394471143134332141588) (lf 1126004372998078618) (lf 139103053652125) (lf 3326269)) (node (lf 3615787041520735256611) (lf 8412670172895966150788) (lf 130307497435301) (lf 92369177608216))))) (node (node (node (node (node (lf 286739) (lf 109961363914776) (lf 286739) (lf 286739)) (lf 12013854883) (lf 1468229559387799623) (lf 1062975421309026468)) (node (node (lf 112710479126669) (lf 13893058618) (lf 112710479126669) (lf 112710479126669)) (lf 32438747504683) (lf 1827023) (lf 7449747505)) (node (lf 10182981046450943836164) (lf 3288719401) (lf 119311441764553) (lf 9445881518900173848766)) (node (lf 121506572230797) (lf 68723570860061) (lf 53332690034775) (lf 3350935))) (node (node (node (lf 4630585349) (lf 10469629980) (lf 4630585349) (lf 4630585349)) (lf 125905424130211) (lf 128106595147913) (lf 9076843046387410583718)) (node (node (lf 1302663) (lf 16913031292) (lf 1302663) (lf 1302663)) (lf 1053937981860438178) (lf 1008921229322190992) (lf 2023603)) (node (lf 963857191877664902) (lf 3959840803) (lf 6376087635) (lf 3326211)) (node (lf 6375858207) (lf 140200551866527) (lf 53332690051105) (lf 3178833))) (node (node (node (lf 1122313) (lf 117659019165736) (lf 1122313) (lf 1122313)) (lf 1368103) (lf 1794253) (lf 549499634860179498)) (node (node (lf 10805715085) (lf 16912449615) (lf 10805715085) (lf 10805715085)) (lf 130304007577765) (lf 51132995625029) (lf 8255135803)) (node (lf 7969822190145161576584) (lf 3422871575) (lf 68725718605853) (lf 3277077)) (node (lf 18143888220177) (lf 1614019) (lf 9445746397716005126304) (lf 3162479))) (node (node (node (lf 110512261111941) (lf 138550008840236) (lf 110512261111941) (lf 110512261111941)) (lf 1384489) (lf 14832771277) (lf 1135037413930598604)) (node (node (lf 3025491222364862709779) (lf 138553498501216) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 7449468967) (lf 52232641470535) (lf 8389361724)) (node (lf 120409073868947) (lf 34638576050203) (lf 121510733455517) (lf 3211559)) (node (lf 10805780625) (lf 117111747322053) (lf 15772442787) (lf 13422878792)))) (node (node (node (node (lf 1335429) (lf 117657945423896) (lf 1335429) (lf 1335429)) (lf 8338730055520019054755) (lf 8486466157489704943750) (lf 56631493189671)) (node (node (lf 112711552966797) (lf 125356808634426) (lf 112711552966797) (lf 112711552966797)) (lf 10994736874783114616866) (lf 5436448841) (lf 7382630448)) (node (lf 1677910035) (lf 3288670225) (lf 119311441666201) (lf 17249067233)) (node (lf 120956816408716) (lf 1423205656064114716) (lf 12913148743045081579550) (lf 3260741))) (node (node (node (lf 4630814725) (lf 123155772080156) (lf 4630814725) (lf 4630814725)) (lf 99517413531813) (lf 128107668971721) (lf 128108608659625)) (node (node (lf 1695919) (lf 123158724870216) (lf 1695919) (lf 1695919)) (lf 33538393350181) (lf 5704933395) (lf 1859795)) (node (lf 13745439023113) (lf 12148170899) (lf 16846135515) (lf 3227913)) (node (lf 14966595743) (lf 17248542905) (lf 53332622934048) (lf 3342673))) (node (node (node (lf 40134925950981) (lf 138549740404776) (lf 40134925950981) (lf 40134925950981)) (lf 56628003282983) (lf 1794243) (lf 15906726059)) (node (node (lf 11879456905) (lf 123159530176596) (lf 11879456905) (lf 11879456905)) (lf 1062946280693907596) (lf 50583239802948) (lf 16980598971)) (node (lf 32437539397651) (lf 3355754518) (lf 68725987057741) (lf 3326231)) (node (lf 10625473221738958618640) (lf 1613893) (lf 6913040483) (lf 3309935))) (node (node (node (lf 110512261243017) (lf 13423247432) (lf 110512261243017) (lf 110512261243017)) (lf 26940786647049) (lf 15906480325) (lf 1135037413527748780)) (node (node (lf 12013756563) (lf 17047519332) (lf 12013756563) (lf 12013756563)) (lf 12819243183) (lf 47834259308566) (lf 140754468946156)) (node (lf 51129505521691) (lf 4501275802401721630746) (lf 123709890928797) (lf 3326251)) (node (lf 1335331) (lf 117111478853765) (lf 6778798116) (lf 14362402902)))) (node (node (node (node (lf 1335443) (lf 138548666662936) (lf 1335443) (lf 1335443)) (lf 55528357404707) (lf 44535120437257) (lf 56631426072614)) (node (node (lf 385041) (lf 13423370312) (lf 385041) (lf 385041)) (lf 129204361732267) (lf 53331750363153) (lf 1007667)) (node (lf 5838675991) (lf 11879686313) (lf 123709622395033) (lf 3187075)) (node (lf 2214846487) (lf 4228341791) (lf 140202833862815) (lf 3260743))) (node (node (node (lf 11074117765) (lf 17046929436) (lf 11074117765) (lf 11074117765)) (lf 125906229469349) (lf 8560262138234951729288) (lf 128108541542568)) (node (node (lf 2214731785) (lf 17047289928) (lf 2214731785) (lf 2214731785)) (lf 270240719472721932) (lf 14430150867) (lf 17114783975)) (node (lf 13745371906056) (lf 101716973740197) (lf 16846119067) (lf 3326221)) (node (lf 12819095703) (lf 17248493745) (lf 123710025212113) (lf 3277149))) (node (node (node (lf 40134926082057) (lf 13087637548) (lf 40134926082057) (lf 40134926082057)) (lf 6912598055) (lf 1679437) (lf 9224444023324234498218)) (node (node (lf 14027202705) (lf 17047388244) (lf 14027202705) (lf 14027202705)) (lf 3288719403) (lf 50583239688212) (lf 16846250171)) (node (lf 87421711769747) (lf 12416622745) (lf 51132995575837) (lf 3178785)) (node (lf 123705863954589) (lf 46734143692805) (lf 6913024035) (lf 3219847))) (node (node (node (lf 24740957921293) (lf 15033860192) (lf 24740957921293) (lf 24740957921293)) (lf 26391030824968) (lf 15906480269) (lf 7449927727)) (node (lf 46730922074131) (lf 16040452267) (lf 135804250415255) (lf 141304358887647)) (node (lf 51129505521677) (lf 138001260044443) (lf 139103053717709) (lf 3244349)) (node (lf 6644080675) (lf 125908377182341) (lf 130307766132933) (lf 16912539772)))) (node (node (node (node (lf 1089541) (lf 12080873500) (lf 1089541) (lf 1089541)) (lf 55528357404677) (lf 43985364615176) (lf 131407143526599)) (node (node (lf 1187975) (lf 14362894422) (lf 1187975) (lf 1187975)) (lf 102816082649251) (lf 123709085556937) (lf 67076786634802)) (node (lf 87421443301523) (lf 1466419) (lf 1008925627905540248) (lf 3252619)) (node (lf 4228112411) (lf 17114325179) (lf 8265145767599913156766) (lf 3244363))) (node (node (node (lf 1122439) (lf 13087604776) (lf 1122439) (lf 1122439)) (lf 125905692565637) (lf 876635) (lf 7449960547)) (node (node (lf 5436088337) (lf 15034081376) (lf 5436088337) (lf 5436088337)) (lf 95119232770189) (lf 14430134419) (lf 8389615723)) (node (lf 828750302635278472) (lf 12148162724) (lf 68725987057755) (lf 3260687)) (node (lf 1318945) (lf 140750240546976) (lf 123709890961569) (lf 3277151))) (node (node (node (lf 92918464454789) (lf 117659287601196) (lf 92918464454789) (lf 92918464454789)) (lf 127005338443943) (lf 6241755205) (lf 139104127590605)) (node (node (lf 3422724115) (lf 138552827412566) (lf 3422724115) (lf 3422724115)) (lf 3154468903) (lf 118761551708356) (lf 8389607516)) (node (lf 120407060603027) (lf 1531963) (lf 123709890978005) (lf 3326241)) (node (lf 10805813401) (lf 55531042021381) (lf 15772459235) (lf 11543830572))) (node (node (node (lf 9887797121270329483268) (lf 2080948) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8560081976655523119240) (lf 778319) (lf 140203773452463)) (node (lf 46730922074117) (lf 8781505959783715651750) (lf 9076770979996205891734) (lf 9445881521099734106334)) (node (lf 3394471143134332141580) (lf 1126004372998013082) (lf 9298167940976811344076) (lf 3211583)) (node (lf 11208532131) (lf 1630279) (lf 1062977070778040516) (lf 94568200896536))))) (node (node (node (node (node (lf 141839281831940) (lf 10201194520) (lf 141839281831940) (lf 141839281831940)) (lf 15235080355) (lf 127008023060679) (lf 1062977070777794724)) (node (node (lf 112711552868493) (lf 116560715481146) (lf 112711552868493) (lf 112711552868493)) (lf 32438613270563) (lf 1958095) (lf 901200)) (node (lf 10182981046451145187332) (lf 26941055115281) (lf 119311441764505) (lf 9408965512754617893054)) (node (lf 87971467575436) (lf 68723570745373) (lf 53332690034719) (lf 3178821))) (node (node (node (lf 2483134469) (lf 13892812828) (lf 2483134469) (lf 2483134469)) (lf 99517413499043) (lf 119311039013061) (lf 9076870068535266164902)) (node (node (lf 1433735) (lf 2080963) (lf 1433735) (lf 1433735)) (lf 1053944578930204834) (lf 1728595) (lf 2056419)) (node (lf 963857191810515078) (lf 3959840787) (lf 4501428942933745877018) (lf 3350935)) (node (lf 10805829787) (lf 1144019321196232862) (lf 53332555735073) (lf 3211601))) (node (node (node (lf 22541129293829) (lf 123156577386536) (lf 22541129293829) (lf 22541129293829)) (lf 25841275035683) (lf 1925325) (lf 16040960235)) (node (node (lf 11879456909) (lf 16913129596) (lf 11879456909) (lf 11879456909)) (lf 130303739076749) (lf 51132995624981) (lf 17114833147)) (node (lf 972878685320454280) (lf 4228177943) (lf 53332555767885) (lf 3211543)) (node (lf 53328528777241) (lf 1630403) (lf 9445746397715736690848) (lf 3211631))) (node (node (node (lf 92919001391241) (lf 17047060524) (lf 92919001391241) (lf 92919001391241)) (lf 26940786663461) (lf 15906513101) (lf 1135037413930598572)) (node (node (lf 10403111059) (lf 17047486560) (lf 10403111059) (lf 10403111059)) (lf 7449600047) (lf 52232641372183) (lf 141304224768221)) (node (lf 981871590655615122) (lf 4501284810151336230954) (lf 139103053766813) (lf 3227943)) (node (lf 123705863905425) (lf 125907840344261) (lf 1876069) (lf 1105999)))) (node (node (node (node (lf 1597573) (lf 123155503644696) (lf 1597573) (lf 1597573)) (lf 1351717) (lf 1646665) (lf 61029808136231)) (node (node (lf 918828891648401540) (lf 126456320278586) (lf 918828891648401540) (lf 918828891648401540)) (lf 10994736881380318601250) (lf 44535388905489) (lf 655408)) (node (lf 47830433718291) (lf 11215841098488869093392) (lf 123709622493385) (lf 17249050849)) (node (lf 120957017759884) (lf 1423205656064000028) (lf 123710025195735) (lf 3342661))) (node (node (node (lf 2508919334607006007301) (lf 125354795368476) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 95119098552453) (lf 8560262142083443769540) (lf 128108608430249)) (node (node (lf 927837191354318982) (lf 125357748158536) (lf 927837191354318982) (lf 927837191354318982)) (lf 270242368941539364) (lf 6107619411) (lf 1859763)) (node (lf 18143619768329) (lf 12550824099) (lf 14832853147) (lf 3293449)) (node (lf 10671579287) (lf 17248542897) (lf 53332622835744) (lf 3227987))) (node (node (node (lf 22541666230281) (lf 17047027752) (lf 22541666230281) (lf 22541666230281)) (lf 6912548903) (lf 1925315) (lf 16040943843)) (node (node (lf 14026940553) (lf 125358553464916) (lf 14026940553) (lf 14026940553)) (lf 1062944631225090188) (lf 50583239802900) (lf 17114816747)) (node (lf 50031738724379) (lf 4161060886) (lf 53332555702301) (lf 3195163)) (node (lf 10625756950164884652048) (lf 46734412161093) (lf 7181475939) (lf 3342703))) (node (node (node (lf 7379382255801213173892) (lf 1695924) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 26391030841380) (lf 13758931085) (lf 1957999)) (node (node (lf 14161240211) (lf 138553901154406) (lf 14161240211) (lf 14161240211)) (lf 16040468655) (lf 51682885550102) (lf 140754468946140)) (node (lf 18143888187405) (lf 4501284809600976371738) (lf 139103322218701) (lf 3178801)) (node (lf 2617548835) (lf 125907571875973) (lf 55531914428452) (lf 15033491552)))) (node (node (node (node (lf 1597587) (lf 17046896664) (lf 1597587) (lf 1597587)) (lf 24741763391493) (lf 43985364631620) (lf 60480052314150)) (node (node (lf 385055) (lf 1597519) (lf 385055) (lf 385055)) (lf 102815948431523) (lf 5436416017) (lf 811091)) (node (lf 5838659603) (lf 11879686289) (lf 1008925627905638600) (lf 3195139)) (node (lf 4228128799) (lf 1432179320012783646) (lf 140202699612375) (lf 3342663))) (node (node (node (lf 13221601413) (lf 94569274638376) (lf 13221601413) (lf 13221601413)) (lf 125905424130181) (lf 8560262142083443769480) (lf 128108541313192)) (node (node (lf 3288473609) (lf 14227767375) (lf 3288473609) (lf 3288473609)) (lf 270242368941490188) (lf 14698586323) (lf 17114783959)) (node (lf 17593863946248) (lf 101167217918116) (lf 9224371956933029675162) (lf 3162383)) (node (lf 14966579351) (lf 17248493729) (lf 123710025212065) (lf 3162463))) (node (node (node (lf 9740061028098951421956) (lf 109962706092076) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 10847144907794660253730) (lf 5436448837) (lf 139104127639781)) (node (node (lf 7674638256168252833928) (lf 123159664394326) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288719399) (lf 119311307530437) (lf 16846119099)) (node (lf 102815008792731) (lf 101716973658265) (lf 68725718556701) (lf 3211553)) (node (lf 10805829785) (lf 55530236715013) (lf 7181459491) (lf 10201653272))) (node (node (node (lf 24740957888517) (lf 15302295652) (lf 24740957888517) (lf 24740957888517)) (lf 101716168319113) (lf 8707854109071898083468) (lf 13503516619794991923246)) (node (lf 46731190509587) (lf 12819226791) (lf 9076798002144061571270) (lf 140204578693311)) (node (lf 51131384602653) (lf 855786745484361882) (lf 121510330736797) (lf 3277117)) (node (lf 2886000675) (lf 7822338331541218279556) (lf 130307766132901) (lf 2080903)))) (node (node (node (node (lf 872488965) (lf 102265050841116) (lf 872488965) (lf 872488965)) (lf 10773096719422698307588) (lf 119310502125765) (lf 9076870068535266394310)) (node (node (lf 1302673) (lf 15033983072) (lf 1302673) (lf 1302673)) (lf 129205167055019) (lf 123709085524113) (lf 2056439)) (node (lf 118207768879251) (lf 483379) (lf 1008925627771322520) (lf 3260675)) (node (lf 6375596059) (lf 17114325167) (lf 9371954918371161129118) (lf 3260747))) (node (node (node (lf 1237127) (lf 109962437656616) (lf 1237127) (lf 1237127)) (lf 125906229436549) (lf 1486246157188972620) (lf 8255299691)) (node (node (lf 5436219409) (lf 15302516836) (lf 5436219409) (lf 5436219409)) (lf 130303739125925) (lf 14698569875) (lf 8389615707)) (node (lf 972865490711134344) (lf 12349513892) (lf 53332555816989) (lf 3326223)) (node (lf 18144022470681) (lf 140750240481440) (lf 9445746397716005191888) (lf 3318163))) (node (node (node (lf 110510650499205) (lf 123156845821996) (lf 110510650499205) (lf 110510650499205)) (lf 783718705347707014) (lf 5167947789) (lf 139104127590573)) (node (node (lf 5570207763) (lf 17047404630) (lf 5570207763) (lf 5570207763)) (lf 4228243499) (lf 120960574963908) (lf 8389607484)) (node (lf 120409073885339) (lf 34638710399019) (lf 139103322218715) (lf 3178789)) (node (lf 10805813393) (lf 11953868503918762827780) (lf 15369789603) (lf 1474695))) (node (node (node (lf 86321394720901) (lf 13087752250) (lf 86321394720901) (lf 86321394720901)) (lf 8560118005452542083208) (lf 909391) (lf 1144045712696983758)) (node (lf 46731190509573) (lf 1450033) (lf 9076798002144061472918) (lf 9445881521099734106302)) (node (lf 3394471143134332092428) (lf 1126002723126591642) (lf 8265136760400524181660) (lf 3244351)) (node (lf 11476967587) (lf 56630687899719) (lf 1062977070778040484) (lf 12080840728))))) (node (node (node (node (node (lf 1106053) (lf 13892780056) (lf 1106053) (lf 1106053)) (lf 12013887651) (lf 7896134315035445444742) (lf 1892455)) (node (node (lf 95118293049477) (lf 117660227125306) (lf 95118293049477) (lf 95118293049477)) (lf 58827831877675) (lf 1712209) (lf 901168)) (node (lf 1237015) (lf 3288703017) (lf 123709622509769) (lf 141304359002337)) (node (lf 120957017759898) (lf 1423171021246398492) (lf 53332690001951) (lf 3195205))) (node (node (node (lf 2483200005) (lf 116558702215196) (lf 2483200005) (lf 2483200005)) (lf 125905692565667) (lf 114912455598217) (lf 9076870067985174806694)) (node (node (lf 1433759) (lf 116561655005256) (lf 1433759) (lf 1433759)) (lf 1053944579064422562) (lf 5839167571) (lf 2056403)) (node (lf 1253401) (lf 12550840499) (lf 14967087323) (lf 3178761)) (node (lf 10805829783) (lf 12819308721) (lf 53332622934096) (lf 3244369))) (node (node (node (lf 22541666164741) (lf 125355600674856) (lf 22541666164741) (lf 22541666164741)) (lf 2751782947) (lf 1794255) (lf 15906726115)) (node (node (lf 14026940557) (lf 2080847) (lf 14026940557) (lf 14026940557)) (lf 792728653582860428) (lf 46734814781461) (lf 16980599019)) (node (lf 1269787) (lf 4161159206) (lf 68725987057749) (lf 3227927)) (node (lf 53328528777233) (lf 1728707) (lf 9445746396616225063072) (lf 3244399))) (node (node (node (lf 110511187435657) (lf 12483723322) (lf 110511187435657) (lf 110511187435657)) (lf 22542605918217) (lf 14027432077) (lf 1067481769849749676)) (node (node (lf 12013723795) (lf 126459138850916) (lf 12013723795) (lf 12013723795)) (lf 11879702699) (lf 51682885648454) (lf 141304224653533)) (node (lf 981886983952621714) (lf 4501284810151336230938) (lf 123709890928845) (lf 3326247)) (node (lf 15100813465) (lf 112713432342661) (lf 55531981545509) (lf 1695879)))) (node (node (node (node (lf 1204359) (lf 125354526933016) (lf 1204359) (lf 1204359)) (lf 24741763391523) (lf 44535120453701) (lf 60480052543558)) (node (node (lf 918828892453707908) (lf 138550948364346) (lf 918828892453707908) (lf 918828892453707908)) (lf 96218878664867) (lf 6510223437) (lf 1007715)) (node (lf 2080579607) (lf 11879702701) (lf 123709622493337) (lf 141304291885280)) (node (lf 1302559) (lf 1564735) (lf 140202833862875) (lf 3211591))) (node (node (node (lf 11074084997) (lf 126454307012636) (lf 11074084997) (lf 11074084997)) (lf 125905692598437) (lf 7969930299079227113608) (lf 128108474212521)) (node (node (lf 1187857) (lf 126457259802696) (lf 1187857) (lf 1187857)) (lf 216197523944275980) (lf 5839151123) (lf 1728691)) (node (lf 18143619751945) (lf 12550824083) (lf 14967070875) (lf 3326217)) (node (lf 12819095707) (lf 17248542881) (lf 53332488618016) (lf 3277139))) (node (node (node (lf 40133852274697) (lf 12081004588) (lf 40133852274697) (lf 40133852274697)) (lf 3154436131) (lf 1925339) (lf 16040943787)) (node (node (lf 11879587985) (lf 126458065109076) (lf 11879587985) (lf 11879587985)) (lf 1062946280693858444) (lf 46734747664404) (lf 17114816731)) (node (lf 50031738707987) (lf 34088216215574) (lf 68725987057693) (lf 3277083)) (node (lf 88521357631641) (lf 55530505183301) (lf 6778806307) (lf 3252619))) (node (node (node (lf 7379454313395251101828) (lf 14228553812) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 22542538801160) (lf 15906611405) (lf 7449960551)) (node (node (lf 945853788618670227) (lf 17047535718) (lf 945853788618670227) (lf 945853788618670227)) (lf 11745452199) (lf 122610110882003) (lf 139105000063196)) (node (lf 33537319477269) (lf 105015911211163) (lf 123709890863261) (lf 3178813)) (node (lf 2885984291) (lf 125908377247941) (lf 6778552356) (lf 15301927012)))) (node (node (node (node (lf 1597603) (lf 92369446043676) (lf 1597603) (lf 1597603)) (lf 55528357437477) (lf 40136872591368) (lf 131407277777123)) (node (node (lf 647199) (lf 1695939) (lf 647199) (lf 647199)) (lf 129204227498147) (lf 6510223377) (lf 811059)) (node (lf 5838725143) (lf 11879653521) (lf 1008925627905638552) (lf 3219847)) (node (lf 6375612447) (lf 12819325103) (lf 140202699612319) (lf 3162443))) (node (node (node (lf 13221798021) (lf 12080971816) (lf 13221798021) (lf 13221798021)) (lf 99517413499013) (lf 8560262142083443753096) (lf 128108407095464)) (node (node (lf 5435957257) (lf 14228774996) (lf 5435957257) (lf 5435957257)) (lf 97318390292645) (lf 14295916691) (lf 16577781975)) (node (lf 17593863929864) (lf 12349513906) (lf 1810525) (lf 3211535)) (node (lf 14966841503) (lf 104465954111648) (lf 123710025179297) (lf 3211615))) (node (node (node (lf 9740205143287027277828) (lf 13892943916) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 96218610196643) (lf 6241787981) (lf 130307900350637)) (node (node (lf 1204243) (lf 125358687682646) (lf 1204243) (lf 1204243)) (lf 4228259887) (lf 990910679573217476) (lf 2072701)) (node (lf 120407194837147) (lf 12416524441) (lf 68725718491165) (lf 3244321)) (node (lf 15100813471) (lf 55531042086981) (lf 13060772241828668530722) (lf 10470088732))) (node (node (node (lf 42334217805837) (lf 15436513382) (lf 42334217805837) (lf 42334217805837)) (lf 6789194545579406164104) (lf 663631) (lf 140203773485287)) (node (lf 15944596496389) (lf 16040452263) (lf 8191327264458147414166) (lf 140204310257855)) (node (lf 51131384569877) (lf 1126004372998078634) (lf 139103053717661) (lf 3309885)) (node (lf 6644097059) (lf 8412634141899923931268) (lf 128108474179749) (lf 85772107743256)))) (node (node (node (node (lf 1409359877) (lf 13087506460) (lf 1409359877) (lf 1409359877)) (lf 10773348923200854310916) (lf 110514274869385) (lf 9076870068535266394278)) (node (node (lf 1433745) (lf 15302418532) (lf 1433745) (lf 1433745)) (lf 129205167022243) (lf 1008921229322191048) (lf 2023651)) (node (lf 118208171548823) (lf 417827) (lf 1794139) (lf 3285391)) (node (lf 4228112407) (lf 17114325151) (lf 1843297) (lf 3293515))) (node (node (node (lf 1368199) (lf 13892911144) (lf 1368199) (lf 1368199)) (lf 6641602578041397330052) (lf 1695949) (lf 7449960491)) (node (node (lf 2951695242168969035784) (lf 15435874383) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 130303739125901) (lf 8043744303020015894674) (lf 8389615675)) (node (lf 972878685320454294) (lf 4228276263) (lf 68725718605909) (lf 3178773)) (node (lf 53328528793629) (lf 1153025970560958624) (lf 8302034753247350751392) (lf 3342687))) (node (node (node (lf 92919001325701) (lf 125355869110316) (lf 92919001325701) (lf 92919001325701)) (lf 1035920284480454790) (lf 414375151351136268) (lf 130307497500845)) (node (node (lf 1812127763) (lf 125359358771296) (lf 1812127763) (lf 1812127763)) (lf 7449468971) (lf 120960776315076) (lf 68727664771132)) (node (lf 102815008776339) (lf 34638710399003) (lf 123709890977949) (lf 3227941)) (node (lf 123705863938193) (lf 11953940561512800755716) (lf 15772475619) (lf 12483354682))) (node (node (node (lf 95117487743109) (lf 109963645616186) (lf 95117487743109) (lf 95117487743109)) (lf 8560118009301034123400) (lf 1712335) (lf 1076488969238724782)) (node (lf 10182728842672787832836) (lf 26941189365801) (lf 9076798001593970114710) (lf 9445881521099733975230)) (node (lf 88521223397517) (lf 33539064438813) (lf 9298167940976811278492) (lf 3277119)) (node (lf 12013838499) (lf 1468220762757857351) (lf 8707908163813707907236) (lf 102264782405656))))))
set_option maxRecDepth 524288 in
private def p2440994 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1672535c313077129a626e84df0966146a533c6bf14cb153c36f4a6386a20cf23d0c7a108792986193833a94bf1a8426b4a5d8926106252dc4db0d5e0cea52cc3390d5e136a52bc06b086529561e98a530c26183c128866f1219294e2e885d3121929462a384cc9487010c5214a4f8d221332526c10f02162462525c3d1145129260298a478922106a522c58109fd290e12182709483044c1a44a3f87fa184a3b6c315061e02b2186c30d0eda02624d3c1c50b5d244e36288c90d8e22940a788d31226269c3538a3e8e6f1cdc04c4a3f87de137251ec6a709b925be36288c90d8e22940a788d31226269c353896f142b11ac26e490f86320ef23ccc1b102cd1c6e04c87a30fa21cd20a7c6c5142a053c42686a90e330d4419b47178a9213320a7ca150d52053c19d4179826e04c40268a04829f2854362871b11d6229446489a708a61b2c44888c70d8e08340a78a3f06a6205451e879910661c641ed817911ca1c5c487417981f20c740e28549026e04c42668269016a281434a834703f20d741b18178947b1b1450a8353102a1c6c47588a51192269c372870d076a23941838865147a283c4194a3d81f228f251fca31142928f62a48a1b899a1a542f547999192229450d87178cc20c1c432414f841a1b1438d88eb142a229446489a708a61b2c44886b90d5209cc1368337118e0d4c40a831d0492091c0268047140a0d241c980990e6e1c5c38a8799000a03cc25580e3029e1a6c2e6843c9477119423186f09473129c266471b942a1b1438d88b3114a23244d386a50cb60f942fd86030c52083411c88ef10ca23f618389e88e3723f436288a51192269c38d88eb0cb6285438688e5092228e44268a3b041a08e4432830704e6014c40a8353146128ee51c884d0d521a94301833507960d4c20d8053102928e635489898466262251bc239067528d6236860291fb1b1445288c9134e1c6c475865b142a1b1c35286f1121e23f423488e51066180c119884d146228cc1a98814946703e450c4a318d520cda517c4910b5d1c6e38d8a15145b1aa419d471b87a208342f74719943e17b407e80f50d2a17342e7800509961c642a0871b0f371e6c21e4a2b894e132a514c5cb0bd1289e2d18130944b0f442f74a23848609b24fec0e513f928862a48a1c943f17b434a84ce943b0f442694a1b91fa1bc250cc1c5142f014c09b4a158d8a21ea509c1db0319284631585fc941f022c0c64a0d85fa0eda505c4730319282633086f08f670854139479d8f661c7e21e871f0f39281e04582ce940b0c74085810f000a1c5438b87370132280e1248391068d2806126861293ff0bbc10082a693fb06b40b349fb80a604ca4fcc3ed0c011b8637089f78d1e17aa4fac299059927ce2488418921f1bc437586c7121d27c62ec86b7080a18a431149ef849a0d1a4f6c5eb13d71a3c36e49e9849a09b24f3c24d04dd27762b089dc93cb14b40b249e3864e0cd20f8c1f1043d1dfe39d87c90efd27860d580cf0159277e1f784d693bb12d426e49db8bb20fa4314860093b308d41f9860093af176c2fd4797819e0bb405647138e261e5c21e49d58b9617aa4e9c4970d1927460d8852f0b39273e25384e8939b1a4c36f49cb8a6e13724e4c2f504fd271e1f485fa938b1a9437749c38e1225224e0c40509fd26fe3cc843c937b19041b649bb87420e8c05649b98e0e26de2c886b50dfd26d635384f893670a541be49b1896613624d7c6cb0da223c24c2c397130926b60d2899b86f20df40d4899a9357144409e49a98d5613624d3c6c70d9211424d2c7090776268e1ce839f0159268613f81fb0501267e2a385ae933b0cbc196801893370bc405649998bb217ea4cbc225067526561128334932711ac23486e88f271f243c94991880a1adc27d498f896e136a4c6c6bf0dbd262e34e837893130d4419a498787d218024c2c3990159260e17581a9015926062a7897f870a1b8a4bec3e912da18024bdc311015925e6110833492ef0e6c1bc49758b9617b24b9c329066925c625a84d892df1bac37886c7122525b635584da92d71ad427c474d8fa61d324b4c31304560d4413b49678cba1baa4b2c54909a5258e35486ee92c308ac42f4899913200624afc7e9116e02b24aec4a7099d256e25b80ee90fb21f43ef801892b314440a04957836205924aac6a3066d254e339866f12a3026421e87370fa61e624a7c6ab09aa18024a6c56b09b1252e2bb86ec92931b143754947896613ea4a2c32b066d250e2ec862b0c3d25060d680e5024124fe25984f8927b15dc377493b849a184249cc4b309e924de25b84d8926b155436f49338aaa1332498c043026924be04c80590e6a1f44393492d8c221a5c1a5492b8a6e1b6a494c081059d1cf63ca872581321c9439e49278a9e16aa492c20104c1248e0eb81e90159248616782cb03fa0a9a48fc3510771247600480130481246e0be817900ea052c0a48919800a026438a87d30e6d245e002871b0e31245625c84fe922715842b984509223041c1a4490f8aba15b4228490d800a10f438c87cf0f35242e35f86dc9213045c1a4476d8e6a1f443b6490786de0b2a482c3d109951136226801892071cdc480c7170e2a091c00248ff822613aa47ec5650af2114247dc2530ce6184247cc4e90d320d2247bc48f0a9a16ba47ac53d0b0616aa479c3e909ad) (ReplayFast.packedGroup 6 0x2d0a5aac30704e52d4e25584cc96a3005c00a800d0fcd2d3e5838886967f220c59f4b4d82b600525a2c329103d2cfe5a28b3e96970f4c20d4b49809a04da5a3c48f12a12d1637686f10d8e1b24330800c9687005400b87bc9683083419d4b3f8dda1bc436386c90cc22cf600b801510f92cee00b80150f9d2ce602989f290d3005c434402d81fa01d41e9804b042a00b2599c24916652cde2c085aa966b2904583838f0b021bfa599c24714992cc61e984d2965f0c1c3464b2d949a092417f82709657091c107826e8e7b11e439e8402965318042fe846b07e92c9e04e8318964b1acc33b861c81cb06b4072812496471a9c26c491991722462590c6770bbe194a3c1c78312312c7e1898357076d2c761f980370cc60b3a58dc29515c2005a56ac32f15aa005258cc32f155615d40ac80150da60de258bc6d50a690eb61b783ad05952c5627b84f90d6e1022589c5db0d612856197832d089526fe23684dc935b11bc50a498b8daa224c1bc49258da20dda452c6d112ed226e18783151135228e2e6869a91431a8c4c5489f8b9e1a6a44ec32f12b5226e4c280ad02aa0dd244cc6e30dba150c2ab86bb0f35225e35384da912b051409d85050249189635784dc8c43188434f86249127058c2254869802a1f5a429c6af065a20ee1e184dc8fdb028c4d640198fda006240fc7f3107520063ea88008fcf1f7440f47d78fd222623e9c7eb0fa51f463f887d08f9f1f5c3e747c98fde1f223e1c7f50f851f063ec87c08f7b1f6c3de47b58fc61ed2228c7e708a11e0e3f28782878b01041e247e1807e2492205c4810815101e24084068813120420447b18fce1ec2201c4790805100623c840087ff11e41ff44518fc2114200bc01708a100360068450802b00542284019913a006241dc8a3003120064008018903f21a400c47d3913600623e8c8a100311f3e40f80188f93227c00c47c3914a00623e0c83b00311ef642980188f6b224c00c47b1912e00623c1c8950031112e2258018878b0f1400c43c7878e0062220c44100310f0e1e1801887930f2400c47238f061c8a3c0c7830f011de63c187788ed71e0c3b547678f061d9a3adc7830eb51d463c187508e971e0c3a547338f061cca397c7830e5d10f63de843c800b1ef4002472d8f7a1cb238ec7c90e391ea63e487a88f171f243c545d78f9e175a258c7cf09611d963e787648ebf1f3c3af47478f9e1d1a3a0c7cf0e811e463e787908f5f1f4c4df47158fa61c523c3c7d30f0d1dc63e9877081331f4404c47ad8fa21f0a3cfc7d10f69175e3e085d689631eb425847398f6212c239ac7af096110f63cf843c81331cd404c47218e720262002c72100091c7638e80048e471c8c0024a55879a295248dc37f12352676225899c935b02a44d645ff8c5617fa4fac65913e92ac619489968ceb11f433a458b88f6162a2c4c47b0b11126623b849888ff11fc5584797890a1e5a4f0c48313c12656194899487eb0f0c1fa406f807601ba036c03b00d9128623f84a0894711fc251449f88fe127a092c03d0249048601e8120824700f4091492585de249233fc4850cfd097601f825c84c300fc130459d8906167225fc3c7097d0fde1e183f68cfb121433e4681890a1a022cdc4830b35102e1e2840a880f0f14203425f807e097a204c3c5081129fe1798a7e93a3120c4e84941807a250255dc9a30e16164c3808abb0b852c46243868a961f172c3084b0d949e1b7a585c70b0b221702584c6b7080a1872583c4a7160b044c2744a57880a295a581c303049209b239dc73b01312c06015826e95ff12ac34d4afd82260d2a54ac62b15291c5638a800480b7016c13b4afb87a2105a57cc29705912bde336861095eb16043824af38a8e1b6a578c1af030d2bbe2cf870e95db1afc5754983819e260a575c5470dbd2ba634b85ea95cf151c572ca9b14a12b8e14a837695c31b4c1bb4adf888a0a8a56ec6bb0db52b6e29585270dfd2b66237847105952a064418a8095af01ac0a24ad58da62b4e14c8376959f1b4c322864b159e1bf2102c20515a3080c3584acf8d460dda481c90301312b3654c84ca959717743014ac98cda1a12560cac10131103e2d3840f09cd2b1e12381f8958b1a8c27f4ac38132072c560c7350fa21d4a55fca41110d2af633b86fc9577121c336868a89fb0f2c51544f789ee1a8427e4ab984860d1a55bc34b04e2041c021813c956b18a42fd42b986ea0ae40c24ab386060c2c3bfc3950efe026239dc7c90e752ac623184a2955f125c185868a86f70d641db437586f61aa41ba4aad88de15ea4cec52d15560614043899c955714ac296837887f30f0c1fc4aa9871e0ef2553c39b07792a960dd83bc95470d5c1e04aa1934602b418783bc936b1ad42c88507136a1bfa54fc10706952a76123826d04de0c2c02b4a9b8d221b6a54cc695098e17b254bc22f152b176430045ff845e17642ff4a93836602b2548c5290a4e13d2547c38f13dd25ee18b897a951b0ff4543470380ca0352380c7030d3a1c02545c6df15131a442654a87894e13aa542c4910d192446488813a9507041c27c4a818fbe02b253fc64f054529f60ac818694f712b42c184e68e231f4438880048f131f3c3c44a79837616ba53bc113026529d6035827e94e712443454a71821604ca395c7cf0e5529be35985e10d6129b627d84fd0972)) (q (ReplayFast.packedGroup 6 0x223c5d0886318060c1c461800301f203cc07d8831031a2f6c0388917177602fc5fc4bbb863a1c8450282490695000e47883071782230c38588e317762e540014ba1812e204c468888f18062e84474823917e223c4461870b11c62e545dd830303dd2fc607c833b10620cac194818d010e207a0f7c8c303de2eea001cb010f5e000a5ddcb6306d52e864478c0311862fcc31c8bf106060c2c39d87370f7623c460188c30e16238c5dd86c317412eee3d78bbb07ae1514515858a97e323c4461870b11c62fc436184a9172a1c5c07d8831031a01c418e8bdb017e2e84502873706920b841a54bf3911e2fcc5fc830b0606230c60187250e6e2ff42298bff0f421b045d04bfd91862fbc28f8bfc9807043c18e8c0187260d225fec30b06061cdc5cf830306161c8410c8211122e03cc1b54bf3911e2ff45fc888f17e62ffe2548717141e20c25fecbef0a3e2fcc5fcc8e30e1623c25f9cbf1012a2fcc4618bf897f703cc084813097f32e5c34389d517ef2e7c5fac7c50ce92fce048809511860864108831d072629341a44bf191862fc410c82110d1a125c46186870d1a123c15284ab01e613342d281788e371a1c34682e30e3612625f8c26d04e601343438b9f05c61cda5f7c8c5002e003400a881e812f025c5f48b8c97db02044d14beb87660b3a5f4c70911a521a645b8868812f025c5ef4be7860a09ca5f2c04d038604da5f1c2fd07792f861ac83c097bf053c3764097812e1c244484bdd83d6091c18f8bdb06960c1c095885104de021c1068bc910f92f6e123831f069604ac1384bd9833e04c204bc09717a12f5e0e385ae97ab08341364bd3844a281c00b4bd18e1220525e7c26d004209c2152c715122e1cdc338879a812f2eb404b82a517892f3642e823911bd2f2e31f836c974f014c1374b4d8a7216aa16fc5d30c250a9607c814f0dde0b7c18382a485bf1c24419886517960632152c0f901f603cc3468491029e1bbc343866d0e1222cc419818d030e01c42398bcb10ca0a9447582df042e0ad2152c70911922e44152803304522d343e142a591921fd419d833d0d5a0cac19483ab07661f0c15283ed001a01f430081570c5202b412f82fa85bf17943338217055e18e44ea82df174e1f3433a4bcb95620b1404387c317930cac19d4bc78b0a16aa04bc09716c62f1204bc097178b1c2438688e4978711dc23e868a97831a345dfc45708aa134a5dec78907bd175e1e383c90d610da618182e50d0d025e5ca85d7012e070450b8131026e067c0d081090332011c2d585490a8a0da434786910d82133c3d087130e461e141ef8bb9842217aa1b4c3690d320db41b38ba70f420a1c144838d000a1dda5d3c7790e460a141c64369899e227c4de8323122e1c443b9878507be2e5c10b838d06d209ac31f8686937b26f434d489f8f421c4c39187850646227c1ef4ac788ee11ec2d645d7972a2b1c1b5830303df2c0400187af091e1a32001c30300061a4c34382e505c60d1a001c7b706062e5400184a70956162c1228bbb008e2e543d087130f0a07ba122c24904e107be3bc8751172a1c8c122827104da014c10883df12ca05440f7400386062e542678bb700062e8c2eb869b0646245c3cd8b018ce21a1a2ebc3031602175a5d1c047005609ca580c24503e609b2001c30300060c9434d85d78bae18ec34345d786061e6c34383030ce60b8c2eb85e704d92b1e38488c686d72e5439b836b0d221b043a6cbb70f5d0dae39d87bb0e6e02643c2876f174e2e8c18e8ba70e9a2e545dc8695094e162c5dd87af158e011c0998137038a05441b582870c7e0e3434283670b4a0d1458084d286d70dac1b6838d068a0c1c1384ac78e9a2e5438a8289158e28cc1ef8964958f05440f78ac69777123c2a285a697731d345ca87170d362edc0a887af0c7619041b58687060e0e325d1c00300020c945d14bb7899a116c2674bb5809a04dc05d80b90d192ece0ba84cc976312a40a68541175214925bdc6b70c522dea5d7c2fd04d92eb6384887a975719743774ba3972a1cdc3908ba50e2a1e4402989fb0922106c20c84ab021a0f342018ba30d352ea6254852109992e865d380f301f62e8438a4ba7972a2e7205fc1c9017d07be191820f03de0e341b54ba581321cdc3c2871509561334267845b07bd2b0656081cc974717443d740bf809a0c2c24b80be97430c8c10885cf15321a6a5cecb9d0d320c8c19284cf07b61c525cecba1172e2e7450f4ba18422086438a84ab0d36179c2674b9f972e17bc5cec3d70f5d27164e28602973320fc5cc4b9b846e0cf25ccc00d002e00543e04b978b9a17aa5cac4a90a72133255ac3e515692e4e2f5826d0b92090c30f4b918d8e19543774869801a21a25c7c1c102612e364b786ec9717189c4604b89894e1c5a59dc00d16752e1e32d865516a321b45a84b85842e17aa5c1c6450cfd1c5e07c871681d303a43584b81847a27e25bfc23906692df630e862305ee1a025bdc4050bb227c430e82f70d02097432281fb0bf92de61838a8496ef0bb433f4b758e462dce29c85450f412dc6336868696df121c2e14b6d87962dae1fd841496d31c843c8840096cf09345b2c5cb0c252cf60068b3c96c701340e4813696c3014c1394b5f826e04c40268a4c96bb0a142e981f896b7011c1374b598956042c0714b57860a01cc15a4b43801a) (ReplayFast.packedGroup 6 0x213c1ac83bb07822bc43b640df93820644084890b01be20220a8c193034216aa06fc6bf07021fec6048a03063a0e0c3fb88050db6304c579853f101a17541a481510f421d443b5828b06da066406f4151900e1f542ea831d0c7e0544057830b17f220520a8c8050e7605443a784c501b21fa231fc31d0332045c31f881510161a142c88b6e82a31fdc4028737173a305206fc0df02a1175640387d5071e0ef440a82fd062a2fe2084c191138204242ea48b5808e04ca3f4c1511379175645b87e90d7e1b741c088590706209c36d88b5031a061c0388081010e022c50286390baa232c57f83bd05fa1db434681b116dd2bfe3f488b71346234a2eac31d0a76152c05f85d4821327040c88108864b0c9457f4bed85c60b6413649358d7e0e0c49a4aa985fa2aa25e5c5cd0bd1280e18e8a0292bb27ec0c98a1682131afc36d85510a7e257408480f301f630145e54109980a1afc36d85510a7e151c36e838302121ebc3898c0d18221e3c3aa87a50f8a1e140e68095032e064c4e789fb02660ffc24c80470d0a1a341ef867504d2133c5efc6950c25257660286bf0db61b741c08bdf17da03cc07d84c516022574026830b17e2301e13988c38e22230a4aec95d063a0e4c55d4b0186062c024aec7370e2a0c8c4ae4bed980a1afc36d85510a7e151c36e8383021230445f682fd06060ef4560838f180d2f7e60286bf0db6154429f85470dba0e0c5ef85cd181a13242f44bdd8f36173c48b41918322219c0c887ff110a2f744e04c1f868a09c260ec0f906762074195832918352f765ee8c1d0dc52f764408c1d0db61a4435d86bd1122133438580f901e603ec444881d031a2f7448b87730f360e1c2478b2e983b151c444870b1121306e43e8c19810e0632607c883031a061c043808b10fa056c59e4191938206446078808982f0f6c10c8a1e982b203c11c818d0676021c19583291001304e0f58bb9101e063411c808706760cac4004c0f8d7e1b6c2a3880d0e1620520c8c9c10322303c4374bcb8f421c8c1918bca981f1afc36d854710e61c2c43d4bff863a27ba3a9c4a9099506464e086bf03221b741c08383104e06343a981868f3b0cec19583290fad1d4e42c88270f3a1d4a5fec2fd0d0d1e76045808700e222d435f80bf0db6152c29d831d140a18e42eac5d50f3a2f6e0e0810f02692816434815b15621f5a3cec31d0baa2544122c30304891d4e465870b11a515663ce85588c83304456041918d7e064436e45d5809a011c55d839307222542144c0530831042635f86db0a7e30146048bdf0211064635f8c0917fe0a245fd8a0517fa0c7407d80f30d7e0e0c60486db182214fc262869b17b61754320871103221d4c0e64c098aa21b6a5fec3830d7e1b6c602853f18223024607868d17fa1ebc5f887a500a61262608c30b01761a32607cc0518122fb6602868717fa2fb431f8323032306540c8836c98130c0c5608195180f064c099826906992fee35f8af297b71e843918bcb848e2f6c1a3834b06060c2c0cf8950940b22e438588c685131afc36d85470a7e154460285e5021203cc07d84c9098a0c7414487a10e461a6c0fb81f30f4709bc095834a85130c741448053026a106c24a87a312bb175434d47a3980a2812144c69b0baa18ec39186870d0a1eac1858498821304dc0268047142e042421e87af0e261f2c3c787a50f0a12641ef86850d1a133c4ae830304d21a541ff86130ce9042609b804d0262285c08483230baa0a243218671033202643d184990d1a09ac13481f88333067c0cc836c821304dc02680470262285c0848303174a2fec0cf81990e221e143d183df0932133c342869917952ffe6048c0707061afc36d85470a7e15446028bb917fe30365dc8bfd06060c2c5608193032227ec099804704d617ac5cb85ef0d2e1a54071889e9817285c09b84d3008e0f7a604cbdf180f1afc36d854711be1c2c4754bdf8d7e1b6c2a3853f0aa22f7c602c47708fa1a125efcbb917be2ffe07980fb099217a42e6890c97bf2f7c5dcc5cf17712ff6346868701762fb40c9819113f604cc24c80470f4e245c19284ab01c52fb60e68ac10eaa19c43d74bdf942e04c409b8047009a0424181826b0bd62e5c2f7869512a22fec44f41098d1a1a1c24c87a70f4a1e8c48b87af021219c404c4bc18bb218a42fe49c1800627025ddc4b90d6127064e0884b17be21024e0c84b0e1221320f7c6b71381025e337860e8007000c04b81ef111d2d2e58589170f67011c3d94b0b841e091c1364abb868e2ccc1a448c38eba087a0f7c81311a223c40f780f91062063418e8abb1186043c6004abb8fe6231417e8307077a2fb443148c390f203e4418818d00e203ec07987f3118a230c5ed8917177602bc02680bf134609cc13888e3077a08341268bf9063223b417686b3145a1bf20f7c81303de043c098819506d70c741a441ef902623440f7830b06060bf447888c306d60ef4471838f063a0d1c520834904d2236c5998b0b0b22141c2e188b1090e2d2a0f7c8d1102623c40f788e31026230c468831d1576280c5e04abb8fe62314057804d1576268c09980ad077a044c17688db0b221c025e0cbc101321e8c34684870932170c2e3840d0b2214625fccabb154107be5ca81ee97e7011c10c827297e309cc0f68270974307140984003812e21e404b881311a2))) (q (q (ReplayFast.packedGroup 6 0x19aa38dcbc30e3517565e185d488fb1a545b742a588fa0a92207c4ad081d2b1e5638ca8963b00d458e4b47889e30aa23bc477168d11ee23d8c5a97631b0c5d848c7918e2542411c82312a1000e131800296370cb458d4a678706299a627c303189d32761c08c9c993f18a464f4b5d86462d725acc32116b1214e197885295f3195c57c41638daa058a55ac5d915691fb604e87ec96431b345904b258bbe2c925a1c85716852cf64418b3c8c3300fc30c4c77864e31da205c04108151026020840895f3089c57c4d1d8d3a1a7c17882f90ca5346e0c68187010e34660ac87c29a0b23240068d04812f12a425587230f2a1e841ff809698e701340238c729a2f1b0c34d4d1599560492689c29906f934461f484da9a1f19643754ba182262e82686c4910829342e120833a9a13093463c4d07824a050a682c8c9002e00543e1446188c21282669c07f001200dc01782b7057a0de406a8475030205924c5c39706fa07f4151416382c60cbc0098009089e262c669837c9a070ff461dcc3b09d5340634f85fc999b0c5c6664cff8cba0b3a02dc31700b513e627f842109f133f62b98b5099f718bc2fd4cf986021a1a4ebc3e90c5e275a4e2c3f30c0627142ed85610ae60032609c62b182533de32a86ea880f01042034cf587720eec1888ca2944303e45104cf382b2062a678c5cb147d33be1e783d5121933b633782870c8533ae1e083b9073a328a66cc44519b133a637e86fb036e166a673c4b719ca1abc19c4ce5844208c41e34ce3988e136a670c4db09b211a41fb4cdf86560ce266ec1c50a9e16ba5efcbdf09d5336e11082310f8525e6194897899b3113c2be4cd794fe1c12499c0f912652cee3658b3a99ab14dc3764cd385e20a8a668c32b0f85333e24284830df5333603482809997187c21086269993163c36786fe8c3318642044cc780620fe2662c55514712cee1938378904b209459d4cc391220e0c4194cc18cba270a5ddc6cf0d6a2eea51ac473146925ce1148972997f0cac65ec353066d32ee1bf8366997327bc5208810922b112c3e983c5007a1ad448a4331802e005400684510662175a640cc810695293e52786da996f133c65ac6950bd12f762e68bdc995f1acc6574c5f8a86317a659c16f02ee16ba207c583081d32c6388878507b932be33d839d0df932b6121827a995705140d3814099530b5c2d785ab017a068c3904ca785b20b543084ca383ba328a652c69109d1328e0e880ac9943061c0c284710119327e2ec89f10fd22c2264ecc0d10cd326e05a80b70d1905ae0b581309857149c56d8c2b0df5326601183e0992f02dc05985ac992b2f7c2734c9382ae14d2648c9ef049a1a5c3084c8f8d262902646c0f91471322e0dd83be99130ff42764c878f6e1622642c113026a06545204c83839204d2481c24912053206133813298ff06d40904c7d841a180263dc34b0c26041c1fd84fa98f3044c1fe8c7098ef0ca4195887c98eb151c2d54c73933e1cda638c34b18df1a642754a8d82262a32636c13318d703cc07d871498d303cc0994c1f983e04d2633c0f1122d31964cf834a98c71a8426d4c618a76317e35e86de98bb06d40924c5b8b0e160c4a84c598d1e17a262bcc490bd1315629b84cc98a70f2c26e4c518d761b72493c1c5124d313e339868a989b0ff420c4c4b8a6e1b7a624c68f0db5311e1e585e8988b12442d64c4384560cd2617cc2f0bf5310625384e6987f09c40218142987b12cc26b4c3b8d2a183a61cc5df0d6130de2b084d8986b0fac26d4b47892e2d1a619c11314821a642744c318d322aea617c03707e930b636485610dd92cfe59f885098570e7433f4c2983ba309e18b83c0984b093457e4c23860e2d82610c8fb1499307623486049837089c11d844c982b220c32a865b16792ed619c8a5906560ca45da4c138bb2188a607c6af09b130361198a6297f3140c26d4bf18a22136a5dac3f307852e761a583470e3a067c3a4811896df129c2558613169f1c543c783fe95e30bbc5784ae3865a2b8a57fc32f02b20de2578c20105452a860d9812081cf039c0924a8f912e11a45914a05808e03dc09b49bd842e23f24cfc31f06421c524aec3dd0f0e1ca24a9c113069924a635384f4910319e437e480580a609344f38b2b069609c410a830514991fa617b825c8fbf0f443d4c5e90d2a132a3a8c337067a0cac19482390e9f08f43de46d9892e07244cf463b8c761a6a2eac68d0d0e125c2478952897b0e4c1c88720832312f419586b082a702340c641099172254206fc0df10ce037c3ff8191138204240a9888486db0c54494415391021b7437186930d761af444885470aa2222421e836d0f96170c24386850d1a19b41818701151e19d2084c0df0ffe221444081911382042434886d90d761af426684cb112203e407980fb103a06340c3815310a20c1c3468b4b08aa1e6a0a9c81d11061f7c1548081070e2a843b98153122e07ac60d41098ffe221408485d510a118fe2e68b848bab0c1c36d868d0a8e121c44485c311220db62c08591169d04263ff8885021220742aa86da82130aa40b483870eea1ddc3d48af31812220436d853f087a18e45808c0f044a30745da873b12ba043c24c813302621a3413481950699037e06f886f13820424485419387760f0418a89a2821327040c880df126a206c43687dd0702) (ReplayFast.packedGroup 6 0x34126dfc4bb0d6136f60068015002e1f4a6ddc015001a005c00c423f801a08fa232c9f1007e101431485d9097212ec1e3886907da2ad42328601005e10c26dcc3f307de11446dbc015002e0f0a6dac015002e00343e84db38e12252a6d8c5dd0d6136be1f7865f0c0936b62b486ec9b57005c3da4da98e7a105a6d3c03d008213ea6d2c64508a1368e4b7894a9b43237c52588e09b3f232c2b888269b3b23942b888329b371bb432c856510d136662b286591731365e0cf81349b270f2c6bc4d8183f609726bcc53709bd35ae2c08c449abb0cbc00c4c7f98fe13d2462c5af0a42162a372c14f0dca2c8c469467d89662312050c0a10cf9002e050800a95270284549497b814225ea6adc0a11ab934960508d5a99d7028467549c581422712198c0a10661328e0508ca2832702840c94bd381422f4a006c0a10019005605080149633028458c4ad581422b523b6c0a10ed9226e050889a802f028400b49838142260a4ddc0a11375268e05089a294db028453649238142248a4cdc0a11335269605089a4930b02844c240ad814202b25ebc54712092f0e32c8d04963706140c6852d02cd28d60458ad90319232617e8280918b140c47948bd806a28d41fa48bb879610ca441c3e909bd21b646888310aea158c5f748578aee15842b98824907f0ff468647b1879610c23b0c0b70d15155e24b8bd68907049409d44498e461e52223c231067910fe09084fe814302846bc886c885300143b0821c8143028441f406d80da09da054c3fd09cd0286214886d01420c9c05440a1814221b424188830f620e0442b8d6b087e111c2248383104a1afc21486db0a6e155c45bc08703151ec6441890b0905155e3d8832906750286436832b0aae10a42418447089210fc050882507062cf4054c8a511910286054886d0656155c24180a1117a121636d868f0157358419d40a18656004c00484290906111c05580a1089210fc2428a37167a0cdc151808d06ea0ea40c240a990da0cac24180090852111c224843f0a6e02a44128d55030e28dc45e88c5116e151c0f088ba918b0cac25b833b09ba23061068807879617ba054c4830a6e0cac21480a90a9e155445d88b7096e1364692895b0a02048a2abc4830852111c224843f0dba1afc4648b3d065e2292240c5570dc510a643684290892111c21f848117162cf2240c429088e02a41ad8167197e21b2214c447015210a4441816701d6201c24088bc900f120c35f86dd090b0e044368a3710ad12064648429015602a42238167002603ac1318481090a21b419d820d13aa17ac46085c90d663602214c42910d919ae481834a88530d6c403843f118a10a45e188c888530c9c2418263088e02ac0548449087e0ddc58d882502ca004c07682a31afe22f4530820d1b2622dc10089d5118219ac2f584291b2b1a3c4954d93890633d607c8555149d2c6e193837715fe0cec055844903fa35ac15148c587362322241c4470892120c21f8485118a2c6c59e8cf51191333e1d589e29317262c1bc4b8b864e32f258dc8c5063a2c6c4f78347118223243848b8b199d2c6e2418485071e2c6c4644d9182ee05bc2d54d8f96161a3413987110922125c39380569b1b076c1db4d8b838a16aa5d9c16f1765362615e8a609b0f12cc26d4d858e56015a6c1c229047a12dc1e34d8184ba189a100c20104b935fe11c8a608853137426c85f7006e10a41fb4d7d849a0d326bdc20d14c535e61a8894514c625e411887b09adb08ac5314b8b8d3a1a942408485048609345c54d6b844a08dc3d84d6781b20d2a6afc32102160d2a667c6b3199d33d61cd8b1b8e121c024d9c35112f119f6614898519e90b3624886848017002c2228011052a357c196889b124a2b6433e8d6b052a357c008889b058e07ec0058ad905f6328c0c6400b865a0a54008800b1366005c2f182cd044a082c1218b1b1abe0b1c4c1838f1ada063429b86db0d260d1a166c011001626cc6af8295163635b4166889b130a21d40ee8d630d1e359a6bbc53f121935d610c83db0bdd35ce31b86229ae3129c47f4d6f8d2e0d1a340c6d30da21a026b6c011001626cc14a8d5f11360b2c16382251aba21e24cbc295065a265c492887a9ad726146b4c1dd0319359e36d8537031935962ba818c9abf004400589b30116357c58d4d63858e358610685ea859b089c1668d5b8cae356a6afc011010226126aec6610cb2005a6adc65f002d35661f1857509ad355e375846f0dd9258e4b1833a94bb014452e4d55830e062c061808c9aa70c9c19b4d518cba1b2437749b382ba1b5450a89b295a70c9c5694c1781f6305a5a9c0f316a5353e1da80de9a9b035c3914d4b8a8e352662485eb1a8f083419e4d4587021b72492c39b1249350e1cb83749a830fcc3124d3f881213fa69ec3d1196d34ee114833a9a73189419d4d37809a04d269ac6d31a670e5c14e83769a630a441634d2f8daa34b60ae83789a571c0435a859a95c3192c5704d2980760cf44a2802f089a349e1948336952700ec1e083bb05d6032c5494d258a1e24da691c54b0dc5348635986210c3a1a942f08caf04b9347e1128237103d32a60ae818a962f057458b4c5b809a320a58ec3f1163930ae0278a5c968f1b3c5a34b5981e62d620b1c00f02c52f0e36886cd0d9e2cf25b7c03f00821882335c481090a1882332c665088a)) (q (ReplayFast.packedGroup 6 0x1e962b7855f08a11c6e38d83db09320d1c4cf87a49e0f062c06181869e0b0e841bb82f30e091efe3df8588885309442144f03989217aa73dc537149d331607c8cc489f313fc27c84088a8b151473d4ed58972165476a4eab9d562e12780c5cb13aa23ec10d8213122e24342c287209dff165c37f4efd86420c7c48647b180861ec24ccc9930cb6266277dc2c502b6062a77cc4970b5d26e64dc86ec9def2d4429386ec9deb355c37586451ddd3bce32782f30cfd3bbe2288eee9de312a426649b993721ad46ab8adb0af93bbe00a85d69a7f085c1364bd9906215bc47142dd841a2d82012c2dd004926d60ca8bd883ef31ac4cf81f70d351a762c8869d0d4e26d469f49578a5e255a776c1fd14fd3afe11e833a897f154437140798da234bc57f86fd06ee12fc53f82090d61009615882ad004a01e20fbc1f706950f6607d83d89d3f1af429f8ebe84af1af474f420b84ae082a76fc6d31dbd3bae3a98bdd0bd1344e3698d129d3311b474c4c2f985e17f2774c877080a21c2773c99f0d351d4e29f87529dcb003c00388009dc70d1c1a4825304a22932770c60d06993b7e325837c9dbb19646854edb863a290276cc8291a1220ba76bc56116a13b5627f89410a693b4e28f8db89da315d426e4b138da62c4a767c6d51b71183e2e8860e98df044c6374d1f9a3e218a637cc6f14813b3629084ad09cd3b2e1ea84169d9318bc4be4ec7806e0f0a671c5cb19c53a8e1188ea29d8b14dc51c4ec38f721cac02c4e2581da38922ebc00d002e175a760ce9b06790f661ec84d29d7f12a42924097894e025a669c44319a51196259846494af18b452b4db38d8a36ca372c6c50dc9334e04e8cd29a9f098c6a74e0b8366382a68dc9971a3533b63608cec81bf098c06f4d9988de366252bc50b14ad3af62888c3499971acc6654a978c562a5a6a8c5651aa1372e2b48dca9bef1ad46fb46e58dca25ba55ec6b31579374e3598dd29d770d4c19e43f788da0fda100c2ef0401134634a84d09d73267c1a4400b8016223275bc65f0cae2d4275ac5fd1652197c32b800c9d6704bc20d4e518552342e333864b064e394400480131a153ac632d8b429b5700540068daa941315b45044eaf8ae23a1a756c23714c1002e193882f00162182755c697157507d60fa82549ba31b5457f4cf380a609c2005c00b1ba2298411b87d102b23aac6798187011602044cd86d51c9d3aae2af856f1c9f393c369801487f3264c1fc4ea9928a3a6a753c06502893a9610689d49d47088440f4ea1894e02a274fc53f0dbd3a7640b82310f9d38c61198e309d373a6c115822104621ef274dc835046e08943e04e99806a0fd2740c0fb1d013a262bc8e889d2f09246394e59932a396274ac32b0f793a4e4cf8aba9d230c9c1bb4b3f8dda1b2c59f4e8f8ef21e82746c22104622002745c2e10c213a2632d86ee9d0f1b2c3764e85891e0a92741cc9702693a0602381369cff1e241ee4e7d8dda355c555857c9cf70f5c2694e798a8a123c2d74e778bb617f273ac5791ce719843774e718e2a1ca402c47bf8e461efa737c45b0bdd390e35386d50da6390a736c9731cd71f0c734c23d0679336e4a28cdb0679360e1f48d8313b5399e1f48a5b1b07360c26d4e65841a2982731ca870f1e1002730c6ad0671373e2ed8dce986f12d461b42f585ea0dda72fc3830db92dd62648b749cbb07b412a4e5b86aa386e4a28e1b06792dd65ba85ec9cb325145b4cb690679395e670833c992b0ff464a4e5186ee39441be4e55894e12ac08c4e5380c200e2728c1af02c9393e19781591a2600524fac6cb175615942bc8087047627d40064b0f849a2c3a726c09d011938d610c8e349c972f3c02b4e498676391e114823d0fa1372e2b08dca9c8b06ec6224e439b7213721fbc03507ed2dd62e785cd16e9112622484009c831c743a180fe83f7188c30e81fb0fd138fe2fa86ea9c4302e47104e3d842e289271dc237067538e61a38349022a240a71bc2d104b938d61ed85ec9be7021c0c68185007214b46f94e3390be0f4442a4e31847a08a43e04ce199c200dc26d4e2f922e2b1a716c06b07d218bc2194e2b80760502714c0510835389e0cf84e89c4b14c425f4e2392ea211a710c0bd0b59387e25780d909d5387611082310031386e11082310fad3866282887090770f1c41d4e17847a08a400c47578eae072a70ac58709d9384e2bc8d049c230ff44104dd580763752707cb1b035e0612706c22516d308dc00c447988f22da2566c3d1159a287239fc7110e7d382e04e81a902763826017806e9c0f1b2c3754e058ae63792506c13b008628341384de5801a005c6f24e038a6e16aa700c1bb145d37fe32b86029bfb0fcc26d4dfb8b321bfa55ec6cd157937e654981449bef1b3c2ca87049beb1b4457f4df388d215ea6f8c3f31bdf08ec3014ded83c607540564deb806233826f4c0670289379e08e81409bcb00544004de3801a005400b87c8962f267458b4de18ac636e26efc675000a1f2a6ccc8171b3220d26eec85d0cb236ea6edc6cf1b7137665898db89baf0e3c33685810e01076603381d89bab019c05641d983b20512665c6770bbe332a6e9c6770bbe189a6e8c00f000e1f426e7c6550c0537363668b129b9715cc6dd4dc988b610526e3c4c110ae21b26e2cdb90c01356625985031ab1370e2b98dc18ac2) (q (ReplayFast.packedGroup 6 0x13ac34c84af0cd5319620084790f1e09246324a3194361b6c29b85551462233a51dc10f037a04c2518c4b30a0213624dbc39b0da226da50dc6b91c0223bc4dbc70b136d282629b897e924703e446741af835e3e323cfc2d50e7916ee18387b31d5506be0d785ba888f282414286ed0dd6157432c8db4850b1b243638db4836f22fc09b84d3099a16bc02180230d3202dc1a38abb048625a442441af835e3dec47681b714621bb20dbcf7b1f1d06be7bd88ed1f123dec476896f0a6e1e7c0d78f7b11da0a141c786eb1aa6223418e81b70c8a0d24223882f067a15dc10688cf0bd61a542668129066e16ac35185810df623ba223c537117e07142d78447092e21245028eaa836f3dec47682a90dd6355c2f28666835f354c47082850fe206bc491839d11dd06be7bd88e1035e20bc476870d0f3e0a143f883c105fa0bac0db839f0d8a25ec3768dad109214dc467871b842e0e9607c8a1a836f22341bf88e1071e0e940c781b7147614dc2b488cf01f21c6c03981c302f928ee38686ed0b861b243638a3b1b6906be476870d050a0784757857107821bb437882eb0d921b1c36283a51b6a06bc23981889ef70a147bd88611f160e046a9888c9f171b74700c6bf111a341e1cd88ee8f3f1e7c4084911813a032c683479f997e0a141c7879f1c020cf419b802f063624423cfc2850fe2078c4d188ee850b0a147c647858a9203e409b813112ca2e542d589a70826043c011845507be1e143cf858a93130c9c4c44285888e0a142ddcf7b10c10a164248285119e3e2c0dd88bf0fe216ec4088f9511c2248c0f082d1105e03e410b8a1f07b62ee45af4f95909216ec408821705520a144678f8b14623e541dc80cf06320bb44778f910e0223642c08b069f2b0a144678f8911da34562a38f028b773e2c3f88ded03b620bc0f388e1146216ec68a83b905da23bc7c8c6b50df934567c4898111d916ee14288cf1f1606ec42481db105e079c47085bb0552179419e891d1a2a00bc700cd270fa116ee2a48217117e16ec457850b11b2129c51c80f501fa132c1eb85eb11ea2f722ddc21715990a167c581bb0fe225142238849067a0cdc1068e471efa0c6c3578329064e239c43087d11d8e223426e84db0a6e16ec4708f9311da15dc41782851c0222ba142c01b1d7a0a144084e019c022382142c8bf0a06236408981f918060d2c0bc8c5b01e2240a0fcc5cf048e0a140fc4f8b87763e2c69389450fe20cf419b8f7d1d8e1abc193886109ba223429b8f91105e15dc4768f9387021b8a7c8c861111a0dfc3718f8f9f1223b2223c94512f2111c3e84f8b9f163e36473833d128a391a7c5c8cf07760edc7c488ed14623e2c2aa8935111a0c9c1bb897f10c20adc4f14f8b87760edc7c488ed14623e2a157c28d055d3e2e4678f8b11c21c2c4774f8b905e22fc3f8854715e61afc446832706f205544bd8e8f10913e2638488ee9f0f06fc2d549a78a92269a7c2c3db122d3e0e15b82e7054536b63868dac9f031afc72f4f7f86763df611b82250fa13dee4a2899517361f427bcc6cf0d9a36d27bbc6d50da636d27bac15b1aa93dce5c883f313ba0032596cb2b16593dc66928aca89cf085c4f6444989d2139c08684489baf0ff46eb4e8f98921a4435d86bd09962e1437183d71d1e0e1a7b7c02907bd3db66c287c69ed7072402685af017a09ca7b4cc0907a23baa7afc24d0e79325612683fd192a28fc53d86150b0e1a5c2e985d11ade0d2c17281151ebd3d9e35f86da9ecb01ac316827c94231764508425798a212fc12b879a9ec7083c10a890c8f3314bc3cc4f6186060c2c39d4f5f94ba254439b84890e2a012c20c4f5d87820ee40f189849eb712bc2568cef0bd13d663848e869eaf0d2c1a3819f02313d560158e7e9ea71abc7774db787d60f8c6db48818d9a2202764cec90c5e38b44ec822307893d4643c838310353d3e42f897510c13d362288017001a00541e183c709ad117615a845d0bdd3d2e4d68de29cbb099c72e424b8ce6092c30a405180a23d2618582709e8f1afc34d4c83809e320a7a2c113094e13ac583834b1482091c1268249034611e4200804d18da1e3a7a1c31d180619aa598c0fb16613d061268d7d161e0d2c1728c729baf044c6378c3b1bae13b2767c6d31d9d3cfe185830312a13cf63c487a69e771b441bb8ef30df93ce636986b09c0b38143764b11962210c2702c5611c093cde62886e30a961e6a307c66f0c1d3cd603e8e0e9e67328c1488d429e630a7c1bb4f2f8cbe195c00a4f2d8886113c33347ad87ba1e143d686749e57129c4e784e7022a1122794c4e909ce045c23c4d3f860e34fa06dc131026a007c08180dd01b61a6a784c6d115fe05647844d738d6635ca68acd15028138ae01e8e2a9e4f189419b4f25847a3c92726c50d09b1376e0c3818d1e3600cc7264dcd89ba37346ed86b09e4b08a41e34f23834a059a790c21716c13c7e4ed8229047a0f1278ec381121530e63668c389e3712dc25a81669e33143c0a24d97832a365a78bc4b30a02253278ac7a709313c4e29084e89b3739d46cd86ea9e23044c46d4ca98ac632a26f0c4db1bc2136273bc6571ced3c3e148867e948b29146224f0d88de19a2785c79b0d7a1b72784c3a105460df24fac9971aa227d472787c29927248404080ac977f165c649471b8d1a34f465b8bbf0e35) (ReplayFast.packedGroup 6 0x1c24476800b11c2233e35e853b0db522be0d78351109206dc477870911da0d4c408800b11c218e445f87a78d0a1a3433a830b0f8a1f343d787250a9607042d743a5860e1eca142c02f01a906de0d78353001623840db88ed050a20bc533888d064e0e92324c9250736193c38043a591c220444178a67111a0e9449342858c920a147bb87a71b6a19ac47747a78f4e19241428f77064e1fc46998ca31a0e0ef23d3c285064e06bc00583a71a5e1e9c47742858c9206bc1a98811001623840db88ed06a2212445f87f1111a1afc6018a031a8a21844778f79050a22bc1de82fd0eda233c31c88e711b21ad46fd48e78226316c39287cd0cea29cc345847914f611da467cdb516ee165c38048af850a06bc1a98811111a23bc60186490fe206ec65188cf11b2044c45748cf9ef21ad444086ff0b2a36d2142c649035e0d4c40881b711da22344778f790d7e3514430831d050a1fc41c783a7148223644d188cf0d6a02041b682cb06663df43288dbe919f223435f87f1074e0e7c1ce8c9311cd192647786490886002c0db88ed0f4e223446786bf11cf351443048cf8016110c32488ef0f4e111414281af0116233c1d3839d1241233e14284450c92022c47388ef119e1c02473cef316ee0b2a467c8cf035e0d4442483531022002c47081b711da110c32488ef0f4e22345018c03050a1fc42c085990eda0ef450381bb041a08e42d585ad11ce14ec5cb8476919f06bc1a988110016110c32488ef0f4e2234601844506a2236408988af03760ef45bb87010b02166c58380a7013a233c18c8575141d1e9e19389250736229479d8ef302aa34aa34ec3cb149119260d783531022002c47081b711da20bc5338927111a0c9c1d2c8ef0b0224941cd8ef30e010a160d783531022002c47081b711da0a1422288ef074a1b6c37186bf1c02223419389250c9220bc49383850b02218478787008c93114c45f88ed035e0e9436d86bd0d761c4c3b786bf111a0c9c70086b90dc60d4442487f102d22bfc1c382a90c92233c7478e4911cd192653089ad1e4a19921d2c8ef08d611cc2378443001623843f885470a9e233c417818d135a062c31281d119461a8435384b31e36166c7824285836e23b400588e1050a18e4324864b0c8a0e942a5853b11de06bc1a98811001623841a88849117e1fc4223888d1806280c4a880af18b6268c0898f9111b1111e1938924874b1b6c35f888d1c022b3c47742859b6a0a140db88ed001623841d285470a9e233c41788ef11da36d422386dd096a13743f88f79177e19ac446838110c22ac43b6869d06562c743e8469d86763bec7bf466b864e05744bb44478d7e380444683271a5d0e960db88ed0db61b8c35f8e0111de223419389251a5e20bc1c28d8910c10a160db88ed0a6e1b6c35f8e0111de22341938acf155636d20dbc1af06a620441a8884912de1bb43758d570a6e06dc4a58565119e36d45a986390caa19644738861060e34fc5a5868704921f1c33a41b7835e0d4c408800b11c225bc37686eb1aae0d44424882f074a1794142888d036e158476e8db4836f002c47081af06a620444b786ed0dd6355c1a88849105e0e942f28285111a0c9c0e28537119e39f466c80f9071e06dc33343a5838a239c32a8db50ac2233c5c48784850b071445f8a03140a0a1443089670cb2239c6da8bb90ac2248c5af4285838a22fc1d2828511cd0e960e28a05180614dc45f86551b6a0c1c2b08b0b0b5e233c24b8458850b0dfc5028a03042e2ee45ab8b5f149a03c47a1400b801623b438683a5105e07842b886ed0de2282c14243a5835e0d44424800b11da1c3422388610cd6239c10b8353102225bc6d686ed119e14dc1d2466b801623b4386866b0dda1bc432d82848cd715b42ae828519ee36d222cca030e42245c048c14b16b1002e0d783531022002c083811311b202441c788ef0d6a1c2c2c8869d0dfd0246335882f035e0d4c408800b0226236478b88cf06a221242cf81e10122286c3d38e8108b20c2c0268273041a298449580de88b322fc22c8aba8f4f06bc1a9881106a2212445f812d0f4e091456047a7835e0d4460888488017024433581af06a221242cf8353102222fc3d388af001629041a6831b049231cc560830b168209ca457c1af06a221241a98811026204d4029804d003e319470f8eaa8017024433581af06a221242cf88bf115e06bc1a8884906960c6c18e833b0016083445dc30704d91906457834b0c82024c18181cd179e267c3aa48af85c219023d3c0910cd620bc0d783511092167c1a98811117e236478b88cf0f4e11641a582e10c8204c409a8e81009a03cc4814459863a116444647a78b3e22fc1a4834d049231cc3208134812306bc1a988111806223404888d908b326dc4774091835e0d4c408810f055e024419080dd1482068c27442af821e04c44da819711f102460d7835110920d4c4088c03111a0c9c04880950cd6167c005833b060e2d2c585820d0d1a1da43d38b61093210e422c82ae8cd706bc1a8884906a6204445f87f11462102c46c8113198a233c33580f101ee34dc7a18eab111a06f419381350676010c029820d115e143473388e70c6622ec2f74d37838634da755c1af06a620440898351109222fc481834b06361a644cf84eb0e6e0cec632830305b919ae0898be5147627ec099804718ca))))) (q (q (q (ReplayFast.packedGroup 6 0x29041a581ed0b0e1d9c0e48135016e16bc29b8695094a13741e583e90bd21fba3b3c2e10fca026439386e5026204d400f890300b11b960088007001e1f0c0e285a30f9e36cc51341ed8d322904089834b05c212bc34a8011000e003c00c87c3081a13b40f6824d04a21f6437287670f062b4c099802700522742569c021004627462f687dd181a1fba3b3c9b51b2e007c73846e583923a0a12ac9d5005617a20f6c2e1081a0044003800f0032010401f87f108021acc3ca87670dca1f6412a8c1303da17ac3f746e58f221e5417087e518b6091c3908723008e365a2d0c9d10fea1a9c0088007001e1b1436886cf0fe621f42288a6707c63b443e741f78b4207dc35c86e5144f1b6c3f949d18d9a1fd20fbc1f70fd61f74003800f002200645fa8ee50b42010401e84f70b0216ac0e287cf038207240dd80a30fca274435a894709f61f5c35784a516a60cdc19d84cb099a0d441068029025e1f64481826e93a327442ce8527030d07de0fb87dc93cb1f943bf839503921df40988135003e245a0fbc7f50136029405181f712be00445fa8ee502261684003800f0032010401f8a270fe627943e78ad30aea158c2288dd300162cd418d8c7706961afc12686df0fb20e046b687bc966b010401f8dd300160cdc1a887d9049a28c41a54ad3808200fc00880071352137c26c83cb0d5e12943508337067623fc60883510482220c2fb87e30c460ff400549e5814a028c04d8007001e05a45338a8118ee0e6c1bc816513ca25c2513c041007e1f940088007001e30dc4e188610ae636cc56984510f9e1fbc31c86591ba607145d080f10fb6002c2d585af11ee125c78041f780222fd477281130b42001c00780190136010401d8b8914722c1c2538a2b0f9e161c1e587c3144e07dc3f989c30af21594228865508fe1fbc21783d10fc507de3f28a3106920d2c17086d903ee1dfa513c011000e003c3e187dd022621843f98a2714620d2c59a8d078d461acc19b800b06a209343ec4ca98ee60e1a513ca390022001c0078b070f8621843f985870b022e243e784a702261b645138a6d948228c634986da944f0044003800f0f861f7443087f301e603ec1c78a270e0a28c40fbc0fb0fca0e4435f81f70e6d28c605280a3013600440038a8118ee249419b833b14fe0ed45184a278fca1a8c19b833b06a208343ec89031e862acc13645a180222fd47728007001e006429b8a6d0fd6289c6838d2b0b421a8426c8ca89a570044003800f00321fac0898537014a028c04d8a4118660c7c190831d0b461f0c3ee8a81026a007c38e87431a56257c081897102d2153c0b287f307362cea695c5370022001c00780190a8e3d643f94d078a6e0044003800f16461f5c2a3814f0fe516860088007001e006429b85a112e232a63eb85470fe61bb438487c28b4300445fa8ee514da028c2cd838f000e003c00c87eb022614dc052809b0b4221f43e186ff0e121fcc2a386bf12be351426f84d90f7a0f2c3578c110fb91686051859b071e1fac29b8011000e003c00c85a10fe63d643fa45a18a6e0294051809b0022001c007854712be136425284e90b421f0c564870494db14dc0088007001e006465487d70a8e1fcc5368c939926369a654c041007a251c649c6b50fe9289e29b80a50146026c0898a270262257c2d184e9094a1362536c0a3008200f435086a710c229b2513cb070226289a5c7c10f171d2fd65fa87dc98230cec1068a370bde1fba5fac3531c552b4e4898011000e003c3e1870913861bb46ab86550ac21142567ce750dda343c2b284509527129c3f54a318576063250dc017054d283e549813e94170d5c7ae83bb062e2612009c6d10dfa1bfc0098a7f06ee0dd419789568027004c196895706f125de261869a90ef1c2437f400b801621da4adc0cb0275248e35e879a91df083478148ed892e0c2c34648e798062d8c50188e18e7a2ce246cc6c510c122fe4678c510dc6152c3d78bf4915f1444716488d80d60d5c14048618e121bb2424c5491f0d20be2a386e290230f041dd831513091f461ab8f5c8f4f328c799829102fe0b2a0dbc4b30a0a13620d7c443195205740198d5483371cbc3e640858656256a005c1b71f1e06dc0d783531022002c4708351109222bc1da83ab117e1b5c387808510c22604417819b1a8a1b6c4468537064e1b441bb8aff0cd606345308db5011207f4723824083372cbc2478497060e1ecc34386930d762aec172819a810b002c47088cf0fa206bc00588e106a2212445f808504920c0c5e7868d0d0e123c1728efd068d02163e881b7001606bc36b870f06a620444708351109222fc46c8085090e1e9a46cc4770f4d1f460d781b70016238445783b50d761b6c29b854f105e2ac460c818d01161f440c3815b1b69021645781af036e0ed41d983ab06a6204400588e10fe2063c5ed8c030086223419386d106ee22945718291015a0354042807f112636d2457c1af036e0eac1a98811001623841a88849117e111431c88ef0e123de447688af092e123c491819b10c2236423b8c0311cd066e1838b0b0d0e1ecc33a8a4d0f8e1f143e68eb916961ebc39289b50336037435e853b0b0a1492491c1af06a22124501824906062234490ce6504d922be0d781b711de0d4442484451ef20eac597886111b222bc50188e795a6223246cc1b711de) (ReplayFast.packedGroup 6 0x1f741a9833702761a8c0dd85a08ecf151c56e45a1966e13fa277c007001e00443e7801d08db076c01d803d0fba11461a9813a85ab09b405a826e83db1cac54e891682071f74003800f0022007401d803d06a604ec0ed87cf03ee141400c8955066e1aa463b8a670fe61f0c430856110c21c244e185731b4a33a200ec1f70022001c0078019014a028c04d8041007a3b940f687eb003a0c6c34c831d0fba2a043e186b50da2040c277895f0966140c27f86b10b0216542d087f3124e1f3c530844705aa19440dd846d08a1168600788a51b66255a277c4cd14a2060e29b879f0fe5040e051809b014a007418e8a810022001c00787c30da207b43f586b50fba0c8418f86990d260c6c77281f70032040c28187d70e2e03ec3e78917088e0e6c6978773030613bc3d187050fe629fc57582a9070d060e190831f01f6245c3b986990e2e0c74349831b000e003c00887cf014a1ac4328845105460aa473a838715d61fca081c0a30136029400e831d15020044003800f0f861b440f687eb0d6a1f74190831f0d2e0c6c77281f70032010401e87e30a3a130425984ff0d6216040c1871d0e86040c0e28c448307009c01481830fe217642f687ee830700a40c18a60803b1f740088007001e006477285a10fae00740f687eb00821f9401e87db0fe6151c63a8b530b021f0c35a84ff0d5e129426680fb06760cdc10683510fb23dac55d81a30ecd1f6e0088007001e00642d087d7003a07b43ed85370f3d1f6e2d585810f471fac0208011000e00f400787c3029e1ad4384891509fe1bec3578ef48f3f0044003800f0f861e1e0a788608ecf240c3d146e58d6a13fa2d0c7dd03da1fac0fb85030fc6007416a85a10d460cea2d0c4b30022001c0078019008200f452242d58022001c00780191dca07b43f581f70a061f8c2598041007a0b545224183841a003c13e897503050b56106800f0d6e002c13e8e3113aa1fba13ec05313cd060e71887ee8043014c5b089e70f3e09ba00ec1ed0fd6004477281f7000e003c00c809b008200f40dd81c50f9e0074094812d0fba09f428e84b308da00842b1818d14d2061c04683f70a5e2b1451b4021837600447728007001e00640e287cf03ee147423681ed0fd600843ec87e3014611443728183163629841068b6104de0b542d041838aee1fcc29b8011000e003c00c809b011a060c3b3833b1a26083443e89e711cd1d9e0038f6718ed1d3611c85db1bfd1b9623680a30136001c007818d14d2061c04683f71afe059a236c575031a11b4534427d8fba0044772801d025a04a40858007001e00640e081c903da1fac0fb803f0fca103428187d7172a09f43ec86e50e9a1fc44f887ef182e08444818abb149a0b5c138474d8fca27bc126827105ae1c9439b879507fe184c34a85d10e991b9601f87e504de093459987f1182e27c43f7427d807e00ec1a8827d04ee09fc119862d0fde3a94005427d807600fc1a88b950fca0bf4372827d041a08cc3f78a1f0bd61a3422a83db17b91b9631685d5001519ae0158a468c17233c2ea401d80223b940f681f706920d2c170801d0a3a1f742d0c7eb0fc6001c0078011003207143e781c1039206ec01087d9049a2382010c4b30136010401f803b000e00f4007896906a232846a983370f322b1200ec7e50022001c00780191dca07240e082e10e761dd41c781c50f9e06ec0f687eb03ee0294051809b081a140c3eb85a10fe6182c54087dd07162cec0a38b59003a04cc07d8d5312060d443ec401d8fca0264393801d008e240a00ec03f00761f6402c896906a2008400e87db076e0bf415a460b8022003c00387d701360d6c3e1814f0d6a1c2437f83bd07761e64305835906263282305c709014a026c1a88acf063116860e487e503820b8439b803f00760044003800f0a8e2d4c2d08aed07021f743de89690fb2091c4818c6b116916860e087e503920b843bf41ed8022001c00780191dca07dc270851b0f86103428b8113014a028c04d85a103da23fc27485870c1604d40dd81c9038a168c3e78db30fe61b943ec87dd0ec20c6c18e833b166a2a04335844708a20a8c15d8d648ec3044c520834b05c2093423c46e5800e003c00881c50f9e1f0c6d987f30392161c08987e50ece1d841a582e10dca1afc3bf4761814a028c04d87608ecf0294051809b14821d8618e87dd150218361a88d528c170044003800f00323b9408981f709c2146c28b81ed09d2161c47f85a10f8613043058a41069a1a4c34b831f06421d843ec860d15a61e0c38e81c9016e1d0c2d780db0a6e153c43087f28c1b103417182530fe21004359878f0f0e18323b0c7e51d2d182e0088007001e0064772811303ee138428d851703da13a42c3858111fe16843e184c1081a0e3c30587f108021acc3c787050f0e19b430687d918b6011c632460d881a010401f862d1826188c3f785c915a617a4342845507b9182e0088007001e0064772811303ee138428d851703da13a42c388ff0fca182c3f78f410b961f645698767081a1f94170860d125e02d43b0460b80223b9408981f709c2146c28b8007001e00640f688ff09d2161c206804100761f941f489d105c21834305824d0fb22b4c317892f016a2c424e8c011000e003c00c8767869624b418f8321063a0b944f241ed8022001c0078019081a044c34c8691095e)) (q (ReplayFast.packedGroup 6 0x1f4600387d08f4f001c3d34a81800e3c92537c0071e6529b60038db694d3001c76345d7800e175a3f5c0070fd5295e0038e66948b001c673483b800e20ea513c007162d28560038dec8143001c050497b800e25ea508c00719d527c60038ce493cb001c65149e1800e306a0c9c0070325276e0038bb49127001c44949d1800e28523b6c0070ed9214e00388528787001c1e143c9800e0f22225c00708951136003844c878f001c1e3489b800e226a220c007088126ee0038b149307001c4c149b7800e26ea4d1c00713452676003899c8f2f001c3cb49a5800e27824cdc0071335261600389a4920f001c4c240ad800e02b216fc3ff05bd0dce5f28053165a04ca1b8c00708c611bc043815503021db451a82cf120e0a441b9837119a602b24ccc50309e92646183868692bf31fc27d494d86a20f024a1c54715362f5a303c60716ed24563038ef28017284400549059ae6002a470cf65001521de78f800a90c330e400547f58c0e3d3a3f9c607170513e630384f88fe3266400547ef8c0e3b623f5cd8300151f9654a800a83f707ec00547e39286002a3f0c6071b411196232800a8fbb2af400547db9996002a3eccdd300151f5654b800a8f4b295c00547a39a42002a0f7c1ef00151e7e657800a8e1b181c65c46e58c0e2d1a35bcb0900151ace5be800a8cff327c005467b956a002a33bcbc1001519065c9800a8c6b2c840054633964a002a318cb7b001517fe2ff800a8c5b29bc005462b93b6002a314c9f10015189e4c8800a84b7096c005425984b2002a202c4050015188e33d800a8c4319dc005461b8c36002a2f0c5e10015187e359800a8c3b1adc00546178c56002a2efc62d00151766314800a8b43181c3f044ef8c0e19fa130c60704c11286313800a88db188400544518c3e002a219c6230015102e30e800a8813185c005425f8bbe002a0fbc5d9001505c6303840a8207181c12f40a58c0e18ca051c6070c61026e3038408807f181c31a403d87361b447c8403b864e229200ec3bd07760c4c1ac40118a7e3bc2003c0070fb9003e36486ec800f026c05280a3007a257c00e80070fe61c344b78dac800f040c3f580110076007404d80a5014600f44af846d1dca044c003800f007e1604219856b03c2061c0b8835b063a059c520834b0f861b3c1c78d070e161bfa0b8c01d01360294051803d12be10cc54081f7088e1fd2020c171026900fe08187eb002200ec00e809b014a028c01e895f08da3b9408984e90d320d2c47c838f094a1fd43858041007e10cc4a6856b03c20634286845109ba341c3f883f71992374c6dc443380221fd4003800f0f9e3e04219446d83ce0d4c78c4451803a1c2c08187eb01360294051803d12be00ec008845108da3c641dd8ee508ff0e3c520446d80220d4c1a88ee5184a1f62228c01d0e16040c3f5809b014a028c01e895f0022079c7728dd71c9a1f8a219c007001e007438580a50146026c5408c770da20e6c22388a512ae1bfc143c7010d663bca0fbc0a501360044003856b03c229840c682bb15be0232081c09b014a028c01e895f003a12cc2808c92807b00740818011000e003c0fb87cf03c21fac051809b00820044003803d001e1f0c2c886b5136e13dc372891509fe141c0b386af0fc6061c6508537146e24143f741f7803a040c3f580a3013602940fb8a81136e1fd20fbc103003a24d43f987eb0022001c00787c30b221e8a0f6c4670941040e25384e1098200740088007001e040c3e781e108da3b940898b0709d616040f687c30e1617042e1851908562c1c2c081130022001c00787c30e16170c24386850cda2dbc380800b071e3b820f6c011000e003c08187cf08da3b9400e8041007614dc3d2856f14560f2c0f681f70fc610c42dc843283ef1304020803f081a2a341e887f10fde177c3108645185d07b600e81030022001c00787cf08da3b9429b8a2b0ae21fcc253811309d62c1c2cf87e503da2a341e884110fe21fbc09a862b032e1f643208a6c83db00740818011000e003c3e7846d1dca14dc3d285710fe6044c0f687ef181a1f647a2831b166a1f0a0f6c01d02060044003800f0f9e11b4772853716a615c43f98a3901f607b43ec8d7b1e0507b67a28697063e0c744e68b850307245c654410382061f5400e81e7007600f42284103894e03e46628183099900763ee8011001e001c08187d7003213bc0b4803f00761f6c35186af18ee299c3f981f70fd600743e1879f0fde270c2378cd903da1f644b4866683ef004400780070fae010401e84ff0f861e7c4e1859508de15f200ec4ef0022001c007801914ce1fcc00e83530b420f2c08187d703ee026c020803b09c214543e1879f067a270c23f85f5086107b63ed828709de0044003800f003231dc53387f3003a0d4c2d081030fae15240b4812703ee1f941e883d707b61f8c28587eb147203d43e1879f067a270c237857d041a147c0f6879a850f001c63b831b0b42004400781030fae00740fb86c1050e1fbc1e885cd0fc61a6c2858a92850f13bc0088007001e006463b8a670fe61aa4351831b02061f5c2a4801d0d820d4c01d8011000e00f4007813b0ea206ec1bf82870b560d942c0838f10ee1f0a3edccbd00391b96020803d094a129c37287ea8b430044007800702061f5c00c84ef0a920074020803b007a28ac3f584cb094a) (ReplayFast.packedGroup 6 0x19544e3467b8cb619ea422c6a70d8e2b4a415c61d080a10ca1b0c22f00150ab608984ec851b24f473a8bc282cf355c37686591b810286050897482130fa4288896c8143279c2088b668033042405082a9051a21cc1b088890d7e2ac40b3820d046e2f342f78019079612dc4e586da82cf0a34439810901420d8444486bf0dae0cec19e82ad06561b7436d83830a6e20ac3128c19116e07441d88167089e2c72403c3f3125618921b0c0a110e63ab41b08537051a0aa4530820d1e062f321b0c36110e62cdc050436190e6042405082a914c212dc1068bcd064b201c26e41098212222447286d111962c4442280a1051a22e41cd8ae3064a20ac2aa836100322a6c06b8ad508a621cc6bf88df177235d456e86db122e248a1b0c28d11960c944158555014221cc11b8361149d20361a98b9a86c303e419e835310190c96084888911ca1b44050839b15c637d400c808706c2226c148832506da02b40aa803b10e50c96084888901422394368839b15c637d400c808706c21f8414686d7064a2674556489b91360b1a3f0c1d113ca1db469843618212222447286d101420e6c5718df5003208dc43942b7856e226a192cc19014104264728873051a1afc49986db051a232c29f853701420aa41928bcd1622211435f8c0906b622e475d880d01be093418e8a03180606ec1a58e810216294c308869b0cde13145a48108864b0a3435f88cb1622211460488b90bca172c6ba86dd0fc22ee436d83250bd2025c29f869b113e0d84337864292672c44422828d0d7e232c05082a911723024499835317360cf41068225179a2e5c00c8d7501ae2ee46bb86da92670a344658b11108a24d441580a106b60aa445c880d1266237c5e681f7164228dc35482ad129e27941da879e929f0284043828d1622211436b8df301be0614018852d155a180a499c6bf18120d6c6ba8bb90db614dc06f81bb02f203cc2648eea923f3a0450b80f31ed122ae189891e90bb1b3c584470f9e0e266c0c344e7969609c40268720814321cc59a80a11c3a0cac38c40a190ba0a3442280a1070a1c3c41540a1851a21cc4be880d166a083442e830716c222ac05088cb09ce237c70b83e9096e238c26e470f90e625f44068845166a083442e830716c2028445c87b304da09cc597804d166624642f788df1c2e035c3878f431111246622a83dd1e7a1262387c84512fa203442e8307166a0834139804d04da0934124824316161ecc5b088ab0142232c06b891d02b22464314889d031e048a050cb35041a0a34439885d12fa20344998381070a2224415894f014221141838b4716c2237c70b80d704e63024597804d16963c52050c28d0dae38741a880a102b200ec3874b4790e60a3442e8b3512660e0444483851056253c10688b9060e26f436d86870a7e2fb431f8bf6929f083435c88e507362bfc70b89f711bd24ce4be880d10e62cd4146885d168e1a4435f893311122394415803b02b2253a5a3c6dd05192cd6146887310ba2cd41938f1d11112cd619d8872965b1b7434785e90bd61b8c24088990056155473f4b258c5e27e256fc31d1e8d29d60f18ea6930b14443f542e985d236024bec87306a625f414686dd0d7e354c444497d90e621741468381171622224a7ce1d108a385c27388de915f0fa44578d8702e1238e29b86e291ab0d5c53a478787d225f44a784dc8ed307dc358438b810235a2156c32906560062146cadf11962c4442288b90f0e14dc4c2880d164a0c1c146882b01f228e446a8be50f662cb4266428d8f0e238c2bc85651b7618e40b48b11108a2c941838985101a2b7c465853711722c2c3d98b53122e1da43b9828d042e237c32a89c311c90a363d98b0b04da09cc124804d16663d0c1c5828d05592c964398b2506560cec59280d7162221144c2880d15be232c3c3853710e622e41068bcd166a20ac07c8a1f07ae0f6c5f28a3b1de22e5c4818f3f04d92cd642e878711c615e42b28dbb0d8e2f146874b2590ba21cc706885d164a21cc59a8b379562006259ac85d0f0e238c4398b350af2159471d80871b7637743548beb1a1d2cd600d8b11108a26144068adf11961e1c29b88b9105603e451c8be5099a2354596cc31071e2b7c46588e311ca053c5e289b8964b3964439498590e60d4c65f898510ba26545b44985964a237c4718873197e0d4c3c38adf11962c4442282a911ca053c5e289c31aae199c66c89bd03b6354c50887dd130a03147074b2192e625145904b2590e60d4c65f8973164339a400c478795be232c471878711c92b7e4718adf0d8a239256fc8e3178a2c44422887311c61bb43758d571b96158432386551a1e377446f89bd15be0d4c65f8cbd12aa0cf4357832914d2090426d8ebd163714142038b178c6e07ea56fc8e310e61bac3768dcb0caa2c446ab8561108a237c6ee89bd042e0c1c322864715be23943ee861f073e33a425985030c4e282c1958120962b140c3134b1190e60d444a28e1d06792c264d18eff01592b7e4068b6111552b4e6e584d893af19544eb4acf8446373a562c5111d91070e09b81330386293254dca9b11260de255ec1210366069c1de4ab5920e0de254ec2ab0d0d2a6e1968d5c952f125439e4a95890e2cba105c32d0536082a381c3170e052a4e1548664951b129426e4a0b896618743584007800e282a408c0071021))) (q (q (ReplayFast.packedGroup 6 0x307446889251f022212618c1a9186130760bc82ef92de1baa0bcc925110a0bbc468865d0cc2196446688690a3e1b243768d9b0a6e15744138c931012071447b85af0b56125c6508b9702f230744204ca198060c7423b871f07221eec520858a99270d4c4ca8ca082f3300c5018bb904321cdc0bc80f10e290bbe177865f0cae21a411c8925110a1afc53188410dba0e0c41386db19260cf45e4853701be0ea451b8ab10d461aa43eb88b70a5e1bfc4694ca38d5a0cac1948b250fad32864068c9f997e1f5a177c8d305de20241a98193142a0e7418783b885df234c46686d71782249444286bf024e0bbc106822b0586210478189d50a6e1b7406f8383104e28444f281e103a20ea4467854b193e090c1368c03172e2dda177c925110a1afc17783b19cbe209a177c12711a624944428c0305de064c50881d10ed90bbe49288850d7e1b6c29b88d3119a1b5c5e083511082037c4f281e1076207441d488cf0a9632843ee8c9f0cc60bbc23982c699432c3c2ea866f16ed327e30f879f0c461a9438084510942166c64ac4050c6d324e1a98ebb03b60b0c1e04bc18886113c3314a918c3a1014548492591a62494193839b050f1b4437f828706ed26de0eb81e9015924965e088d3124a32544db8c9e924b1be4368832706f214bc0d885810de624946494c9f8da20c9c1bc852f0362324c2c08925864e1db44928aa7052228544f280ad1012209c49381e8992b14bc36881b107363e442cd876d03d22a9a649c8d10dd6355c32c886892cf25bc4b34c7f8116284a639c13b028a14240924c138d8a1c1c3768d5718253196126805304fa33cc595821505fe0c145264c3983c20ef2618c2f10159309635a85910dfd3086034827a983b35b44374c1b90220ee40f489068b3f167c3764c138aba21a2608c1fd14d130161a9813e97ef0d4c67081451bd62962479c4b50ab623ca5fac5670ab634125f5c09d034e32824dfcd55137e062a387c91317223a2400a4333892208cc11e8229066628dc106870f0f7a20d406b805316c22ce45ed826f08360c2c0108903022600a4099470f841a308c1998a37046608f411487c10e1e28bc0e2881717ea212c4898beb1d12159400a8655138621325facf1d107221340ac803a8e1f14dc5f5884b0a8e3c744c088411072205c72181590e1d2fae4898beb17223a247ba801497d7083406b8beb103220d40e2805316c228145ed826f0616240a5f5c20d17d6308c40b4beb8922244c0e289a7145e14dc3778b910cb617e43468015060e27744204bdd864e1b2c76f898b17af333c1bc45bd8c3a12cc2de4bd387ba2f363c4879a92bb257402c497592ea187a5e1c86f064e3afc19d82290fae05645e0c03b11a501261fe8491189a13ac2768049095e161c48b8720976b19b42054ba581662b025cfcc051e15247e602891e89cf30142734b2d980a2cb20e1cc05038522fe60288be86e730141b94459980a11622ddcc050b752e4e6028c94970730147ad4b7d980a3cda5bdcc051ec1095e602825696ef301479f48af980a22ba5bacc051e852dce6028f6296df30145ba4b69980a3baa486cc0512192d7e6028ee2969330147494b47980a2f7259bcc051c712b0e6028ac2812f301404b4b35980a31ca186cc0506192cce6028cee964f30145b94903980a240a590cc0518611dfe602877e963b30146104805980a201225ecc0509792b066028ac09577301455d4b11980a2e922accc050ab12c266028b9e92a330144a8443d980a10f2389cc050e251c7e602871e8f5f30143d747a1980a1e82392cc050e491cee602873a8e6f301439b4099980a026257ccc0516651e6e602879a8e4330143904ad5980a2d7a44ccc0511312ace6028ab294a730145294a55980a2952526cc05149905e66028178925f3014497491b980a246a499cbc512652b4e0538b26955b15cc26e423f802e08fa1a1c6970686184a54dc697068628fa53ac081120d14ce2608e7b01bd14c629885330d61272e57c8bd292c308cc4b049a58ce60c04345499d86a21c244e183b907760c444d287f30e01266e24e81e9003126661cf85930e0125f61198cde92db12d42ad84d88fd714343f5494f8bb207dc4e345bd880a2662068c5c101a216f2499c56d0de1248e1188a6291cb29b426d48df8b221bea2e2c5c5119715a437648b98a26079c2e34785838a1e1203cc079002522be0ca8ac2835f158c0d741f9842607e244fc511115d21161ab8a748e07078c38145c58a1a21122cfc5691b3d14562cf85148a3b167c28e45178b3e145a2bfc59f0afd15f62cf857c8af7167c2bd451b8b3e146a251c59f0945127e2cf849e8b3b167c2ce459b8b3e166a00cc5c5003116fe2df80188b87170c00c45c18b8200622dec5bd0031171e2e3801883cb079400c41e983d200620e9c1d30031075e0eb80188b1b163400c455f8abe00622aec55d0031156e2ad801883cf079c00c45b78b6e0062280c5010031142628480188a0f141c00c45138a2600622dcc5b90031127624e80188b6b16d400c45b38b6600622c9c5930031163e2c780188b23164400c45678ace00622b7c56f003115b62b680188937126c00c456b8ad600620efc1df003115c62b880188b6316c400c450f8a1e00622b4c56900311c1e38380188e171c2c00c41e183c20062286c50d003122262378c1c90e7) (ReplayFast.packedGroup 6 0x219443d84b30a021d345fa84d6944f011c5e7826f060600ac6d442df8226043c3908a4d0f220b7a503c8dd0d66213431888b300a609c418183070e7a21944f98bc512cd24064b989451cd5030606380c10861070e12381c315f203c409a81bd1205226e4cf8eb9068e042c48047e18e6e1dfc5a4415f865e2ad40af80ac89a303f41ed84d11c691e9e56e8bb90db61a3c2f48e3506df0f5c486436d942a051215cc26f17b6240a15bc997056e11142278e4f0f860a6404382b911350ade15b89971a3629bc0bf81590fc21f0c15cc23710f50ade3d38a6f056e11bc68285290a4e289c53a8184856f1e9c53782b706da241c15c8a06856f0dbc3d3837505760ada3d3c15d1486341215bc2b70f4e0612521c99702b20dc43e14a358aea158c6824a07932e281c16782c9010e0a643e18dd11a09059e4b781670dd5271610c8b5a8a8b25145cd89950f850da611c865d138a28dc5588cd0825f305c097826d0422357c48b8a3508721c842a28b9502560da41a645458d1a3a14343412f946a10e460b830304d62e5c521812f172a15145c78b76825f04ac0978b6f06960d342d581a3166928d621c8c1717b628d4138821106062dc65268c6d0e6d10e60268f4884cf091c60b8af916e210ec21c8b9704ca099c3438bdb026603cc1524b718492091c52189030e46070459385ab1cf216144864a43895603cc5db8b95171e254251acbdb04e609bc181830b048e2934634890292bf1abc195895e92fb1594709436f920e02041cb89e507321db40c2836f02ba28d468249218c5e261a470cba10f09232607c88eb12261bac3768d570caa14dc6828a390f0a15723cecd7b13a91ace1a88cda8aa70f442f48d3d0bde2f2c34a85cf004e03d426587230a82154c3d045bb86aa25f22cfc5690dd101e6136824308a10116185804504e501c603c85bb00e221642cf88d112261bb46ab86eb0a6e195466588690a3e232441387a310120714359835110820c1c12685ab0baa05440d1834c8d67234c2cf88d10b76244c375865500f21bb46ab886912aa1b922cfc5bb00e221642cf884104660d444f188e08b3f01c442c830700f23c741268921110901e62dd807100f21acc2cf88d110b22f0c47041df83be02b22cfc1691226167a359c0790b76234c3ce88d10d66270a3cec8d30c3e209c0388859070a1b7435f88850736004a359c6551825107648986ec80f316ec03888590d66210420e88d116f2229c2ec830703ee3c7444283270d0e19b446986b70c3e0e6c03c441d8d6621040388859060e10742dd89130dd62dc40fb85d90d1a1a1c243866d148631f421b85f907da1e7263ec043083e31f41394a4388da290c21a4bbb922633da470cf1d11091ace35985ba9193159437646b38d66229c1a8823319460ce2359c23303ee185c300840d09222ca4018835111921a3220ec5bb0d661074202851d0f470d4c28bc97319b110760fb84070a2e176420e8601045208f464f46b38b761e8c42086b30a2e238428a46b38b761e8c4208233001607dc30b860108d6187420586450d6621a45dd8ca31cb614723d1c5bb00e2216418387a319ca142c5b8ca85114d1e8e2dd807110b20c1c13185150bb2234c5b887a299cb07dc28e85d916e21ada66cc9451cd21f5a669c9130dd523860fb823306aa2c944708cdf04b21f5a667c5c90941332e2ae856d10d133260578b5e997317042318018995f15b43744ca1849a33c24bcc24307f612823f6c18f12f516ee46685bb110a32843068840834b0d4419383b9077625ec3f681a50da60dd44f189791f0532a61cd8c1c994301c442c87ad937a0c1c10b89190d1a1a1c1398bed0c7e17bc248848f00461eb22ddc5bb1861324e1cf89a312f607a41e04c3190820d4470d45bb919a16ec6184c7f829605344864c3180e2246442c4c1d86a20ee41dd81d712f5246610b830704e617bc3468c9b0046104c48c45bb8b760d6c038885911a6253478e88d300e23074468494d86a6076c75d8a1107760e7c4d1897b018a247470745bb919a01c442c88091862209c78e88d1129a234c4b788d91386355c29b86670b5616bc3228581092e1c044d181dd0b75253603888591862209c4048f1d11a207240dd88cd00e2234c4b788d91386355c2b286670c8a16ec3ee83bd0e023e444ce8ad30b3516ee0388859071e0e7c2dd884112f62532618c16900e2216478e88d111a630764b788d91386284e6ab89258cce113c2be48bd847219da23ac38318bd119e0fb8677117a180a1d8c1d703d21db44d183b8851f164427a40bf859e0b240618c3080e330744688925110a1afc0bc86dd0706209c038884104560d44455831318520b2461883c080e324944428c1d11a21afc36e8383104e1b6c29b81790762280c233847503c2076c467854b1012300c41381db101207844f28071059e0b2c11b822505261f5c0c5815b10d101c64138071010e02fc4a88a1305920a3c5e487d69427083411c8b97119911d61e0835301bd119e18789e501be3aec1608a12876330744688925110a1afc1d8847508c6119c2438179183a23442298925110a284c4048c030d1a0bf4503820d047208ac4668841031a2e5c0f088cf16ed11d60bc8c1d11a2249464988270116221435f86db0a6e11d463f83cb1942281c187831313ca037c4204ca1841a08e42f788cc9927)) (q (ReplayFast.packedGroup 6 0x179e40c84c10a6e151c0f0871101bd131e0fb86b90d7e2194428861f064e00ec358833b01da2a020c1c76f106a130c3be820d004e084452984c9098e0f5c2f38a31122e0cf41a987fb01f22da40c1869a96d31aec35e879a94a7130c3be8027041a32d4265855116d228c60798ebb0ff51df62f784c309923c0a246c76f106a130c12684c50f2612342e585e913aa130c3b78835049a13143c9848d0422245c3be820d161e172c2638a2913de0d2c34d819f05ca1afc1ca4a2986360cea3c9c01f004e09ba262c3211acd123642f84c50ede20d412684c314a628c44f7834b033e30f426584a50d2a129c49d861310b60b941fd8a291eae1d243c9873b07fe12347144c3d87961d4461e8c7586a61fea518c4c51461294e42f84c50ede20d412684c314a60f2c3a883530ff603e461e834b0d26060e0c186de987b093408381130256216c137820d06761ab435186af064e180442884f90d7e2bcc614c59110c92c064c6885094a713143b78835049a130c3a984cb14a6129434c84a70c260d2c42d83fb14521fec1a987509453041c1268129025609bc106833b0d4613fc2c0886518ea1642262c4c30a6e132426285510a8e155429f881903c228a442f87510e220d4c42887fb063a1afc07d80f314a61a6a3b7c4c306a2303442f8d490992351c2f74183863a0c7c0c144c395ce130c3b7884f10ca2ab61a8870b1952307442889a3070630a440c49618d0e2ab4342476f909e130c531820d13da2582388c84f10320c9c53e84f3067514ce1068ba6898720d452785470aaa206426187fb03c214cc1ad8c3d18a22c041c387750ede32dc08789b502660d24023831f06421c4265bcb7b0e761a3464d80bb026d30f652785550a8e1544008843d0eee0d6c4278387064e1b7443286b907361c2c1438c250b022c1c42d44c3906a293c2aa88190a8e154429b801103b6335c42f8d3d1aea32dc5dc88550986213c2898d010f36243461e8187028e038c0838c049a032e5c1068eba99af213c65f84f31d7530f634c831f06423e142674b1992261da2589c5131bd12bfe4ea885e85eb12cc28182f4955b02f41864905978a232a44ec6c5119521862808c3c8feb213c40c8a6115fe13ca3a7c13914c1167635386c70d9229b45568b4289e708a43a742598bbe0962236c5dd12410c962b5850d18210bd620286270b3a24e209ccd53064e06bc3fa846d05ea08a411e87bd096e056444e89bf027215ac2ba851b168613cc58942f5835e0c9c106885f05ea12cc4ea861d0c9e2d0c2ba83248c9f097c79c42f58fea215442f8d53064e216c17a88650c9e32841fe883518de0d543fd464f8da206bc30f88610c5a3c245a18a691da117de52087fa85eb1fd443284b71d3627c435386ab080e216c42f8855064e328417a446d920a1fd40d78327046608a411e88350f7a12dc0ac84d909b6378444e8edf163217dc7678dd9020e34741be864f1afa1874203846c920b1fd442a8327041a217c67086ab0d4e12dc25989f11d36101c43280a105eb241410082f51b0125d60f0818c8feb08343fa8cd714ae318c42f83cb12ea219266bc50310b614443fd87f510ca044c30f8d7d073637d474d47f58fea140c68388648feb335c0d78327041a295c4328d130ad61fd41e584db09663402689c3270736304266bccd710c9304626c8b2309be12dc608837699af0c9c3688cd707361bf477683769a0f06bc193850d1a030e6c0fe4cd7864e06bc6898d531a0214341d581fd8da20de41bb815503fa166c66b4d01864e06bc6898d011bea341a689c4b31ab221845a14d078da20c9c680837906ee05540fe8a6914fe137c3828ca30ad534061d58d528b3b06d42ce4cf7863a2142677c9130dd61bb42b28ceb8caa3ac2643c3fd1d9a13ac05487af0222321a674c2650d0d12c66c986da81c3038408984b099cf10dc2818170936314044d84ce584be194a66dc5310a691c1e38386ec99b315742e14bb7880e12825d4cbb7175233463d78c86829b05340a489509947149c2cd446189be118404e80cd027a24dc0db8124851f140425986b5051d1e1e3178786993f12dc1e3482b893a02b20f2c1e5093a00620d4c6b50b22170406886fb035219e405642598bc209644154c7d806600d469c4c6d864e1c6440b4c69863e2432609c945102e26cc74e8a6295af144c56b416182c20dd2236c1f708da102c6c08d0097eb12bc08a84e89787289c56185aa974b354c40e4ba39aa620e25b7c3531b192d6e1888a14964b0d4c1a887f894eb08d45924a27944e16aa537c1f70bf90d0634c834109d1290e03585110289289e05d85a68fc326543f04a0783ae25ec1dc497782622e9409947e1928a2e6c3e7478d865636fa3a6c113021e289c43d88b300a60c0c185873d0e4a1cdc3a6878d149a267c13781f3042223ac3f08a07082e1064478848b0d7e1b6c4bb83e08e9b289c459874d138a23aa513c8b300a6098c126803f04fa33cc21c820d06060c1c4328a43021e289c392801b043200ac475841b1cee122c34186110b9217443008b291da61e82521c133026a009c1268d5f16ea35f40ca87e0944f22cc131803f049a21ec1818a4d04fa0c1c43285d300a6083410888eb0c221a0c20d83cb0c021ab451b46898cea1a223a6c11311ba011c0878a2704923d7c20b89f307962e8c1e9830711a6) (q (ReplayFast.packedGroup 6 0x14d43588c6307d2338c42f429d909e110c3328861110214dc286885b1056218c38085810b2616d414e80ad133a1fec0898ca50dbd26761a98de8853b1bf434f8653053a2c02440c50d0fb222044b6c6a109b12186286896d10c123ce0eb8797077121862868b4314da159c26f4665909e20ac431840d09821994430885f11e6299c428832700760a1c297c52f0362166a479c84f0982206406d8a5690c3172c4ea86e3119e17a42a58f5516f91996427882b10c6187c37f86dd10c21afc297803b10a1110e427882b10c619944798f0d0cd2243c221884f10c21bfc35089ac921f0fa428684de91e7213c415866507d2218c22786450dfa1c04430850d11c6297a430c59b036200ec4858850905723644e186c51196355c2b08b430c8e1914429882b0c6a1f72429c6b509661ac429a83eb17f120ae1cf838f138623642b086c51aae2d0c325844710a20c7432288cb10b6328c37d86a3197a17da31ac8d90d8a1fd47c8899d0e02328c04e81ab0c691fd6053839d1f22328c38047d9936e17042e3859310550bd630e82f48b8b2f142e247bd98b21b723a7c169109e1fd41c7874e8c7b1434479463b8c7a18ea3b7c47b1e511d96675855d08391d86307890c8e0f19b45fe459d9c9609c21eec3dd0052008c09b44b18ae21bb21f1c5710e0d0e9e42c89a9109e136435084b709662a044f88e9b10b6217c0ec8855080e328458b41d990b204e40ec88630aee30dc2ce86ef09be136423583eb096e35547918dda83b321644278a5710be083409c88510d7e12c42f74139909e0c9c530820d0272295c1c7885f182214dc2bb81d881b7216442781690a06219406d885114c2341c36887f5041a2bfc30f40db90b214340a987fb0a06216c089884f081a0c74601834b01b60cec5318329065620d43de8c5b00361d8448184af11fd036e42c850d02a61fec281885b10ca36cc4318113063a0d2c121884f081a05a406d84b706561c6441a891d049a0fa43ed85d903ee137478689c681b7044c18e83490722300c35f884f1d36316c3b0873b11fe13b43a186db0d2a168c06d4325864a0cec52d832906560fac3de432594ae0e3c0a987fb0eca04e41a883a70756214441a891d063a2af44f78a4110b612cc31341ff909e07840c188590a1a15ac26f8c0f09b20f8c19d8ddb02720e3c19241539666054a0eccf0310c5054e3b781db03fe09ac26f885507d60f8c0ec81528edf076c0ff81450ac615d45a18d29109d07fe2828b33109e07fc75d8945066e18cc5b78e9b01ce098c56941ff83b6213c75d83531aa625140ff83368ecb0e3c4a28337027207fe70781ff00661ef231ac9a3121d18ce0ed8353197e3aec09d8337005e07fc3de45898d0a0b64186433f90320c6c18e884f10a21c6419d8835041a04e4029833f04dd12360e08bc682ef05dc529886304d61fec246885f0922233c542868505b2162441a805317720c2c5ed841b0e4a1cdc1ea83cf0f421c545cb82651abd16265298863091a217c0bb826b081a0d445228d4909b213742a5851b079613843b7445b93660d44531894514d1070e09a8133063a300c501834b158203dc0e1417794a6218c13587fb091a217c26086330c6a1a5c34a85cb0b9a31240bb89b110b505de0898a410b120d2c27481a302ee0b8422b8e6f08b6106c0278e5d0e231d9439046358c66213c529886304d61fec246885f098217ac2f4820d07960f3c430885b022616240bb86bb151a28a434d45898d7a12b478986da82ef044c3d787b70b121b6c0bb85588b13044c34986910b1118ce529886304d61fec246885f18a21b74349868f0d221af42f483cb079e21843d7885b0f6e044c2c4ca4109d2068c2c4417782ee05d4098448d8c6a36e424688648a6b0ca474a44d582263222246c3f312e2135429a861f0e16123229ac26b0ff625c4280885b0d9e12d42c785350e22224c428831d0c651c4613587fb0bba373418d863394820e3c38586fe89ab1b3c1e5826b081a146c35a87111da909ae0db885b14a6218c1358b830a1e124443286330fb20f2c1f984d51b72105420d86cf07fa010c0fb861f1b9a214c4288a67103226fc0ed8bbf01d62254599c353109d1f6631a826a8c6706dc42d8b830a1e2194248826b081a101c31986358c4a137425b8b328c670f2c20a83fd0fb218cc30f85f10c2e080431a4b8384d6303c49b84d91667213c457ca81067509ae42f826b0a1e137c1e585ef0a1e303c106833b109d09ae0db885b14a6218c599812709222a14467868505b209ac21ecc5714622f2c2a5843c84d712443428a8505b222fc46783cf04d617343e5c675087b10f43e5426b879e0f542488685150a0b642f5820d04d62e0c62285a71c4222bc0ba811715852e0e2718b83061620d4531884e9707161c23d87370d763b9a457c491188a13a42d38e2102ea1a64457834884d7124434282d90832326c13580550e4e026408b8e149667172c67883fd0bd2094430783cb09be2e0c28784eb14f604545994a8f8e1221922f8c5f30be22ed43424a5391b22192518c5e91796172c33a477d8b0202a23b7cc570bd2124429d8bcb0b9610543cd879108051c461fd8d0c8bcf159c2ad8b42898f2a3c5a144c39bae216a246c5010a1e216c6eb87fa8307213c0c1885f0ede20d4261875106a61fec07c85e70306217c24684c70db5) (ReplayFast.packedGroup 6 0x7fc42781d903521fec08984f3106a316c06d88190706249c07880f70b0e240c1a6834b0efe1a5c34c899f05ca13ac3c7893b0801036e14e885b03fe2194427826b10b213dc43181a90ff60c9406d41d9909e0a7442d81ff10ca09ac42c84f710c606a43fd83251742206406dc0db03b107fe1a0886504d62164286870b09ee218c2618851073607fc4b68012868313dc43184c310a209ac42c829d10b602c42f3884f064e32f43fd811310ca1c2c1cd8aad0c921f741a0883484d709ac27bc4f7109d189e37d86fd073e166a2fbc5831e5513de432829d10b617dc1a987fb09ee1c2441544f790b210a4432870909ee2e2440c45f79aa60cf43a883370d521abc29a802f0bee1fec75e844312ae219438488d9129a284a2fbc75109e60cf448e8337065229a441a86af06360a7442d840d02263d1442c8a530696158426d85730486093443287db168513ce13183511d52298a174c90306950a7614e850310b2142c3fd82e90306218c42784c7951e13da174c865053a140c42c850b0ff620640c188630a0e138438486c5138623642798d570bca249214ec29d10b20ba413544c381620e0c0ff881885d30a7442c8651098e206417487fb01f2130c25286a718aa1bb2261c65112de0a7442c84e10ca2131c40c82e90ff613cc2fb85cb0bd608342618835109e216440c80f906a210a43768d57066a07142be86a30262149c54145f7898620d4174884f080a18741a8895f066d130e2708651053a2164263881905d21fec27980f9081a130c4278429038a1c5c09884a5126513ce42f87850ec90ba642783530ca20ba41e083b903c6268c43242e98c4e21444278cbf1d763a6c279826306a60c742fb865115a627bc30e84050c660ba4250879705da37540a246338d4a097c3758d570ccd189e32880070d96131c3288627083a1bac6758a9110ca1ad437246278d96213c3758d571e5a342a2fbc4c7053a19442fb40078fa22d6c00345f792de0e3c4dc8864898f194414e884f09ee1fec1a981db1bf218ca14ec1d9098e0a7442744c79032194405884c710a20e0c431884f10562192263c5f70daa1b4c26345f7909e17dc01d88648bef17dc328813910c917de2598cbd1282189c3fd881909c210342fb8351106a22043ec465181622194384886303062164259899d10320e0c428884f088e00ec3688c3510a61944104889311c92676432870910c6060c0ec88589267041c31348d592f62352470c25b11a902c6058884e8273141c2c88c251336268a058c13910b202c4135c18310c502c654780b082fb072477c40b1827209ac214885909ee206407c88e102722164135842909ee206407c8933081a15240e280f912ca0f5c1ed813702fa2d4c38b80b100f61a5439885eb0e56245c108805892671794719896489ef10a442c8cef10be294c29b85650af22d0c27b88551c66287451786f189223aca27bccef10be1b1c37586470c8a103437884f712660e3c4ce46f199de217c26189d51af620d227bc11310b6043c30e84050d6e12842ef8243025e20d2214c859178a1d9442f842910aa2894106855310320cec2b886a90dd910a63b2885f178a216420684290de2041c089885b0a0e101461484f68de31d9442f86f1178a10342148933071e294c237855d168626763ee886492670d2418d8b4115d110a62e584c3106a0d4460e838f13aa17a4106802b066a0c6c1a48347021610a2378cbc512661bc4375855d0d8e2d0a3b2cbc50eca334a261cc17161e21843368113160e35f42c0838f0e022192135c7fb027221640bb8353066e14d4030826b0887144c0f3814484d704e43fd8957197e3aec27983531aa63cb443288d90e122534237857c82ef32fc75d84f310be083451288548273213c09c885502ee09ac43184430aee20642618957938621923a7c1c5145d199625983530a0a1d4472b44c38a6e124437385af0d1a06ec0e282fd18ea0f02221c26b14a6218a135c6dd0d721afc428813910aa05dc248884f03521fec66e88190e9e298442f820d13d906a60a9881914ce2e2c428417782722154427817712ae218c0d485370dbe1ae435f886510a20e6c19384c30cc906a6427813910aa05dc4ab886304d61fec22188650e16130c192885b0a0206a2261c70b0fba30942614957978a15a436386ec82ef179c0bb4341849a35f42c0834092a7254c1a0c341069522060e28a0510c309345878b671abe0ffc3c7889b0e2a267c172821106960b5416f4665997a1fea0ecc84f053a13040ec833a827304e443242f5986e0bd209cc84f02721fec1a985110bef0cdc14ec6af186a14d209cc1390bee214209cc665053a1c24431840d109e04e440c8b2d0fb3295c42f4665853a1c24431870b18a23184260850310b6044c19280db1032153c0e28927139a16bc2c38a4106960b8423b45f7853a1c244858862864b0e3c1cd8cf714810a76427882b10c60a741c7839b1346214418e86bf0cca0c9428185110bee216a192c84f14ca20640ee832486db0d4c033836c8ccb213c4158863053a0e6c42886bf073a143462587d8853b213c415886308860a72326c56709ad110e35c86dc853b213c14e86b50966140c7c888530dfe19342ca88e4853b213c41588630cca218444085370ad60a7435084b70dfe255c01d8b00853b19944278861053a19343ee850d186a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22ba204c399102624ec34b824d0c2a17442e98695161e203c27084090c4e12cc62485370a76152c3d7874509ba3d5c1f980d7100218b61948d3a82031e4c262873f0201189e404851d0a8e13342068793098a2d3a204c24d0c2a0fec49d86970696041c587880f102a1ad44af84fb097622ba1ccc0c10d460e64204880f0c372d044ea44098cda205406080fd0e12330435a863510160e3c1cd870d063a1ffa1cccb0f101e205466082a793220282060c0c10c8e189c1cc865b054d0e6606086470c4e379432a82a793862052060c64717a21c1c2b287f70ac220242948527089e24cc3758399101e1b9440a8adb0df61e7c79689a3062a154c40180c106560ca440082a7046e01fc16340c18d6218b42e484090c360a9c2f48d6307960302383c52d00762052323c8d91029189e3138bd1064e24cc77a87071029189e4078bd11266355c6f28d0f01421bac323864501fa2054313878d127a26cc3fc8217060e26f4136824310c524f640089331aae379468780a10dd6191407e88150dfa1fd44d1897712da130449e87ad0ff125de4f28f348dcb24cc37686e510290e6640a89330dda355c5dd8de50a52149c07e86e50df60e640fb866d06560ca440088e5059a200a4b6c6ed1aae15f24a6c70b1299255e3fc893d86a225147468a6292671b1440a49259a1e38121f1c405199d03f649e80a1178a25bc40a87fd12661bac37688cb07c6203c29b892510121fdc32280fd0ff22c944a6cc93183903f610b83071c7a26f4401861f02721bec4058581147209b407e82471e5524f65e2896f102a252432c89250dd924e64db8be2926710745dd89258aba15b46f248e784720282472c23d0bb227e23c6c6c50f1922f61eb8a89181122364ca80a090cb2eac05040ed81da137216cc68d05b21a123b4c55b16a108be317822f11190e6630f86c50ed105861cc8160806b08ec301803519fd106628481e709662fda20ac41919321052431c25f0c3a19142508c9508a10f6612480f914763bc45a9890307b2254242fc6c70c8a1baa42dc55d1bc519362868de314da193242cc11318d6398a42ac55f10310bd628182f490a722f40504227844e02822ebcd1111061abc25b84b508de175a428c017001a00541e2484f849a271421c8bb9149a0c0c3398686906b08bc050482b93420982220c441089615ea40cc8190ada2f6240ccbef0ae220923fdcf1d10f11f6e23b86848fb31744676473383ce1c2c1df4025919e314436e86e30d22152c3d087330f021f441ca809305ae00923e8c5871c4d1e9e26d84d9079614dc62b40ff947228ac01480fe8ee3305c60485550a7e243407989b512ed1d962a586da8e1f37bc05047078da20e6c37e4253849a24ec49685d3149901261fe8c2b18f2044c1288253009104461fe860f194e11ec08846c996921cda332c05315f62a5c20d465194621a1a324c7910e4117e636d86bd0f4d179e2a38b53119e1e9a29cca2f115114d64e189b31ada23642378c0d14c60cdc118832b089a199a299c3c30c0114861a981e7178a0eea04bc5cb07a20f5c04b44f786a2098c60944c79e3a0282261c263103626cc1a889451d3a0cf2256c6ed1a1e215a05dcbcd07c1013e0278419017604d208bc917022e1c82088c3fd015213b4256811112a1124e280893888db18ec3d7445b8b5e14842d644298a72132a1d3c2e51d15077e0e981de84d70cac22640b1816209aa1a0c30913a50cfe35386c70d9229b426e4325844611b214ec7ad109909ae5f4817683ff1c1c1de417780e221ba058cdb3014202c443d8913127a15dc5c88e891ee605dc6aa8db90bf2056c19d8329107502c66d980b1109a1eb447541d9842e308a058cdb30aee21ec22d80b082ef15dc7b98b9113ba13743878017078d036e3658913111502c626e8625096e27c419d40a181b602c4050884f098e02c40508db310c9054e5e28c3881b71fec06d80a102a621640bb884e816302c443141838da60cb479840b18142036c42a818310b2054c3fd8169109e13cc41a8053067e076405881e10ad6063463e8535067608341d38b610a02216c0898c85026a02e456040b18306216442780b101b621540c18859014213cc41a81530ff6014c5ed81d902d20cfc248841b005207fc42f83cf150a233c3428bb90616254415280dd0c7507fe06d88550306216405081530ff61d44199833b14c214d442886bf100d02c605081530ff6036c42a80b1109e13cc41a805317b607640b48b630266044c39b8771070e124459c88e70836008401f83cb00560834526833b04221ab4300885e83b30284279883502a61fec06d88551406092442881a99cca2e9a050c81901b6215405088590306218c42781770ff610a42a4874e814320640d4886303b202843fd8a5301b6215429b874f0ad1028606d8855106a213c65e83531d76255433286ad0ea20834203885f0c6e02840fd41d989e6213a0d4c84f035213cc41a41a98162213c1c18851064e32f43fd80db10aa06a40ec8d37020e044c19d885b041a12cc28089bb04fa136c670858d0c3a3b3c6ec41d98162036c42a884f070621441938cbd0ff606a402981d90266041c089885b0966140461489ba83b3014c07b816f067604d41068af9174d06a60298a1917b6337407880f709260cec481853281b702c4206829d10b613dc431826b10b2) (ReplayFast.packedGroup 6 0x2ce56180b3017209c205ec1ab049a033418e89ef07260e3c1a58a0306b600043368263017a1c042c08475037604b4138868309a6169c36b86c50a6e27047c88da30a4902f6066824d063a0d2c089810713de0e4c1c78a0306b6000433685d10b02182435a8df70e0a1a9c362896b09fe13e41fd809b0c262d9c20685030d2a174c09480bd009a011c16f40bd826e10e405e4129837604a409685a301be1334137857b119a083444446098e12236c33784390d7e1cdc3b288cf0f5d1746066824d03560c744f78393071e0d2c501835b00021c2423a84d3800209340dd81c9025a09c4137820d06f70bf4131866f060e1a0c05085a70a6e037c26784c706f5133e41888cf0a96208a263cc1915622f2441d4475849a10e42d68c450d060e665e782de83570334533831d13de0e4c126834b140600040d58475102506ae26380cd063a27bc1c780010cda1b143848f910e0216040d581c50b5614dc46c41ab84c60e643768359194606ac1dd44c7819a0c744f78393049a0d2c5018001102a11d60e28a05038a0934337843911ee0b7c4a8849108b5033618e89ef07260e3c126834b14060d6c000866d04c600c40668475098e20544788bc512de21ec37688cb1aae14dc2ae80711a0a03e431c8be51762134c46483d7118d131e18e834b0e161c042c884cf0b1e164418e834b140603f43628d5f0226270c3768d570b6a36f41de865905fa139c050447588ea1c2c38085910a4a131c267cf111025131e0f085711b66270223ac8f110662f144b78d9d03c2252c4e0436f8ba20282066c031063a27bc1c780cd11e2148443d40cd863a27bc1c780010cda0934018870b0e0216441a58107019a16040f3836f11b621e4750835311621ccc28982fd187d0dbe126831d0696041c01889ef071e0004336870b0e02163c06685910b021b142908871022a129c31d8c410c121a6c36186eb170e21d44ea825504220dbc2f440cd83ce1c2c0bb850f180a227443c4031863a09344f786bf098e11d42678e5f063a0d2c08382630e1605dc0f3850f0062301440d40318a1e15ac2e384df027a109c066803100dd133e1c78f81099d11d6263831d13de0e4c126834b14060d6c0008627102a234c31a8833198611d462884390902231a31ac11311ba09342b5884f11d619f43a68cf31165189e126831d069627bc1c786bf0cda3c740508e5f0c29131e35f831d13de0e4c1c7824d0696280c000866d126a131c6048f1d01421854000866f049a205421c88c70952004434d85d30179185638587010b22164c3b68c390a4b1fdc0898828898f0c744f7838f000219b4292861503ce1c2c01a84c68c2b079c38587010b26174436b87fb014117463b683bc8a4b24d418e89ef071e0934267c83309330fe443d4409871e2ffc447438d8d2e174c5ce403586a6064a000cc91000200d434382fd03ce0e3c1de83b70e160d4c43d435f86be1e8c437435f8a260fa431e86031e5e0a9c75b42d79ee20282153c35314b22a0426d4239979e09c448b8c970e4105d646285ac806b264401a893b0ba2174c34a868f19220934496819f0c2a2c3c000812704720454272817504da2f3c461417585ae0c2c5bd8ab30eea0d7c0ba8477119e149429e838c82eb169c2d68175158508e611c82d706161c943ca82cd07fd08e6539868b07fe125c3ca872f0b3900d649d868f0dba094c49d85c9049a00041538353197e25cc01a8e69103d00d6147835312e632fc01a8d4704d900d617e8307014208e401a83c30c050a9e1298879051e270c43d428f8cba0a9a129cb0f04a623a46488001071e093443a83f9105a299c14743f99d762dbc1068bae87cf0f9c1fc4253961e21d4587825311d50a3e5c5888a84a732441c781cd0001087e1938e871aae1bac5558ae11bc50736362870911b20d4c1dd83b9142a07543cb87f482a7141425986b5128e344404d40018002054c12681131259054e000824d0872054c13181cd127624b4206805319e609f42e485d1021e319401f8303041a0284129801b0056106c2458b290c0239dc7698950839b093421c8d5f1276185449685d3043e0ffc08783030c91054e00081cd049a054c6af892d1276185421c8113021e174c10f83030e42094c3c8804707fe19ac1374153961e23a449d824d0c2a174c34b824d1abe0d2c089821f049a1a5c1a58d6f071e174c5e282fd06060c2c5268153077a20b40dd8a04839b0004126828f1abe24ec49686150872174c089810f043e0c0c5bd8721149a1d643c880470f260ffc1378a170056291c0e6817518910a3e4f5893a843f33cc5e78b4e817b04ac0948793183e0b5c52640018ffa09341cc8813161e24ec34b89ef069618540cf83fb0812000440480bd10060ff4405828f102902f62068c490d0a1a1c22b80bd05ae126439287aa80031a5c4f7824d0696067c2e885d30d2a00043138802800309341fe8001099a1e4c2628b9c80030ff44f7824d0696067c29f85510f5e1c4c3a2875d1eae000406c84cf0822279c138821f05ae0c144a846278d2e0d2c2068c490a7e15443d7878f07fe04544868b77179d10261cc881312761a5c4f7824d0696067c30a85d30d2a1a3c587880f0812202c5c9811509ca200c31388090a8e133457585ab144e1e4c6c889170ead189e1f48627096e365426e462787d2312429b84dd0c4a)) (q (ReplayFast.packedGroup 6 0x2f405044c7898e028230ac615014100d601a80a086bf0d7c0504823924a0282117c22f01410aa675b80a083fb0aa40fe481185523cb2058c2a9016118ce1548632901b33fc05044ad895a02821d8c3b101410ade15b80a08ff70aa45f547f585522f723f0ce7301411f5660d80a08f571f8405045458a8a02823cbcdf101410e2e1c580a082f305e4050416782ce02821b4c369014102fe05f80a08f1b38ec050478b973602823bdc80d01411db675680a08eb3265c050428d851a02823abc8ab014108fe154823e86c30d84050474d8faa02822ffc5ff014106be15481ae8e8f343c050401d803a02823a2c8110141004e15480128e7f0aa4786437186e20282399c2a912391cbe73b80a08e1b27d405047079d6a0282372cdaf01411a6e6bf80a08cd722dc0504669946e0282333cd5b0141198669280a08cbf2b8c050465d8552262a0b1c2a902c5196653580a08caf3304050464998860282323c2a915e118ee4f080a08327064c050463596fe0282313cb1f014118263b680a0875b0eb405045d395b202822e8c2a914fd16b655880a08b4725a405040818102028203fc07f01410a4e14980a0857f0afc05042bb85760282160c2c101410c3e18780a0811f0aa404742998532028214bc2970141145e1548668858b0b1405042c38586028227cc659014113be32b80a0857b0af405044e78552199a043c08701410a5614a80a086270c4c050424185520902046c2a901190c66154831885470aa415142a185520a82165c2cb0141022e04580a089a7197c05044b18cc20282164c2c901410b3e16780a089331974050422d845a0282112c225014108de11b80a0847708ec050422b8456028218ac315014111d609c8630869b133434a8b84860b1ad446f42ff978a12c216fc6cb06ed0b560268be6842b09346af834b063e11d463588b50e29083e1268d5f00020bfc107826f05aa2fb402382df1afa0d2c4cf8474841f09346af8215041e1c543c783051ade0d34309811307fd0c16107824d1abe085438a82e508ea0d2c0878a4d060a139a23ac2e50ef61e3c34b831d0c260ffc58381a307290bfe126805304fa31946798b2b042a35f418282ff122e365c390446d81e629c209cc70b027110060898f45150e0c7c190840110b21e3c53b80470e2904e630f85910a0e1014494813888b714242e0441f85f213ba1fcc78b0f750e6628085910b810dee11989e2858f259c05042918522028211cc27704f201ac05141cd858e02820d5c3c309b505060728125013a2ad2094c3530a2e32fc4b982a707e60f0a05cc31d049a280c4f7838f0726033405a80b902020504094815307f22fec43c415397f620c20a0c127000219b436287090e02160466a8bc28253033405a80b90202093418e89ef071e00040a083f910de054c4358b931c3204a20a9c24d063a0d2c4f7838f07f2076c5018393024e02cc08389ab008609c443c86bf061611d20a0c24d063a0d2c083882710360d4c0a08829172620844ac804300c209bc1068cdf06720ca43e741418d6a141425989470282136c20f809a8253093418e89ef071e0fe4438886f0d6a093418e834b020e12cc0a98c7b0b9621d2080c31d13de033405a8a6701720e3c000866d020221e40e681aa820302d41a9824d063a0d2c4f780cd02021524083838f00020cf4506820d037604a413641cd8472073405e423990f22eb436287011a1e355c77b4101817202d4066831d13de0e3c08086c504720734384886f1a1e355c76b86ec8473033405a80b9020206ae05080b90d8a02d412680cd063a27bc1c7834b1406000433681cd0e121c047c8858110e2045445d8393042a083c48b8239060a12f2080ca67049a0c741a5810710f223441a980bd014223f4106821711d2054c4ed88db0a222e4c45840bd86a62e6c5588cbf103d02e605a80b9106602f412688d3063a27bc093834b020e0e3c501887b06a632f42a28cbf0d5e0ca40508a0d067a29a40dd820d09ba09b45ae8537060a040448d40bd849a02e4419831d13de02d409380cd07260d2c501854910f60d4c2a280a1017a04b651c8b95099a39543a487470e761ee42c58a26817b02d41a9824d019a0c741a5810713de0e3c3c984c5141a0cf40dd820d04da2d7471740b9849a0c744f780b5071e126205ac24d019a0c744f78393071e0d2c5018001016a205405e88f1025a02e4070c11302ea16bc22d87b90f6e152c2a380e108d904b612681bb025a09c417e8aef077902f6066824d016a205418e834b022606ac41989ef0726280c00084390e761eec05c8175025a09c413782fd0e9a0c1c106840d014221ec16f801b138a2f2447587c30cba35444e540b9849a10e43418491073102d60d5824d019a0c744f78393071e280c00080bd016602d4136820d0cda1fdc1ad87fd06760cf435186a906561bf43828799076a16047018186816b02e41268a03063a27bc1c981ab017a02cc3fb80cd0696000405a84bd0e8e0dec4048db310261afc23ac73b0f7619bc341876502ea11ec2d6437b8e4a0dea05cc24d14060c744f78393035602f405980cd06960004138830b097a1c943a380b910120dee72a863b164e04a634185ae817303340d580bd049a09c4137831d13de0004336838f0fee280c1c9820d06160d6c6d987fd06761a8c354833d0dfa1c141da858106f5) (ReplayFast.packedGroup 6 0x209c1f4850d0612136a009c2bd004a00c44138f1d103a206c1938989197a205c419870b00261b441cd8c250e8e0fa42868c62857b20cc32b8025057a207440d83b10702239c51680250cae0af440d8031104e20741d8838111be1afc0fb841509a613bc41284b5036e1ac440387ce882b00c441388df123a16b43e743b1804a195c15e836d9216207215ec70b00261b443cf87dc804b00941b68a611035009615e8821004a1b5c0188827103a1afc1d884d309de1b6c36e88250a6e3d442488a85096a1eac16c835306a21fdc40b805318062ce418580b9148e1cf41e584e10a36135a1d8c36d057a20840128031104e0ec440d87ab11be24741a987cf0fee1a7456543b1804a0ec21b6c02506d90af60128031104e0fa418482bd09b90c2601888270d5612d425b82d70f9e1e5c26984ef10490af60128031104e0fa429b82bd05ae14b436d88330d7e207419688a4857b00c441386d70a6e0c242bf85270a5a14ac20a86db10661afc40e839b11420dd438282bd122a18aa20ac031104e206c46f891d0f9d0c26184836d91ce206a184c031104e134c1f486030d5a19a440d4025804a0e0440e881b064e262465e88170fee0c1c59788cf0d0e2a1424788210cda0c1c0188827061209b46af820d16e619bc31543098486093432b81f70bb211420dbc3291b6100960188827004a20a462886dd0dc620cc35c85370d6a19f441081b70fee3c7440e839b0dae124454282d90d0a0c2433684cf0e0a07046b5402598c21794018802510421b8c5be854b0f12124416c8685082a384445f40259e3a00c4413881b054e1fdc36e8025191d0a9e1f48511131e0a9a1aac4b71501027e04f836c845f144411742658b5e16ac22a858317a508be1aa8a58842b17ac2f4821b042632c20c9c7ef09d5054e766855908ae372209cc4b3162900f6189822e806320cc1328831042a207435f86db0a6e206c46c8153006a1fdc01884c1007a20b4261881701be06ec48f882102720c747a28828806b1c2c0f38034807b206c0c987f706a600f20c9c81b11b2085440e81530e1600c426081270c2a037c26681928c2b1c2c4db879f0d5219a20a9c26502a5085646c80310c3e206c1328831064e111c14887dd0a8e085431a8614842b206c1a88353102e1fdc46c881b04ca20c434d82148fbb0e6c368870b136e1bfc3ee8aa691b3099441880311e3a207446c88330c3e004e1cd870b0025236613288311e3a206c46c881d064e151c57988cf149e2d4c35d80fb125a0d4440b8307165e2c2c247890c925b0cdc40d48d990361fdc41983530062187c13288311e3a207440d839b007a004c4168d4b0e15228e0218b548fbb164c30446cb98922e1232bc61f10650996132881a8bef17dc48642658cae17943ee826304ca1b2c36b84c1064e12c474386eb1aae24b42be88110a5a0df415e8a6090bb04bc47682668caf195c41948198e7a2ce45614657905a195c018861f04ca1c241cd80128fbb0994636881a8a6b1b044514265903a20cc362870913861bb46ab80310e121b143cf86d704ca15744db88191776191427c87dd105a130c182838f073e205c414831d1c7a290441087f711b20d4c40d42658a6e00c438486c50f3e187c260857d0a3e21742938adb015e1bec1c7866d063a14d41a38a03118a1a1c147873704ca2c244164535902e206c1a885349267160c5a6492d90623a1c3758d570aba20645dd8edc91b32c4c05647ef8342334223ec3870ef21e8201ec973197e39a43e74031807a20cc018847d1062206c57986bf174918566a4882c8763205c279881a842b179c416403d906600c423e88310a8e206c1a88353102e1fdc05a8001041e207433686d1073600ec223814705321b643378673007a1ad46fb8705104a160422985ab1d3e03360e08950807b00043fb87ef0a4a0852018c81b08fa20c438580cd06a20d4c40b87f700620004107881d0cda0e6c01e86150fde085610a8d7c819b206c066894d102d033646c87f70e160334107881d07621d1246cc70b08fa20c40f381931e3a20741cd83ba899b0d4440b447d9036133440e847d0172303440b44cd88fa206c258832712263a1c5dd8d57104a2aac1cd883288fb11f4258c709106511f623e84c3102d11f641685cb049a00044de88330cde38d44ea82111292236425884f90a6e292c2f4882508fa0f5c28f890d098a1332494c08b0319249640e831d15750b5e11382d6923b1e5c356866891bf0cac33448c98342162a430c861049a2712463c6390d763c7457986db1122234c29b83270676390c75f82291a321972134c8c7021e2f6c02382691abe31a41a5419d833a05ea086c10d105703c409847358dba348c5b44293852602b213fc82b04fd178e06e8734852f178c14b8652918b0c740a88c00895712ac07a84cc91870b0c3da48bb86a61dec45bcc77066d0b0e75d88e70f920834161881f078e0f0c5f88d150fad0b0e1e383c317e2112c75d8353066e1aa42a28709138625b41618a10916b16b44a2878b0f9122ae473822b108d025e1ed8096913b0f6c07d8a1e909f189426e82f38b5a0bcc19d46c78d8e204a3a3c8210fde1fda363c8db1a1222c2112c237044a327c67042f3846e327a175c2eb0dfa0bb417981cc85d70bc417581cc8ccb1b1c3a3466187a219922fec6610bf902f63998cde8143))) (q (q (ReplayFast.packedGroup 6 0x2984359884d02ce205400188f1029e01d44738229047a0e1418387c31132035c5a5414f80ea053c359884d102a000c478801304ce01d40f0862d04d23c741838891064e298475f820d0f862d841368a7d116609342b581d911a509a603a862d000623c413388e7056e2f2444887c30d7e021c495897483b31acc426826700ea103423a81d884cf059c40a8267000623c4359884d00ea260478e8307165e1ecc46780131122123c53088c7045208f43d087c316163532133c00311e201d434d85ad0cd2224419586bf0f86201c57988d28007000c0b3c075029f0d4c65f8e6c800701d42f286b3109a20540a78bc502ce000c0098549038a03e42d588f7172a04c451c8c0b07f22322001c167102a01d448986b3109a3a24001820f01721c344484003800622cc0b386b3109a205403a863103b3100446e400382ce13040a786b3109a20545e2807512261b5c0298a33148e004c1e589011d120ed41998dcf12fa341443280030dde05743fa4167829e1acc4268bc500ea234c1b4830702ce2a1445941678d66213403a8369060e053c1f481670dce370c4a78dcf041a27a20b3c07507d2244c5c886ef0cb62774682414f902a01d448985e50dda0c245dd853712fa370c682801311a61574058c0f914721e1203ac6b3109a23ac03a88b30162059c1e8814f03b212b440a805304ce19943768d5712fa34140098a330ab9099e5238bc483b31acc42688eb042e059c03a8a251165059e47588d302ce205413384ac82cf01d445988eb0d6621340ec86b3109a01d445980530162059c5e28a47079609a40098577109d09a60e28a2f01db14dc42740b18d6621344788075116623ac05888d31c7a01d445988d311d60f443ef85ef0a6e083475d841c816302c447884c100ea23ac13382690bde315c3de820d0a6e03b453083f712ea330a134c8eb0982099c1e580ed909e14dc2b58f0307321b8a058c6b3109a23c447580751166124454288cf165e1a1416c830b087a12b41e583cf102a337413480130c7228d4427407580ea23ac13380ec80eb02c400986b3109a23ac0768217137a0c1c69f8b0b0c7e17bc12483db00ea15244c884ab1bbd01d647580ed0162004c14688f1029e2f1437686eb1aae157403a84e6851b1acc4268217070a155437040b191d603b405882678d660a72058c6b3109a03b420680b111e22e143478697042e17bc5dc863f07b62bcc133881505aa2c0c36d8abb149a1dc2133c6b3109a0d4c451844281631acc42682170162053c17f89bd060e09b41248b2f132209cc31f85ef092e19d401182671ed903b61b684ad102a03b400982b711220b7c46981670aee16b419f884f0a8a0a341f583b50f86056c0c342df8d6621340a782ff0203300c42e40ed81da224425688150d66213408088d301f2305c5018c0317ca2ec422c873704222c22080c0ed11220db425688150d6621342e281c502020bd446e8a050226043469b8b7481db0db436b8327135e354c1ec88d302ce1db41d582df1676197c14c88930f86370c53680ec87b3354c36b89af064e0d6c25688150d66213407c8c1714762f941ec82df16760a640a38b59120604bc1b58bc51a0a157459f43d9871e0eac5908c55167d0db6478836d07b21074256c3530a89107646986b3109a20542f3841d056e004c22bc55509560a1a20ec8d30d66213444880df126a10560f0801287b30db42d683d907d6213a1ecc36d0f860cac1d8c33b1182213a1b6c53711e210341b68013165a3c0c1ccce6519850db615b8f6711210dae2b687e080eb2eec475896f0dd613e4359884d060e085c37685370c7226f403a8da30ae2234c566826d048609241a688630d1a2a6446e8497091e1dba03ac96f0dd613e45dd88eb0d66213437685370c7211140098e5111220dfc4de8307042e1eb4512868716ae0ad45f6867500ea34fc13987c707b23612184c9131aad0a1e2aa85f882a7204c46d8edb111d02d641c835110cd00d61ab8353106d00c61c1898c802700c44138013105a206c41983091062130c40b836b0e161eb401a87ab050e207435f80b50db614dc1b683b102a60ea41cc852487631c2c380866d0c4624e4343436d8986205c40d883306d6004c4168309106200c43d680350e16209c2c085910b2620a4292860902a60ef427485b7094a1e9a143c70b064e111c1cd82870522164c4db836e86d7004c41683091062233c40d80310f5a1eac1a987f706d6093412483b1082a23b41b6441593da22fc67443b184322fcc0238b971e0639bc5ed8b7686db004c41680310f5a2ee4419881b06da20741c384470eda1dcc14a891701ae1f3a1b6c81b002620b4184883100621eb43d583530fee0dac57c8249119e1afc18e8c0316ea1b6c267873b172e14d464084af0bc50dae40d8013105a0c2441880310f5a1eac1a987f71772357c4e28439122e1dcc39a838706b612f44924309906600c4413881b002620b418484f70f5a205a184c6c50e1212b215ec3eb0c49054e1c7839b06d62072012c3cb16d617c2009c013106200c4413802510ae12c420e4025802620c432a89c31065004e009802506d9004e00982bd0dae009440e8f510f560d4405c8816804b00940a9870b1065054e41982bd0026009401886d1073630944148309104238446eb860f0fee054c0f386271892280440b43098062) (ReplayFast.packedGroup 6 0xefc30d83188fdf347c19e47e185220dda3e7c84b0f9e23a23eec06b06ae110a3e7cc0d10f11a06340832f02b20de23e3cb890f091f0e4708a148f57056440f479f8e6a1b423c5c5770dd91da622a8bd28e8f053c223473587ee0632395c159030d1c3e00a8851095a163c27a84ff0a122a84318470d8ed205da0c9c4ad0b1e19aa054c6910d761af41fe83cf032602a2249c4ad0b1e124a385c32707362b82384c58f0cad1c1664688da8e03168c31a41ab8ab6143c0068017002a0f1c0d546ff8002212a37ec0650bc11bee20a83c08bc30e7c1ce80ac854721442038529137505862cf85911bc5029e22780a70546058222fc5e115a101de2a68077079e117a37cc35703b60f0237bc3cf12a11bd625985010b1e12b428189ba8de7142c0b846ef810206220f7c581020e07ba373c0810319007e014801f148d1b8620989708da3053c26f46cf8c960b3a366c66d0b0219aa362c08700711ad60cb80b28d6719b431846a18d6238941bc469d84be188433584a1095a101a34bc595083d19f6034849d0102035233cc49d01a9183e253847909d515fe0b486e8883f19ac20f865683a70ff43078c86837305540dc40d18b8203440e980ac8afb07b40c6416982d215f20c2c1690afd023e0b4808e82cb05a40b24013830a004a0c4c1890025062e0c5801283a7074c00945718ae2004a2b7c56f0025157e2af8012839f073c00941d183a2004a040c0810025021e043801280fb01f400941dd83ba004a2bbc5770025020e04180128117022c00940898112004a2bac575002515e62bc801282bb057400941818302004a0abc157002505560aa801282ff05fc009415b82b6004a0acc1590025000e38280028cd71bec00146578dfe000a31ac6fd000518c638080028b27164c00146238e16000a310c6210005165e2cb80028c3f19e400143a18742000a1d1c3a300050e7e1cf8002873b0e7400145958b2a000a2ccc5990005186e311800287370e6c00146158dee000a2fec6f5000517e637c80028be31bcc00145e38e12000a2d1c61f0005167e36780028b231b34001458f8d6a000a2c6c6d10005140e281893e8ad71b14001456990322b0212ac5cb04a9159632a88628ac7154445e40cf819e2442175c91305d5156611385fc885312a421445458d5e22ba191c02312b907e619181f889631b4c258445984561162295c1f711c9079628981e4817f260c05f442d8bb621ca16dc5db0859003e2ae800e83eb0b6c0fa41ed818e07b2292c1f70fd62eda074c11312a5039e09280e701d113de37686eb1aae13e417341678212059a0efc1df002513c63368af5000513662c7800289af156c5f744cf8ae61f82007cbc5001d13362358516898f1344481859c898719bc3398476836b06d40a144b185323392256c591000511d62a38a8b18a2348c5cf8029177911761ab845b924626cc4a287c885bf116c2b882df0025116e5e28b8c860b04e446b42df978a25bc48288cd178a0b7c37686eb1aae14dc273864500060c144cc88d7191a203c43a852106a632fc0f389a3078204944ad445986260732179c6af05e5111e26c8c0f05e506360c68012830f061c009443d99ce10c221ac5dd0452261a05ec353017910b6277879688470804329441d8aca004a042c0850025104e2b180128803168c18989ff0399053643588ad197e053441e89b312461ed20a6ccbf06a6053469387b4829b0c74093801b0f160c1c10b837f0c7e2e145ab827308ba1a3c02b814d0e5612f2175c59f0cb6195417543f98ace277a1f3c291136e00721ecc3ed0e1d0e6643c890b10cd0e2e1a983ba86e3163422d436d834e21bc43a8d3d10d5069e07c886e8247069c4d8812286d7079c55143338ad2332a0a6c36519760a0c0a6431185fa322a175c5690a1e3d32173c55d16a10a762ae856d1b7906be17382a281df0d5c18883b6810b05a442a405f86ae017c0a2813b09e2317201dc0030ff2212c01d86a30d421ad430f88430226021400981c5198a3374533854f174223d409a883901ee0cec10680ef12fe1a6a077ce2315ba11542098bd2810b021430d8846810b3afc334862d0f82021407787fb024502160ac83328077212c0d7803b1072299c009836b010a211c4558bc90cd218b435487c1010e06141da82eb13c9021653380130d7e179457986db108214dc2d6884f030e19ac0c581d10f820a741fb80850a06048a1b5c03b10721afc1b58af310810dae01d88390d7e16b41b5884711be19a440387c086d700ec41c8a6700261afc36d8537109e0e2c1e589a30bde083419d8bc9098e1aa43cc83b50dfd00ee193803b0026153c34d833b11de211a01dc44705220a5414c803b07361b441938d2d1bea27945cc87c106e224a20d7c84b1302004c0d7884103fa20e41cd8df515e61a3c5308e311ac2211a0fec38115d906be4258f1d10720c9c368839b14c206bc6fa81fd1c6212cc42386b10b9235821b4c9131c7d0cce78e8838861312cc2818d1085ff10b421a83e7198d0bd621184a083b7076c00942df8cca0dac42d86ec836703941be83750366039a15bc31307810a7664f84d8851b326c4974269925e04ca133c1c9193604da001c00310f507863e387210cea2aba0ecc797193e136a0b3c3e9158a12dc5f8414f8ad6004a03ac0f9149d000e00188f1029e01d47c0889080eb)) (q (ReplayFast.packedGroup 6 0x161c1044253804223a429b85490a9a14f446682b906a60d444078847038a0c1c5028b0b067e094c07889630676243440886af0c723d2a129c1c5140a285c5b1813117422e3c45681070216235c152825302710cfe1a8884706a6203c01088e9041a2d84456833f0853178c37642b98a92233429b833d1a4e25145348f268043008440782b905eb0d4c45a42b98042203c1a98f1d087505860658e0882ab079c2898a0f0885027e288809e804312f4010838f0736222c18e8a4111ae1784057815506a2211c6018a0306922aec08386f5119a24d45608e8082ab00841c784bd06a2211c1cd85e1111602bc35f831d0172300c5018a4106921cf43b2801111ae041c59c88cd00fb04e4456405b82aa061a010c07d0042016c0b08a67124e222c2c0829b864e07ca104c5bd11ad07ce2c6863106ee195c48a85a282c3008402d8161136e07cc46689350306222a0f9c4bd06a2211c0c1888b0172168c30d86350c621a9c2cf8591095a193430f4183864e0d8a0b0c02100b612f41a88847077a0bf43048183119a164c318866d00021a2c2d184870cae170c2b38160830724d42aa8c8d0b26222c46b858d0e11008602d84bd06a2211c093807d004210541de8609010602242c9888b01be18c405c855f0ade18846f140838e8e053c427850d0e690086041807d00b612f41a888470112222c35f80b91806280c01087650b4607740e88181002202b4466861b109e18d41e5859f0b22292453688ac81130c9c1b182b10c1202b40ee83bc8107122403e805b097a0d4442386bf0172300c50180210eca168c0ee81d1002202b4466861b0c6a05840458575031501f602d84bd06a2211c1838f1d11160c9c041807d08a9020e25e8351108e0c1c343866d1e3a222c02d858d0c62064c31a858111ae168c12680e880fb1a1c336805d8b1a18c431a858f0a5d016e25e8351108e0ecc1da862300b626041838f1d16162cbc4c88b79119e1ecc4458487091e19b445683270b1a0de41bb814702b20574100805d03060a6c1048de30d96020c06a804317b617542d182f508a1017619387c90112378c69a86cb00ba01f406a40898112063429b85750db6233435d8b591219016e25e8351108e008444583270b1a0d8c1bc83770cbe0a6402d854f038a33742ab8a05090e1db43e480d714c2057c10682bb01aa010c15c405b864e1b2c0ac815d01021f246f1807f0319008625e8351108e0d6c35f831d0172299c6018a030eca16b400888cd05e60084174805b16ee254423b81c918b60384345405b82c2168c36b851f18c2378c0f986210656016c0018799030d0ba62ba808b031907ce2d181611bc6097c35840218c721b6c29b818d030e213c043808b0786056c6f140118172151c3b386d912a2078439b8429172a12a43c48c6b15be00440f98b39081e0082026c04d166a0ba221cc4390616091c603472387360dda25ec4bd08751c760ac80128d972ad40aa80ac8d8717841db40118db225442148f6f0021187e46b8113115a014c69b81c28a070e3c2768c3b098b160435944bd9e3a22d2244c88b064e11562c683788877354c445442183ba02b2187c3b907760c3c4db43a183d2309a1c6c3170bc108c64088168844308c411087c8856316341d182b086c716341d087e086bf1bac3768d5709f210746f143458a6e0632158c15506f10ab61c7863485430ab43fe41d990de0fa4084863d06be089c15481d883f30934262879303f20ffc1c6861283f31e3c3ca899f0e963d5a0bdc6ad1702054e1958b448297212c0a9817b041a0864108814b10f229345018c77067505ee029810b021e044c13780211d96240a0a9c11311b612cc08388b110c22c520a5c01b042e084443c876d149a280c44740a99096316c02681070226042c054814b04dd02a60898107068a093444d878f0151052e425820d04222984391888f0f2a02e4054c8db0272100c52e88b080e71cec62d804d02161c74123821104dd016e193853700b63d9c445405b80e6016c2798237064e130429b86af0d521a8c62485e90db62b743d386bd0d7e20e401c855b0ace188c280850d0b622cf4443887f0cd602a43104039803600e43a78cdd091e2f4a01cc3cb010e0e1c01c877500861c7c5ed845516f61a32039c329065614dc63b8f67103d016e194832b00b631dc78e881e80b7130429b805b12460c9c039838111161b2c41c407391d21eb4425405b91c6016c4748327111e006c26085370d460c6c09381f91b8e01cc1a481531482041c085814b0e460a840bd843b0e7214d2150cdc708a62fbc2938503116201de244807682f7243463f86c3197501ce039814b8b9e084c2f54073838a0a84039817b06c6052c48b8ac705610a861c884bd18ce246a0fcc8e9064e223c00d86af0d460c6c35689231096085c50181f905aa29341a58243049a188422884a10c6e108461a405b8ab6159c0068a930d521a8c35686230542194c33686210c3e016c37f89b7071e0d4432b83bf1033164c4bd405b8c460ca435486a3063619b4310861f0dfe09841a882311482016c46d85e10d9f12b432b42f18d9e0732150c329064e1aa435182a10ba20bc431a4817865e0cb43f348158b4618842c8842309411fee2c88db8850b07dc2d18a6f0a2e18842c8840b0326101a03fc07f08de118c14282ce8fef371c0c647f58c6a) (q (ReplayFast.packedGroup 6 0xd643ea40c78c4613b205ec021006e188c05e80c719ea05dc31182df02aa18c43368687161e0bf430d82f482ab188c2c98609077a16d42db8446818f188c276809c817b00dc0938623073e178430481e917c20e7c30485e107360e3c0938623017a3e040aa8cf500e2031c280850d110e21fc089805313f6010409a816f0dc5031e0f480190b82266c23180c70ab608941788b3c82ab16042568c33110d02f601085e103d20e6c311808302ee037c29b83a2813b10541de4037846e00dc21d81e70042212c31189bd02aa21e41a981ab017a02741fb4155806e212c0108237060e10ec0aa80f511a10556311815510f100de11b8623006e1fe40f3883702aa02341c28209921620e201bc037046e008410484c11231082610b862302ee15547814037804208dc10b8623082a110c1048273029e1ff41de89b1031a0bf401b89e90b460882139c415042e188c4048e3d077a0bf44f482171e0614fc58482730c7e35d422042098c46055410480210c4605dc71e886b042e3c0c27cc537152a22e2221c39b08863c743ff44438736188c0aa830f9e3a219a11bc2370876092c43c42878b4616443108634846f08dc143817d04963e043ff424b8c46079c1a9824a850f0a1c11b82df8c463e04433839b061e0d640f3850f17c60ef43468609090e110a143c837046e008427c862305be0c3c1ac81e7077a0c540bb82b9050e21c227cc62307360b7a20cc49d11710b7e0bb893510cd08de3118021082a020c20c82df164a08dc37d42df82fa188c038841509f20b7c18744f982fa188c0388415073e182437d82df86a61ffc35f86dd01be14dc16f4419906e020c01084150c4610641de84ed85fa1824213c6870b261aca20cc4150c460e3c1cd839f0bc20e7430480af07820d6443783a3083214dc256850901a110666ba886710e20c744848b36824b188c2c683270cae1ac41bc859309b212dc0b2409f8b1a3a4204ec1e70a1e301404e809f083204921fbc5a30bc21fd20d5c50f0b2206ac591438b8a02048a020c113008229da091c4ad0dea048c2e042f5936e0ef20bec62307360c9c0c189b7077a05f40f9408d87360e2a01bc50d0b8e303c26f849d09360cec01b808c844318dc20383f709ba189435581fb067505865d48b0682ab10541a9833d0df605541dd87331c1605846394083882a020c311820906b2007411083c08413053c20a86230a1e082436885c7030e109c17a40898736022225ec62307360072257c4eb09da148c25787be895313642e1448d8cda000a158c2b106c602b2244c56316a61ea47818add0db60f6c10986bd121911f62aa897e857312b42c7858d03260ae432b447b8c4219aa22ec56b09ed116e26c865688ab2f0416442f9864e0be210ec3d10f521d4c2a8821c889313e45cc44438b2600620d5c567035503d610b8a25137a09cc31f85ef1772008c2208b090e2a150407a8ef088831ca43e28057012602dc34442878aaa28e407a828685ab085c3438f0313ee2ba460b82d5161609b45f6863f15762be43b8443b81fa204a214c9d5177211220c0c18101590e8e16f86e286e31884329435f8b46164434e433f9256063210ec3d11a7a17bc2f48bcb004e173c389875d04390c163ac81590fcd0be60c182b101590bd62e0813d095a039216fcc570db62b741eb86bd0d7e11f215fc66d03250ae617c83a301590ab620a862307360eea129c01306f211c404389d10af506062c6865f05220d8c1ba832f030205fc3128a69039901fe040818d002605740ac857b0ba601fc14a844084970f0411bc3bb04430e7c3044209829e143c3cf41898cae0ef40bec5930c1100860108874825705743778189120e0afc1ba40f3873618d206dc3071b1d02c62ae81e706e101362f0865680430084474804d05bd01f62b886ec809b02c442380f3065216b419b833b060e0d4c1068273101e011c02688cd01b601f2026c04d004204ac47440f3809a02c4079817d0f920cac19d8241004223a42f1856b06bd05f60be835b00f905f600d8353101e01340588847004223a444580b904120cec51686a3085214dc20e85791bc605f418e8abb0bc61884156421f9492124451783cd0b4e072423d85688413006c1a9880f009a02c4423802111d2083411b830701b62334095c577067d03ce02680b1108e0084474833d066e354c106832b11161f2400d8237005e00cc18380f3101e2d8406d88ad119a15dc15e40f383b6063409d8013083a27f206dc30704da2c2c5018c0305aa2d8448180f3162102c61a8845a809b013403ec02111d2036c44585e30736087a026c0b109e60bd440787c7119a211c0e28a050172300c501820901e2013409a8439020e044c39e88d7167201f2026c12b009908263e388cd038a285c0988ba1115a041c18240b184a6082446682210162203a110c253041223342ab84ab06a611744238307108e0cdc6a9833d0652222c1068241118a09b400d89028413094c1258945067a08844238209101e32f44aa86ad0d5e0ca4193824114d2222c75e84db01722c6a104c945067a08844238307041a2d8413681c5140a0c1c5858249041203c456a424b84a60d4c1a8880f108e07143a78307140a2c2c104810b105508260e285ab0b0222b447b8557122e1c543c78209091a23d439088d707fe092c2de42098b0224344c882a50cde) (ReplayFast.packedGroup 6 0x8862488c45043b1b34342406d859e0b2404080870b4201b20fac8cf18ae3c0c56e802b17a6034c24781c9038207962c4868c8357124446785af18ae2b740e481c10ded069635682b0833b021c729416b899e1bac616844882931bac6cc86ec81eb355c37582310dd901ee5dc86870e2a0b9439b40058422001438a89170eee1ca439885490aae134425585530f520f5c03d80f50e420c0c26340f58a9206fc46288490712067202bc54909a212ac2f783d7172e2b342ab8bb90e2a2434394805704de240c2c2884881ab188425840d3919e16bc56e876918ad032e4678f030bde17ac2a585cd179a0f72020c58d0b461304327804110da314c2f640c58bde3c0c1e585370c49029673285eb008317242e585a30d6100de3368990803300dc02080190c460e842f080a4816b186c3804019808200dc2b586230042232c052839f0bc200640f486ed00e20f0429b8571062a05340c980b501fa03e451c816a816b032c4a28482814b15ac31183bb029218c42da86ec8033188c01b839b0bc207a402083c101a6031406a8867071e15ac46580a5034a12b400c850706d9029618a802105fa188c0bb80f5106d010601b804106ae03f41a882630ad6188c01088cb014a03440d5807d016a069c4388177063a044c25389cf055e14d45d4407d8ad6188c03e41d792f6164c32b41ab8c4600dc2b580a501a201041a888cb06ae03f4063886f10e2335464640c78c46031c40c809c814b0e6c1c7804106a200dc2b58623014a0d5c07e8263016a06940a68192834b3b6c43840a5806e01042b5862306a213da020c0370ad6188c02081ab014a18c40a6c6eb1aae0692052c1ab006e188c2b5804101a2053401081d70b460d6405281710dda232c2b885b10b6601c417f89bd0aa620f20ebc1ab006e188c2b580410c6a1bb42b681a50dd506ae01b86230ad60104068814d01fa232c37685370ae215742b6866510d2060e646829c82ab188c2c985b506dd05361a98155004205340c185a2834b1914273414d806e01042b586230c6a0d4c020803703ce05542b586230042232c1de82ed0632031406a81a510ce060c14381ab083205dc0a68e3d106d06ae2b682e6834b217c7038d5709cd03562b8818c808300dc2b5862300420e7c465804101fa0d6400786eb0dda01c46ab85370ae203e451c80d509ce19140c9816b869a210a06ac6230cca199c428829d001a00542c784ad078e10fa020c0370ad6188c1d4802106a605ac02080d5016214240c98cb9030618845a840d58bc2188c02081e5080e00dc31b816b06a60e6c1c780210306168c319840b0cda0354433404182d60d4c01b856b0c46232c1cd838f0042160425686150bf2060c0bb86330081060e4de803482d70d4c0aac0370c46117206ac407063a0d1c1218837000210ca020c867063a21c41a38c4104860fec41b89ef094100de01b80410c46035460e887881ab035401b862302170e842f040d5808200dc1a8887881a3163c367408386260272020c0d1006e188c01081830082055450380d1006e188c06a83be8083060c31181a50106042c1c2816b077e079c4db81e90ffa0b4415c86e3165a1b7424088710a861a4c34886bb0f5e074c4fb804115fa1d8c72e416b8c460352085c3130fa9020e31181a503060d5c04183850ffa25fc36e87bd13da226434986910056084c48b80f1021605ac07140838b1a188c1f3801d06ee075c351845b0105060e311809d01ab0bf4213897a81a303442f0839b006e188c06a415584c6060a06ac3a104c60d4405a8383073103462f080370736188c06883a106a20c3a068c623006e0e6c1cf85e1073a05540d583a1010207a44bd80d101aa16e40c640d58102170c06a856f04ea0b3c0e6864b0cc5034606880190a6e121c36d86850d720afa0d5c3a106a225ec1b581e9071e02043fe833f0d261afc55f41558bc2188c01b83a1006e0e6c131815503073e0405a4155806e0d442fe861509b217840f4839f12f60e6c18780810dce16cc2b780d504ea0bc419841238a02159c091414991e60eea063c6230b1a195c35181f2817b0d941b3828303ea052438840838c4616341f3837706ea0cbc0b24037806e020c0aa8021018e212c31180bd0c6219b437f85a3050e186c1838657136e3c842cf88b117de126c65c85c30a1a141c29b80850e0a23420aac0c7006e020c42580210b0212b446d8217060e0e9479085eb0d2a10a2063c0370106212c0108623015602f4318866d0dfe168c143861b0cae26dc352858d0b3e0ef44478bef05fa182418e818f14062fcc65c80210106212c01b85a3018e044c57e8243048e12bc1fd84330c6e10342868f4511a1031e46d85070a0222c433088d0817b0e3c1cd85e1111e02bc18e8a4111b62aec1a48219113a041c37a88d08157212c09386230b02164c256860911b6044c47c8bf5071e02741de81551a6e06ec4478a0516e9020e01b8083017a008431180ab106e3c7441c839b053502ae2c084ad1086044c78e883710720c9c2748695015502f60108083006e0c1c16a87ac810700dc05e8083024e188c063809d02aa05be7c08838810700840b78623071e0e6c2f08839063a1afc36e8a410706210c0418177043a20f4283899a82df188c2c08593095a1824421816f013a3e0441c817d106d05be1c78c3282ab188c1de89b70306))))) (q (q (q (ReplayFast.packedGroup 6 0x22c2017c02100ee010c01780370bc600ca01bc40d060e085c2d188d110262ba41368f45048600dc46d83e30bd500be03b8263005e016207ac0190ad603d2066c56b0f1500ce03b83070042085c13180430b4600642b586eb1aae053440884e70c6a19ac1cf859b14461592017c35303b60cdc6a9833d06520904017803302760634009852d13f902561c78aa480ef016400c8077012a212c066803b1e3a2e8a066c0590042025403b884b06a6354c19e8839041a0e044f640bd820e044c09c88da814701ac2ef811d028902560218059004201dc00c80a3017a255c467809509222a1416c8685035622fc2a582ab172e1f2a05ec351128a3a8c53140a3804201641a88ebb1246083405189ed070222da051c0591d7601dc65f8ea280ef016402185a30032178c2b586eb0dda11bc0a684e70c6a0814335838f073e328c05188390aca0c7455c4059819a008400c8059042e1eb4260854900ae069c1a64059819a00640b88837019a010c2d180190042178c2b580770ffa071447b8341044221ac2ef80bd10de05b4098813501ee03c402c82150e52173c38a416d820e044c09c8870817b07142a480f9134e2e243d48137090e3ba43d840778ad6178c41b85a3006a001c433831d06fe0d0403b849104421a1416c81bf0cda1c9431a87cd071e19d41a386c1017901de2f1800710ce21ac0b6886f0a2201da0b6c86b00d60dfc18e854909561ea41e583db07ae1e9443884a7147214d40b682130bed033600c8021032a21e4066815f842e3c0c2a387ac819b00640ca88790042010c066405f83b6017a066c5a302be1ff478e88cf0682219c2c6839b012a1244542868505b219b40d588bf0006152c1558581172e03346224095846e0d044678f1d04de09d4109821b05660aac346848f033602541718d5f0549066e346848f149a09cc5ed832303350ace3de8c511a462f4a13ac2370682233c4fb8b97019609ac3b287af03820b6439b426f919e1a14247826b04362a743de8c5117a509ae78185a5019503ce1cd858d0b4603cc05a866d0d0e0bf41de826983a210820afc83703b600d402fcf1d10ce16341cd80ef076e0bf418b868702be1b2c336881700be000a0cac043003200842f18633032a2de443582170b46264459783411a7e18fc2f5866d17da123c121869509421dbc77441958bc615ac3c581770b4620dc15787fd032a084c10d826907a208843788d3c84d30d0441b886b0bbe09bc16c8cf9091e19b417186710d6e357c2fb8870832b0d045748a250bde17ac44e85cf032a33e417182e51add0656526827504d20d240ca84c9034616aa102c58d01e506d61d28aba823b32ac4bd87c2812f17840e882048013002444a40778ad6178c2d1806b108a178405a8657142a06d40564043804226f400c8021012e01dc08e826b13aa3c74106821304360d0400c8957008609e601d8ba284d71e74425422f86a2044418b897b038f17840e883ba82230ee408883c0823b00844de856b00ee178c6ab86eb0042006404b84e70dda14dc08e8957038a28bc0e3411d8bc615ac375870b01461fe441c89d504260d0408e411183ba1782051c35113660cdc491826a80ef025c00c802100ee1ff443c89d51e3a083410b8213043620dc1a080438042172c2f4801911f62c740888273031e07045ed897b045e010c2068411014632b45b242738efe3ae439b422f81a604d42a583228223172c4a1827280ef00844de856b0bc6008404b85cb003208bc3fe81c5038e124403b822106821a342c7811110e108be2b585e30b961ff44ea834104aa084c3c58177149609ca08ec2550b9623ec2b58c030e6e1c5437685370aee2d4c0bb4097845e025c00c8021023a21ac43c8a851e3a26f44c082fd10ce00d40ed8238823b008404b80190bc615ac051886b092226f44ea8837006a083434682fd04f20a04121806519e2178408e887084730e6c1db4097812e08be15c8020812f025c01089bd106d08162f183ba812f103401085cb00320acc04b820504722754106898111a2311c11742bf820e08c211cc5cb0a922754109821b0f5223ec25583d70aae1c543c78737109208942c283ff0ec108161ab85e30ad61bac37689b308de248c4a2844d09cd025e01080190566025c0b8c98110f104762c783570042172c31a86570cda1664308897b048608e204bc02100320acc03585cb0bc615ac0038867063a025c4378511057e083408e81710bd20f2c21784870d0a19b442285e1094618d42b98a5e823b15ac03583570b1e12cc75e829d047208143f3811d12b10a762c7856b0bc60c5c4bd85e105390afe4ea8020812f172c2a489d50426086c3d487d9012e12ac1eb8d1712190ace1ab81db055e290c15982b99d4a3aea159c87910de151c57989d51e3a1b8c35e886705560e6c2ea87ed076d0abe0ed83570bc60eec1c686f882db152411285eb02da23d45a341c78b9607144ea82130bd223dc1a081c7042a0c8c0788136838f025c38b40b78e521edc02c858b016e16a20b6c1bb038e05b409d82b50566041c169860e853b166432b429b886e1bcc2184283939209fa137ca4d04dd09d64978b7084e723ec58e826f84d231ac394873700b22f6a134cb8f04d1066e328819b00b108de2a384888463090c1a741cf8b4612e42ca840509fd055e0e78157030d08960a88587139d) (ReplayFast.packedGroup 6 0x233c5dc807f0d7e02e418e8a031806011c3b28a851492124459c830b16ee0f54342873d0a6a0a942718bf480ff098c093835910ce025417e83150c122fcc343868d0562063c24b831b15760b9403f404790d6179c43788cf0d7e02e418e8a0318061d940b680c918b60d2c10c8c8112a2240c06e8534804f008400c802f000a010c41b8313004e219c02380cb09220b640d540478a6e151c437804701c306340c380870609032e1d181f4804f1afc18e8c030db6032c0138a8509220b6434280e119060c32013cc030d7e1b6c0658af310de1d9418e88cf10d60324071816d069204c409a8391004e0a32071c5cb11f609542f489610cde2f4a065c1c90b4a0792064c8cf019609ac5cb81c905b22542052c17f06e901fe526827280df044418a81c70c11010e002802f00320084021807f0ffa01bc53388670736299c433858d0a9e3c0c10c86d7119e2b7462b80c90db501be13180a503b614dc2a3834510de020404385e1030e0edc30481ad027e04ec288806e814b3c0c10682190422029203fc04304c60d6402180210032001436b807f0a9e299c56e88670b1a0e6c7818c57119e1b6c10c80c98d26115c43780bf0b4603244358a85145e0f3c0df8b7681930f2c206851117a6137c229848f030a1a14293848c8187168c1cd858d016a081450a81fe817f09344f7834b033e2acc2ea407f804200140218019005e076c5dc88cf00fe083410c80a50a6e151c2a5834510de020404385e1030e051c18288670d7e02e418e8a030b4602a41e58a3d1af21444282886b0a5e124405bcac9000502a65dc85e917961a545a387af0f361e843e287410ed61944082828b16ee066407140a5919e2b7436d86e318ae1afc1e58867070e1d643b98775122e1c7c06b83cf0fce0674435407f919e3c0c2f78b9713aa27b42a3854b07961ebc3d0886f0f8a1de46bc83870a22280c43586750599010e02187fd000a1b5c0178837062601fc433839b0c4e28540ea83630522205c1978375045a11540b2407f800a299c00c4073877e0e3c2f0806504ee0afc0a14043805e0064021807300fe1ff204ac39b008e0eda044c39b0c4d01fe0ed883710de189c52185e105d2127c040870280e700d43fe4047873607440ee818080870084002802f003201062a383a2800b00bc00c8021000a010c03980bf008225143f7404585f20c540ee807e808301040e28a05008a234402380f105e602a4447858d064e0292023c26316c6052c0984045838a28142a480f916a60472020c08907660ed404a88d105d20bcc2d680c301ae0cac19d820d008a2754020888e808b098c5018c03017202a40238045138a052c12181330052007c2f688b108f21a5405b88ff11b502a613180a902962dd2061cd1f103e021c16781cd0c961fda04ac4c10202223c03f82f88113098c044888f063a040403880c30432011c5f9804505fa052c1a480950269030e08080710b5a02e418e826301522aec0a5838f16ea0a1c06b886d103e213c1e583eb149222c205fc02f000a010c050881280f717841dd4073805e001402184f310950166115831306a21d5c1e0839b0bc202fc06180c908b2192c2004043805e006401085e30ad61bac33286ed1aae14dc07a804300b2071403984c1185a005c00680151b1628bc3da858100f6168c2de8eef0cae36f418d847e80f707145028a2f0b96000444085e90cde0992039c1c50a6e05e40b480f91712147c6c58131140a23240d087bb16f6099c5a9871700f62c8202cc5e30ad61bb429b86eb1aae19942bb8089083a05e459e8017001a005418e8c171406300c5a987df177201cc3c18f450f76072424b8174808700bc07a80190042010c07a82630ad6178c0178d570cca00646168823002e003400a885106a632f463b82c30792255419e80b9162d010e02c85e30ad61bb429b86eb1aae05e40b4851f00860d4c3d480c109a212ac5dc83d70b462434337800080b315ac2f18d570dda199402c841d06a6379207ac02f0032008407a8139038a178c2b586ed0a6e1bac6c58557145e04dc0bc84f302d504de0e280f917121ea45ca8131026e0f6c76188c8827315ac2f1822f029103d6592888d01ea03043fc86a30c9103d607a877b197e1f02021c53702f205a428f87a909560f6c1eb8043041a3aec19a86a30181010e5a385ea800b00140218878825f168c12f862108a102de2d185bd080a17c42ca84a104be2fba021c02f0bc615ac33284cf185a2d42002c87910de010c00280190a92008405b84ab09a21ff40d3811d97ca28ec481812e816f21bc00c8549004202dc3fe81a7038a323451087171b1604c4438886b094a07ba05bc5490ad6178c2e584ab0ffa069c0e28c8d026e288438b8a3b12ca2e5443880230d3202dc2c780970e2a18d41288af680af149c20f4005805e010c00c8021024e0474437854909a212ac002805710dd0476017883701eb0d5c2f182b70cb2078c2f04043808621e204bc38f1992178203bc3130df101662f18111062a025c3044043805e178c2b586651aae00de376841d16a100be00c802100ee057c03b8021006e00bc00c80770042010c468854900b21c6c4094059842e015e09380568087178c07a402f80ee0084017803789821eb2017c01900ee00bc019807704c618dc0108307042e010c2d185e30ad60534320403396f2)) (q (ReplayFast.packedGroup 6 0x564c083570b46017a006c0050196003428781e70c4602f401780150d5e37f440b8867006214dc6074015800a168c0fb811505521e5c0758227193e1f9c35883f90b220052075c00503ee180c5378db9102a18641af40bd800a185c41a831306ae0a0437e83be801b0014065886b0b4607dc05e8491001a1aa408081db01da0ba4113823b0fce03ac0c3801308260b1415d837116a104063548a670a9e219c2d3839b0b0202da076c005019621ac2d181f703b60ba407682a916a2180c5b6881481db00140ed841302ae350431281870c1200940ad82c9040e1f9a006c0050b4607dc0068a6710ce16341cd86b10cbe12d409b400d800a032c2d181f703b60ba40768407021a1ac425a810105b60032086c59f0b222d42080c00503ee12d464f82a9102a005a076c00503ee12cc2828a0b09b61b843fd40cb800a168c4a7851109de0aa42cf85d6817b0014131803d020100be0f3850f029e061c49b802f0f3211842df404f809e001443c80ed021a212c18380bd0fd622c416e80050c46168c0fb833b0d521abc0a983f30c06189406584da822b167c26c855b096a336a05ec0050b4607dc07885d9086a14ac0bd8c9f017a1ac42c6888e821b00140fb861713b208cc1a88153067102f600283a501e214ac05e881f18b6035c5ba40f1800a0c1c0fb88b10d0e014c59c866d12f209c2076c00510f2239c279862b109622c407880ed000a237c2d68669103e0b6c48e8d4109a6135a078c00511be13042d68669103e0b6c4368d4081db29243a783cb01d9032e2d8847b0e7d013e08a804f0196043400281f70b4604943f58123060e0e1478e83a518a22c2c2408c5f10fe243407883728247001431688df0cd2048c35f8031100e14dc41d4123800a19a463b82db123a3504269855b1679043600281c50a9e28bc4c08a6711ce18ac34d887e819700140fb80cb029e10543f589b1031a07b405283071e3a1a1c33685a30c4603dc29285c3110e090c082c58101d1032e00281f70b4602941838f1d16f2264433680f7019621fa07bc005064e163419d83550d61032e00281f70c5617641068078814b001431688df0cd2029435f8807125620ea052c0050cd21a6c46f862d10fa0b6c6a080cb0149013e09381390262188c082886b00a6091406a88710716282402740d580a6044c53b8d37038604d407b81bd04e5013e0028053024e130424986f50716048c1fd81070ab61c3402781c3055203544334105800a168c13181f70c561764082820d03f60c1c1c2897f11323ba415a8b4b02e60432098c54f0e9e04c44354139824e098c1ac8139055a188c4338f1d00dd04fe002814f121d04e6002812703ee04c44358b7900a6292459c849117b60f2c122813309c2146c37084db05ae04de15484b70f2e1f9a099c4030e7a1e440e487b902e904c600285a3024e098c0fb862b0bb205b40fd8c5b119e0fec77482a118de31c4275858705c2090c34886950efe1c9422887650dba1e84336835d0c85045600281f7022a168c0988623026604dc1c28139041204961cd8124827300143f581f70c2e08cc30083ef050904de311805902fa05ba099c0050c46168c0fb88370c2e27647c088670b1a0e6c40b80d10cae1ac44388581094a2c12098c1270262011c4c0811c826300142a788370e9e21ac1f489810e9904763a88004822b045431181111e3a045c07a80f31071045e41b8867018f0e6c0634111800a188c093814f071610540888623024e12f400e887110ce0e3c76d4115800a168c09381f7022a3c74071861713b203d4433858d0736205c1bc86b106ee057464f829f0446371208ac005012a20dc08083e90e99044646f80f50c5a213c1f987c0820b001431e894f0fd60aa204ac04701290406002883710d60d843a68491004903d6606800481c709e441b40dd8bca0012069c5051bce1f9a062c04b082d02a63c687d6814b104c59e40a383a207743048907015a0a4405282ca80ff020448340458eb21f9c40b8159156a0204022405b906e21c400c886a808b07740094043814221e2020c115022d00be3ac802e8073016c304402f831a137c0c3808702b20f0a013c29105f50086056829106e900661ab850b014500160108019000a010c05480270a9e071403f4027808600640548021000a00bc0138045018a083453088ed01a60314106833b18ee010401c8537109e0af41e58a4910fd00e646786e315ba00e462b40c59e06031429b83b081a7233c35f8a0318061d9436d89510a6e2f2c1e5884e808b010436b80d3008a2212069c8cf11da049c1ad86bf1406300c57987650db601c44a88537172e353c6a340cb8aea0fc442740c98b1e167c2ca86568153006400286d7004e010c0938047005e02564a28ec0808f0d4401d4043805e009c01080050032010c2a7804700621ffc1938484808f153c01888ba80870064002802f004e00840218047012a14dc2a3853b0a9620241d8884f0b5a0c6c1958327018a0f2c40087ff0432280c04386bf0152051c0c540959e06083453086db0d7e1ffa023c353067a076c10689f7067e020416086c2808700bc0138b25008613cc3fc40439d523aea013c021000a006402180270a9e0714023807f940a33d451780d2808f001400c8027008600bc01081c50a9e28bc03a81f4804f00640028043004200bc01385e710de) (ReplayFast.packedGroup 6 0x4c2059c00d10de20dc2a38a39081a012c1128767016619b405b8bc30b061f6a05bc0930492280c18183870b3a1cb43bb40b3801a21bc41b8a39081a012c0d682250b460724205845107f602cc53d8e1f1cf21c7c3a180fe8097216418f8f448023003443788370a8e168c270801110d628bc24887670b4e16040cb80bd024e012c53388670b1a0e6c05b404b8096100c3ca87910eb6078404981ca809727cc52e804b0ad2072c12483030eaa29cc4cf82e5068d02ce41b82430166036471b40bd90d620dc006886f057e02f40a587fd0822091410f4011801a21bc2a3883703420664121801101b2299c3ac886681b307ac3ac8867063a280c462834b025a03643c98e4080231d6443386bf1406300c604801081cb01ac0b988710a8e28ac3718af3079605b435c813b073603940d983b7022a06bc1bc417386260a4431386fd050100960b98025037207fa0e7c263057906e60ea81e5039221e40e781b910e2151c0fe840d02da0e145158a39044a16341cd83cb15e61a4c08a82130ffa0d5c0ed806b076e04ec18b81b30d9606be3258207035d084e36c8a41022621643bf824f069507562d1861b03a907fe43c88710a8e28ac1e58236837321e40e7854704ae12fc5458b0d081a06ae3c480290261009601281ab039d047e0ed835707360edc4bd811f0b3206e20e7c5a310f221ac2a381fd10ce16341cd84910d0a13c42d341ab83ca098c0e482590d6e186c15e854713021b8c0b6839b0d0207dc3f340258522168c43c81ab004a21aa0d5c199048609941198af3039e1a4c54f418786a6050c19e417984ea15ac375800d04de084c11483b3023905ce006886e82bf32fc095c1790679002e065800a8193003414883130192099a010c15d025607740e889070041052e3fe886b167220da064ce99059d02f643787fd10d628cc41b40798c3a07240d6840503f6070a017c56b0445003600681ff0bc600bc28781e7047e0ae2017c00d0bc6168c0ff80bd00f203240178cbd06a60ca4203833d054e089a064c1ff001a168c05e8079015a178c2b581c902be101c064812302a60cc425a856109ba052c219845f044d057e12d81ab001902b62f18b8b1c0e30b40b24079801a178c2d1825b0ad607fc0e4807902ce07940af8007055e101c0e38433011e102c24f82f70e0618842f080ad0662165c32b40c985de003205ec1ff0a0a12cc0b9800d09c202f42d1825b030e21ac24880c9165e20da064c5e30ad6079415781c7011e127c38185e101920b161438b5084b70b0400641d584b60752097c35f035a04ba03dc1e70c460d5c1d0807a8563079c0c4423f89b2156c2e041898c4616341cd8188844f072421987e90815088e09181531ddd07fe006856b120a088c2d180c10ff906ae02781ad035607b40ff89dd047d009624880248447168c0c3856b0bc6033410d8d57185a07141108daa830f07240d681ab044608d415880cb193e07ec113832b030d088e111804f13ba0592160c5e304d500960f281c900490afe41b87fd149221aa0bdc10109b6225c0ab8f52804b002c012814c81bb037421c400582f600120ecc1d900090af606e87ce8023037400842bb81ba1f1a142c28500090ae61758004856f0b6c00242b587b20012159c0dd08e90ac621a8004804b009400242ab8c5a0012154c8df0009059e0b38004854f0da400242a58612001214fc2a7000906de0db8004847708ec0024291906a0012147c9d7000900f601e800482130424002428d8cd20012145c63b000909e6147800484eb1264002426f91ce0012135c2c70009099e2ff800484cb0d84002425f8f2e001212ac6e5000909461bd800484831564002423d9a22001211bc74d000908d6295800484670aa4002422d8a8a0012115c325000908a64068004844f2c640024223929e001205dc0dd0175086e5dd800484331e8c00242178c7a001210ac9210009084e233800484231e1c002420990a600120ffc42d000907de53a800483eb2b3c00241f1913e00120f7c889000907b633d800483cb185c00241d58fc60012005c00b000907260fb8004838f1fc400241c38cee00120dec0dd0f0906b62ec8004835718ac00241a18cfe00120cec8830009066e2328004833318a400241958fca00120c5ca810009061e43b8004830b1cbc0024181985e00120bfc707000905e6718800482eb295c00241739bfa00120b8ccfb000905be4c3800482db3274002416b982a00120b2cb870009057e4ec800482b703740f8415789de00120a9c655000905363008004829717cc00241498bea00120a3c2230009051611a8004828708f400241398452001209bc3ed000904c606e83de825303741f0412589a60012091c65b000904562fd80048203180c00240f78c0a0012076c5dd000903ae2ed8004819708cc00240c387ca0012027c3e90009010e3178004801b013c0068813000a21e401788b100f2212c260804316f2030a017c98500090036006804f005e00141a9811d197a0cf411e8f1d18ed00be00285a303ee00bc78e80f70ffd030e2878128817b00141a984c1128a04a4316833d0a0a08f43e94079800a07dc30b89d9046616ec4d98532805f00140528f810d361ffa00ac69b0009003602787fd001a00543118f1d0186219a00ac0050b4607dc00a8837060e2a14435862b0bb21a1c106866d00f1))) (q (q (ReplayFast.packedGroup 6 0x440058029178a168c0d681ed009a012c2f0839d03d21274034825d1b02080c0e1802f0aba12a2034c04b178a168c2b581c9025e114419885f919b101365e28e8704360b9a014c07d05822f142d1856b001a07240f281d5038e26dc014804b073e17844bd804d0302054c198855d0dd901360fb808f00d219e2025cbc50b4615ac32b828709b20cc2014cbc50ad60e6c0eb83bc803f2f147038e870aba059200ecbc504d5002e008801d003e012c07f800b1096003446883a5009a03e41b9802911610136006800b109623441d28623060e168c0e48415005222c4029846d04e2090c026888f1806240c05784950bc20a241de83fb0632186c250404d8c46168c00681c90b1a0c9c1cd80d10d4100a600688d10b4607240d680db005207ec46d83fb1ae1012e00f8011003a002c425800d11a2188c050817d0876223c18e8c031406013402580f901222f944588a1700a603540dd873d00ee2aec481838f17c609c2026c01f00220074005884b02fa223c00688d1014210ec5018c030156188c0498415010a01342e1806f1162121c28c805305121384236841b0e7a0f4c06e401f803a004400f862303ce092c046808786a632fc693833d1e3a050c43e401f8022007405a800d0c4601c400f855512fe003431180710aaa01d60be893500ea1ffa025c5ad0189007e006862300e2105400f804b1e3a03cc43f88390ffe037c597807f00a60e9429b848b08da245c5b486da8097188c04985ad02fa1054006804b01be14dc2af856f0db61afc59e404b855220e43e086bf010e0cfa00fc415001a188c038840d046a01340148f1d18ee007c41c88870ffe037c0258ec4809b06b420a86230b4607240628329048214c42cf84d90abe1bbc02640c5841204940d681c904de05340c282350b46089c1e188510b3e0642005c00b03ca0724065814d08d6188c1a88059050a3334062851681b300543ff40c984de3aea05ac0f5003b007400888790c46168c006886f0aaa24d4433858d073625fc05a89b7031103162f0828681270724310859102ae0312037c4150c4602742e0401d803a21e4008862300de3c74079886680df004420a862300de0d640648093013a15f42e1409d882a188c2c986e70c12178404e40c98392157c2b78233021a2d4431080c5884604ba049c5130c4610642e088b90bc2136424d82c480ff0c7c1238b0b15520d1a03bc3d30189007600882630c46007403f8076806f242c442401d802200dc131801d00ff21e403ccf1d022d007600880c70c4607540ef83130522007406485e1024a055c04081cd1436157c0c6405b872e03ba01bc01103aa077c0e780c7061e00ce3118313010619f42f04029835a07240d086b700f204e431084cd0299007e2d1800d039216341cd87230d4208040cc40138daa0574129807f002500660f7857a8023168c00681c90022007c2b582c10bc603d403886ed0436355c29b801902d206442948527036e195c225839f046a061c09080c10a3a0a8c27d81c5171214e200cc019083a2e645bc8daa803f004401b802900b6007c04980d90066212a06cc385105d024e04980a10576204a049ca6715ce03e400a811d06a61ffa02dc5a300b6152406c897f0576204c1a98235035a072406d8cbf1a4e0f140fd405b801a08d42d181c911a2299c4428c770b1a0e6c1bb89810d621a8414a8299033500a601b80110b46072402d801f0052024c42580f101ff204c06bc353197e349c19e8143103d024e06b8f1d02860cec19e832706a6011c5bc887e8053007c07f80a1109622c4409809300a6292453b811308da2f6c122802918b62dd413940ff8ece005441788cf15e602f435f838710fe1dd41e6871e81cf05341e580bc803f00344688841114e0864404805314922f6c122809314ee044c476801f04e61c8435f87890eca04a202dc5a3039206b411a805b01b2035c06d813903f6068440f83fb11b62a1c65f81131025036e0d680050675035e2a381fd0db6293c05e8c770d7200a4358833b066e062c1068353008e035c1838b2f01b62d2c2478b6881b306b40e4826f029a0f2c05e8005051902f62a38a8915e500ee01d833c80b7003411a81ad0b460724468884100b63c744c8888518ee19b42c6839b0d6e1a8202dc00d043205dc11a81ad0b4607241378209030a0494434859f03221f5c3ac888d036e14a46a7403781ea004200cc1ed035a15ac10d86ed083a214400b822680230044006886f0bc600942a482c10ad6168c00c8837060e12ac2ab803710d6124453986cd0b4d00de41b800d10de07240d6803710e228ac51c8225079600a44818bd5029900de0d681c90d6e01e43368278804b15ac6ab80248033003443785e30ad6168c0f281d5038e00942a482bb0ffa285400c886b092208742d3401986ae0794131800d10de15ac0e4840d03ee006402d806b14560f2c08a8195027605940a380e70236112a012c56b043600da008c025002102ce06180f6812712440298b3917b609140994011801a21bc43c88370a8e00445bc8767165e2bcc52788cf091e1a443cd81ab0995004643c800d10de20dc2a380110ece21c451c8a2b044a00a4059886b081e0f343d7879b16ee1f143af8a730cea024c5f682e502b62cda059c00d10de151c5158a390052129c3b3840d056602cc6598bb3091e24cc3cd80b78f12) (ReplayFast.packedGroup 6 0x2c12689ef0696184c1d3819f07fe0e543c0879480730034019c54f12fe00f2008c0110076204c019800b1096236c37f800b0226093400681c501d20d2c2c381350ce62cd2019c03b007200ca002c005067100ee0208033002200ea022c3270b1a0e6c1bb83790ba2017201dc00d0a9e0114018800b00761fe2022c00d038a153c53385af124e011447a85871302025400584c300010116005854f108600ee01d86da808300cc1a88041005b032c730802c806721e4008804d001a0044019886f0ffa153c0d38a3910e100ce021800d00221ff4005804f038a33744388487022624c421e40118022204c15288d105760032008c011001a103415280450016153c270803310121fe40fc8ae48067002c01989270b02163c1cd858d013e24540014045854a0044020c60d001a153c01980310ffd00ce53382bb110900b606582148023003427082a50ffa06f4437400d8022003406480d700530d4c6a98086801b21e40068011005a00cc014800b060e188c1318415010a0004126839b0b1a19b433980d10c6221c403f8271179e160464d8040806721bc2898032805b002c00680110052098c000866d0c46105404280e107360554318402980f200f441b4011801a004409f802d0052204c46880378016098c37f820f0cda188c055817d081218c2014c00b005a04fc01483071e3a1a1c33686730c4601c401b87ff049a2c2c1938205073607cc5e782710b1e160464d880b008301044e74037841e002a014c02d00260aa4137817d005215bc2af800b000202e43368b3d02ae164408082b5052e0f0a016c0f5109600b409f80f50ff2210478e8839064e188c1cd81f30b0212b458388428067053c0ce402d84de03d40098a6110721afc49580298c46105404e806f0b8610ac212814c802321e40068011004f098c1ac82ad0109004600688370022031c1874011906e1054019400d801600340088353067a0cdc0af8143017231da008c00d0022009c43c800b0a8e049c2068029060e0294527822503f100a62a381db106e010c1ab86e302da047c02f869f01c9009e006803d010a1634022813700c200a2008c8790022009c131886f010a076c0278511054a2fc444b8c63033a1b8435784b70aea3bbc0a08d35027a019c365402783b620dc013816702da00da013c00b106e010c1ab806b00b609fc17e897b031e029200cc04311a900460ed886f009e1444084823d112e318c17486e10d5e12dc777828b02f50036016800d001600444098019004e00e602180050e31006600580f5109602e400a888e8023002c00c81fd007200443fc8af30077233c34980be8023002c01c801903fa00441078838802300642068011008e354a01cc04301961c6435680e68033103407a800b04de005401d8ae706760c6c00c80b90ffd006600582b30db22fec07d838715760934000877505ca0d2c087873a80270aa435680ed0f1a0f22006c00d005a21e45fd8866801b003401680130031009e107884a8033002c3fe820f106d004e0098879028a051c3f3881702b2006432e86b915e50066369839b06f1004e00980430982006443c800b0a8e004c02187fd0072009c0dd826906821d9c2d785ab05a22bcc4678a4f08ee1a4c07d81a316bd00e60218b5101d6039a013c0c301ee11cc0c6401382c6004c0a381450895004e005815d02c6113c0218013014e112c4bd806304f609843238d428027057436a844f008603b4105832d0d960c5c610864706f9003643c800b005a00e41ac8837049a00043368013001a0834136802185fa08e2009c00b03ba028c0138907046600840818203155500362608013046600342bd847108d20b3c08083150349004e26080130095009e0ee81d104d2241c304802680970084051800c80730c4c148804b0016010c073869f0d4a1ab401c815d00ed00b6016808f0016024444280b91861024615580710122024c19380a10676354c2bd847102860ed438e87d6814b182c00540a1864e01c419d8d5302860ed439587d681270c9c22786d502ba19745eb4091864e0aa43ac80a8811f00b4437407786fa2ad42d08c2080970a440218125016500b6016800b009e023c26e80f50096212c6e3859100ee02e4447407785560c9c1cd833b06f2050c3d5404b81ea013c04784dd0a6e0a9405280771f26002c07187ff0096221a047c4b7045901de05280f506b60c9c071833b041a23f4005402d805a01da042c00b106e02e44334077854a013600587fd106e21c405c804b849a000408980e918b635f42c382e50efd00e635286ad01d63bba017c22b009e00e2016c8790ffa00b4115804f054a21c478e8341005e1b6c29b8039842213740a28c9e805f002c349868f0d22290447d87d10efd00b6021829102de09540c2869f0d4a1ab47778413042100a611d86c48023151c1d28b2f0db6123c5b480b7017900363a28039076e241c04083ad0ddd002e008800b005200342b586d7178a03d40bc807d001e01c437580690436214400b8b990b46089c0d681491b5600b40178ebb087500be07c837280530044005802f003e2f14034804b0bc202bc1c7802900fa0b0436b800d10de20dc4358867060e0c740da802d08762c2c02640698ad6048c657404d90ce00a441b8a03063a2f142d1856b00960e3c2f08349068e02bc020824310e204bc0588330805f)) (q (ReplayFast.packedGroup 6 0x1a4403881d300110096005862300060c9c306839b0b1a07cc068858109aa210a00dc003000a20f400d8f1d00b1008e732800280430414454401f8ffe202c2c78204803b002c1fe8edb0226140a00dc003000a20f4306887e8033204c0d4888e802f005c0014007800a001c41e401786a6057a00ac0030dae011c001894502550046002887f002a000a003c0f50007000c003800b0c460014435807b106e021412680010736163433680d110e2003600583fd17be0d0c1a38a3f071e1a543be8630800f002c0068003000e10ec002886b10f2007c433831d002220dc50188048023002c00f8867063a188c034856b000a21ac04d8011071e025c1a48a410036041c43886f5095a163c1fa84ff083e12ec0fa83c68023002c068887107fa044c15084c51a05003600382c110f100262498886800f002c00280030c46026c43587fd001200e4437849310e20ff40898c6f0542001c681400980161ff4002886b0006188c20a8027106e045c78e831d010604442f0809710de02041a28b30800f0e3c26240038006006400580030bc600144358025001a001c4338357024e124413182c10fb22694008839f0bc20e74057806503c600244388ea70a2a20fc62683fd0982008c53d805501761c9c47b81bf0131002600585e3000e219c18e80250ad6163c004886f0a92169c2c0866b083e1fcc222844f0afd00264bd835700121414069814700e50046005800510d612442f18025002221c441f8c4d07fa008c53d8017017615242558a54802f124447b83110d1900462f1856b0b1e0a7432b83bf0b023912006c00b0ad61ff40e2804910e2163c11040038016001443c886b0922000c093800d010a20dc1ad8b79189e093402880110a9e16bc0df873b0efe1d244f78d7d06422a6c08c4011824e076c07085370b5e1ad42d3400d800a21ac2488357001a3c744c08a8510ce076c010400d801a153c01885af10ce06ec044400d80160c4c148835703b6189c2f08065010209dc2d081cc8007002c002886b09221ff466e804910e2163c001800d010a20dc15f835b189e014c126805104fa2f6c138802b15661b22006c00b0b1e0a44189800d002204941198157021a1a5a008c00b059e0b24040808b122a178408686348007002c3fe800510d612444d2830f0d0a0d04467839b0b1a19b433780030b0231142d381c10a962542006c00b0b1e001443584910136003409282330d0a043425c85950cda000c27a84ff075e178428e894108261bba006c00b06260a442c7800500da0b3c16483ab0102022c48a810d000616542cc829316a100160058005002200345e2851303ce01a400b800f06a6061c2908cbf04360f0469383c70c0e1c3c06785e0802f002c002800d003a00440f38513003e219c18e8017049a0c1c55b4017801a00440f3803515ae20da006c011001a002c0028cbf030e0d4c69382c3089615ac2f186eb008a05ac05c815e801b00440028017001a00662f1856b010a00bc1cd8e870a5a228401b400d801600142f1800700d60d5c021800d058215ac43788670a921f6400c80330dd200f401b81691326118c14d403d8d3e163c0b884fd10e1006618e818f072605441188018806f002c22780568067002c0b2851f0baa0bf4180828308ee29e41df4017802e0042017c1651c0e021200bc00b000a07c405680848023002c002801101fa00745e28069002e00bc038800f043603d41078b98805f001400880fd00fa005c0d3886f005e002c03e801d1476007c43388710fb20102017c005178a15ac28384ad01a2266c2f040178b8a0012008c00b000a00442b585e305821bb46ab821b0a6e005c038802d02d2147c293841f0d46163c38c82bb0ff2202c18382250ba900b600585e3043615ac6ab86ed058208bc20e8b99041e379200bc00b000a178c10d856b1aae0b040168c2d1732005c05c8045167900463fe8005001a004415d886e8023004400284e1009e013414789dd19fa00ba008c2a510e100362f18024800b003400280d7006500160068011102600cc01e88d1006e010c0198351019600340024041894e058201ec011006614340ba4037806e212a019c879001b00cc01e801104960a7c006862308fa01c201ec033007a002c008862303ce0034020886f0aaa25fc41b808500020ac41cd866d11420ef431881b10c11010600887dc807b004428984c10c4600f40ec8011001a13e44bf403d801607c441b4033806600f4008862300e200342aa801112fe01d201ec0110066003443780398aaa188c01887fd10ce33141cd858d01a221c2019c0110a1a05d4019402d86a200b2019c011042e003401985370ace2d44086803112fe219c15b839b102e0a641bb4033802214340ce4011802200cc06b887900670034008840d006601042a786e28067003401c8011081a00cc025800b0a9e000401e887110de129c5288225176632cc47a84c2807b002c126800114ce153c4e686df007a27bc1a5868f0d220b943e886130efe1394513404b84c6153c3718109009e0e14042858d0736197c5f884b5193e08cc12f4033906e003401980108073004401c803b81ae21e201cc011054a00342a7803906a6057c206804109c2299c01d404186a60e1465f8d270ef6230a01cc127001a00e4005854f09c2103441b886f03f2293a01eca670a9e00ee36f89cd0d1e) (q (ReplayFast.packedGroup 4 0xc0008353000e15ac2f182c1030e1bac65f8d270896011405c816a800f001c01d8000800f002c0028001000602e401488ba800b005c000c00b0012001c21d8623001a000433680050ad61bb410d807d032614dc0c18332800b002c002800d04c60024003843b007e000433686230006026c3638493032601c4352859f041e09bc0bf400d800e188c006856b0436355c0078b9900060d44311810b1839001e005800900060014003824d017200442b585e305821bb410d8d57060e1a34248887f1b560c9c1cd8aaa8023001400180191161001e0048003000e204c3fc80c10d461c62003c007000600342b585e30dda14dc3a7802d019a08bc420400d857a002600580050012098c000824d017200fc33680110c46004c006801f0016188c336824d00a609f4679820d0d06008c20d88870796064c352814c8027188c0018005100621fc193839b0b1a07cc0c980208023002c004800504c600fc05c800300222de406c826f14920f2c009814c8023002c0028009000219bc05c824d1006357c0088307165e233c136848f16e500260058003000a0054311801b00123c7413780590ff200fc00e8185108612b42c78a2d083d002600a800300122c943fc82510ffd002600586230036000c002809b004a20e4117805902da25fc36e84810aaa) (ReplayFast.packedGroup 1 0x70002001400586230006079c0468353197e349c19e8143017221f2003c00b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2440994 : (runProg 6 (evenMask 217) (s2440994,get4 s2440994 0) p2440994).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h3 h26 h27 h28 h32 h33 h44 h52 h54 h56 h58 h60 h63 h64 h74 h94 h96 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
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
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2440994 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3947,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u65 Z849 65),(R (R Z1788 u3 3) u33 33),(R Z2591 u122 122)⟩,⟨⟨Z287,Z4054,Z287,Z287⟩,Z1022,(R u101 (R u71 Z1997 71) 101),(R Z2856 u120 120)⟩,⟨(R Z464 u26 26),(R u56 Z1186 56),Z2250,Z3261⟩,⟨Z682,Z1509,Z2382,Z3612⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3968,(R u1 Z38 1),(R u1 Z38 1)⟩,Z892,Z1852,Z2643⟩,⟨⟨(R u71 Z322 71),Z4094,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1070 u69 69),(R Z2060 u120 120),(R u121 Z2937 121)⟩,⟨(R Z540 u91 91),(R u57 (R u27 Z1251 27) 57),(R u37 Z2278 37),Z3325⟩,⟨(R u7 Z723 7),Z1594,Z2437,Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3990,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z913,(R u101 Z1890 101),(R u37 Z2719 37)⟩,⟨⟨(R u71 Z361 71),Z4123,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1114,Z2117,(R u57 Z3123 57)⟩,⟨(R Z596 u74 74),(R u27 Z1353 27),Z2336,Z3415⟩,⟨Z765,(R u96 (R Z1658 u94 94) 96),Z2484,Z3769⟩⟩,⟨⟨⟨Z182,Z4012,Z182,Z182⟩,(R Z969 u91 91),(R u101 Z1932 101),Z2799⟩,⟨⟨(R u1 Z402 1),Z4148,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u7 Z1146 7),Z2170,(R (R (R Z3183 u54 54) u58 58) u190 190)⟩,⟨Z641,Z1452,Z2361,Z3495⟩,⟨(R u96 Z800 96),(R Z1737 u33 33),(R u121 Z2529 121),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3951,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z856 65),Z1814,Z2606⟩,⟨⟨Z291,Z4058,Z291,Z291⟩,Z1041,Z2022,(R (R u56 (R (R Z2882 u52 52) u54 54) 56) u184 184)⟩,⟨Z494,(R u56 Z1198 56),Z2256,(R u96 Z3294 96)⟩,⟨(R Z702 u94 94),(R (R Z1522 u26 26) u32 32),(R Z2406 u63 63),Z3635⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3972,(R u1 Z44 1),(R u1 Z44 1)⟩,Z899,Z1858,Z2676⟩,⟨⟨(R u71 Z331 71),Z4106,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1076,(R u57 Z2070 57),(R u121 Z2941 121)⟩,⟨Z547,(R u121 Z1270 121),(R u101 Z2307 101),Z3352⟩,⟨(R u71 Z739 71),(R u96 Z1638 96),(R (R Z2457 u44 44) u176 176),Z3692⟩⟩,⟨⟨⟨Z156,Z3994,Z156,Z156⟩,(R u27 Z922 27),(R u101 Z1896 101),(R u101 Z2734 101)⟩,⟨⟨(R u71 Z365 71),(R Z4131 u63 63),(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1124 u94 94),Z2135,(R u121 Z3137 121)⟩,⟨Z602,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2342,Z3427⟩,⟨Z776,(R u101 (R u65 Z1704 65) 101),Z2488,Z3823⟩⟩,⟨⟨⟨Z186,(R Z4021 u26 26),Z186,Z186⟩,Z976,(R u101 Z1936 101),(R Z2803 u120 120)⟩,⟨⟨(R u65 Z428 65),Z4156,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u71 Z1161 71),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3205 u122 122)⟩,⟨Z652,(R Z1471 u157 157),Z2367,Z3521⟩,⟨(R u96 Z804 96),Z1752,(R (R (R (R Z2562 u52 52) u54 54) u58 58) u178 178),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3955,(R u65 Z26 65),(R u65 Z26 65)⟩,Z868,Z1822,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 Z304 7),(R Z4064 u63 63),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1051,(R u56 Z2028 56),(R u57 Z2924 57)⟩,⟨Z500,(R u96 Z1213 96),Z2264,Z3317⟩,⟨(R u7 Z707 7),(R u27 Z1564 27),Z2414,Z3645⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3978,(R u65 Z65 65),(R u65 Z65 65)⟩,Z904,Z1867,(R (R Z2694 u120 120) u124 124)⟩,⟨⟨(R u7 Z335 7),Z4112,(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R Z1100 u54 54) u150 150),(R Z2086 u33 33),(R (R u121 Z2945 121) u122 122)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R Z1282 u91 91),(R u101 Z2320 101),Z3375⟩,⟨(R u71 Z746 71),(R u96 Z1649 96),Z2462,Z3706⟩⟩,⟨⟨⟨Z160,Z4001,Z160,Z160⟩,(R u27 Z932 27),(R u101 (R Z1904 u69 69) 101),(R u101 Z2745 101)⟩,⟨⟨(R u71 Z369 71),Z4138,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1129,(R (R Z2142 u58 58) u170 170),(R u121 Z3144 121)⟩,⟨(R Z621 u5 5),(R u96 Z1431 96),Z2346,Z3449⟩,⟨(R u96 Z787 96),Z1726,(R u57 Z2499 57),Z3866⟩⟩,⟨⟨⟨Z247,(R Z4026 u26 26),Z247,Z247⟩,(R (R (R Z995 u28 28) u52 52) u148 148),(R u101 Z1940 101),(R u56 Z2810 56)⟩,⟨⟨Z441,(R Z4167 u63 63),Z441,Z441⟩,(R u71 Z1169 71),Z2203,(R (R Z3210 u94 94) u122 122)⟩,⟨Z665,Z1490,Z2371,Z3599⟩,⟨(R u1 Z819 1),Z1756,Z2573,Z3930⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3961,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z880,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2630⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4086,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1058,Z2033,(R u57 Z2928 57)⟩,⟨(R Z515 u3 3),(R Z1231 u120 120),(R Z2273 u124 124),Z3321⟩,⟨(R u7 Z716 7),(R u96 Z1582 96),Z2427,Z3663⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3983,(R Z87 u74 74),(R Z87 u74 74)⟩,Z908,(R u37 Z1876 37),Z2700⟩,⟨⟨(R u7 Z342 7),Z4118,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1105,(R u121 Z2102 121),Z3105⟩,⟨Z582,(R (R Z1338 u74 74) u122 122),Z2330,Z3385⟩,⟨Z754,(R u96 (R Z1654 u94 94) 96),Z2472,Z3753⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4008,(R Z164 u3 3),(R Z164 u3 3)⟩,Z947,(R u37 Z1909 37),Z2788⟩,⟨⟨(R u1 Z389 1),Z4142,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1139 7),(R (R Z2166 u74 74) u122 122),Z3168⟩,⟨Z631,(R (R Z1444 u91 91) u124 124),Z2351,Z3472⟩,⟨Z795,Z1730,(R u121 Z2516 121),Z3900⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z4032 u26 26),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1018,(R u37 (R u7 Z1971 7) 37),Z2847⟩,⟨Z453,(R u71 Z1175 71),Z2219,Z3257⟩,⟨(R Z675 u142 142),(R Z1496 u94 94),Z2375,Z3604⟩,⟨(R Z833 u145 145),Z1763,Z2586,Z3940⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3948,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u65 Z851 65),(R (R Z1791 u3 3) u33 33),(R Z2592 u122 122)⟩,⟨⟨Z288,Z4055,Z288,Z288⟩,Z1025,(R u101 (R u71 Z1999 71) 101),(R u56 Z2869 56)⟩,⟨(R Z465 u26 26),(R u56 Z1189 56),Z2251,Z3262⟩,⟨Z687,Z1510,Z2383,Z3613⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3969,(R u1 Z39 1),(R u1 Z39 1)⟩,Z894,Z1854,Z2644⟩,⟨⟨(R u71 Z327 71),Z4100,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1072 u69 69),(R Z2061 u120 120),(R u121 Z2938 121)⟩,⟨(R Z544 u91 91),(R u57 Z1253 57),(R u37 Z2287 37),Z3327⟩,⟨(R u7 Z725 7),Z1595,Z2439,Z3689⟩⟩,⟨⟨⟨Z141,Z3991,Z141,Z141⟩,Z917,(R u101 Z1891 101),(R (R Z2722 u54 54) u181 181)⟩,⟨⟨(R u71 Z362 71),Z4128,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1115,Z2122,(R u57 Z3124 57)⟩,⟨Z597,(R u27 Z1355 27),Z2339,Z3417⟩,⟨Z769,(R u101 (R u65 Z1692 65) 101),Z2485,Z3818⟩⟩,⟨⟨⟨Z183,Z4015,Z183,Z183⟩,Z970,(R u101 Z1933 101),(R Z2800 u120 120)⟩,⟨⟨(R Z410 u137 137),Z4151,(R Z410 u137 137),(R Z410 u137 137)⟩,(R u7 Z1148 7),Z2181,(R (R (R (R Z3184 u54 54) u58 58) u64 64) u190 190)⟩,⟨Z644,Z1461,Z2362,Z3500⟩,⟨(R u96 Z801 96),Z1749,(R u121 Z2532 121),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3952,(R u65 Z22 65),(R u65 Z22 65)⟩,Z859,Z1817,Z2610⟩,⟨⟨Z293,Z4059,Z293,Z293⟩,(R Z1046 u5 5),(R u56 Z2023 56),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184)⟩,⟨(R u27 Z496 27),(R u56 Z1201 56),Z2258,(R u96 Z3300 96)⟩,⟨(R (R Z703 u74 74) u94 94),(R (R Z1523 u26 26) u32 32),(R Z2408 u63 63),Z3637⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3973,(R u1 Z45 1),(R u1 Z45 1)⟩,Z901,Z1861,Z2677⟩,⟨⟨(R u71 Z332 71),Z4107,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1087,(R u57 Z2074 57),(R u121 Z2942 121)⟩,⟨Z548,(R u121 Z1271 121),(R u101 Z2310 101),Z3353⟩,⟨(R u71 Z740 71),(R u96 Z1639 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3696⟩⟩,⟨⟨⟨Z157,Z3997,Z157,Z157⟩,Z924,(R u101 Z1898 101),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z366 71),Z4133,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1126 u94 94),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3138 121)⟩,⟨Z605,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2343,Z3430⟩,⟨(R Z779 u32 32),Z1712,(R u57 Z2490 57),Z3824⟩⟩,⟨⟨⟨Z187,(R Z4022 u26 26),Z187,Z187⟩,Z982,(R u101 Z1937 101),(R Z2805 u120 120)⟩,⟨⟨(R u65 Z430 65),(R Z4157 u63 63),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u71 Z1163 71),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z3206 u94 94) u122 122)⟩,⟨Z656,(R Z1472 u157 157),Z2368,Z3525⟩,⟨Z811,Z1753,(R (R (R (R Z2563 u52 52) u54 54) u58 58) u178 178),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3958,(R u65 Z31 65),(R u65 Z31 65)⟩,Z871,Z1831,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 Z305 7),Z4080,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1053,Z2029,(R u57 Z2925 57)⟩,⟨(R u27 Z503 27),(R u96 Z1219 96),Z2267,Z3318⟩,⟨(R u7 Z710 7),(R u27 Z1565 27),Z2418,Z3647⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3979 u63 63),(R u65 Z67 65),(R u65 Z67 65)⟩,Z905,Z1868,(R (R Z2695 u120 120) u124 124)⟩,⟨⟨(R u7 Z339 7),(R Z4113 u63 63),(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1101 u54 54) u150 150),(R u121 Z2093 121),(R u121 Z3036 121)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1316,(R u101 Z2322 101),Z3380⟩,⟨(R u71 Z748 71),(R u96 Z1650 96),Z2463,Z3746⟩⟩,⟨⟨⟨Z161,Z4004,Z161,Z161⟩,(R u27 Z935 27),Z1905,Z2748⟩,⟨⟨(R u71 Z370 71),(R Z4139 u63 63),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1132 7),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3149 121)⟩,⟨Z626,(R u96 Z1432 96),Z2347,Z3469⟩,⟨Z788,Z1727,(R u57 Z2503 57),Z3868⟩⟩,⟨⟨⟨Z261,(R Z4027 u26 26),Z261,Z261⟩,(R (R (R Z996 u28 28) u52 52) u148 148),(R u101 Z1941 101),(R u56 Z2813 56)⟩,⟨Z444,(R u71 Z1171 71),Z2206,Z3245⟩,⟨Z667,Z1493,Z2372,Z3601⟩,⟨(R u1 Z821 1),Z1758,Z2579,Z3936⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3962 u26 26),Z35,Z35⟩,Z883,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2632⟩,⟨⟨(R u71 Z319 71),Z4088,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1060,Z2048,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z520,Z1235,(R Z2274 u124 124),Z3322⟩,⟨(R u7 Z719 7),(R u96 Z1583 96),Z2430,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3986,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z909,(R u37 Z1885 37),(R u37 Z2712 37)⟩,⟨⟨(R u7 Z343 7),Z4119,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1108,(R u121 Z2106 121),(R u57 Z3110 57)⟩,⟨(R Z593 u74 74),(R (R (R Z1339 u74 74) u94 94) u122 122),Z2332,Z3386⟩,⟨Z758,(R u96 (R Z1655 u94 94) 96),Z2474,Z3754⟩⟩,⟨⟨⟨Z179,Z4009,Z179,Z179⟩,Z950,(R u37 Z1910 37),Z2796⟩,⟨⟨(R u1 Z395 1),Z4145,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u7 Z1141 7),(R (R Z2167 u74 74) u122 122),(R (R (R (R Z3179 u54 54) u58 58) u64 64) u190 190)⟩,⟨Z632,Z1447,Z2356,Z3475⟩,⟨(R u96 Z796 96),Z1732,(R u121 Z2519 121),Z3902⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z4033 u26 26) u63 63),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1019,(R u37 (R u7 Z1973 7) 37),Z2850⟩,⟨Z455,Z1177,Z2220,Z3258⟩,⟨(R Z676 u142 142),(R Z1497 u94 94),Z2376,Z3608⟩,⟨(R u65 Z840 65),Z1765,(R Z2588 u122 122),Z3941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3949,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u65 Z853 65),Z1799,(R Z2593 u122 122)⟩,⟨⟨Z289,Z4056,Z289,Z289⟩,Z1028,(R u101 (R u71 Z2000 71) 101),(R (R (R u56 (R (R Z2880 u52 52) u54 54) 56) u64 64) u184 184)⟩,⟨(R Z466 u26 26),Z1194,Z2253,Z3263⟩,⟨(R (R Z699 u74 74) u94 94),Z1520,Z2386,Z3632⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3970,(R u1 Z41 1),(R u1 Z41 1)⟩,Z895,Z1855,Z2645⟩,⟨⟨(R u71 Z328 71),(R Z4102 u63 63),(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1074 u69 69),Z2064,(R u121 Z2939 121)⟩,⟨(R Z545 u91 91),(R u57 Z1254 57),(R Z2299 u173 173),Z3328⟩,⟨(R u71 Z733 71),(R Z1605 u91 91),Z2450,Z3690⟩⟩,⟨⟨⟨Z153,Z3992,Z153,Z153⟩,Z918,(R u101 Z1892 101),(R u101 Z2729 101)⟩,⟨⟨(R u71 Z363 71),Z4129,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1121,Z2124,(R u121 Z3132 121)⟩,⟨(R Z598 u74 74),(R u27 Z1358 27),Z2340,Z3424⟩,⟨Z771,(R u101 (R u65 Z1698 65) 101),Z2486,Z3820⟩⟩,⟨⟨⟨Z184,(R Z4016 u63 63),Z184,Z184⟩,Z971,(R u101 Z1934 101),(R Z2801 u120 120)⟩,⟨⟨(R u65 Z424 65),(R Z4152 u63 63),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1149 7),Z2188,Z3187⟩,⟨(R Z647 u69 69),(R Z1469 u157 157),Z2365,Z3501⟩,⟨Z802,Z1750,Z2541,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3953,(R u65 Z23 65),(R u65 Z23 65)⟩,Z864,Z1818,Z2613⟩,⟨⟨(R Z296 u69 69),Z4060,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1049 u5 5),Z2024,(R (R (R u56 (R (R Z2885 u52 52) u54 54) 56) u64 64) u184 184)⟩,⟨Z497,(R Z1203 u32 32),Z2260,(R u96 Z3306 96)⟩,⟨(R (R Z704 u74 74) u94 94),(R (R Z1526 u26 26) u32 32),Z2409,Z3641⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3974,(R Z61 u130 130),(R Z61 u130 130)⟩,Z902,Z1865,Z2683⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4108,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R Z1098 u54 54) u150 150),(R u57 Z2076 57),(R u121 Z2943 121)⟩,⟨Z551,(R u121 Z1279 121),(R u101 Z2311 101),Z3357⟩,⟨(R u71 Z742 71),(R u96 Z1641 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3701⟩⟩,⟨⟨⟨Z158,(R Z3998 u63 63),Z158,Z158⟩,(R u27 Z926 27),(R u101 Z1899 101),(R u101 Z2738 101)⟩,⟨⟨(R u71 Z367 71),Z4134,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1127 u94 94),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3142 121)⟩,⟨Z609,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2344,Z3443⟩,⟨(R Z782 u32 32),Z1723,(R u57 Z2493 57),Z3825⟩⟩,⟨⟨⟨Z189,(R Z4024 u26 26),Z189,Z189⟩,(R (R (R Z992 u28 28) u52 52) u148 148),(R u101 Z1938 101),Z2806⟩,⟨⟨(R u65 Z431 65),Z4160,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u71 Z1165 71),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3207 u94 94) u122 122)⟩,⟨Z663,(R Z1473 u157 157),Z2369,Z3545⟩,⟨(R u1 Z814 1),Z1754,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3959 u63 63),(R u65 Z32 65),(R u65 Z32 65)⟩,Z876,(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 Z314 7),Z4083,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1054,(R u56 Z2030 56),(R u57 Z2926 57)⟩,⟨(R u27 Z509 27),(R u96 Z1222 96),(R Z2270 u124 124),Z3319⟩,⟨(R u7 Z713 7),(R (R Z1577 u32 32) u63 63),Z2420,Z3651⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3980,(R u65 Z68 65),(R u65 Z68 65)⟩,Z906,Z1869,(R (R Z2698 u120 120) u124 124)⟩,⟨⟨(R u7 Z340 7),Z4114,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1102 u54 54) u150 150),(R u121 Z2096 121),(R u121 Z3037 121)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R Z1336 u94 94) u122 122),Z2325,Z3382⟩,⟨(R u71 Z749 71),(R u96 Z1651 96),Z2465,Z3750⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4005,(R Z162 u3 3),(R Z162 u3 3)⟩,(R Z940 u3 3),(R u37 Z1906 37),Z2784⟩,⟨⟨Z386,Z4140,Z386,Z386⟩,(R u7 Z1135 7),Z2145,(R u121 Z3150 121)⟩,⟨Z628,Z1434,Z2348,Z3470⟩,⟨(R u96 Z790 96),Z1728,(R u57 Z2506 57),Z3896⟩⟩,⟨⟨⟨Z264,(R Z4028 u26 26),Z264,Z264⟩,Z1010,Z1957,(R Z2832 u63 63)⟩,⟨Z447,(R u71 Z1172 71),Z2217,Z3253⟩,⟨Z668,(R Z1494 u94 94),Z2373,Z3602⟩,⟨(R u1 Z823 1),Z1760,Z2580,(R Z3938 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3964,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z885 u26 26),Z1846,Z2641⟩,⟨⟨(R u71 Z320 71),Z4090,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1064,Z2055,(R u121 Z2935 121)⟩,⟨Z523,(R u57 (R u27 Z1248 27) 57),(R Z2275 u124 124),Z3323⟩,⟨(R u7 Z720 7),(R u96 Z1588 96),Z2432,Z3666⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3987,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z910,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u37 Z2714 37)⟩,⟨⟨(R u7 Z344 7),Z4121,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1109,(R u121 Z2109 121),(R u57 Z3111 57)⟩,⟨(R Z594 u74 74),(R (R (R Z1340 u74 74) u94 94) u122 122),Z2333,Z3390⟩,⟨Z759,(R u96 (R Z1656 u94 94) 96),Z2482,Z3756⟩⟩,⟨⟨⟨Z180,Z4010,Z180,Z180⟩,(R Z964 u91 91),(R u37 Z1912 37),Z2797⟩,⟨⟨(R u1 Z396 1),(R Z4146 u63 63),(R u1 Z396 1),(R u1 Z396 1)⟩,(R u7 Z1143 7),(R (R Z2168 u74 74) u122 122),(R (R (R (R Z3180 u54 54) u58 58) u64 64) u190 190)⟩,⟨Z635,Z1449,Z2358,Z3488⟩,⟨(R u96 Z798 96),(R Z1734 u33 33),(R u121 Z2523 121),(R Z3904 u26 26)⟩⟩,⟨⟨⟨Z284,Z4052,Z284,Z284⟩,Z1020,(R u37 (R u7 Z1974 7) 37),(R Z2853 u120 120)⟩,⟨Z458,Z1182,Z2221,Z3259⟩,⟨(R Z678 u142 142),(R Z1498 u94 94),Z2377,Z3609⟩,⟨(R u65 Z843 65),Z1773,(R Z2589 u122 122),(R Z3942 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3950,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u65 Z854 65),Z1813,Z2594⟩,⟨⟨Z290,Z4057,Z290,Z290⟩,Z1032,Z2011,(R (R (R u56 (R (R Z2881 u52 52) u54 54) 56) u64 64) u184 184)⟩,⟨Z493,(R u56 Z1195 56),Z2254,Z3293⟩,⟨(R (R Z701 u74 74) u94 94),(R (R Z1521 u26 26) u32 32),Z2389,Z3633⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3971,(R u1 Z43 1),(R u1 Z43 1)⟩,Z897,Z1857,Z2646⟩,⟨⟨(R u71 Z330 71),Z4105,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1075 u69 69),(R u57 Z2067 57),(R u121 Z2940 121)⟩,⟨Z546,(R u121 Z1268 121),(R u101 Z2304 101),Z3351⟩,⟨(R u71 Z736 71),(R u96 Z1637 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3691⟩⟩,⟨⟨⟨Z155,Z3993,Z155,Z155⟩,(R u27 Z919 27),(R u101 Z1895 101),(R u101 Z2732 101)⟩,⟨⟨(R u71 Z364 71),(R Z4130 u63 63),(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1123 u94 94),Z2126,(R u121 Z3136 121)⟩,⟨Z599,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2341,Z3425⟩,⟨Z773,(R u101 (R u65 Z1703 65) 101),Z2487,Z3821⟩⟩,⟨⟨⟨Z185,(R Z4018 u26 26),Z185,Z185⟩,Z973,(R u101 Z1935 101),(R Z2802 u120 120)⟩,⟨⟨(R u65 Z427 65),Z4153,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u71 Z1158 71),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3198⟩,⟨(R Z651 u69 69),(R Z1470 u157 157),Z2366,Z3506⟩,⟨(R u96 Z803 96),Z1751,Z2551,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3954,(R u65 Z25 65),(R u65 Z25 65)⟩,Z865,Z1819,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R Z298 u69 69),Z4063,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1050,(R u56 Z2025 56),(R u57 Z2923 57)⟩,⟨(R u27 Z499 27),(R u96 Z1210 96),Z2262,(R (R Z3311 u120 120) u124 124)⟩,⟨Z705,Z1553,Z2411,Z3644⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3975,(R u65 Z64 65),(R u65 Z64 65)⟩,Z903,Z1866,Z2689⟩,⟨⟨Z334,Z4109,Z334,Z334⟩,(R (R Z1099 u54 54) u150 150),(R u57 Z2080 57),(R u121 Z2944 121)⟩,⟨Z557,(R u121 Z1280 121),(R u101 Z2317 101),Z3359⟩,⟨(R u71 Z745 71),(R u96 Z1642 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3703⟩⟩,⟨⟨⟨Z159,(R Z3999 u26 26),Z159,Z159⟩,(R u27 Z928 27),(R u101 Z1901 101),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z368 71),Z4135,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1128 u94 94),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3143 121)⟩,⟨Z618,(R (R (R u27 Z1367 27) u59 59) u155 155),Z2345,Z3446⟩,⟨Z785,Z1724,(R u57 Z2497 57),Z3854⟩⟩,⟨⟨⟨Z190,(R Z4025 u26 26),Z190,Z190⟩,(R (R (R Z994 u28 28) u52 52) u148 148),(R u101 Z1939 101),(R u56 Z2807 56)⟩,⟨⟨(R Z436 u74 74),(R Z4161 u63 63),(R Z436 u74 74),(R Z436 u74 74)⟩,(R u71 Z1167 71),Z2197,(R (R Z3209 u94 94) u122 122)⟩,⟨Z664,Z1487,Z2370,Z3598⟩,⟨(R u1 Z817 1),Z1755,(R (R (R (R Z2567 u52 52) u54 54) u58 58) u178 178),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3960,(R u65 Z33 65),(R u65 Z33 65)⟩,Z877,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2621⟩,⟨⟨(R u7 Z315 7),Z4084,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1056,(R u56 Z2031 56),(R u57 Z2927 57)⟩,⟨(R u27 Z512 27),(R u96 Z1225 96),(R Z2272 u124 124),Z3320⟩,⟨(R u7 Z714 7),(R u96 Z1581 96),Z2424,Z3661⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3981 u26 26),(R u65 Z71 65),(R u65 Z71 65)⟩,Z907,Z1870,(R (R Z2699 u120 120) u124 124)⟩,⟨⟨(R u7 Z341 7),Z4115,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1103,(R u121 Z2100 121),(R u121 Z3039 121)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z1337 u74 74) u94 94) u122 122),Z2329,Z3384⟩,⟨(R u71 Z751 71),(R u96 (R Z1653 u94 94) 96),Z2468,Z3752⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4007,(R Z163 u3 3),(R Z163 u3 3)⟩,Z944,(R u37 Z1907 37),Z2786⟩,⟨⟨Z387,Z4141,Z387,Z387⟩,(R u7 Z1137 7),(R Z2164 u122 122),Z3158⟩,⟨Z629,(R u96 Z1437 96),Z2349,Z3471⟩,⟨(R u96 Z794 96),Z1729,(R Z2511 u33 33),Z3898⟩⟩,⟨⟨⟨Z267,(R Z4029 u26 26),Z267,Z267⟩,Z1017,(R u37 (R u7 Z1962 7) 37),Z2843⟩,⟨Z451,(R u71 Z1174 71),Z2218,Z3256⟩,⟨Z671,(R Z1495 u94 94),Z2374,Z3603⟩,⟨(R u1 Z827 1),Z1761,Z2583,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3967,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z889 u26 26),Z1848,Z2642⟩,⟨⟨(R u71 Z321 71),Z4092,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1067,(R Z2058 u120 120),(R u121 Z2936 121)⟩,⟨Z526,(R u57 (R u27 Z1250 27) 57),Z2276,Z3324⟩,⟨(R u7 Z722 7),(R u96 Z1589 96),Z2435,Z3668⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3989,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z911,(R u101 Z1889 101),(R u37 Z2716 37)⟩,⟨⟨(R Z360 u136 136),Z4122,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1112,Z2112,(R u57 Z3112 57)⟩,⟨(R Z595 u74 74),(R u27 Z1352 27),Z2335,Z3412⟩,⟨Z762,(R u96 Z1657 96),Z2483,Z3757⟩⟩,⟨⟨⟨Z181,Z4011,Z181,Z181⟩,(R Z967 u91 91),(R (R Z1931 u54 54) u166 166),Z2798⟩,⟨⟨(R u1 Z398 1),Z4147,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1145 7),(R (R Z2169 u74 74) u122 122),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z637,Z1450,Z2359,Z3491⟩,⟨Z799,(R Z1735 u33 33),(R u121 Z2525 121),Z3908⟩⟩,⟨⟨⟨Z285,Z4053,Z285,Z285⟩,Z1021,(R u101 (R u71 Z1988 71) 101),(R Z2855 u120 120)⟩,⟨(R Z461 u26 26),Z1183,Z2222,Z3260⟩,⟨Z680,Z1508,Z2379,Z3610⟩,⟨(R u65 Z845 65),(R (R Z1787 u3 3) u33 33),Z2590,Z3944⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2440994 ok2440994)
