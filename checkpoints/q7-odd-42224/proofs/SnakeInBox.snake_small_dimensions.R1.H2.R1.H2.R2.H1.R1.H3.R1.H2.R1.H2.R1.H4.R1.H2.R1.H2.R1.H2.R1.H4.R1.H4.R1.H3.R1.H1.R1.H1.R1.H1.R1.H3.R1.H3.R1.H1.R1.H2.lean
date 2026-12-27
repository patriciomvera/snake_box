import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1630403) (lf 130307900350637) (lf 16913465468)) (node (lf 46732801187861) (lf 132506252353741) (lf 208915598884972) (lf 46732801187861)) (node (lf 123708011454609) (lf 123709622395033) (lf 3342667) (lf 123708011454609)) (node (lf 26941055115281) (lf 6778806307) (lf 1523864) (lf 26941055115281))) (node (node (lf 13221601413) (lf 8412634141899923931268) (lf 1080995317913600174) (lf 13221601413)) (node (lf 1252047976952643590) (lf 1744981) (lf 141304224555201) (lf 1252047976952643590)) (node (lf 55528088969221) (lf 53332555767885) (lf 3440993) (lf 55528088969221)) (node (lf 417811) (lf 1062977070778040484) (lf 16644276252) (lf 417811))) (node (node (lf 9740205138888510980100) (lf 8560262138234951729288) (lf 811059) (lf 9740205138888510980100)) (node (lf 1286173) (lf 990909030104334484) (lf 3547567) (lf 1286173)) (node (lf 6912548903) (lf 123709890928797) (lf 3359091) (lf 6912548903)) (node (lf 16711590041) (lf 57731273498697) (lf 1695936) (lf 16711590041))) (node (node (lf 5436088337) (lf 14832738501) (lf 16577781975) (lf 5436088337)) (node (lf 14966579355) (lf 53332287348809) (lf 3375413) (lf 14966579355)) (node (lf 103915460059301) (lf 1008928926708908190) (lf 3441023) (lf 103915460059301)) (node (lf 1126002723126591642) (lf 136905372803241) (lf 14228774996) (lf 1126002723126591642)))) (node (node (node (lf 1597573) (lf 55531042054213) (lf 132507057823917) (lf 1597573)) (node (lf 117108525670547) (lf 8855446076609906966728) (lf 1153060609606910172) (lf 117108525670547)) (node (lf 15235063971) (lf 1794139) (lf 3473749) (lf 15235063971)) (node (lf 132503030849709) (lf 15772459235) (lf 13423018056) (lf 132503030849709))) (node (node (lf 7231862348606289805445) (lf 127008023060679) (lf 141303419363505) (lf 7231862348606289805445)) (node (lf 711652314142883974) (lf 12544200349672429731860) (lf 141303419248833) (lf 711652314142883974)) (node (lf 125905424130211) (lf 68725987057693) (lf 3391845) (lf 125905424130211)) (node (lf 1482805) (lf 1892455) (lf 12886310956) (lf 1482805))) (node (node (lf 7379454313395251101828) (lf 1794253) (lf 2023651) (lf 7379454313395251101828)) (node (lf 88521223397517) (lf 12617996333166656897094) (lf 3244303) (lf 88521223397517)) (node (lf 1384489) (lf 139103053717709) (lf 3449251) (lf 1384489)) (node (lf 16711491737) (lf 132506789404901) (lf 15302393956) (lf 16711491737))) (node (node (lf 11879587985) (lf 14832738445) (lf 1153058410315186392) (lf 11879587985)) (node (lf 158336117121040) (lf 119311441764505) (lf 3506485) (lf 158336117121040)) (node (lf 130304812884133) (lf 12986944728738600517664) (lf 1572999) (lf 130304812884133)) (node (lf 103916399599773) (lf 16846282987) (lf 16913129596) (lf 103916399599773)))) (node (node (node (lf 1597587) (lf 112713432342661) (lf 130307497500845) (lf 1597587)) (node (lf 117108525670533) (lf 5704933395) (lf 1153060608667254972) (lf 117108525670533)) (node (lf 8338730055520019054755) (lf 14832853147) (lf 3408215) (lf 8338730055520019054755)) (node (lf 132504104607917) (lf 15772442787) (lf 14362542166) (lf 132504104607917))) (node (node (lf 581639) (lf 1646665) (lf 9445818464107210014896) (lf 581639)) (node (lf 14563877013) (lf 119311307530437) (lf 3195139) (lf 14563877013)) (node (lf 125905692598437) (lf 123709890978005) (lf 3408231) (lf 125905692598437)) (node (lf 1387137825643986964) (lf 13208337187768711561254) (lf 16107601972) (lf 1387137825643986964))) (node (node (lf 112711552966797) (lf 1053962173398220994) (lf 2056403) (lf 112711552966797)) (node (lf 8117288054694580748428) (lf 8191327264458147414166) (lf 3227927) (lf 8117288054694580748428)) (node (lf 102816082665643) (lf 9298167940976811344076) (lf 3391869) (lf 102816082665643)) (node (lf 103916399648923) (lf 136905372803303) (lf 16913006716) (lf 103916399648923))) (node (node (lf 5570224147) (lf 909391) (lf 16980599019) (lf 5570224147)) (node (lf 123705863954585) (lf 136903762043033) (lf 3473719) (lf 123705863954585)) (node (lf 8707709974640019669132) (lf 9445746397716005191888) (lf 1966215) (lf 8707709974640019669132)) (node (lf 106115557073053) (lf 68726792478765) (lf 16107962464) (lf 106115557073053)))) (node (node (node (lf 10000343173) (lf 117111747289221) (lf 1648378493627318350) (lf 10000343173)) (node (lf 7822230218758660702340) (lf 14295916691) (lf 141304224751841) (lf 7822230218758660702340)) (node (lf 29140078370853) (lf 1810525) (lf 3539287) (lf 29140078370853)) (node (lf 1466419) (lf 13134550210374361710628) (lf 1966232) (lf 1466419))) (node (node (lf 1630343) (lf 99135754527527676485877828) (lf 1007715) (lf 1630343)) (node (lf 102814874558611) (lf 121510330671253) (lf 3350935) (lf 102814874558611)) (node (lf 8412526037914533249156) (lf 121510733455517) (lf 3309933) (lf 8412526037914533249156)) (node (lf 319511) (lf 8781695141208057757862) (lf 1572931) (lf 319511))) (node (node (lf 1433745) (lf 7315496973) (lf 1728691) (lf 1433745)) (node (lf 8117414157133615890572) (lf 9076798001593970114710) (lf 3277089) (lf 8117414157133615890572)) (node (lf 1053937981860438178) (lf 6510338135) (lf 3506557) (lf 1053937981860438178)) (node (lf 1126003273486450858) (lf 136905372803301) (lf 2031811) (lf 1126003273486450858))) (node (node (lf 29139004465171) (lf 1958095) (lf 16846119099) (lf 29139004465171)) (node (lf 106113677893777) (lf 136903762026697) (lf 3457353) (lf 106113677893777)) (node (lf 16040452267) (lf 9445746396616225063072) (lf 10470227996) (lf 16040452267)) (node (lf 139100905906333) (lf 132507057873125) (lf 16108011622) (lf 139100905906333))))) (node (node (node (node (lf 1106053) (lf 1728707) (lf 139104127639725) (lf 1106053)) (node (lf 46732801122309) (lf 132506252353737) (lf 208915598884956) (lf 46732801122309)) (node (lf 11208532131) (lf 136904298930329) (lf 3178833) (lf 11208532131)) (node (lf 167129056116752) (lf 7181492323) (lf 1573016) (lf 167129056116752))) (node (node (lf 11074183301) (lf 8412670172895966150788) (lf 1076488969238724782) (lf 11074183301)) (node (lf 87421443301523) (lf 48933972369477) (lf 141303956250849) (lf 87421443301523)) (node (lf 55528894341157) (lf 68725987057749) (lf 3490145) (lf 55528894341157)) (node (lf 12550840499) (lf 1044961022799544484) (lf 12886278184) (lf 12550840499))) (node (node (lf 110511187370117) (lf 8560262142083443769480) (lf 679987) (lf 110511187370117)) (node (lf 10478164982626875818004) (lf 990910679573102740) (lf 3227913) (lf 10478164982626875818004)) (node (lf 127004935774371) (lf 139103322218701) (lf 3391859) (lf 127004935774371)) (node (lf 12953395353) (lf 57731273498665) (lf 14228652116) (lf 12953395353))) (node (node (lf 10805715081) (lf 15906480325) (lf 16712130777) (lf 10805715081)) (node (lf 14966579351) (lf 53332287332425) (lf 3391797) (lf 14966579351)) (node (lf 130303739125925) (lf 1008928926440472734) (lf 1245191) (lf 130303739125925)) (node (lf 106115557187757) (lf 132506789159081) (lf 1966287) (lf 106115557187757)))) (node (node (node (lf 1204359) (lf 55531042086981) (lf 139104396091597) (lf 1204359)) (node (lf 86321931657349) (lf 1728595) (lf 1153060609606910140) (lf 86321931657349)) (node (lf 11476983971) (lf 14967087323) (lf 3490133) (lf 11476983971)) (node (lf 132504104607919) (lf 15369789603) (lf 1245263) (lf 132504104607919))) (node (node (lf 73735) (lf 7896134315035445444742) (lf 132507057660081) (lf 73735)) (node (lf 10805780631) (lf 12544182333624451366932) (lf 1157563659344281824) (lf 10805780631)) (node (lf 99517413499043) (lf 68725718556749) (lf 3457381) (lf 99517413499043)) (node (lf 169328347856932) (lf 61029808365639) (lf 116559775957036) (lf 169328347856932))) (node (node (lf 95117487743109) (lf 1925325) (lf 2023635) (lf 95117487743109)) (node (lf 121506840682651) (lf 12617996333166656897046) (lf 3260687) (lf 121506840682651)) (node (lf 10920688686960707141640) (lf 121510330736797) (lf 3187075) (lf 10920688686960707141640)) (node (lf 105565197238424) (lf 136904835916005) (lf 15436611686) (lf 105565197238424))) (node (node (lf 7674638256168252833928) (lf 8707854109071898083468) (lf 1024123) (lf 7674638256168252833928)) (node (lf 88521357631641) (lf 136904298930391) (lf 3522869) (lf 88521357631641)) (node (lf 6936768500368374268044) (lf 12986944728738332016672) (lf 1597575) (lf 6936768500368374268044)) (node (lf 139100906021037) (lf 9224444023324234498218) (lf 16644735060) (lf 139100906021037)))) (node (node (node (lf 1597603) (lf 125908377215173) (lf 139104127393965) (lf 1597603)) (node (lf 117110136348821) (lf 6107619411) (lf 1007727) (lf 117110136348821)) (node (lf 1351717) (lf 16846151899) (lf 3424599) (lf 1351717)) (node (lf 132503030833297) (lf 1876069) (lf 15033630816) (lf 132503030833297))) (node (node (lf 1122439) (lf 44535120453701) (lf 9445818464107209818288) (lf 1122439)) (node (lf 10805780617) (lf 121510330785989) (lf 3227907) (lf 10805780617)) (node (lf 125905692565637) (lf 139103322218715) (lf 3424615) (lf 125905692565637)) (node (lf 169328347742228) (lf 13208364209916567142438) (lf 16644472884) (lf 169328347742228))) (node (node (lf 918828891648401540) (lf 5436448837) (lf 2056371) (lf 918828891648401540)) (node (lf 8117414157133615939732) (lf 9076798002144061571222) (lf 3277079) (lf 8117414157133615939732)) (node (lf 102815948431523) (lf 1826911) (lf 3416479) (lf 102815948431523)) (node (lf 102816351084699) (lf 132506789404873) (lf 14228676692) (lf 102816351084699))) (node (node (lf 10134659219) (lf 1712335) (lf 16980599003) (lf 10134659219)) (node (lf 123708011454623) (lf 123709622493385) (lf 3522871) (lf 123708011454623)) (node (lf 8707709976289488437388) (lf 9445746397716005191840) (lf 2031623) (lf 8707709976289488437388)) (node (lf 139101174472877) (lf 68726792429645) (lf 16644833376) (lf 139101174472877)))) (node (node (node (lf 11074084997) (lf 125907840311429) (lf 132507192090855) (lf 11074084997)) (node (lf 7822230220957885309060) (lf 14698602707) (lf 141304224751809) (lf 7822230220957885309060)) (node (lf 55528357437477) (lf 53332555817045) (lf 3318163) (lf 55528357437477)) (node (lf 434227) (lf 13134568224772871192612) (lf 2031768) (lf 434227))) (node (node (lf 1122313) (lf 99135754527527676485877768) (lf 1007699) (lf 1122313)) (node (lf 120409073885339) (lf 990910679573217476) (lf 3449251) (lf 120409073885339)) (node (lf 8412526040113757855876) (lf 139103053766813) (lf 3211631) (lf 8412526040113757855876)) (node (lf 170427658059798) (lf 9076843046387410583718) (lf 1597632) (lf 170427658059798))) (node (node (lf 1433759) (lf 14027432133) (lf 1126035161941164210) (lf 1433759)) (node (lf 10805829787) (lf 1777753) (lf 3408169) (lf 10805829787)) (node (lf 1053944579064422562) (lf 123710025195735) (lf 3539325) (lf 1053944579064422562)) (node (lf 1126003273486450842) (lf 132506789388489) (lf 16913031292) (lf 1126003273486450842))) (node (node (lf 46732801122323) (lf 53331750395977) (lf 1135045110511911098) (lf 46732801122323)) (node (lf 123708011454621) (lf 119311307448473) (lf 3195211) (lf 123708011454621)) (node (lf 16040452263) (lf 1859683) (lf 11275534376) (lf 16040452263)) (node (lf 9298023808193998979228) (lf 139104396091627) (lf 16644882534) (lf 9298023808193998979228))))) (node (node (node (node (lf 1204357) (lf 1859779) (lf 139104396091621) (lf 1204357)) (node (lf 86321931657363) (lf 132505178546321) (lf 1711436586065690716) (lf 86321931657363)) (node (lf 11476967587) (lf 136903761928345) (lf 3391829) (lf 11476967587)) (node (lf 97318524526761) (lf 6913024035) (lf 1245251) (lf 97318524526761))) (node (node (lf 13221666949) (lf 1630279) (lf 132507192107217) (lf 13221666949)) (node (lf 118207768879251) (lf 46734814781461) (lf 141303956250817) (lf 118207768879251)) (node (lf 55528894275589) (lf 53332555767837) (lf 3514795) (lf 55528894275589)) (node (lf 12550824099) (lf 1062975421309026468) (lf 16107503656) (lf 12550824099))) (node (node (lf 110512261177481) (lf 8560262142083443753096) (lf 1666398938913718322) (lf 110512261177481)) (node (lf 10478164982626875768844) (lf 1761367) (lf 3162383) (lf 10478164982626875768844)) (node (lf 127005338427555) (lf 123709890863261) (lf 3473779) (lf 127005338427555)) (node (lf 16711688361) (lf 57731273269289) (lf 14362869846) (lf 16711688361))) (node (node (lf 11879456905) (lf 13758931085) (lf 17249018073) (lf 11879456905)) (node (lf 53328528777233) (lf 119311441764553) (lf 3424565) (lf 53328528777233)) (node (lf 103915728511141) (lf 1843297) (lf 1245319) (lf 103915728511141)) (node (lf 106115557187741) (lf 16040960235) (lf 2031695) (lf 106115557187741)))) (node (node (node (lf 1335431) (lf 55531042021381) (lf 139104396091565) (lf 1335431)) (node (lf 117108525703317) (lf 5839167571) (lf 1153060609606779068) (lf 117108525703317)) (node (lf 12013854883) (lf 14832853203) (lf 3539285) (lf 12013854883)) (node (lf 97318390276241) (lf 15772475619) (lf 1695896) (lf 97318390276241))) (node (node (lf 188423) (lf 8486430125394151096454) (lf 132506789224625) (lf 188423)) (node (lf 10268876937) (lf 12544200348022960848916) (lf 1157563658807279808) (lf 10268876937)) (node (lf 125905692565667) (lf 68725718556701) (lf 3539301) (lf 125905692565667)) (node (lf 169328347856916) (lf 13208364209916567371846) (lf 16644407340) (lf 169328347856916))) (node (node (lf 95118293049477) (lf 1794243) (lf 2023603) (lf 95118293049477)) (node (lf 121506572230797) (lf 12617969311018801217558) (lf 3293455) (lf 121506572230797)) (node (lf 10920940892388331929636) (lf 139103053717661) (lf 3219847) (lf 10920940892388331929636)) (node (lf 136352328220840) (lf 128108608659657) (lf 1966272) (lf 136352328220840))) (node (node (lf 1543675923) (lf 663631) (lf 8389615723) (lf 1543675923)) (node (lf 106113677910173) (lf 123709622509721) (lf 3359031) (lf 106113677910173)) (node (lf 8707709976289488486564) (lf 141302345474265) (lf 1695879) (lf 8707709976289488486564)) (node (lf 139100906021021) (lf 1941613) (lf 138552693194836) (lf 139100906021021)))) (node (node (node (lf 873787397950718084) (lf 117111478853765) (lf 1957999) (lf 873787397950718084)) (node (lf 6641530511650192507012) (lf 14430150867) (lf 210014909087838) (lf 6641530511650192507012)) (node (lf 29139809902627) (lf 14967070875) (lf 3473751) (lf 29139809902627)) (node (lf 132504104607913) (lf 13134568226422340206660) (lf 15302066276) (lf 132504104607913))) (node (node (lf 1237127) (lf 40136939708425) (lf 9445818464106941382832) (lf 1237127)) (node (lf 7969714099905612644488) (lf 117112149942421) (lf 3252619) (lf 7969714099905612644488)) (node (lf 6641602578041397330052) (lf 123709890977949) (lf 3457383) (lf 6641602578041397330052)) (node (lf 12148056213) (lf 9076870068535266394310) (lf 1573050) (lf 12148056213))) (node (node (lf 148439304372230) (lf 6241787981) (lf 1859795) (lf 148439304372230)) (node (lf 8117414157133615939724) (lf 9076770979996205891734) (lf 3490077) (lf 8117414157133615939724)) (node (lf 129205167038635) (lf 53332690034775) (lf 3441021) (lf 129205167038635)) (node (lf 138001260044443) (lf 132506789404841) (lf 1966275) (lf 138001260044443))) (node (node (lf 7748434236364146507923) (lf 1695943) (lf 16980598971) (lf 7748434236364146507923)) (node (lf 106113677893785) (lf 136904298930389) (lf 3547567) (lf 106113677893785)) (node (lf 16040468655) (lf 9445746397716005126304) (lf 2031751) (lf 16040468655)) (node (lf 139101174472861) (lf 68726792429613) (lf 16107995236) (lf 139101174472861)))) (node (node (node (lf 13221568645) (lf 125908377182341) (lf 132507192058031) (lf 13221568645)) (node (lf 1237015) (lf 14430134419) (lf 141304224686305) (lf 1237015)) (node (lf 29139809902597) (lf 68725987057755) (lf 3375457) (lf 29139809902597)) (node (lf 3557187619) (lf 13134568226422339960868) (lf 16912679036) (lf 3557187619))) (node (node (lf 40134925950981) (lf 8560262142083443769540) (lf 1007667) (lf 40134925950981)) (node (lf 102815008776339) (lf 990910679573217428) (lf 3482023) (lf 102815008776339)) (node (lf 1368103) (lf 123709890928845) (lf 3285391) (lf 1368103)) (node (lf 12953493657) (lf 9076870068535266164902) (lf 13423345736) (lf 12953493657))) (node (node (lf 927837191354318982) (lf 14832771277) (lf 16712130791) (lf 927837191354318982)) (node (lf 10805829783) (lf 53332287348821) (lf 3457321) (lf 10805829783)) (node (lf 1417261) (lf 123710025195679) (lf 3359103) (lf 1417261)) (node (lf 1126003273486385306) (lf 136904835899593) (lf 16107765832) (lf 1126003273486385306))) (node (node (lf 29139004465157) (lf 53331750363153) (lf 2072701) (lf 29139004465157)) (node (lf 106113677861009) (lf 136903762026649) (lf 3244363) (lf 106113677861009)) (node (lf 1071953480082866342) (lf 6913040483) (lf 11543969836) (lf 1071953480082866342)) (node (lf 1153027620096835744) (lf 132507057873069) (lf 2031856) (lf 1153027620096835744))))) (node (node (node (node (lf 1335429) (lf 1613893) (lf 132507057823949) (lf 1335429)) (node (lf 117108257235091) (lf 132506252353681) (lf 208915598770268) (lf 117108257235091)) (node (lf 12013838499) (lf 9150593986187843240088) (lf 3424597) (lf 12013838499)) (node (lf 106114751783085) (lf 15504023779) (lf 1597592) (lf 106114751783085))) (node (node (lf 13221798021) (lf 56630687899719) (lf 132507192107185) (lf 13221798021)) (node (lf 118208171532435) (lf 12544200349672429731908) (lf 141303956119745) (lf 118208171532435)) (node (lf 95119098552483) (lf 68725987057741) (lf 3375461) (lf 95119098552483)) (node (lf 12550824083) (lf 1062977070777794724) (lf 16644374568) (lf 12550824083))) (node (node (lf 6198790635083801870468) (lf 12175328519692063703106) (lf 2056439) (lf 6198790635083801870468)) (node (lf 88521223397525) (lf 47834326425623) (lf 3211535) (lf 88521223397525)) (node (lf 783718705347707014) (lf 139103322218653) (lf 3252619) (lf 783718705347707014)) (node (lf 16711688345) (lf 57731139051561) (lf 15033958496) (lf 16711688345))) (node (node (lf 14026940553) (lf 15906611405) (lf 16712016089) (lf 14026940553)) (node (lf 158331889221648) (lf 136903762043093) (lf 3473717) (lf 158331889221648)) (node (lf 130304007577765) (lf 12986944728738600517712) (lf 1572871) (lf 130304007577765)) (node (lf 139101174472891) (lf 15906726059) (lf 2031823) (lf 139101174472891)))) (node (node (node (lf 1335443) (lf 125907840344261) (lf 132507057627309) (lf 1335443)) (node (lf 117108257235077) (lf 6107603027) (lf 1139548160517701820) (lf 117108257235077)) (node (lf 15235113123) (lf 16846135515) (lf 3359063) (lf 15235113123)) (node (lf 106114751766673) (lf 15504007331) (lf 14228324436) (lf 106114751766673))) (node (node (lf 319495) (lf 8486466157489704943750) (lf 9445818464107210014928) (lf 319495)) (node (lf 119307280490633) (lf 12544200349672429617172) (lf 1157561459784024256) (lf 119307280490633)) (node (lf 95119098552453) (lf 68725718491165) (lf 3359079) (lf 95119098552453)) (node (lf 1387137825643986964) (lf 13208364209916567371814) (lf 12886376500) (lf 1387137825643986964))) (node (node (lf 112710479093893) (lf 1925339) (lf 2056419) (lf 112710479093893)) (node (lf 6936696433977169445004) (lf 9076798002144061571270) (lf 3326223) (lf 6936696433977169445004)) (node (lf 10920940888539839889416) (lf 139103053652125) (lf 3375485) (lf 10920940888539839889416)) (node (lf 136351522816152) (lf 128108608659625) (lf 2031808) (lf 136351522816152))) (node (node (lf 1812127763) (lf 778319) (lf 8389615707) (lf 1812127763)) (node (lf 106113677910169) (lf 136903762043081) (lf 3408183) (lf 106113677910169)) (node (lf 8707709976289488486540) (lf 141302345474257) (lf 14228185172) (lf 8707709976289488486540)) (node (lf 139101174472885) (lf 68726792478821) (lf 16644751446) (lf 139101174472885)))) (node (node (node (lf 1089541) (lf 125908377247941) (lf 7449960551) (lf 1089541)) (node (lf 7822230220957885309074) (lf 14698586323) (lf 141304224751857) (lf 7822230220957885309074)) (node (lf 55528894275619) (lf 9224371956933029675162) (lf 3490135) (lf 55528894275619)) (node (lf 132504104607889) (lf 13134568226422340206628) (lf 15436284006) (lf 132504104607889))) (node (node (lf 1368199) (lf 44535120453641) (lf 9445818463007429755056) (lf 1368199)) (node (lf 102815008792731) (lf 121510599237829) (lf 3260675) (lf 102815008792731)) (node (lf 8412526040113757855906) (lf 139103053766869) (lf 3506535) (lf 8412526040113757855906)) (node (lf 846776247694688404) (lf 9076870068535266394278) (lf 2031802) (lf 846776247694688404))) (node (node (lf 1302673) (lf 6241755205) (lf 1859763) (lf 1302673)) (node (lf 8117414155484147122316) (lf 9076798002144061472918) (lf 3178785) (lf 8117414155484147122316)) (node (lf 129205167022243) (lf 6510338139) (lf 3473789) (lf 129205167022243)) (node (lf 846779546229620890) (lf 136904835915977) (lf 2031683) (lf 846779546229620890))) (node (node (lf 1220629) (lf 1827023) (lf 16846250171) (lf 1220629)) (node (lf 123705863938201) (lf 123709622493337) (lf 3408201) (lf 123705863938201)) (node (lf 11745452199) (lf 9445746397715736690848) (lf 16912539772) (lf 11745452199)) (node (lf 103915996946589) (lf 13429720636300764741676) (lf 16644866148) (lf 103915996946589)))) (node (node (node (lf 10000375941) (lf 7822338331541218279556) (lf 1080995317913796814) (lf 10000375941)) (node (lf 5838659603) (lf 14698569875) (lf 141304224686273) (lf 5838659603)) (node (lf 55528894308389) (lf 68725718605853) (lf 3408225) (lf 55528894308389)) (node (lf 417827) (lf 1062977070778040516) (lf 12886179868) (lf 417827))) (node (node (lf 40134926016521) (lf 8560226109437932765320) (lf 811091) (lf 40134926016521)) (node (lf 981871590655615122) (lf 972894631594852500) (lf 3514795) (lf 981871590655615122)) (node (lf 2751782947) (lf 139103322218709) (lf 3482023) (lf 2751782947)) (node (lf 16711688373) (lf 1908841) (lf 1572943) (lf 16711688373))) (node (node (lf 3288473609) (lf 15906513101) (lf 16712130775) (lf 3288473609)) (node (lf 14966595743) (lf 48934106603593) (lf 3309873) (lf 14966595743)) (node (lf 97318390292645) (lf 123710025162911) (lf 3383707) (lf 97318390292645)) (node (lf 9224218816401005428890) (lf 136905372803273) (lf 16644636744) (lf 9224218816401005428890))) (node (node (lf 46731190509573) (lf 12396576851988690042896) (lf 1711436586065690716) (lf 46731190509573)) (node (lf 123708011454617) (lf 136904298930377) (lf 3293515) (lf 123708011454617)) (node (lf 1450033) (lf 7181475939) (lf 12080840756) (lf 1450033)) (node (lf 1614019) (lf 139104127639781) (lf 16913399932) (lf 1614019))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x179c24883fb08161594239848c8bab07cc2b8c40d09211596004856486af0d5c318456b8bc207cc2b8856a8ba708241e3839c8b77004c008800909f1161e17584688aef0bbc2344571891a12442388473082600222b7c4970b3115b600980110a1d15ae246849108e211cc2098275802609d22b2c013002213fa2a9c49f0bf915361e583870a970e8c1d082630091151e22e84970a8b0f44234454388a20af227dc15309f6004a18bc479062d09360d381a50499063e0c786bd02de0994160418f84ce098c160418783c6061c0c7853e817b069c14c80a3017a01d229fc05d0a7b02dc0eb453588a20afa1dec45905810ee61dc8449077909d600882748a4b07fc160452182de05ac1fe84090026002409c451b8b82055400485c102a6055400884f8802b15c400a45178aee145a287c5650a1d13fe2ba84fe89f315a427c42758ade174a128c56d04a1080601c8200828f09d40a3422f84ea08ba115c275045508b613a822c84a315ac128401380260942004c00904a100460088250802b175400a45178bb60052287c587002913fe2ec801489f316ec00a424d849a0052100c2010029080e101801483ff07fc00a4205840a0052123c51b048d015628d8054800314f400044d18a8e134226ac54d09a906de2a681b6896f152c25b44c58aa6131227ac5250a2d133629f8534899314fc27c44458a8a1112262c5430889091e27f824680ab133402a44b7898a015220fc4c900a9000625b800084670b8411944198d5613d21b0c27108310a260ff850e84ff081431a42738c9a1482136c2050c19087e201868a808309b413f402b80560102050c02d0141051e1008652809307fc10f403380660122023c033008d02a61398288806b00d40544037806e051a13bc27706c108860ff822084f309e420f442184f210821b1c27706c508be100822e84570804115442384f2108a116c2010459157e13b8676875f0df41d744b188c208a41da41dd83ba015216bc32d05ad06de2588000835f11040d741938abe06da0c4c1930312017229dc15303b113ee23b81d88833091c20c84fb0a9a14ea35ec26704d205ba35dc57b023e1652219c25d04ce10ca289c409074d0436086845a89af0a94153423386ce08cc16440e780aa039c262854b09ad0b5e040851285a30b4422582d6899711ac24141dd8a7a132a0ebc1dd08a6075a358c30f0622076a356c46b0336144a27ac6ad0d6113ae27a819b09d606b2111c1ff04451ae601d82428d6f06bc26e814c854b10fc15283988d6b029416946b3851a0aa2272c46b09c91ac621a843704ce0f9412846af83361882356c1ff040208f2355c27904e610d2354c24f06a115261ed839e8a2706b4272c4e50a92120a1aac12702a605aa088c15302210a4e14983550591130e2a384c2897712ec289429b85aa0b5c14d83608d4f06b42a082a88a03140412346a587da123a351c34d057908ee13e823a8d4310ec154469f833606aa324c11f0cb5137632484dc8ce3121433882a88d3b063c0c3805c898f131c02a43d787ae11a225ec4bd09b91a6e12f825d09211a661e483a089fb13f4123469781020c941574695873210fc15542af85c60aba321c2090c850abe10482ae8d2704c41d0469187ba11a2347c1f3093612421e7c3cf07411a3602881728c1b113c1c4860d09111a2e0f5815502e11a261c3846104520f341dd4687872e10e42404661878605040a6465f82820f140a7450f8cbe122c13086608277157c2874137826e001c09d4685862202fa034c06900b91a0e10b82ba83df07bc246468188360e341da467f8c2e19e233ec3f907120e7a33dc08f057d065e0cb818b00b919e623584808a9315242aa465f892212341fd840b0cbd19de070831506c10b2e14682ca8ceb0e64309c613035519ce2d9811f0bed19c62aa85078a92141a337c43d090519b6109839e8cd708a416c44d589f6091a25fc4bf09a919a62e484050b99199e0a981de8ccb061402e466384260b0a330c4710cbf11cc128465d83ea123232dc19b035d19661c3839e8caf098c13084888cab11ac1fa84808ca7117422f822e8ca311241d0464f84260e8a326c1ff04020902325c613073114ae295853f0a11192625e84e68a53154c2944647881a122a322c29705791486121824104b6088a25dc4bb0a4118d622a838b0c6a0afa321c28d0555190619684848c7f0e641be85ca8c7b07142cd463b838e169a2e9c5d3002918e6141824286030c1418085f28c6f07240e185ce8c6b021c00a463388ba0f2c234463180aa091c263854d09f50ac622a82b1074518be1ec84688c5b0d3424645238a4a148a2a8c3690aa2154c28f4533852a0b52279c5490a65130626084f28abb157c2ae462b88ea116a314c5610a92144a313c4c109d5189614a82ce8c470fb424045418a1613a2267c08705320af20dbc5410889024e04981b68973015425c84ce8c4304640d5461f824606aa30ec0a300e9186e1ec84090741186608f81aa8c2f18142aa450b897e142a0adc17302de04140ad46158aa6154214fc29f08b514be2af852e89db157c27644b580020154258854d098d12ce00084b50965184e27386118a7e14aa307c19b035914162a985048c1b0ccc1a182508c17000412384b30a8e13f2304c33f0911181e0f7848a8c0b12ec27244e38aa6138a301c2130575) (q (ReplayFast.packedGroup 6 0x4440d4814302a60034003862903d214f4290435586aa04442d1435582a6050c0f4800d000e18a4088818702d604ac2908599038e17f2084c153028607a40b7800d030e04242e6412783d20034003862909f504260a9800d030e049c095810907a20edc1dd842908d219bc0e543178286054c00680070c5207a41aa831702de14f629e81888ccb150432445ff88ee10821aac3550bfd0c5e349831686ab11d434c41b7869603620a1c00d000e18a40f4805109f504460a18110812706dc0a9800d000e18a40f484fb03ae014405b80930b4e063e0068355031a1992049c15303d2075c05b86ab001a001c31484fb08a206dc049818f031217f2049c1b7034a024c0468149039d17e609685f902e106de0d2815303d21a5417e81b70d5311440ec46a78d82156a34cc1a502a607a40ec4695834a024c0a9800d000e18a40f484fb03ae014405b859903120d5429045f9880217e2349c4130806004a290c16f081e1482049c12b012517e6208801284c716942fa83c30bf106de0a9800d000e18a40f486ab09f6075c0db834b00a202dc04682bb04c605bc0c485988cef17d41e385dc8cdf0bc4182822a8cd7122c133848c847700fc11d466784961aa2326c27700ae037c019c033016918a60f480bb08f2093433346258c0a19ba2acc3f508d6121229bc3f907410ae615c839e8a4711e405d81da8a2f0fec2454507853a1ad2088c1a5071e049c0884503852a189436280e30442001401a44f1823e0df40cd8141037613bc2788529097a133413ec27d073112de1e1837d0282192431483b0862f103c1fe8516854f0c94040828d05ba1a9a138c0bb062d094e22a839e846719b410982fb0ced010620385368073051c01c402d864611ac241854f0aba193416e813b051a0d642aa8507054e15642918233059609c4016836906ce018412984b70a06010213ec3c50da509be0cd866a827f09bc13e402f805e04fa323c3c90d2514fe0f2853e89f7069427d4617879a1b6a01cc0390d2917c61c38698841f101c10745d58d4217c22b2c4050dc10bbe22f82ee8a97127c2ea44c18bce159205ec0870179051e01c8146845f00e4117422d807208b225ac4970c8d0fde0a684dd03550b36224854a83bf05540ef426b84260afa0d6c4030915060e0dd84c109e20b3426683f680fb06b40d5807d0305058e01f803d0969058630b8486817f17ac14a85ee8097012c0028027003605840af816303b601ac13580cb017d16ae04884fe8ad715ac2d5422b807208aa371c46b0929108e21b842308691b5609181b084430afc15e826104411b3636684a5093617fa366c5cd092e1742350c4a3094e17322f6c5c3093617b2337c5550ca917c62e384a50be1108e1f284228aa3007411144b3800a003c09c44398102163a1abc3290aa1026e11382e106b2026c21c843f06ad01a606d8068872b179c20583fb0ac907de350847e812707dc04942ab855610fc1ca419d863e1b5203cc1b3035601e403e843d033a19bc2598481063e0cbc36641af835e0e6208bc11709651b861e486588dbf0d3c205848e8dbb03e436e438d88360e341db45b7864216da36ec0ed00b91b6e1c3868902f612c2349c38708121a4a36cc3f70591146614a82e705790fc623683f1090104fe09f84b4822b04540d5425b832210241cf83a1086e04cc12d80488983146428a84c1099a06ec22083b08da30c2c13b446f8946137a0cfc19f03750a4e23782930da2120a36bc44b057d1b5623784828da7050432f82350761151622e854489a7153c21f84d28da3185428844bb89760d9a367c43908fd1b361f784fc8aa3154424146cb87de19e225dc4bb05911b2619484ca8d8b0b5416780e300e701cc01a44f389e60e7a30cc28d059115de1c6845a842b085433d4561887e0e6a29bc3d9073e096c21b842f02ea108a27ac3df0aed0e5e08f839686431b142da408386360c8404144f3804e012221dc19b0c310f5e239833709190eb622e82f907ad026e1d6853709e613d42b082c90876193204bc097000a026a2bbc45f0aed1b1e192828d05520b2428285108d8b071c2c046c3824606ca360c6270d3d1afe24c84de851310142458289089e0e7a269c52f076100060dd800109a60282295c45f05ce18921cec209078e0abc295839c82b305dc0ac46ab834a14ea0acc10b02b11a56251846907a20f7c1164245850609122a1c025044106de29a82610a85067e0cf81a1036d1a2e10983a30cef115415f466b8c42046427384bd0cbd194e0c8855783e207f208dc11b07ea18442ab84808c9b0d6424a458782761574164864d0929046e1fa811a8a7311741dd83b502f705ec01b44df88be161a1fbc43f0761060e08a81b680ab015426f8182848f0fdc12385388bd3118433543a587160e922f0c41507d5145e2f480130012004428b42758bc209d22b6c47308e21634004856c8913101424445e38b76102c2e640158bc6004c0048011002915b62c6847108e615b2102c203040a116a12bc2a904ae0aaa250c4a1093e17c22a4c4cd0759083e107854884eb002413a45bb8b8216ea326c225082a0ed2314c4cd09cd0e5e1be83c3072d046e08d83968c170e1c1e583a0810701ec041860a86af125431482c884fb09f413d83568c1b05041e1860c8c6b0504306c37d07610bbe17786908bb70f1c10486948bb3) (ReplayFast.packedGroup 6 0x5c2e785a301ae0a5422f81c10b5e066c2da8475010a01dc043808f09f20694014803f0716043c2e585c903c212dc2af82250a5502160e085af08be0a542d18519057e0cdc1a485bb00d201ec2e4808309f202f413b85068107047c1038215004e00842de821f078e16a431084e70b9a18442a3863e80f70a54314821309f20294326850680d30e44014406183d6095202ac09303d2116422882970532080c0ec821902aa002201fc38f0053069431540178b9e0b2c2e685c302421744191846b0ace16fc2e7819b05ae005c2e2835905ba0a34030851d027615740c984d70dc60dec1d585cb08ba0f442c340178336170c09085d108d60b5c2cf85b50b460c8c13981e9013205742e685670b7216fc2e780d708be021427c80170116013403485c9023e0a6c2e583d1005216f417183c70412020c14f84db09ee0d4c01f8055044a08e411d813f005e0fbc03d839c80ab117c164403f829a053c01f805480530134045845f00510a7e17180830a3e018214dc19b02820f0c14f84ef0a6206ec31a809d044a0a6a14fc3c306fa047c0cd84e30a520a7c2624069810a026427c808b08be07a41ec84090266139403483a10cce113c22b84c284e717442d485b1090504862da85c30b46173c06b847d08ea07042d7819b024217142e686cd0a8e172c1528273091617241f68110854b07b4153859e8243170c2e781c10b5e168c06b8120853f0a94324412188be066c23e85670b7216fc2e686cd0a8e11a42e583bf07b20f7c2e485bd045a047c1be84f10412020c04e83990a620b54308818f0516124c22240ab83f215c2021c1a7053d00a6114804305360484055802881070b8c04142c9859e115429c429d8456001a0efc1a70172077c0084273892e0b220c7c141075d04861398027048103f609080fc81cf022c0c74085810a0a7206bc0d701ce171a164c3d90511039e07382db0b3e173c17883050cde17141ac82c9059707042d742c98b7a170c2d1831b01020b2428682270c4e172c32480070b9105c6040860e81cf039c06bc2fd0b9d001e22e83cb000d01861b4806106cd01a604c8569053a13e4099804d02e205cc06c80d702a201a214ec1a7014a0a7212ac6210b5108de1e285de81cf039c2e341b9817614120bdc3bb076a040c0bd40e781820b6c2e782f1060a19bc0e0846308ce16fc2dc85670b4616bc2e185c50b7a0d6412a85cb000e172408f83c70106144426d851f0596135c0dc814f007e08dc073836a84ab0d640a08227078a135c28a813b0992133428e823b0766039c263841704a9001e1c385390776001c081854c8aef138421d40fd841a0e62014c04d01b2033c014831101f90a7614e86868443088401382be8a4b023c27c4503811a1a8a25dc0090091046e2e8811b0b510b4616882bd066e140a075c0b701d511b610983db047908ce1ed8232859302043634293805a17aa13dc2030a49091e14982c90976144413d86150906121c236824685d311d4174406180c2039a075c0eb019d141619d80d286370c9404086b284ab0da412a831b09a9135e1ac861884c309842bb4083841214a4282811f01050e061a7804f01b1020e1cc84d70bb60dfc1c0808289af0824294850509ae0aba2bbc565080a012401385f0892b11d4245436186c212521abc46b06ad09c614b827085a311c42bb429b85360b4407080df019d1a1e05c80748cf70d242fcc009002617e2314c21d0cf503f6130835081df03f4077805c881f16b420783fd0981184e20383f9098117e6008850e8bcf0c641948519011a167a174c1eb091502fe16283230bd602fc174831906520af404685a08b6316c42ad45ab811216aa128c3a3042f087410b82510022004c0ff4219869608622f1c48d0cd60cdc26045c18b9a0fec2f14037820600da2d8c6270c41140e1a485ba824f0a5428182d48133049c04c458d824e1a4a290c1270a41024e093809280d3049c0344543824e1b72144c1270511002609380088023049c008453f824e1a720c3c127030d14f6093853e8027049c0094189824e062214dc1270535065e093819684db049c136405d824e017227dc05102d61af401180d88433024410c82c289cb04cc10d83a68987049c35880110012094410244298576009415e4355866e0d24260431785760af432b854284f313940d5426387b211ba12ac36904aa0daa12fc49b03ce122a0c7c04d01ad042e0858036803b00740234143823206ca015c02b0986107a093c1270bcd04ae08f814e80db01b40dd41278b82071c2c640af815e00640234111823e184c1cb410985fe0bac11540998256026408881270212103c2d8812b038202640938109081e1662095c099022207a40a98143024e16cc0958171081e17f204cc127049607a400681530286063c0c3816f081e09e40a981e9028600340c3816b0256040c093816f04be1af40498007001e05f429f86dd00d603640568098831f098c09381e9001a054c0a181d7016e063c18b816f081e169218bc1890b49098e0a981e9001a098c0eb80b703121732131c149024e0c5c0f4800d000e18a40a981430bf205bc0b583ed081e044c09582630bea10a42d84111822207a400680070c52054c0a185f90bea0c5c1aa81110bfa04241f6867f087510a621d84e70c0a18442aa8686821311740a1815303d205c408181088223))) (q (ReplayFast.packedGroup 6 0x6c4274850b021e171410a843f055a160c196808b0b3d085603b82650b8e096414d83bf09bd025e13285c7004a0064011807704b2173410a81fb0b5e066c13085c304da15142e5837d012e02ac2de820907820a6a055c3df0489025e2d78123023e16a42d180ab0392025a14dc64b036109b617f82eb0b7a04842e2426184b20bd4130833f0b820a5c214426586ca024a10ac5cd0b9219a41ec83a6840b183c0d9c605036507ee0e0858283730e2c30d41b588ee08520d9c5550d9105a604c857c82cb04640cd814107ed053e0f38494826f0cdc33d410582aa061c0b7409583d2150c0a881d6801f173c2e6829d001e0a6a043c2f900ce051c348400f812a172400781b50046021c04684f9025a00fc0ef81fa812b0a742d1800f036a16bc0118077072604dc259816502d2041404a803f0b9a1a840dc846f086e172c2e28283096e089c2de4105853a06d401183930966168c2d78095007e01dc17a85cd037200e41ef85cb0b7a12dc0a78227013a08142e2409584da0252007c1b50b5e04142e485cd004601dc08985bf0b720a742d18137027212cc13285d104da167c04a800f0366139c30284bd0aaa067426586cb065e13542e7828b8ace16fc0dc85cb078619840a084c700be04aa136c08d0b05099623e8265007e0254136828a853b173c094c1c90b0504160118105025213e40438582820b17342e780230536021c17e84f9020a041c01f8179088e07642da429b836a072a145c34d0c5a1244239858c84f70b9c115427388ea1232136c6cd0b9d09962e6849d067e124424684730b81098617a833f0c12114415d425f83360b5a12cc6a10125095e2038436843f085c10f41258a2e178a08bc125022d0316062825909090116022823e84ab13740a5404184c60102129c2570c6102ae1a3849d0155029613280a4848f13cc1d0424188820e6a033c2f907ba019a11dc49709e9019e1098241047a019c023801b00321a2a11cc65502461a9a112c49707b211742a385650d020adc10b84730911077e17a81de843f101c1cf421988ba0f2c1c383b502f614e41d083a3056206941f2845b042b11e410b420786b20212102c45f0a65080e04880d883730bd40dc412785ce117c09341ff871214da0fcc1f9099e13fa0fcc21d011e0b0a0f0c02703fd077e19f849902f2111c24441b9894615120c7c303007d05e6251862e82ef0224048850e82c31234205856c81b70d2c19c80da82b7002400982048097092402b804a81c707a4071402983d200a20abc3c3031d053e1e284f080f307e403c414d85f6085206dc1e901b5042623a825e8073042401c410b82ee042a09fc43f0559048616f860f0a82190a08dc1c90b31043e16f8642809312641ec840504c609b41d0839f004e0124020c24b053a0102073c24b0081038e05c80d3066a0d1406dc1df08ee004206bc657044502f61e285a6814b0084024409b8d7a09a4219817902b5024e01f858281071224130856480f71b7c246848b06760fec2fc4079869e104c247406987ea058202ac6250c3d00fe00781c90b9d00ce01685ee805302ec19d80e6802f07b40dc400f8b8e035c00b85a30b9e003c2e8846b005207042d7819b00f200cc15e831904e600fc2e4811f04f100fe15f82bd08ba18a431983cb070e084c25684090c1605ec096822b09f201ec1858506806707042d780790ba2066c1d4846b0b720a2c14a85c506b200cc2e4811f0aee15740c9837f007e0c9c18e8360807f09e42e8403385320a5c22e85690c660f2c256803f0566085c10e827b07f20e34081860a8053173c16585a30b96050400780170b9e035c0cd802900aa171403c82bf040e00cc03440798ba2023403083290b3d01a62e483590ba211ac2dc85bf057a0afc18c821304e616f40ae82e1078a089c26584d3048d015601485d10336172c2f38061057e015410385c9023e0f0c1be867480c301dc356405588be146415f8213045a14ac16a80e30da100a62e8819b0b9611ac2da80550b92173403083d9011a0ad42cf8253065200a202ac5b5051617440cd846b0ad2159c2dc85bf023e0f0c1be810f023613842a7805500f2167a030c2950b8a0a6414b845108aa172c2e8846b0ad217341ec803f05660874109821704f616f41fc8157078a178404d403f8586094c18c8029881209ca007c5cf059601842e785a3002e035c0cd85b5001e117401f8029010e1492014c47508ba00fc01485c9057a0afc1688337069201a42dd40298c520e1c27c81a708b5003e00b85cf005216d40cd85c50b46172c0a0800f00ee021c04784f90106192425b84e109da043c16381ba810711d423e85c907161734366866907b20ae4244400f8b46172c0a080d7002e173c01480610b6a066c0d485c5057e081c00785c90067047c1e1837d0732149c276852f021e06ec1638634801f0af419b83490b760afc2d185cb028211d4281847d0c520e2410983ff0b7a173417083c5044e125c1ec80a503060ba41d0844d013a04d4082800f03c21a1402b80db006501a603481a7010613e2042c2e1078a089c36c40618b9e0b2c00b85cf01ae168c05e85c9012616d40cd84510516043c270852700c202143528396821f0f0c1be852f0326124c0c740bd889611f4052c5cd0d9a18ba049c5cb0a8e1732042c061052e114422c83490c4216a428d81d88053) (q (ReplayFast.packedGroup 6 0xb7c1544129838a04a21a1c1c70afd04c62d181c70af500ae098802a808304c4020402f826200ba1a0c131098d0cfe0988500867b04c425c41dd8262077219ac13109f90cce098841e86630c1c2d9431b85020b3a184c2f50bf90bfe25082fe860f06f42cd430588ea16da181c1b302c619b217fc2b509210b46141843681bf0b4416780df02020be602e8125042a10d217bc30101fe0b3a10fc249043d09c619c827085eb127c02442f386ca12aa178c365060d0bb61b2835085d70d9425740a986ca02a213bc36504ed0b761b2836280bf0ddc02f42d786ea017a16ac37300bd0b461b8805e859f0de402f41018202017a079c0f300bd0b361ad805e85970cd402f42c98666017a163c33100bd03fe07f805e85870bb402f42bf86de017a143c28700bd0a0e141805e857b0d7c02f42bb86ba017a140c28100bd0ae619e805e856f0d1402f42b58686017a159c34100bd03de07b805e854b0d1c02f429f8952017a14ec36d00bd0a1617b805e84ff127402f427b894e017a12ec2eb00bd093617a805e81f703ec02f419785e6017a02bc05b00ae065a098c24d0bc9023e098808e849b09342c5425385fe017a126c1c70b7d070608485b6831b094c13d8468812f084c17d8096830f078c0c3816a82bf057c0c34185831a061402e40ab817202aa0cac3db0c9d017e02f85f281bb070424f819507f6080c2184035806a03740fe405f8b8e071c2c9402b82821984095805f0055031e14a81cb08b5000e00180c68147000c05141058006041204ac0030129078600181e082b7000c0ad40ef800603ba0fbc0030a850756001824c8363000c29f41878006061a0cbc0030a7906260018188824b000c0cb4097800609fa02ec00300b9012e0b181df0745011600181e904ba099c02680b7019614fc27d817302a207540e9804b00b900361f182850089002e1968081001606c427486050a1615540fb400b887a110c33840038aea0034001800b024a071c287403f875200fa047c08f012d086610c8096844b089404b428b8a8a025a041c083012d05ee0bd8096800f001c04b42898bd2025a13ec647012d09b6258809684cb196404b42638c2e025a130c38d012d09662f8809684a70eb404b42458a72025a118c60b012d08be3448096845b18cc04b4145828a025a114c229012d085620e80968407106c04b41fb871e025a0efc3cb012d072e23080968393117404b41c187aa025a0d9c3cd012d06b61e98096833b0ee404b418f876e025a0c1c3bb012d05e61da809682c70e1c04b4157875208ba0a5c3c9012d049e1fc842e824b0034005800309f103c60f981ac818f031c04a40e788d6097a071c47503ce126c24640db89d6156a059c1b3035502b6313843a8157036c06940a38a8602540a880c902dd02860898278812f17ec2e581c70b2d024e0268202811f0e1c1e740758bb20494238835480cb07cc25a4059814206ea024c00f0b9d00e61138182801f023c0d4829d0b4617340e58039031e003a01cc3bf07b20f441ef85c90b9616f408f843b06fa1384273852f097a184413e402387b60a22007c2590b9a159c2df85b90b0607040e485af0b46024c01185c904c618cc01c84690b8a172c22480e7001e012402085bd0506090c21b80b307f20ddc1bc830b0b75012608981190c3616a2020c227078a05040cd81ab09c2139c276852f097a06ec1d8865f013e0e140b1400f8b0607042d782590392168c01185c90c66172c0a084690126066c2e6817f001e0a0c21585bd0ca20f1408983f6801f05fc12c80230b9211a4225844d089218cc2e580930b9a00e42c181c90b4607042d7800f0ad201042d4861b031204b409980f109f20ddc05180e100e901060a0819b023206ac0b284e7078a12f42de86b90295008e2c18093038216bc0cd81c90b46173421d84e109da14bc01185d10d7e151c2e285cb02820df4306815703760b1c24981928047160c0e085af04b207242d1843b09ce12f408f85cd008205fc33080228083160c0e085af0392168c21d86050aaa01242cf80410caa16a2024c46b0b0607042d782590392168c049843b0c0a155427384bd09d2142c08f819b0b9a16fc2dc80490b860a2c265819d0d960cbc26a4049823e0204196848507da10dc14185bd078e082409f829a8083024c2c181c10392003c2e680f70b6a02640f480e309f2013406c8345066a146c290403f80ca01641428422801f173400785bd07be01042c180ad0092051c31c803e809309642e6800f0b7a0f7c2348041801e16f41828582804b049c17385450459003e049807704b2173400785c90b0607040e483030b5e168c00c80238a8a172a00cc64909ce184425e83c7023e0df425b865f046a0e62007c0770b9a0f6400c85c305ea003c0ef81790ca20fb404785d10cfe183a00cc12903f6168c2e682630b8a0b7c14682a100720f64118801900ee09642b385bf0b7216bc003819b0b960f140a08583060605e40248449059a1744020811308d6091c32d86b708120fe427084e90b5216ec0c9850b03020c241c1825280331734011802504ca171c00c85c907b20e8c22481790606160a00cc019011f07ec2d740198b9a006401282650b8e02ac2de80970b86023c2c140ab85fe02aa04bc2650b8e01dc12c85cd012e047c2d183e10242137c2e2409780ee066c10480970ba2) (ReplayFast.packedGroup 6 0x7141b28087045600e40df83430222158c2c285910b1201f42c080410232032c03d407d843216da01cc3650af204ac252803f021207141b2808704560f641508111037e0d0c0038039044a058c0518245023206e201cc5910b120b841ac85850ac6066c1e281410072021404f858101fa16741ab807d01ca0d02095c06506ca16540df8343007e0a84088800706ca047c05180fd0b6d028e059859c80cb0d942bc402589ea009201fc36500ca00fc2bc407b83ca04641a880a303f900fe003836500f6167401f83230b6e07940df8343033604440e284a5005a09e42c881130d76046415a83d905de032c0cf835108ae0e2414885230975039e08c827880f712941b2816100f501961b281bf068600fc03280e70b3901960df834306ca10e401f8007064a04440b0819b00ca0a9c0a1859109d208ec2858589055e165420281c082230714098410988be0b9c31740078baa0d942b18585001e06fc0e283430af6001c2c7824d051604242ca83d9010e09742c4859102220464020411186ca001c2c785d5049a0a2c00781c502121654043858907b209742c8857b0c5e11240df83430b0a158c15a8113008104261b280070b1e1754126828b001e06fc1a1819b038a15ec074859d02220aac1b2800f038a15ec003858f0baa093414583c306fa06fc1a1811f0282066c21d811109c2139c1f6852f097a184416883b102560e6411a8588800f0d9400381090b2900762fc81550311001e1b2800f003a0d4415081bf0686066c074859d038a15ec23585d507b2001c065825d05a210c42c8858902ba10541468227078a0dec2a4844482130d94007801d0baa04242bc80fb054504261b280e90b3a003c0df8343038a15ec21d86050aaa047c2738611041613a42858627003a0d440cd846b0b0a158c2ea832d010219041f683ef05a2162410483c702a20424156401d85420d94074859d001e06fc1a181c50af611ac35786050aaa00742ca83f502ee190407d8578803b0d9400781c50af606fc1a181190b0a158c2ea83d9000e09740ab859100821624129801c82ef0d94074859d001e06fc1a181c50af61abc302855509ce184408c83f50ab20c640bb85d30b1105de2ea825302ed090609183f50a1a1424313861104821b52105c3f304160cac367839a80170fd400541b9825a06e2155c3f506a10216270813b0a5e02142c8411b82361692078c47101e1035e06b82aa8137026c155400380060aaa0f1c1e30555024e04982aa8313062415542c18a760aaa0c3c187055506160c282aa82bf057c15540ab81560aaa047c08f055503c607882aa8147028c1554045808a0aaa082c105055506e60dc82aa80cb0194155407980f20aaa014c02905550ad630d82aa84fb09f4155409981320aaa12dc5210555057612d82aa82b305740ac42a38ca60aaa0d8c1b105550a6e2a582aa85231a34155428f8d1e0aaa0aac1550555059e0b382aa8423100c15541f788020aaa026c04d0555054e0a982aa826b057409a405382ba014a0b7c16f0555014602882aa83e7104415541f188260aaa0b6c16d055505ce0b982aa83d70ff415541e9881a0aaa0eec1eb055504be09782aa826704cc15541b783e20aaa0d5c1e9055506460df800e82d70b0c16a411b823617f2027c091009e06da0a8c52d0a1a02042ed411d82a20aaa08ac16b0555035e0d885568003066c08a819b0356183c08e8000812f11540a6809680db084406b400180da00020b0c4750b01026e20981f3093e064404d854a80f707d403d4117859a0b52084c43f05460a441478117053503a62cc858301d2079c2c040e984fe03a40b0849081d303a41fd85830b3604242c040e985920ad42fc40cb88120aaa04ac1dd09b203a2001c099019607dc04a800302a202e4064818703c20ef435482c083c706440f181fc84a30a0c180825100bf0bdc185805e845b06fc1a14007800e08b21b2c1c7001d024e04c85ab012602ac27f4363837a173a17bc28305ed0d7e238851685330c1c2e740b3833602ca14bc29f04a210dc16b82bb0249099e191827884c3058c309866d04ca085c0e5c2610406072c115819c825b04b4155415b84d6198c22c8299052e099c0ad435d80260024008820086b70d0c2d9425d88be09720cfc5130555020e1828082805f0d04017819e86a30644155434583c60aaa0c4c1890a410d0e1a185ae85d30ba4155414f829e16da19bc1f305550cd61a885c281c7038c2f580e3007e170a071c0e303ea0122071c049069a0cd40718320866b09cc2fe42df832e0b7a00bc0170116075217cc0e105f101b60d0806c822f045c19a4219843208b218bc1df04c90bd619b8473052e0c5a155c57d0b5a071c2d4427385ea01d2106c4e909ce142c30882aa82f30a7c2fe417785060b3a0b4c25105ad00de0b1819d02f200dc328413f8b0215e40b48176826f034c00f80d481fb079c2c78599093e053c13983fb026d01fe03f820d027e03f2065c0cb0129063e0ef8163031d03de14180f706020b3a168c3df05a1001e1a28253000d0d5607681fc81e703cc15e805e820303cc080805c86a70c1424443518bd600fe0e3858e803b0a0c11e8243007e007212ec25d08d10d1e0f280fb03f90d16129825d04550be618a827684a30a7c08080f305f107fe0ff825085bf0a5c1638602824f080c09342a9851a)))) (q (q (ReplayFast.packedGroup 6 0x460028223047e004403181fc8023001402e8047015e1872004c0130012127c1af809b0021004e24f830506be19ac0094009893e022c1af800901370c1424f866a8117001c27f4039893e00e2022c04500360422022c045000e169c00380838386166a022c0d90136127c041800701160cc4003801d093e036c06e80450bd60b8c2fb813f0229011624f80db01ba001c02240dd824e01ac24840db81b601dc00385eb0b36020407a812700d6034c05d85b681b70fb400e80070bee17ac10482e3041a192204dc0d9093e026c1fd801d08e2181c06e800701060d6c2fb85eb0b4e036c09e8665055d04fe3138648827b0fec238849f0102049c245409b8136028e0de80d6813703641ad80070bd6001c24f80830bee001c2608209003a127c205813d0d2e020428685090c4e1844051809b03ba0a6c1a8869b04d210dc0b983bf022606ba051c01d093e102c09e86970a1a189c051413d824e048424840db86320c94093849081ab036c24340b7816e042a032c0d500c9034e0698064826f0adc032413185960192076c0ed00c9013602680648123024403240f981f2019207ac0f500c904be1a6806482570794032412783ea0192044c08900c90146028806482470d2c0324121869e019205dc0bb00c9033606680648193032403240b981720192015c11f0055046e14f8168822f0a7c1284115823e0542042c12d0109044600385d8821f15ac2e1404388f2010a04dc24b0135042e0d282c08213001c13941058296049a07ec147031903ee003840e81ef001c30940eb8392063a074c0070729038e0c8836281b3177c00385dc818b0cbc06240d78b360346003859880d3048c034869e819f06f40e1835b0d5e169a02fc03f06020a0c07f805e816f06ac032404f85be065c109828307b611b433e835d043e115402740ad81b20192049c0ad0ab5000e03281b706b619cc04980030b6d024e0598065036e024c2db40a9853e099410a82030202085c1638297050e017415d82d5050a001c0e7409982160faa045c677000e177c1e385f680f3188c12c406b8676019202bc33900c9014e15e805c809f0ae43414045810217aa01fc007053e173a00bc2cd02d5002e00385df04120074300859b00160c641658065002e173c014c5b701fe078a00bc08107ea048c051824109ce0ab430885608017001c2cd85b708f2042407f800b00ca005c05d81e503b5002e003801d0c02020400582cd024217ba005c2d505b6002c0f1401d803a03a2010c2150861007600e847304fe0b24084865d007e0b0c13f801d0592042417b847303de001c010829b06a600a201fc27f003a0b2408482f701fe11cc0f7800700420a6c1a9824901320b3c16a8287062a00fc014c0650bee0d6c2f785df005217aa01fc1f501aa04dc02940298102028c2a0810e8043042413f801d05920d4c07482f7050a0bd200ec0070b9e09fc00e83fb029d0076003839509820bfc00dc1e70b6d005e0d381a5002e0d9427f401786ca006c0f680fd002e022c1c08009061207b4229848b07f617f200dc365003603f404581a3033200742e780210632070c027401d86ca068c00e801b01fa173c2d986010bd6079401f81fd0c6e01ac2d381190d5e18142aa819900aa09e433c85f7063217f41f682d701ee10b4014403f86ca173c00d81c3034616cc035817880430ef4010803e803b0d9407e808b01f60794022805701a602dc2fe829f0039015e07d8365034601140e1801b03320c64152804f8b66169c0738600808b03ec0e1836500360114027805700d706642d386010232099a02bc365011603f407d81e508a6005c1c0800904ee015c1f385530915013e1b281a30b6501161b281a30b66006c07180fd01f6070c0f283650332169c300811905f209e418c8136807f03640e880d08053115c1cf821b048d006e1b281a30356013404580eb01fa033c0e98079003601140148211020a0ba406c82a506220624175401b8356022c02680eb007e017408a801b026603f406c80cf0622074c0d1807903121164159814d009e088405482fd039a057c03540458356013404580eb01fa033c01f805d022a03641b2801b009a01142e7815f01ae0afc035404586220bb402285ce807f06ac026808b01fa03640678311007e002402280fa807f03f404581ab009a033c0e98111042200fa088c45308ae04441f5403f834606ac045804d01d603f406c80cf022a0d9400d831103a601e40c4831903320fb40b383e502fa04f401f85cd01ae0a7405a809d0c0211ac23f854f09da06ea01fc365007e073208ac1ab009a022c07e80cf03a6061c07d4079830a04bc08a402988a600a403c8008822305d40b74109800e173a07ec0f501f70d942e740e5800e046a060c29505ca09aa036c23d048601b42a8400b8246002a006c00d00b902ae0e185a681470204361408d811a019204fc1b700c900062a7855b09da189c00040998592045a043c0fb00cb01942d04085868a0e940a981a5036a076203dc0cb04b101d614f82f6807f07f40e382f28073001c03a40258502095a00ec125068d001e0078039010a06dc1a88365000e12940e281bf007e01ec01280c1064204fc04c800306aa02ac16e850f04e20134027801c810b0d940df834300f6066c04280550b29021601c803f0542038c03ec3650b3901ee252803f0212) (q (ReplayFast.packedGroup 6 0xc6c012811b0162049407080d2802704041618052801f0014065828301b6015c260400d8b6e09241ad846b000617ac2e78005019617f405681cf022e00340b886050aaa19041f68090801b03fc23c81310256019405d80d3003e07540ed400b8106173a003c29f05060d440158436800b00142e783070106169c1ad819b000617ac300832301ce180404180030bd611ac12f819b0646027c00585fd000602b401583510142001a005c0030bd616dc235825f0066032c06480b904da02bc07780b7028a01ec2ff400780a202940b94003800e0d9400140078092001c18280030392029c06581c5093611a407e817b048a060c036800c800f000c005800700c606441a183ed08d612042ad86270d5e0392003c00b000606440e480a7000e032c07180ab01d6009c094813502f6040c08380fd045603642328295018e024c1f4847b08420c3c189864500b601cc169400b8006029c0e4800f0196002c01c804d038a16dc009809308f2012c1ae817a8027004c0e281c9014e032c1a2810b048a0804021835c802700c407b804a8017029c0e480cb01c602ac04780eb01de05ec0f0822b0016031c04985b68017069c2db40038bae000c002c0050b9d000e02486010bfa166c04481a9000602b4065828501fe013c14f800b002618dc00b822b02f6112c0348135020603a40ce82c701521094167401780160a1405680cb052a01a409a81070206031c074830f002d004e05180128017013c14280ad0196026c06e800b01160b3c16a8017050e109415d822b00ba05140ce40038112066c2358003022602cc04680f500f21a7c13c84e10c0a02fc193831d0aba15542f783f106b20d8203cc0b3002216da001c07b0006156c31380ce80a70a7c05680df05aa0a1c0294065825602ec032400380f2000a027c04f000502a60548002810b0214001407b80f6000a012c02500050306060800281ef04cc0014097812e000a078c0f70005023e047800281df04b400140ed82b6000a075c317000503a6130800281c70c0c0014037806e000a06ec1ff0005036e082800281b303ac00140d58cfa000a066c1950005032e0b18002819306cc00140b984c6000a057c22f000502b60a58002815708c400140a783be000a051c27d0005026e12c80028097012c0014093836a000a048c2470005019e0338002811707e4001407d8466000a036c2b1000501a6314800280af083c0014051833e000a026c1f7000501161ed8002807307cc0014031843a000a015c0cb000500662028002802b084c001401380060a7c0a580cb06a202a4218400380560cd4010835b00920064018800701ca000c24d833700720f5c07880148007000c0458013023e02cc0314039809200640f88349051d00c600c804900420d6c0188601066e00e2018c0130092000c04586c90ab6189c21d8030807300ac01c400380060122008c351013e014400881eb02aa05bc06681d6802301440088057098100fe04f80ed01f206c402e811d00da05ba001c03f01ae01141b2802100c602ac045801901ea027c046801106ca052400185fd00ae0d442db84c101f60554034816d04b6013409c404580560cd201fc019013e011403e859b0ade058401f407d8032027c01583650071011623e802b003217ac2f6810f01e20112015c08700420d6c049808b012201f43008049002600ac002c0050bf9024e2cd804901ea00640488601066e17f41a8849f03f9024606b807d01c60d6c045832308d6004c049848280a302b40698051009a02e405d84c100d213fa045c04901ae0d9407f806b0bfa00640f185b6811300841ad406b84f605e2034c477021500be0dd81a1005d0156044806a808b0484034401981ae01240de8019002608e41ad4019810e006403180490037006c01c401980c6021c1ad8045002601242fe801d000a0c9400c807c808b0d6c02a8044807317f401c85ea810f0d9406b40458092018c022807f838e035a022c049024e17f424f80450b6d01560cd8055002501f60188048808b11d4022406d8192075a035c09109fd00c6023863d0af500ae192801981020f0c3248019096e13a427380310a1612f4308807f005501a6035827480c701f43004047838618ea022c48b022201ac074403f825e123201ac087025607f2011c087013e07f2010c1910531004e2fb80070be9004609180510159002e00e80070c02002c07b85f701f60c642e780a300d20d6a005c03f000e173c0088013014617dc005835a8027001c00e860107da0c6407b82c7026217ac00980a306b5004e04080d48023004400980f680230044009c05f01ad004600385f7000e0c6400e860101460d6c03480fa8017001c163800b0bd500260c58020800b006c2db8009000a11cc24f81ef03461ac2002c045000a08a40048473093e001c01c801d00220664246806b0bd617bc153835a80230024239849f0d621232002c009093e11cc002848d089a1ac42db4005801211cc127849f091612340f48311000a05640eb85b6801b07ec08640058012127c239848d06160c3424582490072011401181ad003a001c0ce8215084e1094036801103860bc41448035000a029c111800c802300242398045093e008c01c81ad09160674212806d091a0c440c18457042a109c185830d049200740038011002606f401a82d905e1004e0fe80ef039d) (ReplayFast.packedGroup 4 0x4ec29782068013003404180050c020d6c2ef85eb0b4e003c00485fc801f000c0cd85d70ae60464020800f04f1002600485b6801f02fc2f7400d8106073a004c02b007e021402a8010800b01fc00280078bfa127c00c814e800b01fc300859b037a0014003846b06b6002412f85ea8013013c2fe400580120d940318009045a001c004800500060ca4006815700c20302006c1c500cd0026300800d0b36001c2f781bd05260d6c04b8329033609e40898008801b18042cd81bd000e0d6c04185a70006175c2b982c5028200043644009819a17f2003c0870b3606f4004859b06b6000c1808007008e17f4035807500be0a0c022841902fe04940798157048600ec00181190282095435740078bfa011400340098b3606f42cd860106b60024005c5d70ae6002c02340098bd600242fe400b80060c8c0a0846b005a00042414009808a005417d808d00fa035429a86d701d9001621c82048007035c1b28005000600742fe40038b9e0c1c300800b0b6e00342d3835b000617ac2e780050bfa01ac05680f1001204040e7800f0bbe078c35784e90a16005c2608281004a0494009832d01020aa42f782c301e5004e078800f002e1304002812b026e004a00bc0ad0196080c0e584770131004e00280ad01e200240808013045600dc10184c10502))) (q (ReplayFast.packedGroup 2 0x12fc2aa85ef005e0b0c04e80b50666025419e807709a2031402c806f00e2030c0c9831f07060cfa004c5fd00d600a2003c06b000e011c0018005046e05940bf80350b6d001e2fe806b06a2008a000c007000218041ad800b0b35000600d8003000a020c00485730bae18041ad85df0b4e1b240a0854f0002) (q (ReplayFast.packedGroup 1 0xc000835b0b36001c0cd80ff000a177c2eb85730bfa0074300846b0012070c2d380bd02820594357811904de060427084e90c0a010401d803d09da) (ReplayFast.packedGroup 0 0x124010800306ca0002001c0d10003)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 5 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h27 h30 h31 h56 h58 h60 h63 h64 h92 h122
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u95 := (R u31 Z1553 31)
  have u32 := (R u63 (R u31 (R u27 Z1560 27) 31) 63)
  have u29 := (R u63 (R u31 (R u27 Z1566 27) 31) 63)
  have u23 := (R u63 (R u31 (R u27 Z1571 27) 31) 63)
  have u15 := (R u63 (R u31 (R u27 Z1572 27) 31) 63)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u27 Z3012 27) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u101 (R u65 Z1698 65) 101),Z2786,(R Z4165 u60 60)⟩,⟨Z459,Z2051,(R (R (R Z3180 u30 30) u58 58) u64 64),Z459⟩,⟨Z804,Z2267,Z3670,Z804⟩,⟨Z1194,(R u57 Z2497 57),(R (R Z3944 u12 12) u29 29),Z1194⟩⟩,⟨⟨(R u65 Z68 65),Z1761,(R Z2856 u127 127),(R u65 Z68 65)⟩,⟨(R (R Z515 u12 12) u15 15),Z2117,Z3306,(R (R Z515 u12 12) u15 15)⟩,⟨Z880,Z2340,Z3760,Z880⟩,⟨(R u57 (R u27 Z1251 27) 57),(R Z2589 u122 122),(R Z3977 u60 60),(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨(R Z163 u12 12),Z1868,(R u57 Z2927 57),(R Z163 u12 12)⟩,⟨Z652,(R Z2168 u122 122),Z3339,Z652⟩,⟨(R u27 Z926 27),Z2368,Z3833,(R u27 Z926 27)⟩,⟨(R u92 Z1436 92),Z2650,(R Z4069 u32 32),(R u92 Z1436 92)⟩⟩,⟨⟨(R u7 Z343 7),(R u101 Z1936 101),(R u121 Z3039 121),(R u7 Z343 7)⟩,⟨(R u71 Z746 71),Z2228,Z3563,(R u71 Z746 71)⟩,⟨Z1107,(R Z2432 u127 127),Z3883,Z1107⟩,⟨(R Z1499 u95 95),Z2691,Z4115,(R Z1499 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1726,Z2792,(R u65 Z23 65)⟩,⟨Z473,Z2058,(R Z3205 u122 122),Z473⟩,⟨(R u65 Z847 65),Z2276,Z3712,(R u65 Z847 65)⟩,⟨Z1212,(R u121 Z2519 121),(R Z3948 u12 12),Z1212⟩⟩,⟨⟨Z87,Z1799,Z2894,Z87⟩,⟨(R Z540 u91 91),(R Z2140 u58 58),Z3310,(R Z540 u91 91)⟩,⟨Z894,Z2345,Z3776,Z894⟩,⟨Z1288,Z2594,(R Z4002 u32 32),Z1288⟩⟩,⟨⟨Z190,(R u101 Z1891 101),(R u121 Z2936 121),Z190⟩,⟨Z680,(R Z2191 u59 59),Z3385,Z680⟩,⟨Z970,Z2372,Z3861,Z970⟩,⟨(R u92 Z1440 92),Z2674,(R Z4073 u32 32),(R u92 Z1440 92)⟩⟩,⟨⟨(R u71 Z368 71),(R u101 Z1940 101),(R Z3099 u122 122),(R u71 Z368 71)⟩,⟨(R (R (R Z783 u12 12) u15 15) u32 32),Z2253,Z3569,(R (R (R Z783 u12 12) u15 15) u32 32)⟩,⟨Z1120,(R Z2458 u64 64),(R Z3910 u32 32),Z1120⟩,⟨Z1534,(R u101 Z2740 101),Z4129,Z1534⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1751,Z2798,(R u65 Z32 65)⟩,⟨Z484,(R u57 Z2074 57),(R Z3210 u122 122),Z484⟩,⟨Z859,(R u101 Z2311 101),Z3718,Z859⟩,⟨Z1223,(R u121 Z2532 121),(R Z3952 u12 12),Z1223⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1818,Z2907,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u92 Z588 92),Z2145,Z3319,(R u92 Z588 92)⟩,⟨Z903,Z2356,Z3786,Z903⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z2618 u59 59),(R Z4030 u56 56),(R (R Z1313 u30 30) u58 58)⟩⟩,⟨⟨Z293,(R u101 (R Z1904 u69 69) 101),(R u121 Z2940 121),Z293⟩,⟨Z700,Z2218,Z3425,Z700⟩,⟨Z1051,Z2376,Z3874,Z1051⟩,⟨Z1479,Z2678,(R Z4077 u32 32),Z1479⟩⟩,⟨⟨(R u1 Z402 1),(R u37 (R u7 Z1974 7) 37),(R u121 Z3136 121),(R u1 Z402 1)⟩,⟨Z791,Z2259,Z3577,Z791⟩,⟨Z1127,Z2482,(R Z3932 u56 56),Z1127⟩,⟨Z1540,Z2762,(R Z4149 u56 56),Z1540⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1756,(R (R Z2829 u23 23) u56 56),(R u65 Z63 65)⟩,⟨Z490,(R u121 Z2100 121),Z3302,Z490⟩,⟨Z875,Z2329,Z3724,Z875⟩,⟨Z1235,(R Z2565 u58 58),(R (R Z3956 u12 12) u56 56),Z1235⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1839,(R u57 Z2923 57),(R u71 (R u65 Z127 65) 71)⟩,⟨Z631,Z2161,Z3328,Z631⟩,⟨Z914,Z2362,Z3816,Z914⟩,⟨(R u31 (R u27 Z1358 27) 31),Z2643,(R Z4065 u32 32),(R u31 (R u27 Z1358 27) 31)⟩⟩,⟨⟨(R u71 Z321 71),(R u37 Z1915 37),(R u121 Z2944 121),(R u71 Z321 71)⟩,⟨Z704,Z2222,Z3472,Z704⟩,⟨(R Z1072 u69 69),(R u63 Z2388 63),Z3878,(R Z1072 u69 69)⟩,⟨(R Z1495 u95 95),Z2684,(R Z4098 u60 60),(R Z1495 u95 95)⟩⟩,⟨⟨Z446,(R u101 (R u71 Z2000 71) 101),(R u121 Z3150 121),Z446⟩,⟨Z798,Z2263,Z3656,Z798⟩,⟨(R u71 Z1171 71),Z2487,(R Z3939 u12 12),(R u71 Z1171 71)⟩,⟨Z1546,Z2780,(R Z4158 u56 56),Z1546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u101 (R u65 Z1703 65) 101),Z2788,(R u65 Z19 65)⟩,⟨Z460,Z2054,(R (R (R Z3181 u30 30) u58 58) u64 64),Z460⟩,⟨(R u65 Z840 65),Z2268,Z3689,(R u65 Z840 65)⟩,⟨(R (R (R Z1206 u23 23) u32 32) u56 56),(R u57 Z2499 57),(R (R Z3945 u12 12) u32 32),(R (R (R Z1206 u23 23) u32 32) u56 56)⟩⟩,⟨⟨(R u65 Z69 65),Z1763,(R Z2858 u127 127),(R u65 Z69 65)⟩,⟨Z520,Z2119,Z3307,Z520⟩,⟨Z882,Z2341,Z3762,Z882⟩,⟨(R u121 Z1268 121),(R Z2591 u122 122),(R Z3984 u32 32),(R u121 Z1268 121)⟩⟩,⟨⟨Z182,Z1869,(R u57 Z2928 57),Z182⟩,⟨(R Z675 u30 30),(R Z2169 u122 122),Z3353,(R Z675 u30 30)⟩,⟨Z947,Z2369,Z3835,Z947⟩,⟨(R u92 Z1437 92),Z2651,(R Z4070 u32 32),(R u92 Z1437 92)⟩⟩,⟨⟨(R u71 Z365 71),(R u101 Z1937 101),(R u92 Z3088 92),(R u71 Z365 71)⟩,⟨(R u71 Z749 71),Z2234,Z3564,(R u71 Z749 71)⟩,⟨Z1109,(R Z2433 u127 127),(R Z3895 u12 12),Z1109⟩,⟨Z1528,Z2692,(R Z4125 u56 56),Z1528⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1729,Z2793,(R u65 Z25 65)⟩,⟨Z477,Z2064,(R Z3206 u122 122),Z477⟩,⟨(R u65 Z849 65),(R u101 Z2304 101),Z3713,(R u65 Z849 65)⟩,⟨Z1217,(R u121 Z2523 121),(R Z3949 u12 12),Z1217⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1813,Z2901,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u92 Z578 92),(R Z2141 u58 58),(R Z3311 u127 127),(R u92 Z578 92)⟩,⟨Z895,Z2346,Z3780,Z895⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z2606,Z4008,(R (R (R Z1310 u28 28) u30 30) u58 58)⟩⟩,⟨⟨Z285,(R u101 Z1892 101),(R u121 Z2937 121),Z285⟩,⟨Z682,(R Z2193 u59 59),Z3386,Z682⟩,⟨(R Z991 u28 28),Z2373,Z3866,(R Z991 u28 28)⟩,⟨(R u92 (R Z1441 u91 91) 92),Z2675,(R Z4074 u32 32),(R u92 (R Z1441 u91 91) 92)⟩⟩,⟨⟨Z386,Z1957,(R u63 (R u57 Z3106 57) 63),Z386⟩,⟨Z785,Z2255,Z3570,Z785⟩,⟨Z1123,(R Z2460 u64 64),Z3914,Z1123⟩,⟨Z1535,Z2748,(R Z4137 u60 60),Z1535⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1752,Z2799,(R u65 Z33 65)⟩,⟨Z485,(R u57 Z2076 57),(R u63 (R u31 Z3226 31) 63),Z485⟩,⟨Z864,(R u101 Z2316 101),Z3719,Z864⟩,⟨Z1224,Z2541,(R Z3953 u12 12),Z1224⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1819,Z2909,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u92 Z589 92),Z2148,Z3321,(R u92 Z589 92)⟩,⟨Z909,Z2358,Z3787,Z909⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2619 u59 59),(R Z4031 u60 60),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R Z296 u69 69),(R u37 Z1906 37),(R u121 Z2941 121),(R Z296 u69 69)⟩,⟨Z701,Z2219,Z3427,Z701⟩,⟨Z1054,Z2382,Z3875,Z1054⟩,⟨Z1490,Z2679,Z4086,Z1490⟩⟩,⟨⟨(R u65 Z415 65),(R u101 (R u71 Z1988 71) 101),(R u121 Z3137 121),(R u65 Z415 65)⟩,⟨Z794,Z2260,Z3579,Z794⟩,⟨Z1128,Z2484,(R Z3933 u60 60),Z1128⟩,⟨Z1541,Z2770,(R Z4150 u60 60),Z1541⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1757,Z2833,(R u65 Z64 65)⟩,⟨Z492,(R u121 Z2102 121),Z3303,Z492⟩,⟨Z877,Z2330,Z3756,Z877⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z2566 u58 58),(R (R Z3957 u12 12) u60 60),(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨Z141,Z1843,(R u57 Z2924 57),Z141⟩,⟨Z635,(R Z2164 u122 122),Z3333,Z635⟩,⟨Z916,Z2365,Z3820,Z916⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),Z2644,(R Z4066 u32 32),(R (R (R u27 Z1365 27) u28 28) u59 59)⟩⟩,⟨⟨(R u71 Z330 71),(R u101 Z1932 101),(R (R u121 Z2945 121) u122 122),(R u71 Z330 71)⟩,⟨(R u71 Z733 71),Z2223,Z3509,(R u71 Z733 71)⟩,⟨(R Z1075 u69 69),Z2409,Z3879,(R Z1075 u69 69)⟩,⟨(R Z1496 u95 95),Z2685,Z4100,(R Z1496 u95 95)⟩⟩,⟨⟨Z450,Z2022,(R Z3155 u127 127),Z450⟩,⟨Z800,Z2264,Z3663,Z800⟩,⟨(R u71 Z1174 71),Z2488,(R Z3940 u12 12),(R u71 Z1174 71)⟩,⟨Z1552,Z2781,(R Z4159 u60 60),Z1552⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u101 (R u65 Z1704 65) 101),Z2790,(R u65 Z21 65)⟩,⟨Z467,Z2056,(R (R Z3183 u30 30) u58 58),Z467⟩,⟨(R u65 Z843 65),Z2269,Z3708,(R u65 Z843 65)⟩,⟨Z1209,(R u57 Z2503 57),(R Z3946 u12 12),Z1209⟩⟩,⟨⟨(R u65 Z70 65),Z1765,Z2888,(R u65 Z70 65)⟩,⟨Z523,Z2126,Z3308,Z523⟩,⟨Z884,Z2342,Z3763,Z884⟩,⟨(R u121 Z1279 121),(R Z2592 u122 122),(R Z3995 u56 56),(R u121 Z1279 121)⟩⟩,⟨⟨Z186,Z1870,(R (R (R u57 Z2929 57) u58 58) u59 59),Z186⟩,⟨(R Z678 u30 30),Z2170,Z3382,(R Z678 u30 30)⟩,⟨Z956,Z2370,Z3839,Z956⟩,⟨(R u92 Z1438 92),Z2657,(R Z4071 u32 32),(R u92 Z1438 92)⟩⟩,⟨⟨(R u71 Z366 71),(R u101 Z1938 101),(R u92 Z3097 92),(R u71 Z366 71)⟩,⟨Z773,Z2251,Z3566,Z773⟩,⟨Z1113,Z2435,(R Z3896 u12 12),Z1113⟩,⟨Z1529,(R u101 Z2729 101),(R Z4126 u60 60),Z1529⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1732,Z2794,(R u65 Z26 65)⟩,⟨Z479,(R u57 Z2067 57),(R Z3207 u122 122),Z479⟩,⟨(R u65 Z851 65),(R u101 Z2307 101),Z3715,(R u65 Z851 65)⟩,⟨Z1220,(R u121 Z2525 121),(R Z3950 u12 12),Z1220⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1814,Z2904,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u92 Z586 92),(R Z2142 u58 58),(R Z3314 u127 127),(R u92 Z586 92)⟩,⟨Z897,Z2348,Z3783,Z897⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z2615 u59 59),(R Z4014 u60 60),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩⟩,⟨⟨Z290,(R u101 Z1898 101),(R u121 Z2938 121),Z290⟩,⟨Z687,(R Z2194 u59 59),Z3388,Z687⟩,⟨(R Z992 u28 28),Z2374,Z3868,(R Z992 u28 28)⟩,⟨(R u92 (R Z1442 u91 91) 92),Z2676,(R (R Z4075 u32 32) u56 56),(R u92 (R Z1442 u91 91) 92)⟩⟩,⟨⟨(R u1 Z389 1),(R u37 (R u7 Z1962 7) 37),(R u57 Z3110 57),(R u1 Z389 1)⟩,⟨Z787,Z2256,Z3572,Z787⟩,⟨Z1124,Z2473,Z3920,Z1124⟩,⟨Z1536,Z2753,Z4138,Z1536⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1753,Z2806,(R (R u65 Z34 65) u69 69)⟩,⟨Z487,(R u121 Z2093 121),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z487⟩,⟨Z866,(R u101 Z2317 101),Z3721,Z866⟩,⟨Z1226,(R Z2562 u58 58),(R Z3954 u12 12),Z1226⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1822,Z2910,(R u71 (R u65 Z125 65) 71)⟩,⟨Z594,Z2152,Z3322,Z594⟩,⟨Z911,Z2359,Z3789,Z911⟩,⟨(R u92 Z1328 92),Z2641,(R (R Z4050 u29 29) u32 32),(R u92 Z1328 92)⟩⟩,⟨⟨(R (R (R u7 (R Z317 u5 5) 7) u15 15) u23 23),(R u37 Z1907 37),(R u121 Z2942 121),(R (R (R u7 (R Z317 u5 5) 7) u15 15) u23 23)⟩,⟨Z702,Z2220,Z3456,Z702⟩,⟨Z1058,Z2383,Z3876,Z1058⟩,⟨Z1493,Z2680,(R Z4096 u56 56),Z1493⟩⟩,⟨⟨Z436,(R u101 (R u71 Z1997 71) 101),(R u121 Z3138 121),Z436⟩,⟨Z796,Z2261,Z3620,Z796⟩,⟨(R u71 Z1165 71),Z2485,(R Z3934 u60 60),(R u71 Z1165 71)⟩,⟨Z1542,Z2771,(R Z4154 u56 56),Z1542⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1758,Z2839,(R u65 Z65 65)⟩,⟨Z493,(R u121 Z2106 121),Z3304,Z493⟩,⟨Z878,Z2332,Z3758,Z878⟩,⟨(R u57 Z1244 57),(R Z2567 u58 58),(R Z3958 u12 12),(R u57 Z1244 57)⟩⟩,⟨⟨Z157,Z1865,(R u57 Z2925 57),Z157⟩,⟨Z637,(R Z2166 u122 122),Z3335,Z637⟩,⟨Z917,Z2366,Z3823,Z917⟩,⟨(R u92 Z1432 92),Z2645,(R Z4067 u32 32),(R u92 Z1432 92)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u101 Z1933 101),(R u121 Z3027 121),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z736 71),Z2224,Z3512,(R u71 Z736 71)⟩,⟨Z1076,Z2412,Z3880,Z1076⟩,⟨(R Z1497 u95 95),Z2687,(R Z4110 u56 56),(R Z1497 u95 95)⟩⟩,⟨⟨Z457,Z2029,Z3158,Z457⟩,⟨Z801,Z2265,Z3665,Z801⟩,⟨(R Z1177 u95 95),(R u57 Z2490 57),(R Z3941 u12 12),(R Z1177 u95 95)⟩,⟨(R Z1656 u95 95),Z2783,(R (R Z4162 u56 56) u60 60),(R Z1656 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1712,Z2791,(R u65 Z22 65)⟩,⟨Z470,Z2057,(R (R (R Z3184 u30 30) u58 58) u64 64),Z470⟩,⟨(R u65 Z845 65),Z2272,Z3710,(R u65 Z845 65)⟩,⟨Z1210,(R u121 Z2516 121),(R Z3947 u12 12),Z1210⟩⟩,⟨⟨(R u65 Z71 65),Z1773,Z2889,(R u65 Z71 65)⟩,⟨Z532,(R Z2138 u58 58),Z3309,Z532⟩,⟨Z891,Z2343,Z3775,Z891⟩,⟨(R u121 Z1280 121),(R Z2593 u122 122),(R Z3996 u60 60),(R u121 Z1280 121)⟩⟩,⟨⟨Z188,(R u37 (R Z1888 u5 5) 37),(R u121 Z2935 121),Z188⟩,⟨Z679,Z2185,Z3384,Z679⟩,⟨(R Z964 u91 91),Z2371,Z3854,(R Z964 u91 91)⟩,⟨(R u92 Z1439 92),Z2663,(R Z4072 u32 32),(R u92 Z1439 92)⟩⟩,⟨⟨(R u71 Z367 71),(R u101 Z1939 101),(R u92 Z3098 92),(R u71 Z367 71)⟩,⟨(R (R (R Z779 u12 12) u15 15) u32 32),Z2252,Z3568,(R (R (R Z779 u12 12) u15 15) u32 32)⟩,⟨Z1115,(R Z2456 u64 64),(R Z3909 u32 32),Z1115⟩,⟨Z1530,(R u101 Z2736 101),(R Z4127 u60 60),Z1530⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1750,Z2795,(R u65 Z31 65)⟩,⟨Z481,(R u57 Z2070 57),(R Z3209 u122 122),Z481⟩,⟨(R u65 Z856 65),(R u101 Z2310 101),Z3716,(R u65 Z856 65)⟩,⟨Z1222,(R u121 Z2529 121),(R Z3951 u12 12),Z1222⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1817,Z2906,(R u7 (R u1 Z100 1) 7)⟩,⟨Z587,(R Z2143 u58 58),(R Z3315 u127 127),Z587⟩,⟨Z902,Z2349,Z3784,Z902⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z2616 u59 59),(R Z4019 u32 32),(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z291,(R u101 Z1901 101),(R u121 Z2939 121),Z291⟩,⟨Z699,Z2217,Z3390,Z699⟩,⟨(R Z994 u28 28),Z2375,Z3873,(R Z994 u28 28)⟩,⟨(R u92 (R Z1444 u91 91) 92),Z2677,(R (R Z4076 u32 32) u60 60),(R u92 (R Z1444 u91 91) 92)⟩⟩,⟨⟨(R u1 Z398 1),(R u37 (R u7 Z1973 7) 37),(R u57 Z3111 57),(R u1 Z398 1)⟩,⟨Z790,Z2257,Z3574,Z790⟩,⟨Z1126,Z2475,Z3922,Z1126⟩,⟨Z1539,Z2758,(R Z4144 u60 60),Z1539⟩⟩⟩,⟨⟨⟨Z35,Z1755,(R u63 Z2817 63),Z35⟩,⟨Z489,(R u121 Z2096 121),Z3301,Z489⟩,⟨Z873,Z2325,Z3722,Z873⟩,⟨Z1228,(R Z2563 u58 58),(R Z3955 u12 12),Z1228⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1825,Z2911,(R u71 (R u65 Z126 65) 71)⟩,⟨Z628,Z2154,Z3323,Z628⟩,⟨Z912,Z2361,Z3791,Z912⟩,⟨(R Z1339 u122 122),Z2642,(R (R Z4062 u29 29) u60 60),(R Z1339 u122 122)⟩⟩,⟨⟨(R u71 Z320 71),(R u37 Z1910 37),(R u121 Z2943 121),(R u71 Z320 71)⟩,⟨Z703,Z2221,Z3469,Z703⟩,⟨Z1067,(R u63 Z2385 63),Z3877,Z1067⟩,⟨(R Z1494 u95 95),Z2681,(R Z4097 u60 60),(R Z1494 u95 95)⟩⟩,⟨⟨Z440,(R u101 (R u71 Z1999 71) 101),(R u121 Z3149 121),Z440⟩,⟨Z797,Z2262,Z3653,Z797⟩,⟨(R u71 Z1167 71),Z2486,Z3936,(R u71 Z1167 71)⟩,⟨Z1543,(R Z2776 u56 56),(R Z4155 u60 60),Z1543⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1760,(R Z2853 u127 127),(R u65 Z66 65)⟩,⟨(R u27 Z509 27),(R u121 Z2109 121),Z3305,(R u27 Z509 27)⟩,⟨Z879,Z2339,Z3759,Z879⟩,⟨(R u57 (R u27 Z1250 27) 57),(R Z2588 u122 122),(R Z3965 u32 32),(R u57 (R u27 Z1250 27) 57)⟩⟩,⟨⟨Z160,Z1867,(R u57 Z2926 57),Z160⟩,⟨(R Z647 u69 69),(R Z2167 u122 122),Z3337,(R Z647 u69 69)⟩,⟨(R u27 Z919 27),Z2367,Z3830,(R u27 Z919 27)⟩,⟨(R u92 Z1433 92),Z2647,(R Z4068 u32 32),(R u92 Z1433 92)⟩⟩,⟨⟨(R u7 Z340 7),(R u101 Z1934 101),(R u121 Z3028 121),(R u7 Z340 7)⟩,⟨(R u71 Z740 71),Z2225,Z3550,(R u71 Z740 71)⟩,⟨Z1103,Z2415,Z3881,Z1103⟩,⟨Z1498,Z2690,(R Z4111 u60 60),Z1498⟩⟩,⟨⟨Z458,(R Z2034 u56 56),(R (R Z3179 u58 58) u64 64),Z458⟩,⟨Z803,Z2266,Z3668,Z803⟩,⟨Z1182,(R u57 Z2493 57),(R Z3942 u12 12),Z1182⟩,⟨(R u101 (R u65 Z1692 65) 101),Z2784,(R Z4163 u56 56),(R u101 (R u65 Z1692 65) 101)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2478513 ok2478513)
