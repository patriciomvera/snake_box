import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2488235 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457393) (lf 155653) (lf 155653)) (lf 6644097059) (lf 55531042021381) (lf 68726792429645)) (node (lf 3288473613) (lf 10994520702001000833058) (lf 14698602707) (lf 8255135803)) (node (lf 6641530511650192507012) (lf 3959857203) (lf 51132995575837) (lf 3293455)) (node (lf 51129505521691) (lf 16980123805) (lf 13134568226422340206628) (lf 3473729))) (node (node (node (lf 4630683653) (lf 3506557) (lf 4630683653) (lf 4630683653)) (lf 10773348923200854310916) (lf 7047012361) (lf 7449960551)) (node (lf 7674638256168252833928) (lf 59926403964965) (lf 121510599237829) (lf 1711436586065690716)) (node (lf 118207768879251) (lf 1482805) (lf 16980353181) (lf 3522841)) (node (lf 4228128799) (lf 35738356211743) (lf 13208364209916567371846) (lf 3375445))) (node (node (node (lf 1677860873) (lf 98967589650476) (lf 1677860873) (lf 1677860873)) (lf 1368103) (lf 5436448837) (lf 7449976881)) (node (lf 29138736029715) (lf 7449468971) (lf 119311441649815) (lf 140204511707326)) (node (lf 1261021641035644936) (lf 105015642841255) (lf 140202699612375) (lf 3326247)) (node (lf 14966579351) (lf 106115691372703) (lf 7047274597) (lf 3342685))) (node (node (node (lf 95117487743109) (lf 116560715481146) (lf 95117487743109) (lf 95117487743109)) (lf 15637733541) (lf 15906611405) (lf 2056419)) (node (lf 86321931657363) (lf 35737416622125) (lf 6241869851) (lf 3449251)) (node (lf 32437539397651) (lf 9224227823600260169882) (lf 7181475939) (lf 3359031)) (node (lf 10805829785) (lf 175926223028272) (lf 16040943787) (lf 3539301)))) (node (node (node (node (lf 1335429) (lf 3424627) (lf 1335429) (lf 1335429)) (lf 12013854883) (lf 125908377182341) (lf 130307900350637)) (node (lf 3288604689) (lf 102815948431523) (lf 1744981) (lf 16980598971)) (node (lf 30238247673875) (lf 3691405347) (lf 12839492372788973043740) (lf 3358995)) (node (lf 51129505521677) (lf 16979959965) (lf 130307766132963) (lf 3227975))) (node (node (node (lf 10000343173) (lf 3408255) (lf 10000343173) (lf 10000343173)) (lf 99517413499043) (lf 1477237857080344584) (lf 8523735087)) (node (lf 1812127763) (lf 11068532859376786243596) (lf 972894631594852500) (lf 139105000063196)) (node (lf 100615985488019) (lf 1387137825643986964) (lf 9298154428528259072156) (lf 3326235)) (node (lf 6375596059) (lf 34638576148527) (lf 13208364209366475784230) (lf 3490133))) (node (node (node (lf 10268778629) (lf 117659287601196) (lf 10268778629) (lf 10268778629)) (lf 1324114368627269666) (lf 5167947789) (lf 1657385143260479536)) (node (lf 46732801122323) (lf 11879702699) (lf 999917878962176150) (lf 3162371)) (node (lf 84122774184073) (lf 855784546461073558) (lf 14967054545) (lf 3326251)) (node (lf 35736342749213) (lf 105015911309487) (lf 15638249700) (lf 3277151))) (node (node (node (lf 112710479093893) (lf 1572928) (lf 112710479093893) (lf 112710479093893)) (lf 15637815461) (lf 663569) (lf 1859763)) (node (lf 117108525670547) (lf 4362477613) (lf 14967087323) (lf 3514795)) (node (lf 10404368998033204142098) (lf 16980123835) (lf 7181459491) (lf 3506487)) (node (lf 10805813393) (lf 175926222913568) (lf 1941613) (lf 3457383)))) (node (node (node (node (lf 872488965) (lf 3449251) (lf 872488965) (lf 872488965)) (lf 29140078338083) (lf 1630279) (lf 130307497500845)) (node (lf 11879456909) (lf 129205167022243) (lf 1531274456545771540) (lf 16846250171)) (node (lf 47832447000599) (lf 12550840499) (lf 14832853149) (lf 3211543)) (node (lf 10478164982626875817996) (lf 1135009372759752860) (lf 1062977070778040484) (lf 3490121))) (node (node (node (lf 13221601413) (lf 3539327) (lf 13221601413) (lf 13221601413)) (lf 11611185285) (lf 876621) (lf 140203773485287)) (node (lf 10403111059) (lf 15906218125) (lf 52232641372183) (lf 1720444884832075838)) (node (lf 963857191877664914) (lf 99517749035156) (lf 69825364418591) (lf 3178785)) (node (lf 10805829787) (lf 69823216705567) (lf 131407143526599) (lf 3424599))) (node (node (node (lf 24740957921293) (lf 100067638165556) (lf 24740957921293) (lf 24740957921293)) (lf 12282355879) (lf 100344827939109294114897932) (lf 1657384043480219696)) (node (lf 29138736029701) (lf 11745452199) (lf 14564384981) (lf 3252619)) (node (lf 88520954912905) (lf 104465886920854) (lf 122060556402896) (lf 3522861)) (node (lf 35736342732817) (lf 140200551833775) (lf 7449960491) (lf 3514795))) (node (node (node (lf 148437157003280) (lf 1867876) (lf 148437157003280) (lf 148437157003280)) (lf 127554490237064) (lf 5839167571) (lf 8523849851)) (node (lf 117108525703317) (lf 11879702701) (lf 14698569883) (lf 3227913)) (node (lf 120409073885339) (lf 12550774941) (lf 15369789603) (lf 3440955)) (node (lf 12953329817) (lf 1613893) (lf 68726792478821) (lf 3391851)))) (node (node (node (node (lf 1409392645) (lf 3391869) (lf 1409392645) (lf 1409392645)) (lf 55528894341157) (lf 1884359) (lf 1067481769849749676)) (node (lf 14026940553) (lf 1053944579064422562) (lf 121510599237843) (lf 68727732019293)) (node (lf 10256777031044749778962) (lf 12282388643) (lf 16980353237) (lf 3375385)) (node (lf 14832345237) (lf 35738356244527) (lf 1062977070777794724) (lf 3260747))) (node (node (node (lf 7231862348606289805445) (lf 100066027552796) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15369281669) (lf 1925325) (lf 139654017663150)) (node (lf 14161240211) (lf 4228259887) (lf 1540278906820018198) (lf 140204578824383)) (node (lf 18143619768341) (lf 1396149973036711958) (lf 17114587355) (lf 3309861)) (node (lf 10671579287) (lf 96114251522628260181950494) (lf 1071984270166769830) (lf 3359067))) (node (node (node (lf 9887797112474236461060) (lf 102266795671606) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 127005875364007) (lf 14027432077) (lf 811091)) (node (lf 46731190509573) (lf 16040452263) (lf 119311374647448) (lf 3326211)) (node (lf 972865490711134344) (lf 11585104751532957909034) (lf 122060287901856) (lf 3424565)) (node (lf 10625612834976808763408) (lf 9371806279240076607646) (lf 15906726115) (lf 3391845))) (node (node (lf 11678236816) (lf 32438747504683) (lf 5839151123) (lf 8523833451)) (node (lf 99516339626117) (lf 12953460881) (lf 68725718605909) (lf 3162383)) (node (lf 981886983952621714) (lf 12953493661) (lf 1876069) (lf 3350935)) (node (lf 2617548835) (lf 6778691653) (lf 7315693613) (lf 3342703))))) (node (node (node (node (node (lf 286739) (lf 3482023) (lf 286739) (lf 286739)) (lf 6644129827) (lf 125908377247941) (lf 68726792429613)) (node (lf 2214731785) (lf 10994736874783114616866) (lf 14430134419) (lf 17114833147)) (node (lf 7822122132367603810436) (lf 3557187619) (lf 68725718556701) (lf 3326223)) (node (lf 51129237069845) (lf 12148121757) (lf 13134550210374361710628) (lf 3506497))) (node (node (node (lf 4630814725) (lf 3539325) (lf 4630814725) (lf 4630814725)) (lf 11611185315) (lf 7047094341) (lf 8523735147)) (node (lf 1204243) (lf 11068262641749675245580) (lf 121510330671253) (lf 208915598770268)) (node (lf 100615985504407) (lf 169328347856932) (lf 139103053717709) (lf 3195163)) (node (lf 6375612447) (lf 69823350956087) (lf 13208364209916567371814) (lf 3391829))) (node (node (node (lf 1188963496839159812) (lf 100067101294636) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 56628540137507) (lf 6241787981) (lf 7449944113)) (node (lf 46730922074131) (lf 4228243495) (lf 122609976631495) (lf 140204511576254)) (node (lf 1261025489527685128) (lf 105015642841239) (lf 1144036915530088606) (lf 3195179)) (node (lf 14966841503) (lf 140200686117047) (lf 860263) (lf 3162463))) (node (node (node (lf 112709673787525) (lf 117660227125306) (lf 112709673787525) (lf 112709673787525)) (lf 11879637129) (lf 15906480269) (lf 2056403)) (node (lf 99516071190675) (lf 3288719405) (lf 6376087635) (lf 3457285)) (node (lf 50031738724379) (lf 12953542837) (lf 6778806307) (lf 3408183)) (node (lf 12953329823) (lf 175926223028256) (lf 15772442795) (lf 3359079)))) (node (node (node (node (lf 1335443) (lf 3506547) (lf 1335443) (lf 1335443)) (lf 15235080355) (lf 125358554316997) (lf 139104127639725)) (node (lf 5436088337) (lf 129204227498147) (lf 51132995624981) (lf 17114816747)) (node (lf 47830433718291) (lf 3691405331) (lf 12839492372788972978204) (lf 3391763)) (node (lf 51129237020685) (lf 864793395117523100) (lf 130307497681061) (lf 3375433))) (node (node (node (lf 11074084997) (lf 3441023) (lf 11074084997) (lf 11074084997)) (lf 125905692565667) (lf 1477237857751449608) (lf 69826438324327)) (node (lf 82814444134824463330082835) (lf 15906218155) (lf 990909030104334484) (lf 2089087)) (node (lf 118209782145171) (lf 169328347742228) (lf 1826911) (lf 3391773)) (node (lf 4228112407) (lf 34638576148511) (lf 131407277777123) (lf 3539285))) (node (node (node (lf 10268844169) (lf 125355869110316) (lf 10268844169) (lf 10268844169)) (lf 11745419427) (lf 7315628109) (lf 13577299093589848621104)) (node (lf 15944596496389) (lf 11879702695) (lf 972895731106496662) (lf 3187075)) (node (lf 119307280507029) (lf 104465887019174) (lf 14967054497) (lf 3375405)) (node (lf 35736342749209) (lf 105015911309471) (lf 1925227) (lf 3293535))) (node (node (node (lf 112711552966797) (lf 1736788) (lf 112711552966797) (lf 112711552966797)) (lf 15637717129) (lf 14027432081) (lf 1728691)) (node (lf 117110136283283) (lf 3288702993) (lf 14832853203) (lf 3547567)) (node (lf 10404369013426501148690) (lf 12550840493) (lf 13060772241828668530722) (lf 3522871)) (node (lf 12953329821) (lf 12953575601) (lf 7315742821) (lf 3506535)))) (node (node (node (node (lf 1409359877) (lf 3187075) (lf 1409359877) (lf 1409359877)) (lf 55528357404707) (lf 6912925767) (lf 139104127393965)) (node (lf 14026940557) (lf 837765199746654370) (lf 1531270608053633044) (lf 16846119099)) (node (lf 47832446984211) (lf 12148170915) (lf 139103053766869) (lf 3227927)) (node (lf 10478164982626875768844) (lf 1135012671294636188) (lf 8707908163813707907236) (lf 3162443))) (node (node (node (lf 11074183301) (lf 100065759117336) (lf 11074183301) (lf 11074183301)) (lf 15369347237) (lf 876635) (lf 140203773485231)) (node (lf 12013723795) (lf 8707655931444491223180) (lf 1540282755446358086) (lf 1720444884831944766)) (node (lf 963870386419859607) (lf 1499191) (lf 1576312102422495262) (lf 3277089)) (node (lf 10805829783) (lf 69823216672815) (lf 1071984270166999238) (lf 3473751))) (node (node (node (lf 24740957888517) (lf 116560312827956) (lf 24740957888517) (lf 24740957888517)) (lf 15503581351) (lf 14027432133) (lf 1007715)) (node (lf 46730922074117) (lf 12819226795) (lf 119311441764505) (lf 3285391)) (node (lf 720660063086346376) (lf 855784546461073558) (lf 999920078052524192) (lf 3178801)) (node (lf 35736342700049) (lf 140200551833759) (lf 7181459499) (lf 3228003))) (node (node (node (lf 1302673) (lf 1884262) (lf 1302673) (lf 1302673)) (lf 127555161342088) (lf 6107603027) (lf 8389615723)) (node (lf 99516071190661) (lf 12953460911) (lf 16846119067) (lf 3178765)) (node (lf 837756402579759250) (lf 16980074669) (lf 15772475619) (lf 3522875)) (node (lf 12953329809) (lf 5704884293) (lf 68726792478765) (lf 3441003)))) (node (node (node (node (lf 2483134469) (lf 3416479) (lf 2483134469) (lf 2483134469)) (lf 55528357404677) (lf 4765294601) (lf 1135037413930401964)) (node (lf 11879587985) (lf 1417261) (lf 121510330785989) (lf 1711436586065690716)) (node (lf 10256777044239291965458) (lf 12282388627) (lf 14832803997) (lf 3408153)) (node (lf 8117288054694580748428) (lf 35738356244511) (lf 1892455) (lf 3342667))) (node (node (node (lf 1122313) (lf 117658213859356) (lf 1122313) (lf 1122313)) (lf 125905692565637) (lf 1925339) (lf 139654017630382)) (node (lf 7748434236364146507923) (lf 7449485359) (lf 1540282755446259734) (lf 140204578693311)) (node (lf 10330320810210796666888) (lf 1396146124410372118) (lf 17114587351) (lf 3211559)) (node (lf 12819095707) (lf 106115691405495) (lf 1071983720075411622) (lf 3440987))) (node (node (node (lf 9887797121270329483268) (lf 117659958689846) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1035927981531652258) (lf 14832738501) (lf 811059)) (node (lf 46732801187861) (lf 16040583343) (lf 1794139) (lf 3350935)) (node (lf 972865490711117960) (lf 11585104751532957909018) (lf 120960776274080) (lf 3473717)) (node (lf 88521357631641) (lf 1581121) (lf 15906726059) (lf 3424613))) (node (node (lf 1187857) (lf 32438613270563) (lf 14430150867) (lf 8523833435)) (node (lf 117108525670533) (lf 864788446912544912) (lf 51133398294557) (lf 3211535)) (node (lf 1286173) (lf 16980123829) (lf 59930162520101) (lf 3375425)) (node (lf 2885984291) (lf 5704818693) (lf 8389501005) (lf 3375473))))) (node (node (node (node (node (lf 141839281831940) (lf 3359091) (lf 141839281831940) (lf 141839281831940)) (lf 11208532131) (lf 117111747289221) (lf 68726792233005)) (node (lf 3288473609) (lf 10994736881380318601250) (lf 14698569875) (lf 16980599019)) (node (lf 7822230220957683957892) (lf 3557187603) (lf 68725718491165) (lf 3457297)) (node (lf 18143888187405) (lf 16980025517) (lf 13134568224772871192612) (lf 3522881))) (node (node (node (lf 78582687194285503361908741) (lf 3359103) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 12148056227) (lf 1477237857751449668) (lf 8523735143)) (node (lf 1543675923) (lf 11068532859376786292772) (lf 990910679573217476) (lf 16980599021)) (node (lf 118208171548823) (lf 169328347856916) (lf 121510330736797) (lf 3244315)) (node (lf 2080595991) (lf 69823350956079) (lf 13208337187768711561254) (lf 3424597))) (node (node (node (lf 84122371432581) (lf 102266124582956) (lf 84122371432581) (lf 84122371432581)) (lf 56628540203047) (lf 5436448781) (lf 7449747505)) (node (lf 29139004465171) (lf 7449468967) (lf 122609976533143) (lf 140203706269886)) (node (lf 1261025489527668744) (lf 100617327796375) (lf 14967087321) (lf 3244331)) (node (lf 1318945) (lf 140200686117039) (lf 860261) (lf 3211615))) (node (node (node (lf 95118293082253) (lf 1523770) (lf 95118293082253) (lf 95118293082253)) (lf 15637815463) (lf 1712209) (lf 2056371)) (node (lf 117108257235091) (lf 4362477615) (lf 6376087579) (lf 3482023)) (node (lf 32437673615379) (lf 12953542829) (lf 7181492323) (lf 3424567)) (node (lf 88521223381137) (lf 1441187619047604256) (lf 16846250155) (lf 3408231)))) (node (node (node (node (lf 10872832132) (lf 3539315) (lf 10872832132) (lf 10872832132)) (lf 8338730055520019054755) (lf 116561924366468) (lf 139104127590605)) (node (lf 82209907429036952849055752) (lf 129205167038635) (lf 51132995510293) (lf 17114816731)) (node (lf 30238650343447) (lf 3959840803) (lf 14832853205) (lf 3522835)) (node (lf 10477894764999764770828) (lf 1135012671697354924) (lf 130307766132933) (lf 3424585))) (node (node (node (lf 13221568645) (lf 3473791) (lf 13221568645) (lf 13221568645)) (lf 125906229436579) (lf 1477237857751433224) (lf 69826438291503)) (node (lf 10134659219) (lf 15906250925) (lf 990910679573102740) (lf 69826438225983)) (node (lf 118209782210711) (lf 12148170901) (lf 69825364451415) (lf 3490077)) (node (lf 6375596055) (lf 69823216705591) (lf 131407277777063) (lf 3359063))) (node (node (node (lf 83572548509828) (lf 1409068) (lf 83572548509828) (lf 83572548509828)) (lf 12282290339) (lf 6241755149) (lf 1657385143260282928)) (node (lf 29139004497941) (lf 12819243183) (lf 999917878962077846) (lf 3195139)) (node (lf 88520954929289) (lf 104465887019158) (lf 14832836817) (lf 3391789)) (node (lf 18143888220177) (lf 140200551866551) (lf 7449976939) (lf 3318163))) (node (node (node (lf 918820095555379332) (lf 125358687682646) (lf 918820095555379332) (lf 918820095555379332)) (lf 96768164659336) (lf 14027423888) (lf 137454121795762)) (node (lf 86321931657349) (lf 4362477585) (lf 14967070931) (lf 3178761)) (node (lf 102814874558611) (lf 12550840477) (lf 15504023779) (lf 3359035)) (node (lf 106113677861009) (lf 12953575585) (lf 8389501035) (lf 3539303)))) (node (node (node (node (lf 2483101701) (lf 3219847) (lf 2483101701) (lf 2483101701)) (lf 55528894275619) (lf 179227241136199) (lf 1135037413930598604)) (node (lf 10805715081) (lf 1053937981860438178) (lf 12544200348022960848916) (lf 9372081034554964132026)) (node (lf 47832447049751) (lf 12148170899) (lf 121510733455517) (lf 3277079)) (node (lf 10805813397) (lf 1564735) (lf 1044961022799544484) (lf 3195211))) (node (node (node (lf 13221666949) (lf 1245208) (lf 13221666949) (lf 13221666949)) (lf 12148056197) (lf 181426532859980) (lf 140203773452463)) (node (lf 14161207443) (lf 1433647) (lf 12617996332616565440534) (lf 1720444884026638398)) (node (lf 963870386419851410) (lf 34638307581975) (lf 1576329145188302878) (lf 3178789)) (node (lf 12819112095) (lf 69823216672799) (lf 1071984270166999206) (lf 3490135))) (node (node (node (lf 42334217805837) (lf 117659824472116) (lf 42334217805837) (lf 42334217805837)) (lf 15503646887) (lf 14832771277) (lf 1007699)) (node (lf 46732801155093) (lf 16040452267) (lf 14564384921) (lf 3293443)) (node (lf 972865490711134356) (lf 1531963) (lf 122060556402848) (lf 3375413)) (node (lf 10625473221738958618640) (lf 7084410014100092207262) (lf 109412288176133265261609002) (lf 3342691))) (node (node (node (lf 1433745) (lf 2064508) (lf 1433745) (lf 1433745)) (lf 127555161325704) (lf 5704933395) (lf 8389615707)) (node (lf 117108257235077) (lf 12953460909) (lf 9224371956933029675162) (lf 3195149)) (node (lf 981871590655615122) (lf 16980074653) (lf 15504007331) (lf 3244351)) (node (lf 7084274890716363292816) (lf 6778626117) (lf 8389501029) (lf 3457387)))) (node (node (node (node (lf 4630618117) (lf 3441021) (lf 4630618117) (lf 4630618117)) (lf 55528894275589) (lf 7047094343) (lf 1135037413527748780)) (node (lf 14027071633) (lf 26941055131685) (lf 121510330785941) (lf 208915598884972)) (node (lf 87421443301523) (lf 12550824099) (lf 16980353229) (lf 3424537)) (node (lf 2214846491) (lf 69823350956091) (lf 61029808365607) (lf 3440973))) (node (node (node (lf 1140924421) (lf 1277980) (lf 1140924421) (lf 1140924421)) (lf 125906229436549) (lf 15705260236) (lf 7449976937)) (node (lf 1220629) (lf 3154468903) (lf 12617996332616565440534) (lf 140203773386943)) (node (lf 10330320810210796666888) (lf 1396149973036613654) (lf 14967038111) (lf 3227943)) (node (lf 14966579355) (lf 140200686117051) (lf 1908841) (lf 3195229))) (node (node (node (lf 9887797121271134789636) (lf 125356540198966) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 11879637157) (lf 15906480325) (lf 679987)) (node (lf 46732801122309) (lf 8781505959783715651750) (lf 6376104027) (lf 3416479)) (node (lf 1269787) (lf 11585104749883086422042) (lf 1859683) (lf 3506485)) (node (lf 10805829789) (lf 35738356162593) (lf 16040943843) (lf 3457381))) (node (node (lf 1140957193) (lf 58827831877675) (lf 14698586323) (lf 8523833403)) (node (lf 117110136348821) (lf 1466419) (lf 68725718605853) (lf 3244303)) (node (lf 18143888236565) (lf 12953428125) (lf 55531981545509) (lf 3408193)) (node (lf 6644080675) (lf 6778560517) (lf 8389500973) (lf 3408241))))) (node (node (node (node (node (lf 1204357) (lf 3391859) (lf 1204357) (lf 1204357)) (lf 15235063971) (lf 125907840311429) (lf 139104127639781)) (node (lf 5435957257) (lf 102816082665643) (lf 981902380739747986) (lf 16980599003)) (node (lf 1237015) (lf 3959873587) (lf 12839352759550854397980) (lf 3490065)) (node (lf 51129505521685) (lf 16980025501) (lf 13134568226422339960868) (lf 3547567))) (node (node (node (lf 9463472261) (lf 3383707) (lf 9463472261) (lf 9463472261)) (lf 15369281699) (lf 12101532530699875680264) (lf 7449927727)) (node (lf 1812111379) (lf 11068532859376786292748) (lf 990910679573217428) (lf 16980484317)) (node (lf 118209782161559) (lf 1387137825643986964) (lf 139103053717661) (lf 3277083)) (node (lf 4228112411) (lf 69823350956063) (lf 13208364209916567142438) (lf 3473749))) (node (node (node (lf 9731907717) (lf 116559775957036) (lf 9731907717) (lf 9731907717)) (lf 1324087980348203042) (lf 6241755205) (lf 1657385143260479568)) (node (lf 46731190509587) (lf 7449600047) (lf 999917878962176198) (lf 1148555359906676926)) (node (lf 88520954929301) (lf 105015642742935) (lf 14967087265) (lf 3309867)) (node (lf 18144022470681) (lf 140200686117023) (lf 15638257893) (lf 3244383))) (node (node (node (lf 112710479126669) (lf 116561118134336) (lf 112710479126669) (lf 112710479126669)) (lf 15637733513) (lf 663629) (lf 1859795)) (node (lf 99516339626131) (lf 35737416605713) (lf 104576584825608357357961242) (lf 3490053)) (node (lf 50031738707987) (lf 12953542813) (lf 6913024035) (lf 3473719)) (node (lf 10805813401) (lf 1441187619047604256) (lf 9224444023324234498218) (lf 3424615)))) (node (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (lf 1351717) (lf 125358017388676) (lf 139104127590573)) (node (lf 9731940489) (lf 102816082649251) (lf 1531274456545771588) (lf 17114816699)) (node (lf 47830836387863) (lf 12282405043) (lf 16980353243) (lf 3178773)) (node (lf 10478164982626875818004) (lf 1135012671697289372) (lf 1062977070778040516) (lf 3457353))) (node (node (node (lf 11074117765) (lf 3506559) (lf 11074117765) (lf 11074117765)) (lf 12148121765) (lf 745549) (lf 13503584176538450182190)) (node (lf 10403094675) (lf 15906218149) (lf 1761367) (lf 1720444884832075870)) (node (lf 819742003801809042) (lf 12148056213) (lf 69825364451359) (lf 3522845)) (node (lf 6375858207) (lf 69823216705583) (lf 128108608413863) (lf 3408215))) (node (node (node (lf 1155085) (lf 139649520484396) (lf 1155085) (lf 1155085)) (lf 15503515811) (lf 7315496973) (lf 1657385142991847472)) (node (lf 46731190542357) (lf 16040468655) (lf 999917328870719638) (lf 3227907)) (node (lf 119307280507017) (lf 100617260679318) (lf 14832836769) (lf 3457325)) (node (lf 35736342732825) (lf 140200551866543) (lf 7315742763) (lf 3342687))) (node (node (node (lf 918828892453732493) (lf 1753174) (lf 918828892453732493) (lf 918828892453732493)) (lf 127555161342116) (lf 1728595) (lf 2056315)) (node (lf 99516339658901) (lf 11215908654132681342992) (lf 14967070875) (lf 3211529)) (node (lf 120407060603027) (lf 16980074677) (lf 15772459235) (lf 3391803)) (node (lf 10805780625) (lf 106115624206496) (lf 7315742765) (lf 3359083)))) (node (node (node (node (lf 4630585349) (lf 3375485) (lf 4630585349) (lf 4630585349)) (lf 29140078338053) (lf 1753287) (lf 1135037413930598572)) (node (lf 11879456905) (lf 1053944579064430763) (lf 1531274456545656852) (lf 2072701)) (node (lf 10256632915856673923090) (lf 12550856883) (lf 14832804045) (lf 3293463)) (node (lf 10537312397) (lf 35738356244535) (lf 1062975421309026468) (lf 3244363))) (node (node (node (lf 13221798021) (lf 94568469331996) (lf 13221798021) (lf 13221798021)) (lf 15369412773) (lf 1794253) (lf 131407344877742)) (node (lf 12013756563) (lf 3288719399) (lf 1540282755446358038) (lf 14093884496544365527102)) (node (lf 1253401) (lf 1396149973036711974) (lf 14967070935) (lf 3227941)) (node (lf 14966595743) (lf 96114251527134608856825886) (lf 1044962122311188646) (lf 3539287))) (node (node (node (lf 9887652997286160605188) (lf 1474612) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 127005875298467) (lf 15906513101) (lf 1007667)) (node (lf 29139004465157) (lf 12819226791) (lf 14564368537) (lf 3318163)) (node (lf 972861642219094152) (lf 11584834533905444192282) (lf 122060556337312) (lf 3391797)) (node (lf 10625612834976808796176) (lf 9371810785588751483038) (lf 16040960235) (lf 3375461))) (node (node (node (lf 1433759) (lf 2080894) (lf 1433759) (lf 1433759)) (lf 1400875) (lf 6107619411) (lf 8389615675)) (node (lf 117110136316053) (lf 11879686289) (lf 1810525) (lf 3326221)) (node (lf 981886983952629915) (lf 12953493677) (lf 15772442787) (lf 3277119)) (node (lf 1335331) (lf 5167947781) (lf 7315693645) (lf 3285391)))) (node (node (node (node (lf 2483200005) (lf 3473789) (lf 2483200005) (lf 2483200005)) (lf 10773132750418740527108) (lf 5436399625) (lf 1957999)) (node (lf 14027202705) (lf 59926672416811) (lf 117112149942421) (lf 208915598884956)) (node (lf 100615582834835) (lf 12550824083) (lf 14832738461) (lf 3490073)) (node (lf 2214846487) (lf 35738356211759) (lf 56631493189671) (lf 3490125))) (node (node (node (lf 1677795333) (lf 139648446742556) (lf 1677795333) (lf 1677795333)) (lf 8412526040113556504708) (lf 1679437) (lf 7449976913)) (node (lf 15944596496403) (lf 4228243499) (lf 119311441748119) (lf 140204511707358)) (node (lf 1261025489527685140) (lf 11437260579116744491030) (lf 17114587295) (lf 3309863)) (node (lf 12819095703) (lf 106115691372719) (lf 7047274597) (lf 3277149))) (node (node (node (lf 86321394720901) (lf 1490998) (lf 86321394720901) (lf 86321394720901)) (lf 11208532105) (lf 13758931085) (lf 1666398938913718322)) (node (lf 83418980732527781374738436) (lf 1450033) (lf 8255152219) (lf 3424517)) (node (lf 32437673631771) (lf 12819325099) (lf 6913040483) (lf 3522869)) (node (lf 106113677910169) (lf 1441187619047604256) (lf 16846282987) (lf 3506533))) (node (node (lf 2214731789) (lf 58827831861283) (lf 14295916691) (lf 8255266875)) (node (lf 117110136283269) (lf 3691421747) (lf 68725718556749) (lf 3260687)) (node (lf 18143888236557) (lf 16980123821) (lf 13134568226422340206660) (lf 3440961)) (node (lf 2886000675) (lf 55531042086981) (lf 7315497005) (lf 3441009))))))
set_option maxRecDepth 524288 in
private def p2488235 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b0c33285df0696095431b4a2f87a20f4c03c4a2d80960282515c56f0b2128a62fe86a2944f11c425c4a25805a09b2511c32514431d644c3869e943f041c29584c8943b178414a4a1b8472164250cc2890419285e33886b2942b204c3648004942704440a046f1901e1bc20a8c095005205440264a11915e205a507c325141b2344248479b8f3610d2505c24106a528260a18a078dca0fa2502c71f028927fe09e871f93fe1c7a501c2ff1403035419249ff8fa21d7419249fd85fe0cea4fdc51309e924ae1a7834d05ae24aa1a4c34904be0cc24fcc30f066127de198866b095127d6016804c93e71f742c049f188e20fe424989310afd27be2e183fb13da16942d082430c42224a4f6c5650ace224a4f5c397060e0f7c45589dc93d3195424849e7821a042445249cb87f2272a410c4710f5312443d487d110421a7a4f2c65d0921278e35089e192ee12424efc69d11f219424eec1110671276e20985a48ea7093448242ef85de1d4c038493b8d3a15fc3eec93b0fb924b6496871e8e4317d434e471d90221c72375c6eb0e411bee37d807093b3235c0a249d78826157c2d0490d839e033c48649d585920a5a4dbc255136d274e3bf887888bf117c2cb49d18d0621da4e7c20f06611e5e3cb8434939b073c1f149cb8abe15fa4e4c3f90b8a161a4ddc0b11375271e1fc8920938b04ac1a749c381aa124a4e0c127069905360a6826c937f09341a549bd8806165a3ccc7bf0da710d43698798937706e40bc49b98fa21c7a4dbc34f0696041c1ca88a7827e0f7c372c8a70e391b863ac875b0dc21b9440e87dd0d42194c2c049938ada171c4c949b3933608e44d949b5861e0d3a4d9c2710b22165422e802d0819232e0f088ca9363049c1a749af85d217f44d5495d8cee0eb44ae869c935b171c13749ab8cee0e5c4d4c69d134f22dc1f0449f893e10324d2c5811347194c34e41bd8cae06f2456c2ff11592676289899c9343035419547ad904e1eb24cfc1ed05f20fba3bbc07107721c3e37f87f70eed037e00280df0d92204c387499d88fa12aa4cdc239081216524ccc5370902131a4cbc12300f126561d183e091a7234c3b64993844e1642412c825104e1d524c8c5df0cd9263e07a84a88f27026c16780788d971b2c3c98434931b19c434e498b86020ca44c4c8bf0d39261e408881c930b06ec0b9498388e212da043c429010e10924c0c0d5064a1974249497f8abe168a4bec67d06b125ee451832292f319dc1cb869f116e0f924bbc81d0f4b20443d2497585ea259a4b9c3ad067125c632b869e92df11cc27c849492db15c42c847958f2a10d2396c307072e0d6a374c6e90e5925ae180832892d314ec3614967844609b236dc6db0f3525961e6834c92c709441e4834892c30a8c15485cf0509257e33384a692bb1acc4adc8f1102d2446139820504e91f8e48887e292b3094403c495791a2124a4aac91b07cd254e2b6858e92a3183c2c8472b90361caa4a7c91b065525362b685949297117422d86a89293095413849478d061aa23abc32b0dbb1b743ab494581c60cc247ec68f06c11b7636e88fc928719c4301869c928322c42d2493f8a0624f633b869e924f0aa4493869c9277200c40f4939849a0c641a74937849609b2494c9290fb924d61e186c092670c9c451858292631f7440187a6925f09441df8350925b1f4441042cd859a24ae0da807892530ca4372875a8e5f1bac3974927903e1d3e401874e924b0bcc03c49238ffa1f6640d87d88e2f11f425346d78dae1c5a490c4710925247e29d84c8923b140c350474d90361d3248ac0eb1229246e443877c923308cc1364917902a1d0a425c22f1095245623f80ba8fb720443ed49138dc21e9424b48f58b3a1ac20dec8f507c105d60de81749223209c3fd490f875a1aca486c339121704fc3b0c761104e1c62484c071086a1bec483c8150f2924161a5834f037e04c2481c51b094d240628c84a691ff22dc1f448ad874622b41f048fd8efa0fa247dc47b099523e640c87fc91ef23c43fd48f58d62237646e88248fcf20443f3476b8dd61daa479c15d06b523c6413882491df1f9c408882a91db0c3c1a648eb8d1219b2474c47f0cd9239e2b685c70b6923960dc80b1025d238e415876590221d92470c82b0f6320443d848df88fa19b246ec8270ef51d7e375875e91b711ec26348d98282235e3ab881b0e3523562f4869c900b197c34f880511a7209c40b48d1917a1d72467c0e508fe129a466c5030d3d232e0f780789193201432f48c788e2140c248470380e21b6c38148c584320c8a14fc3590d3a0a7c1f04897912e1242461c3010d42230619288bf9116207245ec6e90f5122ee180832491730f8c45bc77d1033206c40c48b5846e0cc2459c4850cd922c63eb88af904e1f8a456c33711571dec454c8270ec1229e408877e914b001403886cd102a1bea368c0050d9f1b4436748a38eb6228640187dc913f0c04191489d85fe0c8a44dc2ff06491e16375878491330f0c1e6838a912f1df43d1c81b0f452256039807507a9224e00284350d9e203c3cb4891817a0cc2447c5190d5122363bf82ff0646222e37087588db3001436d86d8911319dc34e488790361d5a3a9c6f910261d4a442c3190699220e0f481dd00f122062d1887f8cb60cda43ec2450c4e168a43dc865109a0e5c43cc2e907c1) (ReplayFast.packedGroup 6 0xc541898b2c966315b42db4b2f8cd6129a596c40900192cae3dc881c965323441924b27838a056a4f0c0cf0a06278449f495785d217f41f288b70d39206e16b82d90d810056068875707d2005440d401781a2005c0a2871b110e1e8c19380231385005e00a801712ad2bd64ee8af514c52c9606d83a310192c8e17f83a306712c861fc855f082627c449087a10f4e22bc3c785a10c7e109258fca810afd2c7644387a313012c6e187834a92af255c193405b831e064c0d3805b0dea1bea58cc1b3025d2c5e26b866b0a3603c425347678fa61d9a58ac035081d2c4e05981349623195c358425994660d2c1a68259132d2c3e23b847911250a46148820c961b0c6418d800c8217043c08588a496170c2418586cc961314ec46d4b078cce12a247fc8ff0d452c164c688f991f21922581c8a1103e1a72580c69d11f2191a57fc69d117e0c8a489c0cf0a06244c49f4afd8afe19642474afb86b602a457cc35906b6173c0b487298e521e6a57bc47309f22bb434f4af58f6a1da2579c9130d352bc618a831300192bbe0af81c7031d0eae1d583a90dbd244e489881c95db20743d2848e95d711d42494ae987360f8c0ce835a954f0c1c0868aa695cf19642d24ae58f2e158c3684aa98f2a0ecc554890895c70eb43584ae183a60fa256fc6230d611e663cc850695bb0f0c1a64adb834a0d6a56cc4ff0bf61a6a56bc1d3151d2b56240866c95a71eb425c4ad183a61b7a567c5710b2d2b3632a867f0d022af43cd4acb83960f8a553c3ab067117de2f58aa70bee1e52564c30f07860d2a563c52b0d650ece1da83b30df52b16400879695871d141424ac1957a1efa55fc795157b124422384928f7f1b4c3df850a9577008c55cc6cd0e752ade5588532956b072c1cd83e29567072c0d6813e956311cc26e8490955f035445d4a978cfa06b454b4aad8342068c35941d78e62075a555c67d075e2aa631486b0954f17ac2c383ff0f292a9630f85b4954720b43e985a0954303545464a9f873a29f254ec52b1537189435745eb8bd615842c04a99820e04fa54bc3b10d6523de47b8648952b246c1914a93873a2732546c8bb073a2a32548c91b07c12a3e36e88ba951b246c1f14a8b874a0e9c36f4a89820e0502543c5d70c6d2a161a5834f037e02b40984a838f5a1c62540c9230c9129fe05a866c94fb19f45394a7b8d5e29e647084b294ef0b3c31b4a758cfa0e741f088dd91ba29ce31286b081cf03e4073800c94e317e44e44a6f8ba229b60028747050529ae13e889294d31f2429949fb89ca1b3a4c5c27911491d860a0876112e523f61fd8496904f16542c8845d0819206e3728144902b06e4058813490270b942f689088e1f0904387833a90231c0c3e7480f862e088c126834f0696048c1e4807900960bdc136480d85fe1fa4192880b910e1d8a404c69309e9201e2b7866c90070c5c1e688fc8f9b0c7c3e6480186060c1436847f588c2117425547f3808e02823f8c6a30d3a13f428286730f2d1fbe33584aa8fd30bfc19c47d185fe0cda3e6c31d00191cd650a86d10e6a1e5c30082208f9719dc4c547798d0e27ea24fc035093d1d063bc87408e531de439446f78ef21bda038c7cd00e100163e680048f871f343e5456b901e15aa39ec80f0e791cde40787368e27203c3894789901e1e223cac8150f291b3640a86cc8f7b20543de46f5902a1bd2373c8130dcd1e1e40987c281571e1c05547518f0e1d423dcc8110f71009640880248f1b20443c6479f90361e7a385c81b0e151bf640d86fc8edf206c3b747058fa21c1237cc7d10df11b563e886d48f6b1f443da47918fa21e42386c8030e190236401808c8dc7200c37147d5900620023e9c8030fd11e3e401878e8f3b209c3ce4707904e1c1a380c8270e01197e405865e8f77203432f47b99012197a3cfc8070cbd17563f985d48f3b1fbc2ea470d8fea1752385c7f10ba915ae3e9856a8e131f542b544e78f76139a383c7b909cd11463ce84508e0b1e7c22840ab8e1a02aa380c70901551bf638580aa811b1c1404646f98e0e0232038c70100e11b9e37c80708dbf1bf403840258dbe0092371c6e300491b563738024800b1b540024a678bae18e24f7c3f313dd164e2e3859293f711f44fd4963862e258a4b9c30712e5287616a8a1c92ff18944bf4a658a761552531c471022212da37fc6ff00e1288e2818a22929b171c4a649078ada164221ac435120e1f12366c6cd00092986023826c94bf1dbc40d88288ee71e1c3b9476d904e1db2166c09b059929762b8820c94b704ac1a646c9800a088436488130e6929662c0865b064d232641388c894af0a2c1064a5581ba1b3e0b480050d9e1c923a4c2830db710d436d874894a701240ac47438a56131a391c8150e461d0c0b4800305052946096834c949f199436149e593ca0c92526c69f117e0caa525c6650695292629d86c6930f049c2664759930e1d62523c04b02a52916298852d12111cc603886f910261cc2521c6310d81288e06d8a228fef036c45d470f820e05521dbc3b70e1e01c237fc7f70dfd261e4c3893c948308c413a452982f614a251fc6710d3d28f609084c8947708cc4a64593846615b42c94a3988e2124251bc34d0696048c4ac4a3584a20d2a510c671144113ae30f86b089d313ac27484c694670f041df8078924b0be44924a318d8a)) (q (ReplayFast.packedGroup 6 0xcaa63ac257069531ce41486b091af235c09f4c71903a196c3ed858098df287c3594c6d81aa20d250cc24f143131ae43885f510e926f611586111379319e3048c6698d30bfc4ee4c678c2210f2632c5f50b0d318e06681cf0ead31861d6833692e3221c40c89710649317e06b880098bb03542484c5b842e20025edc88b17b52bf63018afc98b319dc4b588bf0d4128f62418a3c82371bfc38a811a9043140c4104731982e0d2c10682d307ad075639881d498af0e541cb86c30d1e219250cc31d0aea088c50c4aa584822a92404c6910bb60d820b8c171101124064e885130d51187623d8900852315dc14846178c2e10e430e4b7185da2dc2383c4770e0d30ae3338c2a96b300245ac4b3580162cd2590c5c31641275e2df89d6836f0f4c0db4af78cea2bda619c2f71865272e2e089ca85230c741484c5593ba1dac3dd47e38fc6169a5bec55f08e2104c1fc85a505972df4249425b84ea0b2c12d4c5381e6314611a8330989f0bfc3aa8324975f2ebc09a4c4d872e2032625c8bf0d453126039804b026a0562623c45308d93116435847b10dd310e2e184131691310604580890c992d263d688af169212e261fc873187b09545984c3b90621dcc4be4a6185f2298207dc0fb001930e63b6897c986f03545d44c3587760c5c1a54c3384622982618cbf704de088c0064b318b8e2cc2617ca3314a201e2616c31704a20f241a54c2b894a129c01a80ad001930a610c85f917a9309e17c804704e9309615685d70c35308e004802916d600d413a8595059615b412d4bd7841e2f5a4adc95b14f930862ba824f0b691d4e0058752983f06ec1eb4c1d890604ac2674c1b8b82157c4ed4c1987ea0ff44494c17869e06fc1a54c15806a103257ec3f915f9304e25c8c118f6a197a2eac62104fa1752607c4710a06033c4f14c0d8f6a1f7a605c5f9043224a45ea4afd8d4220743d287db15f9302610c8328980f19dc5814c058a2213d2601c47f17e619ac1984bf3844a08d40064515933610245f9856f0a4a145421e4405880a00e2600c4a9094e116c2074bff979a200a5fec26f012e0bea5fdc25107a20d2a5fcc5f516062f5a5fbc26f005609ca3a9c3190ea52fd617b8047148126fe18c89be97e7266c07d866709552fc623f80ad09552b9e57384b897df19dc4f14bed84aa0d3a5f5c5fd13192f360588bcc97d30e9431686b097cf08e413a4be58c4a16fc2fa8b049247248c2c04be38e5e016a5f0c0cf0a061ea2433c81d0fb61612423c86705d2211a5cbc5f5172e2f5a5efc3ad14f92f7625380eb00192f6e40e894297b311c406785030c06278a5ebc5f517ab157c2df858097a71e8c51c4bd1860e0eb419f4a118bea1894508855f0b7e168a0b4c6ff0e4e24240b4867f06b501a6076806903352f3e1b7837b10ca0e744344bcd837204c25e5c0d1007e0512480c4d112012f2629c868d0d8516be2d784188e0f23c43d686710a5a1c1c25e8a17034e045a04bc26f012e09c24c8c9910c71271618d89c4978f08e4113800c978b19c42fa85c511ee188c314869d16c6205c233846911e229143594bc38c0e2f06306843c95ab0b4c16b820c88c71a3456a445f88c6117a5dfc485015e13d25dec9e90d352eee33985f10d392b9624986590afd15862b08ae497730be41798a3300f2048c1a84bb7824e134c47d49f393e6250a5c0c4fd17012ed610c86030646195c34e4bb383a22d425d8c12302b12ebe0ad81b302ad2eb629d84c6975709541a54ba987f2124a5d3c215043a200436680c506492e9610a86d0974703143664ba1848209c25cfc75f149d2e761088a4e973719cc2f9869c809b09bc139802b00992e662fa898c972f1f744c648d982220bfc06a88d914012e5640b898c97270bfc338811113ba20343b18765019a2064415898d0d3e285c35884dd089617343cc4b9180ea0132409c2ed0bf6204a5bdc32516f61a7a5c7c3fb09251d9e0888413171e12e432e865906761d9c2d24b8f8f6e1ecc3b587d30676196c2d24b8d86762e2e32e84b897131ac4471833c970f04442098a26970b03f448148f791ee1ac258fc5f5163d030e06180d30d992e0e27c8908970319d434f4b7f8bf61a8a5b0c62516c12df63e987a693b303340e789d906552dee05e84f7094d2de6195832301a220025bbc51b0aa9293e37d86df0d9a20040608324836f06cc0db8a4e941b03545068823103a1d7c3d289e4941b03544b8869f140219545064b75874a0e9c4844b7380822d725b7c5ed16dd2dc6172881312122dbe339869c96db18a4311890896d700a4019827096d300b401b827096cf23c45394b6585b60f5a34ac437087215d434a866c96c717d42e289de96c329cc47785a696bf17d44eb8a11942226325aec5c3082610aa4bfc5bf12fd275e31289d696b726341d188b8949f293c1a64b598ae216542c8860d0819242e48587e896af02b40974b5594e6194c2d04b538826169a373c6e70de601625a8c2ed07d12d2e33c8b4a969f11c42594b4d88f612925a5c67b12112d2632c85a0968f15cc3364b45857e1dda5a1c0cd0e3f1c7c09f48ab91561fa25a0c3d10c6d2cfe238849109661e8c3d74b3d8f6a1d7259dc0d510192ce62bf8931091d2cde4648754950712dc541813e966b0c4c3a94b3384de09c404b804c8fd71ed43f548a587422292596c33113ee) (q (ReplayFast.packedGroup 6 0x1f0e29987c30e7d2046408853295832b044f440bb861e0cc411a822517e6296c0958483138a02ec16b8c1e9b030e144264d7f8bf62db26bec5031aa535ee23a88c89247221c4b8832509f22b123abc67101aa26843ab888b03a6207451f8ad916de2e0a323c9230c8d274e557839d1116274a62dca0118b626826acc3ff092d29663ec8a589a6309544734c73860a3562625c8c50c06312a594c0c916522baa47ac6690661238e33882ff14460e8c63988f50eaa1dec40b889d1136238c4c68a3f003e032427c84ff0e6a27b40fc87bb0ed6320a47ac2ff074622a447888c911ea320a471c3a307c634c40cf8aad11c62c8a6bcc3e107c6330c0448d7783922e9a5aac625115e23c45aa4d738cfa2a7c53a883105da0b943c2875f0ee60f8c1928ae91ae535d632a8abd1695251618a894499df15bc6774d7381b607525edcbdb11892cb611b8b2c9ae3300c2534d6f882635b62e388729a9703dc6a5847f1a4f0cc411b8d26974f1bec36f8ba718bd35ae0838bd0964f2c9c1f24d69808610b26b3c5c50afd35960fc82489ab303246ac4d6395e20cc2575c0c915d535864008211064523ae2ba831d11d5287e45488f10672287c50b4d498c4a35226afcb6d16961ac26aec47108ea04626adc2ff1152232464182451695049609284cc91670c7c45948e191c21ad26acc475141d31e663c83e29aaf08b411e800c9aab036c44d4d53917228fa6a8c08b03a932de3d38653196d353e30f82410b7135366008037095134b633b8d2c9a8b0c3c6a68d451a95353602480f70662089411b8c8d1801352e07b833118a608940064d49915e23c42d186531535351e12689bf0ae21cc41af820c9a8b038c08f815683cb03c40ab815503ca0124586892a9293171c5e38948950318945404d43844e09b250dca1b081a163a6a0c0f5001934b61808d2c999b15bc2f34c898f5a3224666484186e6210269fc277041934f627884869a77049c0ab8155012a24aa69cc91b195934de23c80a5097134d6111826d05e20bdc03c42cb88e20fe416589d69a6709441364d3187c60f8404482e103a9342e366873b048d33364788ccc912308dc4488496999b1eb445784b30caa19643598ccd0b49076e02480ed03b5079602581e502a5076e0a981db1a1525664ac83509a5f09340064c738aca18ac3cf8c729a5b2cdc44f49e5910e1e8c4f24d2b85ce0fa2628c57518a200324dac255136a047c1878bf30661037e05280de9a5307240e886de98bf317c19142579956095c0064afb81c603cc006491b9236227a56dcadb15f5349e19882351801349612a830f0aea08943984b478d0a2d1a691c0eb01fe0032214c2150d99021e2148087008526ce334825513662c32690c46508490b3612a82cd161a0d3a4c7c409131d347e12a8bb894871a2c5214d1d84aa2ee41394d1b8092300268cc04902b531d65868c75001908ee204823b0b2d345e01d80bd02a534560f681df00f1344e2548d11805a30024a8c23312a1343e1cb88649a1b05540ad8125009601e2661c39f1985342e0f280789a1307940a98d0781da0384006486787e2219c34e4d05869e0d4467d8b0c9a0718d4679496798660bdc4b3800c9a03145c21e4cff80f228bc5284cfd945e28da02fc23900be00e25b5c80719b10116022815a91f323e434e42cd809209541a8834f19da2dac16681529367171c4d94cfb8092294c0ab82cd006609b252dcb0d14b6003267cc25506960c6c65a4cf78d1610f267ac6830d7d33ce20b85ba81f703a407d4cf18c6215cc2dd4cef8c0e165a676c25517ee2c32675c5e90bfa1644674c2331099339e345880699cb171c2b6899b161a19b2671c447084933861e6831706a5337e241866c99bb134466c8b4c95132a242674cd58a3a3352657c51908f613443368caf1699336e2818a0e99b3100c21e4cd789ee24f266ac60d128d184620186110b31259618b896499a7269419141958a7611ec26885190c3a132401a8555015a06540804cd18a3a143c21e4ccf8d1e0c5c3364ccd84820e541a84ccb816e13d224dc6670936165a664c6670bd21642663c5e5041933165b7890891ab207446a4cc385ca0f82660cc33001932fe5e389ac997b18043cc4cbb8ada100c33686910d2610f265ac5c7196932e64688c36806b129401a84a6962b1294253894b162932de450857e996b15b45e389b3166532ce04c809f04e52886510832299631a14343843c995f129c54ac0351619149e54a83e88a4721ac41e852710e9144e2898523087932b61ce83e299570c5c1a74b498b86104c0888b4899531cf45454ca7862e270239cc0cd113504be09784ce8db3030406886d8843f044459d4005800a1ce410f4c9999321a7a652c3111169328e3128b0499430ba42fe8b04993f05241364c9d8b7616f42ae89cf0b01326e20984b299330d6c1f08c9789c2204a64ac1f90675324e2fd8c918a0a1a8a647c5fd0d39317e62f832a991b11fc0064c8b87f217d44bbc48f12ee1a6a644c1070975321e08f834e990b090c3664c61860e31824a0c55f082625044e54c8385fe0e8c19b49eb839e27aa640c22704461862540c2e9150125ee17f8c29043225ea540c5f9185216fc5404c7f982e30b403c4c7d87c222dc4a14c7b835604fa63cc91b113531de3d187d915c926963ad888b114220744d24a919522) (ReplayFast.packedGroup 6 0xffe52f8ae8830306a44fd417f906a2e0c0bf877b0efa23c44438865153e26d43fb885682ff00845c1818907c20ba41f181c901122194426867d070a215c18080db1ae60c9443987550eba09543b688f106b61ac40c0816302fe187c320864516da239c38283ff10e1369e3598b7587c60f840448b749a8f089c6a34c7f862e31fa2eac5ef0ba92e4e10f8b92854317041504d478632351a398c3190e612d7e2e18b5e859b171c16649418b8225022eac67f0ba9308e11c8c2296530c14594405f808e017a51dc5c71475291e0f68a46937b15c44de49518ada25425c1c02103122e0a698c04b04d921061b788409957203c18b8255195631fc08f8cc097070dbc1b98857109a036c0dec87905d21dec3be88f1110e0cac19282190cae06f44388a731a612d46064830506492aee096807883130e74010883510ca0624511c375107906261ca839d10ca0e8c42f8317175621cc3128ca710de00845e78857074a036c0c4877b0efa22bc44387a318a22aea0c4c39d10ca0e8c42f8bcf10ae0e5418b8bab10e6329c4378bb30311238e0e883e883132a2c06d8471074e0e941ce88e307ba062432b8b4b0a02283a0c4c0db08e221940c487ab0ebe317c1928801042e122a0c4c0db157a124424984fb031224242b28a230eaa1d6c464874f1002122c2f782170551288e62f8d9d0649238e1ce886507d21d5e174848a89631d7c3978c5f064a063400d880089170dcc4264281839e033c09f4021804221d20d1c6b516aa195c33d8339096214ca010c021091603540d18b8310bd068e3ab802109160a04439867104aa068c4c68c6b11ce187c3588d9b1051068e3388817104623c43c28a170d620f8c0d186291301122e3ab80210ce2369c42f82ff144625bc4c68a3f18d6122c5a888728917238c24588249b4f1d5c4d3884d004236944c68c6b046636a44328d7310e609542e389b3182e26b404b82f100f136963388817104625bc4788a0b14e61ac44388d3190e6187c69849078b8e241a3abc3a7074a00846d288350eae21cc4c0898d18d62d462e3856d19d52606411881d0f0a1d7c3d28a0113422d44011898096a30c0c5a84da5873a21941d1885f062e0e941ca8ca7175621bc4398ab3109a36946d485c31b4d36a633888cd1711369e312881710462074457875f0f4a2aea6d2c0db17112aee23883250656196c18183050b46091c55d8492956718942e18ca095632acc5588908830b074c17683e6804300840c28d7d134e368e42b884d1aa70e0c41e418580420e74338885710ca0614576c36d107906160e788cd10461e141f482e9183d0086010818515d9269e17489a717d52bb64b78aed1a772fac4264aed907a0e0c42b41858ce2140c4668d53102e208c0e881c9115223c43c28a730d620f8431482e910ae20d442686df0e261cf44da885f06d621944b98c61060e35741248201100900861d283a3073a215c41a886510be34ec437847106d60db4426883d05d22fac2fe8503104623fc3a88d290a0619c457687a90042031c0c286d1124e07ec1534ac18caa2b0234dc4ff0c021a6a6d0c3e30d62072c0e98b6c904b0e8c3388a73104a226a468c89b11a2271a453c1cf019e229a140c671050229cc6bbc825155d32a61d18a0b12dd2e0e44d888b0efe20745c1428181aa19c43128a73106220a43c2881912e20f8414083e297cb1e5439d8248954b072c5524b519002293c5688b5094171e143af83e107c60bb41728d7692ff18942fa8671131a2e5c5f2881705da0b9445788f112fe1ac40fc83a31951275e39e824691df29cc47789d68b53282c2d44d9f8dbe22a439e89dd067a0c24124492d839e033c49688cc96eb068c0ea4ad183962b4256cc359149b07fc124496f8ce2205c41188f10f0a1ac450b83e107c618a40d182ed03a90a0656c84f905ca072c14047578c4a19c41ce83a5074e1d5c1768a8b12de2dd4140c81305da1bec48b82e916e21e5440b88230aca1e743af8281060628024b7c0d509f225bc52647578eae2dd627f8a0c8eaf03543ab81d312470fa43be801512451d5e1d383a50eae18943388a8b12de2dd42f685c3160925be06a84f90d3e208c40e875f0f4a28044b78d9d804620025c1c67115b20e8c4ca8cc307c61a7c5b782ed03962e0a6cdca0d09fe03546cccb1d07f6248a496c92d027d365e0e980411411248e40c8b6f124535f60e78d7c916f22dc4664d7386020e746b94ca99952091a6cac02904d9364e4df8a5a960717145814d918bea0fe434e881d0f4a1f6c5724d8f8662363c13642a187f2157c3b787d905420d626c7c04915e12da633e88f70ef61e043b688f10faa0d6c359865102c606a4234846716d92bb63388aec84b7096c5b442a193960a842c14d8d8096056a628c5c310e52d962ba8c53001926d669d8417187e0f6c3558d3b061e21cc438825507f20d2c1a78c17023e2d9443a89b506de349457d4b6590de11c435583db0ce22bb46c6883d18a20db45b28cf29b1b02f4077882110792bb62818aed11992c0e1fc85f5160631926c5c50107fe123a69dc30f09aa049c69d893915f5362627c869e96fb17045be47eb8826289c3f585a69b0f28dc02581ef02b52a960e986fa92db22a44788c61154a1ac2116c22d12d9361618388649b07039c41e4b8986e220f215dc2b705762e2260fc36b1099)))) (q (q (ReplayFast.packedGroup 6 0x100442b851909ae233c1ca839d10ca0c5c5d5819110e603d4540800d101e2132044c4090e0d02062008857056e1aac1ed88350102074441e81e510be2274443808883cb146c26b80f112be2c5c0f381e51b0e056c08f83470092012c0068c7f0e62088c1c641d1810221d4338840110ae1a7c42f82ff113a28843aa888b09fa141445488f10efe20743e88b23142e1ac41f1898d058a06b42e681d08d3f0adc392808110ea19c42008857106a135c3888417187a21cc4da869f09ee233c45389b710ca227c4468754936f135c1e583c9119601e4025815902b60d1c05e80f51522003416f8d42914f135c46788a7017a03d4548800d05be09341138c9f110926d640b882311e21e143af8be907c6317c69448a7965e0642446c67116cd1c9604088750ce2100442b88710e4a217c17f889d14421d5444584fd0a0a22a4478877f103a1f445918a170d620f8c5dd82c5035a07460e889088e4b020443a840110ae31ac6d2898c8e232edc093841904aa3412383c0f50959020641a82b709ae0e541ce83a310ca217c18b8081107a03c46c34081872a0e7443288350746217c653886f062e2eac43984130802215c43a82b709ae020427b88cf032202f407a832b001a222c407881d1a75064626b8d8681030e941d383a3073a28fc510881710460c0c18287850ebe1cbc1958c5f01ae1c945458d290d9a0fa438880810e0e05ac0c848818c4a170c2d04845997610622fbc03700190ade0bf886a81131df43b18829132a0f8c3e88089056e17da420c6ad0b411d263128ca10ce20e741808a9f16aa2d8441888170ee626345b78a3f06b60d642fd84e103fe0af43a4481188fa336425680f5001a26f421e47c38cc61a44349875799b2129239dc6250ce222bc3f387fb105619243278a9b0bda17ec2348a448e47223443c46f193ae1e5a322c671142e1ac45e285310a5a18a432282ed1abe1b7c1fa86f118ca08746b4404581ea0112389c17f10a51c1617f86710eaa205c44e8b7b131a083c664440182fe20d443580f709ae100443a85191ae1100641a817f10d6100442f84d7074603dc59684d701ee300c25384f70ce221c468d815b0d3e071446588230f0a0f9416f867112fe255c439884d04a608bc6c7440182fe20d443584d71a8906962258af883130c3c5f64025860e25f413d82790ef61dfc45482490e761cfc366807101b2014c10d8401007a00920bfc1890e0a06940bf8865155e2a8433e89d306021d540e781cb0eda23c44be835b15561ac435984e5154a188c39141898312215a382c1a5073a219236bc25506a519ee44d885e834b19ec4da411b834a02a408d467b82fe033c0c4802110ae19ec3bd877d11e2221c3d183251136195c32e885f0dae06f4539884d10e6254461b88708daf062442b817f0cf61df4443872b00420d5424583a716a2033c0e78c5b0e4a2a2c028818d032613ec0b5467b82fe073c1f4875700410f9e27b8a388313008432183e70b361b5c257818910be0e8c0bf867b10ca0c1c33e89cd0ef622a43b688f1154e0d6c55586b302c61f0c124467b86de00821f3c0210c86062436b84af10be05fc06781cf10e618941d183e705da0b9433d8831105a1bac3b587d30502051408681090df621cc628803f190a220233dc625074605fc53986b50cae19ec486810d10210f9e0bf80cf039e18941d188a707ce04343bd877d11e21e8c53986b50caa19e433d8ab7157a10d236bc18910be008443786d70b36190c0bf811108e20e8c0e780cf114e0a0454182ed05ca1c642988d9e8daf21bc010818910be05fc08883a310e618940d187190502190e1c3883c834722a44788b1113b906260108387107a05fc0108189070a2134174830f039e033c1f3877b11e2068c4db8872834729f40c04189873a06061b78864817302e469e417f804206240d1864302fe1dec3be876d11e2221c41e83870302215a0bfc643034605fc0c483ff004117de2fb81d487ff20f443c838907c20f8c422884305da0b94183867d03aa0ffc52f4643834626d22fbc19f155a174632b833882330c1c33e89731556092454b873f0dae0d6c05481188a5f22a43b688f11a521cf454f8249860e19f456c8c60834714bc0bf818910be2194183867d03461dec3be88a90eda23c43958c6112e60d641ad8aab153e1ac40ff80a90ba2058c124873b0e7a245c36687951a520a0c029850101b2064a0d1c52f02fe217c0c4802110f60f841f1829b03460e1442b452f8a5e1df4443817f10be3554010836f10ad10c621885ff00aa0a14153452f83121c1443c83e107c6068e0e482e505da036c0bf81890042217c42682ff164a226c69486fb0e061d543ae875b0ebe1c4c39e87cf115223c445e88a11aba320c0d186431aea1ac20d1c8f1034621cc124895103f2080443885f70cf61eea184c52f035a0ce419e865706121ac4539862317c91c160c4802107c20ba442041a3915218940d18a7282ff06240bf89fb0e0a1dec3be876d11e2221c5b6818196a2219433e83011176227c359835906b603740fd818096db008441e838710ad25462e389508e0b06245b689fb02fe0f8417682e50e09297e52f88448e0b0f8c382886496eb09543308665136233ca5b6c17f03120f841748da294bf19f46d349fb82fe26d651180208fef363403c470583aa2dd433e83010d66) (q (ReplayFast.packedGroup 6 0x215c18b887501020e5431d884d0c8e21cc36b810717120f24040464790ea25fc43846458102084c42b887510de19141b0c2c5043a08541b043cb87960a8a322c081062e0e5431d884d12fe21cc36b810717120f260e780cd027e1c6c44383c9065518ee1d283a71286086441184010f0a1d7c1f48b7915a1084e43a8671010218ec10984af02fe21ac62284d1170a0dac41e884d039e255a109c317066621d43388081026e21bc20b836b109a180c4a18817103a22bc47887db142e1ac4296861f042621cc12a8a85193a16e2109c55f0b822fa460d8bd50c5615fc10983f50de118ee18b8875072a18ec4378d93069a041c322886b188a134407f8d268c8b19c4040892d15d918ee18b8395175621cc2e0855f08260dac4268943102e22bc4208c888bff21342cfc1cf1aa514be3e1852e834b14c40d245438aca1682258c3a5074e2a2c2588823131a2e6c5c08605121114c60e780cd15190696180839d0ce21dec3be876d11e2221c40c835b142e22ec4c6893d0352139406081a48a5f11ec4cc880719b90a2608888a90f5a0a2227ec0cd101912f60e780cd18f110c61d383a5149d10064a182e710461b7c3af8b788793085410e821907910ffe1d18b928797085410e8219039e03341f1877d0793221c40c8325131a2eec5c083050e690d8633885f5067a263440b882311e21d7c35886b30c5214c4527435f874a042c54588010e3d0cf6176846916c50b162fa85c5131a31c466942a3839e03344a783e2851b23c4454867d18de25ca144cb8b13b9095e01a8bdc81d3146c481803501d20032123c47b0a36240c5a6803501d200342078b0d06e21a520f2c4dd08ee12ca0d1cb7910022cda0c8c60313e5052608888a90346353c19e41198a1a3402072c0e51a81020641a840110ae0adc26b814903ca14640e885710322219412b839d0cfa0c0442f808112a221cc1c48a9f107a20c43c2875f0ee60f8c1ad817d1135020620082b710ae05240f2883509ae14640e885710322095c42f8865073a07dc040884d10f6085c174877b14ea22a43b688f1023225cc55582468323052441a82b70802215c35584d703ca14640e885710102083c1b9831d109a085c17482890322217c4568241052208341478639051a21cc2e38c20851b26543bd88a916461e043ea88f10c4a170c5aa8a730d6a193c2cf8655035a119c2348d5a832314641b9884d09ae074418e857103ee1c44126886f082e083461e828f10e6232c31285c308262d543fd864f0c920d7c23284670bde06444424289829220d415b84d703ca14640e88395074626fc42f41e5856e0524040820f10ea0794432839d051a13dc2868517147e10f440b856f11e22a7c144428d83ca21941ce840110ae21d415b8149106a135c0e8857104ae217c14688730b8e1c1467588f1131a2d6c555852f12dd0a36200885710ea079441a82b709ae05240e8857104ae217c4328489104a170c05e8749094e104c62242578102083c35583db049a1cc20f2c8750ce20adc0a48081041e079412b84f70a1a145c51f843d102e15bc4788a73051321cc2e3859118ce092212bc14903ca21d4338840110ae02041078835056e135c0e88571063a095c42f89a7109a28641448873041a29cc12088310ed61f4212bc835056e135c0a481d103ca21d44078249934e21320f2c8750d5602041078835056e135c1ca83a310be0c5c5d588731566213440781d10a1a145c633843d093615bc348828d131e179c1b0800d0c7602c44b141d18112233c00641498102083c41a840110ae0f6c15b84d710e2086410e8215109a052428c88cf071220f41b98865073a074442f8a0b10622a7c55581e511521db44b98119048f09240898ab883cb1d543bd8d7883a3219433e86ab0e2221bc20b88ef10e60954682812304ae00240248c33185609b403c82cf19e505262008857010221c410c884d0b8a20d415b84d710ea31ac4bf898d10e6205c40e88f10f1a1f6c0a4885f0e2232ac4378865073a19120a4cca91045020620088570292217c1d1808103a2219444f8d390eaa222c478877f155614bc1ff41d18102100442b814910be0e8c44e888b0efe21e42454149906a0adc20088570102146426b88cf0e2221bc20b81d1011230f4586800d10e6093411385710826083413b85c302920794432830118762a7a0f2c081106a074415b851909ae233c044800d044e1c444378417187a21cc20985c3161a09342b8820d02922d543fd874b0c4a09dc0fb880f051e213446582e9054a0a8c1ba864f0bfe17bc1af883d08ca221402981918aa6041c587852b11c212f20a4c625049a07dc41a8333056e146426b8395073a0e9c1d28191110a219407881230292051c407828f107a09b4426807905be027c03d855315161bec295873d122e091c2d38d490fce1d2c415843116961aba0e8c08103a221c441a82b70d560f6c26b8711082e21bc28c88cf03ca219433e88ef10e60954682812304ae002402480f5006a30ac0ad866b0b76232c16d8baa84af003463a857507ae0b6c2dd41e5906a0adc26b831703ca06441e583c911961fda0f2c31710e2171404081d10802215c41a82b70d56135c38884170a32233c07a800d049a203c42685f905d22a04439857511d6095c2dd8c1708fa051c30f854311ee154c32984650c8d07464388835056e) (ReplayFast.packedGroup 6 0x5415b847b004a04dc28c84d10c3a00d4080831f0425007601288570102000c1ba883d06e6213400e887080af2394264402580060e1c41e836f10ca2f3c00a84af010200944e6877b02fe21ac622851909a2095c02e8571195e015a012c003070e20f41c2884d06de21945e78015004a146423d84d104ae000c1c3883d06de21945e78081139a1dec47880150d560f6c53e88731a4a015e146885e804b02044e6877f0e3a1df43d1877b11e21db443881cf0cfa0054257886b07f2033c14081450926010432e847506b20d6c1508a97004a09e408d401582ce215c00a8865000621bc0408057109a0e2441e80cd039e0c0433e839d054627343bd877f0eda23c438e83590d622f2c0a2813f058207ec020810a80af0054432839d00ae105c437808110f20ba453a877b10e6052461e885e82cf02040018387107a073c00a88650cfa0e7402b841710de0f8c3bd88f10292217c61e8166802b068c001837306ea20f400a8857010203340e7884d00ae105c43783e30ef605240de885e82cf29cc43940158346215c040800306ea20f41b9884d10de03340e782e918c60fa400a82110f060d7c020846900a21be202bc871045a215c040886f00061a5c1238865073a19f418082bb00ae1dec3be876d11e2221c1ac8aab0d6222ec44f86230182034410a8a6c80af0aec29882e7060219f41ce8185156a0f8417286fb0e061bd43de8309043a0854527810b0d9a015c3aa875d1116030423c870102ce1eb447889b90282232425c8da10a1215ec2be841f08a10c262e2867d073a227c3aa875b11e2228435886b30bd61904296879b07ea161a15dc39d05750b9e2388cb9155d0b161ce8081000614c441e8389109a0aee10c891b10f1091e438822d10ae000c040837306ea213400e883c845b068c432839d0cfa21c443788ef10e617140018081026e0e141c3884d107a0ba42fc81cf13d60f945b4885f0efa0bf432d82550fb2160454289ce83470dbc00140bb91e22b1c264405d8cc61a14343875680430c7c006401d85d208646314003810221d4001885f074602ec257801d10ae12f40bf883d10d6311417f84d11206287c05e8c4e803b000c42f83a310ea19c404080bb048e008443584af188a068c3bd88f10d62285c3bf878d0e3a1df440c88a90f06263451f85cd0896137436587970f2a18a41848a730c8235fc31e863f0de61e2455280410df210541168427003a0172123c00310be0e8c4d38874834702041f181cf107a13445c240bb8006217c1d1808110ea02ec437841707fe215c123884d02921dec2cf83e282930a246b78289029203a62098872800702ec00181a3095e0aec42b8361109a08cc0bf886b188a0b9c41e82c510ca0c0426880e91206093418c8571017a0834192827718721d52162c0bb02fe21ac16281a286c321d400189a685cf0aec42b80810176068c2988865058b0c5c10942bb90ea02ec00180810d560f6c11b830f0662351c073883d1afa348c43541a390de02ec20b8c3d10e6104c040800310ea19c40d183e307c2072c5398829105e20643da898d147e112c0f28b70834719c446e400381760e744328317000605fc109886a800702ec20b8c3d10e60204437839d10ca0c5c43a802110d60b1442b8003109a2e242098395039e03340d18145140a1c6432d865d0f5a22bc25984b90d5a041c2d441a3819a073c209803f00820d7c1818567064a1d5445788808007104c1d2800306c20aec3af81a303a62b445bc8217042210c20d1c6eb00062f2c0d142bb8f6e208c51f81e50575068e1d287850dd60fa40a182e71516068c08543618006104c1d2803f00822a2c0d1810b08621b443aa847915a5068e40086710422159c19181a3111611dc40e82ba8007073c0668003028a28144ec871d0606085c3bf8d2b06bd000e06681cf074a0e9c1ce8671007e010454586ff06be12c439380030422159c0b5847703450b1605d8417187a21cc040886f073a219418b8395046e0db4198883d017a03fc07581cf001a2214083813f0e321894621422d8102073c23d80bb10ea263451f85e909ee13445a68257094e0fc411680bd0b7a04ec08388fb0992104429584270c7e1ad215dc98d147e2e6c2258798849318142f9879a842711ec10981190d22201a109c4d108f62d34422852e834b13e423987a8817721c443a8081042621941ce817f10d6069442b80bb10be0c1c12489dd10de3114268828d057509261ce86710ec622a43b2876f10321dec415835b1776263451f8a93142e139465e40bb810221d4438821310ca069442b817f10d604dc35583db017609220d2c39d034a32b455a83e103a617d416282e5131a087410a8b9f1045092643a821310ca0e74438808110de09241b088568493084c432817f10d621d41ce8081026e0f2412440bb861e11ec26880bb170a03fc075838f1b2600341268c1707ae2e4469a43c9861e08bc19880ff01d61d4c00642bb970a1dec549883c842721d443886710102084c42f83a30792215c1ff82ff10de05fc4358c4509a2287c3aa877b113a226c1f183e1043a085409c81cb03a60aec52743c98102217c43a82470bfe31ac5ad42478746269a109c87110ea0204355821310ae19141e483cb107a25fc439802110d613442008247109910064a1821918fa208c17084010f0a2b2a1e4c8710426))) (q (ReplayFast.packedGroup 6 0xe540bf89d108e21b0c2958387107a073c06788ed020e2a0a1e5c7ff0c950f2642f83970301082e005820b0cda13b424343a790de0e540bf82a113a225a2162c47309210a86008887482eb0e544b4401182fe004443b41718396074c5a24059866621943bb8ce100f6206c03c401180220164347886507320e6c0ba405b8bc2200c5e6896480b3004406a817108e206ac506850309fe13e402d833302fe20f41e582c505720e641eb886506e221342fe805916de0a82184c3170dad06ae0d781aa858b05fc3bb82c511162aba05cc5e10bba200c05c8cce82e30e54184817110dd0c364b8877c858b1dfc40e830c82e314ec00880d51b3628341e5877d0e361ff427b8503107a10041ff83a70c6210f4240817110ca19dc1cc898105890e9e5068503107a366c3fe861f10e610642e183a705720e64324886506e217f442643a781aa366c38d8401141a13fc27c83cb00b60ccc0bf83a70eee0f2448443ff802203542008a0d0a0620f427c84f70c3e14ec02d8697086e10e41ff863504aa220c20a82b9073221946708abb08d6154c2608c3d18d621c42e28648882b0e944c08b6e87ff10e406a8401141a13e402d833302fe18dc4398419056a0e9c1ff4401834231ea1ffc439086e0e943bb83c98ce615940de43a7941a13fc27c80d508de19742678a01020e222c09f881d03963312008c01110ad016e008805b07320e6c1cb885102eb2abc445881d01aa24f412584ff16de2dc456b890880b7219434783a70cea195432b8011072a05d442880d5140225a4361875d0eb6222c42d852b117a1f5440e89211472095c0d5869907922dc402d41758cea19cc0088395073e0e840ba8a031116207412b83c98cea19cc1e5890882eb25a442a86c3022214ac4c181750f6e095c5b887850f2a0f221d3c8650d1e00441ca817f074e214406a89690d861b0442d852b0c3e11c45f08a0d034a20e427f83cb03561ddc15f83ff0f2e100434e85fd06e2210a200c0d5104620743af87a51402091c49043ff96de17b440b88230f3a1d7c32d8a0087af283427f80d5124506ae0d081ab15050f2e50684ff01aa074c1768922874f00441ca839f07420e9a162cb6f01aa28340d284ff05890e9e34789690d8614ac0ba8b6f04ae092c34e83a714c61edc3c2879510260f2655283e8874f215448488131406074c36e43a5887a10fc48443a381aa280c1afc11111ad05d6411875f102e1eb45318a0310a900460bf801110ed03e6633884c80230e541af81750cca26fc00888650cde03e45d5887310de11c41d189e11b060cc21d1c20f046e0d865fc887081f30e541af81750cca0d345fd89bf002221941cc868b0d1a1a5c1ed8abb0256364c21e807b17e6003c21f8331017a03e46c1838f039e24fc281829b17c6208a1afc01110ca0e5c42f430d96de095c162c90916e22b820bac175040305fc43b4175802221941cb839502e9064e11a89f882eb219433b885f02ea20f40e780cf127e140c411881d0e5e1e940c98a39009e21bc1878201061208bc5d58bfb19fe18dc17b82b78bae1784159417590be21941c1830f0cee2134100886f0bfa0ba434e8817103e1eb43ea834d020e260c29586c70c3e05d2100c84d095e0c2430f85fd05d21a7440f87d502eb19241878bab18a105262778174802b13fc15b40118022073c00a801107ba074c0e581cf06aa05fc10085fd029211c43bb805904962e6c12b82a1857e0b1c3cd86d30dee1f2415085350e961d343d687fd0966193420e864880b30afc16384710bfa205c411881d103e1eb43a887a50faa0a9c152864d0c92006c22280590de61e1c02d8af71242107429a8139096905261ca814885430a9c152801b00b1080600881d303960e541cf82a10402092c5cd8257121108061cf81d3039605fc40b87ad14c61bfc3e48535085e10cc0888471073e074c40b8823103a22a43d686eb0f4a298c1af8ab1154a19d427c80d301862c2c1008804854305fc0e7814982921a3c1b6883e80b70b1c32684230c9100460088503019e0a8402d401180220e540bf82a107d21dec3be87ad1032092c5cd82c50bfa1a74337830d06be0db441f883911da041c361852b13050d7e0bf83a114c60c7e21a8534861b05fc1ca814886132924437414986aa0db40a48969107d0b1627f860511fd0aee4b4886e856f1814351420184020cea150c2e900230e5400a82a10efa004415c83e88543140c067817f0f4628e4150401180220052150c819119a19bc1b5884f12d22122008c503019e004402dc3e90efa1e8c40c89e91199004628180cf0542208c40e86eb0e5e1e940a28193092e0214008844900b50a8628180cf119a1a8c4f487ab0dd61cbc0a28193010a0044227805a84af13fc5bf424b8cea3622123cd9d134108b6186827b12f9084e125820c837b0c0459b88ba8347059c06e8185842e0caa0b3cd610da10526431836d1075040619b8339048a090c4f340bb84321c8a040c27d0c561c3201ac2e91b010096333857504ad00760b5818c802b0db41b5883680070074432867d073a005415b847b0006020401281370a32134430e8035029221341c4883d02022a4c05680bb0ef505260018149056e146400a84d100ba0074432839d08f60ba443c8a750ef621cc1468ce510bd05260128857003a21941628870803b0074040800306ea) (q (ReplayFast.packedGroup 6 0x8040e981cb0b360aec2cd801110d60804355804f05cd0aee35582bb05cf106443784d116110aee38187cf0b7a171c43987670826090c15d875511161eb440e84bb0d46137429a42bb913a085c527416d915621e2027c413038a0044435851b06da215c17f81d3039604dc1cf83dd154a1c0c48b87cf009e0cec3b487b5097212ec2718534809f14541b6885706aa09041218b33041e089c44e80fb001a1d6c0b6874f0336013c4b042a184322fe2009c01305032194008886b10be0e5c18382010a360f8c123877b10ae22a407e89dd10de311410fc4d1094d01f61af889a8027004442f8201109a21d41aa821f05d217f41f48a090efa004c3a6888710320db442b80c1048e22740b38b6f073e0e8410887450dbe0a1403e82a6848f22ac1f1421f80220804426813f05d2281a100c86b020e04444378c4509a2247a0d5c21d1749052612883d106a502c61e686c30d82052431b80b106110626088890a808f011c11880388023004410041818bea17144f886531b2105ae37283e2828b0c341f1411b819e231a05cc1fb06b100d61878255006a33444a38385175628bc5f68bfb0a76271467a8bf3196a2ff430c85ab08d619b425f8550806b18c42b98b4719e21afc2618cf2802302e40bf821f028a0aec4e880cf039e05ec008811b10de11c40b584f70a3a143c21e8a43079a21941508857006a225c1ef416b8022087c0bd81cf019e051415d817f13a202e408d886f07b605ac36183cd10ca06041ef877d0efe221c38e8aaf0502215c083838503110606432817b07b600d442b838b12a20b9c438416b843e051415d894702fe2744008817b039e033c05c811b10de14e45e1887102d610f4305884d05d20f7c3be87a3138d05ae10f8145057600440bd81cf01720f6c085884d05d20f7c3bf871d07fe0a0208dc53b0d7e18c4668853b0d7e18c44b483cd07a6046c0c0843c8237251c2f48cd5021621c442682e907be1df42e283f918ed02e610f81450576033c0e78011023621bc23880b9079a21940d584f70542215c01a816a8357051405c83d1023621bc439817f043e0aec4e8894703562a1c35f41ab843e033c29c8bc3164221c205cc11b10de11c40bf821f028a0aec4e880cf039e05ec24486c10d8614ac5418107035602e42eb88650d5223b427b82a110ad06ae0bf89d10d822f241ed8637087a206c08588ed19c20e2a08dc17f043e051415d89d10666033c0e7817b002212bc29d89690d7e0f441e68a2f0c6e219403d85d70bba1aa427b811b10ae0e14123411b819e073c0088aaf13ca1d743be871b0dd20f7c14081ab05ca046a123c84d11320ba418783df048e19b215dc0cf039e004443a850307c60ee43be866f0cee1e8c4328a39079a0aea1ffc10703130ffc0c4889887ff095436b8ce1061e0e2a12bc079145e18d43604181890213d40b9831b183a16c4231416b87be2f4c3be4145843e05ac0a2801110be108c4378111121a0c1c0c0414582fe087c0b589d10a7633d40e783db04ae219420f84f70a3a143c21e863110be05ac4398307019e073c00883ff141e215c1c2884d05d20f7c3bd877f11521c740a2425780220dcc1b7884d084e0ba44aa416b839e004442f88750a060f8c1dc877b0efa195c33986750cee22a43958819067206ac12b810d02121ca40b5441f8866251a0a2c41f02890ffe29d8419002211bc32e84cf020e24321dcc8b707c5087e41e821f085e03541ff852106ea0e244a38865155e0c043aa875d11161db445e877f02fe274434b8011109a0ba41ef81c50396074c1dc886f08e228e455e844906b20d6c13e827909c224221dcc5210d2e25a429d8a2f19ea155c2eb846b087a112447983b8889319fc3408ac0843f10bc1ff883d02fe274400883db0a420dd41c48947088a17a42198a010eba1d6c45e88a1043e33542258539179233d444a82db08da0f540da8556843f0354224821f12420fe442e444990921124436444b99aa181c21e444984322722219c9690a7610cc0da8cf505b60f52222c2ff06022162211c42310dd10ce4b4853b086510be21788568867155c44a845708d910c60da83d4885f190c1ffc3ff10e906f633b81bc87ff0ffc42b8011085e28341f183e109f213fc0e582e513022dc2217c0d50efa25c427f8d98884f215c501885e8847215c10f885e883f010401f8100883b06b429a4415879a0d2a061c67708e20444183833915ea31543b1876f0f460d64061835a87ff21d4008883d06da219433b8383109a0ba42fe89a8879322e434e40c389ca06a42e982030a6a1f140618abe8773120460243a785d22132150c301141d091e23788968357073c067818e80230044100410b8a3a184c4a34085929618344a94017843229c2008c01703a6073c1e480d5074e11c40d5817f054227440088395107a1b0c295837510ca0e645578301154a1c0c3aa875d141e1ef43b687ad117a260c4908abd159a142c46484e106ba080c1fd810a802f0f241d383a301aa11c40d5817f002e1c6c38e88870f461dfc5008aaf12420fa412382b90eea0ee200bc3c901aa0e9c23881ab027e05141ff886507322abc1808a8f0eaa1d7400b8a0f010a1db445e810b0e062af456688c90ad2080c48484e106b90ffe1d383c901aa04fc08383a312ca217a1e4c3a705420f2442b43d78bc20b5431b43c98792) (ReplayFast.packedGroup 6 0x159c23b84e11a5a1eec0fd877306b905c6180867711760b1c547875511160bb43b6881d00e22dbc34e8747102611dc27081bd06ba080c141413b90ea02c442b801110d605c441e80cd02ea19bc347868d0d16219416384f7027505c6008886b08f621d4058885702ea19bc347868d0d16219421e830107320e6c292813b017a0344060816b895633644388c6b067a171437d842919a504ee45d888b103a3374390887081f7290c2f085d70c6621cc03c806505ee0acc107823306c1032e33b8b6f0bda15a413f879d102d02fe180867707c61dec3be876d110e20641ac835b1176227c49e869d03f6173c05384e101a21cd2058c01110d60c3c1178383066220f405e80ff01d6073c006824d127226fc60b8107072a34d401d816b027500d6009803510be0dcc4328397071220f41c284bd10ad00d642f8013006a21bc058885710ea0bfc08880130196073c0e5883d017e0dc463488650ec622a433b876f10321dec64c869c819721d412383a1017e20f4066889b11161dfc40e83e91702204c6488b70817f0e5c4328371002502c66a981cf10de105c008886b10ea217c0888171017e21cc0588c6b06d6343c07d40b1845e02c42e3856d0b6618c451d899b19b22bc446f40bf8222170c20987670316091412187190ef604fc0a183e3019602fc02088a482e320f45768280806b217c009803510ae0044435820109a214ec62b8247097a071407ecb77107902c6330868d0d16319c66c8596806b21d442f803518d6354c0e78011040214ec62b80fa806b354c0e784af002208040b8853b18ae10642e3856d19d603ea009c0fd002600d40ca883d002221ac0fa8857019a215c341884d07b6223c2f4889907162f243608bc30bae21c4174821906561d6c3a788a1054a30a413b8873100618d405841f5802221ac3418137061e2cd46918c03066208dc11a8519111e12ac3fa840e832b00d4009883d039e2134008886b01fa0f6c09b887503ea215c1d3819483eb2cd41c78c2d12ca2f34691880318060a542f18cce832b17f41f48c630efa085c4438819054e1fc201ac01301fa07d4008886b026e065400980fd002221ac0fa83db026e0c3c5fd86830a76223c01a8a8719e90b1e49e8289917e22ea0fac875002221ac23d883d039e21341ed813705d217f41f4877d10321a8c27b84d10a7615442648555025a02740fa418b82221eb414484bb0a56315a07ec0fd0026213441e82e9039e004442f820103160b1a173c2ff0e3d0b1e008886b0a32217c34183db10ca107c4f5886e83170dbc0c58856857f118430d4285820e20320c5c2ff168505c6435886f188a13445d640fd8026213441e88750bfa21340e7885f00220ba41f4877d10321a8c10080fb073e0e840e783e90efe1c743be874d0ef622a4504813f1b2e00fc05f818b0df62c2c3668c95055103ee1f1877b0efa22a440c85d10d39004e009884d01f60e1c42b80fd10e20864008886b0d0605ec355888f06ea17a4432889f0eba1d6c44589b90e9e22843ea877f05d22f5415482a510e609f413c81710396074c38187f90c5e17142c3864b08820ff4373417182f60f7c1ca839b0d821b0c5e48a430c6a14fc21e8079087e01ec5e586e681fb00444358683111e0d5c5e18607082e14e45e48c3d168233d207dc01301f621c4426887501fa215c10c860302e2219433b8989113d05c643a8355109a03f442b82190c060ccc35583a7050a1d6c445874f0efe0a941f4817107c10a1610c8603176a2de441187850ea20fa41f082a5057e2b4207dc013109a21d407e8857002221ac16382850cc2198c337868f0d1a1a2c4328cd9095602f407d88bb044e222c46a8596858f004428d886a850b0a1400942a790020b9a142c84d10ea03f442b83a70bfa0a14432867706020d7a142c8750bfa0044435835701fa215c0bd86ab06aa0b1c1f0877d0f021d3444388190faa1a743518b6f0cae19d419283230f320344060821108861134368864d054e1d141608284858f0d542fe8857066605ec1b681cb03a61ddc16382c310de105c61e88730b86104c3f1864886db17f400888ff07d20c343be82c70e9a221c40c869d16de195c33a832506461e6406880c1042211343688ac3054d0d7e34e881710461db43c2875f15d20fa443c88bb113e074c1cc80d117390d5e23d84d10a76339420c88da861b23fc1f4877d0f0220643ea869d16de193433a84430f3103f6008886b06da0c3c07e88650662300c33b8bf3046e21c430183570cc21a34345843d0a4a0c342af88731756095435c89c519e50d5e008886b0cda157428d830d90e2083c43384aa8027004c186884c86a7086444e430d802205ec34b852310be1a0c1ed8375070e107c432885710de0e5c63487631152221c3b7877b060e0e5c341801110d6223c1008c4d113a0344060821104321b444388bc308fa14e427a82e902ba0f7c1ab827915a10b9e19280c102cd0a7e0fc86c882db19dc647404f8c0608645ea401390be21d4426801310ca0c1c1cb801104020ce433b876311521dbc40c877b053d004e008885f040221d4426801306da215c17f83a70bfa05b41cf8ad10e7a013c438897b043223143aa875b11521d3c19d8a4d0549013e008886b0d1e04dc02788730b8e15b428a82bb044e093c59942bb801a1f34474404f873e0044435836d10ae))))) (q (q (q (ReplayFast.packedGroup 6 0xd240a94507862e1052172c4130b8617f4338898d0c4a328c40b8b0105c60bac4578c8908ce0b92277c0db19b513b62b8800c89970c9c336424b9142092a208c4110b4112762fb8a24840b08b410244998cd6126424e84cb02b6012c273ca33146d132e3358d1503da0efc51b44c386e60c6433644bf94660fba25ec99703b512d61298078896303dc14a43af8826289c60689ca814b19f41d7862d01490a3e3d688af15cd084e18e828f0425128617c8a2c890711ec3364461849e0d8222cc59b14ed0f5e2cd83d68197032c43941e983d221ca227c90710e503ee2cd80fa8897166c543405980b221ca042c08510e511264b68872804b00944394441984221ca219cb7510e510be5b28872885b2eac439442992a221ca213c94d10e5108e4a48872883f2d1c43944199a3e21ca207c8e710e510064d9887287ff33e443943fd99da21ca1fbca4310e50f76678887287a7347443942cd859a21ca1e8ccf310e50f3665f88728773286443943b1966221ca12cc25910e50e9e2c988728737264c4394399935a21ca129c25310e5093e1278872870f16b443943858c6a21ca1bac63110e50dce2ba887284ab0954439436d8b3618da1b5c5bb10e50d862dc887286bf16d4439435d8b6e21ca1abc5b310e50cf62b98872864f15b4439430d8b361722184c59b08310c1665b848e858b13e416242ed88b211b2172c17114890b8610c8138850b13341ca828485ab140c4f242c18cb2092a15cc68307861b0a00fc67d003d0a9e25084a302b5069633a81a4854701245f3429588f6134c253428d862a2452143c67d121d071e08681c7027d00f601e86e28503140c57e4139827229c213fc319049a34c467e425b86b6234c34e425798ce2b3a125c5f51acd00565cd801504961e5a038c11101aa0bfc3d087ab11521eb43af86eb18d20cec5138327028204fc20082c3010601c4209873f1ac9091e11c8c26847b120c09084ca846b102411e88f50b2d029605286b70cb229e2102c67d06b625f40af8161131506f660084a9000e06f2101cc1b11622f52052caa30d6d007e0a2801f075a25cc630897d0d6202940fc8a6e84032dbc5c08c9312122dc44714147828e02b458c41f5822213f20f4c20519e5074e4518148839f0eb414641cb8cfa2b8a069c0d311f907265018b3d170d06f601680e8834f0a5c1064195860e1dcc3b5833706b2090469f418d87620d6c0d486b283170bb417281d482eb192432886271aa105c6310854282d72e041f083e303922dc20a4c301118905161d7835905821ac209dc75f14b104e649889c68217093469a40fb805a096a074cbaf02ad032e1298d02817f06cc09840b18fba161a057c1ad0fd101ae01f83f70859019623384691abd016e1cf82e107c1016612a8bab0cd216da01ac6091455007633286c6803708cc6774013802221ac009801b0d060dcc1c4810b111e183c305843d0a722f243bc8985000e02bc207899c803700d4008886b002621d40588857003a006c0e281cf0396074c41e851b06e2016c432886f0cee0c0402c80bd01960d6c0ae819b00ca01ac5178bc919ee02fa065c05901a20c0433b87710eda222c3bd8817113e0f8434e82e51026293c23b81fd0f7102fe432867717921b04361853f01f610f4035819b137605e418d86d7029218da02cc3010cee22ec163875511161db43bf881d06b60f8464b869c8037004c01a801d10ea02c442b829b026e02fc1f188650efa1dfc34783cd0e56221c40c871d0d821b0c5b7853b00b20dc441e80cd05462e04192814506060c1428281bd1126178400d880302ba063200ec8750162215c008886b072a00740e281cf107a146c1b88bc910ca0e6455287bd00b6032c332868b087a10fc03580e9017a066c4dd834c81d30b1c07484dd0a0d032e008886b003a07140e7883d0a36016c437837110ca0e6455287bd15a221d433b839517920f740e981cb0162215c36086c30c3e14ac29f80e9017a034406081390da2032c09d8a430bc2175c319887300f2019417b818b056623e411985bf10e104ee435883d06e2219433b851b087a0e9421f806b08ee066c25b815d137605e405b87b109ce1b5c0ba887281d321bc33b88bb058e1d5444587ad103a1c8434e88710bf6141c20b8477187a03a4259405b89a2299200ec8750162215c008886b053604ec437801d0cc619bc347868d0d16219421e830107320e6c0b880bd019a0344060883d0a4a05aa00ec13b10de21d405888570536065441e80cd003a0e641cd8170803b04dc43280590162215c41e83950d821b0c29f801d034e016c5e48857107a033421e81bd087e1c6c395888710320634192832b16de2e0400d8ac480b30c5c1438bff02910076066813700b20ae41f48c630efa1cac443881912e20c945b78b810606141418286d311261c9c00d801c837b215c41e80cd0d8218dc54c830880b3219419986ab0eee016403d8bcd00f20a1c4014195872a04ec43788750162215c008829b06e221941808399073605c405e80d1018221d443286770d861b0429f80fb0d8614fc5e4886b0a3621940bd86c1087a01ac0ca807503d218dc0cd89bb02f202dc36b419590ea19dc30f807904ae0bc416a887303160c3434e82ed102e1bec36685670196232423b83a4831717a46358233056505d618086770e061bec3e086cd0a0e) (q (ReplayFast.packedGroup 6 0x28414784650f161e842158a39157a010c27d82c2876f0d1c08f807302160edc12a8cc0876f0d1c08f8073021600341a4c30d17e903d626b80f502ad0bc62cb849f02b50076517801d19f90b2e22585968387058c0af8908824f0b2c437812709aa0bc458689b104a209541a3807903860c244c34347809607bc0ac42f190de1354165812714a633ec0f7834112550b2e4378127138219ac26a8b0d0992294c29e81ef12b109ce2df855f0bea19dc49d425985e234ca0f6c0f3032507a60248a40829f3344354414d8602302a015c02b024e24bc0f68d1507a500ae0a681e904b2047c09189250056053c5e38273001a0c34488427384b2047c0a68bc710e221bc0918925041e07a4118884d061a17e45fb8241040500ae01581f104e500ae0a6802b009628cc5868a3684e7056c12c8123124a0d241a38273029a00cc12c811f03d20034113830c84b324bc68a81ed02b205344978d1504b20d4412e83ee84b321bc26b886b08e205344978d1503da054c0198b0d15ba21dc05e820f03d20e5451983bb00f621941658871046e08cc1138857109a3424180883d06521d543ae876d117a2e3c10241ed829a097c0258a3306a1053612c886f076e05340f683d389aa056212cc1ed029a0edc0ac84d710d607b40a681e904b20f4c20083b702a60d341f582750b7a0eec5198395017a0934120847110ee2bec68488650c4a104c42b883d0cfa169c18087ed0fca1d7c3b987a30f3e0ca41ad8493157a159c2b2802307510ede2008251076d10065dc845a876f048c1a3899f00f105361db814c86930d241f743d384b233f41e1899e86932ec4492425983da0964136814d06820fba131c0e510d509660f6830f05fa19a40f489251772077c091826502a62a542ca80bd10ae0bd44388c0b109907b62008263177107a612a841903d209b4024804b161a09620f4c41903d2012c13583fd04b107a60f4834917e507a62d681ed00ea083c12a84bf085a26c41a783c3023e0f4c1b981e90c7210ec2eb85df0866121c21181c709ae056c2a6c0bd0933215c432887518d61f2a243c41f09321aa2219c48709850f4e12a84bf136210b41e1834f023e16b40f680750846083c20c81c7001a00cc01782310fe6056c1e98639087626ec26b854d033604e642b887110de21ac426883d01b604e21e9c1ed02b6108c12a843307a2157419e846b0c32153435483d30b7a108c43888750bea16043ed881d173221da25fc319063616b40f684bf0686054c019800c8b5b28cc25f45ab89ae21aa25fc41903e20fba22dc26d0803053402584be859b30fc211845b059a1004216841700960b6c55d41a3895a311c04c815a802b20640d180148b53000c4e845a185360e2a2a8c4d708da154223cc4d70a32233a230c479022612da1dbc2f31a290cd61938d6d133611840064141849e003209fc3270b21017609f805d02810b9e3698a6885871b2c37641c784aa30d2041c3350586033444d875d1372071c0a082e701060eda18ac31519bd167e5198a35185d0d26071811f0691166e2098817103a1eb43c687a5144e2d7451c81071a2d068e5a881a288470b3408f842282530f0409483508b27078c29e85588b0b01ec080457d8aaa11542ac44f38a3a1aa221fc4690c950ea60b0816311250e8e0f181f300f1013e451804e873b19dc461432b913a1d6c44588a1103a268c2c240198cee17e410c87cb16c6249c00c846708d21b9a14ac0f71a9a056c68889f684c30a5446780e882ff0c04192875511522a9c4ee83a311b20ea402ec08303ad00f602e803d10d101764e8803d04c201740bf82370e2505fe4e8826100ba1a24107832b073a227c0bf888b0efe08cc42383e0865705fc430423998da21aa01ec32b19620dfc1c0843f00ba098410789d10d0e1a14344866f0cca08e4113800d01462194435884d10ae20f418080db06521d543ad876d115e00f41ca83ad10be0d2c52d84e7048221bc2e1862516a500f61ad8359045a057c0b1827904fa0e94449805107f600f2273cc3f04aa271420b445b84aa103a195c23704c30cac344886500ba2744343866f0cc2139c4358bc31962165c227843f08be0fc4229845b080e18941c0883d06fe036c426826110be0eb427988310d6113ce180875f0ee60ca41ad8359045a085c0b1816114d5098643580db0c4a19bc130883509e620a435886af072a14ac6c984d90aa113ce18088870f460ca457589c3042e084432c8473112609f42f7870a89cf2744250c00310d10cae4e8800310ae0dec434426189421994273405d8d0a1a1c66c866100ba2f042c7405d8d0a1a1c66c866100ba1a942cb405d8d0a08e41138261046e017428984f280bb1a14289820f0d0a1a1c66c8663095602f402e89d10d12199442b8865106a0034056834f10be0cac1d68755115231a4268886e89e7135c02e44f189e213cc33645758a7613542634573846e212a2b6c1e300f115a611b8944813b155404e855084b719dc12d41458cfa05120c6c67d031912860f684a08a8708cc2274531924a0fba224c3ad0891053668a8251029a24ba125c7a70ca6092a160c3f905821252297c11f12c90f2633b89ab04b60f240ce818a8a4b012c67e4523864a0c8c06281aa8a2b0c6c643450b87e2244a284c8190f46140c5de4225862608941984349861e24bc5238d151466) (ReplayFast.packedGroup 6 0x1644c883d080b3083c432855d0cc20cf4157814f008b21c443a8c6b180e1602021c86f10ca21dc33e80751ada0bd4135808f00860f4419e8299056617a41bf837d10ea185441e8c0f0fea21aa021c2b70c7100be17a825518620ff44e2834b07860efc20b835d06c20cf431c401d8006004c43b4001800221340158869000621dc093801d041e00bc18b852f082a2f1c120825510e217e4101402f803a083c000884d005621a4174800310ee049c1998865008a0c3c18d8b0d10ae2f1c00788710bf200bc0218c29029a1f5c3f087ad0ea20a9413c827b0406104c69b8d0a805f0c6c5e388710bf22c34019802f009200ac434830f10ae19a41748127095e07bc0a9815b082e041c1a2834309ae171402f805910d60f4413480170c3e1fcc3ed846507950116000802b10d20074001887719fa012c022800b023e34240308871046e0e2a030c00b023e001c2bc823f15f607bc0a94045805621a4001887719fa012c000884d10ca007410782e9024e12bc5f98bc710e217e4022800d006601840a9815b020e135c435813908e227241fc817b0fae1f843ef838d0f5a1d4445e869713060a94154848f09ba09f422687be80c300ac4348003014221da022c84d178e21c42fc802b10d2215c001887719fa012c432820f05d2049c4df8939072a041c0228bd5029a1f8405e8785164e017e2fc83af0b5501160158869000621dc4df8207049a2f1c67e8127095e0f4430f86b906ea1af442688710bf221a443282e90b8a017c43a81ef0089017e33b88f8808b0e2c29085570d5211ac640401d800200ac434800310ee049c257801d161a2fec031804504aa145420b805f00190116015886900c6000c43b8b0d19fa012c022800d00d2047c684838a808b01844388063008a1224586802b10d2000c43b824d04fe29744ea84390bb610345674061824e21340158869008a000c43b8b0d19fa012c2bc806080d325140064063961a00ac434800310ee14bc6978414808b2c3443580450a2a00340158869000621dc5fd8507024e12bc67e804b04e2105c02f826d01360c342b88a5d13aa135c21c8ce70bb60bc202fc37307ba069a022c86b005621a40018877161a33f4025824d001a098c08f84d702ad0076000802b10d2000c43b8049003a33f4021866b008a21ac02f834501e9017e0248271061a135c4c74045805621a400188770086049c67e86650cd228bc024884d008a018402f840700c609c4136858d05f60b3c16486c70bce14e421e406399fa09441a28079036e054a030c871061a17e45d0894080bf01240228039005621a4001887719fa19943348a2f08be01bc25e825104da0b3c3604045805621a4001887719fa0c3c18b80091a0e0e2a00ec127095e000420b8049109a007412a8c3f04da21c404d809100be10dc0228489081607b401c8857017a0b8202fc049003a09541368091005621a40018877024e12bc20b83dd001210f402f886b04c6101202fc00700e600ac434800310ee007412a850702f2049c2578001082e0f7421e884d187e21c4024826d013612240f68857043204e428f8068808f187c47c401d83de0074022c86b09ae011200ec02b10d2017c187885703de01d40008049001221340018877024e018400e815b017a341c023883c80c30c3c18b802b03b60e2a00ec1ef0b86104c0248137020e052c51387af0f661ed43d187d90f1e1f4c0b8801c80bf07bc00085c3024e104c024884d005621a40018877026e01840ad815309ae041c4358a270f5e1ecc3da87a30fb21e3c3e9817118a6215c00ec4710b86104c0078c2910e2007441e805f07e2123c5758425010e119c37787950d9a137c18185670cbd007623880db1472124c28183f110ea00e4677809300c6007421e4061824e00240158869000621dc05e80f31a0e098c41e8047029625941c5404788e207bc2098347020e289c3d787a3175228e443884f70a0621d42aa89470a722f0a000c04700c200040158869000621dc18d80a183de33f2000c047005621a4001887700c20c6c08f8cfd0096054c0718000808f00ac434800310ee0c64292804680c300340308afb03250186015886900920002023c00b063209344b38cfc803b14e42878556800300040f781e100f209641188251021614540064001824e0004001804702b2054c26b80bd10d621dc67e8a2f008619a45868a9506a22564019824104a214fc5be801d059621c2023c11f024601e4085825904620032021c255024e12bc67e8a2f0cd20d4406589968003215c021800104aa14544b3400189ae21ac039810b024e00041a48871001a047c28a8153048202f45be4001824e104c001887709ae21ac039810b05ee01ec14d8137066615e4119826d0b860904023810702a6259468480bd10ca20f40308b3f147206b43d087ab115e1d7c2d285a712d6159c31386ff0dbe1c5439b811700020882030c4f70a0621d42d4860f0d51011e17b823304da09042e18127082611c4039810b144e1fac14787b70f6618843c587a10fa6169432d8567008e054c4b28d09017a219441e849314722af41fd84fb13da0ea4055404780e6042c17b811f02960034030804701420fc4690404380e6042c17b807b024e04dc1a3815b020e047c05e83b70466108c1368275048216f4072886b001a341c23887eb001e018441e84130c42))) (q (ReplayFast.packedGroup 6 0x5e421b843b0c35032e022803706360c64586849d0032002442b804710d6000411c831710ca2fdc2de80b514660c343348bc70b2e17a42bc8351001e213430788750cee032c62c86a113c6205c32c847108ea22bc43786c9157607e42d1861f05560b72065c50306fa20f205acb0d05fa02d2037c351063619ac1f7806f017d02d605a8a6110e2083c2af83f9126501be2a7854700c30c242634047801200dc0228019000220d4023887500c20d2c18d8319161a127428c806e816b0c6c5868bc714c102860f983ee80c3215c1dd886510ea0184418875f0ee60284055c37f109902861dd8865078621dc519807b072a21d405080a5870220f2050c301019a0614102409b8a3221dc04c855b0aae1344295886f012f104c31286b7105e20b43da87d3019612ca023c009006e0f6c0228019000220d4023884d013628cc1e183bb00f621dc4328671014207cc05585570ab614ac268886f0826025c08780b504de16f405282ef0c4a1cec53d80cb8cb2220205ac23316be21c2055ccb30132246418640a189ee0eec432893d102e23c4030409b808e21341a5866b161a08c41368029005a01bc254854f07dd025e33b841309761ec44158a9a808f30d44328047072a0f0c43b808f92b605b2023c04710e2023c1a8886f069619a4332831b161a2f1c098840900ee07042cb82e5089602563638876811f0a6c34b89c508f630d45e3886504da17f4444881711e201841a88d93069604b4014840914c219a403c859709560afc2ed85d705b901861ca83c314fa21da023c29b0d2e01841e18507008d018642b8219172e21da023c3ef03d60e42004c037001208dc438820f00322b2443b800b972e01a2004c037061e011400c800104da0024198804310d60dec43a883501ce360c0148103138a04a4056886f125e11c408d80790f42025404c87ad09b2326c2958558801300dc022801900020024005826f061e30d458d8b35077e0ddc1bc830d14ba0a5c198804708f6040a023c577198e19b2022c2df0032000401b82f5124a0be442683c1008a215c030812906a2041c09681c10366305c43785c30cd2011c15c88770c4a310c3eb8c2910e22f1c0478c4708da18342cb408f8aae156428c84d8808f0c5c432866510ea17f433b8ca310ee011c36340618b860bd442682f905e6249416f824104ba099403086690cca19ac18b8b0d068a219404788750bfa328c43b809710e216442258934812f19dc150408f861220d404b8877011e21bc29e84ce812f0e0449a883d089603342c8814d10e1023e20984af0b8618940f185a70fca1f6461488710b2216544cd86a7188e13642ad40618b860f04528886f0826018404788770c4a078c2d387e50fb230a44388097188e11b43068598812f2944437834d020e07043f585570a3221aa047cadd03820ae2030c3c10b8621d42fe8ca310ee2b740e08a30808b00dc49283c105ea21340008835061e29444378061049a0974022837b10d621d42fe836313f221946c18677181d01861878c16808b093412e80439a4627e201bc869000200be00e88348033000441a8019003a21a200cc255000200bc030801910e2185c0218045011e271423d80370a26186422e87f500de12941a7834b0b3e13041e183bf0c720dac1b9800d0066298201bc04504aa107c58686a700de00dc512408f84aa023c2eb85d907a1023e30b85130c321174037834f17e22412037cb0d0fde00cc6ca404584aa249417983c1182e0d4433481c1025a0f4415c8a668033000401781c704aa01844388043011e0064187842d13f20efc07f80eb150a003423d8373041a130c2f28296803300bc426806110e2071c4328255106a215c10c806f085a0d443358b0d003221d402280970a9a12aa04bca61188e27d41368925038206cc2ab401990e2215c10c806f085a1994354887110ae08640e3886506020064289809187ee21da047c00100c221c4021802f109a071c4328255106a083c0478b1b085a26fc42b82fd0cd60c6c58685f7006612ac00c8877008a21d41fb8512808b13dc2e285f90dc2227a00cc8710bf2146443a8b9511e21db4355886510ae21c42e285f910ea01144d28c09028a063417580cd0031023e107800100c221c402185c5005e21342fc81c710ca095441a8395078621dc33e806f17e60dec4e28875131a064440b855d11e213ac1e8406f838e21941e18877146601ec1ca88710b8a17e442b8301008a023c0378754811f052442b406f8cfa1db4478835906b605140c686b10d6609dc13e815d0c3e14ac2728779074a1a1419e85e6808b21c442b8865060221dc43a8045131a12642b1881701a203043b688f10da205140c686de80c309541ff8d6d09ce28cc5e380968087000441a886b005e21340e388650086215c187842d078621dc03080cf00c70de441e406190ae018c3ed806080d30dec43a406387f217142fc8ae50f4a01861bd881d173221d202fc75d0eb622f44508ae4808721ac1808219047224a400b402f838e219412a8835005e35b40218a33163610b442b82fd06fe0df443a8c6b107a033446088888087095403a8c33161a0d3c1a583c300862714006896704460dcc52b8095013218e41b584c50982156202cc4f109e9010e0e3825518662c341a583c3069e01d40178d6d0b7a0bd441a8753001a2a1405a804304da) (q (ReplayFast.packedGroup 6 0x20f41018869183e2194000885f072e0c1c00288710cee128443b80bd065a2bec2b880d508c6208443740058cee17d41398bf90e42096c011881702c21db405c8004808f080c4348215043a2bec000885f040a25141988c1f107a003417e8865072e19dc0078321008e17d439085c504b6205c40e816302c21db43ed835904ae158c0fd858084af171400285870bd63062023c8711ada011c12b82a2843b000442f83131b0208741b98875040a20f460f8865060e19dc198820301ee21a443582bf119a205c3b6835904ee051a15fc397183e21920a5caf11aae052a103cc61101635520a5ca5d001902ee06d82d481372f0c447401f85fe007c45d40578a6e015c27a401385fe1a5c2bc84a110d221dc6358013040e219404d8219113a02ec1748c4b02960cac3ad83a1073e149c33a8673088e1d3c484807f0551081e17f839711120f245058822813721a434b857918d60bfc04d8823040e20f40b587f11116148a04dc09b0507081c41e427f86b20d6c14181630db5013e10c804f113909ee286871683a714dc0e94269819e033442941b384f629aa0a3c24f041902fe0d98147017e04ca132c26904ca09fc198820d1a450ae646584d51a19070e1ac835b04f2070a00ac88700290ade2ab84570499092633b8771103a0d641ad86a104f2058c0af824883cf079c41e4201809602b462440f181e220f20b5c77f103a330c6498201074205aa065c0cb10790ace28d883c8497092c41e41eb83d620f20f2c1e50f32110c67142b181e63462157c2db1195064e338814a82870bfc5ed40d58286064a01bc0d50a0600dc24b42498e0609220bfc0d502fd046e1fc811a855b0cc4077822885371b441d5411b81b6046a135c57704d6179a0f4c1e91099048e14d8122847708ec42642ab8a862132150c3a710990a661dc884c852f0a6c15f41b98372213200dc01b109900d601a884c852b2044426429388522132147c61110990a2e4de884c85130a6c50e427f85362752138c975109909ae145884c84bb0a6c30d42598562213212bc2ad10990956305884c849b0a6c30c424b8712213211fc2f5109908ce14d829284630a6c14b422f85662132115c613109908a614d838e84470a6c1c842218c1e213210fc22310990876114884c842b08bc426420786e22132102c3831099080e1bb884c83db0a6c1c941df88da15620edc3a302a224da0eccc030529074e26a8554839f0b6c1b641c788da155a0e0c669085d06e62bb8a56823719dc28184970f561e943af881d023625aa0dbc0c914a906be2ac81ad8aaa1154236411b823615ec48e411b8f4a20743d08215043a19dc180891d119217c4300811a834f01dc0ef8d0c834b085410e8a6c815f06bc057415b8cf22b7a056c159015a056a0c9c2571099064660884b2830b0c1c46440e785d6039a0bcc1d3002d055e37f873303b1053e26a81f108f60a520a5c5fd15fd050e115884c827b1d6444f41398aca1752096c307075a25f2095c365109904a623883f9091e092c64540b5998602d43bd4123943a0a4c168835e811f0eb4047411788f6045a045c0410856022c0a1411f89a2236a08dc47508e6224a08bc4d1039d043e23984fb091d042e465855a82070e0443440f58012217a075c67d0891039e234865081c711fc23d8134817f11ec10f40b5915e22a443e8245073e21fa04dc75f0f0a282c5d98cc307422e9a040c73d0dbd01be2b8831d0cd9014e0d1855a803f007c44f4051861635ea023c573089d011601e84ca808713445a640378f561d7c50140298a322c5200cc05300a2002e18382048013006401b8047008a21dc004820f046e002c4384009806e00240228047049a0064000883500de21941bd8875061e00a4437859f00f621dc338804310d60ddc1bc884d107a033c281893f102e208c40f876d11e21cbc5778be11226069432e865907e60514381890904920202014c87706f621d4338804310d611c41bc802880df011c1b18036808b00241288037008a02d2023c00904a200dc02280b50002006402280370012011c1268241017e21d41bf8241049a011c05f887510d6215c41a884d10ee094428c806f07460e041b48395068228cc41e8865019a19f40a6809b10e200f43548bc308fa19b42c4858b04e902fe43b80bf06ca213433885fd0d3a205c43585c306120b944378c4509a21d0c6a440bf90ae20d4432830101c620f4066828910ee19c434e816d16de324c5c085e9109a1e543e28877142221c4338862510d6170c18480bf0f16039c3f687e70ee620ac0a2818d15362424299846916e5039e18485a30b4e1574209823b10de003409584d111f5038e18480bf102e05b4065c37d109902fe2e188770c4a21ac4578d490b4e14ac209886f188a1344263404784a2011c43283bb00dd011e1288047016b0f0c037404784a2011c1ca806e808f011c41a406f814215b41f7404780de215a013c05307f600fc36a4009803200dc0048857008e21ac0008027069620d41ca83c307762194037c8771aee29f2014cbe11079009e004804710ae000411c886b006e011400c88350cd21994335831b062e0c645868bf7093a16f405a8a3306a201bc1868bc704da165c01d8029004e032c14d80e317860e041f781b3017e05cc29b84f481c717a4083886510ea222441186eb027a07141c8819b0372) (ReplayFast.packedGroup 6 0x9341658457021503a64e8888f0496122c12a822b005e10f4102832b0ef1004e00980a7805e21a2009c06110e2135c004834b0026215c07b8c03094e12a41a68d1b02320a9c11482e111950186053806110d221ac008883513a221c4004885f021e135418f82af19a20bb44bd885706de077a003c00701e603a2087c06110d221ac004885f014e21bc093885706de21941cb83070d2e0c0417488710bf20dfc094810f07bd04a6030886910d6004441a837f014e002442f886f024e215c1b78697060221c42fc89d1038a04a42ae855f03020bec1768cd1056d060600482ef05ae0b2c176819f046201e4025815315f60cbc1968209041904a61fc84711672061c4f8410f87f211c43bd877d11521e8c3ec8339138e043c6c5857f022603642b0412790e20d4c06ac75b1142005a053c06110d221ac4388011106a2744000800910ae092c06d885f1aaa1d5445780a70172135418f82f7055e187c1ca8cd1101a0bb4083855f0b7e07b2053c011106a0024125800110ae217c06d88d110dd0186434886b031621ac1c480a709aa02e451e84af024e21a443888750026215c5f981290172135403083f90c0628f417485c5043603540c04061947a199c03081c084370e541748bf309aa0ab42818a29104620743c287a50fb60f9416081c5017a086a156cbf309aa079c077821b85620ae45788ad50019060647c8653163d04a6332820b0559029e004887510d221c4009885710de217c05385030251035630f8094814f11c4438860306fe0fe4182818115ee13fc5768865060e19dc1cb825b16060354053821b0ac10e26438886903f600241a5c00110ae004e43a801310bd0b862a382e105ca0bc209dc7b702761eba15bc2b70d510b5e17a83d105ae0f520efc9d101721354157831f05ee147416d8431112a077a195c51909ae11e41c4430588e2180c1fc830515f90abe4e880b9063e155415782f686370bb42f3430190ae190c43a42c784e60caa128ca6d06b104c6161802b03c60e8c128892f0696292c18d8365017204c209ac2ef026904f616588ca808f0e5c00e8677060204f41e480470bf6037445d8c4d058e1d5427c876d15b50e2e2358556871315540f0817280ab140402a83f3157a119c3d2845083a7143c0f881d2870f300c0de438584160bda1a0c52b06810e0e1b383ee85e707c4025836707de249417982ef05e20db413982f6824b1354177812487030bbc492428981720bda119c31306221994119828905a60bd21bfc5c510e104fe193813f04ba0bb41398357063e105a1bec2c307dd0de62518c1486ef0eb40e1407188e201c462e437585de0bc218fc0b905f5047e05c811e822b045418f4373913603d21b8c04b06cf0b7416a807883b3018c29480f703b10d9616182f686c30a54139843c86a30dec42b434f88f6134405c84c8869b135c07882b3094d0d26135838703710d1610281ce83af09140eb434391521eb45c643418c3e0bc2195c33d05da0bec1b580b9082d07b620884cc81d703ac3aa41cf85f6073c17b41dd8aaa02740ee807882f705ec0f6432182f61682114c17b0451088e0bd8222820b05ec082406d82f601b20bbc17b02ed05ce0bd81728337066c41e41dd83ba20f218ec52110790c6628f883c862f144441e40ed81da20f20cbc197107906660cc883c861f0d9c41e40e181c220f2077c0ef1079019e033883c82df05bc41e430b8d560f62181c6ab0c710bee35f887685ef1b0c43b42f58d8221da178c6c510ed0bbe29f887685db0dd443b42e58c6621da170c3cf10ed0b761e3887685ab0f1443b42d18a8221da165c38510ed0b261de887685870f0c43b42bf8d7621da14fc6bd10ed0a56346887684e71a2c43b420b8d1e21da0bfc01102fd06de06d81b6834b08640d242098412082a12cc47f0529040e1838102813700f404d42578d2622ca11ac0ff046908463428210843b0af4526409381260bb210acd230fe908463038ccc833f04d45898a7e81bf0bfc00e821110f21dec3be88a9110e005419c80df1135011e17f801d072e19dc10a877b008e0f8c574819f0ee21d9419c42158cee0e5c17f88a90eda085419c80a90e5901fe44e888b0efe330c3ad874f05fe007417488790552149c1d0807f03a904f644e888b103a1d543b688a905fe0e5c33b813d0e5a222419c84e10bf62b6a10ac103135e0a7a0fec0fb1aa907e60fc81fd13b5081629c887683f721ac0c5c011106900b613a8331005a2bc20becd1509a603946864103872e0cda07dc88b02d50356595869c817314ec43b40478ef60f8c0c583e0807320745f54031819a040c41e40238cf6215a002c47d09ae143425340018002217c1908d8110ea011c1028203183e20f44348865072e0c1c10a800510e2008c01c886b127e360443a8c1f10ca000442f8307040621a41cb881d0f4a081441e8047042a0c840028871004600e4435850307e222446c08875183e2194000885f060e19dc1018869072e205c3b6835904ee0d6c102883d008e0854190800510e2008c01c886b0a06128443b866b06262bc407d803106121634117857505be21bc4bc817d104100e607b84091ac5008e01c80f7004621aa01cc3211b0221d40238205107a080c4348c1f10ca000442f8397060e00144388215066219a457885970092096401c40238642360443a8047040a)))) (q (q (ReplayFast.packedGroup 6 0x21ac00b80130ce20dfc140801710e221ac009867100ce215c001806310d1005e43a8013000621a41bd8013000621a407a886b10e2215c10c801705fe1f843af832901b60292080c0f5002621c40a18856816314141fa80b10d4103b657d84d502aa0ac4090800c81d319f40c240e1836604b206ac3950b0a0d9a041c1390fce05c2038c3070756040202fc6690466179a027c1bf036a054a012c0ed01c20032009c871002600944e8837b014a020c055836910ca013c1d1813107da01c402f887104d2053442b404f804a2744009804f0026009406a808313a203a41bd80a5072a215c42f80bf09f90356009802501aa21c2074c36507020df2027c04f07dd03561bd836910ca02ac42b817910d5020e009802510e220d41b480a510ca07c4055802b06a2020c43584d70a32155417780b90a6208041b340838432036c06a896a80e30b2c17a405f851221bc42b885f017e03340a4880d0eaa1d743ad87ad1372228417b852b01d1013e49282ef05ed0136437885710be01c44354025804a21d201dc4d5057206640ee402f83e6135c1004025802621c401280f5009e020c02f802f10de044401d820306c6219433b8bd9009a21aa079c2950a1a11f413d8bbf02e613d2026c8710026080c30180f510de044409b82f1082e03cc0f183a303e61e4c16582d9061a0132079c2f106c6219433b820307de0be407984390a2e11642ab8c4705ee1984332866304ca12ac1ae810f849e348a079c2f10c3e11b42ab84f70a1a1a8421e88171886024201dc2f101ea215c17f80cd0e720e143aa875b044622a4450823f13fa0fbc12081c5074627fc165803b17ae09b2017c05f010604dc02788710026009400482f70cde0a54139843d01e6080c301802f021621aa017c4d10a2e00ba085c0cf0a060fe457940f38026009402782f7041619bc178805f010603d442b82230e7208fc44583ef103a03cc1d1405f8106013c438801301ea07ac18783ef10ca0b7c11f80630cee0c1c301885700be0864462886f0eaa1d6c445817f0f5a1d3c450881d054a0aa4350827d089a1e6426e811881e70b2c1848c6b023e2474435405f802607ac0418137009e21c401280f505ee0a54139843d0afa1344435823914060fe4635837f00bd020e02788710026009441a81f107de14c411f8603010621bc07980fd06c62194085886b09ae03dc2be855504f60762085c67708e2140c1fc897681fb0e1411140f383e221c4187806310ca215c079886b09ae03f2079c2190cee2c0a041c1f1133e13540d68592809f21c4009802501ea0e54164836710ca01ec183804f010621bc087810b040603cc4ee408186b20d6c13c821d02be0202079c6770ec61d943b7824906b21414079410f8196018c42b8c6910160522041c13700f6219400480f50106042c101810f10d6047c1848060821f180c1838677019e140c12486a10f4a205c3b6835904fa35640e1410b90ca0c1c33b8857044613f439c80bf0eaa222c43588a90eda207419b8359123a1a6c085408380c6020c42b410b83fe0af42f8827e810701ec04184d105660272041c137060e19dc435823907f22abc59d8b1d16521d543ae888b021a1d8c3b688bd103a0cdc1ac82c50d360af40b4404f80260b24432867706ce07cc4388009106a013c437820109ae21ac23883f90106043c281885712ee180c101408390e2004c16488650cee032c031885700cf0864581404f90e2004c012836705ba249402582c910ca19dc16a84d50572027405e8c6b09ee0664350881d0f4a1f6c160826310d6244407b811f044616bc138402580260bbc492802502620df2012c8710026013c033852b01720bbc492810b010619dc437811b17b221ac102835502ee03d418381370266088c14683ef17e60e8c2a3854b004a157c2e08767082609040c8826d08de05446894025804a0b2c12983d0823721c4009852b0172013c041886f00c6215c0a487550eb61eb4450811990e2086430180f5022212dc32c837f0b01020e43780f502220f6c432836310ae0bfc46287551152277419d8083061d042e05c88710026013c43780f50a56080c0658857019a07d439c87550eba1d6c3d689b9114204ac43280e98222284c23084b709760104210841b0cb20eac0d5858280cf004c164886500ce21c4301867706ce01ec1ca804f021603d407483070ec6221c3b7881902920d64350885704fa018c28281c2821702e4437406780260b244328395009e02e4438886f01ea03a4183876300ce080c42b40678bea042a027c2ef0026046c00980b905de049c1b382c910ca19dc08c82bf040a20d40f988710c06249410084d70a9221ac07a886f145a11c41fc89770a06018c033819710ae10f4523804f067a067a093c2c3026214c208cc87100260bbc08c811b8a6207c441a41198052215c095886501720d9c0f980cb106a043e10084d7023621aa085c677110e1dbc40c88bb06b61a840c180ca81e709f40e140e9872a0b246c289dc817f041c088834f10dd0186268802f0a2e143421e827305da0c7a017c0b9069e02fc2aa4029800220d2009c0f510d200bc19980610026146426b802901ee12c41c340298026018443480e910e2215c10c835312f61d6c45080610026146426b82af10d203a44e8888f0bd221c420b837f0052161c33383f1095a039412782c706d6) (q (ReplayFast.packedGroup 6 0x10ec05b886501ca02cc02b84a081cb217c42b800310d606ac41a80eb140502de21d8437036a000c0d5812b016709740c54091807a143c1028555027a0bea042c06703560c4c0a3406f807a04842794045807a000c0d581b5010a01e41b3806f031604c421e850f040a064400684851996011203cc03d05ee0244102843c80df049c0a44061807e06d40d580670252117409f820280b330941ab4057836a000c0d5823f041a07a40c140478c3e011a01ac12d045a09f401a401f8596007a01fc067035900d60a28796804306d40c5400b836a06f40a0815e8007002c00181ab09ae00d4001800b0a32135c04484790942026c0e98417004100d604d803f040a015c0f080f303cd00860da843b001a07441278127004100ae01f809a80430c0c167826e801700ac005401f84a606ca005c03510ea217c010886502da205c454800b135e21a2005c01f00060bfc005805903260b2c09381d91a2a05f407284170346090412f8153020e047419f8079072a267a02cc1b5000606ac1ab835f0882105c129817c804300d4005820b035606d409d80210326049c15d402183560d5c09d84410042105a01ac00b0069015e23e825700de05e400640358006135c0d581b50276083402b81df006a05bc23e8295040a143407984f500e606c4236855280af06ac0da813b041a0a6401a8257001900fe102850d0aa9008601084828057086c001400b8006086c0154003801201640d5800310ea00f405380a5036a04ec02b800b008a053c10287cd007d002e01e81b5010a02ac0d581a506d2048c0054057835606d409d847d191a053c0d2403f85ee1de40dd80b6801700f40d58901063610f2001c02b007a080442f8003094220d428c888f014a0dec0a7836910ae00c402b886510de0eb40888c6903121d843b181cd007e1dbc005405788fa134402b40598d2e016400f802b041e217c41a889d05fe02fc3aa806111520cec1208417034501660158059035606d409d8b330252093c08d8c8d001a05cc20b834f06c202cc3364173836a06ac0c9835680b300ac0d581b502762ccc01a824f052a11f402c850d040a332c00640b7816e05ca0b7c4d7035603c41a682b3000a19ac3318c8d030a00d407c83488057128443a802b02de217a0c9c1b5035606b409485d7023609720b7c1f109ae007c17f81ab02de17f40c9898d041e205c41181b5035a22a43af81291136046c05e825d0e1e175c0d9416f89ae0bfc0b7820f043e288427b818682df06ac0da823f006a09bc002824f01c9025620b8356806b04a401a8160805700ac43a403982de066a015c095003e217c41a802b0e72222c01c402b803e025442f82ff106a17f44c68817005608861878864812b21d400f885f106a032c39c888b103a26342f481ec80df1a4c037402b875a00aa023c07905de0252009c4ed0025005e00b8046827f04fc009409b8136004a108c2110025052e0a5801284370b340094219916a004a00dc01b002508565968012841b33a400942098442004a100c293002507ce150801283db0aac00941e38476004a0efc28f002503e607c801283bb329400941d9978e004a037c06f002501160228012807b00f400941d1866a004a0e0c0170d9106f61518012836b35b400941b3881e004a0d6c44f002506ae1938012834b0e6c0094085810a004a0d1c3b10025067e1cc80128333109c0094197846a004a0c8c247002506365b58012806b00d4009418b9436004a0c3c1d1002502260448012830b09640094183904e004a0c0ccef002505e64c7801282d3126c009416199b2004a0afc3cd002505461458012829f2f0c009414d9846004a0a4cb590025051600b856a8287005c384413b9336004a098c607002504a62ca8012824f089c00941218c1a004a08dc403002504662048012822f163c009410f8b22004a085c597002504062b88012816315bc0094067846e004a00fc857003e004c07b83271ada266c2b482250019007e0098327003d01960098d6d19d208fc13a837107dd016614a82050a1a11f402c4043802619b414a836119b208542cb401f9ada266c11b8af10662043c59940178af2004e009801f10d5004e00b8013000621a406580430026000c03388688087219443880430a06019442b80db0bea0e72032c0130cfa21c400b8029021617d443840438026000c434801700c900ae454811713ba21ba00fc01f0942004a00fc01f06fe135c00b801310e2010c01580ab18d603d443a885705fe19c45cc8817103a1db447887db00ce21941d6812d1556096c0ad816102c6069424c80b10b02035c2b04067802e04aa00fc0130006005c00f886900cb02ac43a401f802e21a41018009002e004c4388b99102e208c3af812b10ae22a4478876d0026005c2228865064a007c41980cd0195010e00b80ca805700ac6a5814f01ee19ac0de40178026005c338887106fe000c43485f901ea010c0318363131a219440b881d075a0c1c3b688f10fb6096c1ac822d02b606340a2816102c6019460c8b63053a3192021c101002f005c43a837f0026000c43488710bf203d41bd885704320bfc28c80a500ce20d4066832302761d743ad89b91142161c2c083f10cb2010c43781111426106c25c40678a32000c43482ff03e2135c1b4855b0aaa21942958067065202f40d140678eaa23c4143401790e2) (ReplayFast.packedGroup 6 0x170c41a830907b6122408f80bf10de104c3b38245019617f404180250032203438f875d034200c2012c0030ece090c209867701a2030401286d10e321e2c40b86a103ca1edc3b5808b00e100c64dc805c804b000c45487ad06862a9c25c84bb048611dc29a86d90f9d008e004800307b6008c0f8885f10ae00c401a802510ea01bc312836910ca19f41d6803310d6036c01c804108da06bc29586b71052014c2ad87a307ce21ba029c36900de07c40e9843d0b2614c418582db05a60842020c2f90082028201cc003075a19f426a886f012e14b401c404180ea01cc185403988e2036c17f8a0f0a020102019c06f03e2135c01c8519005e11b42ad40258006215c2e18625026e19c45f585fd004a205c40e8b0508d2119c47887a505c629cc35783b502ae1bfc3e4803310d6036c4108ab68067000c3388beb102e23c453983b3076a189435788230e5e207417f84d7006613dc28b850d087a172c55484e309ca1ee40c7856701ae2e8a01ac03110be02ac43a82ff006a21ac2818a3f102e23c4095801110c900d6001820d047e02ac43a86710c4a135c0958865075a072c41888290ed61dcc40c812d16de263466b8c9304ee17a40448187045e07dc0a8827f00da09146b583468063000c42f80a510ea032c04782208047002441a885707b6217c011887501560294018836910ca000c1d6867d0b86189417f837303ea20343aa875d11160434084876d11e21e4409c835b045a1adc0b1853305ce1f1c233806b0da1008e42b885f106a014c42f883510ae00d402b82390046032a01ac0030c4a1ce401a8b490ea9015e00185c30c4a20d402b886f0222310c40b8beb0195015e15984d10066032a029c1c503d6033403e803480472fac411875f004500d600186710e721d5444588a911e2207454d80af0069012e26b80f10566014a023c0b909aa131c33182888057135c0154021800601bc01e8309023e02e426a8d0d013a073c11e802106f20602022c00307b60e541b380d5066e01ec0eb8bca807f047c05c828904d2198c544403983a6026a01acb8116de324c17340338006189433885fd004a263423288170aa623c454e402d8202087c08740258bfa2c02010c0330209007e2818363040621942fe8bee80330024011401197be000e0048002801710745134003800621ac00c800b003e0dec1b78869002220d4010814f007d0086037803d0a1e081417b82fb112a0b2c23688cb0aad007e005806f000606ac010802510be215c17f801f0032002c01e800310d606ac287820501221aa417b82fb09aa17a410483950c3e0b2c20b88cb0aae1194016886905d235543aa875b11521f5419b864b048216f41ae402d8032011400540258016006402280a6803f002c00c806f007a000c18e80a514461aa4434807903f6053c44a81e7040a071a005c85f000621ac43a800b10d2004400f8025005208a443a800b10d2000c435801f0022217c01288350622000c0d581b500ce314c0c1401f800621ac0058869002220d400c81ab006a03bc0da8067007e007c15c8129005a105c22e8058806b000c435800b10d2004443a801910be215c00b886504160a0c2fe82e9002a01fc3be87fd042e037c02d83e9072a0e840ea801f00f6011c620402583fa215a005c01900c2006443a8035001607c4032803901fa0b240f8822300c9002e01a80190016009418c8361087a0bb401c82fa804b002c01a81f1003206d401c85570096009201cc1b503e206ac05c82ef082e14c414f8356804b006417d82f700ae155a005c03503e2006410283170aae024c0f88019040a0c5c2ab829505ee0d9c04c809f036a24440058025007100d642f885705fe000c4358835006a140c39c803709de222c1f88655103a1a842f485fd03e500d642b8835006a000c11c801910d6217c0f5830f10ca05fc43780b9019617f41ce84f7036a155c040804b86c2115c025408180320c7c144805785da0d9c235843c8097000c0d5818b08a6045a01ac85f05fe0064001886b052a081417b839505920d9c432807b0cee030c5578b3b10de1d543ae848111521db445e87d106b20d6c15e81ff02ba279c27a84f701a5006600181ab009601bc00c8021829e008200cc4a1009602ac052837b10ae000c43580db10be0bfc00c803d09b6143c0e983690d5221bc43285e908e2015401a87550f420ca4249820f07e2066201ac3ad0eda00d40744041875a11c406d8d55101a1d543ae81130eda22f45c780e0803320d402584a1014a02ac42f800310d6215c17f8a030eaa1d6c3b6836910ca0eb433e8207003202040e6804108d20bac046404b809612840d581b500ce00fc094845d040609742eb85db010a015c41a81f101da025202bc04b09420d8c43281b50356019c0948063000621ac285887480a3041c02e404b90ae21d433884a110be000c43581b5016602dc43280e500a224fc45f804a80a30eb417f867100ae17f40b6895d04b6205c41184e5035222a43b688f10ebe04b4116815b036e0ca410b86cf015201445e881430e82087205bc8570ce2128405b812b0bfa1a74411875f061e012e0da885f05fe000c43581ab01b62084194886f041e135402581a7029a060a025c1b5124a09d40cf804b096902de42f8857000621ac41a80b70bfa1a7445f8a02816f03e40f640b3836a000c25081ab086e))) (q (ReplayFast.packedGroup 6 0x11bc01740138016003c00c805905d2217c0ee82190c86219417e8875072e19dc01285fd12ae23e412d89df00720674022400f803e002e0048011002a00f4037800f0016015402b831d0d52053c09882050aae11b403a804300960bc2005c011002a00f442f88571446004c015800b10de014405c82850511002e008802510ae217c00a8a23009a1d5445780290092002a00bc027029d003e00c801500de00f442b885f05fe092c104848b0026013435488650eaa1d7427b8cd1072e22a43b688bd0b96040c01d803f00360fc401680350caa01040078250802b006442f885710ea014c00b886505060ba42fe80150efa1ff443c83e90742009400e400380220d8421e82d1000500360108a288017002c006403380660032011c047004500160028c14809f013c011405b824a008a003c0070045005e00b800c80030004114405981de008a001c1cf0005015e0f3802280ab0004190405383fa003200ac0150019014626a8022809b3554006404b86da000a024c1710005007600e81750005011600e8d508087000444a404188ea003201fc245000500ee12180028073189c00140378092008a01ac005081900c600083d4805f1244006402d892a0032015c309000500a62098002804b170c00140218a060032009c0db001b21ac002c00d004a0012006c001094200aa002c001004621a442b8875005e00240008003004621a443a885709ae217c00682e90bfa170c05a8005014611fc467834d09ee05ac01488ff1116035c0b38d28800b0004011886910ea217c00689af10ca135c0ec8013000a061c0bd82b2800b000c00080230cd6199c2508309023e135c10988cb004200140aa881501c606fc40440058046001426b8161052e12b2010c0230cce001426b810f02d2042c0b0829104ce0982009c023000205ec1a6400d8002008c001885705fe21a443a84a1001a11fc1a6816b0612222c3f38031023e170c19181f910dd003600080230006001407c84d7004221a443a84a1001a004c0fb821f02a200b41848361087a16f408f826b10de187c2098031069a0a0c3358865037219dc1cb819504821fb42d340318002215c17f886910ea05ac014888b01ae03140e08322804b0094011402b80de008c28c809b005608140f78550805f02f407880f5005303ec44d4023803a20d2010c119160e078a00fc029003b007400cc00110d1004625080018012000c00c83090022007c00081f106f6018c42f83630046219418386770b8617f4010886f0826020c017886b0a0611c4350803312ee205c2cd80d9018e0fcc3b688c908d2070c2b3829a805f006400f802581ee135c10a4021823e00c200fc85f004620d4010801906c6080c43285fd0cee007c4378c0f10d620d44378111002200941ca82dd06ce0b541f68133005e0d8415f8517071500be001841300320d8c432830700ce00440138177051a00bc29584bb0f6e1dac3b9833f06b2090413b8a61029500be001801100320bec0e7844b016210e40cb810b15e2063424f8330804f000c21d8344804b004400c820306c6019c01286610cca198c13982950662010c0b0812904ca076c1f74025800600641b1801105ee0bd410282ef07ae2494099817707de0a341d1854b05b2085407f814a803f000c00c806700220c2408f80b9004a21ac01380cf0512073c00f82dd016211bc18a812e804f000c00880190612199433182730662133c1b6807716ad0096001801101720064184831f05e2199433182dd06622d5c26740118022008e03480188023000c010867100320d8c432885f060e00442e18831105220b43b988190faa04b464982030bfa09f407383768043018c00cc0090032008c42b885f004a009c017886b01b60084437803310ea0da443280030826170c041800b88e2036c17f8d55141e1d5427d85010f5a10d40054033800611c420985fd0a06142402a89e3167e1ebc3398675022a289a010c0030032215c0118025005e07c418480b909aa011c01881af05aa0082017c00303e20c2408f84d705e600bc0ac80ad026a06ba013c003004a07c418480ab10ea009c43580db0a0600c44378a390f4a2074095893f10c900c605c84d50aaa15f42748528804f000c184811f03e200bc11f8382804b000c42f82ff03e2029443a85c3019617f4012886b004e21bc209847105e60c3c4328677010600c44f184f909fe1b4c3e4800b0f6e1ebc3d9875f0ed61e8c3cf87d30faa25ac249820f13de044c37e816500660904122859d04da242416f843e8067000c19f87eb072a187c1ba85308017002c5a74031800611c42098137017a03740648153020e289c60987af0f66159c40c878f142a1a84376848d010d009e00183090172011c16a803a804b07c402540198012000c41a802310ae217c17f8019019a0094435803110ea00f40558d550eaa1d740e488a910de0a2406a8217004d00c60018835004a21ac00c885710be0bfc0118309006e140c05d84ef07f6013463987630fca1c6c23980d513de106c01f402590ae20d400c885f0046000c184811f10de104c05f873909fa1d541ca87ad18860d0425d40198006215c42f82ff106a008c18483db061e219400c886b0472280c0e487550eba21bc45489b901722a9c022828905e2198c139836d099e0ad402840198006029443a885700460c3c432885f05fe) (q (ReplayFast.packedGroup 2 0x4c0068001007a005c007800b0022000c009800d000201bc01e80670d5233440c08005006a086401b800700be151417b82e5009e00c2001c00f0022004c0068001005601bc01e831f00b6008c00182e500610036005800f0022004c42f836f03ba21d405e8021001a20743d2802b006621bc02880b9098e) (ReplayFast.packedGroup 0 0x4800f0022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2488235 : (runProg 6 (evenMask 217) (s2488235,get4 s2488235 0) p2488235).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h30 h36 h44 h48 h56 h58 h59 h60 h64 h84 h92 h94 h100 h122 h123 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u112 := (R (R (R Z4150 u48 48) u60 60) u124 124)
  have good : Claims4 f s2488235 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3829,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u1 Z827 1),Z1732,Z2770⟩,⟨(R u7 Z337 7),(R Z1044 u5 5),(R u121 Z2102 121),(R u57 Z3124 57)⟩,⟨Z487,(R u57 Z1242 57),Z2347,Z3388⟩,⟨Z656,(R u94 Z1542 94),(R Z2563 u58 58),Z3617⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3878,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z887 u20 20),(R u36 Z1828 36),(R u56 Z2807 56)⟩,⟨Z386,Z1083,Z2154,(R (R Z3183 u30 30) u58 58)⟩,⟨Z523,Z1288,(R u112 Z2371 112),Z3439⟩,⟨(R u7 Z713 7),Z1559,(R Z2615 u59 59),Z3707⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3999,(R u36 Z159 36),(R u36 Z159 36)⟩,Z917,(R u37 Z1906 37),(R u56 Z2863 56)⟩,⟨Z443,(R u7 Z1145 7),Z2205,(R (R Z3259 u123 123) u128 128)⟩,⟨(R (R Z570 u28 28) u44 44),Z1378,Z2420,Z3506⟩,⟨(R u71 Z749 71),Z1585,(R u36 Z2650 36),Z3749⟩⟩,⟨⟨⟨Z285,Z4056,Z285,Z285⟩,(R u84 Z1000 84),(R u101 Z1939 101),(R u121 Z2939 121)⟩,⟨Z467,Z1184,(R u37 Z2285 37),Z3333⟩,⟨Z605,Z1499,(R u57 Z2493 57),Z3572⟩,⟨(R u112 Z791 112),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u101 Z2742 101),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3837,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z851 65),Z1758,Z2786⟩,⟨(R u7 Z342 7),Z1054,Z2117,(R u121 Z3138 121)⟩,⟨Z496,(R u57 Z1250 57),(R Z2352 u48 48),Z3401⟩,⟨Z667,(R u94 Z1546 94),Z2568,Z3645⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,(R u65 Z63 65),(R u65 Z63 65)⟩,Z895,(R (R u36 Z1842 36) u44 44),(R u56 Z2815 56)⟩,⟨(R u1 Z398 1),(R Z1102 u30 30),(R Z2167 u122 122),(R (R Z3205 u122 122) u128 128)⟩,⟨Z531,(R (R Z1313 u30 30) u58 58),Z2380,Z3449⟩,⟨(R u7 Z720 7),Z1564,(R Z2620 u59 59),Z3713⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4009,(R u84 Z181 84),(R u84 Z181 84)⟩,(R (R Z940 u3 3) u20 20),(R u37 Z1912 37),(R (R u56 Z2881 56) u64 64)⟩,⟨Z450,(R u71 Z1158 71),(R Z2219 u123 123),Z3317⟩,⟨Z574,(R Z1388 u92 92),(R u112 Z2466 112),Z3525⟩,⟨Z761,Z1590,(R (R (R Z2694 u100 100) u120 120) u124 124),Z3754⟩⟩,⟨⟨⟨Z291,(R (R Z4076 u60 60) u124 124),Z291,Z291⟩,(R u84 Z1009 84),(R u56 (R u36 Z2030 36) 56),(R u121 Z2943 121)⟩,⟨Z473,(R u56 Z1197 56),(R u101 Z2304 101),Z3337⟩,⟨(R Z621 u5 5),(R u94 Z1530 94),(R u57 Z2506 57),Z3578⟩,⟨(R u112 Z799 112),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2753,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3861,(R u1 Z36 1),(R u1 Z36 1)⟩,Z869,Z1765,Z2798⟩,⟨(R u71 Z363 71),Z1067,(R (R Z2140 u44 44) u58 58),(R u121 Z3149 121)⟩,⟨Z503,(R u121 Z1268 121),(R u112 Z2359 112),Z3424⟩,⟨(R Z676 u30 30),(R u94 Z1551 94),(R Z2589 u122 122),Z3658⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3886,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z902 84),(R u37 Z1876 37),Z2843⟩,⟨(R u65 Z424 65),(R u94 Z1122 94),Z2188,(R (R Z3233 u59 59) u64 64)⟩,⟨(R Z541 u67 67),(R (R Z1338 u92 92) u122 122),Z2401,Z3469⟩,⟨(R u71 Z733 71),Z1569,Z2632,Z3719⟩⟩,⟨⟨⟨Z261,Z4017,Z261,Z261⟩,(R u84 Z948 84),Z1931,(R (R u56 Z2885 56) u64 64)⟩,⟨Z454,(R u71 Z1167 71),(R u112 Z2250 112),Z3322⟩,⟨Z583,(R (R Z1392 u92 92) u123 123),(R (R u112 Z2482 112) u128 128),Z3534⟩,⟨Z772,Z1597,(R u37 Z2716 37),Z3763⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R Z4155 u60 60) u124 124),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R (R u84 Z1020 84) u92 92),(R u57 Z2067 57),(R u57 Z3106 57)⟩,⟨Z479,(R u84 Z1209 84),(R u101 Z2320 101),Z3353⟩,⟨Z635,(R u94 Z1534 94),(R u121 Z2523 121),Z3593⟩,⟨(R u112 Z803 112),Z1712,Z2758,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3874,(R u1 Z40 1),(R u1 Z40 1)⟩,Z882,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R Z2802 u120 120)⟩,⟨(R u71 Z367 71),(R Z1075 u69 69),Z2144,Z3166⟩,⟨(R Z515 u3 3),(R u121 Z1276 121),(R u112 Z2367 112),Z3432⟩,⟨(R u94 Z697 94),Z1555,(R Z2593 u122 122),Z3666⟩⟩,⟨⟨⟨Z87,Z3963,Z87,Z87⟩,(R u84 Z906 84),(R u101 Z1892 101),(R (R Z2856 u103 103) u120 120)⟩,⟨(R u65 Z431 65),(R u7 Z1137 7),(R (R Z2194 u44 44) u59 59),Z3252⟩,⟨Z547,(R (R Z1364 u28 28) u59 59),(R u112 Z2411 112),Z3495⟩,⟨(R u71 Z742 71),Z1579,(R Z2645 u123 123),Z3733⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4034,(R Z269 u5 5),(R Z269 u5 5)⟩,Z961,(R u101 Z1935 101),(R u57 Z2926 57)⟩,⟨Z458,(R u71 Z1174 71),(R (R Z2273 u100 100) u124 124),Z3327⟩,⟨(R Z597 u92 92),(R Z1469 u30 30),(R (R u112 Z2486 112) u128 128),Z3566⟩,⟨(R Z783 u48 48),Z1605,(R u101 Z2732 101),Z3776⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1025,(R u57 Z2080 57),(R u57 Z3116 57)⟩,⟨Z483,(R u84 Z1225 84),Z2335,Z3382⟩,⟨(R Z651 u69 69),(R u94 Z1538 94),Z2541,Z3613⟩,⟨(R u1 Z814 1),(R u36 Z1726 36),(R u56 Z2766 56),Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3830,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u1 Z830 1),Z1755,Z2771⟩,⟨(R u7 Z339 7),(R Z1046 u5 5),(R u121 Z2106 121),(R u121 Z3132 121)⟩,⟨Z488,(R u57 Z1244 57),Z2348,Z3390⟩,⟨Z659,(R u94 Z1543 94),(R Z2565 u58 58),Z3618⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3879,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z891 84),(R u36 Z1830 36),(R u56 Z2808 56)⟩,⟨Z387,(R Z1097 u30 30),Z2161,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨Z525,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2372,Z3443⟩,⟨(R u7 Z714 7),Z1560,(R Z2616 u59 59),Z3708⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z4000,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,Z932,(R u37 Z1907 37),(R u56 Z2866 56)⟩,⟨Z444,(R u7 Z1146 7),Z2207,(R (R Z3260 u123 123) u128 128)⟩,⟨(R (R Z571 u28 28) u44 44),Z1379,(R Z2434 u103 103),Z3519⟩,⟨(R u71 Z751 71),Z1586,(R u56 (R u36 Z2653 36) 56),Z3750⟩⟩,⟨⟨⟨Z286,Z4057,Z286,Z286⟩,(R u84 Z1002 84),(R u101 Z1941 101),(R u121 Z2940 121)⟩,⟨Z469,(R u56 Z1186 56),(R u37 Z2287 37),Z3334⟩,⟨Z609,(R u94 Z1527 94),(R u57 Z2497 57),Z3574⟩,⟨(R u112 Z794 112),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u101 Z2745 101),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3840,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z853 65),(R (R Z1759 u97 97) u100 100),Z2788⟩,⟨(R u7 Z343 7),Z1056,Z2124,(R u121 Z3142 121)⟩,⟨Z497,(R u57 Z1251 57),(R Z2353 u48 48),Z3403⟩,⟨Z670,(R u94 Z1547 94),Z2574,Z3652⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,(R u65 Z64 65),(R u65 Z64 65)⟩,Z897,(R (R u36 Z1843 36) u44 44),Z2817⟩,⟨Z410,(R u94 Z1111 94),(R Z2168 u122 122),Z3211⟩,⟨Z535,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2382,Z3452⟩,⟨(R u7 Z722 7),Z1565,Z2621,Z3715⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4011,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z944 84),(R u37 Z1913 37),(R u56 Z2882 56)⟩,⟨Z451,(R u71 Z1161 71),(R Z2220 u123 123),Z3318⟩,⟨Z576,(R (R Z1389 u92 92) u123 123),(R u112 Z2468 112),Z3527⟩,⟨Z764,Z1591,Z2700,Z3755⟩⟩,⟨⟨⟨Z293,(R (R Z4137 u60 60) u124 124),Z293,Z293⟩,(R u84 Z1012 84),(R u112 Z2052 112),(R u121 Z2944 121)⟩,⟨Z476,(R u56 Z1198 56),(R u101 Z2307 101),Z3339⟩,⟨(R Z625 u5 5),(R u94 Z1531 94),(R Z2511 u33 33),Z3579⟩,⟨(R u112 Z800 112),(R u94 Z1634 94),(R u56 Z2754 56),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3866,(R u1 Z37 1),(R u1 Z37 1)⟩,Z871,(R u36 Z1773 36),Z2799⟩,⟨(R u71 Z364 71),(R Z1070 u69 69),(R (R Z2141 u44 44) u58 58),(R u121 Z3150 121)⟩,⟨Z509,(R u121 Z1270 121),Z2361,Z3425⟩,⟨(R Z678 u30 30),(R u94 Z1552 94),Z2590,Z3661⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3943,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z903 84),(R u37 Z1885 37),Z2847⟩,⟨(R u65 Z427 65),Z1125,(R (R Z2191 u44 44) u59 59),(R (R Z3234 u59 59) u64 64)⟩,⟨(R Z544 u67 67),Z1341,(R (R Z2404 u39 39) u48 48),Z3472⟩,⟨(R u71 Z736 71),Z1571,(R Z2641 u123 123),Z3721⟩⟩,⟨⟨⟨Z264,Z4025,Z264,Z264⟩,(R u84 Z950 84),(R u101 Z1932 101),(R u57 Z2923 57)⟩,⟨Z455,(R u71 Z1169 71),Z2253,Z3324⟩,⟨(R Z593 u92 92),(R Z1393 u123 123),(R u112 Z2483 112),Z3545⟩,⟨Z775,Z1598,(R u37 Z2719 37),Z3769⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z4159 u60 60) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R u84 Z1021 84) u92 92),(R u57 Z2070 57),(R u57 Z3110 57)⟩,⟨Z480,(R u84 Z1213 84),(R u101 Z2322 101),Z3372⟩,⟨(R Z646 u69 69),(R u94 Z1535 94),(R u121 Z2525 121),Z3596⟩,⟨(R u112 Z804 112),(R u36 Z1723 36),Z2762,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3875,(R u1 Z41 1),(R u1 Z41 1)⟩,Z883,(R u36 Z1822 36),(R Z2803 u120 120)⟩,⟨(R u71 Z368 71),Z1076,Z2148,(R (R Z3179 u58 58) u64 64)⟩,⟨(R Z519 u3 3),(R u121 Z1277 121),(R u112 Z2368 112),Z3433⟩,⟨Z700,Z1556,Z2594,Z3670⟩⟩,⟨⟨⟨Z141,Z3972,Z141,Z141⟩,Z909,(R u101 Z1901 101),(R (R Z2857 u103 103) u120 120)⟩,⟨Z436,(R u7 Z1139 7),(R (R Z2195 u44 44) u59 59),Z3253⟩,⟨(R Z567 u28 28),(R (R Z1365 u28 28) u59 59),(R u112 Z2414 112),Z3500⟩,⟨(R u71 Z745 71),Z1580,(R Z2646 u123 123),Z3737⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4042,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z969 u67 67),(R u101 Z1936 101),(R u57 Z2927 57)⟩,⟨Z459,(R u71 Z1175 71),Z2276,Z3328⟩,⟨(R Z598 u92 92),(R Z1470 u30 30),(R (R u112 Z2487 112) u128 128),Z3568⟩,⟨Z785,Z1606,(R u101 Z2736 101),Z3778⟩⟩,⟨⟨Z334,Z1028,(R u121 Z2093 121),(R u57 Z3117 57)⟩,⟨Z484,(R Z1232 u120 120),Z2336,Z3384⟩,⟨Z652,(R u94 Z1539 94),Z2548,Z3614⟩,⟨(R u1 Z817 1),(R u36 Z1727 36),(R u56 Z2767 56),Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3833,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u65 Z840 65),Z1756,Z2773⟩,⟨(R u7 Z340 7),(R Z1049 u5 5),(R u121 Z2109 121),(R u121 Z3136 121)⟩,⟨Z491,(R u57 Z1245 57),Z2349,Z3395⟩,⟨Z663,(R u94 Z1544 94),(R Z2566 u58 58),Z3619⟩⟩,⟨⟨⟨Z61,Z3880,Z61,Z61⟩,(R u84 Z892 84),(R (R u36 Z1839 36) u44 44),(R u56 Z2811 56)⟩,⟨(R u1 Z389 1),(R Z1098 u30 30),(R Z2164 u122 122),(R u94 Z3193 94)⟩,⟨Z526,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2373,Z3445⟩,⟨(R u7 Z716 7),Z1562,(R Z2618 u59 59),Z3710⟩⟩,⟨⟨⟨Z178,Z4001,Z178,Z178⟩,Z935,(R u37 Z1909 37),(R u56 Z2869 56)⟩,⟨Z446,(R u7 Z1148 7),Z2214,(R (R Z3262 u123 123) u128 128)⟩,⟨(R (R Z572 u28 28) u44 44),Z1381,(R u112 Z2462 112),Z3521⟩,⟨Z758,Z1588,(R u56 (R u36 Z2659 36) 56),Z3752⟩⟩,⟨⟨⟨Z287,(R (R Z4062 u60 60) u124 124),Z287,Z287⟩,(R u84 Z1003 84),Z2011,(R u121 Z2941 121)⟩,⟨Z470,(R u56 Z1191 56),(R u37 Z2291 37),Z3335⟩,⟨Z611,(R u94 Z1528 94),(R u57 Z2499 57),Z3575⟩,⟨Z795,(R (R Z1630 u30 30) u64 64),(R u101 Z2746 101),Z3786⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3841,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z859,(R (R Z1760 u97 97) u100 100),Z2796⟩,⟨Z360,Z1058,Z2135,(R u121 Z3143 121)⟩,⟨Z499,(R u57 Z1253 57),(R u112 Z2356 112),Z3410⟩,⟨(R Z673 u30 30),(R u94 Z1548 94),Z2579,Z3654⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3884,(R u65 Z65 65),(R u65 Z65 65)⟩,Z899,(R (R u36 Z1844 36) u44 44),Z2824⟩,⟨(R u65 Z415 65),(R u94 Z1117 94),(R Z2169 u122 122),Z3231⟩,⟨Z538,(R u94 Z1320 94),Z2394,Z3456⟩,⟨(R u7 Z723 7),Z1566,Z2627,Z3716⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),(R (R Z4014 u60 60) u124 124),(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,(R u84 Z945 84),(R u37 Z1914 37),(R (R u56 Z2883 56) u64 64)⟩,⟨Z452,(R u71 Z1163 71),(R Z2221 u123 123),Z3319⟩,⟨Z577,(R (R Z1390 u92 92) u123 123),(R u112 Z2472 112),Z3528⟩,⟨Z769,Z1592,(R u37 Z2703 37),Z3756⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4141,(R Z295 u69 69),(R Z295 u69 69)⟩,(R (R u84 Z1017 84) u92 92),(R (R (R Z2060 u100 100) u103 103) u120 120),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z477,(R u56 Z1202 56),(R u101 Z2313 101),Z3351⟩,⟨Z631,(R u94 Z1532 94),(R u121 Z2516 121),Z3589⟩,⟨Z801,(R u94 Z1635 94),(R u56 Z2755 56),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3868,(R u1 Z38 1),(R u1 Z38 1)⟩,Z873,(R (R (R Z1791 u3 3) u33 33) u39 39),(R Z2800 u120 120)⟩,⟨(R u71 Z365 71),(R Z1072 u69 69),(R Z2142 u58 58),Z3155⟩,⟨Z512,(R u121 Z1271 121),Z2362,Z3427⟩,⟨(R u94 Z690 94),Z1553,(R Z2591 u122 122),Z3663⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3957 u60 60) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z904 84),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2850⟩,⟨(R u65 Z428 65),Z1129,(R Z2192 u44 44),(R (R Z3236 u59 59) u64 64)⟩,⟨(R Z545 u67 67),Z1358,(R (R Z2406 u39 39) u48 48),Z3488⟩,⟨(R u71 Z739 71),Z1572,(R Z2642 u123 123),Z3722⟩⟩,⟨⟨⟨Z267,Z4026,Z267,Z267⟩,(R u84 Z952 84),(R u101 Z1933 101),(R u57 Z2924 57)⟩,⟨Z456,(R u71 Z1171 71),(R u112 Z2256 112),Z3325⟩,⟨(R Z595 u92 92),Z1447,(R (R u112 Z2484 112) u128 128),Z3563⟩,⟨(R Z780 u48 48),Z1600,Z2722,Z3774⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z4165 u60 60) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R u84 Z1022 84) u92 92),(R u57 Z2074 57),(R u57 Z3111 57)⟩,⟨Z481,(R u84 Z1219 84),Z2325,Z3373⟩,⟨(R Z647 u69 69),(R u94 Z1536 94),(R u121 Z2529 121),Z3609⟩,⟨Z805,(R u36 Z1724 36),(R u56 Z2764 56),Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3876,(R u1 Z42 1),(R u1 Z42 1)⟩,Z884,(R u36 Z1824 36),(R Z2805 u120 120)⟩,⟨(R u71 Z369 71),Z1077,Z2150,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨Z520,(R u121 Z1279 121),(R u112 Z2369 112),Z3434⟩,⟨(R u7 Z707 7),Z1557,Z2607,Z3674⟩⟩,⟨⟨⟨(R u36 Z154 36),(R (R Z3977 u60 60) u124 124),(R u36 Z154 36),(R u36 Z154 36)⟩,Z910,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u56 Z2860 56)⟩,⟨Z440,(R u7 Z1141 7),(R Z2196 u59 59),Z3257⟩,⟨(R Z568 u44 44),(R (R Z1366 u28 28) u59 59),(R u112 Z2415 112),Z3501⟩,⟨(R u71 Z746 71),Z1583,Z2647,Z3743⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4044,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u84 Z997 84),(R u101 Z1937 101),(R u57 Z2928 57)⟩,⟨Z460,Z1177,(R u37 Z2278 37),Z3331⟩,⟨Z599,(R Z1472 u30 30),Z2488,Z3569⟩,⟨(R u112 Z788 112),Z1614,(R u101 Z2738 101),Z3780⟩⟩,⟨⟨(R u7 Z335 7),Z1032,(R u121 Z2096 121),(R u57 Z3118 57)⟩,⟨Z485,Z1235,Z2339,Z3385⟩,⟨Z653,(R u94 Z1540 94),Z2551,Z3615⟩,⟨(R u1 Z821 1),(R u36 Z1728 36),(R u56 Z2768 56),Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3835,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z847 65),Z1757,Z2784⟩,⟨(R u7 Z341 7),Z1051,(R Z2112 u97 97),(R u121 Z3137 121)⟩,⟨Z493,(R u57 Z1248 57),(R Z2351 u48 48),Z3397⟩,⟨Z665,(R u94 Z1545 94),(R Z2567 u58 58),Z3620⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u84 Z894 84),(R u36 Z1841 36),(R u56 Z2813 56)⟩,⟨(R u1 Z392 1),(R Z1100 u30 30),(R Z2166 u122 122),(R u94 Z3204 94)⟩,⟨Z529,(R (R Z1312 u28 28) u58 58),Z2374,Z3446⟩,⟨(R u7 Z719 7),Z1563,(R Z2619 u59 59),Z3712⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4008,(R u84 Z179 84),(R u84 Z179 84)⟩,(R (R Z938 u3 3) u20 20),(R u37 Z1910 37),(R (R u56 Z2880 56) u64 64)⟩,⟨Z447,(R u7 Z1149 7),(R Z2217 u123 123),(R Z3263 u123 123)⟩,⟨Z573,Z1384,(R u112 Z2465 112),Z3524⟩,⟨Z759,Z1589,(R u84 Z2677 84),Z3753⟩⟩,⟨⟨⟨Z288,Z4070,Z288,Z288⟩,(R u84 Z1006 84),(R u56 (R u36 Z2023 36) 56),(R u121 Z2942 121)⟩,⟨Z472,Z1196,Z2299,Z3336⟩,⟨Z618,(R u94 Z1529 94),(R u57 Z2503 57),Z3577⟩,⟨(R u112 Z797 112),(R (R Z1631 u28 28) u64 64),Z2748,Z3787⟩⟩⟩,⟨⟨⟨⟨Z35,Z3854,Z35,Z35⟩,Z864,(R (R Z1761 u97 97) u100 100),Z2797⟩,⟨(R u71 Z361 71),Z1060,(R (R Z2138 u44 44) u58 58),(R u121 Z3144 121)⟩,⟨Z500,(R u121 Z1265 121),(R u112 Z2358 112),Z3412⟩,⟨(R Z675 u30 30),(R u94 Z1550 94),(R Z2588 u122 122),Z3656⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3885,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z901 84),(R u37 Z1875 37),(R Z2832 u39 39)⟩,⟨(R u65 Z418 65),(R u94 Z1120 94),Z2170,(R (R Z3232 u59 59) u64 64)⟩,⟨(R Z540 u67 67),(R u94 Z1331 94),Z2398,Z3458⟩,⟨(R u7 Z725 7),Z1568,Z2630,Z3718⟩⟩,⟨⟨⟨Z247,Z4016,Z247,Z247⟩,(R u84 Z947 84),(R u37 Z1915 37),(R (R u56 Z2884 56) u64 64)⟩,⟨Z453,(R u71 Z1165 71),(R Z2222 u123 123),Z3321⟩,⟨Z581,(R (R Z1391 u92 92) u123 123),(R u112 Z2474 112),Z3531⟩,⟨Z770,Z1594,(R u37 Z2710 37),Z3757⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z4144 u60 60) u124 124),(R Z297 u69 69),(R Z297 u69 69)⟩,(R (R u84 Z1018 84) u92 92),Z2064,Z3105⟩,⟨Z478,(R Z1203 u20 20),(R u101 Z2317 101),Z3352⟩,⟨Z632,(R u94 Z1533 94),(R u121 Z2519 121),Z3591⟩,⟨(R u112 Z802 112),(R (R Z1657 u92 92) u128 128),(R u56 Z2757 56),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3873,(R u1 Z39 1),(R u1 Z39 1)⟩,Z881,(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R Z2801 u120 120)⟩,⟨(R u71 Z366 71),(R Z1073 u69 69),(R (R Z2143 u44 44) u58 58),Z3158⟩,⟨(R Z514 u3 3),(R u121 Z1274 121),(R u112 Z2366 112),Z3428⟩,⟨(R u94 Z695 94),Z1554,(R Z2592 u122 122),Z3665⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3961,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z905 84),(R u101 Z1891 101),(R (R Z2855 u103 103) u120 120)⟩,⟨(R u65 Z430 65),(R u7 Z1135 7),(R (R Z2193 u44 44) u59 59),(R Z3237 u59 59)⟩,⟨Z546,(R (R Z1363 u28 28) u59 59),(R u112 Z2409 112),Z3491⟩,⟨(R u71 Z740 71),Z1577,(R Z2644 u123 123),Z3724⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z4031 u60 60) u124 124),(R Z268 u5 5),(R Z268 u5 5)⟩,Z958,(R u101 Z1934 101),(R u57 Z2925 57)⟩,⟨Z457,(R u71 Z1172 71),(R u112 Z2262 112),Z3326⟩,⟨(R Z596 u92 92),(R Z1468 u30 30),(R (R u112 Z2485 112) u128 128),Z3564⟩,⟨(R Z782 u48 48),Z1603,(R u101 Z2729 101),Z3775⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z4166 u60 60) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1023,(R u57 Z2076 57),(R u57 Z3112 57)⟩,⟨Z482,(R u84 Z1220 84),Z2329,Z3380⟩,⟨(R Z649 u69 69),(R u94 Z1537 94),(R u121 Z2532 121),Z3610⟩,⟨Z811,(R u36 Z1725 36),(R u56 Z2765 56),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3877,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z885 u20 20),(R u36 Z1825 36),Z2806⟩,⟨(R u71 Z370 71),Z1080,Z2152,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨Z522,(R u121 Z1280 121),(R u112 Z2370 112),Z3437⟩,⟨(R u7 Z710 7),Z1558,Z2610,Z3677⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3979,(R u36 Z156 36),(R u36 Z156 36)⟩,Z915,Z1905,(R u56 Z2862 56)⟩,⟨Z441,(R u7 Z1143 7),Z2200,(R (R Z3258 u123 123) u128 128)⟩,⟨(R (R Z569 u28 28) u44 44),(R Z1367 u59 59),(R u112 Z2418 112),Z3505⟩,⟨(R u71 Z748 71),Z1584,(R u56 Z2648 56),Z3746⟩⟩,⟨⟨⟨Z284,(R (R Z4047 u60 60) u124 124),Z284,Z284⟩,(R u84 Z999 84),(R u101 Z1938 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨Z462,Z1182,(R u37 Z2284 37),Z3332⟩,⟨Z602,(R u94 Z1475 94),(R u57 Z2490 57),Z3570⟩,⟨Z790,(R (R Z1627 u28 28) u30 30),(R u101 Z2740 101),Z3782⟩⟩,⟨⟨(R u7 Z336 7),Z1041,(R u121 Z2100 121),(R u57 Z3123 57)⟩,⟨Z486,(R u57 Z1239 57),Z2346,Z3386⟩,⟨Z654,(R u94 Z1541 94),(R Z2562 u58 58),Z3616⟩,⟨(R u1 Z823 1),Z1729,(R u56 Z2769 56),Z3828⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2488235 ok2488235)
