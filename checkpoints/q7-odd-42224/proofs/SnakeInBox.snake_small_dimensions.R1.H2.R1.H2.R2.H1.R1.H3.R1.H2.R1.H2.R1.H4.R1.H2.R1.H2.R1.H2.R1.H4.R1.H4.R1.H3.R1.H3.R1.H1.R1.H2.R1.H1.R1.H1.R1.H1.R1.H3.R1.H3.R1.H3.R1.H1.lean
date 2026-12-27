import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2471599 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15302295652) (lf 155653) (lf 155653)) (lf 127005338443943) (lf 8707854109071898083468) (lf 132507057823917)) (node (node (lf 1302673) (lf 139653278580836) (lf 1302673) (lf 1302673)) (lf 16040583343) (lf 9076798001593970114710) (lf 1040503)) (node (lf 396334361072533512) (lf 106115288604825) (lf 140202699579551) (lf 3227927)) (node (lf 35736342700049) (lf 15369576645) (lf 9076870068535266394278) (lf 11543969816))) (node (node (node (lf 4630585349) (lf 109964048269376) (lf 4630585349) (lf 4630585349)) (lf 468400752277372936) (lf 62127843385361) (lf 110621361574202983892762670)) (node (lf 2951695242168969035784) (lf 132503030849705) (lf 15101272265) (lf 7315628093)) (node (lf 120407194820755) (lf 1564735) (lf 123710025179297) (lf 3342661)) (node (lf 123708011454621) (lf 3837319128084159971396) (lf 62129454227529) (lf 12080873500))) (node (node (node (lf 40133852209157) (lf 16107724912) (lf 40133852209157) (lf 40133852209157)) (lf 1342130966160039970) (lf 8855446076609906966672) (lf 508967238281003088)) (node (lf 1812127763) (lf 12148170915) (lf 9224371956933029675162) (lf 9445881518900173848766)) (node (lf 120957017759884) (lf 1144019320927797406) (lf 7181492323) (lf 3211615)) (node (lf 1351717) (lf 8560226109437932765320) (lf 132506789159081) (lf 105564391079976))) (node (node (node (lf 1207006482650996740) (lf 15435874383) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 3288719399) (lf 14765719762) (lf 9445818463007429755056)) (node (lf 100615582834835) (lf 135802505322647) (lf 69825498701915) (lf 3326211)) (node (lf 14966579355) (lf 1153027620231119024) (lf 486445941139210276) (lf 1409159)) (node (lf 99517413499013) (lf 1925315) (lf 15772442795) (lf 1409103)))) (node (node (node (node (lf 1106053) (lf 12886392896) (lf 1106053) (lf 1106053)) (lf 127005875364007) (lf 778319) (lf 1067481769849749676)) (node (lf 1433735) (lf 62125695688745) (lf 5973401673) (lf 8523800663)) (node (lf 119309428072601) (lf 864792845495894168) (lf 53332690051153) (lf 3211559)) (node (lf 87046200935750735069642768) (lf 13758931077) (lf 9076870067985174806694) (lf 13087473688))) (node (node (node (lf 11074084997) (lf 123158187999296) (lf 11074084997) (lf 11074084997)) (lf 128104447402149) (lf 101553901350691461298487312) (lf 140203907735783)) (node (lf 10805715081) (lf 132503030833321) (lf 1794139) (lf 7248511036)) (node (lf 51129237069845) (lf 69823350956079) (lf 123709622460577) (lf 3162443)) (node (lf 123708011454609) (lf 3837319128084159954952) (lf 7584161833) (lf 109961632350236))) (node (node (node (lf 40134926082057) (lf 117661166649416) (lf 40134926082057) (lf 40134926082057)) (lf 128654538801323) (lf 1522266157846519826) (lf 132507192107241)) (node (lf 12013756563) (lf 101716973740197) (lf 6241869853) (lf 141304358772929)) (node (lf 2080595991) (lf 35738289143840) (lf 15369789603) (lf 3342687)) (node (lf 95119098552483) (lf 647245) (lf 1080992019110232232) (lf 13892911144))) (node (node (node (lf 112711552966797) (lf 17046683727) (lf 112711552966797) (lf 112711552966797)) (lf 4228243495) (lf 1761367) (lf 2056439)) (node (lf 100615985488019) (lf 9076626847213796245654) (lf 69825364451415) (lf 3326221)) (node (lf 8191210140627843104918) (lf 1153027619828400288) (lf 128108474179749) (lf 1597575)) (node (lf 8412526040113757855906) (lf 5436448837) (lf 62129722712165) (lf 15302230116)))) (node (node (node (node (lf 1204359) (lf 1695926) (lf 1204359) (lf 1204359)) (lf 8486322024707295297670) (lf 1827023) (lf 62129856929839)) (node (lf 927837191354318982) (lf 62125695639569) (lf 53332287234073) (lf 17114783927)) (node (lf 972878684850667656) (lf 34088887402522) (lf 436900847076180048) (lf 3195179)) (node (lf 106113677910169) (lf 56630687899719) (lf 57731273498697) (lf 117657945423896))) (node (node (node (lf 13221798021) (lf 139650862661696) (lf 13221798021) (lf 13221798021)) (lf 128104984289445) (lf 132505178579089) (lf 140203773485231)) (node (lf 14027071633) (lf 106114751733905) (lf 14967087323) (lf 69826908110910)) (node (lf 3394471143134332141580) (lf 106115691372719) (lf 9445746397716005191840) (lf 3293515)) (node (lf 2617548835) (lf 119311039013063) (lf 128108608659657) (lf 123155772080156))) (node (node (node (lf 92919001325701) (lf 131954818023496) (lf 92919001325701) (lf 92919001325701)) (lf 130303739076749) (lf 14698602707) (lf 132507057856689)) (node (lf 15944596496389) (lf 12148162724) (lf 12839366271999406604316) (lf 141303352131776)) (node (lf 6375858207) (lf 106115691389105) (lf 8634112179769926238370) (lf 3285391)) (node (lf 125905692565667) (lf 1486246157188972620) (lf 7315742819) (lf 126455112319016))) (node (node (node (lf 253969) (lf 126458199326806) (lf 253969) (lf 253969)) (lf 11879702695) (lf 4353827965996922093590) (lf 2056419)) (node (lf 6715326495144419672198) (lf 101717107974313) (lf 123710025195735) (lf 3260687)) (node (lf 53328528793625) (lf 1859779) (lf 1062975421309026468) (lf 14362402902)) (node (lf 1368103) (lf 7315497029) (lf 62129722662989) (lf 1491124)))) (node (node (node (node (lf 1597603) (lf 15436529766) (lf 1597603) (lf 1597603)) (lf 26940786663433) (lf 62127843418185) (lf 69826438324327)) (node (lf 5435957257) (lf 97318524526761) (lf 14564384969) (lf 1144050110474928310)) (node (lf 1946378259) (lf 4362575901) (lf 123710025212113) (lf 3350935)) (node (lf 106113677893785) (lf 7896134315035445444742) (lf 7047274569) (lf 131951596797976))) (node (node (node (lf 1368199) (lf 14362894422) (lf 1368199) (lf 1368199)) (lf 8560081976655523119240) (lf 132506252353681) (lf 9372022478413690945710)) (node (lf 1543675923) (lf 1466419) (lf 16846151899) (lf 9445881521099734106334)) (node (lf 87971467575436) (lf 140200686117023) (lf 1859683) (lf 3260753)) (node (lf 15235063971) (lf 128107668906181) (lf 128108608430249) (lf 139648446742556))) (node (node (node (lf 110512261243017) (lf 15033172047) (lf 110512261243017) (lf 110512261243017)) (lf 1062946280693907596) (lf 14564352197) (lf 9445818464107210014896)) (node (lf 47830433718291) (lf 101717107859607) (lf 15101304989) (lf 3227907)) (node (lf 12819112095) (lf 106115288670369) (lf 486445941139456068) (lf 3219847)) (node (lf 125905692598437) (lf 1925325) (lf 15906726115) (lf 1491116))) (node (node (node (lf 647199) (lf 131956428636256) (lf 647199) (lf 647199)) (lf 12819226795) (lf 8191327264458147414166) (lf 1859763)) (node (lf 1253401) (lf 101717107875993) (lf 123710025162911) (lf 3227925)) (node (lf 53328528777241) (lf 1459208065542299652) (lf 4353927054535982596134) (lf 16107233392)) (node (lf 1324114368627269666) (lf 14832738501) (lf 132507057873125) (lf 1474639))))) (node (node (node (node (node (lf 286725) (lf 15436513382) (lf 286725) (lf 286725)) (lf 127005875314855) (lf 1695823) (lf 132507057627309)) (node (node (lf 1433745) (lf 131956831289446) (lf 1433745) (lf 1433745)) (lf 8781505959783715651750) (lf 1777753) (lf 974951)) (node (lf 88520954929289) (lf 864792845495992488) (lf 8265145767599913156766) (lf 3277079)) (node (lf 53328528744465) (lf 13490495621) (lf 8781695141208057757862) (lf 12080840728))) (node (node (node (lf 2483200005) (lf 12885549120) (lf 2483200005) (lf 2483200005)) (lf 468400752277356552) (lf 62128917192721) (lf 132507192090855)) (node (lf 10805715085) (lf 132504104607919) (lf 15101272217) (lf 884828)) (node (lf 119857371906203) (lf 4362592303) (lf 123710025113761) (lf 3211591)) (node (lf 106113677861009) (lf 3837283095438648967176) (lf 7047258185) (lf 12215091228))) (node (node (node (lf 22541666230281) (lf 17047249022) (lf 22541666230281) (lf 22541666230281)) (lf 96218878664867) (lf 1728595) (lf 508967238281003056)) (node (lf 5570224147) (lf 12148170899) (lf 1810525) (lf 9408965512754617893054)) (node (lf 1302559) (lf 1581121) (lf 6913024035) (lf 3244383)) (node (lf 55528088969251) (lf 8560262138234951729288) (lf 1080992019110461640) (lf 13087604776))) (node (node (node (lf 1207006483456303108) (lf 15436734566) (lf 1207006483456303108) (lf 1207006483456303108)) (lf 4228259887) (lf 14497235140) (lf 811091)) (node (lf 118207768879251) (lf 7010591510958326464662) (lf 69825498701911) (lf 3350935)) (node (lf 12819095703) (lf 1153027620231119008) (lf 130307497681093) (lf 1474695)) (node (lf 125906229502117) (lf 1925339) (lf 16846250155) (lf 1695916)))) (node (node (node (node (lf 1204357) (lf 1597622) (lf 1204357) (lf 1204357)) (lf 6715398561535624495238) (lf 909391) (lf 1957999)) (node (lf 1433759) (lf 62126769446959) (lf 48934106505241) (lf 7986798679)) (node (lf 828750302635278472) (lf 864792845361676440) (lf 53332690051105) (lf 3227943)) (node (lf 88521357631641) (lf 15369543813) (lf 1908841) (lf 109961363914776))) (node (node (node (lf 13221568645) (lf 125357211287616) (lf 13221568645) (lf 13221568645)) (lf 97318121824393) (lf 123709085556937) (lf 132507192058031)) (node (lf 11879456905) (lf 106114751766673) (lf 6376104027) (lf 7248511036)) (node (lf 51129505521685) (lf 69823350956063) (lf 141302345441441) (lf 3195211)) (node (lf 7084274890716363292816) (lf 114912455614661) (lf 62129453998121) (lf 10469629980))) (node (node (node (lf 9740205152083120300036) (lf 123158724870216) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 128654538793122) (lf 1761491) (lf 141303419363561)) (node (lf 14161240211) (lf 101167217918116) (lf 6510321741) (lf 141303419248833)) (node (lf 4228112411) (lf 292768064666468384) (lf 15772475619) (lf 3309933)) (node (lf 99517145063587) (lf 876621) (lf 1080992018976014504) (lf 117659019165736))) (node (node (node (lf 918820095555379332) (lf 17047347326) (lf 918820095555379332) (lf 918820095555379332)) (lf 7449468967) (lf 52232641372183) (lf 2023651)) (node (lf 118208171532435) (lf 9076653869361651826838) (lf 69825364418591) (lf 3162383)) (node (lf 1318945) (lf 1614019) (lf 1062977070778040516) (lf 13422878792)) (node (lf 8412490009117514285188) (lf 6241787981) (lf 7584194667) (lf 15436447846)))) (node (node (node (node (lf 1335431) (lf 14362787926) (lf 1335431) (lf 1335431)) (lf 1384489) (lf 1958095) (lf 69826572574823)) (node (lf 1187857) (lf 62126769446929) (lf 6510288921) (lf 16577781975)) (node (lf 7969822190145161576584) (lf 34088887336986) (lf 436900847076180000) (lf 3309867)) (node (lf 123705863954585) (lf 1468220762757857351) (lf 7584161895) (lf 123155503644696))) (node (node (node (lf 882795696314450053) (lf 13423370312) (lf 882795696314450053) (lf 882795696314450053)) (lf 128104447385737) (lf 132506252353737) (lf 140203773452463)) (node (lf 14027202705) (lf 132504104607913) (lf 14832853203) (lf 69826907979838)) (node (lf 121506840682651) (lf 106115691372703) (lf 9445746397716005126304) (lf 3342667)) (node (lf 2886000675) (lf 119311039013061) (lf 128108608659625) (lf 125354795368476))) (node (node (node (lf 110511187370117) (lf 139651399532616) (lf 110511187370117) (lf 110511187370117)) (lf 792728653582860428) (lf 14430134419) (lf 141303419347153)) (node (lf 1243008891726479364) (lf 12349513892) (lf 15101305051) (lf 3162371)) (node (lf 3468267126628559306774) (lf 141300197744825) (lf 1876069) (lf 3309935)) (node (lf 125906229436579) (lf 1695949) (lf 7315742763) (lf 131952670539816))) (node (node (node (lf 385041) (lf 139652339056726) (lf 385041) (lf 385041)) (lf 12819243183) (lf 4353854988144777674774) (lf 2056403)) (node (lf 7895918115861830975622) (lf 101717107974297) (lf 140202833862875) (lf 3293455)) (node (lf 53330676293663) (lf 1613893) (lf 1062977070777794724) (lf 15033491552)) (node (lf 56627600613411) (lf 7315628109) (lf 7584194637) (lf 12886376512)))) (node (node (node (node (lf 873787397950718084) (lf 16107618416) (lf 873787397950718084) (lf 873787397950718084)) (lf 26940786647049) (lf 62128917192781) (lf 69826438291503)) (node (lf 3288604689) (lf 106114751783085) (lf 14564384921) (lf 17114816747)) (node (lf 87421711769747) (lf 532541) (lf 141302345490653) (lf 3178821)) (node (lf 123705863938201) (lf 8486430125394151096454) (lf 7047274537) (lf 139648178307096))) (node (node (node (lf 1630343) (lf 15033983072) (lf 1630343) (lf 1630343)) (lf 8560118005452542083208) (lf 8855446076609906966728) (lf 1974385)) (node (lf 1812111379) (lf 417827) (lf 14967070875) (lf 9445881521099734106302)) (node (lf 990879889489084556) (lf 140200551833775) (lf 6913040483) (lf 3342673)) (node (lf 11476983971) (lf 128107668971721) (lf 132506789388489) (lf 11544100904))) (node (node (node (lf 6198790635083801870468) (lf 15034081376) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1062946280693858444) (lf 14832787653) (lf 8892402629997261095088)) (node (lf 47830836387863) (lf 105015642841255) (lf 14832738461) (lf 3252619)) (node (lf 14966595743) (lf 141300197695665) (lf 486445941139456036) (lf 10201653272)) (node (lf 99517145063557) (lf 1794255) (lf 15906726059) (lf 12886310976))) (node (node (node (lf 647215) (lf 139653010145376) (lf 647215) (lf 647215)) (lf 16040452267) (lf 9076798002144061571222) (lf 1728691)) (node (lf 396334361072549908) (lf 106115288703145) (lf 140202833862815) (lf 3277077)) (node (lf 35736342732817) (lf 1459221259950268420) (lf 4353900032388126785574) (lf 17046757502)) (node (lf 100616656707747) (lf 15906480325) (lf 132507057873069) (lf 1695924))))) (node (node (node (node (node (lf 286739) (lf 16107602032) (lf 286739) (lf 286739)) (lf 100617059360931) (lf 663631) (lf 130307497500845)) (node (node (lf 1695889) (lf 139653412798566) (lf 1695889) (lf 1695889)) (lf 1450033) (lf 6510288983) (lf 974935)) (node (lf 119307817394327) (lf 864792845495992472) (lf 9371954918371161129118) (lf 3178785)) (node (lf 53330676293657) (lf 125907571875973) (lf 9076843046387410583718) (lf 12215058456))) (node (node (node (lf 4630683653) (lf 13893107776) (lf 4630683653) (lf 4630683653)) (lf 97318121824421) (lf 101553310987325458780586000) (lf 140203907735787)) (node (lf 11879456909) (lf 106114751766697) (lf 14564270233) (lf 884796)) (node (lf 119857371898002) (lf 4362592287) (lf 141302345474257) (lf 3227975)) (node (lf 123705863905425) (lf 3837319124235667931144) (lf 7047258153) (lf 105563585773596))) (node (node (node (lf 40133852274697) (lf 13422420040) (lf 40133852274697) (lf 40133852274697)) (lf 129204361732267) (lf 6107619411) (lf 508967238012370992)) (node (lf 5570256915) (lf 12282388643) (lf 6510321755) (lf 141304358904033)) (node (lf 4228128799) (lf 35738356162593) (lf 15504023779) (lf 3277151)) (node (lf 55528088969221) (lf 8560262142083443769480) (lf 1080992019110461608) (lf 109962437656616))) (node (node (node (lf 95118293082253) (lf 16107044943) (lf 95118293082253) (lf 95118293082253)) (lf 7449485359) (lf 14765670596) (lf 811059)) (node (lf 100615985504407) (lf 9076653869361651925158) (lf 53332690001951) (lf 3227913)) (node (lf 14966579351) (lf 1153027620231053472) (lf 125909316706469) (lf 1491079)) (node (lf 125905692565637) (lf 1053962173398220994) (lf 9224444023324234498218) (lf 14362706006)))) (node (node (node (node (lf 1335429) (lf 13423263816) (lf 1335429) (lf 1335429)) (lf 8486285992611741450374) (lf 1712335) (lf 62129856929895)) (node (lf 1695903) (lf 35737416572945) (lf 5973401625) (lf 17114783975)) (node (lf 972865490711134344) (lf 4228358195) (lf 53332689952801) (lf 3309863)) (node (lf 106113677910173) (lf 8412634141899923931268) (lf 62129454243941) (lf 10201194520))) (node (node (node (lf 11074117765) (lf 126456722931776) (lf 11074117765) (lf 11074117765)) (lf 101716168335497) (lf 132505178579145) (lf 140203907735727)) (node (lf 14026940553) (lf 132504104607917) (lf 6241869907) (lf 2089087)) (node (lf 51131384602653) (lf 8523341871) (lf 9445746397716005191888) (lf 3244363)) (node (lf 8265006124671624741008) (lf 119310502125765) (lf 7047028777) (lf 13892812828))) (node (node (node (lf 84122371432581) (lf 125357748158536) (lf 84122371432581) (lf 84122371432581)) (lf 95119232770189) (lf 1794259) (lf 132507192074449)) (node (lf 945853788618670227) (lf 12349513906) (lf 6510321693) (lf 141304291786976)) (node (lf 4228112407) (lf 35738289045536) (lf 15504007331) (lf 3211631)) (node (lf 125905424130211) (lf 745551) (lf 1925227) (lf 123156577386536))) (node (node (node (lf 918828891648401540) (lf 123159664394326) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449600047) (lf 4353854988144777773126) (lf 2023635)) (node (lf 118209782145171) (lf 9076653868811560468630) (lf 105784551419033653416149022) (lf 3211535)) (node (lf 35736342749213) (lf 1630403) (lf 1062977070778040484) (lf 1105999)) (node (lf 8412526037914533249156) (lf 7315529805) (lf 7315742821) (lf 16107536496)))) (node (node (node (node (lf 1335443) (lf 15033876576) (lf 1335443) (lf 1335443)) (lf 26940786663461) (lf 1712209) (lf 62129856897071)) (node (lf 2214731785) (lf 11216124826914795094032) (lf 5973286937) (lf 16577781943)) (node (lf 972878685320454280) (lf 32988704620570) (lf 436900846807679008) (lf 3178801)) (node (lf 123708011454623) (lf 1468229559387799623) (lf 62129454243913) (lf 125354526933016))) (node (node (node (lf 1122439) (lf 1597519) (lf 1122439) (lf 1122439)) (lf 6789194545579406164104) (lf 123709085524113) (lf 8855513644349823500462)) (node (lf 7674638256168252833928) (lf 132503030800529) (lf 14832853147) (lf 140204578693311)) (node (lf 121506572230797) (lf 140200686117047) (lf 9445746397715736690848) (lf 3178833)) (node (lf 11208532131) (lf 128107132035269) (lf 132506789404873) (lf 126454307012636))) (node (node (node (lf 92919001391241) (lf 14362001487) (lf 92919001391241) (lf 92919001391241)) (lf 1062946280693907620) (lf 14698569875) (lf 141303419117745)) (node (lf 1237015) (lf 105015777091751) (lf 14832853149) (lf 3187075)) (node (lf 10805829787) (lf 141300197744817) (lf 59930162520101) (lf 3252619)) (node (lf 99517413531813) (lf 1679555) (lf 495455339820105770) (lf 139649252048936))) (node (node (node (lf 647185) (lf 125359358771296) (lf 647185) (lf 647185)) (lf 16040468655) (lf 122610110881991) (lf 2056371)) (node (lf 7896026205551489900678) (lf 106115288719529) (lf 123710025195679) (lf 3326223)) (node (lf 18143888220177) (lf 55530505183301) (lf 1892455) (lf 15301927012)) (node (lf 56628003282983) (lf 14027432133) (lf 7315693645) (lf 1597620)))) (node (node (node (node (lf 1089541) (lf 17047142526) (lf 1089541) (lf 1089541)) (lf 468400752277372964) (lf 62128917192777) (lf 110620845065368920025317422)) (node (lf 5436088337) (lf 132503030849709) (lf 123709622509769) (lf 17114816731)) (node (lf 120407194837147) (lf 499741) (lf 123710025212065) (lf 3195205)) (node (lf 106113677893777) (lf 8486466157489704943750) (lf 57731273269289) (lf 92369446043676))) (node (node (node (lf 1122313) (lf 15302418532) (lf 1122313) (lf 1122313)) (lf 8560118009301034123400) (lf 8265082710607389065360) (lf 62129856946257)) (node (lf 3422724115) (lf 417811) (lf 14698569883) (lf 9445881521099733975230)) (node (lf 120957017759898) (lf 140200551833759) (lf 7181475939) (lf 3342675)) (node (lf 12013887651) (lf 8560262142083443769540) (lf 132506789388457) (lf 12080971816))) (node (node (node (lf 7379382255801213173892) (lf 15301640271) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1433647) (lf 14832836805) (lf 9445818464107209818288)) (node (lf 1252017190694215698) (lf 105015642841239) (lf 1826911) (lf 3260675)) (node (lf 10671579287) (lf 141300197695649) (lf 468429893160960036) (lf 10470088732)) (node (lf 125906229469349) (lf 1925327) (lf 16040943843) (lf 1597612))) (node (node (node (lf 1216014783430770704) (lf 126459138850916) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 12819226791) (lf 9076770979996205891734) (lf 1126035161941164210)) (node (lf 396330512580509704) (lf 106115288703129) (lf 140202699612375) (lf 3326229)) (node (lf 53328528777233) (lf 13758963909) (lf 4353927054535982366758) (lf 85772107743256)) (node (lf 127004935774371) (lf 13758931085) (lf 130307900350637) (lf 14362771542))))) (node (node (node (node (node (lf 141839281831940) (lf 17047126142) (lf 141839281831940) (lf 141839281831940)) (lf 127005875298467) (lf 647239) (lf 1080994218402152652)) (node (node (lf 1302663) (lf 139654083887216) (lf 1302663) (lf 1302663)) (lf 35737416622121) (lf 53332287348761) (lf 8523800679)) (node (lf 119307280507017) (lf 833265998702641304) (lf 1843297) (lf 3178789)) (node (lf 53330676293649) (lf 15369609413) (lf 9076870068535266164902) (lf 105563317338136))) (node (node (node (lf 4630814725) (lf 117660629778496) (lf 4630814725) (lf 4630814725)) (lf 92919941079177) (lf 101553901283135817486237712) (lf 132507192090799)) (node (lf 14026940557) (lf 97318390276241) (lf 1008925627905540248) (lf 753724)) (node (lf 1286173) (lf 8523358271) (lf 141302345474209) (lf 3342663)) (node (lf 123708011454617) (lf 3837319128084159971336) (lf 7584161865) (lf 13087506460))) (node (node (node (lf 40134926016521) (lf 13893173320) (lf 40134926016521) (lf 40134926016521)) (lf 129204227498147) (lf 5839151123) (lf 508966138500743216)) (node (lf 10403111059) (lf 12282388627) (lf 53332555816989) (lf 141304358904001)) (node (lf 6375612447) (lf 35738289143856) (lf 15772459235) (lf 3318163)) (node (lf 1315106069256880132) (lf 8560262142083443753096) (lf 1049465172316979368) (lf 11274936360))) (node (node (node (lf 95118293049477) (lf 16107823216) (lf 95118293049477) (lf 95118293049477)) (lf 7449468971) (lf 14765719748) (lf 64877763379250)) (node (lf 118209782161559) (lf 9076653869361651925142) (lf 69825498701855) (lf 3178765)) (node (lf 14966841503) (lf 9445602264933327044768) (lf 130307766132933) (lf 12886007872)) (node (lf 125906229436549) (lf 1679437) (lf 1941613) (lf 15033794656)))) (node (node (node (node (lf 1597573) (lf 1491023) (lf 1597573) (lf 1597573)) (lf 8486322021408760414342) (lf 1695943) (lf 69826572574827)) (node (lf 1695919) (lf 62126769446953) (lf 6510288969) (lf 17114783959)) (node (lf 972878685320454294) (lf 4228358187) (lf 53332555735073) (lf 3326247)) (node (lf 123705863954589) (lf 1630279) (lf 7047274597) (lf 13892780056))) (node (node (node (lf 13221601413) (lf 131954281152576) (lf 13221601413) (lf 13221601413)) (lf 97318121808009) (lf 132506252353741) (lf 140203773485287)) (node (lf 11879587985) (lf 132503030833297) (lf 6241869851) (lf 69826908110942)) (node (lf 51131384569877) (lf 8523341855) (lf 8302034753247350751392) (lf 3260747)) (node (lf 1335331) (lf 110514274869385) (lf 132506789404901) (lf 117658213859356))) (node (node (node (lf 92918464454789) (lf 126457259802696) (lf 92918464454789) (lf 92918464454789)) (lf 97318390243469) (lf 1728659) (lf 141303419347177)) (node (lf 15944596496403) (lf 101167217918116) (lf 6241755165) (lf 141304291655872)) (node (lf 6375596055) (lf 35738154827808) (lf 15772442787) (lf 3260783)) (node (lf 99517413499043) (lf 876623) (lf 7449976939) (lf 125355600674856))) (node (node (node (lf 918828892453732493) (lf 125358687682646) (lf 918828892453732493) (lf 918828892453732493)) (lf 11879702699) (lf 4353854988144777773078) (lf 2023603)) (node (lf 118209782210711) (lf 106115288719541) (lf 105785658223678075989245982) (lf 3244303)) (node (lf 35736342749209) (lf 1728707) (lf 1044961022799544484) (lf 1695879)) (node (lf 8412526040113757855876) (lf 6241755205) (lf 7584194661) (lf 17047060606)))) (node (node (node (node (lf 1597587) (lf 15302312036) (lf 1597587) (lf 1597587)) (lf 22542605918217) (lf 53331750395977) (lf 69826572574767)) (node (lf 3288473609) (lf 11216124835161333678096) (lf 15101272279) (lf 16577650871)) (node (lf 1269787) (lf 34088216248346) (lf 436899747296051232) (lf 3309873)) (node (lf 88521223381137) (lf 127008023060679) (lf 62129454243881) (lf 126454038577176))) (node (node (node (lf 1237127) (lf 1695939) (lf 1237127) (lf 1237127)) (lf 8560118009301034123428) (lf 132505178546321) (lf 9372026984762365821102)) (node (lf 1204243) (lf 132504104607889) (lf 14967070931) (lf 140203773386943)) (node (lf 121506840682637) (lf 140200686117039) (lf 9445746396616225063072) (lf 3211601)) (node (lf 11476967587) (lf 114912455598217) (lf 132506789404841) (lf 131951865233436))) (node (node (node (lf 110512261177481) (lf 14362992726) (lf 110512261177481) (lf 110512261177481)) (lf 8707655931444491223180) (lf 14832836819) (lf 9445818464107210014928)) (node (lf 17044108140563) (lf 105015777091735) (lf 15101305037) (lf 3195139)) (node (lf 10805829783) (lf 141300197744801) (lf 59930162274341) (lf 3187075)) (node (lf 95119098552453) (lf 1794253) (lf 16040960235) (lf 1474732))) (node (node (node (lf 385055) (lf 126458870415456) (lf 385055) (lf 385055)) (lf 11745452199) (lf 9076798002144061571270) (lf 1859795)) (node (lf 7896026205551422750854) (lf 106115288719513) (lf 140202833862871) (lf 3195157)) (node (lf 35736342732825) (lf 55530236715013) (lf 4353927054535982596166) (lf 15436144742)) (node (lf 1324083581899038754) (lf 14832771277) (lf 13429734148749317144652) (lf 13423247432)))) (node (node (node (node (lf 1409359877) (lf 13087801408) (lf 1409359877) (lf 1409359877)) (lf 468396903785332744) (lf 53331750363153) (lf 110621361578709332567638062)) (node (lf 5436219409) (lf 106114751783081) (lf 119311441666201) (lf 139654822969562)) (node (lf 120407060603027) (lf 4362575901) (lf 123710025179345) (lf 3227973)) (node (lf 123705863938193) (lf 1646665) (lf 7584161893) (lf 11544002588))) (node (node (node (lf 22541666164741) (lf 15436636262) (lf 22541666164741) (lf 22541666164741)) (lf 8560118009301034107016) (lf 8855378520966094717072) (lf 62129856946225)) (node (lf 5570207763) (lf 12282405043) (lf 16846119067) (lf 9445881521099197104318)) (node (lf 120956816408716) (lf 1144019871287591070) (lf 6778806307) (lf 3277149)) (node (lf 8338730055520019054755) (lf 7969930299079227113608) (lf 128108474212521) (lf 12215189544))) (node (node (node (lf 7379454313395251101828) (lf 15302516836) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3288719403) (lf 120960776290500) (lf 9445818464106941382832)) (node (lf 1252047977422446610) (lf 105015642742935) (lf 53332690034775) (lf 3285391)) (node (lf 12819095707) (lf 869299194036617376) (lf 486444291670442020) (lf 11275395112)) (node (lf 125905424130181) (lf 1794243) (lf 16040943787) (lf 13423181896))) (node (node (node (lf 1187975) (lf 131956697071716) (lf 1187975) (lf 1187975)) (lf 16040452263) (lf 9076798002144061472918) (lf 2023543)) (node (lf 396334361072549896) (lf 101716973658265) (lf 140202699612319) (lf 3211543)) (node (lf 53330676293661) (lf 125907840344261) (lf 9076870068535266394310) (lf 92369177608216)) (node (lf 100617059377319) (lf 15906611405) (lf 132507057823949) (lf 15033860192))))))
set_option maxRecDepth 524288 in
private def p2471599 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24ba36bc7590dad1bce3ac871c8ddf1d6437b46eb8eae1baa224c73d08910f4639883d080fb1bcc03e46eb8dd601f236ec6ef00f9001e36e80068dc31b84003491b85f2246a4dec9bd13851cae205872a936b17044da4053894a014a4a0c58f128124fe1b6893e92330b0448949118b7a2462478c2f511e1223e2d1888e8c3f102c30f4427880a109a30ec40b0c391886205862089df102427744ed881213b2212c405084910a62028428915b0b04488405f806a017a02dc03500b5017601a805c887f103421f443d881a10f2220c40d088110ee206843a81e700dc07940f7806e03da07ac03701e909de13b88ac841b00e41064635882618d2105c0390415084601c82108a0b1044282438d86d60e3231bc4130c6d22761b8889c8aa30dc42a845038822140a1cec36d07390e661b683988c73104c31c420f8072083a1cdc36d073524f6208893c81e300dc07849fb866a1b1c1b349f98c2614ec2bc49f78d260e5c2bf46f18de201f236bc6d7000d27d6027823493e7184c35849f1848e0952139c0af04e527be2a481be93db03b417349eb855e0a7404849e9848e06fa395c3d10c3a1cac3ac874c93cf137423b49e5806e00e43bd869105d9278e33b86730bc927862f786a293bf0fdc1ff865c93bb18042b949db89d613a446649d98a9215c2382c07d0dd61d5c38249d78c0207642b949d58d62182c32c4341810602041a0447f8c5e1aea23cc4790cda11fa378c7510de1250e3148943135d274e340881c93a31b2c1b449cb8c0619724e1c9c31395273e2da86290cbd273626186a692370b9c17280e51235272e32f866107fe175c1f249c98642182c35844b3896612c423b49c781aa11ba4e2c33306620242458c8b10b5a16643e849c386d60db41de48b191621f12477c2b111dd270619d833d012126fe07381128d83015405a46bf8d8219a435f49bd8826103432f49bb883a191a4dcc5bb0ad526de2a289ae936b0ad44d9c0570479137e22284df08d91b4e3ab86d3000d1c7e3aa871e9363035423846e58eaa1b924d7c68d0c5215fa479c2f511e526b623284670896129a4d5c4cd0d4d26a617d82d28e671ccc1e849a78cda117a116c2e7045a0bb24d2c44b093211824d1c4d90942119a4d0c41f074d056617482e704fa05624cfc31b0d4d26761718227059d266e15f82d093330b3c4cbc67b08c5265633482e4932300f44c8499386e6179c2b8499183e208824c7c3910af52636155829b0121262e24889788ddb1bb403e49898722261e29d8576930b0584092498381c603324c0c20305c925fe0bf834e92fb078c168497b8b5e15b24bcc41d0a2d25de07682e892eb0c644ba472d8e5a0f424bac177069125ce29d855892e3039c23e495f818e257a4b7c049020125b6092813c92d716cc2b64969820608d24b3c5c10cc125960fd82e48e7f0e1c2b8472f8e7e1b7e1e886df0e5d258e339837d0932117a4b0c2770376092a4afc15d02492576024849501f90e161c2856e92b716ac20e83a692b3039c17449258b6608da0f7c689124907a60f4800d03dd255e0d182b106020d9a4aac5ef0d49254e0ef823a92a30e1c22f494f8a8a0e042d8856e929b077c1c5856e9297188c2a5857e929303940484947854202424a2c5f90a8e15aa029c05307060f0a4a1c6710d751ca615b82a301211b5636a872907a1250629d855a927f0e742dc8398842f085c0d881f6927b058425d850492770e9404c83a0927309fc13a823c926f130c2324935870215aa499c6130c8124c62a4856c925f1cac1e8492d83ba0b3a495c2bf059924a634882e6924f112c230492589c61aca491c6970ff9248633b8460923f0cdc19c8090923b08f40da823e923707fc04849198552076411f49178f9e23f43e849158a8a15aa489c1cf05a124460e782ca921f0754154823e921b080c11d490b872e1a4c23e49098f2e23f43ca4907870215ba482c82d11fa20aa481c1fb058a0ba2480c8fd105923fe19a86910d7523f629d858f0ab923ee00d836b06da0f0a47cc2bf059523ce0ff88f3066223de33782ea91eb07ec16282e284e709cc0acc159012123ce19882e291e30a7c0ff823c91df0a7c04848ed889a1182475c3810ae123a633b846291cf0c7c35548e5854a075417d823491c7238c15282a9105d238e3ed82b30fd91c463ac871091c30bfc18087f291bf19dc22f48dd886614da46dc44f01992366159865891af20042dd880491ab1f1442685bd10a1234e252811091a30bf417f87c0919f19bc16648cd80fa0f4437687590e55232e1b98462919319dc22c856e918f136423048c5889611f2461c2c3059903c60ae80c701e123062718512917f05dc1a748bd89ba1aba45dc44b08f522e62468848916f112c23b48b58bce1a92459c44f08c122c62cd884e8e4f130c35146f58e4e1b8e03e86e30de922be2668512915b06ec10848ab855a0d92454c60103c615b2453c25b04b206dc12548a5830a0d22451c06504b522860bf8348913f0bec1b0489d8372154236dc00700fa1b5c3ac86ec8db3001c36d86d89137001c1e886d90eaa1cb244cc31b0d490a5603e82950dd61d5c38a489783aa078c2e3489583aa0b2a449c19f031e0242448c1a106c9223e2c785a5109e080c3e2488d8b6e080c11e43e187c2006a263c4c709be144a445c48509261e42444c38108bd) (ReplayFast.packedGroup 6 0x228e2d788a2961f096c12985fb04952c260ce8b08961b188c2a589f69617188c2a585809613063404849b78a8a18040ec856c813316bc4db40958132025428a411d823a1302583c39108d92c1615486589607060c07f45878c52250c4d785870a9a09f41054b018cda118a57fc4c50d4d2bf635386a507e613143964afb851a061c1a74af984fe1afa57bc38108cd2bd6194832b11992bce1b9846495d7165c575428b85161a9230bc6170c1e2332578c02b006208ea577c5db04952bb60f8857c95d3011c2108ae895d718543224ae98b2a2b9e1c883a695cb16343438613130d27e62c689f895c7078c56149898d12184c4c44ae1858a1a5410382ec95bf07041684add883a145256dc6630aed2b662a5867c95af118c015811095ab0e0c2314ad3872215da2d5c41d0b561912568c2b106d128261478a08959f07440f283e095870b3c4cc82c305822b0a566c5450b092b2e33d8460959312642314ac780920ea2562c2d10cf20b0c160857115870e2c1b5494782e60d2215ac2b5128d2b061c9871d0e591bd62bc857703ea1bd41c94abf89a613cc2984abd807e0344080494985ee271417282e70412252255dc2bf05e60ba255cc445088e226a4e5c2c5058e0daa36dc0db01b21b6a218c2af0862272a55bc38111d215ba55ac68909c61aba559c5ef11312ac61568368955f0a3c45f4aad8c161aba42cc8591199228e2a288a885570aac4514a9180862a440804835857620d2555c2650e552aa629e8558954f198c2bd41c78da6071a308c2890c212a96312869b0d7129e620584070a72151453c88608a7f1cb429f86d895470a1c19483468e231c443764aa18d2a153410385808e2f17ac35242978dda01f436b8717052e29f254fc0df01fd2a7631786c28e970c6c3f945f78bee0f443a54a9b851a2a660c0834e952f21fc43a86c511011cbe02483a489a31cbc2684a9580920e9a549c5f30d452a46148809d0c8d2a3e20284090a212a3616187a69517078c3ec4a89880a102c3204a6b8a7e29aa543c7e111992a1642e88cc94770c841a4445188a219f238ac2ef06d228ec1b147078e2a0a5a0e3c707038d2a0e33a82d09503060436e4a7f807e07141114a7d844606c41104a7b83f20882308c6110c8529e6341857694ef1a4415f8a7585de0cd41734175808605d40804a7390ce00640078017003529c61478a6f830a0d3a536c28f0fb529ae0e1855a94d30afc17782ca94cf053407d4a5d80862972450c31911412996024821e94c70b0c1684a61857e0bbc1664a5f85a20b4c15f830894bb06040804a5b880a102c3224a57830a295a52cc36f06e219f252bc40508121452013c03f004e088a52ac87503c61f9a529c16f14a30c941a44a4f850e0c8c1a347418e8213b2526ca4b137203ea1a6c28d03020d32523c183148d26e60a789b8949705140a386b29493102c20486ae948f010c14884230141291627389b894870cb430b86b0947b1f2451e4a4183c20b4a51fc3270d6528f60078019002e1d3a51dc3330e5128e630986870d5d28de2f4853d0ab528d6174835305d926e619786b286ff0dfc4dc4a3386fe16c42b54a318a72156a517c55b043a14e40f88580945b0c9c4ba4a2b86d20d8c199898c945307c406a82ec9407209450149ff801e27fa513c4270daa1cd2512c32703dd28163fd8a049447175c31a4a21830a05dc3d84a1f9022006400780170f4d28760f182ca943709d431a4a19864e0d1a50bc41f082e283a50ac38f074127ce34389f2942707c410f4a11837219f2507c4e109ce2332506c0431417060c0804a09809216ac1114a07807e087a500c00f1401281600c8017001e1daa501c019002e003c3b6461d80fa1d4c30e4a01802e00643a349ff8032005c3ab495b809212444ad49fd8e8a13b24e1c4070dea0e524bcc68d0c5e15fa49fc8750b4a1f32497c15d018e03da45cc67308c10a2e14585eb1199222e152830106bd181e1c580310c0e096a436c81509261e12421c88b10da12343c948418f361254429483f907e22e43c5483f891212543c8483d8926123c3c5483b88f211ec349839a9073151c33e40b587fe0fec232404f809e02d241bc53d0ccd20d629f866690671f3c2f787d2903f19cc231480b8cf611922c1c5830cd6161a3fac36b08c91f76017806a8f87123c4bc401b8ef2006a3c4c77310151d6e3ad87888f4f1d943fa476d8ece1f723b5c7630f851d763b887a68eb31ddc3ac47578eba1d5a3aac7750ea91d463bd87508e9f1d7c3a747478ec21d1a39ec76b0e791da6207893e87cb1dbc1f247198eda1c621b6c03b06d909de01c8276873b103c1ce4399881e0e621cdc40f07351ce63b78738872b101c1ca4393880e0e4a1f2c76907c9006600c83e4801f003c1f24017802e0f9200dc8410035202e41d801a8f131e2400d47f59016006a3eec81f00351f0e3fa801a8f4f20e400d4759907e006a3abc7a700351d5641e801a8ea3210c00d474f8f86006a3a3c7dd00351cf6419801a8e7320dc00d4719906a006a1efc3df00350db61b6801a86df0dbc00d43d587aa006a1b5c36b00350dc61b8801a8dc31c64370470f8e321c3a37ec7190df91ba638c86e887a31d1c1e8407d8e8e01f2003c751000d1cc63a8874e8e4b1d4439c470b8eaa1c2a380c7550e011be63aa86f88e3b1d5439246f78eb2)) (q (ReplayFast.packedGroup 6 0x28c036424d89c21abc31e851083f31b5c38481f8826f0eec16940eb87ea119a065c0eb0fb2032c0b5819903421d944088b09031a1ca41a8835d026e09343f881c105f607840f181cf0f7e205c3d3844f08ca1a941b985e711fa09441da424d8382097440a84a90fe20bec0f181cf0f7e205c3d3886d0b4a1a642f386a1052e09342898517082a1974305862d0c5620744e98819142e14ec56085768d3315841b98b3e826f1fc409b82d08c4f19d459b45e38716202a1ddc7d903c2178a1a8c3510fe10ed643687850cba19641da8467077626b2128c62b1031032e3f884a90d321f6407582ad0282019403482ab0eca204416881e3039e09443d3811b023e032c0488a1f08ca11843138b5907660ee432d469981d604f22f1c2ab05990d6e0e982d086a7202c16842ab85822a32126c5f504990a5e2f6824d9516205a107c6b304da1aba075c7f101d604de16082c3055503ae26187f109b22e7c09b86c7103a083c56389d3102a18ec1a182cd05a20bf417d835b0f0a21b43df86a30952179c3ec81e3039e205c3d385f501d609642f1824c81d7136440a8a45173e173426187651022203c03281350122236c06a80eb102607bc271832d0a2611bc0c184451199093622780b70b4a20744e98a450fb207042e687651022203c2f0824d0cfa04e408d809101260d4c40c869911fa14ec1b9846309322034024837704462c4414b4353901e15d4349881303de2ad4196861c868301f43a9420f973e189c151808b158e04dc26a87f109862e8c17e82fb06a60d043c287bf026a12a435187d90bce0914141825503e206d410781c10592078c3d3881711b6169407a821f161a2e96024880c97470b4c16688c3058204943d3802d02712b1e09b87f106ba0d4616688c305820aae25487a6826f2e7c261876510220aac0c68b09026e1ca41a0c6a30bce2e8c3ec42ab89b220545cf87f109861d9440883410d3618941a882fd10da2e941b2891f0d46179c3ec86590cba0aac20a84370a22225c26e868d0d710d461b48363056e247a1a0c34111561f621a0c4db09b21fc4261876510220d0439482ad056e0d440af82d3027200b403643418642274c40a881d06d20bf417d878510da1efc35185e703de1ac4409860b0896196432e83b508c60eec1a0843c876b10542c58373076a2b1c4064ba5855a1f625d1c24504b12e862fc856c973f136c26a8a1e9123179c39344a9801a1f643f882ad03c2019c12d8253161e0b4c4d485e70c02180c2fd827905fa1efc40b8a1f095222441ae8727028122462d287850fb20784156801d101e2244455881510da05ac53586a30986132c168880b06e60e0c554880d113601245918b9d817203fa5cdc4a311652e6607f81010172037a5cbc6f10e06037a5cac5f509961aaa5c9cb1f0d4a1a9c2fa84c511991c1617b82e683131c140c44b4988c22d241fc4b918cee15aa5c7c8e90ad52e3649a8b8b870212944744b898b3e19125c3c30100aa042a5c2c0431605181e1c48606970301145c0403b807200ec2c14b83881e104c2c1428b85260a2a303c02f0c0d2e0624889a0942f102450b46178816185a4edc40913b5283e2048a0e95b71a2c56d4ac188122b024dbc5af136d161e346858696ff21a44664b7d90ca23325bdc7ab119905665a3815893ff16cc4ff4b6185ea2d82575c31d135526261448aea8b1b16344c449438d1a250a4f8c5fd13e127d615389f4966f1b1c59b4b438d222d0a4b8c69712e125ee2a2897a94671514519437f8bfe0dfa4c1c453130525de34b897696af1a5c5ab4b0d8b6a2c324bcc54b12f128063f18a008fbb0ff43ee476980761da21cec03b07390e6e01d839a93e307444f84b7190d6003c5b84b7983b60b3a5bbcb1301ed2dd6054805e96e70e042314b7190d6006400b875096df2d6c3fe4b6d8b2a0e4456dcadb08e12dae335856c96d3080c34a8acc93eb075c4fa4b678d2e2cb2560c4e309c22b025b2c2c5058e1daa566c5b315992d8e1b983a096c323c40ff829f16c200a411b439980760e625b0c08300ba23c25afc0ab00ba08ea5aec67b08ed2d6e3098ab483fb15340fe858096b30f641f0838d167d2d5e22980ed0901263e20f85148b23164429d898e95fb2c7c57e4b55883e0ea25a9c37506ee226a0b1c2e902c60b925a8c02b04692d3e16380f282cf1aec35c81670a052d362278b4b0cf60b3a5a5c1cb03b60dba5a4c4db09aa003a1fcc46308c20fe41c64b47806e00e41744b45863a1e920bcc179099a145a5a1c1ff06760b925a0c237005208f24b2c2c512c92cfe2278464954f2a9c2384b2d818e2cb259ec68706522cee30d86b09673077c11f4b37866e18b435d4b358bde14ec2c6855a93f31a1c4fc4b3385861db2598c059047d2cbe02b823e965b05740794b2b894a119a594c4f30d3a1af2593c2c5040e0ba2592c2c506d902ae11b80ab047525de163897693ff15140ef81cd06da16123d6c7ad13fd23de147834685c723dc1714b238092124408044518d3a1a3c2284b2185860bf416648dd8942237258fc5ed0d4914fe29e853e85d70c04158829f138a024407282ea963b03844694b1b81ce1a5c24d88c49633132435349498d2a2522369c6d30e360de2486c2f912192c5e17c80e502252c560b28502962704540ab811096230994130857887470ea41d184890729) (q (ReplayFast.packedGroup 6 0x24f45ab4ba3859e076c1fc4ad78a9a2e8a014c02900620f02344c689100d29d6073849b16362b5c1b6494d8cf2253453a4bbf872a0e925dec69b0d3a00625ddc39716352ee6056865a973717f42b84acd85f2080c5cd8acc976f0be40874acd959a27141744bb585f2080c17142eb84060baa23fc69b08fd2ece10182eb047907961c581e50ae12ec612582588323068c0c88090960b16dc5824baf8d3a13f435c4bad8c5e003a5d5c2b5111918ce3198b5e97531a744964ba785aa1b0a5d1c2070b092e7e5a384a90825013602681149737014417c820305c60ba45928273021525362d9894c970701440884aab8b9e2aaa5afc5890ed216025a4c5b70c52160a2a5c62f0a961622592c679040616145a089c4958b1a6c41c4a9988c20eb42324a9187de0e8253ac203138a2b32518c1ff012128ae496856e93d709ec12449c5858e2c92075c0eb0a6d27061c58462935f003c00b80190eb9263600b800f00321e224a4c3f109961a8a065c0cb1035250e2138510925b0e2c1c383e51253005c00c836a923f005c00c800f0eb1246e2a4867c8ae70e1c30285728713136c1c448ef8896125c463489381aa03fa435c5b5135d218e1c1846690bf126442dc44b16e5211e01b803905c520960a680fe902315140ec856e8ff707c43f1c32105c51f2607f80d511891e3e4a1862905aa160a22dc67708b615c23b7c517095613ba39fc28f069d1a6645a856c8527112c149405b80b61a6239cc05b16911ca602d88ee852f016c14b42eb80b60baa38ac05b12910ad602d82b48ca3016c38a464f80b628aa007c05b001d005e02d80168ad3016c4c6401980b6006225ac05b138909ce02d82728953016c4e0447980b6247a209c05b1235104602d89ea82b3016c0ac440f80b61ca2048c05b0121103602d889288071514300893487bb04e40a084b502490e261c4846687b716cc2a289ff129a2d7a059c0ad016608f21e9c4b90cf90a4e24c8888837b144c1f5851481eb0a4c54c40c9863a1a9a036c49b1585016e328831b10221fec036885f057e016c3e4808585e224b2036c9550379016e3fd81bd00da016c1ed83dd07a6032418e87e30f5a1cfc042885f0bde03d2042c06d0ff603243f1873f07a60f6c1ee831d0f5a016c04285e701eb1a8c26180f502a7019c09f408580da1fec3f1873f010903d639c82c105a103260de86a50fc601b42f7885f1462179c3fd80858ede2b12036c06d0ff606f404289e110bd023625482d0810b0b0c042406d8ff60b0c06481bd0016016c2d483db07ba0f4c26186a1011a1eb4036897d10be0b0c22782d108ca07041b98560811b130c161805b011a133418f885b104a113c2308b9b11b6298424b80f4819306f435287e30bde217c3fd82c312f9023e2f984cf0d55016e02d81bd07b60234092895f01921fec5908825051e0c6c1a38321064e204443582f31251016e1ed808d024a0324047805b10bd023e3fd808592fa1f8a02dc05b10d6023c04683db024a0054064895f037a16a4109840f082617bc4aa831b0ff6209416881c1166a156c43185390d1a162453a820a80b702341ed8125010a084c005805b019202dc0918127037a16a43c78411022e103c20686810ff61f8c4be885f0bde29ac35184c305a2070451b825106e60fbc23c8a9102a61b641bb88470ad20f020a9c1bd1486100c39686dd095626e4525832f02a511e601280070df6034a208c78f081e1044241864f091a03c423c4b67863e2aba5acc2e516ce0b8a59bc44b08c52b1e0e981e710cf113c1b7460981aa11ca0decac7082610340de88670c12196c59b87e310b61e3c14282ad104a2cfe18d8a6e966f06f4433840d0826182432d86570d8a21ac3658825050a28640de8867081a104c30486570d960c6c4124b09857e0bcc1674ac7958e2042572c0e105d12b1e3fd89a1857e2682546c1f5044128c60f281d10e71182630487fa92270c8445246099022194418d86a709860afc3f1856987a60b4448986090ad1268617982cc8ad31194230856900620ee41c6485786360d1a328c65110211cfe0e781e10e7119464128a610ff5193e20784110906123442b41bd90ce2a340de8ae48c1307842278738837b219c2f381bd134228c4328864f10be0f741e9860910221cfc4318ac712811cfe2c5840f082616d434a873f0b1214e42ad8ac7838229a43fd473f840e211c56383db07ba103420883d30d4a1a8c261852d0a66120c0b5873f03421e3c3d68049025e0402563c84708060f6c1ee83d310b62cdc535855b0ac21a8c29e84cd098a2d4c3d680b70e72019c12981e10ff528c64d085e7081e0f741e98413158e217c2d28ae50c122c244318b83166e204434a8a310afd2cde109808f03821fec534891904152c2658481c10ff629a44084b099282217a572c5e711322092563c867151b18043f14a8b841a0bb24f3c1c11281215e42b89d38d2e22da4d0c7c90fc61fec2f381d50d4a0c6c4d4882491f30bc4495486d85e223e223cc47910ad1cfe1ed83dd07a6069c0cc885b099a1eb20dec08f07ba092c0de81b70e7e20943fd82cb05de204239fc5e711311a664f5860304b11a2634487fc8c7b2b9451c838f13cd12a60e0855a8777201414787bc876b0744302873e86a31f341478878852f17f4302801884a317bc2b04047808e2682036c13d027e) (ReplayFast.packedGroup 6 0x303208ec03106e607040b58691057e19f408e853917fa17742e68739127e157452a4739922e2424482831b14a61a9c1a7873f15f6293c26584c5050a196c5be455f857e0b34179869115b2157c25387388abf0afc3488ad905a223e416682f314c2157c53984c309aa136c625c99f140529ce56c816b08ca2a64018837d023a19c434e886b140629cc612c31b0e7d0476623811d035a01fc629811f06d5157e15f869115b20b440e08a610ebe1f043e78c4b0c5216d46378539184a119454c837300620dac2c1855f03d603a410485e7082213fa612c4d5184931be4358c6d97ca2a6256cc69b15b1312e3e782bf05a2070462588330b3e0944635c373126f24dc3514c698d220afc46d801705ae1a6c33e85dd0d85154634e84c08973140c25c83e30aa115961eb869d071a159433e4c67857e0b3c17984a698cb113c226812498c706940c8898e98c31a141c885990af5317e15f82ef05c920960a2882487df0fbc2ac434188160d0430f4c5d8bfe19825f0c5fd17c1316e33a86c293db0b1c4f649dd8b8207641c089dc98b31194250838c985324b46144b4984062d2262bc1cd046d229e26d84d5131913fe45380650121047627f811c983b0e5460e4c558da21aea629c13f014604f215ac2b50552004400480130e8d140628086c298a30cf42814c4f87721982626c625188d312e47c87d2989322543f74c2f85a230bc16645518aa219f22efc5df04f618d2623c3e5002e2eca622c1ad07b9299e0a28a66988721544664c4183ce0b4261fc69112c930f62fa86aa98772c7c3f44c398a7e157261bc21b01fd2cbe1788b2e986b104412c4c3397de1aba460c2ff0b822302601c681180530c640183970ff91d6e00880090eb5230602c890e890f121c4604c2f83aa0c22060c0c101f52aae35286a707e612ac5554c2d857e25f2615c6eb0e6a10a2614c5ff0ad5309e2e785958a8215da21fc5950b2e1f12056c0ad087d309626d8a3c984700bc2334c218bea2bd260fc4ab088a11b260ec55707492e862a38ba0983700bc1c683fb04ad30661c58466982f0a346034c158a8a16bc4bd856b07fa2f36018836a800f001c5e64c1388ce11344964c1180b201441fc4c0f83ce0b3a5f5c2f113012ece007801914b106265f582ff05861d3a04dc349068e026c0c44acd8d2a2b322d9c6950b652e7e3488b9e8e772a3c39d4acd85ea2eca433c2ff10cd29d62258a748b6716cc5664b6d8d162db20c5c00903152f660098bd8973f0be45cf42eb8d2a0baa592c66f164903ae26b80ea81d30b1c0744ad5894a2b52469c05711a52ebe3458590929b19bc4a648118b662042201c5af08052e1e0d18b86876b15241da4ad78d1e2eba23fc68d08fd152e346854a87fb1a5456b402f87fa00ba155c2bf0555303600b836a9817015411a4bfb97f61e0a212c6430c8a0fb42124c09806e03bc0484c0782f60d3a3a7c74f05a5300e3588c030d4928a651480fe94330c6c50c49598d2e2562602c6050bfa28125fec5d90aa105be0b78bfc8313051c0c44a8182de2a0253dca7d14f5300e31f8346965f170415a8b2f03fe08da074c0e902360332597c5c1056a2cbc0484c0191861d3a5ffc05502292d2e0ee8b4a93031a544c0474f8e9e07540e581db0e8d1d3e3dd81e1039e1d3a5fec1810dd924c60e9893097f722543c048a992fa19e44544bf98c0219825fbc0490b5a088a5fac5ed0d452fce13d88a69287076c0e5801a912b0afc17888948e771b8c507873b12852fc6134857897df182c32d4095812a03fa5f6c1f1007a08e25f0c5470ad92f1627086b2958f0a34563498f97c2263c40e4ac7850e2dfa4ffc381129e2b1c23146e1978a1f9a224c6e10891219e43389ff089e2e8e16781dd17452f465e887fc8bab18642ea49878b1e261a5e8c2ff11862f425f5c2ff05992dae0ec8b6a97c3263c5f08814978b246416988c317892f8e5e282d097c3263c404898f17c62f825f4c31f06912f8e5f1844b17cf11845f2c4c3133d2d763378b5c97c7263c40a898f1012263c24d8be0805f00bc1c64be1944a204a5eec1c10ab92f0e04d8bdc96f30784168461d881618725a5c1e703a61d3a528c3f90062118a4c7c9a1131e201a0b9c17314a1219e02c8051006a0b3c0e581dd10ce0fe24ffc111059e2de401b81cb16960dac231490d84061a542d989ff12190f0e02c83810b7e0f0a469c5c117851fee02c82f901ce234a304c599072218243fd4bc3886e0f1250cc28f1431263e4d087ff13421fcc4d08bc3131e1a5c073844b08f6137451f4bdf870216ec1de41598d2e039c088810f015205625c6c5bb17192f7604f851497b706d452c49718cf627144b844718e9a187a223c447017211c25ecc1c9046a0a64153809096df2dbc4024bd786321e825eac00900a2062c14c81d717a707fc11a4bd185a6072c0ed875c92570be449547fb88da198c35987fb0af5062e02881970216062c0484bcf87220e923fac36f0fe9065e02a8197021524f6163893c9463211c51882e2979b1c0c06e4bcb87ba057c09c4bc583c21e224c7c9a1131d1c463338311062a14f419187110481263e5e287f282fb05f44c74bc5978a1ffa4a3c32b128d2f2618f86a6978b2f144034bc78a161aca5e2c49b178728943fe4bc192be04f2593c695164d1cae107872b0d5d24f622980ed019a)))) (q (q (ReplayFast.packedGroup 6 0x2332206c2bf02b10fc6193831b07bb1a0435986b1068e1a9431f8aaa87731a9435383f3184e17da1a8c60d0b29021615f808485af167c12841e783f62f620e9c5bd17f102f607d80ff003e034c05f80bd0ccd06ee6008a6883730c7c60b8b1918421a920d6c2ff118505565bb8110826b08043194133857e00ec166407f83ce01fa01dc2f305e204d43488a61057e00ec6168389026615240e9815505ae19cc225844d06a20ee40dc81ad0d3219cc34885670b9218944f186c30d7606ec3628b1505d906b62b881ad0add06e61c089a303710ee615f8691026a0b5c226844b0ce60bcc1788a61125a311c2b8856f0bfe06b44d186d10d761af4511808b0a050d462a48691129e081c1cc81bf0a9627ac2c442d788ca2b145d4867c835b26b42e486c50c921aea0aac03b0266074c2a48c2d05e60bc434882bf06760b540df82490d3620e42ed844b126227642c5837307020e642a5883f0fd61f943c087bb0fbe01245e74133807630b4099801100121d1a099c1350d220afc099846508c22b141c0838b06d624b42b2811f11b6154407684f318cd04ce34882bf0ce6113c6208a5880ff074c1b7403b807604d434882bf00fe246416881c103c204cc4d1837d09420dcc46388b9089e113452c8c4705ae00e42a5875511fa1d62099c8ef05e604d434882bf02aa11944638565005e1ce409f8141165a04940cf81330a561484008809115f20bb20aac1350d220afc3568673089e113452c808713ca0494099813c80ff00ec477850705e60bc4530812707121f943c087db0fc21fa43dd8685091a169435386a50bda17d42688a4f14a62a6c22284ab095e20d423787110db619940e2855d06e60ddc4d187de807704d401d844b08ca118424c802f00fe0054006838d07ae04fc0a08155024901fe01d844b026a119415f807f023b00c4168407f8076112c09a846508c2126401782bf071a1ce41ec80b505a20bcc178813514c20afc356814103d604cc0d689e5010602bc27f403b94c20bcc03f813508ca1184253838306fa0ee41a8813508ca298415f891905a2047439c813d0282019401d869d0d36005c092403b8d220afc33e83dd07c6047c44e83df0eda1d5401d8ab30c52006a1eec6910a06049462380110bba12a4361407f85e604d43488a61057e19cc227844d06a224645bc8a5900fe021c0d6896c86a30d441c4c31b0fb50d4617982f10fb61eec3538c3b0f021f9c5298a9b099613145278a8683731a442b885f90bae1b4435d8c510d7104d626d84d509b21a4453082bf05a223e40e081b908961ad41a8800b002203a400b80ed0d362b6441c88db0cfa07ac09a85d90bba178412c828508221b4435d832110ae20ac4168b35105d0d4615f869109b60b440dc844b0d6a13542618a6106a2311c41c8501122d0d4626d84d509861a6c62541b9857e0b443488a6106a206e4043833d081a056c0b081650272236c176802d17b50d4626d84d50d362ef400b8389185a28020dcc4d5057e0b4426d8691188e06e46168c4103a620e4227874683730afc530869109aa1364281840d0642136c62389a111f20b4426183dd071224640db81b908ae18943ed83f106360d1c1a881850f01115e2f285e70fb60c6c3554389898629841c4891687bb1a4415f84db09aa311c26c8a61089e12e433e86d10bba1ae21c4c2bf059a23e416884db09aa13643488a6100160784007802d0a021a6c2e284570712140c206832107ba05ac1f8440d89aa136420643898d361a44045833d071204e44af81610abe0bb22e2c69b09aa136434882bf0cfa04742ee8139024a2f2c0b086c28a03136c26a800f0d360afc168802d0012002c4d084d90d222984225867d0bba171425485011889171615f82d10062112c2318499001602042e246b5977a28422e2c8f9057e0b3416884db09aa13643488a61001e00b434d8ad90cfa171c2ec85dd07ba02bc05881330cb6315225cc4db09aa005c348844f057e1a6c33e85e10bb20054008800b11860b4447c8c6903d604d461a440d8d861af426d8c4d0da10b5e48c8b7906d904ce19e833b11f21714099802f071a0f5c1ec84db07f604fc0928011002a09cc5d881ea82670cec190816b14c204cc20683c10ecd04ce42189190b8a0b5c19e82f314c21a4415f81ad135a12e403f81330896236c1b68a590d6a1202421c32102d629841f845c5864205ac53081e107e1157e34882d5153a083225cc11d11f2298415f84a7071212e40d64389889a113c3398691010e0cf40ad8a7306de1b0c1c48bac89730afc16684a707320474226844f0ce623e40b58a610d2201fc041808106de140c07981e10712003c25c854b0c5e2e9a25cc691057e0834176832107e31f6c1e0c31b0691047615f82cd05e60b4408e84a714a1047647c855f057e0b341798a6114e606b405880a901261a441ce884305a207040b5839f023a130c26a84db121212e41e0801d03c2003c2c585c50d3618ec33e85390fd215742ad83f106f21bcc39b84270a2e1f9a539c69101160cf40ab8a8a89730afc166811d09b6135409984c30d22157c5308081097231a448bc99f0ed9242626d84d50266157c15f82d1059a0bcc530869100621ce40d684b900fe31a41b54739810e03a41b5411d857e157c16888f9059a0bcc530846108ca00c41d983b906fa047434e869b07ca) (ReplayFast.packedGroup 6 0x20ea25ac009096909ce0048272895300242544479801211e2209c009082510460048410881f0024207409180120242065c80901961e8a44ec4e71496144a44bc49908ed1fd60048be50fe9223600487f48fc7184c5b680d50fc627ca2efc5b70b62080c2a245758aea286a09ac5750bbd01fe09a807e83d307a403f45c58b8a01fa2f0c5e100fd15962b2807e910b2d2403f4883929601fa43ecc1500fd07f60fe807e90ef2fac03f4871930201fa435cb6900fd21864ff807e90b7243403f4857977601fa427cb2700fd0bae175807e908f253403f4843964a01fa41ccb0500fd20b65d5807e90332ed403f447f88fe01fa408c86b00fd1e3e3c7807e9007204403f43fd87fa01fa3f5cacd00fd16ce2d9807e8ef72d7c03f4403880601fa1edc3db00fd1de6451807e8eeb26dc03f477393ee01fa2c3c58700fd1dc648a807e8ecf2b8403f4765961a01fa3b1cb0b00fd1d864bd807e8133026403f47158e2a01fa3afca3300fd1d6e550807e8d2b28bc03f469392f201fa346c575116118e64e7807e8c6b253c03f462f924a01fa315c90b00fd0826104807e8403080403f4207840e01fa1cbc39700fd18a6315807e8c4718bc03f45c98c4601fa2a6c54d00fd080e101807e8b8f1a3403f45c38d2601fa2dbc5b700fd16e62dc807e8b6b15d42e345b18d2a01fa2d7c5b100fd16262da807e84ef15d413b420d8aea08322c2c5750c6908462ba82108b07162403f45818b0601fa2bfc58100fd15162c2807e87cf15fc03f439d8c5201fa1cdc54500fd0d362ba839c83d715d431c40eb8aea170a04ac57507350226446807e810f16bc03f40398aea172201bc36506c60a94183403583c6151c5cd401383060252008c5ef0c8100263b280890ece1a440438035067e211c3bd8013002200243b683270d2e1dc434a807f0cfe19b45128b3d0d621acc3b986190ec60bcc178875b0ebe25d41a687570e8e276c26c88c7185a0f9c62c40358eca1d9c34a807f0d221dec01b80390fd60b8c19089f30ef200d434b877103de1dcc07582ad0ec100d6009800900221d5c18e8039006a1d8c0f5875f11ca1d820f5c765006e00e43f582e306421d9c348877b0d2a01fc0f589f30ef107ae0f587eb0ec61d9c3378a1d0ec107ae004801100261d5c3f587670ec6084c3ba880303d60ab40e087650d2a01fc01b803905c60c84348877b0cfe26ac35386a511fa1dcc26185e706e61b2c4ea89a70942225a401ca690ec91fae3b282ef0ec51d9e3f587670ec61d9400482ab05de2d1a3f5c7650112021c01c8013001200dc00883430fd61d6c3b182ab05da2d1c190833f007625d43ab47eb80721d9401b8abb0ec51fa618e86a480ff01fc40147d181ca043a3bbc05901ce1ddc47981908f6b0bdc1af82850ad20394085899105c5117622e81148f2f108c1488646820b064408288f2878712941e146178c2e1aba3bbc49f137d189e17a82b30d8e27ec34889570322189c5cf475980a22ce2388c1fb18ad1b6e225849b08c11ad62dd89348c670b0c46d407f80fe2062165c4c50d4506be2658a9281d706844e8407f80fe0bbc15f82cb118618ca042c36906c60ccc394407f8eb220b415f81330f6a01fc075871080ff0214416875902661ed418f86910d6a21dc15f87770fa206bc33b8673089a113c03f82cf05e61e5c0bb8aaf0692220c3f583210d8a180435d85710c4a24b20d7c7d1063e305c3488861158a1fa424184a30942125c3cb884f10e205dc5578abd00920d3c1a4888301fe0a1414383210d8a035436d8b2905da06bc496891f041a09fc4ef84648fd32b14230846309a624b23acc82d07e22212388c7d105e21c4416746b5905a0fc435a88848e2307543f546b582662bac3da46338c661faa31fc2f9058a07ec6058b9e8c6707840e787588c2b019c0a045f98bf217fc0074487852e2762075c0eb02ee1e5c243880281d70c7c39f80eb15d621da243c9a1103110362618bc881d7220c401840d063e305c58c887d163e218452786a50bea2334529832501d61e5a206c7b507e22214099881881d7084c251831b0d4a0f742f3888506920d1c35386c502d60a1426180eb11ba2afc1f285c70c4a1962071c2c103960b42023c5070fe6084c3b380e3081a1e1c31987db123218fc52f81c103c60784415876d0b4a230c1618309007603a441886cf0c92179c2f785ed0bea20bc2088487104229440248bf7094e087c34b80ed127a07c4130838f05da011c1908a0f0d65121e4178633148a0e7c34c84c309b6135450186b50c2a0dcc564882703de121c19681830e751ad62da86230cb11a6623084650766313a324cc6b0ac118ce3408633106118fe227867b12322de43b6440d8fe6141c20688270d0a263c319c1331011185656f89048bc31a3456c440d8fe6126c40482f30819038e3f984830926121424785e10f0e209c410882b0fb6112c231837315aa24643b68a6301c6070448589008bc3120c242848f104e216c41045dd895a199a2e2c54512d5165625d89848acb16dc592898088fb114c071847c8abf0b0c5d1428b8e2e2c6404788cd0516301a2a8c67b188d152e1c1837d1251148618e87a08a031a143fe41e983d206d45af43e587ca0064007801706d60dbc22f44ff8cf6110c4d882e8897318540fa857c88eb0114581446f88ea0e6222bc2910512)) (q (ReplayFast.packedGroup 6 0xf0436688688f270e5c44b43c1879e0f341e4807b00f201d41e0878d0db6130c2508bc916f51e3e2c985a7072e21121e0c4970f1e1e4c1e047ab8a6202c429647938d1e125c22583210d7a1a6c34e83e309ae11823c7c16b02ee14c425087aa8f131a3c27b8aa48eef101c202849507411b862cc82af8d16102420382ae8da310cc330429d90aa1664244868b08120a7434946cf89ee310a366c6810d5d0ece25283b307f11b2e3408a488c131a1c30446c98d0e1f8a0b3c68b02cd1b161eb8c288d830c0448b40898602022234ac319123d1a4e3458b068973165c25c4475892211d20c4c213031106ee17781ba8cab0c044b6465383461b02322c2f70eed002617a80088c0f020c48445878b7a275a2a2c4a510c5141e28386cc8a6f141c36744a78a0e129a29ac5070da110f6283843c8883141c220443b8a0e10ea282c5070a09140e2838502805314d4014452f8a5e00a2299c533005114c629880288a5b14b4014452b8a6e00a20d2c1a5005106a60d48028831f063c0144193832600a20cac195005113c627880288a4f149c01444d389a600a20d3c1a70051125e24b80288a5314ac014449d893a00a2292c5250051147e28f80288a4714a40144439887200a228ec523005110d621a8028886710cc014451b8a3a00a228cc519005113e627c802889f713ec01444f589ea00a2279c4f3005113de27b802889b3146c014442f885e00a226bc4d7005110ae215802889471b1401444a189b200a20cdc19b0051067e0cf8028886f1b2c014442d894600a220bc6c9005106860d0802887f3128401443e38032005c00787188767087c3c643b18b3e19021d5c5c3072e15121acc1d90b890b662618a8e85932924434420b8b5a082a157c46d053b198c046427d88961192125c409080e1214236421f8926295a10ec2a90fc1082e24a8a9482cf122458341538b36102c202828f0c890236203840b0aed00ee20b84cb0a2d00a60b3802907c61b3a014c94b02ce054c43c86c700761ffc3f38919005219ec2278be280531f9c0a9887902ce1ffc48c86e10c0e16242e3839d12f60234157829d0822195410e88110b0219c433c820b05a212a416c80290d861e240b08632843b054c43c87e7011a10440a1828502ce1b1c41487ff0dc2181c2c485c7073a25ec49b893f10ea1f3454c84c317ea087c0e082c9043a1a542f085f5114e1ec418f8b19182e0d1c1348858843f25ec40a8a5e811b054c43c81670d8e20a43ff86070b120e744bd8937127e21d43f3821f0cb6179c2fd808d1532130c45388e70f61023640885390cf2023210fc7e702a621e40b386c70ffe246437086070b12171c1ce897b0ca610dc216821f10221a4c2c08671131a092c1d984a508ca0c2425884a90d85092e30385c702a621e41ce87e708c2118c45384b10fba1b0c12c827d0495087e1d8835882cf0f8c303882902ce0fc443d41678ffe20a4370860702a621e410f858912f60e742e3816718da1e3c2c343598756118a10fc3e3129600ee3ff8829109625ec49b893f0f261f3402486070fce1b8448c8a5f0612070416481e10b620d6410f878903e2113c1fc84a701da0bb419083dd069221ec01d8a2092971ffc40ac9a1102924f626180c887c70f8c40a46078fce1ffc49e860710e924f63ff893d05a20afc40a493d8ffe1f9c48c81c103c223f43c48373089e119426186a7063624f441449378fce1ffc303cc2d10290f8e53087fe86b30c6c414415392f61f343f387ff0b5224640a981c103c2295412887890bde0dcc227893682a71ffc4c788290fce18ec16882d312960b0c44888750bde2554351831d09861ec4405861502a606341ac812507c6181a448c6790716202c448857093230e3c2a2498f902a263c3ff831b026621ec1938c02931f25ec3e687b10ffe263c5b38792931f205415f831b05e60b3c4aa8a5492d30bf452042a7854e0a640484917832207fc4b488f28113245c044489f854a227a4c2c5c1166125ee4bd87ff10da20524bdc97b0fcd26061638ae492f707543ff41678ce6112c226816692f30bec16643858b7e0e124b6c1a317fd25ae15f82f311e62e1c0c884b5133a042a3f5c5b900b21faa416c2f9110a20b402c839892bf080c17a82b3136a12d42b2495784da187a228c4511259253e2a4837091930e0455b88c908c925362e3839d0d75252e16082c30f1124f6530881492630bcc15f8c0e8c5712643154413896a104a494c191022524963fd80951635247e192816d0691245e2b280550969189e19a862686ab0c041aa8729122b039417147e38c26164c1c88aed0fc5243617c88708eb703940484271840e1d6c4e482e481fb036407e415786c609c40ab80af01211b0615886c0921716c417640858896170c33e4009801202123bbc0090eed1ed600487b4820b002408246278012189a484c00918c5152e004854a920b00245e6490180122eca47dc009165d21f6004887c90c3002443048ef80122d32175c00905d506460048190905b002441647eb80121faa2d9c0090b65016e004805a80db0024036472980121ca2472c00915c5237600489ca918f0024567471580121c52458c0091585194600486508c9f00243274569801215a21b5c00906d50dc6004837087bf00241ef48a3801223ea1f0c00907c10dbe004836e87ab00241ea483b8012) (q (ReplayFast.packedGroup 6 0x112c3c944b386f211be38f80a6828f1acc1a383490956051c14683a688db1bcc1bc445789ae134c50f44518c160f9a008c01108ad0ee600883b888270044513428b80220a2a0dcc0110371102e008889a881300446154407802230e2202c01115e905be008816e87c70044540409b8022026a14ac01105290f4e0088b9687a3004429f43cf80222e4a1e6c01115f90f260088b528767004455c43b180221bd21d7c0110bed0eb600884d0874f004446642d980220f42157c0110da90a7600886de84e7004437b421f80221cca10ec0110dc5054e00886f082930044376407d802201f2056c0110dd5029e008872c8133004436e408d885e14aa03dc86b040625dc1cc40798cd219d420940078292001a03ac4b707a501b625e84bf0cf9015e21a81a90051004600883cf079a0f2403d807900ea015c34087f910d2203c0998aeb16f5015e0088407080a026442e8057108a123c2d18b63014d015e036809910ba004402b8855090a02b41c187f9011a153438c821d0f1a087c0a98822843b004425282d91165015e10e806d0132217402b8865011a1264125892080db026442e806d00ae2192036c3cf00ea01ec03c83c9079a004403684851886112c10e848f108a120c04c885d08c20234125c5c3072e1d94259854a80db1fe410e809910ba0044125858b0b4a168c2c787c7108a0e0c0368273151e130c4bc84610766208a139c3830cda113c226836f0a9617240fe424b843a0dcc04c885d002210242058407080a023435783a10a2221a442284c3073a16244088773075a21542308443049502b605682af0f1a0a7413942af8022124c053408d8b1e023214ec4c31655026604c87f884e72a3c00840998132087605380ad80220f3c1e683c900f601e403a8483090a2cdc62140a78022102420384050a22130c2328443089611b442a40998022101c202837307020e2c422848f149221a403683a1070221142d3859910ca029c1cc809880db0b0c16087188023004403684170fb9029e22585e107361142036c0110d9621a425188650ff2208c1e783cd079201ec03c80750816101402b8a850f1e296c3208a79051e179c3e3806d03ba23ac4224057881610141d84011815a2174008858b0f6216942d1858f10ca1f1c422843300ae172410e865e80af09cc21983f9014e0a7432f82b5054213d402b854b078d0a76139843307f2029c3148057078e152c25888ec80af0fe40538057075e02441d3815b07c6135c295427388660fe405388d3077a0f141be82730c52172404884f507c509ce32f822b0b0104d621983f909e20e5c3b2854b0779004605382730cfe004443280a704e602b442e8855026a120c21683f908de1e3442286e1053a1f1c5248869110a203a09ac855014e09cc15781351089117e0d3810e855f004443280a704e602b442e8433149221a427d808d0c7210443f0408d8a7602320a9c48d0812101c2398a4901aa21a453b880e802302b4008885c815b029c05688650f621fe4139845f108a0fe43bb867f10aa0d343678823055e054c24687c707861e32367c6cf05fa0abc246878c8d9f23943f0445f8ff2117c0f187e088bf09cc1e783cd079201ec03c807508be1224621867f949213dc434406d879e0f341e4807b00f201d40ee845f09121254621878d05fe01b222fc40b080e101453c83a113261902056c0a708be02b4422445f87f20e042dd8945074e0f8c26b88df06fd0e9e25884b708bd02b605380ad0f8e16b41cf8273149221a427b8855073212241578098853b101c202820a84e70f3c1e683c900f601e403a86810d0a1b3c43440ad814e02b414e8272815b0e7c241849708de02b442a429d8ff20bc440742738ff2077445840a784e6211405383a70fc61b2c434867f07c62a942e3868f053919fe22682c989a61182139c273014e0e9c3f18433070216ec296894509a60f8a139c85d04e6163c29d8683011909ce05383a70fc619fc2c484330a5a00a426983e3137a1d942e4827310aa1afc34282c88cff029c1d387e3079e0f341e4807b00f201d43e6867f0d021a144348c43154a0e7456b83e28f9b211442e83a7014e1f8c1e783cd079201ec03c80750f9a310c2e1892709a60f8c55282c88fc710bc26b852c8f9b0e9c2d1813589121024203840502690e9e0538407080a120c24b842d07f221543c6884507321a14056885d0b461b8452483a710d2012440788850f8d1b862d182ae815b1b8434280990591029e203840510ca02b442a87b10f9a029c241842d07f21e344228399055e0e9c024880f10d61f1a053c865015a1f3442a87b10ff2102c20280a7104629e43208a5b0bce0a3c3f087c703c60d642b682af0b7e122442240a7814e1f763658868814f219405687cd10aa1a143d887f90812101c20280a70eee2114244813588da0e8422188ca814f21943e687b10ff2219420584050c82296c2f382850fc2078c12a825b026a1afc23c81a9014e00a23e6c85d10ca17bc54487b18f1e167c42e478f8b261fe43bb85a710891dde1fc8860878316bc1cd8934876317bc1d840ad815a19fc34782c8815b219424b844b079e0f341e4807b00f201d445b878f015a02540088b73150900462058405002102b6432878f0782208c3fc849708960e5c422846306e61ddc3c682fd034e14c4014811509ae02b21e0c4090816) (ReplayFast.packedGroup 6 0x318208bcc610cca0c4206ec2f90346072c254819702fe0154049815904060b6c0f8832101f202dc46d8b1d0222045c3fb848303b622bc27280dd0e06054c1a5825f0625068e0ac81a3067606d20d1c1a300120be40f4876b058e260434888db02be0cfa0f4c2f912061a440e5c159036b289440341a385f2068c17c8b8306420564174880682b32f4424d8158834712a44fa87d682b306d40e58bd102d605640d18a3a83972f440738bb6822701540d28112836b2f440738925103105665e882f90d2e039c481800903961db4163897713da05640ff8203093e02540da41cb81ce0be4028849b022106d617c80e708a61bc40668b5702be12ec09141a38012068c0da88950fb506d60d180090fe5068e17c869701ce240c0c48bd70fae068c5ea876a832f065c3d041a3858e0be44ac845303fe1bc20b1c7df112a1fda090c29917a5041622c811482070be42c585930b32163c428884d020624443ef4103820607643ef410380a2013c39e80e1058e015417c88db020608b4518866b024213d2081c05505f2040c0af823703fe0242081c0e1058e0be415a822b02c6057c33680cc809f0be416281fb039a27bc388826f05522e8412440098012013c11782f9044e040c0e5407983ae1f5a027c105036a002402782f9124a068c03c81d7046603540728729047a07c43f281db0fbd06d600482f9036a247439481b78666245203cc1b7085a0b7c027892500120f843ae81e905660ac41128575003601e41aa88ff053d07a60d182f9047a07c416f804f124a1d7439e81db01aa08ca0dbc1a305be013c49288f103220be40db8b1701aa1ca448e823d0e7a1d740f881da8347013c492834d05be23c40c882f9094a014c58b88a30e522472082c04f00120be408286450b820d341b884a5163a068c1df81e90caa12d422083d507ee269c4b241e9809e19141a684a5077e0be458e81a7086a10ac25a81e90a4a269c4b283e107be0f920dbc2f905b9068e17c8b1d0b7e0024114823106e624140db82eb03460cd461f41a38c8a013c00481c10962068c0c884b50506182c47e8881156a21ba258c2f90f8d0bae17c82ea86e30d3401884a50a8a0bac32a83bf07ee1102082c04f00120b7c1b8810509621d4431380eb03b21d1a258c04f001207240e680eb0c4e1fba082c37105be013c04a8b1b020a0024258875d03921f92258c2f905d6013c17c86e086e3041417c82eb009e00240ef80eb0c4e075c1b887ee85432a9c1508ada86e3013c00481d7012a2c6c17c86e10fc90bae0d382e1885a0452082c00905be0b8439e81df02090b8600481cd02090b7e0708232820b002411882f905be19b41198a5105c204141af42df801208a417c898105be1cf40e487de85d307bc21642df8012075c3ef42dd91e624a2119c2f911e60644085422780120be41138055096a0b8a044c8050b7a2002004c0890466002214fcb5b0ea108ce14f86c083d30be41b38b170e51076e24483910b321a0c55341cb80aa07a2044c1cb011207fc0c882f903b6044c02a822b03d312d41af41db811207fc0c882f901ca0b7c394835e81130be41aa823500aa12d404441cb820a0be40e5872906aa0394115810a8397041417c835f096a015411a82df0215041e258850281131b041af404f85f2080c175804f046a18bc02a8715096a19ec40c81071821013e17582f9009e015411988430e29013e1758089040616c417c880f0106013c15f88770dea072c0ed8959066a0dc2027c6ed040616c417c82dd121a25641908335009e07242a6868903d1013e10182f905ba256448683350b620ba40708321101e068c04182eb011224141b8802d03ae013c3bd86898c161a2435887ee8ef7068c17c811505d6022410185b10fd61dec408843b0859204633b83f708c90dc61f083710c6e1dea16ec80f03460be440882dd0215204640781a305d60be41af480f85d60be438a84b50cf60b1c162890506be041423146a9892e112c34786a88fff16fc46447fb834a064c04843c380b21fec1e1834d0dd91fe6227836e8fcf10d429547e187f210cc29546ff8dfe1e7a023c0470f491f7638e80a6853f0a7c0c8438583be0e123d8c7b10a251c1e05687068f9b1e0c3de87f7078620023e3c059094a04523d8c09d0a211e4e21b81a706cd1e3e2718bc28dff22b437f46dd85ea0acc36e843706c11b7621b86dc8eaf0a744fe46ff918629043ab4137826e1fc2377c43711b1037e05c80df0dfe1bbc069478d838a281a3b2c6a50ba2173c37547638016118423283f907191cce624881c8e5b125c493471989421ee237bc43715610f1e2e08433078d11c62db82030ec50a861358340847709cc23841dd83ba0bfc00680510eb224c411d82a104211bd6070896a8de303840cb80e901211bb62d980e110b51bae2cc8ad28dc70c8c1d346578ad60fd432b4029832a13e401446e18912138c30446df871e160a36ec4b50352002236ac73f11ee0514191828a8da3075417882030b6e0aa411b46cf8552259a365c31d16311aa627b84768cff2fcc12c45c98b9225d2334c4110cb9197e0ca81a9012118e618e86a88bef170436845e18d1e13dc35e453f87e614fa2e4c31f0b132c7c0dc453f8b9e0eba27acba11455134622684d3111112f61c08293128a135c2698b70826b112c2e18397112e162409a44b78b86))))) (q (q (q (ReplayFast.packedGroup 6 0x103c35285e70cba182c2bb86af0fe20e3c26e869708ed04d6249848d0ffa12543fb8117026a25544024117834a1fcc24687fd089612543fb849309061484250811703420a4c40288010456170c315839708ee13c45e0422b889618f434b87f0834b0c6c0d288070d02124c24687fd092a1fdc11587a109420a4c400822f01ba1a942f385ed0bea17bc40286a708660aa42e083ad0cb612ac556422d8b1e08b2117c4950fee12343fe849304561e8425082931002069440386810f7a1a942f685f51546051e3538327028d08ae0d28807092a1fdc24687fd063e05dc2068293100208ac3de858917d1069624687fd089612543fb849309061a3c27b88b7186208bc3d0831f02ee249c26984d7140a0694402895510020d3c3f88ac50a8e0eec1c289c4845f1a0c34784f7116e0e3c25082931002163c29d85770c1608bc18d89550fe2201425484a30d7d08be0cf84350a5d08b609a859f100908ae34084950fee1234249831f02ee255440284330b821a941a783490bce17b42fa82850656196c58c860b04e61d0435742298c9e037203dc07b04060f6a113c5ef1375089615680dc842b062c32141fb8f62083c39d41f7854a03720f4c46f06f5079e1c8869308e6111406d83a683bf125c45b41db89c21aba0e6c26d17e1072e13481f68393231c06e4111821e2dd408841bf8d2e04120dec21305f630044d44057893a13dc2f0805708f103de227844b01ed06d6233827d094d0696251878883470fe4268402186f20094010810080a7305c3558b1f1632014a0cbcbf50d4617d410f411d88ca02d408e41938bce159c2b184510c81062e2ac8aa90a76188208ec11d071905f6225848308c1037606e87d882af137429741438b5a2992091c15706c103763eb8a6101b9046621b865080ff080c2dc807e822f10dc0d084a10fc10416162891a81d715dc2bd826b03ed03763eb80dd11f21eea06ec0dd0f0203ac3f780dd0f021f6c3eb81330f3e05dc34881050fbe125415f88f90f7616b4024897501fe0c8406a8a5f05da07045094113864e0d22082c7d711f21f6c06e87810fae1eec089879f15d605dc18f81050d22045c45f89750d4e1cfc143828d064a132426787ed074e03a461d411787f21f6c18f844b09ee11dc1c783970d06166c3528349069e0c941918a6d051a2c6435383b90292133c2f6827282271eec06e87810fae04cc082c7ef01d71a043ed8389064e0fc45278a5315361a9435386b10d66052425583f30c3209ca074c43307f21ddc1a68bde81bb26843eb40b3842a190a058c42d08bd02be21b865f06cd02ae0768497118902260ae84c0806300c45a8407f85ea0ccc25a8729136501e603684c080df0aa44c240538bea0e9a028c31f12fd013e387821e800f001c21682f900a60154027809101ca064c087404f80a6014402c8007085a013c3eb806f0ed6113c608406f81160a9c0ff82c50392090c0df8c1b11d1014e003842d05f2044458980e101ba01e417c8007085a2c4c08a81a5012204843eb404f800e0be4027805103be10b44e08c19022a0464226845b09ae12840d2800f0bfa01ba027c553009e03840728053100a022403f405380a6056423482f907860e643fb80a510d5013e029855302b211a417c80f9042616cc1a6804f0f9a029624486c8809f154c00382f9100a0224027876b058e10b422788db021e11840cd819309a6048a029c00705f2201c02981fb0ed60b1c0708b9f085a044a029c00705f2201c34889810ed60b145cf8055034a0b82003c15908d20be400380d501c2039402983c307321fdc43581db03e202ac2de8b6f100e1a44052876b058a07342a48b43173e18fc4f7805501d202bc12485db158a04142b840a582b211a417c80510716077c08c8235014a02445cf82750162202a055c15908d20e6443582f900fe2dbc40380ab0ed601444a940ab85f20b140e680ab173d01fe17c82b5009e1d643b5405382b206d400380e501c2056423482f90d2201fc029809109522e7c0ff89650cf61dac0288af112721194058c10701d5014e03f800700a6080c05840539002056400380e108d20d3402987f7175e07c4058c0e90fad014e02a82f9094a014c1e2876b03f602ca03fc80102b2001c07280e108d20be43b4807f00b212942dc81170162013406ec0dd0ed5045e34882f909522e7c4b2867b15aa1daa058c4a500b202bc05883bf06e60e0c47e876b038218fa03fc159090a1a142c586ad1002001c07280d508d20be43fb807f100a20b415a8baf072207c456d84730c16137427280eb0126015415082350b9e279a075c6910952316c5cf407f82b21a4400380e508d218ec07587d7040603a40488b9f0cf201fa074c0e501c20be402a89f503ce1daa06ec1e70fad001e17c800711ea0b8c0ff80dd02b2001c17c88f501d21dac16382e70d2206d2074c17f02b2001c40c868b05f20b8c0f880510216044424184a50fee03a434882e70cea045c51880a30232164440041198716077c01941178d2216640ac83910d16056c361860b0af903a60ac84c710321a2c17c88070c0e138c55a8a31037a05f430d861902860e9a003c1a303fe07ec003831901bb0be43d08197031602443b5844f01d1001e17c81a303f6072c254819700aa080c0f8832102b203e406e876b003a044425287f703b6045c08c80070a86) (ReplayFast.packedGroup 6 0x8f40ed81f5171224cc14882190bd217c44f98825074d036620f814317ee09843834071839e118a029cbc30e0d008e0298023030a036202dc05b1061014e403802300e2014c418816b01f9014e0b5817700a61ee44038319028211640e780690ec6037207ec1191039036e06780fc80e301c406cc831090e2072038c81d01f212f4420885300e2008c0b581770f7203643ea804901b6119433b844d089e04ec3a885f903c904ee0e882dc81b712f442985ad06e60e941c7838b097a214c39688730722021c1cd85b107ce0ff444186290ea21fe439c892d0122019409d40d98e66201a04ec09d085101c601180531062201c11b8a691039014e0bb8718804701c401180530926132c28b83ed0d4501c640387330faa01c444085a50bda2aa45fa837309861162011c023110201c613a8807056201c41b6875080e3079433c82ac804718ec40387330faa014c249821f0b4a008c03884e5103a0364530883081b31ccc3ea8ac7167d01c639987d50a2a144c261845906e601c45c280ff0092104a038c7330faa036406d881d057e2984168883103822b1c53f84068047201c39987d50b4a18ec0298493043e0a743a280a70df21c7416d8071009203fc05c824b115e034c011837711fa2efa125c14f09dd01c6439844b0c76214c24c89a508c6130c12585170a2601c420942db853a1d145068b2301f6104c16d814f0a29087e0298807103a2bfc530831b106103a606c80cf01f5014e403805300b7298440e40539062201c39987d500b61ee418f834f050e2a6c58c80f901d2210425e805281d3207440387330faa016c3dc831f069e0a1c54d8b1901d221cc34b821f00a7220458f8a5300a5087e24b88070e661f5425e840510a6025402487c881d31ccc3ea8287063e2a6c58c863b08d21a14529821d04761a9c35284cf043e17b42e8888101d21014375885280a70c7c02984cf16fd016e40387330faa1284396881d057e0f54168836d088a0f1444084590382037423087390b4a0dcc3b183f905c223f42ae83d907f601a402d83990b6214e44b0842b0b0513d62308acb088913b62178c5c89a30acc2de82f516c202ba25ec3f9086616ec1c08bdf034612f44a28b71069a17fc3af44c78ff2119209dc11f027512c613a8b8e893f0a4c51e449d8b3a2b4a243ca61100d11e603987d288e7255c0e5857888a70064229445f8a9e091e12385e488b716f45d0441b86da230c20d875488b3202c2228464839f05ec0e787f8888b0db422282d088a7005c00787f488a30b0c0bd888c888b05ec3fc444186362d1214bc2970ad903760e78904806b00d406e431986320372124c24901b910d660280dc8243048406e406f80de0372218c6cf01b910ae33f80dc83cb079406e44238da2037220dca4101b9104644f80dc86b30d6406e440d90060372202c77901b9100e41c80dc806f00dc06e43ff8f6a0372195c32b01b9074e0e980dc87ef30bc06e43e597c203721eec58701b90f6e4ee80dc87ab30b406e43c596f203721e1c8c101b90ed62b980dc87631dd406e405b80b6037214bc29701b90e5e4f880dc87270ed406e4389961e03721c2c88b01b90dc62b480dc86db246406e435b922203721aac90f01b9091612280dc8487090c06e424f849e037214dc29b01b9091e12380dc869717f406e406780ce037212bc25701b9096612c80dc80d301a406e43458c0a037212ac25501b9096e12d80dc867f17ec06e41cf839e0372154c2a901b9006e3cc80dd05fa2c844b488ad00350a06140858483ab075406e432b8a9e27a2039c805065601ca032c06501b90cae40282f1103501ce16988c3128501c6039807109de1d0c3a2871d0e620e4c30f826e84a7094c06e41d783ae03720f1c36b08c500d60f183811716207c01a8b01046215c2194c0290f050c6630a891914c62232188c43705d722ac06e423b863a1b2c35286a70b9e133c11d42e987f22bda170c41101b90b7e0d382fd0dee037216ec48701b90b6e3b78514856b1a9457f86a715f60fcc1d342b185860ab64be80dc854f0b041ad42a581361e1a150c7f9058e19f214fc0dd0c9e06540d48569034b12d41b0407f80fe069214cc39104dd0a4e30180dc84fb021c2ff86568247048c17341e1886203720c3c5e7046e15c20bdc1e101b9026e18d809b15fe1a9c352817b02261a041a28bc682f7132c3408347069e061c28584050b9e1aba04dc31b04fa05ec193868101361aca13ecb3d06520f720bdc1130d021a9c26486a507e603740b6817b051608741d387990e9217b42e787950d5e13b413e80870b761d943c5428389560eb213ec8a90f05099632382650c8109d630080dc84df1a0c4c3426b8872097e33480dc849b001c3f842498b7a2daa11eca390b2e184c20e84230836138c27383b10a82283c56084b8846f078c06e4233880603720e8c1d101b908c65b98af70cf6113c22683ff120108be00c800f002e0db20ecc1d901b908b6104809084572e943df41a5908e21c20a2c4e5028a14520abc16b02ad04d640085a30fed045e393846080af131412682ca805312543fb848d0ffa124c0d287f30052201c20b80570d361a7450284d712c500a624687fd089612543fb8483022e00a440089cd111100a608b8681034a1fcc24687fd089612543fb8493090608b409a853b12aa201421b84330052)) (q (ReplayFast.packedGroup 6 0x1a9c261846111320fcc2f385c5064e294c1918321003a19d4337867907f2125c3fb87fd057205dc14586cb01d2201411d83d503ca13fc400839d07a2127215cc67b0d4e130c23084970a0219d433782b90bc6202c400837312aa0eb440288fd07aa0e7427f45c58cf625d41a488a502d603dc2f18461101615ce1fc85728433012410c42b7856e13441b345c3866a105c1b3412389520cd409145b981ee125c0c98c23028116ce2b9855e8a531194230802f0a520502084c2cd08ca04242b945a182120b4a2cec0f709e90dbe1e584ab0a41078e07b85e7098618e200cc3cb0956077a007c4d3085a003c00c801706de078a2cbc8ef14a2266219bc339066e02422c4c3d50b1116462298a028b1312a4290422f89520cd42814165897a19c425784ad045e0f9a044c1650111161e180819906d11616225849709560f2c248883a8aeb01940a04573805e05022b4c42d01ee11822b3c025003e0862245c39109160e922b1c31311d9157e07b8466808307a41d38041004a282a2aac60b09ba14822a7c60b09f90a0629082810a05153628c851f867e097a09cc3f90a3e197409c86608533182c14c839c8a8b0a4c50141ab89de024209cc5b50739049e09381aa80d7049c035407d827201f209fc13f00f9063e0c7807c833f067c03e418d831a01f2032c06500f9019e033807c833b067403e4199833201f226dc4db00f9046e08d807c823f047c03e45078d5a141a29bc6ad0a6d150e356869e8a0b1ab428241eb8d5a07aa292c6ad0c6d008e36180228a431ae401145038d7a008a27fc6bb004513f635f802289f713ec0114417882e008a27cc623004513de318802286730ce40114337866e008a19dc33b00450cf619e802289e713f40114335866a008a277c62d004513963128022873b0e7401144d58d6e008a268c6c7004512f62e38022895f1a7401144ad8d36008a255c68f004512a634880228923126445d43e389220f8a145c31f051509c61628270847b1a1c11e44a3891218221a0c2c706810c661638318894319b427f42438016090a026c677009910ae00484d080f710ac03d449d8d161baa24ac68b093908662d3821880ab0be402a4035894a00d2113c5a1044d09f61cd827c852f074414b4487890a1e3a0eec5bd03b911fe227876288e312544b74455889e157a040c1d1010101fe17a807e8207040c34641d38552074a222c00916c10d1e2a38346849309d412441b785ee06da220c5b108e110ae0ac886b08d20e62214c4d708a51096279802281df1a5c07784f908f5104e2698452881b0d141a5845282470bbc15f812318bd0fee1ec86c487db1a0451f43eb882a097a0a6c41d0b4e0764206814d0b89092e44c831b0bea17b40b9ca4f02e6092a141c50b05050f8e0248b2301fe02e41e943d58946008a16ec1a307f20e0421985bb17be251411786c50cee0b721d6cb1f0d4e1a942fa85550bba0eb21e5c4f700450f1633a899483db07b41298aef04b50dfe33d84448593113421682c88283050403e413d827a01f21a3c34b03c90d06076844b00da033218cc4550b6201b406680e101da1e42038c0dd00e101a6034807c8627135403e404d87020dfc2268945135d00ae17b804d022a1c54015899682fb124c0be8309894224f403e42f3898612845e4807c82fb03e40be883e85bb135c4a842db8cc219742da8628840318a43378679040216dc2bf42b5808e1f02135c55310661fa2130c45905a209461b981c105ad04ce3bf813300461efc53087c1064e0c6c452413382661f0417787be82670d0c5758309026601f2121c0e10221081649e872c839b2d2c16741a18a7214ec2ef419b833601f2011c023100d03de250807c80ab1fec08a810f00aa1d6a040c205048627ba011c023046e0db415682c311221d4202dc05f010203da011c02300b5064e0d0807c804722040c9879b00462acc4434193934220720a7c343060223443de414d86e628540c94147864227ca05ec4d70a6501f603e87a114c21e8a056c14f01fd01f63d0814d0f4623e43ce87a50efa01f40568b3d04a21ecc0e685f50bda1a0c18d814680fb1ee412887b3039a17d42f685ef0f4a02f43d080ad0a76163c34187a3057e23e4348879d06362a6c3538a53149e0eb403e8341095612b4257871304de15e441a8241071e07c418986a906421ebc176848d138d073644c87a4829b1e844d087a2817b1e9418d87a104a21ecc05686a7098602f43be814d0382073c57988fc829b1e8458487a2817b09443d987a50f422c7c1e686f9015a14ec2c786830926061445280bd039a053415a879d03aa21b43d142518f4208dc4cd87a28433107424783a88317307c1d683eb152102b605687a082df09d43b040ad8dfe05bc05687a506360862056c6ff015a05be3ce82f10f4502b63db87a50dfe110414785a90e7e0d1c52787a3064e0c94179877d14de2a6c0b783e300fa02b4379870b0ea61cd453d8049007e1ea421287770c421ecc1e585cf06f2062a10cc3f10f721e8c44c85e7149e10141ce87b3163e09441a3828d04c20864251833d04d612a2130c6a711320fcc0b98aff16f509461f887b90d4e22641f98a4f06420c9410c824b95fe2bec1d3421f8382094210cc4a3073a253423f86bf0d3a1eb427d8293085e097a0edc2a90bed04661438a8c81fb163c341861313f2) (q (ReplayFast.packedGroup 6 0x12742ef41db831e045400e80f9016a00a40e783291132179c2f785ed00e60f540ed80e90fee04d4341809500321ff41c8818b8316267a0e7c8f907ed0456014811503572fec3c24115831e00a4126842d00520bfc4778c1108c2045400787fb0a4e146c25684f7119e1482051c0a3067e076a0cfc60b0045063e01487f303aa21b440440e9873a100a054c8d105a500a605487c1005202d418f80e907aa255423c40e981521f04014831f031e1dfc00e87bd07ee12a40bb80b512aa11e404487cb091a22fc3538975050a098c26184cf09920c84192829501d21fa404b85e701fe040406a80d105da11641bf869905a20f441b9888f17b9063e054815b8f7e26843de4139863e04741a486a5064a17b458c83a6824f0c7c4aa40a387f210cc05187e3082614b2051c4250852028a08ec4cf187902a60548029016a1a5418f8b1f1632305c52780c9099e0e9a007c4d7001d02a605a802901520f540c740a38fc210cc0ad8127084a028c0e784e50b22152c149840081530474014819f015202261e585850896125c3f181390b2212bc26980890a621eac0934139895a13941b740a9833e00a408e81ab02720fe421987e10a5a056c21281270152073c272839d0a960d341df41cf8a3e07842c84139816a1fcc08e8787033e209c40481ab10420e640e781390532162410284af095a10bc2c842058b1213f425784ad067a082209cc4fb084a0b8409c833f0409073e4108049091a073c26e852d0a6210540b5820b04a311ac07f41cf904212a415f88b908c2248422181cf02ce0b3c1ce858305aa13fa104c25f040b0a4c2c841ab89ae134c2c884ad09ca06ac2c488088357139427d854c833f02d4014818f905e057e2f787e8823b1fcc4d08808805300a43e083c50efe1ef407b801d016a0474130847881bb201450487f680530f1410280dd023a0c2c1ea802902d6063c0cf82e1012213bc18d834911320c842f3826f09f900a605a85a50f0600a41ea863b01ee1f843fb804902be0c6c54d8899149e294c2fa855708120ea20afc0f707aa1f843fb8783003a050c0f8813d0356057c5ac87f0835703dc09e8141005e3194232411d87aa03dc27a806906fe0db452f83f90a46063c0cf8451023a06ac12f40dd816a0f1410280f704a200742a284f507ee01a422c8a5f07f212a40c7819f06e600bc0e080dd012204fc47e80c706760824176454595662012128c7990f06087e22c825114bd08161e2821f07aa1fcc07b84f50a8a01a41bf836d14be148c0c7819f08a208122a2c0f707aa1f8421983f9031e067c2968091084a13bc28f854504bd087e1e280b50b4a20bc3f980f708b2297c1b9821e8ae7148c0c7819f040b047410243c5885a16742b983c5100915ce07b819b07aa1f8420d45418e4e05021e2c0b50bde22641e2452f956602d21e2c19b00d21fca086c531021a0f2c497419585ea03cc0fb85c281e70cd420b82f5001212a40ca865f03fe23cc17283c5058e08bc1e580f28a530bdc3c940b5816a20021b1c3630a070ce41b8447f83ee0bd41af442b81ee10b42af841b022a043c09e83b7018e165429744278aea12d220dc0f7085a16ca1fac36509f60dc21f9c5d90bae1dca1f1c1f70b0d0ebe212822e816b02d4415841b05de205a16dc53303c61972143c36504df147432e4269832601a62ce80f70ae61162002c4db00d20502001c003000a034a12cc59d01ee0dfc1fc852884530cdc1af41a5845206340ce8371034907a60ce809082a706a456841458642140a05bc0ef11f502d605a81d510da205a05ac81713421e5405a8185016e1f3c612887e816f0dfc31d8be713421e5405a8185092607a41b682bf05a205ec3fa80b703821f3c12c839f093221bc134863301aa03fc07d8b85007e034c37d831b0e4a061424988a50d4e0d3c13184cb02a6109c0a24269823e0c6c44c86a715fe0fcc1d784c30b9a152c22c42598f2a06143e7884d094e11a45fb8287051a0c6c52983e2816b26840f4836d057e0b440bd87f503820dfc3ca87cf01ee167422c847f07f200bc05a83f5109a14a409f81411412046c0cf887f040b024417082da83d326843ca8aeb03d2081443741e995d605dc18f87cf0d0a123445f89750e7e1a9c1428287051a0c9c192887f152e130c26784c901320e9c3528abd0ba2174c07485e70db20aec3338315088604a434c84711099009e3fb86810b320e4436684eb09d209bc2bb857d0d6220042a0826906421fc421587bd0092082c24583e903d20e9c04f8026805b096412a802d00d5173e19f840f8526281213ec4fd09f6103c212827d095a281421782930cb909f61d687f082cb1fdc2c581350b320e7425e827d02ca13fa1f7c3350fe1087634083210d6613742998439096a1fc20cbc4eb09d2276c10e85f507de065a2e3c4890f9907ee44e81fa8b8b082c288839509c21f72286c4150a1a30ca1d6c335095213fa150c54703a2079415081c8870713ec394401d8636273400e432385520b0412d83890bce25cc100401d803a0b0416187f50bc60afc40b831b003a0b0c16083431016241407c87f50bc60e0c0178a5f0426255423c82a9116a096a15cc3831015007615c831b00390ae65b287f0803b1714014832314a6226435384c307e6007457f85e3101620041b98383163e1fdc09a83a7008a2d5200ec67b0052) (ReplayFast.packedGroup 6 0xae40b5835d027e2032056c5a50bde0b2c254833505de317c35182d303e2132c0e0878d05ae28dc0a184b280ef17bc2d289e1021a130c130403b804600441a18a610195008601480230022006c07c80210063230c3a7402185f604ca00dc02915d6004401180b5003617bc0108a610f09008617e82d303321504032824f0451006e008802300361344091401180522bac014810b01f20ca405a8023022a18ec2cf85ef0062084c16587f109520cd43cb8021073e086420e822712b60dd42e582650c8201dc008803b09862fd203bc41d0b3e17bc0b880ad021a082201dc60b071e004430689c307ce11a433b80e28043045407c83290fee17bc2cf82cb14d606bc35184c3007605c401081c500ee14f455483730da60af406b80fb017e119c33384990a0101de0e2807714d609cc20584b30e9a035c61b8214815b05c43238515043602b201dc59f0bde1a8c0d78797059629ac01d81c5029e00dc14486110c86102c133826d057a0c5c05d80c0829f060c2878265006f0e9c0a4846d155100c6011810b0f7a07dc07c83290fe212a419a82f5040211fc0b5818d033a024451881ff01aa00dc4bb80ff00621daa01dc5ef0b3e0b2c01081fd146e060c01d411581f2043e194880509a208940d5810f04260c1c1f7836502d606340ce809109de0eb427e84af095a1374502851505260faa087c80503561ef417a87f08217008c01480b5029e08143c18aeb0426083402fc199098604540328067066e04f41af837102ba043c08584a500bd08360d589e1100906ae2688225035508163c1802305ee1fc20a7c205004600a40a7820d09a21e0c0cc87bd070a1f1c19b800508760194329414f8f06053c011420d841a06ac0fb877e841b06ac0cc836284030cd44b24031807a00c2091c3430246032a0fec6a30a1e00820f4c18d03d106ae1b08369033a0cda0c8c2a306cd058e17b83350952064415b80e50121057e160836a820f14ec4a0855903820dcc1a9410182c62032074c01d039d038e2538460807709941d340238046041c0148185003a03e40748213016a038c0398aeb0926073c3f8803b0a76163c341831b14de0d2458f8aff079a294c58886f90e162e5413983a70e9a025c2398003020100ee2548aeb0b6e0e7422082030afe160433b803b0fee057c54c403b871e124c0c285a300762e0418d8349163e2bfc52986e282bf136c1898452827f107456e85550c81041e01180e9011606aa078c1510529038e2978022815321b43c2408b83120932011c0e9005202d405480f901e201cc47187f30046162c2c784bd073a07f457581d5039e038c10080670711008e471807301f22bac0ea81cf15060db4071866f00ce0e24191825304b6022c277824504f20dcc149802308b216442798106822f136c189859081e302d401480e90152124c07c859f0bde1fcc0ea815f039e23e41bf80e30cde0b0c08b80670d46130c22c82b9027e0dcc41084a701e2165420e8a150901075e12d806701c7038c59982d0836f278405a40a984261e1c3f981d5015100ce48e89048063019c0eb8031006503a601481b701f203a43e0801d0f7a04cc1664209809228a40a1420595d600a2010c49305961a8c2b0855b099614f42378020836f03a43bf81b703c326843df41b78f7a03a60748029049602d2084c36d06fe13d423284a5005e04240a084510b41042627a84a506fe0422086c5610d460dcc261880a81d300a457582b4815f105c11783830b8500de1728b4f05c500a60748029032a04340748029082e06dc03982b3006e02bc1b3808b09de13f428e84170566197427e84250822147c207403781d206dc039810d00520bec1598417006e197c27784fd050e10942e7403780520bec1808417006d06de08680e9005202d40af8417031f07dc0ed415382be02d208ac4c3028104360148337082e03a40a9802901d20bec1f740e98052105c0c780e908f2089408a81b709fa13bc08641b780520cd43df4115805203a423c8225082e04541b2842509f6105c32f851d09de097c28f849e822b109427d8417066e135421c81e10a3e28f2074c029016a03a42f7859f082e0452074c0b5005217bc19a80e8831f06dc1028029082e063c11784ad095e0cd427e8123100a2814277842f0cbe02f2102c029082e06dc0c781230412197c40284ef0409082620b833507e9081620b833504f9063e0148417031e081427e82090cbe0d94112881a841313bc40d4205882e13ec212837106ca197c28e881b09de097c28f8293143d063e014841706720cdc1b881a9103610e410282db031e14ca102c439084a13540f0851f143d06de05a85a50052105c2f781b7066a045608a87e903b5045620b8114836f02d42f780e98fd203a2072c0e5036e0834162870483b7064c1b2418f9036139422b4139882e1fc417b829e824f12f425684f909fd023626b808c822b0a141b8864309f6153a086c65f06c903a6014819300d2105c0748307006e140c1b440e981ee00a40c98417085a106c2af852b027a0edc08640a385ee0692014c18f022a02d401481db01f20814093807307aa022405181d510da05dc18f817d069e25d41318813101a168c44c81390bce011404f8ae701d108160bb831f01f21fc44ba834f0642098c093807307aa022405187fd00e612a43fb83990532068427f86710476)))) (q (q (ReplayFast.packedGroup 6 0x2d0425a835710861dac032807d018e28d2017c02f026e1efc17d87f0805f0044005802909261a0405a83430b4a032c3f885ef036e015c0d7837f0f2e19242618465038a0dcc5218a45043200da00ac0b507a21b4c2ac400b805e013c01780290022028c0cc82f70012141c530822506be0cc425a833300ca050403e8313024a002c00a81ec809f29843c1404586261192021c7090292010c1488a7a805f1e143f882fd026d00b6305825e805300bc016804f01ee00a40848805085a004402a8059086602ea014c02d00521d2c022402980d20fe402a8011005a0a9400e8029016a1694109804f01ee0fdc1bf8a5f08b207040bd837311fa15741c685b10a720f5c1ec85430cf901a6016808d008b02d402a802d00220a9458f804480ab00b43f98029042600b4017882f009e03dc2ce83f906fe20240348259057e15ca027c011005a013c21682a500aa24f418e8029002200b4027842d054a084c05a85a50906125c41383f91042012406d80b300de00bc08e8b1f163209cc391873708b2297c1b981c1074601c420340b3809202d42d280110a7612745d7848b0c3207cc1bb83c906ea0ecc2748166809f00a4016804f098600b404686a6809f004405a804f09ea1fcc352811d0bda2a8c60b8b19016a00441d381b902da2fa204ec175149a0e9a03bc681065a2cea038c09d157901be00880b50b921fca017c0b5005a00bc07b895500de1d2c15f826080df0c6c404402f816a17bc0088029005a00bc21683f912aa1a8c152831f025a04bc2388820809f0c7c27a87f2805f02d405b802d809e00b40d3842d08560bdc01787f0809f054c016842d005e201449e8437005a10b401781a700220874175402f85fa2c8403882d2805b00bc037804f07f200b449e84f4805b00bc037804f07f22014112843708660c743f489cd0bce119c3f0865d06fa197c0d4827b005901be00880f7032609a44028225086e08741b2404f805e013c5308783005202d440287f700de033c068831d0d96032408e8b1f081604a40e182bb062a06cc0a1406f80520044238816b06220c7403b404f8f0a00a4017821302fa1fc4406822b06fe013c49e8029042608ac406817d016a169400886810e5a11644098373074a122c18e86cb0192047458f872b02560942027c02f103610dc1128029016a1694008868108e225740b5836506421acc35884dd0c160b6c20a820b075211ac1b98813092e118a017c029016a17bc017815301ee064c13487f100de013c09e8b2d018e165425b404f832603dc1fc804f027a0504565846700ce0194071836a80df02d42d280110c26250405989f8809f0b142d882070ece28d43f384b4805f18ec01482130b96054c07b819304d2013c03785b9027a05041cc8b2d005e019c03283fd10161dac071c4b501af242c08d822c80df054c13487f0805302d4014806f01ae1f042f786a50d461ef418f84c30212087a058c0e10161035e03780290c7602d4135819300d21ef205bc5ef0d4a023618e859d0e9501be01480b5156601bc47c81bd101101be01480b50bde1a8c26189550fe60c740c987f1084e11fa027c7f7016a17bc00886a309861634019c72d0ff900a6014803301f2008c01487bc8067013c1fc80290efe00cc3e087bd0b3a01560bb831f02260042027c029009e10b402a82f309ea1ef202ac04f005211e43e082df0f79013e014801100661f041f880290efe1f1405a801100661f04179872d0f9614ec24e8619008b004405a831b11320c9c1f68a2d0d4e17d41418348806700a43df802903761ef2014c04f005211e4022803307860932019c3c30fe500a6019804f085a11e41548055049a075417f8597005223bc230802f06aa08d40f1825704ee16da02ac04f085a011423c82a900aa16dc3f981d511a200a411f40598336106a02ac0450066013c216809500aa23843f984550052055202ac045009e10b43f988d110ce1b6c2cb802916ba146c22e4033809e10b423c82a905f201542e0805900de2c7401983c680ab013c495804508f2093405a815908d20e640d082f9085a208402a825d03fe02342db86290b01023600880b50912168c21686810722128c2bb84a10c32065c465893a809f004402282a5011a0fe402788090fe228b42ce404f88f202342e083f90866004402282a9016e035c47c87fd009e0fc206bc479008a023405b85c107f210cc1548827009e108c3f9404f80221a0405a853b0b1e0d341de837311fa15642f385ed0bea196c30586b10af21abc0d884e9009e072a05bc3f90896035c0ea80b681af0fe421980110fe60bcc05dc0a102ae0fb2046c011008a0a9404687f101d22022046c04508f2023405d8423015a004205dc0bb012a125c22589d309b21182060c3270fe50236008804508f2023421180ad87e21fca046c095015a023405dc011054a23e405a858f0a76004434087fd01421fcc18d8181167a28fc58f8196811b004424b844b0d2e0234077847709ba13c436685910c16147c28c8926815b05ac00888f901431fcc18d811280ef10dc35384c30439011623c86dd037a1fc201dc77307e60eac13f8524805323bc608402383c21dfa010c0b50b1e257c09a401b8306011420f80a0802300a4575801b0052124c01080b50b4a008c008803b0bde02b409b807703822a0c168866f05561a8c03384c30282) (ReplayFast.packedGroup 6 0xa027c56b0005011e2b68002808715c4001403b8a92000a015c5470005005e13a8002802b16f4001400b8702000a003c5bf000500160018037000a1fcc00580070f7a0e6c00a804f0fee005c40283bb003610b418d86d511320c242b485e7117222cc60c8c130ed613e4123401b900a16b43f989bb063617cc2f58172802f000c1cd808707f609d400b877100a6079446e8084802b1fcc00580070f7a005450c8804802b000c07c85b1073609d40b7801703ca0744234844b01ce126c4b8876b0db611ec18c898305e6004e0b085048017000c3f983290f0600742d8839b015a002c40280130036011c3fb840d0b4e0d643de83bb01ba01240e082210ae207c41b9892d074a13e436f40138fe60ca400588050f062bac0c280430fee015400a85ad083a1f0c1dd8a710d42191a005c0690025001601b803b00161ff417b80590b62005c402802b066a013c3fb8489000a10b40d385c30fa20dc2002c7bd083a2bac0cc805f000a0d7c2888053050a13740cf85aa8057000c005801705ee16c41cd8067085a069c00d80b100560e643b581d1058a081c040832b0a4a160a033c50715d6028a00bc0030b620e6c04383fb046609d42b5839903ca21f446e888301c2236c03680168077000c01d833500b201bc40287bd00e2105c0938079140a24b41c9800306120e6c03387e90bce07942634079882e12bc1d7407180061e0c2d8839b15d6010c3fb821906e606d4022c0030626136c21a8a0500a60a842b8404380060e041e08435089a011201dc6810f060164194806f100a1ef42d4803b00361fdc024830900ce290c06487e90d96133c2f5809d04e604ac02189b901fd019e3968193027a0504596806700ca12d43b3888d058e035a01dc0110d021e0c02c832900de20143de85a900ae06bc01d87f7043210745228a430082183c2f586408077000c34085a9078200ec2f387fd0f2e138c0f7832f0c2d01be02c87bd0b6201a6001808706521e0c1cd823304ea05bc3fb8771038201242d6837302860e940f8899080b3000c2d8807f05ea01ea02ac0030fee123c10983b1002a2012029c4af095a2812027c003097a0f04252834b086a12bc118403b80060e6c1e085af046600ea023c4af084a134c2268078807f000c11b8a5e806f1fc4001839b0063000c153823705620ab4448888d06d6130c0c386a2805f000c153823705620ab444887a68053000c11b86348043000c07b82e88037000c0d183c10eee10d200ac0030f7a05343fb4013800609d41ac84050f7900462a980028017002417b849b10ae039c121884f14e9000e0148aeb0022002c44c800300520ad447c87f28023006c008831b005d004600d800b0042000c05a85ef08f2004c00d85ed0bce004401485370016026c2498185167a00c42898517082a285c01b88f9002900de3de84310fed00c605a80290022124c0c285f50bda131435080a714de251c1e78701012e121c5cc402f802202d40148aa315f6251c1e7402182b624ac1264015826600c2009c0150035002e01480110006002c00980470d46008426182a502121fc2009c00b00260044001802f006e0a94045815a806f004c0058021005f02d42c780030fe61a8c26181068017000c01480110016011c01082a50fe22f940844021800603e4010400b8022000c005800301f2006c010c01d07ee1fc200dc003016a17bc2f38029056a1fcc47181d503ad00561f88010802700441f880031011002e152815b03121fc2001c02f000629840088681001602d4014821309260d0c00a80fd100a089400986a317ea179c2fa8077003607ec2898511073e16d4286401b8052004427184e1141e1ff40c180208027298400580290926004434080b50686005407e84c50996004c15786e7006e1acc107803f00c6013c2598049104a0e9c5e1801a809f00a426584c505b21c4c05a853b0b4a004434088fd0386102c12085590d420af418a80c50ccd00fe05a80290b4a124c01f8a7f104a014a01bc0290022138c28587fd00431a5c008802909ce138c249829d055e0b64381871b0e1a008401b804908e2037c07f4037802200a427187fd09ba02d429d86810b4a124c56087f706f215ec24888fd03ea085c449401580221a0405a8029092600540db86a317ea22742fa80370d9a083c3d8861c806f004405a80290b4a124c26e84e309c2013c05380490b8a1c7460e80d8802b004434080b50052169426284cb00b217b429e8b1f14d6156c0e280550d66083c522830d106e0054024803703f21b5c2248221090e052201bc0c3017e257200ac0b50b4a00a45358493002a00dc0618b8480ab0044014849309ba138c2858055009e1c8c0248471173a1b5a02cc029099613140088681016a169405382730e3a0154107872b148a010a02ac011005213742718509072a082c027c7fd096e1fda010c001007e2a7a001c02f03760044005802909261a0405a87bd05ea06942838021009e291403b801300aa1a8c2fa8003005200442708bc50a260c840b5847e80ab004434080290f7a00840098077148a13142658002802702d429d80110d0217b458f86190baa0c3c3584003816a14ec0088681001600a424982f5074e0a7416c809303061bec38684b508fe063451880d501f611d40098003158203aa027c2f5034a07dc00886810b62080c2b285b704e2)) (q (ReplayFast.packedGroup 6 0x1fc1b9803d0915002640480018002298401780018002002409c8005001200043f88079001a18ec01b80d9032a1ef401c80050f0600dc3fb859300221a0c20b809500321ff41c883510972082c037842108320dcc0f3804f09ba19c4117400d801200043f88079006e00440068783100a001401b87f7082e025406c822500321ff41c8820b082a197430584e509de00ec502865f09ba02f2008c005012a006441f400d800a11e40008009082e00dc3fb87bd0652166400a82b3020e014c0228001001a0102004c0110012000400980370fee1fc417b8027063a00140528064804f001410987f105ee00dc3fb89f306420294491805c802700143418805044a1fc400985288023001400480370022009c51c84e909d60014234883f0b361a0c3fb878307222ba410583510972052420c8272804f001401b8011001200043fb8783100a0e441058415000a10dc01b8017044a19743058026802300140088a3909ba00dc000809500c61ff2009c017086e0c8419984b50d6210e401640118ffa00140008805086e00dc04a82250fe21a5c008832103b6001434180c90fd21b2c06788bd03bd00460028697006e1a0c04a80130d650026000805700d6069c004800500ce1ef2004c0f9000a00dc04a8011001101ae02b806b000a00dc3fb87bd0fe20bd4052406b800200dc02b8469107e00260028479006e1fdc3de8599001a0022032c0050c261a0c3588a3916321c5c047806480cf051c1c2406582a21d5a006c005044a005c21b8015016602dc07e8659020e0dcc20a8439075200f403f823905ea09dc13f821104ae0034035405780021ff402b8005000200dc04a8a3909ba018e24b89d30fe1015e00287bd08f2005401b8095002e03ac377860b0d9a004e26e81de801310dc05b8439002a0f8c0c784b5015d00063f880130012015c000405d800a066417b808480af001417b84a9066a2bac0cc80848003015c01b883d00021fdc3c1841d02f100060028057006e20f4004863b0fee1e0c3de811100f610744c48391035e000402480670e421c7c37486fd00c6291c04c817108e203fc05c80d2800300042b3847112ba28340b883d28013015c01b87f1001220f417a8013066a1fdc3c1841d02f203f40fb835f02d606740f4898b0242130c08f805c80af004c02b87f115d60cd40cc808b000a11e40cc803702060ffa02bcaeb0026043a020c1ab060e0054057403b800a1a4c331849480271fc401d8073006e004c002843f0c761a1c3fb878306521ef403d841d00ae28e427381af00e226242f5804080271fc4009803b800a00dc17b8095163600143fb86e10ff9004e03987f1000a00dc3fb87830f7a2014346804915d6089400b80050d0e00dc3fb83290f0601dc00987fd0722122c55a84e31702252430c81e6802700dc2258697002600ec16280e10226024c040825b0a8607a403284bf00ea12d40488c0902d1004e0028697012a02fc26d8313140a032c08d801307c1031601d80e1008d02fe00286970896025408f81b5111a016446e801301da2d5c06584bb019901ce03980370fe2002441e82f50c76141c01b87f70f0610740bc81a480e700dc3f8800905ea01cc00a82b3088a001407e80b300fe005c086805500ba07ac5dc40af800a0acc01b8017016603f412d805504aa019413b805d0471011607982f5015d00de022893d013900ae580802b006d027604e83f9018502765758045808a0082045c005066a0bdc004816309a20642042c35f053603941b8405f80d2002c252809d018e207c58080de806f03dc01b4045808a00c607d8679006101163f8805f008901c6002823d1265017e002803b0016022c07080bf010a11341898071134a1ff45ad84a900a6035a022c0050016041402f87fd09b60c4c06c8a05005603144028b5b09520112065c6710cf200ac623405f88ca19b4232880b0cee19cc22687f901d2046c02f8c46800f001c07e808501ce02d433586710cf2311c18980ca82231e0c3fb87bd12b6201202dc0a308c2055402d8110823b12bc0914013858e112c08e80ed16ae004c066411f80aa06d208ec34107bd01ee3de87830fee0864402406f8b5a1cba00ac01500e5010e3fc84af0626158c1ef84a7023e13cc26040378086118c40f806f0aa100a624787f6800b00dc002811d005201ec0778b09007d01ee2d882f100f5048e04b859100be010a08ec03714c20012001c94f0005004600885c680830044020411b868e000a08ac2dd000501360268002822706fc001410d88b6000a085c1cd000504262588002820f13b4001410590be000a040c081000503f60ec800281f70ab40014035806a000a07bc1c9000503be11b800281d7092400140e983ca000a073c3b50005038e14b800281c3074400140df8462000a06ecb730005036e00881c680f701ec00140d9886a000a06bc105000503460ee8002819f004429f40cb8ffe000a063c9450005031635a800281872bdc00140bf8276000a05dc011077102de0e98002816b0f9400140b387ba000a058c3db000502b65d0800281473064001409d971a000a04dc9c10005025e496800281270e5c001408b8726000a043cb9100050216483800280ff0d6c001407d80222352038c01111ad01be1a5800280db15bc00140698b76000a033c01106f5017e1a2800280b30e1c00140558716) (q (ReplayFast.packedGroup 5 0x22cc396805a801300c40044003800a001c23c81ad01a2075400a82ff0006042c0af806c801300240068013051e01440008009001a004c147863b0016006c3fb400b800e002c25280c301ba158c26d844f00562812006c013000e09343de40098012120c402848500520374082806900990026006801f000a1a0c00b839109be004c18d80050722166c004401f900a0014003805f012a1ff458d87f0802f001c402805f0fed003600f848308f2005c0068005000e11e402f8095002e120c242848f00fa21243e28109018a03ac23e836a803f004c00f831f099a05fc450834f0a2e027c13180f1115d007e00f847900421ff401287bd000a0e442cc8017002a0aa405980fd06e6011c1d08539082a2fbc24e4025800e11e402f81010f890086002800700be025400b84ab0896126c04d847d0ac6118c1b5809709ca12b422f401f800214dc23c80270f79007607c8006801b015447480e880131a0c05d40078002001c01680ef007e03ec00e80a8800f1e0c002802d000e0c7c006868302ee0ca41a789751632098c0048b6701ea1c5c047828b014e0abc4128a6702a2052c37286e7003e0184025813103ce130c019400980020014016800712ea0c8418f8b19001a1a0c0048805022a0f540b287f701121ff4008c3910175003657580078f0600140168683000e00240108011012a00643fb87fd0b320e44006835103150036002800700421fdc004809500321ff41c88599005a0044402800d0f7a0124105806f02320fa418d8a9b14a61022006c0050002166401783050019001e3c1802d006e001c3de831b14e1001e000802d030a124c01b863b0a6a002407e80070fee2b7426e87f10952009418d84ad028a229201bc783000220140168009003a124c0c280370f7a0c2c01d87f7009203fc06a87f109520b9c18d89128077000400b80690016021c063811708c900de00b8009002a03f405980b1015a031402a8043012d00b60188012804b00140008009050219c408e400980020a9400480ef007e073c436801d1011002600280010012201406089f280130004004803f0049002600082a5001200740e780248013009400482bf01f5009600080050fe218ec1528687005a04540be87f70b3200dc185801305e62cf43de80490e5a1ff41c884a30916082c27583e9081229741468447004a088c53e80da806f0004152802d0fe200be002863b002a04543fb8599012a005c05980eb01fa0aa4062837300aa011c1b5853901561ff42458bed18c100b600082a5002606140504027800a18ec00a8017016e02cc07e82a9016201640868659087a020c0f5401380021fca006c0050166) (ReplayFast.packedGroup 3 0x5000e002c00180010c76002401a80ef002a00e405a800e800706240034001800e001400080110012002c01a8095003210b42ce89a10006166c341808d163200344064011805a0c9c00280070002002c3418009085a167404686b10d4a1a9c58c80ce8007007400580030045003600280111025002e0058be50025002e006800b0c76084c00a400b80160024184400b800e00244028115001a084c164842d1166028c45c84671596248444680970016001c19f8009085a0204071845f0ff6192c326852a80170004181800a802b001c0028009059210b404e80a308c2248401c80e30ff1002e0038009085a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471599 : (runProg 6 (evenMask 217) (s2471599,get4 s2471599 0) p2471599).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h3 h22 h26 h27 h28 h29 h33 h58 h60 h62 h64 h74 h93 h94 h106 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u61 := (R u62 (R u57 (R u29 Z3112 29) 57) 62)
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
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2471599 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4028 u26 26),(R u1 Z5 1),(R u1 Z5 1)⟩,Z950,Z1957,Z2792⟩,⟨⟨(R u71 Z320 71),Z4157,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1175 71),Z2222,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R (R Z572 u28 28) u140 140),Z1437,Z2427,Z3425⟩,⟨Z775,(R u106 Z1752 106),Z2642,(R Z3941 u22 22)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4067,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z995 u28 28) u148 148),Z2030,Z2832⟩,⟨(R Z360 u136 136),Z1215,(R u106 Z2260 106),(R u62 Z3178 62)⟩,⟨Z638,Z1553,Z2468,Z3641⟩,⟨Z800,(R Z1839 u164 164),Z2659,(R Z3962 u26 26)⟩⟩,⟨⟨⟨Z156,Z4096,Z156,Z156⟩,(R (R Z1046 u5 5) u22 22),Z2061,(R (R Z2880 u64 64) u184 184)⟩,⟨(R u1 Z398 1),(R u121 Z1270 121),Z2325,Z3262⟩,⟨(R (R Z704 u74 74) u94 94),(R Z1605 u93 93),(R u57 Z2499 57),Z3752⟩,⟨Z864,Z1867,Z2692,Z3984⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z4122,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,(R u7 Z1135 7),(R (R u106 (R Z2166 u74 74) 106) u122 122),Z2911⟩,⟨Z522,Z1386,Z2385,Z3327⟩,⟨(R u71 Z746 71),(R Z1654 u94 94),(R (R Z2567 u58 58) u178 178),(R Z3902 u22 22)⟩,⟨Z907,(R u101 Z1899 101),(R u101 Z2745 101),(R Z4006 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4035 u27 27),(R u65 Z19 65),(R u65 Z19 65)⟩,Z961,(R u37 (R u7 Z1973 7) 37),(R Z2804 u126 126)⟩,⟨(R u71 Z328 71),Z1189,(R u60 Z2231 60),(R u57 Z3011 57)⟩,⟨Z591,(R Z1445 u124 124),Z2437,Z3500⟩,⟨Z780,(R u106 Z1756 106),Z2646,Z3947⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4072,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1000,Z2035,Z2837⟩,⟨(R u71 Z365 71),Z1221,Z2276,(R (R u62 (R (R Z3183 u58 58) u61 61) 62) u190 190)⟩,⟨Z659,Z1562,Z2479,Z3661⟩,⟨Z804,(R Z1844 u164 164),(R u60 Z2665 60),Z3968⟩⟩,⟨⟨⟨Z161,Z4106,Z161,Z161⟩,(R (R Z1073 u69 69) u93 93),(R (R Z2086 u33 33) u42 42),Z2886⟩,⟨(R u65 Z430 65),Z1316,(R u62 Z2339 62),Z3300⟩,⟨(R u7 Z716 7),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u121 Z2523 121),Z3757⟩,⟨Z891,(R u37 Z1873 37),(R Z2698 u124 124),Z3989⟩⟩,⟨⟨⟨Z293,Z4130,Z293,Z293⟩,(R u7 Z1146 7),Z2170,(R u121 Z2935 121)⟩,⟨Z531,Z1391,Z2394,Z3380⟩,⟨Z754,(R Z1658 u94 94),Z2583,Z3914⟩,⟨Z912,(R u37 Z1906 37),Z2754,(R Z4011 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4040 u27 27),(R u65 Z25 65),(R u65 Z25 65)⟩,Z969,(R u101 (R u71 Z1999 71) 101),Z2810⟩,⟨(R u71 (R Z333 u69 69) 71),Z1201,Z2241,(R u121 Z3038 121)⟩,⟨(R Z596 u74 74),(R (R (R u29 Z1470 29) u61 61) u157 157),(R (R Z2456 u64 64) u176 176),Z3519⟩,⟨Z790,Z1773,Z2650,Z3952⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4078,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1009,Z2053,Z2847⟩,⟨(R u71 Z369 71),Z1225,(R u101 Z2304 101),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨(R Z676 u142 142),Z1584,Z2484,Z3668⟩,⟨(R u1 Z814 1),Z1849,Z2676,Z3973⟩⟩,⟨⟨⟨Z181,Z4110,Z181,Z181⟩,Z1121,(R u121 Z2102 121),Z2898⟩,⟨Z451,(R (R (R Z1339 u74 74) u94 94) u122 122),(R Z2351 u42 42),(R (R Z3316 u124 124) u126 126)⟩,⟨(R u7 Z725 7),Z1637,Z2537,Z3823⟩,⟨Z897,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u37 Z2706 37),Z3994⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4142,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1161 71),(R Z2194 u171 171),(R u121 Z2939 121)⟩,⟨Z540,Z1422,Z2409,Z3386⟩,⟨Z765,(R u101 (R u65 Z1704 65) 101),(R Z2592 u122 122),Z3924⟩,⟨Z917,(R u37 Z1911 37),Z2765,(R (R Z4017 u26 26) u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4045 u27 27),(R u65 Z33 65),(R u65 Z33 65)⟩,Z976,Z2023,Z2817⟩,⟨(R u7 Z341 7),Z1209,(R u106 Z2251 106),(R Z3050 u124 124)⟩,⟨(R u29 Z605 29),(R u29 Z1503 29),Z2463,Z3613⟩,⟨Z796,Z1813,(R u60 Z2655 60),Z3956⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4088,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1019,Z2057,Z2858⟩,⟨(R u1 Z389 1),Z1235,(R u101 Z2316 101),Z3258⟩,⟨(R (R Z699 u74 74) u94 94),Z1589,Z2488,Z3692⟩,⟨(R u65 Z847 65),Z1858,Z2683,Z3979⟩⟩,⟨⟨⟨Z187,Z4118,Z187,Z187⟩,(R Z1126 u94 94),(R u106 Z2145 106),Z2907⟩,⟨Z497,Z1375,(R u106 Z2368 106),Z3321⟩,⟨(R u71 Z739 71),Z1649,(R (R Z2562 u58 58) u178 178),Z3868⟩,⟨Z903,(R u101 Z1892 101),(R u101 Z2732 101),(R (R Z4000 u22 22) u27 27)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4149,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1169 71),Z2218,(R u121 Z2943 121)⟩,⟨Z546,Z1428,Z2415,Z3415⟩,⟨Z771,(R (R Z1734 u33 33) u42 42),(R Z2616 u179 179),Z3932⟩,⟨(R (R Z943 u3 3) u27 27),(R u101 Z1936 101),Z2780,(R Z4023 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4029 u26 26),(R u1 Z6 1),(R u1 Z6 1)⟩,Z952,Z1958,Z2795⟩,⟨⟨(R u71 Z321 71),Z4158,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1177,Z2223,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z577,(R Z1442 u124 124),Z2430,Z3427⟩,⟨Z776,(R u106 Z1753 106),Z2643,(R Z3942 u26 26)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4068,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z996 u28 28) u148 148),Z2031,Z2833⟩,⟨(R u71 Z362 71),Z1217,(R u106 Z2262 106),(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨(R (R Z649 u69 69) u93 93),(R u29 Z1555 29),Z2470,Z3644⟩,⟨Z801,(R Z1841 u164 164),(R u60 Z2661 60),(R Z3963 u27 27)⟩⟩,⟨⟨⟨Z158,Z4102,Z158,Z158⟩,Z1050,Z2064,(R (R Z2881 u64 64) u184 184)⟩,⟨(R u1 Z402 1),(R u121 Z1271 121),Z2329,Z3263⟩,⟨Z705,Z1606,(R u57 Z2503 57),Z3753⟩,⟨Z868,Z1868,(R Z2694 u124 124),Z3986⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u22 22),Z4123,(R (R Z272 u5 5) u22 22),(R (R Z272 u5 5) u22 22)⟩,(R u7 Z1137 7),(R (R u106 (R Z2167 u74 74) 106) u122 122),(R u57 Z2926 57)⟩,⟨Z523,Z1388,Z2388,Z3328⟩,⟨(R u71 Z748 71),(R Z1655 u94 94),Z2573,(R Z3904 u26 26)⟩,⟨Z908,(R u101 Z1901 101),(R u101 Z2746 101),(R Z4007 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4037 u27 27),(R u65 Z21 65),(R u65 Z21 65)⟩,Z964,(R u37 (R u7 Z1974 7) 37),Z2806⟩,⟨(R u71 Z330 71),Z1191,Z2232,(R u57 Z3013 57)⟩,⟨(R Z593 u74 74),(R Z1446 u124 124),Z2439,Z3501⟩,⟨Z785,(R u106 Z1758 106),Z2647,Z3948⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4073,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1002,Z2048,Z2839⟩,⟨(R u71 Z366 71),Z1222,(R u37 Z2278 37),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨Z665,Z1563,Z2480,Z3663⟩,⟨Z805,Z1845,Z2666,Z3969⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4107,(R Z164 u3 3),(R Z164 u3 3)⟩,(R (R Z1075 u69 69) u93 93),(R u121 (R u106 Z2093 106) 121),Z2890⟩,⟨(R u65 Z431 65),(R (R Z1336 u94 94) u122 122),(R u62 Z2343 62),Z3310⟩,⟨(R u7 Z719 7),(R (R Z1630 u64 64) u160 160),(R u121 Z2525 121),Z3816⟩,⟨Z892,(R u37 Z1876 37),(R Z2699 u124 124),Z3991⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4131,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u7 Z1148 7),Z2188,(R u121 Z2936 121)⟩,⟨Z532,Z1392,Z2401,Z3382⟩,⟨Z758,(R u101 (R u65 Z1692 65) 101),(R Z2588 u122 122),Z3916⟩,⟨Z913,(R u37 Z1907 37),(R u62 Z2755 62),(R Z4012 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4042 u27 27),(R u65 Z26 65),(R u65 Z26 65)⟩,Z970,(R u101 (R u71 Z2000 71) 101),Z2811⟩,⟨Z334,Z1202,(R u60 Z2242 60),(R u121 Z3039 121)⟩,⟨Z597,(R (R (R u29 Z1471 29) u61 61) u157 157),(R (R Z2458 u64 64) u176 176),Z3524⟩,⟨Z791,(R (R Z1787 u3 3) u33 33),(R u60 Z2652 60),Z3953⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4080,(R Z87 u74 74),(R Z87 u74 74)⟩,Z1012,Z2054,Z2850⟩,⟨(R u71 Z370 71),Z1226,(R u101 Z2307 101),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨Z682,Z1585,Z2485,Z3670⟩,⟨(R u1 Z823 1),Z1855,Z2677,Z3974⟩⟩,⟨⟨⟨Z182,Z4113,Z182,Z182⟩,(R Z1123 u94 94),(R u121 Z2106 121),Z2899⟩,⟨(R (R Z465 u26 26) u42 42),(R (R (R Z1340 u74 74) u94 94) u122 122),(R u106 Z2356 106),Z3317⟩,⟨(R Z728 u143 143),Z1639,Z2541,Z3824⟩,⟨Z899,(R u101 Z1889 101),(R u37 Z2710 37),Z3995⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4146,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1163 71),(R Z2195 u171 171),(R u121 Z2940 121)⟩,⟨Z541,Z1423,Z2411,Z3388⟩,⟨Z768,Z1712,(R Z2593 u122 122),Z3926⟩,⟨Z921,(R u37 Z1913 37),(R u62 Z2767 62),(R Z4019 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4046 u27 27),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z982,Z2025,Z2824⟩,⟨(R u7 Z342 7),Z1210,(R u106 Z2253 106),(R u121 Z3142 121)⟩,⟨Z626,(R u62 (R u29 Z1504 29) 62),Z2464,Z3632⟩,⟨Z797,Z1814,(R u60 Z2656 60),Z3959⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4090,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1020,Z2058,Z2859⟩,⟨(R u1 Z392 1),(R u57 (R u29 Z1253 29) 57),(R u101 Z2317 101),Z3259⟩,⟨(R Z700 u74 74),Z1597,(R u57 Z2490 57),Z3696⟩,⟨(R u65 Z849 65),Z1861,Z2685,(R Z3980 u22 22)⟩⟩,⟨⟨⟨Z188,Z4119,Z188,Z188⟩,(R Z1128 u94 94),(R u106 Z2148 106),Z2908⟩,⟨Z500,Z1378,(R u106 Z2373 106),Z3322⟩,⟨(R u71 Z740 71),Z1650,(R (R Z2563 u58 58) u178 178),Z3896⟩,⟨Z904,(R u101 Z1895 101),(R u101 Z2736 101),(R Z4002 u22 22)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4152,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1171 71),Z2219,(R u121 Z2944 121)⟩,⟨(R (R Z569 u28 28) u140 140),Z1431,Z2418,Z3417⟩,⟨Z772,(R (R Z1737 u33 33) u42 42),(R Z2618 u179 179),Z3938⟩,⟨Z945,(R u101 Z1937 101),Z2783,(R Z4024 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4030 u26 26),(R u1 Z15 1),(R u1 Z15 1)⟩,Z954,(R u37 (R u7 Z1962 7) 37),Z2798⟩,⟨⟨(R u71 Z322 71),Z4161,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1182,(R u60 Z2229 60),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z579,(R Z1443 u124 124),Z2432,Z3469⟩,⟨Z777,Z1754,Z2644,(R Z3943 u27 27)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4069,(R u1 Z44 1),(R u1 Z44 1)⟩,Z997,Z2033,Z2834⟩,⟨(R u71 Z363 71),Z1219,(R u106 Z2264 106),(R (R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨(R (R Z651 u69 69) u93 93),(R u29 Z1556 29),Z2475,Z3645⟩,⟨Z802,(R Z1842 u164 164),(R u60 Z2662 60),Z3965⟩⟩,⟨⟨⟨Z159,Z4103,Z159,Z159⟩,Z1053,(R u57 Z2076 57),(R (R Z2884 u64 64) u184 184)⟩,⟨(R u1 Z405 1),(R u121 Z1276 121),(R u62 Z2332 62),Z3298⟩,⟨(R u7 Z713 7),Z1614,(R u121 Z2516 121),Z3754⟩,⟨Z880,Z1869,(R Z2695 u124 124),Z3987⟩⟩,⟨⟨⟨Z287,Z4124,Z287,Z287⟩,(R u7 Z1139 7),(R (R u106 (R Z2168 u74 74) 106) u122 122),(R u57 Z2927 57)⟩,⟨Z525,Z1389,Z2389,Z3353⟩,⟨(R u71 Z749 71),(R Z1656 u94 94),Z2577,(R Z3906 u27 27)⟩,⟨Z909,(R u101 (R Z1904 u69 69) 101),Z2748,(R Z4009 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4038 u27 27),(R u65 Z22 65),(R u65 Z22 65)⟩,Z966,(R u101 (R u71 Z1988 71) 101),Z2807⟩,⟨(R u71 Z331 71),Z1199,(R u60 Z2233 60),(R u121 Z3036 121)⟩,⟨(R Z594 u74 74),(R u29 Z1448 29),Z2444,Z3505⟩,⟨Z787,Z1761,Z2648,Z3949⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4074,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1004,Z2049,Z2841⟩,⟨(R u71 Z367 71),Z1223,(R u37 Z2281 37),Z3211⟩,⟨Z668,(R u29 Z1568 29),Z2482,Z3665⟩,⟨Z809,Z1846,(R u60 Z2667 60),Z3970⟩⟩,⟨⟨⟨Z178,Z4108,Z178,Z178⟩,Z1108,(R u121 (R u106 Z2096 106) 121),Z2891⟩,⟨(R Z436 u74 74),(R (R (R Z1337 u74 74) u94 94) u122 122),(R u62 Z2345 62),(R (R Z3311 u124 124) u126 126)⟩,⟨(R u7 Z722 7),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 Z2529 121),Z3820⟩,⟨Z894,(R u37 Z1879 37),Z2700,Z3992⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4140,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u7 Z1149 7),(R Z2191 u171 171),(R u121 Z2937 121)⟩,⟨Z535,Z1393,Z2404,Z3384⟩,⟨Z761,(R u101 (R u65 Z1698 65) 101),(R Z2589 u122 122),Z3919⟩,⟨Z914,(R u37 Z1908 37),(R u62 Z2758 62),(R Z4013 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4043 u27 27),(R u65 Z31 65),(R u65 Z31 65)⟩,Z971,Z2011,Z2813⟩,⟨(R u7 Z339 7),(R Z1205 u22 22),(R u60 Z2243 60),(R u121 Z3040 121)⟩,⟨(R Z598 u74 74),(R (R (R u29 Z1472 29) u61 61) u157 157),(R (R Z2460 u64 64) u176 176),Z3545⟩,⟨Z794,(R (R Z1791 u3 3) u33 33),Z2653,Z3954⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4083,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1017,Z2055,Z2855⟩,⟨Z386,Z1227,(R u101 Z2311 101),Z3253⟩,⟨Z687,Z1586,Z2486,Z3689⟩,⟨(R u65 Z840 65),Z1856,Z2679,Z3975⟩⟩,⟨⟨⟨Z184,Z4116,Z184,Z184⟩,(R Z1124 u94 94),(R u121 Z2109 121),Z2905⟩,⟨Z493,Z1372,(R u106 Z2362 106),Z3318⟩,⟨(R u71 Z733 71),Z1641,Z2548,Z3854⟩,⟨Z901,(R u101 Z1890 101),(R (R Z2722 u61 61) u181 181),Z3998⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4147,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1165 71),Z2201,(R u121 Z2941 121)⟩,⟨Z544,Z1425,Z2412,Z3390⟩,⟨Z769,Z1724,Z2594,Z3928⟩,⟨Z924,(R u101 Z1932 101),(R u62 Z2770 62),(R Z4021 u26 26)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4049 u27 27),Z35,Z35⟩,(R (R Z992 u28 28) u148 148),Z2028,Z2829⟩,⟨(R u7 Z343 7),Z1212,Z2254,(R u121 Z3143 121)⟩,⟨Z629,(R u62 (R u29 Z1510 29) 62),Z2465,Z3633⟩,⟨Z798,Z1817,Z2657,Z3960⟩⟩,⟨⟨⟨Z141,Z4092,Z141,Z141⟩,Z1021,Z2059,Z2862⟩,⟨(R u1 Z395 1),(R u57 (R u29 Z1254 29) 57),(R u101 Z2320 101),Z3260⟩,⟨(R (R Z701 u74 74) u94 94),Z1598,(R u57 Z2493 57),Z3706⟩,⟨(R u65 Z854 65),Z1865,Z2686,(R Z3981 u26 26)⟩⟩,⟨⟨⟨Z189,Z4120,Z189,Z189⟩,Z1129,(R u106 Z2154 106),Z2909⟩,⟨(R (R Z514 u3 3) u27 27),Z1379,Z2382,Z3323⟩,⟨(R u71 Z742 71),Z1651,(R (R Z2565 u58 58) u178 178),Z3898⟩,⟨Z905,(R u101 Z1896 101),(R u101 Z2738 101),(R Z4004 u22 22)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4153,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u71 Z1172 71),Z2220,(R (R u121 Z2945 121) u122 122)⟩,⟨(R (R Z570 u28 28) u140 140),Z1432,Z2420,Z3420⟩,⟨Z773,(R u106 Z1749 106),(R Z2619 u179 179),Z3939⟩,⟨Z947,(R u101 Z1938 101),Z2786,(R Z4026 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R Z4033 u26 26),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z958,(R u37 (R u7 Z1971 7) 37),(R Z2800 u126 126)⟩,⟨⟨(R u71 Z327 71),Z4164,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1187,Z2230,(R u57 Z3010 57)⟩,⟨Z581,(R Z1444 u124 124),Z2435,Z3488⟩,⟨Z778,(R u106 Z1755 106),Z2645,Z3945⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4071,(R u1 Z45 1),(R u1 Z45 1)⟩,Z999,Z2034,Z2836⟩,⟨(R u71 Z364 71),Z1220,(R Z2274 u124 124),(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨Z652,(R u29 Z1557 29),Z2477,Z3651⟩,⟨Z803,(R Z1843 u164 164),(R u60 Z2664 60),Z3967⟩⟩,⟨⟨⟨Z160,Z4104,Z160,Z160⟩,Z1056,(R u57 Z2080 57),(R (R Z2885 u64 64) u184 184)⟩,⟨(R u65 Z424 65),(R u121 Z1277 121),Z2333,Z3299⟩,⟨(R u7 Z714 7),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u121 Z2519 121),Z3756⟩,⟨(R (R Z889 u22 22) u26 26),Z1870,(R Z2697 u124 124),Z3988⟩⟩,⟨⟨⟨Z290,Z4125,Z290,Z290⟩,(R u7 Z1145 7),(R (R u106 (R Z2169 u74 74) 106) u122 122),(R (R (R (R u57 Z2929 57) u58 58) u61 61) u185 185)⟩,⟨Z529,Z1390,Z2392,Z3372⟩,⟨(R u71 Z751 71),Z1657,Z2579,Z3910⟩,⟨Z910,Z1905,Z2753,(R Z4010 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4039 u27 27),(R u65 Z23 65),(R u65 Z23 65)⟩,Z967,(R u101 (R u71 Z1997 71) 101),Z2808⟩,⟨(R u71 Z332 71),Z1200,(R u60 Z2240 60),(R u121 Z3037 121)⟩,⟨(R Z595 u74 74),(R u29 Z1449 29),Z2450,Z3506⟩,⟨Z788,Z1765,(R u60 Z2649 60),Z3950⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4075,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1008,Z2051,Z2843⟩,⟨(R u71 Z368 71),Z1224,(R u37 Z2285 37),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨Z671,(R u29 Z1569 29),Z2483,Z3666⟩,⟨Z811,Z1848,Z2674,Z3972⟩⟩,⟨⟨⟨Z179,Z4109,Z179,Z179⟩,Z1114,(R u121 (R u106 Z2100 106) 121),Z2896⟩,⟨Z441,(R (R Z1338 u74 74) u122 122),(R u62 Z2349 62),(R (R Z3313 u124 124) u126 126)⟩,⟨(R u7 Z723 7),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u121 Z2532 121),Z3822⟩,⟨Z895,(R u37 Z1880 37),(R u37 Z2703 37),Z3993⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4141,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u71 Z1158 71),(R Z2193 u171 171),(R u121 Z2938 121)⟩,⟨Z538,Z1421,Z2408,Z3385⟩,⟨Z764,(R u101 (R u65 Z1703 65) 101),(R Z2591 u122 122),Z3920⟩,⟨Z916,(R u37 Z1910 37),(R u62 Z2764 62),(R Z4016 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4044 u27 27),(R u65 Z32 65),(R u65 Z32 65)⟩,Z973,Z2022,Z2815⟩,⟨(R u7 Z340 7),(R Z1206 u22 22),(R u106 Z2250 106),(R u121 Z3041 121)⟩,⟨Z599,(R (R (R u29 Z1473 29) u61 61) u157 157),(R (R Z2461 u64 64) u176 176),Z3550⟩,⟨Z795,Z1799,Z2654,Z3955⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4084,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1018,Z2056,Z2856⟩,⟨Z387,Z1228,(R u101 Z2313 101),Z3257⟩,⟨Z693,Z1588,Z2487,Z3690⟩,⟨(R u65 Z843 65),Z1857,Z2680,Z3976⟩⟩,⟨⟨⟨Z186,Z4117,Z186,Z186⟩,Z1125,(R u106 Z2144 106),Z2906⟩,⟨Z494,Z1373,(R u106 Z2366 106),Z3319⟩,⟨(R u71 Z736 71),Z1642,Z2560,Z3866⟩,⟨Z902,(R u101 Z1891 101),(R u101 Z2729 101),(R (R Z3999 u22 22) u26 26)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4148,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u71 Z1167 71),Z2217,(R u121 Z2942 121)⟩,⟨Z545,Z1426,Z2414,Z3413⟩,⟨Z770,Z1728,(R Z2615 u179 179),Z3930⟩,⟨(R (R Z938 u3 3) u27 27),(R u101 Z1933 101),(R Z2776 u22 22),(R Z4022 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4066,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z994 u28 28) u148 148),Z2029,Z2830⟩,⟨(R u7 Z344 7),Z1213,Z2258,(R (R Z3155 u93 93) u126 126)⟩,⟨Z632,(R u62 Z1516 62),Z2466,Z3635⟩,⟨Z799,Z1818,(R u60 Z2658 60),(R Z3961 u22 22)⟩⟩,⟨⟨⟨Z155,Z4094,Z155,Z155⟩,Z1022,Z2060,Z2863⟩,⟨(R u1 Z396 1),(R u121 Z1265 121),(R u101 Z2322 101),Z3261⟩,⟨(R (R Z703 u74 74) u94 94),(R Z1603 u93 93),(R u57 Z2497 57),Z3746⟩,⟨Z859,Z1866,Z2689,(R Z3982 u27 27)⟩⟩,⟨⟨⟨Z190,Z4121,Z190,Z190⟩,(R u7 Z1132 7),(R (R u106 Z2164 106) u122 122),Z2910⟩,⟨(R (R Z519 u3 3) u27 27),Z1384,Z2383,Z3324⟩,⟨(R u71 Z745 71),(R Z1653 u94 94),(R (R Z2566 u58 58) u178 178),Z3900⟩,⟨Z906,(R u101 Z1898 101),(R u101 Z2742 101),(R Z4005 u22 22)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4154,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1174 71),Z2221,Z2999⟩,⟨(R (R Z571 u28 28) u140 140),Z1434,Z2424,Z3424⟩,⟨Z774,Z1750,Z2641,Z3940⟩,⟨Z948,(R u101 Z1939 101),Z2791,(R Z4027 u26 26)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471599 ok2471599)
