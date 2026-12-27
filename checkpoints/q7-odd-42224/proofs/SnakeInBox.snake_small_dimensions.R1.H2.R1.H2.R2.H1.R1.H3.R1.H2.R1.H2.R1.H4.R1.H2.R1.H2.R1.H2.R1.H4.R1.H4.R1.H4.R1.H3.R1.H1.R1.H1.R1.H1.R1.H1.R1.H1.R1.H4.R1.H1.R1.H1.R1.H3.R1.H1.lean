import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s2481405 : Store4 := (node (node (node (node (node (lf 155653) (lf 1450033) (lf 9445746397716005191840) (lf 123158187999296)) (node (lf 7674638256168252833928) (lf 106115624206496) (lf 1941613) (lf 7674638256168252833928)) (node (lf 2214846487) (lf 5436448841) (lf 8389615723) (lf 2214846487)) (node (lf 11611185315) (lf 14698569883) (lf 3309863) (lf 11611185315))) (node (node (lf 13221798021) (lf 1466419) (lf 59930162274341) (lf 13221798021)) (node (lf 46732801155093) (lf 125907571875973) (lf 130307900350637) (lf 46732801155093)) (node (lf 35736342749213) (lf 14698586323) (lf 2089087) (lf 35736342749213)) (node (lf 15503581351) (lf 68725718491165) (lf 3244369) (lf 15503581351))) (node (node (lf 9887797112474236461060) (lf 1482930) (lf 495453140528414758) (lf 9887797112474236461060)) (node (lf 17593863946248) (lf 40136939708425) (lf 140203773485287) (lf 17593863946248)) (node (lf 88521357631641) (lf 120960776315090) (lf 141304291655872) (lf 88521357631641)) (node (lf 15771984035) (lf 139103053717661) (lf 105563317338136) (lf 15771984035))) (node (node (lf 1433759) (lf 12953575583) (lf 860261) (lf 1433759)) (node (lf 1286173) (lf 5436448837) (lf 1007667) (lf 1286173)) (node (lf 1335331) (lf 119311441764553) (lf 3244301) (lf 1335331)) (node (lf 1433647) (lf 140202833862871) (lf 117659824472116) (lf 1433647)))) (node (node (node (lf 1335443) (lf 35737416605713) (lf 7181475939) (lf 138551887888456)) (node (lf 10403111059) (lf 1153027620231053472) (lf 68726792478821) (lf 10403111059)) (node (lf 6375596055) (lf 6510223377) (lf 2072701) (lf 6375596055)) (node (lf 12148121765) (lf 68725987057755) (lf 3195205) (lf 12148121765))) (node (node (lf 40133852274697) (lf 12148170915) (lf 486445941139210276) (lf 40133852274697)) (node (lf 1237015) (lf 954875284611965060) (lf 130307497500845) (lf 1237015)) (node (lf 53330676293663) (lf 14698569875) (lf 69827176415294) (lf 53330676293663)) (node (lf 1044931881714614408) (lf 139103322218715) (lf 3211615) (lf 1044931881714614408))) (node (node (lf 95118293082253) (lf 12819194011) (lf 9076870068535266394310) (lf 95118293082253)) (node (lf 118757524684936) (lf 468418346611163204) (lf 139654017663150) (lf 118757524684936)) (node (lf 123705863954585) (lf 1761367) (lf 3195139) (lf 123705863954585)) (node (lf 216197523944275980) (lf 9298167940976408625308) (lf 125354526933016) (lf 216197523944275980))) (node (node (lf 2214731785) (lf 17114325167) (lf 128108608659657) (lf 2214731785)) (node (lf 414348759850500108) (lf 7315497029) (lf 67076786634802) (lf 414348759850500108)) (node (lf 11208532131) (lf 123709622493385) (lf 3260687) (lf 11208532131)) (node (lf 4228243499) (lf 53332690051105) (lf 1572928) (lf 4228243499)))) (node (node (node (lf 2483101701) (lf 11215908654132681342992) (lf 15504023779) (lf 125358687682646)) (node (lf 46730922074131) (lf 55531042086981) (lf 7315693613) (lf 46730922074131)) (node (lf 12819112095) (lf 114912656949392) (lf 68727664902236) (lf 12819112095)) (node (lf 15369412773) (lf 53332555767885) (lf 3227975) (lf 15369412773))) (node (node (lf 10268778629) (lf 1482805) (lf 1062977070778040484) (lf 10268778629)) (node (lf 1252047977422446610) (lf 179226167279687) (lf 1135037413930401964) (lf 1252047977422446610)) (node (lf 53328528777233) (lf 50583239802948) (lf 1153061708849987774) (lf 53328528777233)) (node (lf 1400875) (lf 139103053766813) (lf 3211631) (lf 1400875))) (node (node (lf 112711552966797) (lf 12752076954) (lf 9076870068535266164902) (lf 112711552966797)) (node (lf 10671595675) (lf 128107668906183) (lf 7315529777) (lf 10671595675)) (node (lf 123705863938201) (lf 122610110881943) (lf 3285391) (lf 123705863938201)) (node (lf 97318390292621) (lf 69825498701911) (lf 105563585773596) (lf 97318390292621))) (node (node (lf 5436088337) (lf 35738356162593) (lf 128108541542600) (lf 5436088337)) (node (lf 121506840682637) (lf 14027432077) (lf 1859795) (lf 121506840682637)) (node (lf 29140078338083) (lf 1008925627905638600) (lf 3277079) (lf 29140078338083)) (node (lf 12819243183) (lf 53332622934048) (lf 1835104) (lf 12819243183)))) (node (node (node (lf 4630814725) (lf 12953460909) (lf 15504007331) (lf 4630814725)) (node (lf 29139004497941) (lf 11953940565911115702276) (lf 68726792429645) (lf 29139004497941)) (node (lf 14966579355) (lf 5704933395) (lf 17181941996) (lf 14966579355)) (node (lf 1368103) (lf 53332555702301) (lf 3244363) (lf 1368103))) (node (node (lf 13490069641) (lf 29140413874196) (lf 1062977070777794724) (lf 13490069641)) (node (lf 117658348609682) (lf 14362935495) (lf 8523735143) (lf 117658348609682)) (node (lf 53330676293657) (lf 50583239688212) (lf 141304359002305) (lf 53330676293657)) (node (lf 15772000427) (lf 123709890863261) (lf 3187075) (lf 15772000427))) (node (node (lf 253969) (lf 69823350956063) (lf 57731273498697) (lf 253969)) (node (lf 10671579283) (lf 1794253) (lf 60480119504944) (lf 10671579283)) (node (lf 106113677861009) (lf 9076770979996205891734) (lf 3211529) (lf 106113677861009)) (node (lf 1062946280693907620) (lf 12913153249393756520478) (lf 138550008840236) (lf 1062946280693907620))) (node (node (lf 14026940557) (lf 4362469408) (lf 16040960235) (lf 14026940557)) (node (lf 990879889489084556) (lf 15906611405) (lf 17114783975) (lf 990879889489084556)) (node (lf 55528894341157) (lf 6241869907) (lf 3178789) (lf 55528894341157)) (node (lf 16040452267) (lf 123710025179297) (lf 2080894) (lf 16040452267))))) (node (node (node (node (lf 141839281831940) (lf 35737416622125) (lf 9445746397716005126304) (lf 125357211287616)) (node (lf 1543675923) (lf 140750441922736) (lf 7315742821) (lf 1543675923)) (node (lf 4228128799) (lf 6510223437) (lf 8389615707) (lf 4228128799)) (node (lf 12148056227) (lf 999920078253867162) (lf 3178801) (lf 12148056227))) (node (node (lf 882795696314450053) (lf 3557187619) (lf 486445941139456068) (lf 882795696314450053)) (node (lf 29139004465157) (lf 125908377247941) (lf 139104127639725) (lf 29139004465157)) (node (lf 53328528793629) (lf 14295916691) (lf 69827243663423) (lf 53328528793629)) (node (lf 126455515504802) (lf 105180088500219139439820828) (lf 3178845) (lf 126455515504802))) (node (node (lf 9887797121270329483268) (lf 12148162724) (lf 468430992672604198) (lf 9887797121270329483268)) (node (lf 17593863929864) (lf 57729259986953) (lf 140203773485231) (lf 17593863929864)) (node (lf 106113677910173) (lf 118761551708356) (lf 141304157438144) (lf 106113677910173)) (node (lf 1053937981860438178) (lf 139103053652125) (lf 109961363914776) (lf 1053937981860438178))) (node (node (lf 11678236816) (lf 17114341567) (lf 7047258185) (lf 11678236816)) (node (lf 18143888236565) (lf 6241787981) (lf 811091) (lf 18143888236565)) (node (lf 2617548835) (lf 119311441764505) (lf 3162383) (lf 2617548835)) (node (lf 3288719399) (lf 140202833862815) (lf 123157382692916) (lf 3288719399)))) (node (node (node (lf 10872832132) (lf 4362477613) (lf 6778806307) (lf 123159530176596)) (node (lf 12013723795) (lf 140750441808032) (lf 68726792478765) (lf 12013723795)) (node (lf 6375858207) (lf 12396644407632368042000) (lf 68727664902236) (lf 6375858207)) (node (lf 11611185285) (lf 53332555816989) (lf 3227973) (lf 11611185285))) (node (node (lf 1188963496839159812) (lf 12148170899) (lf 130307497681093) (lf 1188963496839159812)) (node (lf 47830433718291) (lf 1026932878649892996) (lf 139104127393965) (lf 47830433718291)) (node (lf 35736342732825) (lf 1744981) (lf 69826371108926) (lf 35736342732825)) (node (lf 127554490237064) (lf 123709890977949) (lf 3277151) (lf 127554490237064))) (node (node (lf 112711552868493) (lf 12013887643) (lf 9076870068535266394278) (lf 112711552868493)) (node (lf 118757994471560) (lf 468414498119122952) (lf 7449976881) (lf 118757994471560)) (node (lf 123708011454623) (lf 51682885648454) (lf 3227907) (lf 123708011454623)) (node (lf 486415151055323172) (lf 1826911) (lf 138548666662936) (lf 486415151055323172))) (node (node (lf 3288473609) (lf 17114325151) (lf 15638257893) (lf 3288473609)) (node (lf 88521223397517) (lf 7315628109) (lf 2023651) (lf 88521223397517)) (node (lf 11476983971) (lf 123709622493337) (lf 3326223) (lf 11476983971)) (node (lf 4228243495) (lf 53332689952801) (lf 1638472) (lf 4228243495)))) (node (node (node (lf 4630585349) (lf 11879702701) (lf 15772459235) (lf 138553498501216)) (node (lf 29139004465171) (lf 55531042021381) (lf 8389501005) (lf 29139004465171)) (node (lf 14966595743) (lf 1728595) (lf 8389492828) (lf 14966595743)) (node (lf 15369281669) (lf 68725987057749) (lf 3342663) (lf 15369281669))) (node (node (lf 13490004101) (lf 29140480991253) (lf 8707908163813707907236) (lf 13490004101)) (node (lf 118207768879251) (lf 179227241021511) (lf 1957999) (lf 118207768879251)) (node (lf 53330676293661) (lf 50583239802900) (lf 1153061708313116862) (lf 53330676293661)) (node (lf 96218878664867) (lf 139103322218709) (lf 3285391) (lf 96218878664867))) (node (node (lf 918820095555379332) (lf 11946770586) (lf 9076870067985174806694) (lf 918820095555379332)) (node (lf 10537361555) (lf 8560262138234951729288) (lf 60480388137040) (lf 10537361555)) (node (lf 106113677893777) (lf 9076798002144061571270) (lf 3326211) (lf 106113677893777)) (node (lf 95119232770189) (lf 53332690001951) (lf 138548935098396) (lf 95119232770189))) (node (node (lf 5436219409) (lf 4362584112) (lf 1925227) (lf 5436219409)) (node (lf 87971467575436) (lf 14832738501) (lf 1859763) (lf 87971467575436)) (node (lf 55528357404707) (lf 1008925627905540248) (lf 3195163) (lf 55528357404707)) (node (lf 16040468655) (lf 53332622835744) (lf 1867876) (lf 16040468655)))) (node (node (node (lf 9463472261) (lf 11879686289) (lf 15772442787) (lf 9463472261)) (node (lf 46731190542357) (lf 117111747322053) (lf 68726792429613) (lf 46731190542357)) (node (lf 12819095703) (lf 6107619411) (lf 17181941980) (lf 12819095703)) (node (lf 161631296610338) (lf 68725987057693) (lf 3260747) (lf 161631296610338))) (node (node (lf 13490135177) (lf 29140413874196) (lf 1892455) (lf 13490135177)) (node (lf 1253401) (lf 15436677319) (lf 7449927727) (lf 1253401)) (node (lf 53330676293649) (lf 119311307530437) (lf 141304358772929) (lf 53330676293649)) (node (lf 11745452195) (lf 139103322218653) (lf 3219847) (lf 11745452195))) (node (node (lf 385041) (lf 1432179870104141854) (lf 860263) (lf 385041)) (node (lf 14698143899) (lf 1925325) (lf 59380607877168) (lf 14698143899)) (node (lf 123705863905425) (lf 9076798002144061472918) (lf 3227913) (lf 123705863905425)) (node (lf 1062946280693907596) (lf 12913288357932669026334) (lf 1474612) (lf 1062946280693907596))) (node (node (lf 10805715081) (lf 141300197744817) (lf 15906726059) (lf 10805715081)) (node (lf 120956816408716) (lf 14832738445) (lf 17114783959) (lf 120956816408716)) (node (lf 55528894275589) (lf 4501428942933745877018) (lf 3227941) (lf 55528894275589)) (node (lf 12819226791) (lf 141302345474265) (lf 109964048269376) (lf 12819226791))))) (node (node (node (node (lf 1204357) (lf 3288719405) (lf 9445746397715736690848) (lf 138551351017536)) (node (lf 1812111379) (lf 140750441922720) (lf 8389501035) (lf 1812111379)) (node (lf 6375612447) (lf 6510223433) (lf 8523833451) (lf 6375612447)) (node (lf 15369281699) (lf 1810525) (lf 3277119) (lf 15369281699))) (node (node (lf 1122313) (lf 3557187603) (lf 486445941139456036) (lf 1122313)) (node (lf 46732801187861) (lf 117111747289221) (lf 139104127590605) (lf 46732801187861)) (node (lf 35736342749209) (lf 14698602707) (lf 69827176546398) (lf 35736342749209)) (node (lf 96768164659336) (lf 105181121531399715726917660) (lf 3195229) (lf 96768164659336))) (node (node (lf 86321394720901) (lf 1482916) (lf 495453140528185382) (lf 86321394720901)) (node (lf 87971199107208) (lf 57729796874309) (lf 140203773452463) (lf 87971199107208)) (node (lf 123705863954589) (lf 120960574963908) (lf 3162371) (lf 123705863954589)) (node (lf 1417261) (lf 9298167940976811344076) (lf 116558433779736) (lf 1417261))) (node (node (lf 1187857) (lf 140200686117039) (lf 7047258185) (lf 1187857)) (node (lf 3394345040695296950284) (lf 5436448781) (lf 811059) (lf 3394345040695296950284)) (node (lf 3422855203) (lf 123709622509721) (lf 3211535) (lf 3422855203)) (node (lf 4228259887) (lf 1144037465621479582) (lf 125356405981236) (lf 4228259887)))) (node (node (node (lf 872488965) (lf 3288702993) (lf 7181492323) (lf 125358553464916)) (node (lf 12013756563) (lf 1613893) (lf 8389501029) (lf 12013756563)) (node (lf 10805829787) (lf 123709085524113) (lf 8389607532) (lf 10805829787)) (node (lf 15369347237) (lf 68725718605909) (lf 3342661) (lf 15369347237))) (node (node (lf 1188989885118226436) (lf 1466531) (lf 130307766132933) (lf 1188989885118226436)) (node (lf 47830836387863) (lf 1630279) (lf 1135037413930598604) (lf 47830836387863)) (node (lf 53328528777241) (lf 46734814781461) (lf 1153061708850118878) (lf 53328528777241)) (node (lf 127555161342088) (lf 139103053766869) (lf 3318163) (lf 127555161342088))) (node (node (lf 95118293049477) (lf 12752142506) (lf 8781695141208057757862) (lf 95118293049477)) (node (lf 1270031589472165906) (lf 468418346611163144) (lf 7449747505) (lf 1270031589472165906)) (node (lf 88521223381137) (lf 51682885648406) (lf 3252619) (lf 88521223381137)) (node (lf 3984712917445207425036) (lf 53332690034775) (lf 98966515908636) (lf 3984712917445207425036))) (node (node (lf 5435957257) (lf 1144019871287591070) (lf 15638257865) (lf 5435957257)) (node (lf 121506840682651) (lf 7315496973) (lf 2023635) (lf 121506840682651)) (node (lf 8338730055520019054755) (lf 119311307448473) (lf 3211543) (lf 8338730055520019054755)) (node (lf 7449468967) (lf 53332555735073) (lf 1736788) (lf 7449468967)))) (node (node (node (lf 2483200005) (lf 106114751783085) (lf 15369789603) (lf 126459138850916)) (node (lf 46731190509587) (lf 11953868503918762827780) (lf 8389500973) (lf 46731190509587)) (node (lf 10671579287) (lf 5839167571) (lf 141304224653533) (lf 10671579287)) (node (lf 99517413499013) (lf 53332555767837) (lf 3162443) (lf 99517413499013))) (node (node (lf 10268844169) (lf 3557179428) (lf 1044961022799544484) (lf 10268844169)) (node (lf 118208171548823) (lf 179227241136199) (lf 7449960551) (lf 118208171548823)) (node (lf 35736342700049) (lf 46734747664404) (lf 1148553160883421374) (lf 35736342700049)) (node (lf 11745468587) (lf 123709890928797) (lf 3309935) (lf 11745468587))) (node (node (lf 918828891648401540) (lf 1564735) (lf 7047274597) (lf 918828891648401540)) (node (lf 120407060603027) (lf 745549) (lf 60480388137008) (lf 120407060603027)) (node (lf 123705863938193) (lf 8191327264458147414166) (lf 3350935) (lf 123705863938193)) (node (lf 130303739125901) (lf 69825498701855) (lf 98967589650476) (lf 130303739125901))) (node (node (lf 9731940489) (lf 4362584096) (lf 7449976939) (lf 9731940489)) (node (lf 990879889489084556) (lf 15906480325) (lf 1728691) (lf 990879889489084556)) (node (lf 55528894275619) (lf 1794139) (lf 3277083) (lf 55528894275619)) (node (lf 11745452199) (lf 53332488618016) (lf 1884262) (lf 11745452199)))) (node (node (node (lf 11074117765) (lf 106114751766673) (lf 1876069) (lf 11074117765)) (node (lf 29138736029701) (lf 125907840344261) (lf 68726792233005) (lf 29138736029701)) (node (lf 14966579351) (lf 5839151123) (lf 16980476124) (lf 14966579351)) (node (lf 11745419427) (lf 68725718556749) (lf 3293515) (lf 11745419427))) (node (node (lf 900803498022609028) (lf 3557064724) (lf 61029808365639) (lf 900803498022609028)) (node (lf 17593863946260) (lf 15436792007) (lf 8523735087) (lf 17593863946260)) (node (lf 87045020344130017658339344) (lf 121510599237829) (lf 141304224555201) (lf 87045020344130017658339344)) (node (lf 129204361715875) (lf 139103053717709) (lf 98966247473176) (lf 129204361715875))) (node (node (lf 148437157003280) (lf 1432213954964602910) (lf 7047274569) (lf 148437157003280)) (node (lf 14698111123) (lf 1925339) (lf 1007715) (lf 14698111123)) (node (lf 123708011454617) (lf 9076798001593970114710) (lf 3293449) (lf 123708011454617)) (node (lf 1062944631225090188) (lf 12913288357382577635358) (lf 105565196386356) (lf 1062944631225090188))) (node (node (lf 11879456905) (lf 141300197744801) (lf 16040943787) (lf 11879456905)) (node (lf 120957017759884) (lf 15906480269) (lf 16577781975) (lf 120957017759884)) (node (lf 10773132750418740527108) (lf 14832853147) (lf 3211559) (lf 10773132750418740527108)) (node (lf 16040583343) (lf 141302345441441) (lf 116561118134336) (lf 16040583343))))) (node (node (node (node (lf 1335429) (lf 4362477615) (lf 6913040483) (lf 116561655005256)) (node (lf 3422740499) (lf 1153027620231053472) (lf 7315742765) (lf 3422740499)) (node (lf 4228112407) (lf 53331750363153) (lf 8523833435) (lf 4228112407)) (node (lf 125905692565667) (lf 53332555817045) (lf 3178821) (lf 125905692565667))) (node (node (lf 40133852209157) (lf 1482931) (lf 468429893160960036) (lf 40133852209157)) (node (lf 46732801122309) (lf 125908377182341) (lf 139104127590573) (lf 46732801122309)) (node (lf 53328528793625) (lf 14430134419) (lf 69827176546366) (lf 53328528793625)) (node (lf 127555161342116) (lf 123709890978005) (lf 3277149) (lf 127555161342116))) (node (node (lf 95117487743109) (lf 12819259547) (lf 495452590436827174) (lf 95117487743109)) (node (lf 118757994471574) (lf 44535120437257) (lf 131407344877742) (lf 118757994471574)) (node (lf 106113677910169) (lf 120960776315076) (lf 3187075) (lf 106113677910169)) (node (lf 26941055082509) (lf 9298167940976811344028) (lf 123155503644696) (lf 26941055082509))) (node (node (lf 1140957193) (lf 140200686117023) (lf 860233) (lf 1140957193)) (node (lf 414348759850500116) (lf 6241755205) (lf 679987) (lf 414348759850500116)) (node (lf 6644080675) (lf 119311441666201) (lf 3244303) (lf 6644080675)) (node (lf 7449485359) (lf 1843297) (lf 138550545711156) (lf 7449485359)))) (node (node (node (lf 1409359877) (lf 4362477585) (lf 6913024035) (lf 138552693194836)) (node (lf 29138736029715) (lf 55531042054213) (lf 7315693645) (lf 29138736029715)) (node (lf 10805829783) (lf 123159329734856) (lf 8389607516) (lf 10805829783)) (node (lf 12148056197) (lf 68725718605853) (lf 3211591) (lf 12148056197))) (node (node (lf 84122371432581) (lf 1466515) (lf 1062977070778040516) (lf 84122371432581)) (node (lf 1252017190694215698) (lf 56630687899719) (lf 1067481769849749676) (lf 1252017190694215698)) (node (lf 35736342732817) (lf 51132995510293) (lf 1153061708850118846) (lf 35736342732817)) (node (lf 127555161325704) (lf 121510733455517) (lf 3342687) (lf 127555161325704))) (node (node (lf 112710479093893) (lf 12752142490) (lf 9076843046387410583718) (lf 112710479093893)) (node (lf 1270064574955216914) (lf 468418346611146760) (lf 7315726385) (lf 1270064574955216914)) (node (lf 106113677893785) (lf 47834259308566) (lf 3260675) (lf 106113677893785)) (node (lf 486415151055323148) (lf 69825498701915) (lf 1277980) (lf 486415151055323148))) (node (node (lf 3288604689) (lf 1581121) (lf 15638241481) (lf 3288604689)) (node (lf 121506572230797) (lf 14832771277) (lf 2023603) (lf 121506572230797)) (node (lf 1351717) (lf 123709622395033) (lf 3227927) (lf 1351717)) (node (lf 7449600047) (lf 53332622934096) (lf 1753174) (lf 7449600047)))) (node (node (node (lf 4630683653) (lf 12953460911) (lf 15772475619) (lf 138553766936676)) (node (lf 46732801122323) (lf 11953940561512800755716) (lf 7315497005) (lf 46732801122323)) (node (lf 12819095707) (lf 6107603027) (lf 140754468831452) (lf 12819095707)) (node (lf 125905692565637) (lf 68725987057741) (lf 3195211) (lf 125905692565637))) (node (node (lf 110511187435657) (lf 3557179412) (lf 1062975421309026468) (lf 110511187435657)) (node (lf 86871620378770) (lf 127008023060679) (lf 8523735147) (lf 86871620378770)) (node (lf 53328528744465) (lf 414377900465750036) (lf 141304359002337) (lf 53328528744465)) (node (lf 11611234467) (lf 139103322218701) (lf 3252619) (lf 11611234467))) (node (node (lf 918828892453707908) (lf 69823350956079) (lf 7047274597) (lf 918828892453707908)) (node (lf 14698127515) (lf 181426532859980) (lf 60480387940400) (lf 14698127515)) (node (lf 123708011454621) (lf 9076798002144061571222) (lf 3178761) (lf 123708011454621)) (node (lf 792728653582860428) (lf 69825364451415) (lf 1409068) (lf 792728653582860428))) (node (node (lf 10805715085) (lf 35738289045536) (lf 7449960547) (lf 10805715085)) (node (lf 120957017759898) (lf 13758931085) (lf 135255098540210) (lf 120957017759898)) (node (lf 29140078338053) (lf 6376104027) (lf 3178785) (lf 29140078338053)) (node (lf 12819226795) (lf 141302345490649) (lf 2064508) (lf 12819226795)))) (node (node (node (lf 13221601413) (lf 12953460881) (lf 59930162520101) (lf 13221601413)) (node (lf 46730922074117) (lf 125908377215173) (lf 139104127639781) (lf 46730922074117)) (node (lf 1318945) (lf 14430150867) (lf 140754468831452) (lf 1318945)) (node (lf 15503515811) (lf 68725718556701) (lf 3342667) (lf 15503515811))) (node (node (lf 1155085) (lf 12148162724) (lf 495453140528414790) (lf 1155085)) (node (lf 13745371906056) (lf 1646665) (lf 13503584176538450182190) (lf 13745371906056)) (node (lf 87046200935750735069642768) (lf 990910679573217476) (lf 141304291885280) (lf 87046200935750735069642768)) (node (lf 15772016811) (lf 121510330736797) (lf 1245208) (lf 15772016811))) (node (node (lf 1302673) (lf 12953575599) (lf 7047274569) (lf 1302673)) (node (lf 981871590655615122) (lf 15705260236) (lf 1007699) (lf 981871590655615122)) (node (lf 123708011454609) (lf 123709622509781) (lf 3178765) (lf 123708011454609)) (node (lf 1062946280693858444) (lf 140202833862875) (lf 109963242962996) (lf 1062946280693858444))) (node (node (lf 11879587985) (lf 141300197630113) (lf 1071986469458690218) (lf 11879587985)) (node (lf 1302559) (lf 1712209) (lf 8523849851) (lf 1302559)) (node (lf 10773348923200854310916) (lf 14967070875) (lf 3227943) (lf 10773348923200854310916)) (node (lf 8781505959783715651750) (lf 8302034753247350751392) (lf 117660629778496) (lf 8781505959783715651750))))))
set_option maxRecDepth 524288 in
private def p2481405 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x144610c8280895b0a9c01084ad03bd0d5e117851105bd0d561aa835709fa0aea2dbc223044a152a2d9c2f905ea0d122cbc597049d085610a821d0b5b197403180d104a11696289850d071e0e8428085988b3b08b412944eb819603141b180b888a313d41a2444d889a13ac228459781ba002a16bc5ad05ad15762d6855c800716cc001457f8b6e15fa2bdc5b70af515be2db856e8b2316dc2c845898b76165a2a4c5bb0a91159e2dd85a48ac716ec2c4405d8b72017216bc59d05ad01762b1805c8a9f159c02e40038a9e000a219c46b08651a5625186a688af115c34a462b83ea18aa379c1f90de51a0625c86808dab1b4c28741d383a615dc2e74693856e1b522b4c56900b9161600186930ad9096e2c2825a8ccf11ac333463b882210c20ffc1a103fd15262a4800283a717a401b86ff0c7603f40c5818103a6002c06982508dff1bfc32e470f8972149a383c3930a1514fe1f3853e8d6b1394212463b8d6a18ec07e46ff809203f22a2c00302fe15142dc85788aef0e7c2bb46cf884a139411c46b583b2077c0db804d001619bc356c0d3049d19d60db824c8c7701340ea866f0499174610d806285f70be417d81da8aef029437a4511837209321e3c4ff0a210d6e05086ce806f1bfc01b85d6849311e423d852f030f13bc1264037870a1c6412480370a120cac383821905020a2c32e83fb01df00d40654037849200dc1c285fb0dc6174431d8151037203bc0c381dd09021284285860309ba119c35a418782de1b3c07980d3030e180c232828f0e1e0cc2124c6ff0492175a177c2ef00b909262f482190bd2142419583c7049219d40a980490e2a03cc1e280d30dde0be4356818b001504f602e813d05df158c2dc8576806f1bfc2f482ef006e0e1438c40378bae086401b871a86ab0d54276835a806f1424195865d06de1c1c01b80ca85df1bfc2f482ef0bad1c662df837d81421bd2177c21904921c64284832b078e054c10e8049007203cc040837d05de0f12124c65d0a120cac1e38153043a0124079837d078a0be4124471b8a120cac38382808b0b161402e45698b6615a238cc509065619d61e3867501da050c03181b504a119d61e387150cea0be41e24675878e1c541e282fb01e619d40ed471586fa1c540798717809a19ba38ac37d049d1c4e02480f281df0134077866f04a51c4626f850a8e1f138c19684268e1b02cc1ab470b831a199a219c18d082210ca384c3850df11c1e0a7815d078d1c1601d80ca8cb7087c32d4703806a0202363c0a50d8d1c0620984308dff0e1437d46fd8a1e137c19843c9860a136a1e3c3c905b20f1a37dc4950a251be627f850e8def028436646f58cfe08da379c47d03851bc60c984308ddf06040db81d68ddb06dc0b643cd86360f341a546eb8092053407e46e98b721514001458b8b6e162a373c03b0359156e2db855a8dcb086414146e3814a1b3636682368dc30e6c287459f8b3e0b5a36fc4810a391b7605082368db70c7c1b083408db3028406146d7891a144a36ac03b05a51b4e26f83328da30c1416746cf84721b3627383328b07087410a8062842308442c1805c8acb159402e46c984161b22365c407087d1b2609982788d8f0c5419946c5860a0fd22ccc59905ad1b0e09582748d830c541984463851e118c21446bf814204e405e46bb814a1aea327c64f084d1af614786508d770e5414783388d73053c07e46b781420cd235ac28f08451ace10582788d63082c08f82788d5f0bf407e459b8b4e154616b85510b351ab602881de8d570a8421a46a98a22137421246a78372077234bc41108d61a5a352c42509ba143234fc3ad0d3d1a8e050823c84bb017412e85858ad216cc2c246a1891a14320c3c197030e002a34fc32106891a76208829f08d210d234dc193054e10d234cc11f04e91a5e0c284308b2b104c217407f80fe07cc03145478a8e165416b4695880e1092349c5bb0a911a4618484da8d1f0af423682b88d1b13fc286468b88f213240fe81f904991a2618a834c8d0f0b2c03682c88d0b08dc341c4e706691a0620384408cff13842874675836a19d233ec217050207ec0d6467b853e10ba33cc4b909a5165e2cb82d68cef09a413580628ceb03440314673836e094a32ec25f0cb919c61e885288cdb093c12981110cd905a60d68169035d19be117822d001519b60fb80628cd710442174669894e10c2333c4110869199617a82f30a2d198e15b84fd06b1198614f84348cbf101c22b84268cbb0984031465b842e018a32cc00f0479195e0c1823e8cab0c841a0465389e20d0a328c315066915ce2dd8572839b12440e6464f89c60cd2326c3950671192e113823e8c9312ec25a864780ba0b5c2b285bb0b2d0cee278833b086919161e0851a8c8708ac1204641882211ac22540b7822a022405b463f863e0d5a31ec3c10a3918ee1dc83ab05bd18e618f83528c6f0c8c1a04635873e143a319c16f035d18c618a839f0665009601280c08ad7017401685630b72155a2aac05d0aaa15aa317c39b07e118b60bc82348c5705ac0d14629827209d2313c13304e9153619484f68a97000c2a6854a8c4b000c16b854b0b6e16622a9c0030aaa154a2c1c5630b72160a124c24903b5188e181839907e918861c583cd07e1187e22d85f48c3b0a7c19f461588c2116c30a461b88c217ca30cc20b04e5) (q (ReplayFast.packedGroup 6 0x112a42bc3b107860b7a42ac49f086d214e15a82c890a30a8c16f484f8a721912426c41509ed212e15184a908710a961df82a49093041c060484783ca1e5a422c08d0705210e153800a90830fd41bb83dc854b0a941a3483f853e0d1a41ec3f105c60fca19ac0310045059636e86a309ce059419a80190f2e1d5610787549077083c13b478582761e1239fc3090e7d20e62a98592906f08640e94835891a1c1a419c2af069520c602680fa8743124c1d08512905f0e1436f468987a21a22412c825047920b6191800a8f3f08243cf482b82761552122c16f048920560c588148ddb08243234673806e17f22e8c0970a910f1e24683c68b770efc07e459d833e1bb2003c675000e07c42ce81170ba116760db859c83f712844154007836e001c339822d03021bbc2dd805105be106c2ce81fb022e018a415c4a905bd1c7e38f85f09053146417c851a904f03dc07d807700a9209605185b68ce7035c337867280fb0284356807d04711c56048871490471c9c28e8821894a0b7a40fc25f04a120761dd851a9037190c0054819803e11423e5c465051e1f2a40bc0d701f1205602681de902714a40f78524837f097c0df824c902306d40eb480f81ae093a406c47b0499202e0a9804501f91c36193870c901315a42b880b085df12641cb8512827f0bbc09f46ed845a10640c086ec900f035c07d480581ae0e0a256c2a50959200e1c986f88f27083c3c944ad803e12b21ebc50707ad0dee283837a853b104414e48018372094a3ffc29f06851f6e25185188b2f0abc182845d0591116620384590849001606e822f0012001416e85970fb6094a3fec4a703bd1eee05087ba8b2b0a7c23785948ff70a9c21b851d08261fe61d683bd05bd1dce23587728fef127c28c474b8902134a0d5c4950c2d01f60ba874a807b01f401e81aa8fa3117425c87d08feb10640cf844a860f0c1c1f947f381a603ea3f8c48905d51fbe18382ce8fdb13fc2924457892205e422b47eb808a03ca0c1c183031e002a3f4c34306820bcc155422b8456090a3f3c39b0a251f9627883448fc7125434647e189021a3232bc00b0452195a3efc643048208a4005818f04891f761c2851a8fb707dc0e147d9891a115a3ebc3d50a510b4622582d108a501f60d3807d03551f5605280990b891f4e27f86e08fa30abc1e8843f09ba14920fdc1f703f605b23e7c6d30a15122628084890a191f360bc87948f970cd427184228e9710843a5831706690e2e1c583cf07e11f2618283ee8eb710243ad47a58736026437a438f871e1e923e3c23509c214323e2c38b079e0fba3e1c3950dc51f060978784821f01ac12e40c98196043c06447bf83ca0fd41f880730216153a3dec1e703c611023ddc28f066906be01d81ae8f6f05d40bd85b70f6d024e04982368f7305d42a547b7846e024c2a446bd814a1af23dac1530286018a072c0cf01c901b6035806d09b51ece00982988f371e6c286406980da01a41f947118e220cc23d8c16304691ebe280848b0a191eb6246868c8f570e4c1be45b9841e124c2dc43db8b520f6a3d4c4ed06851e9e1c487a58a06143a3d1c3970f43124c28942eb8a1e143417583890b311e7e09d82788f3b047405c479b89ba108a3ccc23d046a02742db47978aca153c2a485b7011e08da3cac6b504690f5e1eb872c8f2312143c84793840e16e432387918a0214323c7c4bd096e191a33cc30508ba19e2317c12d0c5d1e3622e84bb09b1020e04180ae8d97117415782cc88ab115425c86ca8d03115434043d387a20f4c12e478b8726144a3c4c70f09ba10fa3c3c30507e51e1610782788eff14143bf4315862a0d2a3c1c257040e09da397c4830e5d1e0625c870f0a56141438c477f8a0e191a3bec3ad06811dee28385248dff0c2437f4779892213523bbc3ad0a351dd610f828a8ee71044227477189ea0d023b7c36d068507d6094827482d707d40b5476d80321ada356c17b047119d611686748c9708bc356416b82d6070a0c4c1890c951dae2c885988ed3022c05c431d86360c743124563852a158c2ac4767853e194c21a476587a214923b1c42309c60cc2324c4db09aa0c24181864886530ca411584f68ec30c6419a475f820204241f8475d8812108a3adc5990816152a3acc04d01f91d5e18b83308eab04d413c459b82ce13a21d1c59b07451d4e1ce87518926142a3a7c1370052030a176c1350a9d072e20a84368393072c0e482ed00811d3609680bc8b6316c425f474b891e120c210859f0aa60c6404883348e930a3421b4747827209e23a2c4ab09460b7a3a1c5b70b311d0608380bc8e7f04c41fa45a78ca2169a39ec38707e10b8617182e106711cde181839107dd194619982e70669169e2a885a70749168e39b805d0ad2168c2d583d9062a194419982e707491cee253851c8e73049408480bc8e6f0c5c1bb83328e6b0f44058437b862e0e1c1e7837a8b0b16140584733820604142944731851a008a397c48f0b311cb625c8524899b0fcc266852a8e57120c20484248e530c5c1c38332853b0a74234842e8e4f127c28e41cf8362073a392c3d501611c8e12b82590a9d1c86252849f05bd1c7e33885ee8e3b0ab4164471b8a9e16441594719879e0f54323471586320cca37fc3030c8d1a9e21a843105ea0aa2044c115011202e22ddc04903ad16e610384850c8d) (ReplayFast.packedGroup 6 0x1172245c47b04a5117627b831b845e002a13bc389093a122c2cf4189881a10fa0b9c37706360d2a088c46f0ecd03a61538346819f12e422e843e813f008400540918e8a147202ec3bf075e21fa007c7df03120174067800f022203a40508091013e17341dd81730baa1a642d341738bb2082c36f8277023e04940fa88230bca11842b484bd0a9e152c0b9840b0849044612c82570ba2059402e40cf80ba04ac067827481d301742ec800f07ce0624284852880bb1484007818900ba03a413785cf0b7e05441dd86190bae0444003856a81d30174139820b0bae03a440841cf8902073a074c05d031203a42eb85f5024217cc063c46b018d03a602e80e88c3f11b430f40b189fe02c230fc3670d251806235870a866f0ec439d413f85ee21f2063c411018d01760c4800f07ce095412b8259019e16fc2e783bb02a2192c30085d704160cdc13c84670c36187c09f85eb0ae20304208866900ca208c150805c8c03192c33a856b8eb2002a19bc20b04f221ec36f84da844b089411b40cf83121f7c2ed87c1014a08dc273825904ae1c8c067856b104a17cc2db833702ee0e142e0c73b0bad04be09782788ad720942b782368a5302c429487390ad50596050816481d3003c1f384b90a4e14ac139827509c20414107820701d208da0c4c5f70b4606242e0837d81420df22e0c25904ae1a343f185c1090212342eb85f50be606342f1c46b0c75170637c838d09fe1d4c3c985c08bb304d441d45a389fe1afa0c4c1890bb502c62828507016115ae2938529097a168a058c4df01610df611b837d09ce0e742b5876d0d45170627f800f07ce12e422d82790c6a21ec26c412184e609d4107820702410bb609282ec8b4f001c07e80f7009a034c005456f803216da2b5c7910db906263f181890bad15a6105877886130e342874303847e060e321818280b3080c375400f801e1484137832b00b21f7c2f142a9803e0aa2007c52104de0cac02c800f0fbe21aa0bfc1890bb103061e1871e801f1f7c00740b18b4e1b4a02ec0550ad1003e02c85e300ba04e439e830302fe21a412c81390f060fc41fa87150d8a0f4418487230ade02c406080bd001e15aa0bfc277041e05fa02ec05d0b7d016602e80590b8218042fe86ed0f561812392c1eb08811bb602c85fd0a821f74376471f894a1472376c05d0dee1702375c7af0dd91b7637a8237071a1d0a35fc52704e6132c346460b8b160a522e3c4a3037207622b4c3b1102d1336148833886070e4418183f482ff1e0c13b888307aa133202cc56900b221e430540598ad2017402c85c70c26028411b837d09ce088c112838d073a08f435b868d003210842db86e90b3215e43d7817e80b31afc050805907221b3235fc8030b9515b611286ea8ad321a42b4447580d600443cb405982721b6436e86bf00b211d22b4c5ed00ba1b3405085be88eb139c11182250d6e004c2a486e90ada161c14b82c705820fcc18a872480b3139c11182250f761adc14985490ab215b401680590e6a01a202ec05d0bf1048609080ce838f12e43c4405d80ba17c20a0c41310a903a6052813e80bb01742f4408386421df202ec7df00ba03a404185da81d3050402e80e90bee0c7c44340e98bb60d8c041c0bb0bee17bc27f86f901060e5c1c4825904ae1d9423a868c80bb01742e840e78bde1f442f5405d8282017443685ce819f15942a787b710490176099809304ea09e412c8257071621a41fa87bf00e620942b4805d0aea157c06780e701d2028c17281c70085020e04385ef07a21c7c295827309be079c439834d0ad2020a0a0c5ed028221da3b0c0d7076220c2375c097046d1ab605386ac8d2b025c3b045718326223a0c0c18b0302002a0a0c5ed0ba21f0c2b885cf0bae001c088800b0316013434a885701fa1bac0a0879f00c520460c485da8f3f084c40845d18fbe176a2b8c5e90f86173c04385d104ae15c42f98179046a08f41118225014e15243cf85648ae321842b88856911f061400545d1810e09cc13a82030412153c2b285d107220fa43bf85288ba31b3405385d1111b16dc0b8823491170f443e442a5800e13d419083230016093415281b905bd2206126888104a5222620c822d09ed221e3848340910b0a8421c48838f1e1dfc2934881822e037a2a6c22f0a99044611780d30c96094c0dc81b5022203cc07b805107620b7a43fc22f01a6200416f41978e760ec41e1804d032e1a5416f4195832a090a415c129105521f600f82aa907320e41594111822209b20fac0d703e921ee038813e90e701bc43948798bda21de40185f68fd31fa4010834287bb0c5c1ee487580760b4e14f846f05a51bc637882a9085d15c624f85410a31020e2b880828e270344389487380e60fca39ec3cf0e7921c60b1844290df15242be819a90db1504322486b9006179a347c1410d1d21a61c288608e270504079430781a61c4c03141f5876203da098c3950d8d02be098830681270894049408784b207d2041c083015e021c11b431587a20c52433c4ab0a392096412823490c3150428d447588ea2182432c3c3009e03f2431c32110091a1e1658687005521863c2864690bf0a9c1a1485d806200ec3f4485b854e065c21b485982b2051c031466988d610d2063c18d0cd100d606380cb016a00d4031468f829a018a229c4ab07861472225c4530d1e))) (q (ReplayFast.packedGroup 6 0xdca2a0c3e70a81150e1f38542861f0f9c18743e587ce0f92202c4050be10ffe1ff85f08807100c2f84401880217c20adc15b0be1057e0af85f0828b05142f84149829217c20a5c14b0be10eae1d585f087530ea42f843a7874e17c20aec15d0be10fe61fc85f086bf0d7c2f843fd87fa17c21b2c3650be10dbe1b785f0861b0c342f843e387c617c21efc3df0be10f861f085f087730ee42f843b7876e17c21dac3b50be105460a885f082ab05542f843bb877617c21fbc3f70be10fee1fd85f086d70dac2f843b3876617c229bc5370be114ee29d85f082af055c2f8453d8a7a17c21b4c3690be119c6030805f0b5919b624f867a853b129414e444f89fa0adc2274653831a178a1a1c36d06850a9609c8279054a144c26883f4854b1e141c48397027209e4314871705d61d0c3c9809d0ab600b4309425b854a0d02034c08f08fa02640968237018608f427082230022021c2c283d10ce201a4409825a810f111c3eb40598df20e241cb808700b1086e14f836d0ca5084e10d821300c501de03b866d01ed07760dc84a103b9182e230850d09ba108c21285130742169400c839f0c151aae23786aa81df05640774343853e1d0415e831f06851d9e14f876706760d1210ac41109ed03e610a858303a2034407c475b856e02ca331c3610cc5165624f859482230db408846ed89221bb22b5c4a30ad51c9632e824e8d2b12ec39246358d2a029c3ad41bb845a06ec31a41b7843e1c0a004c009036e001c440477f8cb60a023bec1a7034a00e42384779863e13f427b46bf88a2202c35f474d805e13aa226c19f08991cce2ea85ce8beb0f5439983f086a70d841a9447d81321d3221dc43b08f9178e2f185f485870b0c2fa44bd897a17d23b9c7f50be9031e06385f48ccf199c2fa46418c8217d2300c6010be9187e30f85f48897112c2fa459d8b3a17d2168c2d10be91db63b985f48cd719ac2fa429d853a17d20ffc1ff0be910ce21985f48d2f1a5c2fa469d8d3a17d2331c6630be906860d085f4833f067c2fa42b7856e17d2262c4c50be9130626085f4883310642fa44f989f217d227ec4fd0be911ae23585f488db11b42fa446988d217d2315c43b0c55068e21d81a2889b11342fa444f889e17d2224c4490be9185621d8614882f105c2fa4411882217d215ec43b057911c621d8470857710ec15d475784320a1a178c2f10621192628586488ea71c04142821f0cb9152e11b80a7012e152a0e0c22d03811ce60a7803b06ce032a334c3930dad0e662a787390c8d02be18287c511160f441cc83f3015e048c3c7866909b11b6624687e68b4312542d0850b0db11d1e14c8017003208ea2d8c50b0f221a3428983970b1216c23a1c20704e21b143c383890216191a3a0c36d10e91cf606b88268d0b029c34280190479045607b8281022a196a2a5c54b05891cee395864f0b320a4c2db82388e7315bc395473583de1362391c0d1049d1abe3da86af036a03ac0ed471f863e0d8c1a04717846e088c11e8139017a030c13a8279020e01ac00888468a17140c1c4850a878f0e7c1e3462f89361e6a313c62f0c4d03e635780f88e1707d416f469f8e4e0a9c19fc69f05bd072e19f81cb02820c8441042e3892a1e44286851309b6140c1f682e284ef143c13b850c821f026409584750d8609e422381e5021e030a23ac12b01321b0c11b827904b2095c111823d08ea030a112c56f0f3102ae1a6834b015620e2047c08f04490df62b6837c86b30de427442c58f5e0b141848598864f11bc44240b3864e02cc1ac470185160a0c0ac865c8bb3035c07d87170bb104be3c8838f0742191c3c9812e82230444237869b111d1bb623087cc8dd7139411b46dd89aa136c25d887a8db31ebc28983970b31062625a81888d7f197440646af8f6a06d440f46998fca10da0e0c1c104991a4e24687c68cd3149429581e50efd18be09c839b0df21d1c0f2862f07ea042c039825c8ccb114412046518936144a31dc321075e0e0a318c2af08be110a309c103109116862d081770f3112b61d788068047013401184ad0372075a2e9c4a10e010bae2cc850305d516862db85a085c70b8c1d145a1846e023c2a5445982f211620d5c20b0ad206ac26a456f82f61ee2197c391070e0cbc31d407781f601dc07b405b801e016c2fc416589c21a8204dc09b0c61016e0b2812b00b513361c286cc832b0e44266405b80b609d20b2c56f02ca14dc40e85ce82cb06542d085e700b609cc1038275024a05922d0c05b04ea09cc09286688adf016c2b7419580b606522b7c6290be106562e782270c32175c003819510350b0e33284a50cd504d622d844080b70b0c00785d304e204e409a81250ba2028411b86cd09ce0e1435b865104ba15bc2d086df00b5174e2e880a1001e09e40f28447021e1b62263c6af0a3911f623e81f9098d0b0e16185f6893b174c1dc8612888f040c3a0437d86121892161c7df06fa176a158c44708820b0c158430b892a1e2a162c39d0939016e02d81ef09ae1354162830a893b1274289466986121e4c321c39d0f410c2628183088adf15bc351463b8eb6109a31ac19d02d9176607d80f7009219b217bc7f300a221fa154c2f70551175600385d68b9b152c2d3c0a702ee08f22a5c88d0a950e361c687568b3f003c2f6456b8ff2146a294c5d7000e21fc00544bd9112) (q (ReplayFast.packedGroup 6 0x109c247832f081609fa0f8c1f703e2021222cc4590c0501de03b82f6831b06342eb40f981f2175a003c0070bad07163ad85d6827f071409f40b7838a02da2c0c7fd0bad0bd617a85d68ae71d142eb4307860e175a2b5c8670bad159642d85d685ef0bdc2eb41dd83ba175a2aec56b0bad002600485d68427084c2eb452b8ca6175a288c6010bad10ce21985d68a0f16742eb44ed8fb6175a275c7570bad137e3ac85d6898f17642eb41fb83f6175a048c0910bad008e01185d689631e7c2eb405d80ba175a257c5d30bad12ae40085d6895320542eb40c7818e175a0c0c1810bad114e22985d6894f171c2eb44a38ec2175a0cbc1970bad128642585d6893b19d42eb4005838a0012238c6e50bad05ae0e2816a86af0d5c2eb441b8a22175a1f9c5830bad0bee17d85d683a7074c2eb43f18dde175a1e7c1c50de5012602485d6808f011c2eb41d583aa175a0d9c1b30bad07460e885d680af071402b41b98372175a1bdc1c5096109de25185d684c312842eb404d809a175a10cc2190bad01560e28054838707140e141db83b6175a028c0510bad012e02585d6843b12a42eb41df8956175a0ecc1d90bad075e0ef85d6837b129c2eb418b8316175a0dac21d0bad067602785ba82db1cf42eb4147883606740de816c806b01840a38034834b06d42eb40e38ea61c02066c1a5034e00ec23840b38f5202ca042c1d70bad01c61e7850706f617d4038872907e215cc07180850199096e2eb83b504b5095e42083f280b3095c27f805904ee20ac13c425784ae168a12cc68d0f26124c242825704b204bc39686f906ee0e8a0f3c3b30a3906be26d81e709a5005e184850f0a261bf436a850105d2005c3e6418d88de06340d740db84c2036a07cc0370e0e03e424086af03a5001e00383b50eb20bdc00542cd859a1ecc164448b87520b7a21ec3ab08790cde19b85d688b3016c2e44457831a175a0b4c169034510f616f83b70939105e24a84d487ef119c1e4437387a21d9415f852b09c2137c21e834a86bb0e5c3a843178cee14d2038c81300e2159217ec26904990bd628d87db0ff10b662b1829885a30d7c31c42ab85560fd215fc3cf0ef50aae1bb83f2853704a409d856484ff0cc418c83170c4909b60f5819a848707b4343855d0b0109060a287b6831f1c3c22081eb07b504fe05b85eb031e17b42eb813f0cf507fe1068690827f0a7c09f4173830a05ca0c7c5ed0bd20a6c2eb818f0782114406082410bb6115c2f9418f8c8a213c14d82db05b20f041a3834508a213c427684c70c7a09f4345824d02d60b4208bc49709a502de2f685e9022e02dc31e41198342069205bc2bf0782046405b87270d3e04fc2f88850827f0f04393833e82330f0417a82fd0b660d1c35c87be816f0afc1e084af016e0d141a3831f06460dcc35c814f0d7e015402f807509d502de23c847b057e191442783c1027e03f407d86b90f6a09f413f8119037e13bc27a8771016e0dcc1ae82bb03fd045e1e082bf0bae110c31e87670c8a119c1fb82db0e4e180c08b85dd0cca04fc15580fd031e0ff43b88242822f12040bc845908520a341a2845109da20342458417022e068413643f78c8a18f41e087e50c8a0b7c04183f707cd1f9617a82fd068e0ff407e47bf863e0dca3a9c7bf0ea51b9e0d086e68faf04b4362479b891a11843cd43ff82920ffa30ec3690c391f4614a80170026030a3b3c3bb0ecd1e0e29e851e88d3130429a411982321e0a216c4d303ce0842215c481085a10ac23484d28f9b158c14b47c78a02140c2cc432d865a13a2039c4d500e6134a3e2c4d509a60794039c07304211ec629e851a8cc30dac1a044438a7a1d0221fc1ef03ce09ca0f6c43f088607b40cd444f863e113a20cc49f0c790f6e047886f04461ec21a7c46d083105ce20a8660815b0abc0b9834f1066162405683da8eb706343ad87fc87030e041c147678a6e146a382c15d0a45112e22d84b90e1e13742204417882e11e43bc844a82b711bc3b3414982b6052403144c785be0f0c263420982b60c3420242038412080c2a743078c9619dc134826b029a0c1a2c7c36b076618da291c36f0e09036e06d825088ef14fc142443d887a0acc3b2858f0a0a162221ec52309d210f423b876b05651efe10b8858889b1044235869b089a002a355c1930d5501c603883f0887b137421e876480e301c41f741cf8a3a073c12647bb845e1c9406c80628cc311bc33042a58f220a922e6c019002e08f2162c2c50ada17323dcc45f055e10fa021c04304e51ede0aa806285c70b8c13c47ab876e145a0a5c283050a052c32d40b9818a032c1b280b88f4300e40d4407b80f6018a3c9c4ff0e1d01de06b80768f130ea41db82de8f070dfc1f2461d86420e9c30e466d853e19b419f475b80ea069233dc1c50cf6186c2f9875b0fbe1e0a15bc4fd063e0ada3c1c7950bb51d6e2f98179048a176a3a1c2950ac7162c2cc42e58ac600b2021c2790206125426a82e303de04ba006c00d05ca010a33dc5d7092217ca234c4b3089108ee050823a87030e0427b42058976081426c422b861a057c2024191832208aa1a9c469082219ea15bc2b706a5113e1af8340883310640cf844e8e830ecc28d460b891a182a39ec26f106d17c616c873c86cf0d9c3ad41b782b206da1f3c3af10c50dc61f38370878b0f9c1e2437387ce) (ReplayFast.packedGroup 6 0x173c13786e908b217cc2af801b01821cdc30c820b0f0a010412a880f039e0b7c1c2847302820a3413f40bf8bb604542f687c3020e09bc05f41258bda176c08a81070f8609bc05f87c30b4e15b409281290d65049611a82230b6e15242b0820304f209cc09d829b03d2072208ac0170bed000e00b85f70bda176c08385210f8609bc09a8003017f173c22c873300360c1c00580bf094604542b9804680071bb430c86b30b4e082c2b6878502160fac1f4825d0006154c0f785ab0b1a136426b812508ce125c14b4135844617b43e185cf046a05c40ba85f3066e03040cb8528824b1b041ee8330808f017c10980470316075a00ec1db05f6076400e8052822b018c33b8722820f003c2fc40178bda0e4c28787a70f161bf433f850105d2041c2c485db046a108400b839308ce1b1418282710e6a0a6a083c7a70f1609d413981290b7102fe0d282fc804306b40b2823708c61224070805b046a0084281848d0a260e8c173879a80431224287850d0932107c1ac83a280230ed42ea80210c96002c26f824107fa0fe40d281870a61001e28186a1000e023c2868481092a004404e80bf020e10fc0f5852b026a13942078545046902fe281850f002202741bc875504e609d4103812505da1e5c3cc85b70b35004628186a10a1a1254047850f06ee0de43aa8237047a139411185450022006406180bf024a04541398207099e132c26882ed10120b3c2bf834b0336110438d41158a061a84003850d092a08dc2728481020e10fc0f581350a55041e3d385030d42001c28684950902143c1bb83790eaa0b5402d8107088e097412c852a820f023c3aa805b013a0454272822307b61ba42ab858705321e5c2a98125020e184c2c98279069a00b426784cb09a20ac4429411589d208d40b3854481fb0f842fc4007817609bc197850306ea143424084950a1e1e9c1c783850b9e175400382f7028a002c10984a8816f026405080b70b9d03e613784ff0fa603e2038c38700e103e607c85ce81ef0c841b583a7068103ce07e85ce817303dc2e740b5837e1eea054c2610ac902261d885ce80b301642e74045875e173a01fc40f10e100c62c1844e805f11d42e7401b845e08b400584f306ce122c022801b03ea219409f82df065602d405c8247049217e408a8031005e03cc14080c50d56080432d80a901121c4c0d8803f0d1218440bc81cc822b089c2ed40f38e7200ba05cc0450bd102d62458045003604fc19583bb0ece146c2fc853d00ed013e10b8280805f00c414080c50196196c05a8370803701141b384f5003616ec2f4824708ee0d9c00d835107ce122c022822d0bd2067416f8247045e13bc29a83cf098619c43a685ac803701141a88367044e006c027802f048e03ca017c227008a0d9c1a8801b009e13bc01780f3045a122c29a83cf05b500be1b383510036013c05c8045044e00bc079c5dd0ce6181202cc0e10879013e27a880501fa013c16f402f806211dc06280cb07f6045200dc36709160d4402280590bf203cc3f081ab017200bc1b384f3003611fa079c1ab01720d9c18b801b849603dc07983fb0036032a18bc0450c0a0d9c12382db8ce21dfa0d5c0b906ce122c1a8804500b214fa05cc22706ce122c02282210356091c142402f845a122c1e78367008a08bc1138221035619c40178247062d00be16e82db005e202c1e280b8862f16b40f9828083571774302854b0bf90166113822d09de16cc2988535079e130c02c85dd0c0a0b142fe405985ba0b6c29d85ad078a202a022c059008a0eac1dc82df091615a427a835106ce13bc2e485f90b6611a429a84b30416116c20b85f6808b122c2b484f500b216ec1a8836709de13cc40280fd009e007400f804505be06ac21b8479062e17242fc41ab89ea201407e804f05be0114277859f0bf216cc2348317096618540d5456989ea01642dd87670b3901661b380590ad20f04228801f01f915a62b4859d8b3e17e22b4c22706ce01640fa886505be11cc1a8848b09de088427985b308d214d425984790a3a0e14105845b0ad2135426c8497060a16742f286ab0bbd1676182823502de171c2ce83270c0d0166137848b06a20d9c2e980590bf1174e27785b30a8614c22e4c59f0b76016602c85f68b8f18b42f9435186ce08bc1a84247848e1972124c5b30a7209221a8c03106a116ee1da86608493092428c4351819603141a8879c8b6719dc123c2470fd5122e026836701e6092c3898213031602121b3c68f06ce053c35885e886cf013412dc18b096101de2cf85e880bb017403b41f18c3e17ba0a8c1510b9d046e27683670916146a044c08904a6094408d876880430ed42ea825b068220b402684df068e090401081f08b4709dc16f406d826e01b406142a18542187a088c29f02220c8c3b742ef89fa0bba2cec2350d0a05bc0b8874904fd160e1da85ce88c702642e74105820a04f2215c0a50e510c0618084d882af055c2e74367876e15aa114c28d0e3a10aa06ec2291099036617383a2809708bc126824f034a037406c806306ae084c02581d6869f0c7c33140438416010a0c6c21903190916122846285df0d3c1b3800a844b07f40a441ad811e08943f882ef0f8d05a60b481ac8633146c41487f70915025618c80950665123e10c828a88b317a4213c5ed00b616fa197c4590c1907de39584290c9e)))) (q (q (ReplayFast.packedGroup 6 0x89a011c2190045011e00480db024a057a011c157050d006605981150281002600482690bd2008c00380190fbe179a00cc047004617cc2f4812b0d6604ac00382790d8607941c78489091a11841d0879b025e169435282d70032182c309857b0b6a0b1c160817d09a600fc25f404780120cac02385f308c2019a023c5e90046086c0048583008d019e24d850d0a0619443d780d90c5d008e01185be808f05540c540238bee00241b585f3002b1e6c36b828d070a0d1a004c5f300121bb42e84009802a17a42f985ed00b616fc011804106ca03f408680a9028a07f40a4840505fe12cc23084d309020024033810e801301041b280fd021a02a40a281fd0292101411283b707521c341888009008e002a011c5f30bd217b400a85d100b616fc02085ef00460dbc12280a502421b1c11b8255070a088412c80f30a3d091602081510362147c20080f3805e15ca011c0410bd61af40a881b101e6147c0118573005e100a00ac5e9084e00542f685f30bd2099413582450c121ac4291424589220912135c6ed0bb509962f9826b02a2148c2f5846104c900562f985e90bda016c2df85f704d61f7c00a418b838604440314015891a09c400a85df007609fc337804d03161cc43cd427f82a2070c088821300c60124186870284e31234230856d0f2a1a84321856f0f8d043e07e80a9021a043c0a24155809205540794015851e0e3400a839d0e2109ae1cf86d6844b010407e810d080208940a2423b8d6a08ea134c0410e81099e0d8851a84cb0a3c3174015851e11943e5842908461d7400a840b0c6a151c2bc817c8483070c088824101e5043e0fe810f00c5098e09987e707ea134413c41d182ae049406a828481db095420d408582a6050c031849d034a0444128822f01da03ac228809f0109034606881d083bf00ac03d411b8082046a0dcc1df0371075606b81e901ea19740ea825084b703540a04259827e09340a2843b016501460cd805101e5093e026800a84971c9406880628493054c031415f82be1dd2123c21f01b5070e0878246822304440e1424781a2093a120c04900c5089e07e81448437089c1044217852a1d72104c0070bb5080e02680f28387069412640d385420bba048c6e710b1020e024804d0cba1274005822f01a61c9200dc5f70fbe176c2cf826f003605e417a86c90399006e00385bf0b3e0ecc1b5801b010602420b0c19d02c104761b0811c82c305e428d410d81fa02a40b0410781fa02a416840db821a041c031406185ba01840e180da83eb035c3928153017107be0a7828a83d7067436f409d863e0d7c05480fd013a0d520f4c04901e9079e341823883a303d40e8825083b7120424a84570861059e0228654823b0d3c15b811d0106059a0e7c4b3079605820e6c19d0a35065e0cb80e08393034c25541c5847a08d405382230c4906fe01c830d009202020dcc05103ad038604482de80af038402b405381c2014a07ac0f50b9d03ee07d85ce82ab05542e741b18776173a0d6c3b90b9d06ae1d585ce8287050c2e740498092173a078c0f10b9d013602685ce82a7054c2e7414d829a173a0a7c14f0b9d06761e085ce80a301442e7419b877e173a0cbc3c30b9d035e06b85ce81db03b42e740d181a2173a075c0eb0b9d034e06985ce82f314842a041718a4214fa0b3c52107c9059629084c882c314b42fc41458a6217e20a0c52f0bf104fe29985f8826b0f8c2fc41258a7617e208ac4c10bf1044613485f8821f09ac2fc410d84ce17e2083c2650bf1037e26285f881ab098c2fc40c18a7217e2059c4f90bf102a627d85f8813b0d8431f4069800e01a2047c219038901ee23386d08027004c1724009845a002203cc3630165019e1b7820880bf104c054400d80ce003202ec193064d008e03c82f08043086c08840118482173a003c05b0022008408f812b000e17b42e7841901821c2a003c0070bed008600386b300b9001e152805f0046043c2e7805b0bda00840478011083a119c003807b046e08d404e816f01aa07ec34c82a70a8a058417b800a81ab016c06a405f8046043c2e7805b011e004420e837500be0584233807b046e08d404e854501ab082c171407b8f22138433f850d09260e8a02fc05b0bda008400880e106420dd43c8807b09260e8c37c805e80f70c84346805f8bf20f7c31d834501aa210a011c0230bd500be1ef85f88047016c2f6802100220da441f4021870a0ed423186f48023004400dc6ed0be5004608785cf00360044017810f0b9e016c2f681390c5209e412a82010baa192c010800b0316013404281d708f60b7c17c819d01f604340114021875e1754325880f095a2064005401180b617b41da85d5098e0bdc00584df048209a4008401b8036008402ec02f0bed006e2fc810f0b9e016c2f6805d027209e4100802f0baa185c346801b090212a4005405d821e173c02d85ed076a175400d800b009a137c12d8240805f016c2f680bb003b00bc00e83ad0a3a017c2df801d075a1c5c04c805c80bf14dc2ae402f8bf200741d685bf098e00ba00ec07b017e0b7c13b851d03ce173c09981b904ee09e413a820104aa0074128835700be037a05fc3bd0ad501ee31e84530b45017626385ce808314dc2fc4023809a021401181a500f5006e117805c8007176c0018115024a02fc2f6856d02f205c42d3816f0f86) (q (ReplayFast.packedGroup 6 0x1fdc00041db8c3a00020e7c44d0001056e0ad8000839b19b400041cb83ba00020e4c6ab000106e61a18000834b0a74000419988d600020cac6410001064e2f180008323104400041858cd600020c0c697000105fe161800082fb00243a3417b8eda00020bac69d0001058641f800082bf199c0004159839600020aac1fb0001017602e8000829b12bc000414b8de20002074c0e9000104e62b88000826f0b4c00041318d4e0002097c33b000104ae42f8000823b2144000411390460002088c7fb0001043e3938000821b1c8400040e58d360002066c2610001032e24f8000818710d400040bd830a000205cc193000102be00482968157002414c4097843a000204ac4a500010246151800080f310bc000407188620002036c439000100d620a8000805b0a7c000402988de000200dc5db002f0004208846b0d36064432b4013805e0e9c1908380801b0004208846b03b61a32004c41d00030004004812f0035000600b85ed0bd2000406580090be619ec10c800d0d0211540cc82ad019a05bc0c0865f06460a343b7807901cd003606580090c3601c400685eb015e17bc18f8034801b0db404840018b7e174404b80710196186c0968099018602f42f980170c46004c000800d00da101c0884013819601c409680090c460e2c18287870d8a00a41ea83850f1e1d2c28e400d819601c409686230c36026406180bd0a1217cc00b800100da1b3c009817502f61d7404a4001819600240388623071617cc33d848109061cbc28e85510a8e156c1c285750abe1cfc1fa875f005a003400080e4812f032c0048071012e1f4c2e54097819601c43d285f680e3005c03885ed019600240b080ab00e2044c04b40ab80e204e404bc0090036181203ec19d0a3901c600b85ed00fa01c42e840958196002400b85eb023a0f4441e831d015501c62f9807108c219ec04b816f0432025204bc7950be501f60f58071825617da028c48103ad00ae01580510172035c16f402b8336043200bc009065601dc2e880170be6032c050802b0cf617cc00b821908c201c403e823b02de02560dc84a705be022406b851b0a3a07540a1813680e3052c2fb40178ba217cc2308017019600241ca80a50da617d419c828d0666138c0ca81310d7610ac39f80950f1e0e6429386950b7e07c42f540178ba2002419580770cf6043c00b807102de086425381b905be022406b85bf029e106c0f4865c80e317cc06584610e52065439d4017829a08cc04b80090be6032c23080710ade005c39784090a0a0cb43ae414d814e025c06580090be61184038872b03ee0a440e2410f82960024195859f019619ec3028171021e172a0a5c00909fe032c41a85f281a303441f94139891a17ca065c0cb029501f62f9807d09ce1adc21086a2819704ac065867b0bee06c40ab85f70f0607542b940cb827217b40a6814b0cf6032c0a0c53d0f6213b43c440cb8cf605fc0a68155019616fc2fb867b029605042ed83a9076e0d6c10c82df02de129a0aac5f7070a05063d8814a81970554065814b0cf605020aac14b0cf60e7c0a0c15d028217da0a6c009078e17ca0a5c13900ee00220a4c7330015050629e848e827300242f981390f5a006a09cc12b0bd219ec2fb853d07661ddc2b9851e825f13fc097412b825617ca09bc15304fa018e03181a504a104be35085f282571eb4004411d8bee17b408e85ee824307e40b241138d1a0022079c04506fe02e2004c7df0011032e36b85f2801300242ed4015824e04dc1f680f28013044c06580090f4a17cc065867b002a00243348219024217b2089c0cb001217cc36c867b002a044c08c85c50432048606a8085050104660a780d50835021606a8084822717cc06586690011032e3ef80cb0bee19ec00a80c105e9032e2fb80cb022617b400485db072a1f5436641138cf60054060848f08e2056406d40cb819617da087c21903dd032e00a867b0182146428d80890ae5032606081cc806b0d8c3f4885d006a032c32d811910b1024601d846d0122032a049c14304910246064865b012101fe06a825b028a0a14141811300fd00e60a780c1050a091c0f740158fbe005413585f2803b08242df40158bd2005400485f30072024c00e8183021e16fa088c01308450076049801d0005024e3ef85db026609e4107820704ea000c3e1811108c21fe428e871f090217bc3ca817b02ea024c31186210aa60f4c312858d0f0e085a088c003017e04cc13a825504f2080416e84a706ae060201cc5e9002a00e43ef8427003b00742ed403980121f7c01c8002821f086c11f40d98016016e11781c88073067428e8277017e0b7c06b804701f60134337402b872a04c423e864d06b61c543af829302ea161200bc6ad0ada08d40ba856f0c4a1cbc1c882910ec500562f48015000e086c00b83030bcd005e2f48009002a016c09c821b000e189c2a183030e66070c0c58111042600242f980170fb2068c0b7877c802f118424680b3002e177c06c846d007218ca00bc3050f0e073c26940158bee17a400485f30b7e1744230848d046219a400b86d70f361a4c2868015072e0e240bd85010f8e0d8c3a1855b07ee0c143c2820709a600ac2d886cb0bdd043602282de81e710b426d4047808e090206cc50b0d5210a421283970812158c3e84047829a062a004c009024a011c0a540678152) (ReplayFast.packedGroup 6 0x1b6a00ec369024a03f4054822b01b6051200dc5f70036001c1cd86fb0319006e3ef85f7000e16fc3d285da800f1f7c2fb80070bb6006c24a868d03a1006e0ab816d0002055c22d826f004613fc25c87930a4a042c00d84810f89006e112802900da00b42f64007800e006c00e830b0bed00760c680068037000400d81b90c1d006e0c6814f0002116c24a8029007600740b482010cb603fc00d40078fbe00dc00385f7065601542ed4005800a04e400080d7000a0b74014803500c2002c32d80330352068c0b5881e806b035c16e8029006a06ec116824b043e1e840b58252806f020c0008029043208941f884b1034606a43d08033005f1eec005401b8c920002003c5ed0fbe001a00cc34509e20c84416820700be025c16f401782e600b400b40078bee001c01485db092a00b4286851309c20e1411a834502de04bc0b0401782b60d1405c882c800f00a411281fd029a0b7c022815a80031f7c00080070036005c02080c7006e02cc2f4820b04e609540a28019005e0b7a01bc0950f55006e00b801a803f14f411340178002001c009853d00ea176c3ee86e2802714f413340078fbe176c00385f70aee01d2008c03703a606d432e80d0800f000400f8013009e176c04585f70bb6001c11285ed002e00440598199032217ac2338051046e029c32183090f2216642c8855b00ee0ae42248115010e06ac0d682de810f001c0c88203026101de11280bb01660d241b280fd056a1c343438149051a013419a4051844a088427081c303161434109804900a1013e003845900020744009c01b0002007c03f8012803b097c02740138026007200fc001003e01dc2ed8191010e0224045c5f7000e0b142f640898e6609fc11781c90015021e003845880ef000400f81d08047049410c8023037e036a00fc00700ee000400f807f8fc617da00fc215002705540d5806280031f7c0008007002500063ef8001003e0304059807e80f320a40ee80e10a35007e0038001002e17b42fb85db058a007a00bc0b301be005a038c39302da1f3c08f814f01421b142e1401f8aee024c0b640018002006e00380768027000c2f440018fbe01c4137807500f2120404a80cb037a007c05d85db05be1f0c1ba814f002600042f7401387a20c5434487370026119c182878703fe06bc080813c80270dcc15984b70ed5000604484fd00020c942f581ef08ce0c1400d80b9002604e200fc07100f2032c04a80750b7e176c16f80a10f86022406b81f5044219bc11c816f02be007c07d407980e201d400381910332064c0c2816f051a01e428e838505e61b040a580010bdd01e62df85db0142079a03ac0070bd9007600382250432007410b4071800e21e2031c0d703aa015e0a981430cba018a02ac2c50b421712013c5a10bed007615481d68027023404580f5018a01d402a4007800e004c01382b9016606440cc80e502f6067c00e400d833a1c7a003c00d00ae01c404e82b9000e0ecc1b580e90b1e06440cc8087021a064c0c0809f00f1021e0cc82dd0016073c0cf80bd010d0276003800d07661c7a02bc00d00ae06640bc817f0eee077416f405780ae001c00680918182038a043c16503e6069a02bc00d0886009c0438007032200840cc80e501c60ae4048809501961454187809d00ae06dc32e8113032206640728087000a19bc0e78121049902760a7833f01ba0472048c1910332039400381810a3a01e41d6833d00160474077822f0169009e0038363063e04ac0134087818e003203dc19d03f5009e0c884fd0979005e0d08194801b009c00680b3032206640728017012202f4416845c802f06442248007004203943b980170571009e00680b30322066407282250a0e08cc2a6800a802f0c6c3bc40138042001e00b801304d216fc0638027016601ec003823d0bd605bc18284670035001e0038099016e03242fd407b83220664072817502e605bc4168235044207ba013c0b3004e06440cc80e50306064c0af80cb023a0c8419480d2804f009c2ef830508ce02cc0c8819901ca006c05e801d905a19bc0f74013802617da00dc199032203ca00bc00d0036005c00e407183d6076c0d280cb05bd00f6087811c803b007422185e880370034063801b004e16fc0c1816f0bb600742f580b70479009e0d281990322073200dc5bf001a057c0cc819100e212041468175018e005c2ed80070bd602dc233830500f608dc3a781af004e138411180870f2d004e284801b046200340618013003a16fc2f4816f047a02640e84013818600340098175016606440cc80e5007a067c416800b03ee0ae404e808b09ed07de0cc80b3032202442244013818600340ba80b303220664072803d0466067c1908013074e00bc422800a8187006c00685bf0b4208940ba85eb0166119c1828215045207da006c00d0bed02460cc81910326030c23c809106f508ce061814d023903ce0c982290185037619080d701e60e0a069c0dd00150006069800080bf017c000422984520002010c0210001089e18c800081bb0374000422588ae000210ec595000106360c68000837b06f400040c7818e0002004c0090599085e2198000842b14ac00042078aca00020fec4a1000107ee2e0800083f31ffc00041f78a220002047c08f000105ce0b9800083e3160400041ef842a00020f5c353000107a600482d883bb))) (q (ReplayFast.packedGroup 6 0x17da002c5db001200142fb4009844a176c003800300161ccc0068385035a06ac00f80170012036402c40098036009c01180250f221664004858b003202ba004c013001100162bb80088007001400140018d2a0002013c6850011005600a86dd0001009618480088047190c0044021802a21ea007c00f0011007e3608008803b12ec000401b88b6000200cc2af000100460528008801b00140048011000e000c0a88203001e1ccc18d8046801717bc00480050022001c0018151044a003c1b280fd01521c34399800d035a06ac0058017809a072c16f400d802202a438687330406002a004c5ed000b1f7c004800108b600342fb8011002a00040028583070a176c0dc85eb0576116c19587910e121bd433f850f071e028c1d08107046a13740f485ef0c620abc0b18242801b000400881b90bd6001407b836b0c6e03a4227834706821dc400585ef051a047418980bd055e0b24419814705fe0f2c1ff4009802200141b583b30b1e03a400580bd02b203dc01e40058fbe002400381330d66001c004801d0022001400081b9026609e4107827503ca06f431185eb060a1b143c382ab070a042c32385170aaa103425a81790b5e1ee412b400980220cac004801b003a00340ce80170bb6000422d820b04f204ec09485eb0bde0c141e482af040a125c00c854e803b00742fb401b803a01ec2fb4009802200140008015003a006c302845f00f600342ff82af060a0f340c48597040a002424b82e703fe0fd408283ee803b0044000845b0656007437d87910f461e9c1c2871f00860026002832b003617fc2a3858700110076003801d0736098a00ec0010f4e1e8c3c8845b0656007c00e85470b0e17ac004c001060a002200fc0110bde0c7c1b1871f0256059c0cd814900b60b7a00ec0210021006e0028011000206e42fd40198b16156c00c85cd0155006600a82cb0d0e05dc32c401581760042009c001061216642bf856d038a00fc1be80a70dd607b2008c0050b7e0044181821b0bd100462df8209000f17a4002c7df000e004400280d50002057409282890cb604d409f843b030e0512002c007000a004409282270bed00160008005000e004415d85db002615dc1d087910bda041c2f585bf000202642f782370dea139c05640138022001c0e84011800e004400a80130002116c25c815d000a17dc29e85eb055e0f5c06781c703121114207825504da0a242be820106021622009c007002a1f8c0094015800e00643f18007028217dc0008011000a001c2ed84b9002a00042df85eb01321bac3dc4011800e004400987e30033007c2fb4013828217dc0ae8019000100462f7800108b612e42ed80070022004c2df80990035004e00980310002116c25c87e30b96183c05080b100661bdc292870f06ee042c1ec83a50ace16a2008c011000e050400e85f709fe008c287401d800e05042fb800709fe143c1c2844e8023001c2ed800102ae050401880150b96183c05080b10021006627f8010802b13fc0ab8001002303b438740078032001c0488019000e0304002801d0bd616fc09687dd0d89001e00c85db000e00a40088119005202ec2fb800108b6125418587a30f221e9c0ff850d0b120bac27085590b1608d40be817703bd0046000830508b617dc1cd87a30f221e9c370873f07ea137409186470f7a1e32003c5db0032004400380270b7d00462fb87a50b7d001e10c82250052001c2e5801103ae00bc02480da802308640028481019a01c42e280850055001e00083050432089422d800504de001c06d806502a601240eb8481012e136c0d78015061e0844040812702120092003c5f704de001c008802f0bda025c066802d05bd0056000830508b61e1c00a83ee805f127410c822503ae012c127402d808a018a00cc0010032116c0168029000212e415f83050cf213641028497090e08343c086470e32040c3c3402d84de07ec1c280290002116c25c83050f9213641fa83d500de084400081e303ca112a00cc0190bb601fc07c85f6805300142f54019803200a42f68001000a12e422d802f006a17ac18282bf005900d60008005001a039a017c001037a01ec05f8219044a07c408881d900a618ac047402d8cf213641028497090e083438c864702461e1a014c019005200b400080050bbe16f43eb882f0cf100a600c85ed0002001403e84810cf217aa00cc0190bd900261578008803300643e985f6803305c403f85f70002089410c84b9057e116c002826f09fe1e4c3f6835d04aa0f54275809303c201cc240848503b2075c37f8719036603c426c801900d60a343f785ea800f0894049805701d612c2002c0050e0a1f7c0028037000e00a401a8038805300d4000803b0052053c003867d02d2087c10084b908b61354240851d0a32017413d8197038200ba01bc00103720012019c2e1022d0016003801f0fbe001c002801d006600d62f687c30bb500ce00380050182146c10e87f8803b030403c4005803a176c002802d80d216fa002c5db0b7e00dc00385ed014200142668112803b001c2df85db00d2067400b4007800e17da00dc237047a13842728177031d001e003801b0e09001e3ef801b005a007400385ed024a15dc2de809b01aa019c2f0402d8df200740038023873e17b200ec001003a0af400d836902e604dc019882d03f1007600d801d0e12) (q (ReplayFast.packedGroup 2 0x82c00187c104e609e408185db00220002001c0070012082c001800f000a010400d81b10a2e1204139827909aa136c081801d0041002600280070006003c08d4005800e006c00785db000a082c30c82790206002400887c1000308dc12e84e500010026003801b000a186410582790006040c1058015092a) (ReplayFast.packedGroup 0 0xfbe006c003800f0012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2481405 : (runProg 6 (evenMask 217) (s2481405,get4 s2481405 0) p2481405).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  intro h3 h27 h28 h30 h44 h56 h58 h59 h60 h64 h74 h84 h91 h92 h93 h94 h122 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u67 := (R (R Z3906 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u39 := (R (R Z4039 u27 27) u91 91)
  have u103 := (R (R Z4040 u27 27) u91 91)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u150 := (R Z3528 u207 207)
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
  have good : Claims4 f s2481405 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1182,Z2484,Z4072⟩,⟨Z386,(R (R Z1653 u92 92) u94 94),Z2753,Z386⟩,⟨(R u7 Z710 7),(R u56 Z2023 56),(R u57 Z3110 57),(R u7 Z710 7)⟩,⟨(R u84 Z891 84),(R u101 Z2320 101),Z3505,(R u84 Z891 84)⟩⟩,⟨⟨(R u65 Z71 65),Z1235,Z2560,(R u65 Z71 65)⟩,⟨Z456,Z1754,Z2786,Z456⟩,⟨Z761,(R u121 Z2096 121),Z3211,Z761⟩,⟨(R u84 Z950 84),Z2349,Z3691,(R u84 Z950 84)⟩⟩,⟨⟨(R Z269 u5 5),(R (R (R (R Z1337 u74 74) u92 92) u94 94) u122 122),(R (R Z2616 u59 59) u179 179),(R Z269 u5 5)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1822,Z2843,(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨Z785,(R (R Z2166 u74 74) u122 122),(R (R Z3315 u120 120) u124 124),Z785⟩,⟨(R u93 Z1067 93),Z2374,Z3945,(R u93 Z1067 93)⟩⟩,⟨⟨(R u71 Z330 71),(R u93 Z1582 93),(R u60 (R u56 Z2658 56) 60),(R u71 Z330 71)⟩,⟨Z652,(R u37 Z1906 37),(R u57 Z2925 57),Z652⟩,⟨Z811,Z2251,Z3375,Z811⟩,⟨Z1129,Z2414,Z4026,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1196,(R u57 Z2493 57),Z4112⟩,⟨(R u65 Z424 65),(R Z1657 u92 92),Z2758,(R u65 Z424 65)⟩,⟨(R u7 Z723 7),(R u56 Z2031 56),Z3158,(R u7 Z723 7)⟩,⟨(R u84 Z901 84),Z2332,Z3633,(R u84 Z901 84)⟩⟩,⟨⟨Z159,(R u121 Z1270 121),(R (R Z2567 u58 58) u178 178),Z159⟩,⟨Z493,(R Z1760 u97 97),Z2798,Z493⟩,⟨Z768,(R u121 Z2109 121),(R (R (R Z3234 u59 59) u64 64) u191 191),Z768⟩,⟨(R u84 Z1019 84),Z2358,Z3752,(R u84 Z1019 84)⟩⟩,⟨⟨Z287,(R u93 Z1487 93),Z2641,Z287⟩,⟨(R (R Z596 u74 74) u92 92),(R (R Z1839 u44 44) u164 164),(R (R Z2856 u103 103) u120 120),(R (R Z596 u74 74) u92 92)⟩,⟨Z791,Z2170,Z3319,Z791⟩,⟨(R (R Z1097 u30 30) u150 150),Z2381,Z3954,(R (R Z1097 u30 30) u150 150)⟩⟩,⟨⟨(R u7 Z339 7),(R u93 Z1594 93),Z2676,(R u7 Z339 7)⟩,⟨(R (R Z676 u30 30) u142 142),(R u37 Z1911 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R (R Z676 u30 30) u142 142)⟩,⟨(R u65 Z840 65),Z2260,Z3386,(R u65 Z840 65)⟩,⟨(R u7 Z1143 7),Z2439,(R (R Z4035 u27 27) u91 91),(R u7 Z1143 7)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1203 u20 20),(R u121 Z2516 121),Z4141⟩,⟨Z444,Z1729,(R u56 Z2766 56),Z444⟩,⟨(R u71 Z739 71),(R (R Z2060 u103 103) u120 120),(R (R (R Z3183 u30 30) u58 58) u190 190),(R u71 Z739 71)⟩,⟨(R u84 Z905 84),Z2340,Z3645,(R u84 Z905 84)⟩⟩,⟨⟨(R u84 Z181 84),Z1288,(R Z2589 u122 122),(R u84 Z181 84)⟩,⟨(R (R Z519 u3 3) u27 27),(R (R (R Z1787 u3 3) u33 33) u39 39),(R Z2803 u120 120),(R (R Z519 u3 3) u27 27)⟩,⟨Z773,(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z3260 u125 125),Z773⟩,⟨Z1023,Z2365,Z3820,Z1023⟩⟩,⟨⟨Z293,(R (R (R u93 Z1497 93) u94 94) u125 125),Z2645,Z293⟩,⟨(R u93 Z628 93),Z1852,(R u56 Z2875 56),(R u93 Z628 93)⟩,⟨Z797,Z2203,Z3324,Z797⟩,⟨Z1105,Z2388,Z3965,Z1105⟩⟩,⟨⟨(R u7 Z343 7),Z1614,(R (R Z2694 u120 120) u124 124),(R u7 Z343 7)⟩,⟨Z693,(R u101 Z1935 101),(R u121 Z2942 121),Z693⟩,⟨Z869,(R Z2270 u124 124),Z3427,Z869⟩,⟨(R u71 Z1163 71),(R (R (R Z2458 u44 44) u64 64) u176 176),(R (R Z4043 u27 27) u91 91),(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u84 Z1219 84),(R u121 Z2529 121),(R u1 Z45 1)⟩,⟨Z452,(R Z1737 u33 33),Z2770,Z452⟩,⟨(R u71 Z746 71),(R u57 Z2074 57),(R (R (R Z3206 u94 94) u122 122) u125 125),(R u71 Z746 71)⟩,⟨Z917,Z2344,Z3665,Z917⟩⟩,⟨⟨(R u84 Z186 84),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2593 u122 122),(R u84 Z186 84)⟩,⟨(R (R Z545 u67 67) u91 91),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u56 Z2811 56),(R (R Z545 u67 67) u91 91)⟩,⟨Z777,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3294,Z777⟩,⟨(R u93 Z1058 93),Z2370,Z3866,(R u93 Z1058 93)⟩⟩,⟨⟨(R u7 Z304 7),Z1563,Z2650,(R u7 Z304 7)⟩,⟨(R u93 Z637 93),(R u101 Z1891 101),(R (R (R u56 Z2884 56) u64 64) u184 184),(R u93 Z637 93)⟩,⟨Z801,Z2220,Z3352,Z801⟩,⟨(R Z1124 u94 94),(R Z2404 u39 39),Z4015,(R Z1124 u94 94)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u101 Z2729 101),(R u71 Z364 71)⟩,⟨(R Z702 u94 94),(R u101 Z1939 101),(R u121 Z3036 121),(R Z702 u94 94)⟩,⟨Z882,(R u37 Z2281 37),Z3488,Z882⟩,⟨(R u71 Z1171 71),Z2468,(R (R Z4049 u27 27) u91 91),(R u71 Z1171 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1184,Z2485,Z4073⟩,⟨(R u1 Z389 1),(R (R Z1654 u92 92) u94 94),(R u56 Z2754 56),(R u1 Z389 1)⟩,⟨(R u7 Z713 7),(R u56 Z2025 56),(R u57 Z3111 57),(R u7 Z713 7)⟩,⟨(R u84 Z892 84),(R Z2325 u125 125),Z3545,(R u84 Z892 84)⟩⟩,⟨⟨(R Z87 u74 74),(R u57 Z1244 57),(R (R Z2562 u58 58) u178 178),(R Z87 u74 74)⟩,⟨Z457,Z1755,Z2788,Z457⟩,⟨Z762,(R u121 Z2100 121),Z3226,Z762⟩,⟨(R (R Z969 u67 67) u91 91),Z2351,Z3742,(R (R Z969 u67 67) u91 91)⟩⟩,⟨⟨(R Z270 u5 5),(R (R (R Z1339 u74 74) u94 94) u122 122),(R (R Z2618 u59 59) u179 179),(R Z270 u5 5)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1828,Z2847,(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨Z787,(R (R Z2167 u74 74) u122 122),(R (R Z3316 u120 120) u124 124),Z787⟩,⟨(R Z1072 u69 69),Z2375,Z3948,(R Z1072 u69 69)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u93 Z1583 93),(R u56 Z2659 56),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z653,(R u37 Z1907 37),(R u57 Z2926 57),Z653⟩,⟨(R u1 Z814 1),Z2253,Z3382,(R u1 Z814 1)⟩,⟨(R u7 Z1135 7),Z2418,Z4027,(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u56 Z1197 56),(R u57 Z2497 57),Z4133⟩,⟨(R u65 Z427 65),(R (R Z1658 u92 92) u94 94),Z2762,(R u65 Z427 65)⟩,⟨(R u7 Z725 7),(R Z2033 u39 39),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u7 Z725 7)⟩,⟨(R u84 Z902 84),Z2333,Z3635,(R u84 Z902 84)⟩⟩,⟨⟨(R (R Z162 u3 3) u20 20),(R u121 Z1271 121),Z2573,(R (R Z162 u3 3) u20 20)⟩,⟨Z497,(R Z1761 u97 97),Z2799,Z497⟩,⟨Z770,Z2117,(R (R (R Z3236 u59 59) u64 64) u191 191),Z770⟩,⟨(R (R u84 Z1020 84) u92 92),Z2359,Z3754,(R (R u84 Z1020 84) u92 92)⟩⟩,⟨⟨Z289,(R u93 Z1490 93),Z2642,Z289⟩,⟨(R (R Z598 u74 74) u92 92),(R (R Z1842 u44 44) u164 164),(R u56 Z2863 56),(R (R Z598 u74 74) u92 92)⟩,⟨Z794,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3321,Z794⟩,⟨(R (R Z1098 u30 30) u150 150),Z2382,Z3958,(R (R Z1098 u30 30) u150 150)⟩⟩,⟨⟨(R u7 Z340 7),(R u93 Z1595 93),(R u84 Z2677 84),(R u7 Z340 7)⟩,⟨Z680,(R u37 Z1913 37),(R u121 Z2936 121),Z680⟩,⟨(R u65 Z849 65),Z2262,Z3390,(R u65 Z849 65)⟩,⟨(R u7 Z1146 7),Z2444,(R (R Z4038 u27 27) u91 91),(R u7 Z1146 7)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u84 Z1209 84),(R u121 Z2519 121),Z4151⟩,⟨Z446,Z1732,(R u56 Z2767 56),Z446⟩,⟨(R u71 Z740 71),Z2064,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R u71 Z740 71)⟩,⟨(R u84 Z906 84),Z2341,Z3651,(R u84 Z906 84)⟩⟩,⟨⟨(R u84 Z183 84),Z1296,Z2590,(R u84 Z183 84)⟩,⟨Z523,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2806,Z523⟩,⟨Z774,(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z3261 u125 125),Z774⟩,⟨Z1050,Z2367,Z3823,Z1050⟩⟩,⟨⟨(R Z295 u69 69),(R (R (R u93 Z1498 93) u94 94) u125 125),Z2646,(R Z295 u69 69)⟩,⟨(R u93 Z631 93),Z1868,(R (R (R u56 Z2880 56) u64 64) u184 184),(R u93 Z631 93)⟩,⟨Z798,Z2217,Z3327,Z798⟩,⟨Z1108,Z2389,Z3978,Z1108⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2700,(R u7 Z344 7)⟩,⟨(R (R Z699 u74 74) u94 94),(R u101 Z1936 101),(R u121 Z2943 121),(R (R Z699 u74 74) u94 94)⟩,⟨Z871,(R Z2274 u124 124),Z3443,Z871⟩,⟨(R u71 Z1165 71),(R (R (R Z2460 u44 44) u64 64) u176 176),(R (R Z4044 u27 27) u91 91),(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u84 Z1220 84),(R u121 Z2532 121),(R u65 Z62 65)⟩,⟨Z453,Z1749,Z2771,Z453⟩,⟨(R u71 Z748 71),(R u57 Z2076 57),(R (R (R Z3207 u94 94) u122 122) u125 125),(R u71 Z748 71)⟩,⟨(R (R (R Z938 u3 3) u20 20) u27 27),Z2345,Z3666,(R (R (R Z938 u3 3) u20 20) u27 27)⟩⟩,⟨⟨(R u84 Z187 84),(R (R (R Z1313 u30 30) u58 58) u154 154),Z2594,(R u84 Z187 84)⟩,⟨Z546,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u56 Z2813 56),Z546⟩,⟨Z778,Z2145,Z3300,Z778⟩,⟨(R u93 Z1060 93),Z2371,Z3868,(R u93 Z1060 93)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z1574 u27 27) u29 29),(R u60 (R u56 Z2652 56) 60),(R u7 Z305 7)⟩,⟨(R u93 Z641 93),(R u101 Z1892 101),(R (R (R u56 Z2885 56) u64 64) u184 184),(R u93 Z641 93)⟩,⟨Z802,Z2221,Z3353,Z802⟩,⟨(R Z1126 u94 94),(R Z2406 u39 39),(R (R Z4017 u27 27) u91 91),(R Z1126 u94 94)⟩⟩,⟨⟨(R u71 Z365 71),Z1641,(R u101 Z2736 101),(R u71 Z365 71)⟩,⟨(R (R Z703 u74 74) u94 94),(R u101 Z1940 101),(R u121 Z3037 121),(R (R Z703 u74 74) u94 94)⟩,⟨Z884,(R Z2299 u173 173),Z3491,Z884⟩,⟨(R u71 Z1172 71),Z2473,Z4067,(R u71 Z1172 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u56 Z1186 56),Z2486,Z4077⟩,⟨(R u1 Z392 1),(R (R Z1655 u92 92) u94 94),(R u56 Z2755 56),(R u1 Z392 1)⟩,⟨(R u7 Z714 7),(R u56 Z2028 56),(R u57 Z3116 57),(R u7 Z714 7)⟩,⟨(R u84 Z894 84),Z2329,Z3610,(R u84 Z894 84)⟩⟩,⟨⟨Z141,(R u57 Z1245 57),(R (R Z2563 u58 58) u178 178),Z141⟩,⟨Z459,Z1756,Z2796,Z459⟩,⟨Z764,(R u121 Z2102 121),(R (R (R Z3232 u59 59) u64 64) u191 191),Z764⟩,⟨(R (R u84 Z1017 84) u92 92),Z2353,Z3743,(R (R u84 Z1017 84) u92 92)⟩⟩,⟨⟨Z284,(R (R (R (R Z1340 u74 74) u92 92) u94 94) u122 122),(R (R Z2619 u59 59) u179 179),Z284⟩,⟨(R (R Z593 u74 74) u92 92),Z1830,Z2850,(R (R Z593 u74 74) u92 92)⟩,⟨Z788,(R (R Z2168 u74 74) u122 122),Z3317,Z788⟩,⟨Z1076,Z2376,Z3951,Z1076⟩⟩,⟨⟨Z334,Z1588,(R u60 Z2661 60),Z334⟩,⟨(R Z674 u142 142),(R u37 Z1909 37),(R u57 Z2927 57),(R Z674 u142 142)⟩,⟨(R u1 Z819 1),Z2256,Z3384,(R u1 Z819 1)⟩,⟨(R u7 Z1137 7),(R Z2432 u103 103),Z4028,(R u7 Z1137 7)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u56 Z1198 56),(R u57 Z2499 57),Z4134⟩,⟨(R u65 Z430 65),Z1712,(R u56 Z2764 56),(R u65 Z430 65)⟩,⟨(R u71 Z733 71),Z2055,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R u71 Z733 71)⟩,⟨(R u84 Z903 84),Z2335,Z3641,(R u84 Z903 84)⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),(R u121 (R u93 Z1279 93) 121),Z2579,(R (R Z164 u3 3) u20 20)⟩,⟨Z500,Z1765,(R Z2800 u120 120),Z500⟩,⟨Z771,Z2126,(R Z3258 u125 125),Z771⟩,⟨(R (R u84 Z1021 84) u92 92),Z2361,Z3756,(R (R u84 Z1021 84) u92 92)⟩⟩,⟨⟨Z290,(R (R (R u93 Z1495 93) u94 94) u125 125),Z2643,Z290⟩,⟨(R (R Z620 u5 5) u29 29),(R (R Z1843 u44 44) u164 164),(R u56 Z2869 56),(R (R Z620 u5 5) u29 29)⟩,⟨Z795,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3322,Z795⟩,⟨(R Z1099 u150 150),Z2383,Z3962,(R Z1099 u150 150)⟩⟩,⟨⟨(R u7 Z341 7),(R Z1604 u91 91),(R u84 Z2683 84),(R u7 Z341 7)⟩,⟨Z682,(R u37 Z1915 37),(R u121 Z2937 121),Z682⟩,⟨Z859,Z2264,Z3424,Z859⟩,⟨(R u7 Z1148 7),Z2450,(R (R Z4041 u27 27) u91 91),(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1210,(R u121 Z2523 121),Z4153⟩,⟨Z447,(R Z1734 u33 33),(R u56 Z2768 56),Z447⟩,⟨(R u71 Z742 71),(R u57 Z2067 57),Z3198,(R u71 Z742 71)⟩,⟨Z907,Z2342,Z3661,Z907⟩⟩,⟨⟨(R u84 Z184 84),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z2591 u122 122),(R u84 Z184 84)⟩,⟨Z526,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u56 Z2807 56),Z526⟩,⟨Z775,(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z3263 u125 125),Z775⟩,⟨(R u93 Z1051 93),Z2368,Z3824,(R u93 Z1051 93)⟩⟩,⟨⟨(R Z296 u69 69),Z1553,(R u56 Z2648 56),(R Z296 u69 69)⟩,⟨Z632,(R u37 Z1875 37),(R (R (R u56 Z2881 56) u64 64) u184 184),Z632⟩,⟨Z799,Z2218,Z3328,Z799⟩,⟨Z1112,Z2392,Z3999,Z1112⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u37 Z2703 37),(R u71 Z361 71)⟩,⟨(R Z700 u74 74),(R u101 Z1937 101),(R u121 Z2944 121),(R Z700 u74 74)⟩,⟨Z873,Z2276,Z3446,Z873⟩,⟨(R u71 Z1167 71),(R (R (R Z2461 u44 44) u64 64) u176 176),(R (R Z4045 u27 27) u91 91),(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1222,Z2541,(R u65 Z67 65)⟩,⟨Z454,Z1750,Z2773,Z454⟩,⟨(R u71 Z749 71),(R u57 Z2080 57),(R (R (R Z3209 u94 94) u122 122) u125 125),(R u71 Z749 71)⟩,⟨(R u84 Z944 84),Z2346,Z3668,(R u84 Z944 84)⟩⟩,⟨⟨(R Z189 u67 67),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2606,(R Z189 u67 67)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u56 Z2815 56),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨Z779,Z2154,Z3306,Z779⟩,⟨Z1062,Z2372,Z3942,Z1062⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R Z1579 u27 27) u29 29),(R u56 Z2653 56),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u93 Z644 93),(R u101 Z1901 101),(R u57 Z2923 57),(R u93 Z644 93)⟩,⟨Z803,Z2222,Z3357,Z803⟩,⟨(R Z1127 u94 94),(R Z2408 u39 39),Z4019,(R Z1127 u94 94)⟩⟩,⟨⟨(R u71 Z366 71),Z1642,(R u101 Z2742 101),(R u71 Z366 71)⟩,⟨(R (R Z704 u74 74) u94 94),(R u101 Z1941 101),(R u121 Z3039 121),(R (R Z704 u74 74) u94 94)⟩,⟨(R Z885 u20 20),(R u101 Z2311 101),Z3500,(R Z885 u20 20)⟩,⟨(R u71 Z1175 71),Z2480,Z4070,(R u71 Z1175 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u56 Z1191 56),(R u57 Z2490 57),Z4105⟩,⟨(R u1 Z401 1),(R Z1656 u94 94),(R u56 Z2757 56),(R u1 Z401 1)⟩,⟨(R u7 Z722 7),Z2029,(R u57 Z3117 57),(R u7 Z722 7)⟩,⟨Z897,Z2330,Z3632,Z897⟩⟩,⟨⟨Z156,(R u121 (R u93 Z1268 93) 121),(R (R Z2565 u58 58) u178 178),Z156⟩,⟨Z460,Z1758,Z2797,Z460⟩,⟨Z765,(R u121 Z2106 121),(R (R (R Z3233 u59 59) u64 64) u191 191),Z765⟩,⟨(R (R u84 Z1018 84) u92 92),Z2356,Z3746,(R (R u84 Z1018 84) u92 92)⟩⟩,⟨⟨Z285,(R u93 Z1485 93),(R (R Z2620 u59 59) u179 179),Z285⟩,⟨(R (R Z595 u74 74) u92 92),Z1831,(R (R Z2855 u103 103) u120 120),(R (R Z595 u74 74) u92 92)⟩,⟨Z790,(R (R Z2169 u74 74) u122 122),Z3318,Z790⟩,⟨Z1088,Z2378,Z3953,Z1088⟩⟩,⟨⟨(R u7 Z335 7),Z1589,(R u60 (R u56 Z2664 56) 60),(R u7 Z335 7)⟩,⟨(R (R Z675 u30 30) u142 142),(R u37 Z1910 37),(R u57 Z2928 57),(R (R Z675 u30 30) u142 142)⟩,⟨(R u1 Z821 1),Z2258,Z3385,(R u1 Z821 1)⟩,⟨(R u7 Z1139 7),Z2435,Z4032,(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u56 Z1202 56),(R u57 Z2503 57),Z4138⟩,⟨Z443,Z1726,(R u56 Z2765 56),Z443⟩,⟨(R u71 Z736 71),(R (R Z2058 u103 103) u120 120),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R u71 Z736 71)⟩,⟨(R u84 Z904 84),Z2339,Z3644,(R u84 Z904 84)⟩⟩,⟨⟨Z178,(R u121 (R u93 Z1280 93) 121),(R Z2588 u122 122),Z178⟩,⟨(R (R Z514 u3 3) u27 27),Z1773,(R Z2802 u120 120),(R (R Z514 u3 3) u27 27)⟩,⟨Z772,Z2135,(R Z3259 u125 125),Z772⟩,⟨(R (R u84 Z1022 84) u92 92),Z2362,Z3757,(R (R u84 Z1022 84) u92 92)⟩⟩,⟨⟨Z291,(R (R (R u93 Z1496 93) u94 94) u125 125),Z2644,Z291⟩,⟨(R (R Z625 u5 5) u29 29),(R (R Z1844 u44 44) u164 164),(R u56 Z2872 56),(R (R Z625 u5 5) u29 29)⟩,⟨Z796,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3323,Z796⟩,⟨(R (R Z1100 u30 30) u150 150),Z2385,(R (R Z3963 u27 27) u91 91),(R (R Z1100 u30 30) u150 150)⟩⟩,⟨⟨(R u7 Z342 7),Z1606,(R u84 Z2689 84),(R u7 Z342 7)⟩,⟨Z687,(R u101 Z1933 101),(R u121 Z2938 121),Z687⟩,⟨Z864,Z2267,Z3425,Z864⟩,⟨(R u7 Z1149 7),(R (R (R Z2456 u44 44) u64 64) u176 176),(R (R Z4042 u27 27) u91 91),(R u7 Z1149 7)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u84 Z1213 84),(R u121 Z2525 121),Z4156⟩,⟨Z450,(R Z1735 u33 33),(R u56 Z2769 56),Z450⟩,⟨(R u71 Z745 71),(R u57 Z2070 57),(R (R Z3205 u122 122) u125 125),(R u71 Z745 71)⟩,⟨Z909,Z2343,Z3663,Z909⟩⟩,⟨⟨Z185,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z2592 u122 122),Z185⟩,⟨(R (R Z540 u67 67) u91 91),Z1799,(R u56 Z2808 56),(R (R Z540 u67 67) u91 91)⟩,⟨Z776,(R (R Z2142 u58 58) u170 170),Z3293,Z776⟩,⟨(R u93 Z1054 93),Z2369,Z3854,(R u93 Z1054 93)⟩⟩,⟨⟨(R Z298 u69 69),Z1562,(R u60 Z2649 60),(R Z298 u69 69)⟩,⟨(R u93 Z635 93),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R (R u56 Z2883 56) u64 64) u184 184),(R u93 Z635 93)⟩,⟨Z800,Z2219,Z3351,Z800⟩,⟨(R Z1123 u94 94),Z2394,(R (R Z4000 u27 27) u91 91),(R Z1123 u94 94)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u37 Z2712 37),(R u71 Z362 71)⟩,⟨(R (R Z701 u74 74) u94 94),(R u101 Z1938 101),(R (R (R u121 Z2945 121) u122 122) u125 125),(R (R Z701 u74 74) u94 94)⟩,⟨Z881,(R u37 Z2278 37),Z3469,Z881⟩,⟨(R u71 Z1169 71),Z2467,(R (R Z4048 u27 27) u91 91),(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u84 Z1225 84),Z2548,(R u65 Z68 65)⟩,⟨Z455,Z1752,Z2784,Z455⟩,⟨Z758,(R u121 Z2093 121),(R (R Z3210 u94 94) u122 122),Z758⟩,⟨(R u84 Z947 84),Z2348,Z3670,(R u84 Z947 84)⟩⟩,⟨⟨Z247,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R Z2615 u59 59) u179 179),Z247⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1818,(R Z2832 u39 39),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,⟨Z780,(R Z2164 u122 122),(R (R Z3311 u120 120) u124 124),Z780⟩,⟨(R u93 Z1064 93),Z2373,(R (R Z3943 u27 27) u91 91),(R u93 Z1064 93)⟩⟩,⟨⟨(R u71 Z320 71),(R u93 Z1581 93),(R u60 Z2655 60),(R u71 Z320 71)⟩,⟨(R Z647 u69 69),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z2924 57),(R Z647 u69 69)⟩,⟨Z804,Z2250,Z3372,Z804⟩,⟨(R Z1128 u94 94),Z2411,Z4022,(R Z1128 u94 94)⟩⟩,⟨⟨(R u71 Z368 71),Z1652,(R Z2748 u125 125),(R u71 Z368 71)⟩,⟨Z705,Z2011,(R u57 Z3106 57),Z705⟩,⟨(R Z887 u20 20),(R u101 Z2317 101),Z3501,(R Z887 u20 20)⟩,⟨Z1177,Z2483,Z4071,Z1177⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2481405 ok2481405)
