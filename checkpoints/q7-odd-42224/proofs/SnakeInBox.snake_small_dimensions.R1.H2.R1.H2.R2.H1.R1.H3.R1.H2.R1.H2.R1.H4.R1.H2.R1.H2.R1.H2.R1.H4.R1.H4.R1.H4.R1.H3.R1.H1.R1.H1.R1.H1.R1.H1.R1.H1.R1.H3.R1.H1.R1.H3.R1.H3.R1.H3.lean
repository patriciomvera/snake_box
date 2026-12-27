import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s2486943 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 139652204838996) (lf 286739) (lf 286739)) (lf 15235080355) (lf 6912925767) (lf 679987)) (node (lf 9961593105864873607174) (lf 102815948431523) (lf 414377900465750036) (lf 3293455)) (node (lf 117110136316053) (lf 12550840499) (lf 8523604059) (lf 15301927012)) (node (lf 18143888236565) (lf 69823350956063) (lf 7047274597) (lf 139650057355316))) (node (node (lf 4630585349) (lf 125905692565667) (lf 1679555) (lf 1040507)) (node (lf 10805715085) (lf 11611185293) (lf 51682885550102) (lf 3326245)) (node (lf 84023517546408279781031942) (lf 99517749035156) (lf 753696) (lf 13892780056)) (node (lf 4228112407) (lf 140200686117047) (lf 16846282987) (lf 12482895930))) (node (node (lf 73735) (lf 56628540203047) (lf 15906611405) (lf 69827176546366)) (node (lf 12013723795) (lf 16040468655) (lf 136354006220952) (lf 3277151)) (node (lf 18143619768329) (lf 104465886920854) (lf 1876069) (lf 116558702215196)) (node (lf 2214846489) (lf 35738289045536) (lf 59930162339885) (lf 16644571200))) (node (node (lf 684626317392527492) (lf 15637733513) (lf 6107619411) (lf 17249009856)) (node (lf 46732801187861) (lf 11879702701) (lf 6241869909) (lf 12080021511)) (node (lf 972865490711134356) (lf 12953493661) (lf 1062977070777794724) (lf 125355869110316)) (node (lf 106113677893785) (lf 1859779) (lf 140203773485287) (lf 14227767375)))) (node (node (node (node (lf 1204357) (lf 139652339056726) (lf 1204357) (lf 1204357)) (lf 55528357404707) (lf 7047012421) (lf 2056371)) (node (lf 1695889) (lf 1053937981860438178) (lf 121510599237829) (lf 3227925)) (node (lf 117110136283269) (lf 12282388643) (lf 105785658223678075989245982) (lf 2031751)) (node (lf 14832345243) (lf 69823216705583) (lf 136904835916005) (lf 13087719478))) (node (node (lf 4630814725) (lf 15369347237) (lf 1925327) (lf 8523833451)) (node (lf 11879587985) (lf 3288719403) (lf 122609976533143) (lf 3195179)) (node (lf 100615985504407) (lf 34088551858198) (lf 6778806307) (lf 126454038577176)) (node (lf 14966595743) (lf 105015911309471) (lf 1941613) (lf 125356808634426))) (node (node (lf 1122439) (lf 15503515811) (lf 647239) (lf 141304358985951)) (node (lf 1220629) (lf 16040452263) (lf 6376087579) (lf 3211631)) (node (lf 17593863946260) (lf 549473243359494170) (lf 468429893160960036) (lf 16644276252)) (node (lf 35736342732817) (lf 141300197744817) (lf 130307833233580) (lf 14227767363))) (node (node (lf 9887797112474236461060) (lf 127555161342116) (lf 14698586323) (lf 3252619)) (node (lf 83418980840616371454885892) (lf 12953460881) (lf 761933) (lf 12482723847)) (node (lf 1269787) (lf 105565599989932) (lf 61029808136231) (lf 100067638165556)) (node (lf 864779649745649816) (lf 6778691653) (lf 1144045712696787118) (lf 15301640271)))) (node (node (node (node (lf 1335431) (lf 16644882534) (lf 1335431) (lf 1335431)) (lf 55528357404677) (lf 4698177544) (lf 137454121795762)) (node (lf 1695903) (lf 1417261) (lf 972894631594852500) (lf 3195163)) (node (lf 1237015) (lf 1482805) (lf 1144036915530088654) (lf 94568200896536)) (node (lf 1302559) (lf 96111964126363120197550110) (lf 136355080093924) (lf 117659958689846))) (node (node (lf 11074084997) (lf 99517413499013) (lf 1053962173398220994) (lf 17114816731)) (node (lf 1812111379) (lf 3154468903) (lf 999917878962077846) (lf 3350935)) (node (lf 118209782145171) (lf 105015642841255) (lf 106993846205060452603936802) (lf 98966515908636)) (node (lf 12819095703) (lf 140200551833775) (lf 59930565189677) (lf 12885450816))) (node (node (lf 1122313) (lf 127005875298467) (lf 1695943) (lf 1153061709118554334)) (node (lf 29139004465171) (lf 35737416622125) (lf 14832853203) (lf 3187075)) (node (lf 84122774184073) (lf 9224227823600260169882) (lf 128108474425541) (lf 102266124582956)) (node (lf 2214797329) (lf 1153027620231053472) (lf 7449960551) (lf 15301640259))) (node (node (lf 95118293082253) (lf 127555161325704) (lf 14698569875) (lf 3350935)) (node (lf 99516339626131) (lf 3959857203) (lf 6241820701) (lf 1597575)) (node (lf 10404368998033204142098) (lf 35738356244535) (lf 131407277777063) (lf 13087703092)) (node (lf 2617548835) (lf 97926681115943859833552900) (lf 7382859824) (lf 2031695)))) (node (node (node (lf 873787397950718084) (lf 11611185315) (lf 630851) (lf 17181909208)) (node (lf 2214731789) (lf 11879686315) (lf 52232641470535) (lf 3178789)) (node (lf 47830836387863) (lf 29140413874196) (lf 6308986912) (lf 105563317338136)) (node (lf 6375612447) (lf 106115691405471) (lf 4501501009324950700074) (lf 139650191573046))) (node (node (lf 11074183301) (lf 8412526040113556504708) (lf 15906513101) (lf 1144052309766652090)) (node (lf 5570256915) (lf 4058562945784431853606) (lf 136903762043033) (lf 3195211)) (node (lf 7896026205551422750854) (lf 855784546461073558) (lf 15772475619) (lf 10469531676)) (node (lf 1318945) (lf 1581121) (lf 892973) (lf 116561118134336))) (node (node (lf 84122371432581) (lf 11208532105) (lf 1728595) (lf 1148555359906676926)) (node (lf 29138736029701) (lf 4362477613) (lf 9224371956933029675162) (lf 10469212167)) (node (lf 119307280507017) (lf 12550840493) (lf 1062977070778040516) (lf 11543371820)) (node (lf 88521357631641) (lf 811075) (lf 8523735087) (lf 2031683))) (node (node (lf 918828892453707908) (lf 58827831877675) (lf 46734814781461) (lf 3162383)) (node (lf 99516339658901) (lf 3691405347) (lf 121510666272924) (lf 14228185172)) (node (lf 120407060603027) (lf 35738356211759) (lf 1044962122311188646) (lf 117659824472116)) (node (lf 3615787041520735256611) (lf 1026937276964839618) (lf 1007699) (lf 117661971955796))))) (node (node (node (node (node (lf 548899) (lf 125358687682646) (lf 548899) (lf 548899)) (lf 8338730055520019054755) (lf 98531217821735768159698950) (lf 67076786634802)) (node (lf 1187975) (lf 129204227498147) (lf 50583239688212) (lf 3326223)) (node (lf 99516339626117) (lf 12148170915) (lf 8523604055) (lf 15435874311)) (node (lf 18143888236557) (lf 34638576148527) (lf 7047274597) (lf 102266795671606))) (node (node (lf 2483134469) (lf 125906229436579) (lf 1794253) (lf 1007723)) (node (lf 11879456909) (lf 15906218125) (lf 122610110881991) (lf 3211559)) (node (lf 87421443301523) (lf 1499191) (lf 1859683) (lf 116558433779736)) (node (lf 6375596055) (lf 140200686117039) (lf 16040943787) (lf 13893058618))) (node (node (lf 188423) (lf 10846928735012479320070) (lf 14832738445) (lf 69827176415294)) (node (lf 14161207443) (lf 11745452199) (lf 6376104027) (lf 3318163)) (node (lf 18143619751945) (lf 855784546461073558) (lf 55531981545509) (lf 117658213859356)) (node (lf 4362346527) (lf 4362469408) (lf 130307900350637) (lf 139650862661696))) (node (node (lf 1155085) (lf 15637815461) (lf 5839151123) (lf 3162371)) (node (lf 46732801122309) (lf 12953460911) (lf 6241820749) (lf 12080701492)) (node (lf 972861642219094152) (lf 12953428125) (lf 1892455) (lf 126455380754476)) (node (lf 106113677893777) (lf 1613893) (lf 140203773485231) (lf 14228774996)))) (node (node (node (node (lf 1335429) (lf 126459138850916) (lf 1335429) (lf 1335429)) (lf 55528894275619) (lf 4765294601) (lf 1859795)) (node (lf 1302663) (lf 1053944579064430763) (lf 119311307415701) (lf 3277077)) (node (lf 6641530511650192507012) (lf 12282388627) (lf 140202699612375) (lf 17046683655)) (node (lf 14832378013) (lf 69823216705567) (lf 15638257893) (lf 12214460470))) (node (node (lf 2508919334607006007301) (lf 12148056197) (lf 1794243) (lf 8523833435)) (node (lf 7674638256168252833928) (lf 3288719399) (lf 999917878962176198) (lf 3309867)) (node (lf 118208171548823) (lf 30239925518358) (lf 7181492323) (lf 16644243480)) (node (lf 10671579287) (lf 140200551866551) (lf 7315742821) (lf 126456320278586))) (node (node (lf 1237127) (lf 12282355879) (lf 778319) (lf 141304358985919)) (node (lf 15944596496403) (lf 16040583343) (lf 6107586587) (lf 3244399)) (node (lf 17593863946248) (lf 549471593488007194) (lf 486444291670442020) (lf 139648446742556)) (node (lf 2214830097) (lf 141300197744801) (lf 130307833036972) (lf 14228676692))) (node (node (lf 9887797121270329483268) (lf 1044931881714614408) (lf 14295916691) (lf 3260675)) (node (lf 86321931657363) (lf 864788446912544912) (lf 6241755165) (lf 12483354682)) (node (lf 32437673631771) (lf 105565599924380) (lf 495453140528414790) (lf 102266661453876)) (node (lf 864779649745649808) (lf 5704818693) (lf 7449944113) (lf 15302516836)))) (node (node (node (node (lf 1335443) (lf 139653412798566) (lf 1335443) (lf 1335443)) (lf 55528894275589) (lf 57179302821896) (lf 141303956185305)) (node (lf 1695919) (lf 26941055131685) (lf 990909030104334484) (lf 3244315)) (node (lf 30238247673875) (lf 3557179428) (lf 1004422578034032798) (lf 98966247473176)) (node (lf 2214846491) (lf 96114251522628260181950494) (lf 1925227) (lf 125356540198966))) (node (node (lf 13221568645) (lf 125906229502117) (lf 486439342458830860) (lf 17114816699)) (node (lf 5570207763) (lf 7449468971) (lf 999917328870719638) (lf 3227973)) (node (lf 118209782210711) (lf 105015642841239) (lf 15504023779) (lf 100066027552796)) (node (lf 14966579351) (lf 140200551833759) (lf 893029) (lf 13087801408))) (node (node (lf 1677795333) (lf 127005875364007) (lf 1827023) (lf 1153061709118554302)) (node (lf 46732801122323) (lf 3288719405) (lf 14967070931) (lf 3219847)) (node (lf 119307280507029) (lf 12953542837) (lf 130307497681093) (lf 105564659515436)) (node (lf 4362346521) (lf 565315) (lf 8523735147) (lf 15302418532))) (node (node (lf 95118293049477) (lf 1400875) (lf 8043744303020015894674) (lf 3178761)) (node (lf 117108525670547) (lf 3557187619) (lf 121510733455517) (lf 1695751)) (node (lf 87421711769747) (lf 35738356244527) (lf 128108608413863) (lf 12080242740)) (node (lf 2885984291) (lf 125908377247941) (lf 7382827056) (lf 2031823)))) (node (node (node (lf 1089541) (lf 12148056227) (lf 876611) (lf 16712007896)) (node (lf 2214731785) (lf 11611234445) (lf 51682885648454) (lf 3195173)) (node (lf 47832447000599) (lf 3557064724) (lf 6308986912) (lf 10201096216)) (node (lf 2080595991) (lf 140200686117051) (lf 16040960235) (lf 105565599039546))) (node (node (lf 13221666949) (lf 1368103) (lf 14832738501) (lf 2089087)) (node (lf 10134659219) (lf 11879702699) (lf 136903762026649) (lf 3244363)) (node (lf 1253401) (lf 104465887019174) (lf 15504007331) (lf 13087506460)) (node (lf 35736342749213) (lf 35738356162593) (lf 7315497005) (lf 117660629778496))) (node (node (lf 9731907717) (lf 15637733541) (lf 5839167571) (lf 141304358969537)) (node (lf 46730922074117) (lf 3288702993) (lf 1810525) (lf 10470088732)) (node (lf 119307817394325) (lf 12550840477) (lf 1062977070778040484) (lf 13892943916)) (node (lf 106113677910173) (lf 1614019) (lf 69826438324327) (lf 2031811))) (node (node (lf 253969) (lf 58827831861283) (lf 50583239802948) (lf 3211535)) (node (lf 117108525703317) (lf 3691405331) (lf 121510263619740) (lf 14362001415)) (node (lf 981886983952629915) (lf 35738356211743) (lf 1071984270166769830) (lf 125356405981236)) (node (lf 11208532131) (lf 954875284410613892) (lf 1007667) (lf 125358553464916))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 126458199326806) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1351717) (lf 963883583311200390) (lf 2056419)) (node (lf 1302673) (lf 129205167038635) (lf 119311307530437) (lf 3178773)) (node (lf 117108525670533) (lf 12148170899) (lf 6376054815) (lf 15436144742)) (node (lf 414348759850500116) (lf 34638576148511) (lf 860263) (lf 105565330604086))) (node (node (lf 2483200005) (lf 12148121765) (lf 1925325) (lf 1007707)) (node (lf 10805715081) (lf 8707655931444491223180) (lf 122610110881943) (lf 3227943)) (node (lf 100615582834835) (lf 34638307581975) (lf 6913040483) (lf 117657945423896)) (node (lf 10805829783) (lf 140200686117023) (lf 16846250155) (lf 116560715481146))) (node (node (lf 319495) (lf 10847144907794593103878) (lf 15906480269) (lf 69826371108926)) (node (lf 12013756563) (lf 16040452267) (lf 6241869907) (lf 3342687)) (node (lf 144128933447761928) (lf 1531963) (lf 486445941139456068) (lf 125354795368476)) (node (lf 35736342732825) (lf 12953575585) (lf 130307497500845) (lf 1695811))) (node (node (lf 24740957888517) (lf 15637717129) (lf 102157552558725185994768402) (lf 3195139)) (node (lf 83417800140907063963435012) (lf 12953460909) (lf 761941) (lf 12214255623)) (node (lf 972865490711134344) (lf 12148121757) (lf 61029808365639) (lf 16644407340)) (node (lf 106113677861009) (lf 5704884293) (lf 140203773452463) (lf 14362001487)))) (node (node (node (node (lf 1597573) (lf 16644866148) (lf 1597573) (lf 1597573)) (lf 29140078338053) (lf 7046995977) (lf 1859763)) (node (lf 1433735) (lf 1053944578930204834) (lf 990910679573217476) (lf 3211543)) (node (lf 7822122132367603810436) (lf 12550824099) (lf 140202699612319) (lf 17046757502)) (node (lf 14832345229) (lf 69823216672815) (lf 16712016103) (lf 13893025846))) (node (node (lf 9463472261) (lf 15369412773) (lf 1925315) (lf 8523833403)) (node (lf 1204243) (lf 4228259887) (lf 999917878962176150) (lf 3178801)) (node (lf 118209782161559) (lf 34088551759894) (lf 6913024035) (lf 139648178307096)) (node (lf 12819095707) (lf 140200551866543) (lf 893035) (lf 16644522042))) (node (node (lf 1368199) (lf 15503581351) (lf 909391) (lf 141304358887615)) (node (lf 29138736029715) (lf 8781505959783715651750) (lf 4501428942933745877018) (lf 3285391)) (node (lf 17593863929864) (lf 12819325107) (lf 486445941139210276) (lf 98967589650476)) (node (lf 4362346525) (lf 17248559281) (lf 130307430383788) (lf 14362001475))) (node (node (lf 86321394720901) (lf 127554490237064) (lf 14698602707) (lf 3293443)) (node (lf 99516071190675) (lf 1466419) (lf 761885) (lf 12885426183)) (node (lf 32437539397651) (lf 102266662387868) (lf 495453140528414758) (lf 105565196386356)) (node (lf 864779649611399312) (lf 6778560517) (lf 7382859880) (lf 15435874383)))) (node (node (node (node (lf 1597587) (lf 17047683198) (lf 1597587) (lf 1597587)) (lf 10773132750418740527108) (lf 6979895304) (lf 140754200363224)) (node (lf 927837191354318982) (lf 486415151055323172) (lf 990910679573102740) (lf 3178785)) (node (lf 47830433718291) (lf 3557179412) (lf 1144036915530023070) (lf 100065759117336)) (node (lf 2214846487) (lf 106115691405495) (lf 7449960547) (lf 126456051843126))) (node (node (lf 11074117765) (lf 125905692565637) (lf 14027432133) (lf 16846250171)) (node (lf 1812127763) (lf 7449468967) (lf 136903762043093) (lf 3342661)) (node (lf 6715326495144419672198) (lf 100617327796375) (lf 15772459235) (lf 102265050841116)) (node (lf 14966841503) (lf 7084410014100092207262) (lf 7315693613) (lf 12885549120))) (node (node (lf 1677860873) (lf 8486322024707295297670) (lf 1958095) (lf 1153061709118423230)) (node (lf 29139004497941) (lf 4362477615) (lf 16846151899) (lf 10200743943)) (node (lf 88520954929289) (lf 12953542829) (lf 125909316706469) (lf 11543273516)) (node (lf 4362346513) (lf 581699) (lf 8523735143) (lf 15435874371))) (node (node (lf 112710479093893) (lf 32438747504683) (lf 1744981) (lf 3227913)) (node (lf 117110136283283) (lf 3557187603) (lf 121510330736797) (lf 1695879)) (node (lf 102815008792731) (lf 35738356244511) (lf 1071984270166999238) (lf 13893009460)) (node (lf 6644080675) (lf 125907840311429) (lf 7248609328) (lf 17046683727)))) (node (node (node (lf 1409359877) (lf 15369281699) (lf 12175328519692063703106) (lf 140754200363224)) (node (lf 3288473609) (lf 15906218155) (lf 51682885648406) (lf 3227941)) (node (lf 47832447049751) (lf 12148170901) (lf 6308986912) (lf 13087473688)) (node (lf 4228112411) (lf 106115691372719) (lf 15906726059) (lf 12482797626))) (node (node (lf 13221798021) (lf 30239724199971) (lf 15906480325) (lf 69826438225983)) (node (lf 12013707411) (lf 11879702695) (lf 136354006221012) (lf 3342667)) (node (lf 18143619768341) (lf 104465887019158) (lf 15772442787) (lf 10469629980)) (node (lf 2214846493) (lf 4362584112) (lf 7315693645) (lf 125357211287616))) (node (node (lf 10268778629) (lf 11879637129) (lf 6107603027) (lf 17249059064)) (node (lf 46732801155093) (lf 4362477585) (lf 6241869909) (lf 11543085063)) (node (lf 119307280490633) (lf 12550774941) (lf 1044961022799544484) (lf 116559775957036)) (node (lf 106113677910169) (lf 1630403) (lf 69826438291503) (lf 17046683715))) (node (node (lf 385041) (lf 10994736874783114616866) (lf 50583239802900) (lf 3244303)) (node (lf 99516071190661) (lf 3959840803) (lf 1826911) (lf 14362402902)) (node (lf 981886983952621714) (lf 69823350956087) (lf 1071983720075411622) (lf 126455917625396)) (node (lf 11476983971) (lf 1026932878448541828) (lf 811091) (lf 126458065109076))))) (node (node (node (node (node (lf 1106053) (lf 16644751446) (lf 1106053) (lf 1106053)) (lf 29140078338083) (lf 1035941177349128326) (lf 2056403)) (node (lf 1433745) (lf 129205167055019) (lf 121510330785989) (lf 3195157)) (node (lf 117110136348821) (lf 12550856883) (lf 8523603999) (lf 2031623)) (node (lf 414348759850450956) (lf 69823216705591) (lf 860261) (lf 12214362166))) (node (node (lf 4630683653) (lf 11611185285) (lf 1794255) (lf 1007675)) (node (lf 11879456905) (lf 1433647) (lf 119311441649815) (lf 3326247)) (node (lf 118207768879251) (lf 34088551858214) (lf 7181475939) (lf 125354526933016)) (node (lf 12819112095) (lf 105015911309487) (lf 9224444023324234498218) (lf 117660227125306))) (node (node (lf 581639) (lf 12282290339) (lf 1695823) (lf 141304358985967)) (node (lf 7748434236364146507923) (lf 12819226791) (lf 6376087635) (lf 3342691)) (node (lf 144128933447761928) (lf 549473243359494186) (lf 486445941139456036) (lf 126454307012636)) (node (lf 2214830105) (lf 17248559295) (lf 130307833233612) (lf 1695939))) (node (node (lf 42334217805837) (lf 96768164659336) (lf 14430150867) (lf 3227907)) (node (lf 83418980732527781374738436) (lf 11879686289) (lf 6241820701) (lf 12214919222)) (node (lf 972865490711117960) (lf 864793395117523100) (lf 56631493189671) (lf 139649520484396)) (node (lf 725166411895472272) (lf 6778626117) (lf 1076488969238724782) (lf 14362992726)))) (node (node (node (node (lf 1204359) (lf 139653278580836) (lf 1204359) (lf 1204359)) (lf 55528894341157) (lf 6979895364) (lf 1728691)) (node (lf 1433759) (lf 1053944579064422562) (lf 990910679573217428) (lf 3277079)) (node (lf 7822230220957683957892) (lf 12550824083) (lf 140202699579551) (lf 85772107743256)) (node (lf 8117288054694580748428) (lf 69823216672799) (lf 16712016101) (lf 116560447045686))) (node (node (lf 10000343173) (lf 15369281669) (lf 1925339) (lf 17114816747)) (node (lf 1543675923) (lf 7449485359) (lf 972895731106496662) (lf 3277119)) (node (lf 100615985488019) (lf 279253416822489110) (lf 7181459491) (lf 94568469331996)) (node (lf 14966579355) (lf 140200551866527) (lf 7315742765) (lf 139650460008506))) (node (node (lf 1630343) (lf 15503646887) (lf 1712335) (lf 141304358756543)) (node (lf 46730922074131) (lf 1450033) (lf 14967087323) (lf 3252619)) (node (lf 88520954929301) (lf 16845889723) (lf 130307766132963) (lf 100067101294636)) (node (lf 35736342700049) (lf 17248559265) (lf 1957999) (lf 14362894422))) (node (node (lf 95117487743109) (lf 127555161342088) (lf 14430134419) (lf 3326211)) (node (lf 117108257235091) (lf 3691421747) (lf 6241820749) (lf 12886007872)) (node (lf 50031738724379) (lf 1564735) (lf 468430992672604198) (lf 12080144436)) (node (lf 1335331) (lf 55530505150469) (lf 60480388137008) (lf 15436734566)))) (node (node (node (lf 1597603) (lf 10773348923200854310916) (lf 6979878920) (lf 17181909224)) (node (lf 1187857) (lf 486415151055323148) (lf 1761367) (lf 3244321)) (node (lf 30238650343447) (lf 29140413874196) (lf 770140) (lf 102264782405656)) (node (lf 4228128799) (lf 106115691405487) (lf 7449960491) (lf 16644489270))) (node (node (lf 13221601413) (lf 125906229436549) (lf 14832771277) (lf 16846119099)) (node (lf 5570224147) (lf 7449600047) (lf 119311441764505) (lf 3342663)) (node (lf 7895918115861830975622) (lf 105015642742935) (lf 15369789603) (lf 105563585773596)) (node (lf 8191210140627843104918) (lf 9371810785588751483038) (lf 893005) (lf 13893107776))) (node (node (lf 9739988966106397196292) (lf 11879637157) (lf 14027440332) (lf 1153061708313116862)) (node (lf 46731190542357) (lf 35737416605713) (lf 14967070875) (lf 10201653272)) (node (lf 119307817394327) (lf 12953542813) (lf 128108474179749) (lf 13087637548)) (node (lf 87045020344130017658339344) (lf 680003) (lf 7449927727) (lf 15436636262))) (node (node (lf 918828892453732493) (lf 32438613270563) (lf 51132995624981) (lf 3195149)) (node (lf 86321931657349) (lf 3959873587) (lf 121510666338460) (lf 14227767303)) (node (lf 102814874558611) (lf 69823350956091) (lf 1071984270166999206) (lf 116560312827956)) (node (lf 2886000675) (lf 125908377182341) (lf 1007715) (lf 17047347326)))) (node (node (node (lf 2483101701) (lf 99517413499043) (lf 1695949) (lf 2056315)) (node (lf 3288604689) (lf 15906250925) (lf 47834259308566) (lf 3309861)) (node (lf 84023517438318590189256710) (lf 12148056213) (lf 770080) (lf 10201194520)) (node (lf 6375596059) (lf 106115691372703) (lf 16040943843) (lf 13087752250))) (node (node (lf 7231862348606289805445) (lf 56628540137507) (lf 13758931085) (lf 69827176546398)) (node (lf 10403111059) (lf 12819243183) (lf 119311374647448) (lf 3342675)) (node (lf 13745439023113) (lf 100617260679318) (lf 8634112179769926238370) (lf 13892812828)) (node (lf 35736342749209) (lf 4362584096) (lf 7315693613) (lf 126456722931776))) (node (node (lf 10268844169) (lf 15637815463) (lf 5704933395) (lf 17249059008)) (node (lf 29139004465157) (lf 11215908654132681342992) (lf 761947) (lf 11543830572)) (node (lf 720660063086346376) (lf 12953493677) (lf 1062975421309026468) (lf 117659287601196)) (node (lf 88521223381137) (lf 1728707) (lf 110621361574202983892762670) (lf 17047249022))) (node (node (lf 385055) (lf 10994736881380318601250) (lf 46734747664404) (lf 3260687)) (node (lf 117108257235077) (lf 12282405043) (lf 6376087639) (lf 15301640199)) (node (lf 1286173) (lf 69823350956079) (lf 1908841) (lf 16644472884)) (node (lf 12013854883) (lf 1630279) (lf 811059) (lf 16644735060))))))
set_option maxRecDepth 524288 in
private def p2486943 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b4c33b46798da219e2232c6bf08c9020634080808cf319e4040466d8cfa0202002c66d000919ae335800492330f9448c41138086044a46bc00d11ad245e1ec891691870c1c19e489f860e227a454c2f71151090e0228242848b0114122446587ae11922efc44d0bbd1426225850887e30f4c1f840578082015a201c047080504860218120823f010c08f483d875625f222bc45311850fee1ed83fa80c30124030444f889e115a09bc04b026d04e60258138826b012c09a42c3858620f22f3c4550bcd095602682548a2b114c28a447387be11ca1fcc3db07f10ff61ed83fc8bd311542f4453f87c214fa289c4530a2514462298510880b0f74202440787ba101a0d7c453035d22be2ea88ae9307093c13449818d1e19fe33f808092ff173c32c497d8c6619624bdc5330ab525e612682cc92ef046c3d346658cca00124bac05b04cd21f6054887c8d8f14dc101469382620cf2331c005042e198c36886988cdf05c41a54531800a14c433786b10d8d199e0b880050cce1a4a4b9c05d02c925c6099833c92df182432a490f921e0c524b6c609067525ae09684b0867324f404a8307067124f63d1893c8673012c02683388d2b017c0af41d78102075c33c86d10d2925a6114856092cf17543d5469b8da61a6a33fc6cd0cfd2596281893492c71ebc28187a692c3089c138495f824e12b2445c22911152576019855c92b71154228857a91270cf419d812911252566092815e92af092c19d410f8072043a4aac36f12a7173c32044d189a2133c255495186de04441a0494f873e0e7404a494d809a013c2bd487785d221da4a5c3b1076602524a4c05f0155251e29a855a928b17e423d494388b6127a4a0c03304cd24fe16785f489f714cc2ba44f789f6108c27b493d8dd6025249dc11109fa12b249cc22f0ab50a061408202926f118427f849a926b188432146b38d9e1aca499c0dd01c2075a498c1b90a4124be088849e8ceb1b3c33a492d8a761842495c585125310042074927895e12c423685148d7b0fa4407441d8d7a1072492c65f0c31248e06e814c92430bbc195487b867e0cf4163887a923f0ce412c8320923b0bfc190491b8642183c24845ff8bfe151a48cc58507d6245c2b7856b047e174441549178a5614b4415491589ca11f2089c117022620ca47ac3e911e9244e22d847c92230c5c487c60108f9242e2c7890a921b046c194490b8b66203a484c58f0ab9241e200856e8d5b091c42e42df85be1ab40404905838e148230ac58d0c2919ee33d808092070dc41df4901880214942b548ff8976205215dc2bb051523f621f855e91f704441b7833c91f3081419046bb8d76107247bc1c5077d23d6292854491e704b425748f187d223be2c3854c91b702fc46d48ed81c223b228cc4fd0a3123b627388eb87d2120a474c8691029239e25c861891cb044419e48e3839a0f0a470c131067d237e096833c82ab055413348dd848e0cea0fec2c303fa0a3a46dc1ab02f922ee299858b1175235e460822f11ad236617f833e91af09b42ad855d087a00cc1fd48d5825a0cfa469c2d9119d2196313886491a3162c13448cf86e20ef2466c043008a0caa465c1d30785232606e831a918f079417483d0872702041c9867f0d9a1aba462c58f045e09b2461c1a901520252342c00501ce198c3688684918308bc1fb855c917f04a404a48bd86fa0ef245dc21d0ab522e62d08610916f093c2bc48b581fe1242459c53b049215e2458c24f0aed135e120823f106507b616e85f483d307a404281ec835f06bc26b8514915f14942b648ad8c5a0d1a2fdc5fb0c8522ae16482c104dd22a61c38328914f17542f646b98d7210720bac175036d0ebe1788318875b0eb41d78094914b0864133439986160cf21cbc3970731228e281864291430eac19e489f84960e9c19c489d87460e9404a489b84de07ec138489989ca148244bc2ed05de0bc438a8717112b0e5419e489384960252448c4bb01f6058a447c22904e122362998558911714cc2ae488987660cf2443c24f04d92216076832086a318cc1a84883848e0c2419f48818742194a1ccc399012921fe125839d068121f615f887b834e025243cc2e3049609ba43bc2e3012921d6234848e90e71a34348c6d30d211aa636986a890e308943b047cb8f960062437c6f90fc60252436c46b018d1e7e3cf86eb003121ae2c7861c90d3163c30b454f8a9e1842433c4b50c3121961c3864290c71744430c081083a19ec36986b890bf10bc27c485d86760cfc0d8813690b7182c242855c90b3162430b45578c26155c24848578976186a42ac467095d214e27381cd0a35214617f833c909f14cc2c58576909b0bfc127833b0af215ec29c82cb0bd1212e23486109093119c255484781de11ac247484588b6210e278847c8d6f0bdc19546838d6e19c604086710d052106276851a907f083c189483d83fa095241dc2f1062920e60e983be906f12ec30c4835845a0c82238c4710c2101960c3818500ca05b40b58833800a020433286d30cf519a600286678cd2199a418c2f1062520be1778314905b021404383b49057001420e86670d9e1aea414c0c90641209e1778312904b0014338866e8d5b19e436886ac90470c2419e48218f521e9440fc3e908f510b62168018903b046c24f481b8482175c2b6481989d6148240bc2d90779) (q (ReplayFast.packedGroup 6 0x16343d5857f0dd6163c20387a9146e1e9442484fd0a3d28de2d988f488171eac4808a3687970f2c25d87a509721e9c37584050c26102a525ca4b0f5522de2c285d70be5102e22d84e51466245423d8521019206e445b80510816057c52ec111128522de52d87ab0a6622da52dc58508021052494c4e512c6145a1e5c61b12520f2c2c686eb0cbe101c51ac12d11e612c4307864f06790f2e09687a30dd6196c52b8a5b0ae60cfc1a0830b06120f2c4a7879f00b20592494c61b146a1e9c49485f90c3615fc2008a5d0f4a103c1f48a3694bb100430d857f14ce136c276873501f612541f1892a9253186c2bf8a5d08021e6c4948a790f4a29dc207852107c6073453a849094f3139422d8a66925310042bf845914ce139449487a494cf127c20a852102220144533492989b613b439a80fb092a0f8c2bf892894ef136c276848f14eb03ec39a48af8b0222ba539c5b3146d24062ea890094e3163c30d4a6f89fa2122536c2050a8d29ae29985790aba093c102822d0f06209c3b54a698a0614141c94a678372059252ec65b14ba1ebc2ea812d14021e9a531c20507c6246c06480f50202042408387170f3e1cd40f781c50f3a1e845314a6586fa0efa531c02907860b7416a811302911a661e182dd05aa085434c8a190cf12986080891a94bb29740dc81e10e6a297e276852094bb158c52d87a7080215fc52e84bb0f4a139420a805102be0324489496f92de0cf252ec40102ca014420a4a5b89721e8c37586190cb6101c52b4a59895e12ac0d980bb0269295e25884af124e183c0da897094ab268c51d855894a7163430d4a518b0e14cc3d44a4f85ba0f0a526c45b0935292e11489a29493119c2464a478baa2674322862913312916281899908060f9c2074a438bfa15aa520c5390c2118ae315863e947f046c4868601093928f61ff84a0947700f41fd4a398b1a185a51bc58f0f5128d62c687aa9467116c23a8820946303d4084879e945f10043d34a2d89ce28ae0e6852094530c0c3564a2784d209b40538060944b071c0a44a1d8642246c18283031439288e2998578943f12d450f4a218c1e123a50fc9630a3528761fb83da9437189c3c14a1986f6285e0e183be9247074c4914a1585b20f02509c4b51091284616382c90ca5283e1098316941b0bbc1be832894170bfc19d4895860e22520cec185030e067403586770cf522fe247803b07f9094e4a7833b067a094c45f4a0988c2118c4154a0786120c2c1ed42fb85f20bec3324a0586c21cd2501c5e30ca52806281863e93ff120c26e83e510c127f62a285fd08f5138622e84e108f527ee39883630e9927e6272848293ef0c1418186f093eb074444c49f3838e22624f8c387134927be32d8616870b0e141c1866c834704fc1954195832a068c28d419386ea064c1df49d1820603c436d419383260d2208bc2f7022e27424f6c5fd0add27ae35d85290cd119be300845f0cdd27a6354867a93cf0e1c32049e58d2205c24f1c1c1022e052a4f0c5d30c81277e1d0833c93bb0d841af872e8dbf0c1436f49db87ae0f4c23d49d9919a1b924ebc46d0c2127560e7866c93a714dc2af49d1870a0ca24e7c38f071a19ea4e6c1cb0a41272e0e683be9393010c020814a938f0f7c1f08610938b112c28f49c3837e0dd41df49c1889a112c31f49bf87ae0f6430149b38c5a141c4d949bd8c5a0e242ec864080c7061c241806307c600fa4ddc5cf0aed26e61bb89a0936f0bfc1e3833a936b175431f45ab8b56149c2a344dd88ba137423e49b38716190a4cac7b7132926160068984934f269c25749b186fe0e0433649af8c5a0ddc45149ad8b36179a4d5c33b067e06c44d4c0bb026d269e09985150955269631688a2934714cc2c4855a934318b44ce499f8aea15e416485e889c71374271841c933b1754320499b8a4a15ba4c3c00d130d1a0e006868293331404283886083f309dc29681f8931700344c5499788be11f24cac017002a00343694993820603c437849918b6a23c24c7c597131b0014355827c9317005400b86b0931302d4439c17110e6047a4c3c017002a1e7a4c2c017002a1b0a341c017002a1bc2201c4490d06100a4bec5890a661f7e2ae855b087a0fea3edc5e10ae91f5e303848e8fa70b542d688608f9f0c1c10c8247067e0cec09483a7012a017c17382668f9714d43084351860e0eac1a847c7861e0c3421547b385e60bd4334478980b602aa3b8c60709211d5e30784928e770bbc194471d85de0c9a37cc60f061a0f6c24940198dae0062378c7090ead1b7e373873a8da71bbc36946d18dc61b4236dc6f90f951b3e37e86ce8d9b1c1436646c38db61b0a35fc7010d7d1ae638686b88d631b7c35844318dea10c21eec04f07b90b0e02682c2880b1144202440788a2101a353c6f50d4d100e22483d5080510c63788430802f005c218400d801a10c200ac0150861006638e80188eaf1f6c00c473b8f120062369c7b300311b463b880188d9f1f3c00c46cd8fae0062361c73b00311afe3e980188d731f7c00c46b18eae0062353c7c7003110ae215801887bb0f7400c43df87be0062210c42100310f6e1ed801887c30f8400c46a58d621a9a350c6b10d4102063618080800b1b0c002466b8d9a19aa34ec6cf0d491a26367869c8d0f1b3c34446818da61ae2332c6d30cc919f636986868cef) (ReplayFast.packedGroup 6 0x15a61c8813b03ce1bac49487a5152e185a09ec3910276079c375813d0ad224a43d284e514f628da2b4c13d14e60e36310863b0722079c3c187a712c6046c24e84a1140218041ff85cf065608ec2b4857b0f5504f61c881e70f06278c0f3878307221ba43ce87a112ee14840e881c70e6a0d841b1876b0ea20bbc18a831301b204f4103873b071a102a4bbc79f072204ec0f387830dd61ba43ce87a109ca137c27487a514a224a44bb814a94a3074454685f092cf1bac0f38391027624a43d38621151e28043d585cf12ce10142ba8a510be928de431876a8f3f28dc1c8879f0ed62576272886290431d442df87a88f3f28dc1678a9b01922a5c41087a9045a09c4190860d12ba1e7a54bc58f152d2a6e1c88a9b0f36074c0a64a9b8722053454cc391038e281254bc8210f512a4e1c880d7140928de3d286eb03ce0e4409d8a370f3624a43d38a93152b196c51c8a5b0f552a4e16783910f4e1bac20281e70f06046c09d896315221eac2c6849d0c020cac11d826904de15e453380310a7217a40438060925312d4433861b0cb616342038928946f0e440e98a930f4e12d451b4a938722074c0f387830236052a3e9c2dd0b6e1f4a51bca370c352a4620084a094ef046c200849f0c020caa3cfc303060a1e7a535c601093d24a623384b51426215452c81b3091e133c28a4919819e036c33245eb819619a21c8c71703ce1e0c37586e90f4224a42f5876b0722196c3cd8a1912321e9425d8a710c361ea42bf858d14e61eac20385f514d61e9c53b88551426044427e873b14eb0eec28e4a6b85aa0b7433686750a4a10042a283ed00ae105248cc5eb0ed61bac27288210f52163c53884b90f4e101422d89190f5629ac531c3e308f5246622d81e70f061394374879d0f42100448a847b01a624dc48c48218b0e16cc1f48821145f17f42a245eb925217ac3cd865b072117ae1c885eb145e298c53a83bb1521298e0f387830afe184c2c6858f0f561ea429288f50a8a151c53187a494eb215c53a4a918dd617d420185f10afe16143d485cf0c361eac25c8533080a15d2517c3bd077e0b640e6875106ca1cd2494c9290c3622c43d74929897212ec49449678b1a259a1c8c61910d20e422f5c5a90b661ea4116858f0bd615844d1861b07c61eac25c8a2f081d2a160f080fb02c10e4625c84bb0f4e0e443d2492992521e9253bc4e50f4a119c53b4a818b12186a534c65b106d28ce0d981389463196c30c4a1f8a0a13fc430439189ca28ca0f3c39114721eac30b88690f5216cc2bf81e711ea1e920f3c39110d21ea40f3876b0c2e0bfc41b88670e2e1e9c54087af143e247412d822506761d441b78a3107421e6a518c1d31429287e3758a3101ea28a24b7c5cf1401220618d831301b21eca205c67b0cda19943d980cd0629079e0f3879b08161e941c886e90f3a1e844338617106e1e9c2bf871703a6232c16e858f14721ea43d585b315090f2e2d985f483cf102c3d283910c3220dc38b81e707961d441b1873509da071c50f83a105ca0f421e5c1e70722185c2bf83cb0f5e0e841e882cf0ae316e42fa41e787961ebc1d081e68797102c3d2839110ce1e9c1e58616878b220432b86310a25079e1c8890f03ce102c3d2886706221e8c375836d03c6062c04a83c50c1218c419d85130592195a1e2c867106e185c44086551422144c2b8834083cf06e420587a50722186443388370c2e0f141b1873509da287c48781e7010e29a444086550a2610bc267857112de0d022b8c469085e04dc009830b01760cec42584930ae2154429f4a698c1218bc318833b0a26195c4b7c5710bcd243e0d281a912dd102e1c8840b10d21ea2205c40b07d2243c25c871701ba27e2487c7a708b620862a0847509ca2082431c0dd121d102e1c88618879715fc2c6840a87230e44431879a87230f2c38b81d307220c8c37487a107860b7428f83bf14d20f0a431c39110c6093c3d58497151f196c3d789630c4226d2534c2d514d12a362ec85d310c12a2e22d891492a30efc4a8814a950f00bc01c826c950700cc01e826c90c70e4424b88630f36196c3d789631505218e5438391092e0f2c38b86eb0772197c20288630f56299c2bc864d0c1a0cea431c1d30dd21e743d085850a3e2a2c306830b06121e7c46b87a90b6607b44314a8b86762a261b783be950f0e441e587170dd21e743d0857f0b1a163c3d587a90b662a043d7865b0f36074c0f68a858a3e218e28284ff0a4213a42fa85ed05aa218a541c621126a28041b785cf0baa0cec3d5860d0b1a15da540c57f0b1a24043d54a7f8b0a229a53ec1c7108129ee2dc835f0ea129e62c0854694cf16342bd4a4b8c9a0b2c1db439194960e443d24a4b8f4e299c3cd865b0f5e12d430d88b18afe163c2c687a90f561abe2d988a68bd716e43a885a90b0a292a1c8c7a714ce1e6c272865b0f5e0f2c38b86e90f3a1e844fa83910a42145c20181c10a021ea42c785eb0b5216dc2d685b910c21d442ec82290be6268c2c287aa8bd7100c3d485f50be216142e787ab0a6622c2201c5b30b0e17d21c8c3cb0e2e1e9c533879b09ca196c3d7862113ea0c8c374879d0f42148428b81c10a0229e433f86af072219044ce85d30bd6100c43083e5081d29e62ec82ad0c81299e53383cb0e2e074c30d84b514eb22643d24a6787961c5c30981d3146f))) (q (ReplayFast.packedGroup 6 0x1f6e29c87da93171d6c4c549878f46261a341c7f30d05101e0278406960f0ef41e1837303aa19b22a4c5250b060fa42a44b0580ba2314581c271057a0952580c0fd04560c8257fc1a502712bf62c2840e95f717dc3bc4af98bee200a57bc7ff08ce201a57ac09f0be1290e521849e95e70c2c3784af1849e29124bac2e912e92bbe08286f095db0e54183833a95d7089c4ba4ae9820a03cc3684a458b16288a2e9c5870b66145c28385ed0a42174c2ec81d114892b9e31084e909be2a3431f4ae58c1e0cd42594ae190f2092c1718ae1006209a2571c28f05492176555885c94ab14cc2ba899f084a166c52a4ae1810e018443c4adf929e25c404a43a7860e092c1d3833a95bb1234247803b01760f8256dc60f095517de2c285d50bed2b6614f859b0b952b5e005802f150e00ec138855d057a14cc12a4ad58a7609242bb499b8b06266a356c0130d592b4e1f1855c95a306b41db4acf88de04c42594acd8456247401782708f5b1eb430d4acb83aa1482483c5830a4a241a564c3e707da20aa563c33f03620cea562c1b509652b0e1f489fc958318cc1d58652952b2a5448e44f188b613c406b847c957f16d455ec20f12992aee185813695731d0c1b1875e956f194c32881b50a250e4620085f50ad60e4420a85210a2e174404d8a1e956b11ac559860f06412ace10d822b07bd2ac62768a2a952b08144bb453591820fdc54a853509ea13cc0064aaf89220f8c2a24aad8922123c21d83fc9557012c026833e81e30c1407883209553071c52f4aa78b0a17d2552c2d908052a8e13480a705d52a8612583b106752a7e2d988f58b0223d254ec05114b52a6e134803104dd2a6611487528d5b0c243564a9785ce016c4b048dd8612237254ac8c1020a2a4e305849293db27b424f4a8f849e0cfa53dc2070cd122c605f88b094f3093c2bb833b067e06c45254a73867608ec47e4a6d845e09c2528c621133928de10d822b0d7128be2ea85810b6617ba4f5c5cf0be1278e3dc82d90eb9275e3df82d90ec5273e3de82d90ec126de54586ce930b140c53e49778b6625324b3c9cf0cf6141c321494d8a4a29e2491c5030a2d2386185894f11c107fe0ff83050da52386470809491fb14942c0856c91c304bc19e448187ae0f4c24042a983aa0eec1a381f3055220ca458c1ab026d0946128833e8f430c241ee40a784d2029c1364405849e16343d088b106760d04306804b080a15e2464c0e101aa1c8a458c58d1162093c16588210af222e60278404904328e412788209163093c2c68a67129a1012455c503111f0734420486386160cec165864d067e030c41088b90bd11e8612787a1109b0c2c47047a18b1a186c3d68a39049e1e84136826f1156093c4108579094e0cfc1a08309060e0f241ee8a4b044e021417548218c1a14e419d864d0bd11eb6127858d14ce15dc253860d067d1e9e299822f043a0f742bc47a18b1a186c25c84b50f42093c4ad805100921e9c253833f06821834184836f0aee0f742e788d70062016c134894f059e1eb438787370e82248c39847ad8f5a07341e047ad8f7a161c2f947a78092093c2c6895b14ce15e4302860d0a760cfc19d89c703620b2c02d80948f43163430d8a39049e256c17f833f06761e843d384a714ce193442647a7849e0bfc19f804b0b1a186c42e8159080a221c2bc822b043618144e347a18b1a093c17f833f0096256c51c8131136e0cec05d891d044a1e841d5836a8f431014426473f8e7e26123cec5f90c7d17de20085030ad617dc31f47518c62275a222c44511f911fe517847e8dd7149c4f546e985d20b8c4a780950d3304a41a04569825a12dc42a456789fe145a0e4c1c9149d10360948164834b059c0d2816287230abc155856c871b093c19d40d18416084c3d9866501a20c5217cc20b0cd1061e0f1818683cf0c2c19d418783b6025209ec01d0f59027604e85f480d700841f8401d803a22c409e805100d6061c3cd85b90b661d443d482e5111d061e00e81e70f060df40358187059e22f20c3c1e70f0604f4028827104de08ec38e876b045a0894410406b83ce1e0c00e813d00a20e4403582cf04de08ec0c3879b06fa29940a0832c830f04f4028806b059e09c410283910276079c37582f91252061c3d242f9871a00720c3c3911192226454c876a80d701ac00e813d0722079c3c188bd0f36259c3d284e510c61dac54989f9081a17d2035c01d1162185a00ec7af003a1e6c32d806b0c2e15fc53985f480d71ebc00e879b0cb601ac3d7879b0cb6185c2c787a914721eac29281e70f0629cc2bf82cf027a01441c88a77047629b4133406b8ad21e9a00ec977059e04f4028839103ce1e0c37487a103a6007417782f90ed60b643a8822504e215fc2c78a730f5217fc0298698803b1e8437481e70f0625dc09e809d0722074c00e856706f20dec33d8677062a1dac16c875106ca1cd4276818700a62064035456790720e4200ec13d0722074c4bb809d03ce1e0c37487a114320efc1bc86710cf619b434e801d0a4104fe103840a803b19f41c8813d027e007406481e70f061ba43ce87a109b6139427684df09d21e9420e86230f3e1e9c195856708c603a4332881d83e20c4a2b3c603103a159c29782448f3f119c25a848e827b04f43cd879f12ef232c1c84963896a186a09ec13d0f5e196c2b48a950f4d) (q (ReplayFast.packedGroup 6 0x1faa078c0bb0fd616cc04887b706a61e8c078857f0b1a1fbc0ae88a70fed057604887b706be1d6c05d87eb0cb602e45a4836f0f1a02de17b85250c4e16cc379844712ee0824301832906920d1c2a280b7099609e456440f181221edc1a987a308a211544f787f701e2183417f85750f1a1fbc1c38a5081e302443db86170c36022419083cd04e200bc0ae40bb81221edc2c78b4313de1fbc3fb86210d3621a44ce80910f6e0d4c3d1863b0dea0dbc1c3878d10a2237417f80bb079a2b3431c40b988a6115432d8656812727fc3fb409181221d6c16c80f109f61e32048c1ed0fe603c43c683b908a2024c048845308aa0d643d183b501721fbc533858d047615d4302865916261fda05cc0f10f1a07b41ac87a306e2189c17b82550fd616cc1a3834905220c443e286f30a4a16044bb85450c0600a40f980b9000b001434f821484ab02243f9858f01e207b4213822d15ae186c12a826d02bb057403042558b1e186c1168ad71686024c20f82550402157424583fa89f722f427d442783da109c3f587f30d3708b42c783210c1a0c0c1828b4511ae1a9a213c4270f460244078809307720ed43c6845108a611543f9869b0cb21fdc4dc87ef14ce08ec589469b83da1fcc22884550c0a1824190820512ee1fbc2c685748cdf0c0441a442783da03c43c683590eb60b6421384fb96221fda213c2d9167203c6078857f166e16143f740f181e22d643f740f183da10a4213841f01e2261c1ac875b0b720b6422a8453107a1fdc258c5d50bdd03c61dc81ed068a12c43f584fb0e420bfc1168321084e10a420f866f048e03c439f869b0d4e04244f987e28d3703240f6845108a603d456787e3108a1f9a078c0f1166919be1dc84fb05fe08b4190809308520cfc05d866f06ca040c14586c70d4d19be17f822d06420ee41b5866f16b62a1a337c2ff045a0224353853704060a64030826689f70bfc116832101fa03e4076836b0d4e091c29b8203067e0a640a88266896316cc0f684b116b21fbc2c085250a8a1fcc27d83e90fc513ee22884531426040407a810914521a9a258c5b303da13ec25887ee89f72a540f644b185fe114422a824f12b615f42bf852311f2151a0f6c1ed0fde12c45ac878c89631dd425887a30c4e13ec3f582f10f8a1bcc2238371119e20bc413819306920b7416a8025041602c441944fb83da1fbc22884550b1613ea0f6c429083e07b43f587f30b1e1dd425887a305e20c4c1028a730ab6172c148883b004a189c0c986f3088e1a6c1de83c311962c1c1b981cd03aa1a1c344867b042e1a4400081f503e6039c33786028d3710a420f81ed0fd61fcc2c7877509621e8c1788313040a29cc2ad85cb052220ec012862703261bcc22382dd05aa19ec348869b042e00040fa81f30c060d2c2658ab102e129ce3ba84b10f460bc4189883b004a189c0c98a730f8a1bcc223845308aa148c30286030cb202cc1b783bf05520ef22b3c401093507b63f9877509621e8c31385b305e2064c4bb820b042616043e286f3088e07b42b3872111960b5420545678b021dd425887a30c4e16cc0f685250a8a0f8c41d80c905e2064c3e286f308a2111c22988f507ce1f8c2fa85ed142612ec16a85d10fce125443084db0acd29ce25887a313721fda258cb3b0fee12c41b7837d0f1a0c1c3fb8b590fde17545ae8a730fd52d761dc865f10d21fca5adc58f0fe512c659d87f70c4212c44ce87ef16b229943c64b5996ae1fca258c775167612c25abc24f0b1a256a258c4b10f1a1fdc310845108aa26743f7824f14ce1fca258c7f703a61c8439d871d022208ec3f9845108a6115453387ef0bee1f9c25c84b096771154229883d0f1a2c4416c8b3b0eb52d560f8883296771154229883d0f1a2cec20f842708520efc0e6835d0e7d2c4659d83bc93ff10a4213841f130e114c22a89ff073619622abcb11063508de08084bb10ae28742ab8223046e2d4e23583de968716245a14b518222128259dc453083e115459d4b4f824a0cfa5a6c37113952c4e17b8b12969712dc4244b4988a611541d08656968f040450e4b4588a2024c22a860d05fe0c0c2ba82549687114422a84fa96830144472814a967f0bbc1be8326967b0dbc4b24b3b86de0dc44ff8658967322f43c64b37849e256a59ac1030d4d2cce0e98a6496632c6c3dd4b2f95f62afc596c5f70ebd2be657c880a9657197c4344b29843a163c5514b2792c622e2592c65f14712c8e16085e89643276c0698664963f0374395428184920a0258ec5b310192c662e18b1896371f0c2fb87be9633171400b4b178b66153258ac4b911712c4e1c3832690bf109442f4b1181be1eca587c3f70ead2c3620384b28dbf0c0c36f4ac38b7e2b0a4afc46f12bd048633f868f02412c2e407837d0f2518e64e3842d085618e2140c30d0a760864140413588ce212452c81b3155a002409a49bb847626ea1c8c585072119be22e866e9613015420a4a29802228a23e7c0110f9d1eb62c687ac93ff18cc3178631130d173627289228b93172421285cc890312044ff466f8bf219ba564c3d315912a362268a8c943f112c50f49998896266256ec60b15b9238600788e09453004c5144a0987ae282243dcaab10f51e9e2c587a68d5b0044356490f8766243a0fcc2fd03f11be618786f895d70b9c57549fb93ba27ea4e8c10713a1) (ReplayFast.packedGroup 6 0x2e3c361434f897612e4597803f04e2163c1fc8423084a11cc29f834f0c212cbe25d84b9045e089c5978b9197221fea5c5c4b9174e1de43a188ed1005227e0d784b904a2227c00e837717162ee64d28804971706bc44f801d110612e45c5805d135e1b3a5c5c1af1106227c5d984b902be2e2c0ec88e1076e0cc415f8267177217dc3674bb9844e0da25dacb2f1005230e1258266913f2ecc183889f11860ea45558094972f2ecc5dc47f38cca1a8c12141af8f821fcc17f8b97035d2e5610d822b0db506be3f98251080e06bc5da8806835f0bfc4418b93035e2e52562c23b120d1fce56287c08937126c2fc85fd0c861fcc2b74bb180ba03dc5d84bb983b20252562cac517712ed628189af126a2ed409e4bb98ffe12dc5d38251176f17dc4084bb586de230a5d9c05f03be057a5d8c15f16b307645ac41af861606ba470c7f711c20d025d7c30706620edc15f826e975b214c3a44ac584a22b1423a84bd025a101c3bf874909ce038442984fd0966116423e4ac588ea12f40968ac501d603dc43d833f1757091c3784ac588ea12f40968407158a183c18384b309fa2ea609e862d06ee190a562c12d15560cf419f8b8b035e091c163815f00ba017c1ef8ac5012929362008a4c974f201c25d87f887ab0f541eb87cd0a06126a5d2c50509412e8e0218047094102ee27380ba974303dc36849e98c060d241a5852706e627a413e48a38a06093c451863f06de173c19d860d13fd2e7e1c08a16949b140c5264b9d8086011c4a186fa8aaf155c1894b8781f62e1a5cdc51509652e660e1851a84a3094417f824f104223645cbc12502a62e565c08320972703b407e86f084a3093c4108251096e201c45c8a45101a205428187c10e0e1f643f8840305ba248c573838112c90946410877f04a21d2441087ff049e12f4096833f124e23b4406425190421ffc384824f172604b45b4833f04a221ec493805d101a057c39f8267040a089c4c887649727208425e4b238af215ec29c8b229043093c58a858d10412e464018745171f140c4294a558b1229525c6c0e305512e2e0ab8b82971303ac07b86ce970f03ac07b86da84a303ac07b887b04a21bc25c2c3f5007d2e0e0ef86ae835f11bc09880c7035e2b3a5c0c21b04561bc25bfc32104562ab25bec0f50212271a5bdc20b0cc92de62e785ec924f18341278acd124d2a1e1278a87148a1e8419f48b587ee22d25bbc24f0dd12dd612786e904dd2dce02e8aac96e301740b34b6f8c62142c32c4b6d8b9e0b3c2f84b6b80a203240af4b69849e0d025b3c05f02c92d960f281dd01292d8e0198aac96c304b444a4b5f845e087437845c58b8a170c3414b5d82c2059c095805f01292d6e17c866c8d3f0de434f4b5983be02525abc00d002a005c35f4b4989e610c2511c58914452d1e0ef815f168b03dc07586f0968717944ff48a595d60b9c45286f094af125c27287ff15ee12dc52b4b3b8c6210c24bfc97f0be12ce604a872112e12cde55587210de52cd65228b1515012c6625c8a350c312c463e5843095e70dbc2e784fd0cad2bbe07b805980b2059a154c1c305512b7e0ef816695af144c32c4a8780ba093c1a0833f12b62a1c39f815e959b162c46b4a9980ba25cc0b1873f0072099a539c58d080d20862bc857b0c1a0cec165882094af136c276848f01f61d22528c87b0d261bc2527c24f06760c2c22949ff917215f24dcc0f315dd261e2f085390af9256e306824f0af22a6c3d0494f94b212424a5c62f0f9524b62c5853311821844493c24f0f422912470c24b0129234631884310ab91e8618587a0919f0f6c2ae443187ee0fcc2188015002e0f6a450c015002e0034366489d87e617142b04893860e228243ec633060e184243dc30915e521de34184f507e6124a419c04b009e12ba3fbc04b009a0d023f5c3e30fd51fce11d836f06811fbe16c88ca8fd7136c24a413588ce04d425747e7828610423f1c5a90b722a644d144c38a42130c28447cf8b4a080a044c08910ed1f160448b188dd3022437447b7811223823d1c08915bd14d604485348f1b022452b41878112061a129c08904a50036044800c802b022400a477581121f3a00bc089002d1d6e044894e8e7f022443e47218112252a1d6c08907591bd6044889c8de70224449433981120ce2357c08910f51a9e0448926872f02241cb40958112025234fc2d507791a6e319830d125913ee3d388d088a7162c2294455891a00ec24744538a661e9c46b8a2688a329c44054447900a1e7c3fe442986ee0efa213c307067d107e2c68856876b14fc30842558416102a0f6c1d5149d057606a882e8177116c070847c8173033406c8824811302243f9409388b6207a048c4b7168d022604887b708a2115405d877501121fbc5a18b5714ce16343f5878d04760bbc4f787f7162620fc3d183550eb5022604887b701121fac2c789ef0fee18844da80930e42140c3f380b7897229c2049c0910f6e02243f5858f13de1fdc31080bb0eea26d422884530a061f9c509895d0fc5022604887b701761dd407887f70cb62d243c680b906de024c31382f10852107c2a085c70b0216cc0448977016e08143ad82e5064e0d1c47a823b04e61f8c13382a514d200b403040f18b021aba05dc0bb0fd616cc228845501e208140ae87ef0b1a15d429185870a8d057610280bb12ee)))) (q (q (ReplayFast.packedGroup 6 0x8f203dc07b102a228c03d8815032a1e0440084e50f8606b43cc82fb1012116c48a847b0192009c45987670d160dac1808321045a1af2345c7810fba1c2c09d817f06b61ebc1b8862705ee0d1c1a4827701621a2a459c36514561d2a0cac07b10021f0c0d6879911660bbc2728195047a1fd43ee870b1432209c417820b0cd619a41bc8acb0cd922f64988166916701ec40a8b2b101d19ae012873b015e19aa442c58d116519ae1de83bf0e3a027c1558b548bf3183419041eb801607aa0ddc1bb01a115ce182888483d7163c582407b80f607ac3e088bf0f76107c58d44e3904a11920f5c07b035a19ac0f588a3117907ae08084b708ce124424784e30876062c27c84cf12be17e4180830315b612b41b583dd025607ac2038aeb0ae62a5a335c07b114619aa45fc65f10cd19ae0d6866b117b1e5c1be887392ca201a335c77f00f6119c0d6866b0f2e0df4177893a8cd712dc23a879706fa25945d3464582022d4c559846b0aad17e65a98ab28aaf0c841168b7e89c704040b38161009201745a981271775047e45f8a4881a319ec33680d10aad01ee03d87b9035a1e3c1be811f12ca1fe208fc07b05f61ffa03dc11f00f6173417d87ba80f7047c09d85f900f6138a03fc37d139601fa03dc11f0bf204ec43985f905de06b409d84970c42139411e8bbd167e28344ec89c1062a2864565807a8bf306b42e6879105f712e4492411f835a1f0408f879706fa272c2e682fa89c70df44e585cd00fd047e09d85cd0f2e0df408f866b13960d742fc42fb827601fe27284e313b60df431086410c8a2e4445e8acb055e01fc33d860105f62454013847a90e7139417785cd119a08f43f287cd141a2cfc5658a19105e01ee071807a823f173408f45f98bf204f2421c8430e851a3e02e81628d1b161c2a2466b93961d2208fc11f0ec901fe193807f065117e631682ef06fa28341a489b30c8602d4264887289c7141c5cc411f85de08f438387f106fa28341de8a1905ae0b444c0811e847b034c18a407b80f6047c11e8980832b038c50740e593ee0c8203fc64500fe11f42fc8bb50c821a3c15a867e80ff1914057811f0d1a1a3c33e867f01ca0ad4013894480f7209433586650d1e047c03f807b032a259c31484e28c8b113422586449323083c4c84bbf8f66081c1894bbd8c4226fa5ddc30307b524ee194893b12692ee62c38bb787d2103a5dac45b08be047a4cbc0d3132d11c61878470975f10ec1fd4b9781c220ba4a2c9450c812e460218045065900de01b83fc8d1719ac34580e4971f027c28f4261955a00f424841ad835a249440a81ad124a0982598c2ff16a62cc45594b5380ba01240808321043608b45a98aac956704040b183211602012c10d8ab307b612425c5c1eb02c92cc6076812502c52a463a188ed0ff1228e32f883684c309843e0427d8a0626d2130c1ad0e121884130827d1146201a130c81104c2201c2818a91111e1d22548cb310222140c5484b83935e04f2598c5cd0ffe1c2407d816302c22ecc02e86af0c1e281c2484887849e162c3d3888684fb093c096827d109a2da44418a9907b924e649c83fb0ab12cbe07f86f096532edc403449b96a2126a421c5f70e8d1e362fb87f884fb04b43c641a183421272130c12d080e1e32128c1ef04f902960b18161014a1aba0d7c60f0f4223ca0d6c251035a204c0d78809165209843c08b2f01da03f40a98842965f09843c084bb10022474102822d0a92203a130c4bb100202ec3a5826102a603dc075884391061ae2130c4010976200452e8260869f03844214261910612ec3868bb3069e017435c830b067e08ec125825904c202540b980c70c161f7c39fc907101d0d3e5d9888309762004386815f069e2e0c5cb81d90afe163c185824b11c2203c35c873f0a4a0fa41338545044e16d43b34b29835a2052526c463015e127a2b7c1f10add214e10c826705c20b9c04a41af897220520d6c1af04a206b442984bb0bee17343fe48538972201442980ed01fa054c44186ce90a712e45d3891d040a08b41fcc549100506b60d784b904a206b40a9888307f21efc239c5f70f750fe625d84b907f21ff4402850310a61d1c07b80eb0d990fe62fb84b9174e2e241d4ca2d0e850afe2738520835b06bc25d84b904a206b43fe85cd100906b60d681af0bee05640948125009612e45d383a9057e237436783f9066a09b4113847287f31bcc54b847307f209c2239c22f17690fe616785850baa17ca15fc04b066e09bc15f809505ce2ed459488c50d9d0ea62c78a9f100506b60d784b904a206b4598434f82be2ecc5c181d9175e23820d6c1af097612e4128834f075211cc2fb84b909760ea4526830b067a003c0d6815f0e7e2cba0d6c4b906160cf419f824b001e002425d805100be09641308095035a031c30587df07f129363bc8a4d0eed2cbe25d84b9165e09c42c78b910bee12e45d388ed0e852cbe25c82050bee2e9c3a1889f81c2139c48843a986160cf41b7833f0496003c00484bb09722ecc5cb809502be0ea40b9805104b2098400e80c70c161f7c5dc801d097226bc1fccba71006160c1f48416869f06bc44184bb0972094444f83f900ba0d3c239c7fd100a2e3c3a3434f913e06bc1a7801d165626bc5c5434f82be227c0d78883097612e4128830715560cf4357873f01420d3c1fcc6cf0db6) (q (ReplayFast.packedGroup 6 0x119c24783d514b21a6c2034a6586b628fe09e89d586e220e24e1c827040e209c106840a85f3084c17c434384960ec41a1402b87d600aa4d8c05b044e00fa4a2c1f3068d23c610788f08f070bbc178878291570eac19d45a385fe2aaa164c2c906750b162d182c50bcd21ce1a888b111251bae0438aa1157623822fdc8690ef517e62e28764893708b421cc907101910a616c83c2870325dc406429780162a8450782e70f12113c21c842515c50a56115891c80d3198432a4023852e0a54011806886ff1bac3a7427785fa09dc456437d8bf21f7a1bbc0e3041a0c6a194cbbf0cd10b1e0078007003108f617f88de82270c9c1948241047e044a0e7c503147d06fe06a831a829b18b40b585070bf60d2209fca81080d048618783dc808708f4021879706fa20e409040438242010c41c407f821203d43784043864601fc11e87f10e0e1f64090836f06ee04f418381bf092e24ec3ff8af703a6073c3bf89450e9210a41bf8381027e074c465814d02960b5c021413f86fe0e040298055136204fc44041cf845a22ac4ed41bf847a01fc45c8af11651036e2cb829680ff08f409081d300fe29943cb407f847a20343f887070fb2048431d83b901b604f41bb81bf00fe1ffc0e789cb0efe1d2408382c6837f08f406d813d06ee21ca06dc12103a60efc1838121047a074c40687f10e0e1f6431d83b906de126c06d877f035a06fc2338765128a0d743a4494590822b7427e811109662acc20340db860e0cf44ed81110456036c3ff88ab82120c8224dc23d101a126c403442986ba1d920e7c3770852270c1de81cf16060b5410982548c7b083c56741bf86fe0e0410788ab078622040df40db8242275406d449b860e0dbc1c688110b061494200863d093508f64a2823c95bb03540a44a6b8b1e186c116891d0916042407a83e10ab9272631b84308a5714ac2b549c1823629aa1eacadd091d08f611e863b077222fc1ea4043819a010a455c2d7110219b21eac63b07aa200c455880312ca0dbc1bb813d060e0e3457c468b88d62ab21eac68b02420f5441c89c106fa0e041bf87870dca1e442818b030426082c58d43d58d1604845818213041620e409089c106ee04f41838b0507aa27224e0c621138127261bf838103a6140c4e48b1b91962e3c2054b0586de0e345824041808e010420a4b0b85ba100a582c0f110092c0e2d985870bff17fc18948ab96162592345c23d0c760ee4345877b117e200c28188ab0e8a0d6c5d44a6b94d6243256ec48d08aa03cc1ed468b8d1603c41dc81210c76197c51c8b330f291a2e11e868b0c760ee445f468b917203c456e8b03160a1de4281824f0d1624d2582c3b905fe28e4547838d080a093c0d88a6706b6292a581c77d100a1d1c1ad8b8295bb05fc20288ab1009269e25a8134823f12d42338a13134e108c267811e959f16fc2a3423d92761fec49d863b07722c9411e49af81de2cba090c17702411c5e01e83da8c7b18f42b54551891a1544308468b86de0ddc19d83070ed5016607f805882ef2b3c0bb423d81e21ff20bbc1770d1608f40bbc93b0e4612d439285031172223c3878b0516061ab43938add0b1e2bc429a87290032100418589af0e2e05dc5a8886c960b1c541be8964960718ec1dc8b03164a1ca2581c93b0e4612d439285030802160c24d4add81e6041400c4ad189762cc2567c63b077201ea11ec0f104792b3608480f5003116f62de85449567093c1a144ef905e1e5a067c5b3103e13bc06748219042294a54cc0e3164107ae11781ea9203161448048b38b1622ca543c00715312a0e2c58a8694f3001c5d848538022214a528c5331599031e18580c69117162c445469583ca1a524c1c04b15b910fe07c8982806f10fc01b46df85fe1b7a50ac05f04cd0bd617a8314941f012c099809492f7162c4bd46eb871a1d8a06dc35b0e91033e1f4858708fe151406780db0dd506ee1de83bf05ba0b540dd4a0d8d3a090a4eac1c501ae05220dfc1bf13a905ce0fb8244825f073c02a814a818f04bc0b980c693b7237452849d996062a0a4ddc05f02cd260e0758ba09303089410d822b0d61259e58989bb0c81251631d83b9165524964c9874882430ee431d89248087010c090493b89ca18ec1dc8475128a06b44b3807b00fe0ddc09e87ad06b620a6515870e8f5b074c44c407f89ca188431d83b908ea25140d6896700f620e436a871f0b9a1c9403f89350c822b2c1de8b9f0e2a13f42e782af05fe1eb42038729159e176c49d88290901259e4b3836f06fa0ddc3b4801d060e197c434833b0ef608ec12788af0ef9259e03d88390e25251603d81ad0efe25144b387ef0e55259e1bb876506b204f24a2c8390e550b1e17f83210456086c5c08a51026211bc42680c7058e2b4249dc21b04560062492c07b0e5506b603d81ad0e3225743dc48b38a66249c53c41ad916606b403d872310720df43c78377003a0c1c1b7865f10d20cec3fd8a39047622bc3fe426b8476014413548b3835a01ec492801d06ee22ca492c1ad124a0dbc1be895d0cbe01ec38a830710d228e4393833b0e5224c611d88ae924b06b403d88b390721c7c38d86d50c42173439286410c8626742e785070e521eb438a882f0cd6209a451c45d08be05c235ec58d13051a2e538872685f7073450a423d94a61ca20d6c7ff00f62574395419585ea) (ReplayFast.packedGroup 6 0x2a9439341e98ea61ef42dc88ee838b0bfc0c788db067a0cfc555872104ae0964055417196ca01ea0a2c36f077625fa074c37905a20ef2013c1c5004e04bc0f48255027a189c0e9883b01b2033407480d50e721b6439e87430eb20efa074c179027a051409d86ad1076033406c817f01d220e431381d3138a0bc44df88b906de0dcc1ba827b048605c402380450e06266c37f417183a6189c0b8427b8b1a09ae127838d0c1a15e2121c6fb0fca1f34402880312ee2c2c5ad40e98452163c29a8a27009a0e4c114858f113a14d453880e90816289c42d830b018e005412181fd04961844279809509260b9c03885530549095601381e9038a04bc0a2886712c629cc509864f11ba13f425a88550262119c09e817904aa074c28d84db09da1154361425590ce258c5398a130c9e237425a885508ce20cc53883d5107603241308491155a00dc019818b052e0cd4575826705c2283a0f4c145038a04bc0bc83b902760d1418383ab074e224c1c6825506ba22c40f481d306a20a1414c829b0bce20f40d983390a26108c2278b41015509561d588dd060e0e3444984b508ce29c443e89830a7e0d7442f412f804e09ac097813d0f0627543c386e50f16286c3c881d3062a0efc06a80d9019a1d62097c0270d4a18cc1a2826b028a07140bc863b03a604bc13d80d50e721b6439e87450e6609541df412f9172135c097873301aa14ba26bc58f0452102c44585330af210c4425804d07ee1f1a097c82f01aa036406687390db21cf43a187470236286453b812f09ad09ee41786e50f161ccc3c88841077e0f0c282827a8a5f074c4178a5f0e65104e2488b49091d102e2e189468727032441d4289905e1cca135c145027604d40e240e9845214d41f088ce804f05140e2817902761a6c13586ad11720a2409e852f0ef2074c544840b03a60efc1c98ae903a61dbc370837306ea009c3bd85b30b0e2c2c2f685cf0a42147c26d84e909fa287c32c86570ba218143eb86130aea1df2013cae902fe1b8c3b986e10f5a0ee409d822910d2163c4598a7110b614d43be86d1144e161420080ad018e092c04a809705ce19ec138867d00a203a401384128727074c1c9877b0b66161c2f685cf0292147c08884fd067a192630486588727163c29a86d106160e4c19e452f8a5e0d9408480f515521b0a144c35906ba0a24398426b896a119c4338963106629cc509885509fa1924327813111ba09ac368885188aa136c28b47f794e6284a34dc145038a05e434d813d0fee21441b281d312062aa439948518ed21de41b882f712191fde09d8135896a258c5388a7302691a6e0bc835906ba102e5548730838b071420587ad019204ec0bc852f0eee232406c80cd0f5a05e429787770e820d7441c81d30f5a04f434d87f90c4e1f2437b87e10eb30dcc1ba81708d3705143d6817903a60efc1b7837306ea1fdc46e85990db6089c34d87591672283c437860f0682143c1278b0c8eb3089c3e486f70fc2025c1738a970cf61af42c786650ffa1fec10589768d37074c170824b04ce01444a8459986161a4a297c2251239102e3d6878f038a05e451f87ad0f1e1eb409d840b11920d743a0440b8f5a1ddc1ac813d06ca0dc447b8740838b05e40e2840b03a620ec09e83931125102e0bc87ad038a20bc3c741c58f5a1ddc1ac813d13aa1e3c1b28741139607141b78851072704440a4437f8b661fea0a2c1450772198213dc2d505ba0e4a0b8c2f107860c4c16e867b08161a440fa81f30c060d2c2308170828b074c0bc837f077e074c0a2877f0f5a1ffc3ec87f10e0e09ec30386330c6218bc09e868305e20dcc1ba883b0192035406c80cd0e9213d4297427b86de195427e827b10821d2213dc36f0caa13f432985cf028a1dfc3ec87f10e0e0d7409e837306ea20ec06c80cd0a3613a426f81ed0cf6218413d86648a5f124c218880d161619ec5bd831284f7189c2d6852f04f616620a2c7ad0ffe0bfc112836506421d24064810901ea0714378824711062b1c088885300a205121bfc79702f20dfc3bf81d3077e1a6c1b8813d0d4b0d740bc469b82ba1d221bfc28906ca1d22135c2ff16fa155a0bcc179051209aa16bc4410b950a2627681d30a4109ae3f7872e84871814468417985ae09ac3d683b902761fbc0bc87610b661fbc09d83b90f5a09ac16b81790ec21d740e982890e9a090c4b1875f0d5a2a2434d830b0d62232c167895b06fe2a6a34dc38d06760dfe56287628487161c3ac87550dba0c8c2c687630a4a0dfc3af8401126e17b42a285d70ba20fb41f3841d0d761a943d983130416090c4cd437f8b1a1d8c2928a730b0e12d42338867142612bc557864f0262041446e86b085130c8c17f8107064208144bb83bf06de0dfa0bcc75d0b1e0cac29a89630d5a1ac4235830b1542252c079828902f213d4279898a82f311ac249843102f20d441b4432b8b1e0bfc1168aa1123a2a8c12389d085af1fbc3b2426b84d61fbc3a7426b83a60efc3f78a650e9a1d643aa86dd04d61d8412ac37b06f207b4417882701b20952135c371027a1fbc16b8a650e9a1eb43ae81d30276163c29a832b0ebe046c135432b8c6612d423388330d3613d4279898b0f960c3c186842c84d70bbc1e1882702960cac167820504d50b5e0e987070fe21f643b2879714ca1dfc46583bf06f60de416b89c28d37))) (q (ReplayFast.packedGroup 6 0xc4c107866a888f2044223886886fb06241be414983121ca434d81890e5205343be83570e8e03540e38148888f0624394814d0efa2044228865b10261cf44ae84470faa1c0c349c6211402140c491851f09d2137c0e881c1151919ae1b1876288a306243494409811e1baa0c4c189102210243fe873d097611443df848f00f6183c5588b370d9a2b7c3a34451902210243fe873d0976123c22c860f088e29a440981890a06127447d896483131cf440884090ffa12ec42b857f092a0f8c423879f0312014420b440988a21e5439e8409102213943f7881e88a305343be82ef0812204439e8b970e8e11442e6880503c212e40b0811111520d5c3d544519026196c1b18763029a1df441f885a881305343be87bf08121e540ca8b970e8e20bc0718827029a1df43f687d50e0607b450c869f0cd619b41b8832908a21eaa1ddc3bb0a4110263df840915621d1a204c40913ae05343be87bf032a1fb43ea870306ba1eac1788627107620c45c688988813139442988110e7a14840dc816702be12e4088880508b6250c23d840907c60fa42fa880b0b5216e414b876290a701ec366c05f0d9a0c2c59b470596ca055c43f46cd8e0a017402f86cd0e4223723f7c705025a1a54441887f16ca1edc0af805d0d991cf6408873d0ffa1fbc06484e50a2e13f42038a8b08fa201422c84b909551fbe0a6873d0ffa1df44ae87288e7b1cf43d580c9029a20ec3be473d90fa1e5439e876310a61ca406487ef0f7e22540888357144a1d1a43ec14d0efa03244174853819205343be8853105e1e52429c0ff01de1b34186824711562bb403d473d86ba053443e885302161b34064814d0efa20bc39e487d86ba1d1c06480ff0e52071c34d8149829a1df4417879502920e5418388e490a703bc39483550d350a86150803504711f1602e8a6c8a3b119c25b848e88a30d743b14181846e20da0a6c4510e0a20440c0814d020212ec42b8837046e29cc55a87c516e612ac247816709fa136c0dc851c8f8b12ec0808ab507a905360a686938f7e0df60218693102506063fe88530ffa05343df88110f5a1ca422881810e8e1f142c7822d03d60df20c0c14d145a1efa0a6c14d102606041af876306c21d1c27688110cb627bc534857f0ffa2b0c42dc869101509e623d852315a505360a683530f5611444f8879483031ca41b08aa90e8d05361b08747100a053440988110cb6216c433872913e61ff20a6c80506be1d8c1a987ab0c4e11443ca82f706c21d1c1c3814d115a09541a4893504f213f440884ed0fda1c0c3fb87fd0a42072c0c084808fef1fdc4b1485b91ce201241cc0ed12b11146408885b0ffa20e41b0835f0e8e1d8c273845113e61ca425c881f900a116c2e6881f1026202c32d886888a3186c228857f1585216e42d874715a22aa4394469b8d361efa42dc03706c2204c02187be90731efc41c88539016210627283e90b0e16cc4fe48398f5a1ca417f8b01045a0a64538857302a6220c36648338612091c50a8b368faf04941858bb3166d1f1608380f90ffa1eb439447758cb619523acc6310c5e228239ec7750f291a961d388108d37010c01388128d27009c394468d8f8a274a33ec2f91101190e2d9868c85eb033417a463588da12ac285807a8b8711bc09384ae87ab2ab4248800907a916f6231846114122b242de40af84aa00941c388a9162622b432080af03e2263a2d1c30501ea155a2adc62f140507ee0fd89fe8aab1eb401388011012219c40a45538c76197a29fc60f08b224bc19f452f8972235430788f28a5718b44f3451b825a224a26cc6270c05052e02a81d10295135e08d89c114862bcc25041ad835a1f0a21ac9f30e6d0ff631a89c8874f12ec538439187221ee425d8b3107221ee408086ef074e2ad437783910f7220dc11b87bd10ae15fc25d810109220f8c58b82050ae62ab41eac03303110e9e1c887b9020212ec41b88570afe1bbc11b87bd0b66119c5578525083e1efa1c8c3a7016e0e9c2c788b9074e0e443df85330aea0e9c2998475045a25f42ae855b00ba0ed61fa8ad904e10e463dd84e50dda1ed43d884010b0a103c1f183e5045a15742b085230b520e421d3c7bd07d2139454f87bf14a612e43dd845b08f50e4e1ad873687170a2c10143898a06128219cc38b0692067c321432b8ba214aa168c2f1107d0a6e00c830506410a6617f8834852f163c4b44285808620043d6872c84ab0e241a382b30c81088e123885283d30bfc34941c589762ab20c5c03313b1062657f816282f309345a14037820e0bfc0c48aab006e2ad4249403785fe2aac0838321031200dc11185550e2e11ac0c54037820e0bfc190803d06b6062401b83fd084610d40bc81c48317124c4a58b3b0c21062617f8189020e2aac55a418983120d9427a84f306c20bfc0838285052e002400980c7002a21b4317818b026218440f4859f0cb20ff412a429785fe0a5c31786110a7a0a5417f8aab07c10a5e4ca898b154a2d5a142c36509ea13cc1b082ff08ea252c195868284ab041c235849309ea13cc00a846b05fe041c48e820503160dbc1b0818910da049412a87bd12ee1efa12ac365004e205c388424388d213cc121418b8c5e29020bcc10706c20bfc55085a306420d940c58b59156a081424983e302f1090e31884d883d3144c26a842f076905e60f481790e22) (q (ReplayFast.packedGroup 6 0x1c5ac46f9800e1c5a37ac00714d51bce0038ab48ddf001c3ca46eb800e2ce2374c00716c91a9e0038b5c8c73001c377459f800e1baa22bc00716f908de00382368123001c0484447800e18e2216c0070dd110ae00387a2884f001c4944187800e061a210c007140d094e003825287c3001c50e43df800e271a1edc0070f8d0eb600386f8872f001c1ed42c7800e0f82162c007085509e6003842c84df001c1ef4189800e10820a4c0070eb505160038720812b001c1d6408d800e1bd2045c0070de5022600384568107001c1cb404f800e0252026c0070111012e0d7812d12e5012626b857b0ab90046309866a801f04b45cd40078022003c003804b0032109c36982c50092052413c86ce80930044003800f0e1201242c786bf01060234045886f058a23d438480490022003c003858f0b661afa025c011000e003c3848049058a163c35f857f011a022c041804b097212ec367886f08022eda025c7090022001c00780490b1e1afc162808d0116020c02586b90312111c54f886e80970044003800f058a022c027804b0c7617dc35386ce809300440078007028a0134024826f05ca1ac416386b9058a158e2dc8a7e858b1c24046804f009a15dc2f3852f0b3e17a4163814482f3158c162409382f2024a0fdc1fb012520464bd80928317158c0c5480b8ac626b2402c563161909ae135809284f709ec04946158c2a024a3fec96701251fbe56a80928fdb208404947e3951e024a1c6c38d01251f6e57880928d7b1af404947d5910a024a3dfc563108507ae2b181ea8f572c8c04947a7910e024a3cfca5501251e565bb80928efb213c0494763924e024a3acca4f01251d1e3f180928e7b256c049472996d2024a386c98701251c0e59a80928e0324b404946fd9116024a377cb7501251bae54180928dcf294404946e393fe024a20fc41f012513ee27d80928daf294c049445388a6024a140c28101251b3652280928d4b1e9c049469b92fa024a349c8630125101620280928cd7267c0494651911a024a2f3ca670125179651c80928bc32a04049425384a6024a2e3c9a3012516463ed80928b1b25e4049458b9176024a126c24d0125092612480928b131794049457d8bc2024a29dc53b0125093e12780928af7162404945798b16024a2bbc58d01250b0e2b182c28aeb158c2f345438afa024a29cc57b012514ce2bb80928a5f15e4049451b8aea024a288c5390125135e2998092890f158c2c844078ac6101a228c859012509e622887010b0e1c240088007001e17dc20086b90cb609e2228c7090022001c0078451012617dc35c858f058d1146384804f009a288a223c7090116020c024804b097622445c54145828a0234041804d009209bc13682eb040a089441386e2884f0044003800f06fb010c01386b8858f27bc384427984f2024c26b814484f328e4384418994621c220a6c39b0c66194a0a2c189029a1bf437786e7009601341a083a10e1a0dbc4d2814483130044003800f00861ae40c48027058d06261dc86e7011a020c02680490e12208404981890e02163c137826d04520baa0c4c04d009216044bb85b3040a24fc133414d8dce013c0268011000e003c0a486db029a1b4c3d686d70a5e1c220a6c6e7009e0134025833f0682183c1b783a109661c3427e89348293013c0258855096a1c220a2c6e7011a022c041804d0096109c49e40af8c5a02ba049c093028a1ff2049c09303121a943944145812605343be81450f56052426d8831040a189c17881890e52204405b858f100a116c13c86028127052426d81890e52202c408837d097612e43fe809310090df60a6877d0292136c0a287ab10160bc42d988311076189c2c384470a8627f43fe814903121ca40a6877d09b605143d5883b019220c4178880b102216cc2c385ed0b9e189c1be848716e622f21bec1890e52215c2c3814909b61dc42488467100a248c1be881300a2146a223c0c90c06190c22c847907c612443fe437d8a2e105420b84990a86180a0a2c37d088e052426d87630b720624394814d0efa204422887fd113223c428b880b09fa02dc2c788050a06204c31989ef0f7e275c0a283bc88a3204422887bf154a1a944054451897605242798a6908a22a140d98514888f05240c487290e8e13dc223881114d212ec2288407099e14540d988550a2111460a484db14d2204c2038a1312462012223c7bf13ae238a1bec1890e5205241be844106ba217c27b86a50b8d0df61be814d0efa0624394835500f61efc0a487ed0faa1c0c366805d0f2a111c40585b30b0e17d41ae82dd05aa1d1c50c80d0888f20443528baf052d0df60c4872906fa0524352835d09ed0df61aa837d029a1df40c4872900f618cc3df814909b6202c2d981ed1022111c10985870bea17b416782d50b9e09c422883150192146e2908517037213f40b386130ca11146319814d0efa1fb43ea870305de1ecc3ca866d0756146c41e8191099e2b5a223c14d16061df21bec14d0efa08141148b031015062634d837d0ffa0624408865b1026052426d84070a2e248c27e8a1310090df60a6895d0ef9062634d814909b606244828746831305343be895d0ffa2044433880502921f5438184f509e60d8c3b185b90d26204c4f787590afe2de455b414982921eac223880b06fa1efc0a6877d05e206243948aa90e8e) (ReplayFast.packedGroup 6 0x79404386ef0df20a8401c80350f120b1c2f48425089d0b1e0f281670c7215dc12786e3089e182c21b849309790a8613c82c70bd21b8a007c7c703ca0214307830b06120a84096872902be0e8401c87a1058a003a150c309061618343e381e5010e093c37182a107420ccc2f4815f007209e2150c30b06121be43e381e50c7215dc0d286ef0e520a844a4886302ce00e40c4844e90c7054c25e844f086e1d5a3e3c6390aee094c0a4860d0c1e0c2c18487290df204a4096804f01261974394812d0c7215dc37783d110c6053c0038491102a1d243ff88070a06139c28b453f84ce055402f87c685971f6c0d287730b3e1d8c1c688b900be0b2c507411f823e091c200853e84df11ac13747a58f4a1ee21c9c8b706a60e4a45bca050f350b8e17186e8864b08ec1928a3d0a7121c61b0873287c316fc1f0484385aa22da380c40117711a961278aec87c3083c2ff411f849e1c043b9857910861d8c563846b058215ac3528aa2818f0f8408f872d11d21eb440083b9117e0814112822d146e0c7c3b3880f08d616fc40a85a3096a22e4438835b129a031c13d85e5049e292c2f348bf87c223a408f872d0f5a200448e810901ea0df41dc8815117e28a2474c7c306c221c6438874a885705244ab842a90e3047c554872c87c3047c39683e10f860d84554874a87c3047c39683e10f32240c3d7835910e20f0a1f0c11f0e5a0f843a5836103a61f0a1f0c11f038e1cb208fc11f07c220864008841101d047e08f841f1029047e1f081010de6101c40a883707aa047c32f43e1845a2084400810111fe0f82410c81509ca23a234ac0ed024a1a52075c12501d62ecc063804e857b0af441048e990d202dc404865f10be0f3c46848e580f6217c05b880903c22346200894314b6244c0888b6a8f4f03dc07586b8857b0c2418586b8834b167c09287a68153135c2bc822d0aba00cc01d87c51166059c0d282bd015122f63ff88690ffe1fec45e875d0b6a234440085e511b7160445347a586a61e92468c8bd0eba1ffc46887b913de15fc3fd85b50dee1f242f685f5055e0b6c2f289770a4a174410882090a8a0f9c46b87f911ce1c8c55483610e81235e29281ad143e159a468c7fb117a2a943ae48cf82da05bc41548cb86ea285a45ec8bd06be1ee245ec36511772ac43a048b389ae08b42bc88d70fbd22860958514830b0404130816716c6246a065c16d01960612359c6b30d7521c602182d90b7b009c3b340538802296c24f84a100a6118c28286690cd90c6617880e1063106b60d685bc905706b44154113835a044a0ddc1ad0375033e0d680ce81a306b40684861835a27a20ebc1ad03ad0b7e0d682de8feb06b458342a9835a0aa23f9c1ad1591174e0d685d28fe306b457347eb835a291a3f4c1ad141106760d6819c890306b42404385835a0e123f2c1ad10c11a060d68680883b06b420e4671835a19c233fc1ad0cfd19ee0d6867a810306b40404679835a19e235dc1ad0d7519b60d6866c8fa706b43e947e1835a245a032c1ad00c91ed658f87fe8f171f6c127884d11711dce127877c821705fc085471f8b5229fa2c1c0f906ca1c443d68752889b08b4438444b8bae0b4c2f94449845a15ca0d6c7b50fc21fac3f987e50e3e112c22487f10942046c3c581ad0ee6113451486f50b061fa23f9c44b08921f843f287eb0e3e128420a814113891fae3f881ad0ee6112c22484bb0202215c2bf840f0fd6145a1eac10109760f54130891c8fc31fc425a88b30c35134e26784d30919102631383488023196c00842558c5a095219cc62d06710ec602287f2856b0ec42044171810e05c20d6c1ad056a1c7c226c44d0f6b22843f0444d8aee112c2248b2712c61f94250811102361e2c127833f0c1a14ba15ac1ad0aee0ad20d6c7f1035a11343f4858f0fe20ad615a861a889b11342d985810bd90ad622584bb056a1f820d6c71f0fea1ed401381ac8feb1fc445988a10fea1f82459c44d0afe163c3f488a98b6617b23fac96313de1f942fb87f49143112c15ac4e50a2d06b60d68043056a205432f85e4913b146c335859b0ca10ad632f82b488e713a429042b5835a010c15a88e9101d0ad60d6804300f61cb42aa84010a4a160c40a81d30fba1fd449b8aa90e9611cc09e89030c2e242c4bb854504160f9c15a4473835a010c2c185b30bfe083c1ae8766835b1f043e1865f035a227443384728ffb0e1c3fe489d8aa6179242ec65b07420f42349c85d0d26179a2b5c2e705c2013a0aac6e90496055443f42b58a4a1614195899b0ad61aec15a8a0c91270494449489180be2cda446c1010641222e1858b4e910f0c0c10d8320910b0bdc26c488183ca26ea34ac2ff10fe1a543748149123e057a3f1c2ff0fc504fe25c813f163121f618388aa90df16e4453486383c20f4242fc41f10b7178458a879e876b02dc0f5858f00ba242445c8811076a146a42cc4b90271214e1a9813c909f1be44a04843849e1c0423584fa90430524045481f8c1e1ba40f2839d0115204e29d83090c2115a620385688f8f05241e8469987921a6402647a394f21e56094804e884f255419d411f896a284c3908a310366047c28a8427099e040428e475b8802250a390c4b512c629cc42a40a98152013a2e4c2910b911c5e23386108e0b044434a4007800e1c120c0c007030105c600381708e13))))) (q (q (q (ReplayFast.packedGroup 6 0x6bc46a824f02e2056c0da8079035e04b435781df034e056427e81e511e611b428a8b19175a2bda0f2c079035e2354203824e835f056c03c812d06622a1c0d741b582b601e4096816512e6017c0d788d50496093c02781b502e3101c4b5415b80f2056c25c81fa82b701e411e812d0e5215a40ad834104961664441877f0de21ffc53c88ed0e91056e03c812d0e5215a41a0824b11be18243068599047a05644418007008607ec25c877f0de220343ff8815080e017453c822f15ca1d2428780e109ce23840ad815f0076157c40586610ca5056e117805d02b6028401f83e30905056603c800702b2001c03c812d11060794369805d02ca07ec54381a70496093c027840702e228d430c87c083f704b446f87290c1e101c47941e5800e01e4426824f08de101c479815989721f020aac731087e2eca03cc15903f601e41f18803029f160429285b30a8901e60ac880302aa001c3dd81e5166e0bfc18583090ef201e43678aa50ebe089c045804f0f4604a43a188ed0ff22e9c0a741e583fa201c2bb8159100607943af85b5157a23d43bc87f9174e2cc20f2c05f010a200c11181e5044e01bc01f80fd066e2e24548877883cb200c367888b04b607943a1825311da15cc3bc42538d9e1fe45d383370d1507960f2815483fb0564401880710ae21043fc41fb8fda201a0acc15502b20c24123821d166e029c2c7880682b3055400387bb02b21b3c558874303cb2e243eb415982b207940aa8b37100e017400387bb118a092c19a8a790751056601a8159000e201c2c78a9706d1079640383a70ff105660aa8893075623743678307071a2cdc403858f0f8a2a5c167875f0b0a15c20aac0070f76010c404414f8d9e0cdc347407980ba017c03c86ce81d70c2c46a846f049603aa045c2e1118500e60bc803880f30c2459b40398cb220f431781fc806b03f414a403180ba2582007c7430b9a1d2a003c035040a001c0968b6110fe07ec441813d0dd205940af84b901922e4c1d7877e800f00d40078155024a04a4026803102b2001c5af80390de2121c44d4039800e0554092803516be20344038129009a003c2438ac51535001e0aa8031000e04a40268125006a003c42e8039045e087415e86ce807305540948031000e003c026885d0976044401c875b04a500e60188035040a003c1fc8ba68063055401a8205001e00c401c881f029e01e4538861904c2196c04587f91082200a045c08b0a92094a045c5f7101d01e6018803903ca05240aa814f103e049401a8205001e022c46e887b0df208bc2488079101900c601a803100be09940a4861b10f6022a03cc5490ffd00e60aa8129024a00d40078167007201e4027824b10f20c7c12e8aed054101e601a816700720554094804d024a003c03c86f104ba226a03cc03502ce0324102800f14e2186c12d8aed00f203e4131407982aa04a402680350072049415082250436062403c42a194e200d40648205001e098e4bb833280f3113c03c894884bb1bc410e848682ab21fc37481fb02ca055401a887f0dd207ec0af803910f6277c40a833f100d05560fd84bb02a907ee01a825900be05241a0415590fe1ba40af803510fe1ba40fd800f02aa1fe4129c5f7100107ee32d885d04c6185a0aac895027a220c00781fb034a139c064891302a907ee3d385f7171106963df874a82ab00d401c82050d9e1a5418c8778806b003c0fd825d05d208ec1508035100e21a40d2403585c60554129816504ba00d40078b610972237c09e881506de268219bc0ef01fe1b3a171c2e9049607ec17142e983f610b429f42e382520cdc463804e854309740fd800f054220dc43485f710410af62fb86b882ab0b8c0aa42a1801e09742fb881484bb07ec01a8b370742231a0fdc03503f6097411d824b048e1ba415082bd05d2108432d8b9304562d143bf85c581761d22210c1fb04ba08ec12580350dd20af4174800f08422054538873e884307ec12e823b049600d437482bd05d20cfe2fb800e85d3003c403865b14e2069215ec12d16ce10aa150c6e911021e540b0425d8d32099c129c05f029200d404541fb878e00d400788df03f608ec12981110252056402682710afe184c403840113d9094e01a833c83f71a641a0815904cd069640488af1005012e2678512806b003c30682ff060e0c2401a804b04ce09c40aa824b066a0cc41e8816502be184c01d81a50abe202c0fd822b935e1ffa0fdc4750cba12f45b78b450b8a0db20d2c613090e003a025c03505fe1834007804d085a0774094825f02be012c4f7803b0aba069201dc03b084106963bf82e5101a2afc3b2404b809a077401a812902be1034216825f05ca0bfc306800f009600ec2ae81a50f02203c55f8766834b10b411d8307001e17540d287a90c5a203425c8a0110050696457800e809710b412f823b05d20c24185860d001e108415e855d0baa23f435f4035806a0974216403582aa0c2c184805d006a1ae442e887a806b0c2c184805d001e17dc367804b097221ea007c24f0dde003c35e826700ba017c43d8252801f1bbc007805f04ca1cf4129400f849e1f1c043800f05fe0e3434a821b045623541d082a0801f093c00788d5006a14ec0fd85cf03490cce3bd83af0f51069631c85770afe0694454880c858f1dfc1d7813c806b093c00788d5071a0e8419f81250f8e) (q (ReplayFast.packedGroup 6 0xd6004872b006a022601887c0806b002404486a5049e028c40680a1006a029c17f838d123a0e841ce810901ea26ac22384670a76080c40985a50515029e044876501462034352813d05a21dfa01ac6a5027a093c1028035141620c43bf4035840a0024051880d0b0e02243b286a5027a093c395836f07422054316803517022134567852312a61b8a01ac6a50742052404b880d0b0e20343bf813d05e2205438387d9006a0b1c29480d9019a19a412a83390cd9028e12787590af21e2c0a48b5f014d0286004872b0ffe02243b280a10efe028c06b83610e91028e1f485870b6a11fa050c9910ffd0226395807786c601be5548748806b203458e85468063010c01388148013001c3e08043102a01e401a8009060e224c4558b5f047610e41274009806a00c43b28009061601ba004c031000e1f0401a8043102a2cdc02f80770026049419e8b4706de0024406822d06cd0026009812500121d9416c854104722e4c0af81b9078101de0188765006a01be5af806e806b00c400387c10086205403c8497006a21ec55080a100ee093c44588b901461bc203bc0070f8201dc021881510f62cdc02f807901121bc408f812501d62d1c2e2408981122034050807708ea21ec00387c10086205412388330d8e0aec212859d07f6274a044c76500ee1504044411f8ae61bc2050c87b000e1f04021881511262eac455407790f61ffc03b888b0de2001c3e08043102a2a8443e8079092e2cdc02f826d1172028c0508486814714ec386838a814301e459b805f10fa099c36382bb0c5e047c4a54077800e1f040218815048e1bc411588930fae24741b340358062001c3e08043102a00d459b814501260bfc18380770ffe028412587a306cd028602e826d0682121c09480a280ef001c3e08043102a024c2c2807908021d94044815b00ed022640685b511e901de02e8089007e001c3e08043102a2cdc03c8093080218340a2844500ee1e8c0478a5d11c1022600387c100162d145168748806b01e424b803111721d9401a87db00df20340038aa50f8101662e785ee806b01e424b80310eca100401a8475097a01640dc81df057e1d2202cc05d00f229740b24035800e1f042c280790802021402e800b008620543ff822b154a2034051812d047602840a9815e806305c40bd86f100b20174113808b0e121d2400387c100f200c4406803501d601bc05d87fe80df017400387c1044e022c02c8171008620544d7812d00de013c330890e8063150402e82270116016400387c10086205401882cf01120b9c0ac80930b02173c2f9403180ba089c1338031090e093a0bdc05902e2001c3e08043102a01e418581251126222c1a18b37111208ec127870900be0b9c05081a7135e11ac436817b085e18c41478439045209c42a782a4834f01e424b80070f82010c40a805906162cdc09283430e121d2402f87ff097a116c2738163019211f202cc171000e1f04021881500f2125c02c830b024a2cdc02f815f02ca03bc25e4171800e1f040218815061222440b840598de201740d388a50476093c03c8401092e069c54b857f00ba016425e816502a704444f6405980f2100454b857f00ba01644d7815302bd069e02e8227011601e424b804f025210340af80ff097905c60098309048e229459b40a585fe0292049c24f00f2125c59b81450c1a0d04049879482a70214111812502a61bc403789b102b70f8c20740eb81d61dfa051c079092e017407f83f7045e04b413380a3009e2cdc1608757009605660a28649166d03ae07586e10ede01e420f84bb074e215c021877b0afe1e0429288430b66151455885ed07c60f9c39885d101f6125424884db0c1e145c59b8097143d05563bd88410eed03ae075877f0eee044403c875b0fd9043e420877a81d703ac41183410496043c3988709087e0562087c07901d61ca441181550eee116c273815b00be043c0ac80a1067a0c2c3688171007e08bc0d3410f82aa05fc03c80eb0e520d0411d877f067a1834185803b120e043c484877a82b706a40ad815502fe01e40758729068208ec411833d0c1a0c2c01d86d1021e25cc24b84bd1212241c3bd41a982b603ac470815502fe01e43948341049608ec0d481b5166e1834304830b0076196408789070ef6202c2af415b81d623840aa877709ce01e422d87290682092c411849702b206a40da8b37121e1834304830b0cb21b4402e81630eee12f43098171101621042ac877a82b3208c0af805d02b10556075882302aa05661cc86d082ab01740ac412d87ee08bc01f40eb81d6091c096814502aa056c5168776835f05bc0b587e4834f1c043bd417194c61dda0adc0eb048e04b40a2805f02b61b440acc0ff02b1056e096814500be03bc0acc16309761dfa096c0430f0103ae075888311161b42075c00b06de03ac0a28aeb02aa0bec3a640eb800e01ea03cc079025a220c0ac815b02e212e425b80eb080e093c2cf884d11b2010c1ee87ff102a1dfc406814513222bac3b240eb834e01e40b884b70972056409684b309fa06bc0758bad0ffd06d63bb893b0f0106be03c812d02e212e444186f100f204b40d384b300ba056c27e807902e212dc25c8159025a220c02187ff102a05145a38bac834f01e40b884b9025a220c30784590c0e11bc46a83df04962c0453c8af70efe0d3c3a4417180f2) (ReplayFast.packedGroup 6 0x195c304862f059215d2025c7110eca016c025857f0b1e1d84050876700b20204309875310821d742d985250eaa1b742f68b0b0bae174432183e307da0f9c05f8491092a119c26d875f143e145a05fc6dd019203ec39781cd09da06741df40a180b61d94025858f0ec229cc2ea8b2d09722104310875d14de18fa040c65b00b1012e040876510ae012a040c76500b61d5436e8761016e1d7c040844d01421d4c42b875d0b0a1394200840f0a2e24dc1f183e50a0a1584053c5a900ed028622480b70ebe001c4f781eb0ece1ac444385cd02021d72040c74d00b61d9405b875f0eaa1b7442b88690eba139422d840100da1d4c03d89370b0a145c27e8505081e0f8c1f583e500ee16a42d687d30ab21aec29186050f66210c2f98603143e173c31380970cb2025409e40778bea0b7416a832b0fc901be2c288430bda174450f406d8cb62cb43b3405b8eca016c3b0806f10be1fb43a7874d05de135c2bb861b162a146c2e7841f0eba1c0c124824d0476114432d86470ea62e5c036872f105e018c3088709019216a42e38939045e09640c480c302bd01be3f684d7083e11341da869a80db0bb4228865b0ea6135c2bb861b162a146c2e7841f0eba1fb43a787030492093411d8b970e5e20bc38480c900c616a42e38939045e09640c480c102bd018e2728327077617c202dc765083e012a02cc8690ec220dc025c8410eb900d602185bc80630d242658602805b012c40a8039005a091c01a8031100e016405085cd0ffd0166403823b093500c6025881500c604f4316803905fe00c42158097006a00b4123823b00121cac38387d900b20814112822d17021d9440680ad03d214942df836f03f226cc49a86410a9614042ee85db0cda1f941f7866880b30bfc21580a10ffe016408f89da80b3139402d805880c700e41a98030809700e401682470062002439583a100da012c0f489db1702016c031404b80da0214025406d806200e4016824b05fe091c004872b0dd61edc4038b8101420d843ff84f10e91018e05087ff09ca016602c89f3124901661b0874901ae071c031404b806200e401a82ff13be00244d48a950532203201cc02d048e00c401a80090e5602043ff8059074201bc066804b007221cc05380770efe1d941b689b900da21ec37889df08d602fc4a5824310ed029e0048035006200b402c877f01021ffc395806f019a012c403880d014e1414094404b810a012c2898145021904a64bb820f0eca29f409441459352130443a410d88d2277c43d84c108a90336004872b006a00c401680810ffe016403782470496013c3db86f1019a13f40d989df0982183c42840cd806a00243958031005a02043ff805900de201c2008585048e092c3db86f1009e06441d0823b014e08bc1fb80cd13be1834304855f10161962066c153100d029e0048035006200b402c880d0b021dfc292872b01021ffc0378807074208ec1dc870700722c7405388b113360d4409e82f10c4e25dc107860311fa12642fa85d7171e0b7a053c3a113be182432c85cf0ad901be125846700de013c507850f100901be03b83a113b61dfc123876500de01b602d89b900da04b455f880c81470e841e24059801200d402c8031005a092c39580a306ae01ba051c77f0e5604f4051874901aa20ea051c187023e19741e840818e5625743bf402f885e15d2016c035006200b419d836f07420e54086813c805b029c040877f00121ed40188059006a1cac306830b060e0c2443d8a9b109e028c0a48341019a121c5af82670abe0144017802d028a0a44088814703720db40c781ab02fa108c21785ca828b0164018830b061221ec4278035014e1dfc04087ff00121ed4183813d153615fc0518149090e18345af855f0a820d0400d87070fb21d9427283af08fa17f422d845f100e198c50781f10ada173c14e82cc814721ec17680a2819b136c3ff87b506160c2443d884f1536006c183813d0c1a1c1c3ec848716be157c1d7847d08ba117c24183e5019a1d9416b82070b2620aa066c36309ed028e4ba8205062d0206053877f0062016401a8009019a028c1b7814907420e543b28aeb012e04f417888150c4221ec3838339068e269412a86410b2e201c040884d0d56094422340a3819a1d943bf872b0682044419d887b044e099c02880a302530d8c3a440a381aa028a066caed027a047c066880d02520d0419d860d0c120c2c43d8b5f026e0fdc04781b30abe158c4058659102904a6148884d08ce2bb45af813d04ce047c1a089db067604cc01783f712ea1834027855f09260b5c2ce859b0599047e1b783a1021b268440a40cd957e1dfa053c035014e08141168380814f0bfc02c800904ce029c19080a10ffe1cac4c98925005e043442684f1100d029e0188059006a0024005801304d20bfc5768a0b14520e741af8361090e1b1c1458321014e119c08640a78a7a1f3c30840a3838e051a02cc2cf006a002401882e5009a1d941cf80a30efe029c1a081b3158e161430485b90962205402c8658814f0b943b2804d059e08ec12b825f014e183443d8abf101a157446083e30ffe1ed44fc40a7873e25c440384010b0a16e4258881502a6277a051c031009a0e7c004872b05fe25c440380a7048e095c05187ff123a13c449240a785fe2b1a051c24704ae028603f891c80631f0400480310e55))) (q (ReplayFast.packedGroup 6 0x1c6436a817f042a29c40f2851714fe13f4283850101461e7c01a84a7112e06b44cb88990e2a00ac09e80830be22bd416981d6810706e40bf85cf0bb21df40eb824d012e020c0ba804e80571c6c36a8387137a09dc20481d70cce026404d820d01c600aa10ac8410e4d01de38a871b0daa179443388690c2e1c94393857f0b6614942008545143224dc1f3807683fb08940fe835f09b6009c1b281fb097608dc20f810114c2101c379843b07aa13e42858a1283fb0d7c1c8871915520d9439b41fb905207e61c887188397062416284f8835b1dcc1278763084d06860cb851e82ab14140d0410f80aa1dfa075c2f7070e22b2061c633012a196202ac02f0f02015438980c315f612e407540c3805e01543898155018612ec3bb885b021d055602a871308a220dc0aa405580aa1ddc0178781039618b4021876d027606b439888410ef607942c78a7f09ae1ff43b481e98f16093c22941e58b7206420e5c13d005e1e04021876d035a0d5c39841ad80aa27cc3bb4055805e1e040d68afb00aa1da40e585e480ab06b43bc802f0f02046c4f880550279072e01787810c4206b43bc850315f622e406186130c7e173c12785388187178406141ad896a219c53880c280ab00bc3c0813b064601540d686d7096a0e243bc41ad805e1e0457d840715fa0f8c0d6405582760c8c017878107fe015457d84b514e2269a02ac02f0f020ffc3b786e10dae1f542bb84b50ef2073c281838f03ca072c242848b091201543bd84d711820ff41d6861080ab161c2e9841700aa1fc20e5c02f039507961ff802f07c6072e0e5877b09ae22720eac59b0a35072e01787810c421dbc37085d30c7e136c27685cf0e62146c5748a92835b12d4233894e83531f9c4fc40a38b1e0b9437e822904e200cc34d402f805e1c4c0518777097603ae53880ea814700bc38980a30eda21043bd81ad035200d40e4c2d90b7206ee2fa8585016e17c445c85cf035506b6017871310821dec22d81ac835300bc38988410ef606a40d6c0b70ef106a60d483e507c621043bd84e501461db43b786e1035a161420085170a0a13fc0538296835b210437e877a8353139423d40a38cb621a4017871314d2055202cc65b10cd00be0178a31035100be0d4865b0bf606a432d85e50b0e06b416788410eee12d43bc81a90cb604ec3b786e1036a1da415a805910ba243c051802f0a2506d62008b0914ee046c11f824100a506b60d4865b10d217943bd8581079506ae26b857b0a3506a6013876c834f0d5401a40c38ef616cc075871301861db432d81a881870ee406140eb834e06ac075876c8357001c0d3c77b0c3216cc2c387690ede06ac32d876d034e13f436b8525035a1dac313814f05ee0dc42f6840312ee0fb41f380310ba20b6420e86a1068e07cc10a41ad8ef62a9401a888f06ba1cc20d3c6190356196c3b6877b10821ddc2d98587034e1b5c29285ed156215142e7873107c6196407d8770835706ac3bd41a983521e020d3c77b034e1db430c865b03571e042d981a994fe1b5a0d3c77b00861e043b786e10b0e16cc30c861b0c9e21043bb86d714e61494509877908022ac449b85450e620f8c1f380fb092a136c28b850500ed06760dc8898830f0e5c2ae40af8b6616044538627015e25dc292854102e21e04178820b0c061c2c2d985810a4a15144bb802907d22004203845907c62aa439685ed0976174424681ad10121c8450984d1114102be0bf8187015e06461b18034830f16042d988a7157e1e020b8c1710e8a16cc3a487390db205f44ee81870e96196c4f78a690bca219c2bf870f0a4a25dc3a185450802084410483e708960cac58488d6830f061c1b783870e660bfc02d4187934225942bb89630e8505f63a2817b90821d020b8c7490e8a02be398834506da0a44057874b02e215fc4f741718e96196c2f2865b0c4e16cc17886d90a4a25dc10582130c0615141f4874110ce2ae4200832b035902be14885b305e21ce436c85870bda20c418a85d5015e1014399416587a61acc1f8415b8802159c250846102321f920a9c4c7098a145a0a4c5010c55051e0e181d50cf5051616d85f4826700b43cb41298c5a1ff208fc1cb037a0b7a068c1bb03921a7c1bd80d0822b1a74336410d8a6e0c3430840a18bda0abc20a809d00ae19cc33c8081823a2e92036c44d1021016e1c689310675012e17a83b105e6207201ac765009600d4036865b00b501b601a806d0cbe2774554804a80db02843a7804b0e9a0204036815d0e5d030e013865e80db0284025874d006a04ec3b280c30eba0454086806d080e269a086c03501421d3c061875d0eca196c3b386d7096a043208ac0350eca196c3b380a10e9e163c4b1810d8ebe27c41ab813c819b0f8c02440c392ba012a050c04b00b602843ae80c306c21d3401a87650cb61d9c06687610b66161c20185ff0bda0b3c10285d50d7903363b280350cb603340368407096a119c4b18855142604cc28a842f09aa134c268841300761542066c57b164e1f6a061c04b15521cba050c0a1009627cc4ee40a1809625743a6403581421d842c3804b0b661d9401a875310821d742f2852510ce1d7c200854507ce0fb42f685d10eaa1b74554893713f61aec2ff820b05f21fa408a849e817f15ec3284035806a012a050c8690ec90206025805b806a1d4a02cc3a10eea) (q (ReplayFast.packedGroup 6 0x1f0c06387810f321f7438580390cbe185c41b88690bca219c2bf872d101e20240e982f5080219f449b832b08e61aea0b8c799000e1cb440a80c70f0225744008aa9001e0d5c3d78831040a05c42c280af101e07942c785f512c60b3c4048a9d04e105c63cc80070e5a031c3c0895d1002205412785770d7a2c9c3d5414d86ae003a073c7db1172125c03c81e880df100429285810c4e053c1f3860306561fa2031c6010629016e28b85210332075a02cc6710d89000610b800101cd00be22b88f8803b03f45b8400f8e92003c3a2801d0e6e010c3a580270e1e00bc20f817a805f007439b80430e96009c38780590976016c01780150c8a0c04136405b803a1cdc0218059001e1d143a580270e1e16cc25d85810a4a2a94031805b0a89018e00e873700861d2c013870f001e086411386c304de03bc0e2405b87ce0f8c2d985810a4a24fc02d85f505ba018c2468aaf019203bc07f81cb10660a22031c7390db2119c3a1806f0a2d016e39c86d909b6137c24a848d01fe09bc42188330bda1ccc2e886810bea286416e867a80b3003c0be401d801e05c439a874510821d0400e8733000e10141ca830700b2016c3a540598cb601640a6817910e500761dc800f02e21d141c987350466069a007c01d001e1d0200ec0630b1e27bc00e8963164e0694053c4d70bc2114400881d50b8d003e031858f13de1d2c1dc801d0db211d4272800f016e1c3c29089f50382029c3cf804907fe0f8c0d440a78c4217542c28a7f133a17cc2dc82ad05bd018e2c787390db21cdc021874b004e1c3c05b88570e8622e43a084e504fa018c2008585081e24dc28b83e307ca1414053829680c71cdc021874b0b1e009c38780b71172215c3a0827d002a015400e87ed03561c0c2e387330b9e08ec2d482ef00c509f616c85b90bea16144f581aa803b0814116821d010608bc02a86c3003a1cdc16c85b90bea16143c588270e6500762c789ef0e9609f400e822d00aa0bc411e427d843a08bc36180430e6e18841428733080a0e542cc827d0e850a16116805504c70bbc11ec205062508ce02a81fd85de20fa0fdc1a70f5d062e0fe823c82071a4433d40ed8b9a203a051c2f109b101de03c8790802f0efc20489e5028d003600b800c806f28042958790802b097400a80a3117a00dc03b81f8806f005405188bd006e160c0768015014622f427287ad006e032438788e712261d0a076c015014628b445e40a3802a03b405182850206097403b82c6820703b400a80a3050a1c8c11981f8814703b432d801504be0b2401380a281db040c01b80c9002a04ec07c80fd01da1b7c112825d03f2010c063818b0f1e28b4399418b966e098c41986db07ba2c644db410384b607ec01b801504ba07e408187230b06062a081c1fb04ba07e400a803701f222ec01b80ed01f207ec12e81f90206139414c8a2b0d850a6601b80ed03f609740fc80f9130213941918841053214dc5158744820707ec01b8015020603f43878723169a07e432d823380561cb20fdc01503f6097409d87b9004e0b1a0fdc7ad04ba01da01bc25d006d026e04d87fa806f00dc11987ad04be08940fd82c984561c3a0fdc037046607ec48e83210c1a0a6612f8299145a1d1214cc0150463163c118423383f600dc021801510021fec11980270532163c19087230c1a08c61da87de83f700dc00a884104be22ea0c5cb4d0e1d028e3dc807784be10d201bc25f006d005600a825f04ba00de0fc8aa90e6d005602180c7002a01dc18183050c1e07ec00c823102120bfc01b80a314421d5c309818a83f7040441b84bb059901de00a80a300ee040425d888d108e0b2424a407784be0ee40138076802b097c41b802715621c3a006c015001a0062097c631109501de38784ed03f500de03b8037080901de16880a3106e04bc03b42d195620b4200cc37d00310b461688303043e097c446812f0e1d0b4609782d105af040456642d1825e0b5c51084bb05a10b5e09782d10976097c190884704621b0a168c25f0e1d0b36051848e8137026c3de42c9843e1be2163c2850f71085621e8441091900d610a80348117022c01a42918522278a15ec56b00690aee37e803485030a0401a4297852e00d2111c22300690ad62058034855f2bac01a42a5952e00d2151c291139d01c6038803485070a0c01a42a18522172a14fc2a300690a7614f803480e701cc01a429585ca00d2147c29105d50a36152803485170a44146426d85220daa132c29106d9089e11380348433086401a421f843e00d2118c231006908d611a803484c70b9c01a4225844a00d2130c35d0069097e1b2803484bb0d7c01a425b827a095e1ac803483bb023c0ee86a6813b17b434087e50d92027452d85de84a7082c109898c84a318a44f04247919e0d2a121c8bd0eed08f634680348473130c28f423783da232c3fa82d50cd908ce119803484572ac438c42298bea0abc2f6406b882a01ac207422180861ef210ac38706aa04f20fec221006906b6319839b0ee905d600b800d002a0f72051c1fd0069026e3d68726810708a401a402b877200ac38988410e4e11d4116858f10d20d7c1e6803504e216e453f869b00660122015c47501061c3c01585cd0e49020e27284751192020c47587268107139423a88c90b1e2444241820507c6158438f80488057188431d872309ca) (ReplayFast.packedGroup 6 0x17c11182f108122ac40b4800f170e077c03880ab031e10dc227403f8e461ffc00a8055011a010c01c80f70cb213f4018878f00f2237424b88b9156209ec0078525170e15143eb83e30db601740398227007d00c63ff801500aa17fc1058213040a0bbc37b873b0e3a08ec1348577006204f428f81cd02cd00c6292862708122d34037803103362622046c7ff008600e43e486f70c3e18cc32585f5027a0bc4204808d0f1e1cec41383bf016a084c154408d8fda01e4562896c80d31ffc00a805500da1c8c3fd804300721bdc1bf80e50b0e02340348633027a0bc41b885ff0f1e084c10587ed00de01e2034c04300721ffc1b782b70f921bdc32c84fd02f2137c27484ed001e05c4034813d06ea0dc458587e50f1e17443f6417189d2137c15b836f0f921bdc0b8813d06ea0dc458587e50f1e17441c6417994ea17d20b8c4ed02cf098400740f7859e100a072c5cf011b1fec2c3837f0bd901b60218027007100de31382f1137d00a600387930ef60bbc09d86ff077216e440680370cb629a43fd84e51132145c0cc84fd035a1ea4132862702fe00a41b7808d068e025c13a81d68053145c29084fd0372195c5b683d0801300e41b0800f09da189c003879305ee1bfc3e8880d14d2239c4f785b90ff6200c2bf845b0c06002428b85ed0b2a11ec114850507ca027200dc4ef021d0026230816f09fe1332002c257027a00243cb82f704ba1f041b8825f001e006c11283110fb21c1c002880d005201b451687fe80db04041fb80e4805301b408080290ffd01b618887d90e0e006c12f800f04ba1f0412b813d00121e5c1b882f7000a203411283210c1a27dc2af805d053e00fa014c3110fb21c1c00d825f001e09743e08257027a00243cb837105ee001440680ed0072032418e8b930a6e062c3a88845100d0016313814f12ee1024014816d128a001200dc25d0f82089407b8b9300121e5c12f85730642095c00786f105da04f41b8862700361c1c3ec831100da16cc2c3840902de05b41a381670a5207cc2a341678b0e00142a685ab0fe501b6406857900da0a743e240f780121e5c181821f0a76095c09e82f70c4e09743e08167068e09cc07b416786e2096a0b1c361001d04e6279800e820f14b42b740f78492080a061c5270b62151a04ac347069209d40d7408f8b720b6438d86d5077a0f0c0cb8377032a0ca40f6807b8cda0adc2f84069861e0c34034860f0c1a1bc403a83570da60e5c1ee88410d7e242413e808280eb0e5c36d8b8709761242034c07b00d20d5c3e0406980f60ee403a81630c120d34034407580ea03dc187830700ba059c0af84a5146501ee03a830f060e01ec04280f717662164577407b80ea01ec07b8b7080f7098403a80af00f6196c1878301060e0bb430984b900aa03dc02e815f0272023c147823d04e101ee07b8075015e0d3418783070c12195402e815f11ce28ca03ac26100ea07841838301021e01ec3c281fd0f7901ee0dc842880eb0784183805d00f6077c38480f70c1a08bc03a80c3054220442af81eb07ee19843ff8609127600e404a865314220b0413340c381ee01741178075045e0a8440881eb0f8101d603a8b8480f71c24306807b020e077c0f080f700ba093437185430a6615dc061816381da00e2061c0c3094612a40b141078e120a1c0ef81070072025403d855b0c1218342d381e1060e19840f585c904c1041e31d80af03c203b203dc70903c2178c03d40ed80861f0206cc107001d02be0578841006d027e2e68802806f02bc04f84b9006e03b44014037807202bc03d847510b6158c25c80070baa069c09e862d006d027e36b80af0072101c04f85c309ca29fc2d485b90b6e145c00a84fd0a0201542558adb12d6182c22c860708da036437f879305de188423d847d0c060fac06987e081b3139423d83e30abe062c11a83de813f139431080430baa29fc2fb85850b72145c37d8507113226742f982ad013e0b7a057c0390086188405784bb09722c543dc8ba70a0617dc42d87fb0b0e145c31f84ed0b9e003c2bb851b0a460d8402a863d032102be0b880af0072010c20f80d90c3a03c42c787bc815f05c401c8043117a1ee430e8179027a21ac2bb80af0ff505e602187b90c3a069c121886b0aee2afc3fd4171807205c40bc885f016e1e320bcc7fb06fe236c36b41718cbe036601c8621000e107c2ea80d90b7218fc27e87f7006e03ee0d3813c81b329fc20f40a1880215141f680a10be9031e07d800e8073036406380390b0e203a063c58501b100e601c8801102a05c442f872c8073031c3c0803905de08f406c88150b0e203c2bf858509ae171c0bc859b164e146a0bcc81501b216142c3880f0afe135c593866a81b320540bc880102fa12ec25a872d101222e40d280390236031c3c0882f05ea036440a80c70f0215dc01c82ef062624843ee870b047607c429785390cca144435185e9054e09120d2c03902f2200440a817d09761cb425a88090fba1c2c0da417d834a1cb40be83b9102a00e43ee870b0cbe15540da861482fb205406387810f861b5c538880f07c205f20d2c81514e2203c40a81791002031c3c08837083e197c55f817d815e07ea0bdc191001d05e6063878102e21cb401c882f01c2003c40a8841101e13944724171818e25743c0403982e21f0c01c88010f5a01ec396403982e2)))) (q (q (ReplayFast.packedGroup 6 0x1604047876d0f621bb40058aaf08b2119c3dd8401120215142f6893707c60f9c1f685cf0ba2125435d84db0f66180c28b862709fa04343cd400b80a20064203808f0eda032418d820f015e002c077806101e5002e029805100321864047800b0da502be0288019010f03fc082806195521c62005c00b110623740d8822302a2042c35680611426021c09f8167031d023e02986d7002a16e4028801914e2186c04787bd0afe1494057860f06061b4c0848aae815f014c028801903f2028c55480d880a7014400c84b5097622e43dd871900a602bc08d81190f0902be0298051003212ec38c84b5117203d405787bd0b6615dc08c8785025e1db4490823b16f2179a097c5ed1552173c29c839304761ada057c051003212d445c80530af6135c28d85cf01ea02bc2f640f580a6014400c84b5117215fc2c387bd09ae1f5408c86cd11821e1411d86d31242043c07a81ff106904662f2824f04f6154c09785e6815f16cc3a387bc80d704645d2405380a2006425a87bb0802161425d87190f621bb40298119028602bc5848a5b0ce2050435a847300d5043605a810d007102be2c285250b6615142f683e70ba210042c28b09143e02ba0a1c5850bae22a43de8051003212d43dd858512560f8c22582290b520a5a029c051003212d43dd84010b0a014c2eb8a4280a7014400c84bb0e32161425a87bb08022c243d886ed00a624ac52d849f094218040f7819d00a2006425a87bb0802161425d87190f621bb41958107143e0f9c23987bd02861bd418b876c833b014400c84b50f76161425d87190f621bb40da878481bb046c28180dd093a173c3ce40dd8236140c0e783251241033e17f824f0d25033625781b30315014606e8051019a1c6204ec92b07ca0272028c051016e13943dd819d11a101462c780510eda1d1c26b80cd0e3229c405b84e5162a1eec28d845b0b9e033c5318048819f139437682050106227c2f888990a2e0b4c16d850503ad03360d68051802a07e402880cf0af6135c1168811121210f4150859b0a360ffc06640cf8f7a07e43d886ed07d2190c27085fd019d014606e858503f200543d886ed0b1e08b42dc84e513e617d41c982cf05a60b6c31382710bda148402885d10382105c20a867b090211e42b2891905fa180a06ec8410f79033644c80cd01ba06b64ae876c81bb08b402483e313f1033606e8143021e104411680cc814304ec050409d845202720bfc17f04d906ae0bf84f8801f076400741a983b6003a0c6c18d001d0416082800e834b078c007419b83be003a0cbc1e1001d03ce079800e81f303e4007419189ea003a0c7c63b076d062e31d851482fb18ec2f440398cb200e20bcc653007105de32b803882e715f401c41718a1a00e20b4c3a50071056e1d1803882b3143c01c414f8b1200e20a3c3a1007104fe3278038825f193401c410d875600e2081c647007103de32d803881cb18c401c40d18c5e00e205ac633007102be5d1815a8157083c12940a787b214c2051c6f30aad01a617b8068812715ec053408f88d6168a046c63708e1022e0038ae0810b00fc3d24075856205ca039c2ff0719001600a800480e329a40574019807e1ee200bc01900e2003c0e6858f10ae0afc00b407180e209840e4801880070bbc18888cd000501c600c81c9027a01c400c806d02ee00e42a08073002e01d402cc4e50a42070c4cb8517006e189c178883b1062038c1548663077a07d41b98059014501d6372813f173901ce1d3801880e300642a08071074e00fa038c071107620c402281f101c6034c01b866280e30bbc03440258566263a00cc06d004a0b642dc8019027a234c38a8aa703d100662c7806d02ee00e431980250b720b64038803f07720b2429a80190a6e0434186821d121204bc233843111722a9c2c8401980da05dc01c8633004a16e416c8071007e0064137830f0c222a9c26b402580da0ee4164826100da04f403883b904561b542a0800185e201b411b831506261a1c3448025000101c603683b904561c6c36a8541011e01c409e82f10c4e20c441d80e301a6198c0c981ed03e607d41a3834b01460dcc08188a280e301b41dc808f04c20b22037c6e9096e26bc3534003902e00fc087800306f20bbc1bd81ed0cda008e1bb819514f60c4a001c81706e20b64471841b0832000c34f81ed0786051c33b86a904fe16e4011405988ba116c23b850915960162034c371064d00fe00b87fe80630b0c146402786b6003a00bc069002a1ddc021803900621bdc01380830b1e1c8c05b87f91562003c01f8401126e01bc3ef860b0a6e210c03a8b87015a09843eb813d0f061e3c1b88a19002d01be2c7808303d60174152808b0f4500fe04184d7007e08c2034c5b907720a4402180390062009c0dd8722806300c455287fa807f093c049888b010a017c15782230db500c63fd858701ca1ffc018801500aa010c01c806d0e461fec37b803f1582179403c813d029e0bc41f68977041601ba01fc7ff0ff6005402a837f00d21f2437b878f05de17fc2fa821304160b5401f8261027a10241df81470cca02c4417403f8ff61f2437b808c806301a43ff801500aa010c01c806d0e461fec3e486f706fe03dc01f864f00e21e3c01885f505aa01cc09e8261011b0344007407385de10245a684c9033e005c058883a80e30eac0ac83b3027a) (q (ReplayFast.packedGroup 6 0x24099806502c60d4c09e838705ee10241a3827704a205b40b787f308060a4c58b4047806e000c2da88da807f039401f4037806e011c12e810f00ea011c01b805901aa20ec07d407580b213b40018047006e0ee408780750daa1cac07b85b30c2e15fc4e68517045217d4290819905bd01d603d8047006e03ec01b804709da000c2d983b905e201d407b8707010e100c1148097823e148203ac627006e011c14a84ed000616cc04b80710dee161c03a40978c4e00dc023829509da000c2d98707010e01d620182290bda173c03a83d102ee06e428c407587720dbc0338349012e05ac16f4059806e05ec023c047006e029402c807500ff03dc03040758bca0186554872a80b3029400185b5014200dc02c80f70fb21c1c276807b0ffe04041e783c70de60614043807f096e01840a282d30bda201c28b85cf09fa287c01c80c30c1223e202cc0a5000616d40508037008e17941a98707026604f4313807b0ffe0404443808700fe17b40a282cf0b9e01d402c83d105161634374407585ee0dbc03380750e0a0cb2052c0a102c600da003c0070f1d0286023803700ca026e07b85e480cb000c087820f0135011e0508047006e000c0b180a501ee1cac0328852814b058c55480a480cb071c2c085b50a4a1f64383813309da0bdc4bb82090422206c065814500ca1994204816b0cf502962c085b50e561c6c36a84ed108201840a285ed0452145c45e85d1143e219c39240a385ee0e14089409b821e209c0994047800600dc05085810b6a1494003809b014603dc38388410ffe04043798353155e04f425b8885100e241c2a285ed02a6118c11f8046814716042da852506a604f417b81631082189c45e89770bea17b430188370412084414985d107ae018438382468143043c55f8002813f053409e409b826601c4420878e811f0c0c1cb407f810e17d203dc841000500de0048037154a000a023c5d10fe5003e0cd800f009d00de004806d0006161c0048ab1000600a408780090b66023c23a80370e361b5403f804582ce04f201bc0030012023c0018029021e16cc2ff820b042611d40b3813d006e01ec02380450e0e266c20f408f9082006203fc5ff0426082c03dc2f10c4e064c0f683150d0a02cc058886080f3092403f4075868e0d2413a807502d6045202cc0d102e605e201fc0d10d0500a600a80050e55003607280d10019002600587c08007000c04d8029000600243bd80070f262e5c05187fa80531ef4558800380b2000c004877b007e203402187bd0b7200a4393895d0ff629fc2bb8963164e09ac59e880280b301643fd8079101a000c0038147007e03dc43385b90c2e15fc03d81a50352238402781370496079a03dc93f07a101e640680590ff61ef4036808f0e4d016600180090ef600fc3e886ff12ba1c9c00380790f7a116c2dc82a3102e07b40ca815506ee0ca403d400380b218843c980a100061c9c40680a50baa26d450084fd013d0296004877b0dae15dc25a80dd1005028e038880c81430164110814d0f521fec3c98059070e00243bd82ef007e1f4437f883110ca102410682070992067c0ca866680b31e4c004877b0fa21bfc001872700da1ef44ae880d0ff603dc43385e5100616140da40038006203402c808f8f7a00fc2dc82d910ae15fc2fa4003807e023c004877b00061e4a047c7bd00b30024014803f811e010c01f81670f5200243bd8475011e1bfc000403f80121dec04786ff007e059c02c87a8813f1fdc401408f82f61ef2004c80d011e1ef40b1800900e2026e55487268013023c3de83530f52058c00a85b90ff62aa4393809b013e03dc004409b8972239c36b8a7f01ed023e55883b90142026c04780af017a029440685b905b2028c25a88b9154e0462052c0d90f2502861dc80af011e03643c983211602086c35f81251116029412c80a11071036605e88d3004e1ea2047c0bd06021ea417f808e817b005440640af81f2036404d40a182ae066c357406587060e142f58064811f234c3c940878b0e2032035c51b0b360042033c16902b6013a031c60501ca03440ba851a80c31704275806707ce10ca029c51d100d01462bd81d5017d002e00580530dad00c609c8874802716dc27484328017002c3de805314e1002e047876d00161e1417785b30a4a1604029805100321ec4376801300620414557845908ce180c3dd86230c4a100405085ed0a8a1c642eb83e700d62c243f240318f0a16cc292858100a6014400c86ed00622abc23387bb1552028438c403180a202bc00c40138a82014c028801900261b4c13780bd155a03bc0304013811e1db4005878505de101c2d985250b021504029805100321bb40098063010e25dc3018205041e11645568545154e042c1f182cf014212343dd863510aa06ac0a88215088600c413340878016021c0318785080e16cc29285810a82014c02880190dda187c55485f50e320b3c05087bb12ee119c42a82050c222ab40a8820104cd018e047876d0f0a0bbc29285810a82014c028801900c6180c313879b07c2059a031c459155a032403140bd80a6014400c86d304de03cc55640878c1e16cc292858100a6014400c8aaf017a03d4313879b061a021c36940f5811e1db429285b30c1e014400c80530b022abc064800b0f0a0bbc0318602815f03fc030400b80a6014400c85b30a4a) (ReplayFast.packedGroup 6 0x1a200ec4e5105e03a450c882703da081c54c867a801f00043ff80cd01aa003c0238163010a00741f1872b01ae27e2007c00f021e00043ff8797007a2e5c0bd403d85de0ee400087ff09ca1f6438385b9105e008c34b86cb1132145c0cc893300fa2bd416d809901b6177a007c10f01aa00043ff8797019a2e5c094809e801b03540668047010a003400080e701d609241cb80a900ba037c25e800f16020c040bf829c801f0334042843d01f2003c0af8ad9094e146a017c063007100960a78024803b000406680e701d6011c1268249010a1ba41cb801d01fa037c02e84bd009a04ac0af400d808e033a000c00d083e00f40004025849a0342000c0010f2e012c09e802511a61f02012c0cd004a0354043800d05de00bc02f8051029e01ec07d86e900de26bc13788b9018608ec12c815f02220304091832f0c22013c1b78103118d017e06a800d019a146c29987ef11720934037404b800200bc05a80cd01aa021c02f805102e601ec137861107b60c3c04b81890542012a02fc0cd0a36021c3f7805f117100fe03a81aa80031e5c012802f00ce04f401f87c1169a1c1c23a800080cf033406a8087010603fc14080b1011a0e5a02fc1210e2d00fe00680cd01aa021c0418295016209c4134846901ca017c12682490c22019c02786e9058a03140608171036d00f6086800c805f003408687d9005d003601f800d011600f42bb80cd0bca2c9c035861a807b00fc05e80bf007a08142bb800d0116015406685e5018e2c9c30d826f0a36004421785a101660bb4189403f805a1f6401f408b8016005e00b8054807f1e5c01f808981121caa01fc02504c60094177802f01ba1c1c01280cd08ea035404380cf010a01d401f805105421fbc28d859304f209bc45c80ad0116125c187813d1062189c103820d014e2094301815308c903763958053955205ea017c02f0085014606a80cd019e02142cd8075054100be3cb862100a2014c07d80ef005e13b44918807096e14740ee895f099e062a017c02f022625bc4034053819a0354067808500ea0374150842f0b361fbc4d780530227033406a802f1172146a06ec0d5052a00d41348965049a0924037880680a713b40d5892300a502c604280b1012d01460128051040a209c3cb4051804a01443cb82ef0e561c1c31080cd08ea0c4c103820d01aa033c04282f500ea0a842c980a70c0603740a984e280a300943cb872b02ba05ea012c02500aa00362bb8857002a01440058043001901462bb8b27008e024a001c0510005001e58780028003001c000410d8596000a00bc0170005042e41a8002814f001c05340938126000a041c083000504262fc8002820b19bc00140bf817e000a07fc2bb000503ee5af800281eb001c0b240f3825a000a054c0a9000503c6003866281d7112400140e79166000a06fc7c500050366373800281ab15e400140d18efa000a067c8110005033626b80028197060400140c78b16000a061c6cd000502f62e380028093012400140b7816e000a059cb11000502c615a8002815f24e400140ab8aa2000a052c7df0005028645a8002812f10c400140918122000a047c8690005022e3e58002810f230400140858aba000a03dc21d000501e61fa800280eb0fcc001404b8ab2000a023c22d000500de0738002801b000c26b8579118208b4006855d060a023a012c10f004a00dc001810109ae15e4460822d0892221c0c340378006135c2bc88c1045a289c12482d7053500be00184b7018e065c0ee81610d4e0134093824d09f5003600184d70af208b4017855d11720fcc006402f8006135c2bc822d1022157428d83f302e60a82006c00d0e2d0096001813b09ae043c2bc88c1045a27dc1908079144d001e2a08003800e01ec3e487d90006025a003c047000e000e01b800301e200dc021808b0059001e0238037008601ec050810f000e00940428003005e00dc02581be804b00dc3108007015604f41c3899c800f001c3cb807b006e010c042802f0aee258c4c28790800f028408782ef000600dc021802f00f6001c31084ed02ba021c052872b015604f41c3825501d627c429588650692165c57b880709fa05b403a84b7095a037c088802503ee0cba055c0370086001c0d340a5806e010c03885771246258c39240a1806e010c003825c805f00dc0178042812f001c00a80550f0e0bbc5de8036809722bc51782130556012a045c24f0aee022c593852f0a7214440be40878e0e1bdc03886d4810b1e3c3cb80710e2901d61d7816d0155010e02180088077288401d8a4880e7134402cc0cd0955011e01b80070086002400185b300f61bdc2c3817b09da17b420185d9012d00be0bd8007806e000c03a8059008600242da800700e200bc53f85e50dae15dc25a8b27019e1c545548870805f000c01b807500b2010c004800700e216d419181351172161c53f85ed0aee1f542e7851b0a461814306802f0a8d001e03a8059006e010c00480030b0e210445e80470f1e001c04286d70aee01cc3f1824f097e0f240988b9504d1021601b80030b6a229a023c00310821bdc3e4858700ea00dc02185b5008e021439185d309da137c274839310ca17d42f6850705b62a32042c059006e01d402386d70006210425c8ba713e2021203ac003021e161c1f0406592ba00aa02cc0370c42000c04387070086))) (q (ReplayFast.packedGroup 5 0x2e00d80030002002c00780050276006c0b187070fb213b40088807080202042dc85850a2e0cac27f809d001900460008011001e002c1a9813d0c4e0bdc0b184ed000a1f64383801b0b72161402385ed0896051404885cf0ba222f400e836f1132102404a818307ca004a008c001001e002c1a9813d02c613b400287070276006c1e385b90b0a17b422581450b9e174400e8011100d0076023870701221ffc44c8517033213f4240803901921824085400f801e00740478060803b01fc00dc0010ac60974005400f82c6002e0058003001e158c000400f80160154007817b00e200042ea8621140202dc03b8b970ff1003e0008585001e21bc000400f801e002c029802b0e45003e000800b080e006c010800f0002101c005801b003a00865098467096a258c02c807309aa00ec055401b8002008400584070036003e2fb87cd001d0086000800b080e006c00ec17b0bee2aa4392401b88ce12d40398a59091d0046000840114b624ac01080570ce619d41c280810cf20b4c13a85d704820ae2006c0010b0a10041958a5b125624dc01080f509d620644e681bd00ae19cc225867880170044087800d0002002c2038001026613b409d85850e0e148428b89cd037a006c05d840114b624ac27f832b004203d402b85b70ce608a433c401b800213f4383880716961ffc07084dd122a14242fe86c1103619fa005c00102f616e42c283b90266002c2fa85d70ba20b6c000813b0fb21c1c02d8a5709be13a440387e5143e100408e84a0802300b43958aa90e5600340bd814d002204f200ac51d16961244267803e8023000408787970fb21c1c413801b05ea083410380b906521b1408b80a303a2052c08d8238801f00042c280010baa052453f80410be6112c2dd85af05b61fac3f289990341003601680010baa1e5c3108585001600d44ce400b8b7217b2001c0f7011d0006006800300022ac40054001801a15dc00080cd0c2e186c007800d0aee185c07b800100060044554802a80232aa4391400f962a146c00884250b3602ba001c037001a000400180150aee03340b1800b0086006416c84e50b7217c428b8047004a173c27e8049014a01e40198027005e09c4416828e80070034045800f001a15dc00080cd0bca186c58a80110126109451d8002801f0034045809b001e0034045806500a9003e000800d00aa022c2bb80cd0f1e1c8c1778313040a012404980a507c60ffc06c882f082208ec0d1400d805a00043ff800f01da1f043d6872b003a0094006401d801e1f0400087ff0f2e1c1c087801d00021ffc087800f0f821e5c41780e301c206543ec870702ce04f441880f103e2) (q (ReplayFast.packedGroup 3 0x38c00240078b0a0002002c00500060062002c0050006002c065808a800b003c001800b000a04040238105064205fc4fb805d000e0634079400f821e003c064882f0265003e00180010f821f64383810f0266101c2c28015001e00440094015800210042c2869f05de28640f68315104e296c33d8a4d003e041c3324013800600040058083080e010c23a880715ee12dc28e88490142124401881910b8605641cb81090d060af4141818d051900460058475100e2bdc25b8014801700042c280090016003e16c85708017002c006c02900da0022005c0030012005c04440098012000e00d8003005a006c00580030f2d) (ReplayFast.packedGroup 2 0x800905b216e400385f480030034001802d00061e5c005810f000a0004022400b8012043c17780030fb21c1c0f68a190d3e004433640018012000c3ec8707021e20ec418837100161c74007800101e1000e001808a800b2e5c002401180460012000c23f0001003e06980048017))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2486943 : (runProg 6 (evenMask 217) (s2486943,get4 s2486943 0) p2486943).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h30 h36 h44 h48 h56 h58 h59 h60 h62 h64 h84 h92 h94 h100 h122 h123 h126 h190
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u190 := posOk (f:=f) (i:=190) ((endpointIff z 61 (by decide)).mpr h190)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3531 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u130 := (R Z3332 u209 209)
  have good : Claims4 f s2486943 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4139,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u65 Z853 65),(R u36 Z1773 36),(R u57 Z2928 57)⟩,⟨(R u7 (R Z317 u5 5) 7),Z1054,(R (R Z2142 u58 58) u170 170),Z3388⟩,⟨Z482,(R u121 Z1268 121),(R u48 Z2385 48),Z3928⟩,⟨Z653,Z1563,(R u56 Z2648 56),Z4033⟩⟩,⟨⟨(R u1 Z39 1),Z897,(R u101 Z1890 101),(R u62 (R u57 Z3106 57) 62)⟩,⟨(R u71 Z362 71),(R u94 Z1119 94),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3496⟩,⟨Z519,(R (R Z1338 u92 92) u122 122),(R (R (R u48 (R (R Z2461 u40 40) u44 44) 48) u64 64) u176 176),Z3950⟩,⟨(R u7 Z722 7),Z1586,(R u101 Z2740 101),Z4054⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z935,(R u101 Z1939 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z427 65),(R u71 Z1165 71),(R (R Z2274 u100 100) u112 112),Z3754⟩,⟨Z551,(R (R Z1392 u92 92) u123 123),Z2541,Z3971⟩,⟨(R u48 Z765 48),(R (R (R Z1630 u30 30) u64 64) u160 160),Z2772,(R Z4076 u60 60)⟩⟩,⟨⟨(R Z189 u100 100),(R u84 Z1006 84),(R u57 Z2076 57),(R (R (R Z3316 u112 112) u120 120) u126 126)⟩,⟨Z459,(R u84 Z1209 84),(R u62 Z2335 62),Z3903⟩,⟨(R Z595 u92 92),(R u94 Z1538 94),(R Z2593 u122 122),Z4011⟩,⟨Z796,(R u101 (R u65 Z1704 65) 101),Z2843,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4146,(R u65 Z21 65),(R u65 Z21 65)⟩,Z871,(R u36 Z1821 36),(R u121 Z2941 121)⟩,⟨(R u71 Z322 71),(R Z1072 u69 69),Z2154,Z3415⟩,⟨Z486,(R u121 Z1276 121),Z2408,(R Z3934 u60 60)⟩,⟨(R u94 Z688 94),Z1568,Z2675,Z4037⟩⟩,⟨⟨(R u1 Z45 1),(R u84 Z903 84),(R u101 Z1896 101),(R u57 Z3116 57)⟩,⟨(R u71 Z368 71),(R u7 Z1132 7),Z2214,Z3519⟩,⟨Z525,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u57 Z2497 57),Z3955⟩,⟨(R u71 Z740 71),Z1591,Z2753,Z4059⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u84 Z947 84),(R u37 (R u7 Z1971 7) 37),Z3240⟩,⟨Z440,(R u71 Z1174 71),(R u37 Z2291 37),Z3820⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R Z1470 u30 30) u157 157),(R (R Z2565 u58 58) u178 178),(R Z3977 u60 60)⟩,⟨Z772,Z1641,(R (R Z2801 u120 120) u126 126),Z4085⟩⟩,⟨⟨(R Z269 u5 5),(R (R u84 Z1018 84) u92 92),(R u121 Z2096 121),Z3322⟩,⟨Z465,(R u84 Z1225 84),(R u62 (R u48 Z2343 48) 62),Z3907⟩,⟨Z599,(R (R u94 Z1548 94) u126 126),Z2613,Z4017⟩,⟨(R Z807 u112 112),(R u36 Z1726 36),(R Z2856 u120 120),Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4159 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,Z883,(R (R (R (R u36 Z1840 36) u40 40) u44 44) u164 164),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R u71 Z331 71),Z1076,(R Z2167 u122 122),Z3443⟩,⟨Z493,Z1288,(R Z2429 u112 112),Z3941⟩,⟨Z705,Z1574,(R (R Z2694 u100 100) u120 120),Z4042⟩⟩,⟨⟨(R u65 Z64 65),Z907,(R u101 (R Z1904 u69 69) 101),(R u121 Z3143 121)⟩,⟨(R u1 Z392 1),(R u7 Z1141 7),(R Z2221 u123 123),Z3613⟩,⟨Z535,Z1378,Z2511,Z3962⟩,⟨(R u71 Z748 71),Z1597,Z2760,Z4065⟩⟩,⟨⟨Z141,Z958,(R u101 (R u71 Z1997 71) 101),(R Z3258 u123 123)⟩,⟨Z446,Z1184,(R u101 Z2307 101),Z3866⟩,⟨Z574,Z1499,Z2570,Z4001⟩,⟨(R u48 Z776 48),(R Z1657 u92 92),(R u56 Z2807 56),Z4091⟩⟩,⟨⟨Z287,(R (R u84 Z1022 84) u92 92),(R u121 Z2109 121),Z3328⟩,⟨Z472,(R u57 Z1242 57),(R u62 Z2348 62),Z3914⟩,⟨(R Z621 u5 5),Z1554,Z2627,Z4021⟩,⟨(R u1 Z814 1),Z1737,(R (R (R u56 (R Z2883 u40 40) 56) u64 64) u184 184),(R Z4126 u60 60)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u84 Z891 84),(R u37 Z1874 37),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨(R u7 Z336 7),(R u94 Z1104 94),Z2181,Z3488⟩,⟨Z500,(R (R (R Z1313 u30 30) u58 58) u154 154),(R (R u48 (R (R Z2457 u40 40) u44 44) 48) u176 176),Z3945⟩,⟨(R u7 Z714 7),Z1582,(R Z2722 u181 181),Z4049⟩⟩,⟨⟨(R u65 Z69 65),Z915,(R u101 Z1934 101),(R Z3155 u126 126)⟩,⟨(R u1 Z405 1),(R Z1151 u151 151),Z2259,Z3663⟩,⟨Z545,(R Z1388 u92 92),(R u121 Z2525 121),Z3966⟩,⟨Z758,Z1606,(R u62 (R u56 Z2768 56) 62),Z4070⟩⟩,⟨⟨Z178,(R u84 Z999 84),Z2064,(R Z3263 u123 123)⟩,⟨Z454,(R u56 Z1197 56),Z2325,Z3897⟩,⟨Z581,(R u94 Z1531 94),(R Z2588 u122 122),Z4006⟩,⟨Z785,(R u37 (R u1 Z1678 1) 37),(R u56 Z2815 56),(R Z4097 u60 60)⟩⟩,⟨⟨(R Z298 u69 69),Z1032,Z2126,Z3382⟩,⟨Z478,(R u57 Z1250 57),(R (R Z2379 u112 112) u126 126),Z3922⟩,⟨Z632,Z1558,(R Z2644 u123 123),Z4026⟩,⟨(R Z833 u145 145),(R Z1759 u100 100),(R u57 Z2924 57),Z4132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4141,(R u1 Z17 1),(R u1 Z17 1)⟩,Z859,Z1791,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u71 Z319 71),Z1056,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3390⟩,⟨Z483,(R u121 Z1270 121),(R u48 Z2388 48),Z3929⟩,⟨Z654,Z1564,(R u36 Z2650 36),Z4034⟩⟩,⟨⟨(R u1 Z41 1),Z899,(R u101 Z1891 101),(R u62 (R u57 Z3110 57) 62)⟩,⟨(R u71 Z363 71),(R u94 Z1122 94),Z2201,Z3500⟩,⟨Z520,Z1341,Z2488,Z3951⟩,⟨(R u7 Z723 7),Z1588,(R u101 Z2742 101),Z4055⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z938 u20 20),(R u101 Z1940 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z428 65),(R u71 Z1167 71),(R u37 Z2278 37),Z3756⟩,⟨Z557,(R Z1393 u123 123),Z2551,Z3972⟩,⟨(R u48 Z768 48),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2786,Z4078⟩⟩,⟨⟨Z247,(R u84 Z1009 84),(R u57 Z2080 57),Z3317⟩,⟨Z460,(R u84 Z1213 84),(R u48 Z2340 48),Z3904⟩,⟨(R Z596 u92 92),(R u94 Z1540 94),Z2594,Z4012⟩,⟨Z798,Z1712,Z2847,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4153,(R u65 Z22 65),(R u65 Z22 65)⟩,Z873,(R u36 Z1822 36),(R u121 Z2942 121)⟩,⟨(R u71 Z327 71),(R Z1073 u69 69),Z2158,Z3417⟩,⟨Z487,(R u121 Z1277 121),Z2420,Z3937⟩,⟨(R u94 Z694 94),Z1569,(R u84 Z2677 84),Z4039⟩⟩,⟨⟨(R Z61 u130 130),(R u84 Z904 84),(R u101 Z1898 101),(R u57 Z3117 57)⟩,⟨Z386,(R u7 Z1135 7),(R Z2217 u123 123),Z3524⟩,⟨Z526,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u57 Z2499 57),(R Z3957 u60 60)⟩,⟨(R u71 Z742 71),Z1592,(R u56 Z2754 56),Z4060⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u84 Z948 84),(R u37 (R u7 Z1973 7) 37),Z3241⟩,⟨Z441,(R u71 Z1175 71),(R u37 Z2294 37),Z3821⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R Z1472 u30 30) u157 157),(R (R Z2566 u58 58) u178 178),Z3979⟩,⟨(R u48 Z773 48),Z1642,(R (R Z2803 u120 120) u126 126),Z4086⟩⟩,⟨⟨(R Z270 u5 5),(R u84 Z1019 84),(R u121 Z2100 121),Z3323⟩,⟨Z467,(R Z1232 u120 120),(R u48 Z2344 48),Z3908⟩,⟨Z602,(R (R u94 Z1550 94) u126 126),(R (R Z2615 u59 59) u179 179),Z4018⟩,⟨(R Z808 u112 112),(R u36 Z1727 36),(R u56 Z2866 56),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4161,(R u65 Z31 65),(R u65 Z31 65)⟩,Z884,(R (R (R u36 Z1842 36) u44 44) u164 164),Z3095⟩,⟨(R u71 Z332 71),Z1077,(R Z2168 u122 122),Z3445⟩,⟨Z496,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z2430 u112 112),Z3942⟩,⟨(R u7 Z707 7),Z1579,Z2700,Z4044⟩⟩,⟨⟨(R u65 Z65 65),Z908,(R (R Z1931 u40 40) u166 166),(R u121 Z3144 121)⟩,⟨(R u1 Z396 1),(R u7 Z1145 7),(R Z2222 u123 123),Z3635⟩,⟨Z538,Z1379,(R u121 Z2516 121),Z3963⟩,⟨(R u71 Z749 71),Z1598,(R u62 (R u56 Z2764 56) 62),Z4066⟩⟩,⟨⟨(R u36 Z156 36),Z961,(R u101 (R u71 Z1999 71) 101),(R Z3259 u123 123)⟩,⟨Z450,(R u56 Z1186 56),(R u101 Z2313 101),Z3868⟩,⟨Z576,(R u94 Z1527 94),Z2573,Z4002⟩,⟨(R u48 Z777 48),(R u37 (R u1 Z1666 1) 37),(R u56 Z2808 56),Z4092⟩⟩,⟨⟨Z290,Z1023,Z2112,Z3351⟩,⟨Z473,(R u57 Z1244 57),Z2362,Z3918⟩,⟨Z626,Z1555,Z2630,Z4023⟩,⟨(R u1 Z817 1),Z1755,(R (R (R u56 (R Z2884 u40 40) 56) u64 64) u184 184),(R Z4127 u60 60)⟩⟩⟩,⟨⟨⟨Z35,(R u84 Z892 84),(R u37 Z1883 37),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨(R u7 Z339 7),(R u94 Z1110 94),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3489⟩,⟨Z503,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),Z3946⟩,⟨(R u7 Z716 7),Z1583,(R u101 Z2729 101),Z4050⟩⟩,⟨⟨(R u65 Z70 65),Z917,(R u101 Z1936 101),Z3211⟩,⟨(R u65 Z415 65),(R u71 Z1158 71),Z2265,Z3665⟩,⟨Z546,(R (R Z1389 u92 92) u123 123),(R u121 Z2529 121),Z3967⟩,⟨Z761,Z1614,(R u56 Z2769 56),Z4071⟩⟩,⟨⟨(R u84 Z179 84),(R u84 Z1000 84),(R u57 Z2067 57),Z3297⟩,⟨Z455,(R u56 Z1198 56),Z2329,Z3898⟩,⟨Z585,(R u94 Z1532 94),(R Z2589 u122 122),Z4007⟩,⟨Z787,(R u101 (R u65 Z1692 65) 101),Z2817,(R Z4098 u60 60)⟩⟩,⟨⟨(R u7 Z304 7),Z1041,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3384⟩,⟨Z479,(R u57 Z1251 57),(R (R Z2381 u112 112) u126 126),Z3923⟩,⟨(R Z649 u69 69),Z1559,(R Z2645 u123 123),Z4028⟩,⟨(R u65 Z840 65),(R Z1760 u100 100),(R u57 Z2925 57),Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4142,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z864,(R Z1813 u100 100),(R u121 Z2939 121)⟩,⟨(R u71 Z320 71),Z1058,Z2145,Z3412⟩,⟨Z484,(R u121 Z1271 121),(R u48 Z2389 48),Z3930⟩,⟨(R (R Z675 u30 30) u142 142),Z1565,(R u56 (R u36 Z2653 36) 56),Z4035⟩⟩,⟨⟨(R u1 Z43 1),(R u84 Z901 84),(R u101 Z1892 101),(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u71 Z365 71),Z1125,Z2203,Z3501⟩,⟨Z522,Z1358,(R u57 Z2490 57),Z3952⟩,⟨(R u71 Z736 71),Z1589,(R u101 Z2746 101),Z4056⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z940 u20 20),(R u101 Z1941 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z430 65),(R u71 Z1171 71),(R u37 Z2281 37),Z3757⟩,⟨(R (R Z567 u28 28) u140 140),Z1447,(R (R Z2562 u58 58) u178 178),Z3974⟩,⟨Z770,(R u94 Z1635 94),Z2798,Z4082⟩⟩,⟨⟨Z264,(R u84 Z1012 84),Z2086,Z3319⟩,⟨Z461,(R u84 Z1219 84),(R u62 (R u48 Z2341 48) 62),Z3905⟩,⟨(R Z597 u92 92),(R u94 Z1543 94),Z2606,(R Z4014 u60 60)⟩,⟨Z801,(R u36 Z1723 36),Z2850,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4155 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,Z881,(R u36 Z1834 36),(R u121 Z2943 121)⟩,⟨(R u71 Z328 71),(R Z1074 u69 69),(R Z2164 u122 122),Z3424⟩,⟨Z488,(R u121 Z1279 121),Z2424,Z3938⟩,⟨(R u94 Z698 94),Z1571,(R u84 Z2682 84),Z4040⟩⟩,⟨⟨(R u65 Z62 65),(R u84 Z905 84),(R u101 Z1899 101),(R u57 Z3118 57)⟩,⟨Z387,(R u7 Z1137 7),(R Z2219 u123 123),Z3545⟩,⟨Z529,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u57 Z2503 57),Z3959⟩,⟨(R u71 Z745 71),Z1594,(R u62 (R u56 Z2755 56) 62),(R Z4062 u60 60)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u84 Z950 84),(R u37 (R u7 Z1974 7) 37),Z3246⟩,⟨Z443,Z1177,(R Z2299 u173 173),Z3823⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u94 Z1474 94),(R (R Z2567 u58 58) u178 178),Z3999⟩,⟨(R u48 Z774 48),(R u94 Z1647 94),(R (R Z2805 u120 120) u126 126),Z4087⟩⟩,⟨⟨Z284,(R (R u84 Z1020 84) u92 92),(R u121 Z2102 121),Z3325⟩,⟨Z469,Z1235,(R u62 (R u48 Z2345 48) 62),Z3909⟩,⟨Z605,(R (R u94 Z1551 94) u126 126),(R (R Z2616 u59 59) u179 179),Z4019⟩,⟨(R Z810 u112 112),(R u36 Z1728 36),(R (R (R u56 (R Z2880 u40 40) 56) u64 64) u184 184),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4166 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z885 u20 20),(R (R (R (R u36 Z1843 36) u40 40) u44 44) u164 164),(R (R Z3099 u122 122) u123 123)⟩,⟨(R u71 (R Z333 u69 69) 71),(R (R Z1098 u30 30) u150 150),(R Z2169 u122 122),Z3469⟩,⟨Z497,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z2432 u112 112),Z3943⟩,⟨(R u7 Z710 7),Z1580,(R u37 Z2712 37),Z4045⟩⟩,⟨⟨(R u65 Z67 65),Z909,(R u101 Z1932 101),(R u121 Z3149 121)⟩,⟨(R u1 Z398 1),(R u7 Z1148 7),Z2252,Z3641⟩,⟨Z540,Z1381,(R u121 Z2519 121),Z3964⟩,⟨(R u71 Z751 71),Z1600,(R u56 Z2766 56),Z4068⟩⟩,⟨⟨(R u36 Z159 36),Z969,(R u101 (R u71 Z2000 71) 101),(R Z3260 u123 123)⟩,⟨Z452,(R u56 Z1191 56),(R u101 Z2316 101),Z3895⟩,⟨Z577,(R u94 Z1528 94),Z2577,Z4003⟩,⟨(R u48 Z778 48),(R u37 (R u1 Z1672 1) 37),(R u56 Z2811 56),Z4093⟩⟩,⟨⟨Z291,Z1025,Z2117,Z3353⟩,⟨Z476,(R u57 Z1245 57),Z2373,Z3920⟩,⟨Z628,Z1556,(R Z2641 u123 123),Z4024⟩,⟨(R u1 Z821 1),Z1757,(R (R (R u56 (R Z2885 u40 40) 56) u64 64) u184 184),Z4130⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u84 Z894 84),(R u37 (R Z1888 u5 5) 37),(R (R Z3104 u92 92) u122 122)⟩,⟨(R u7 Z340 7),(R u94 Z1111 94),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3491⟩,⟨Z512,(R u94 Z1320 94),(R (R (R u48 (R Z2459 u40 40) 48) u64 64) u176 176),Z3947⟩,⟨(R u7 Z719 7),Z1584,(R u101 Z2736 101),Z4051⟩⟩,⟨⟨(R u65 Z71 65),Z928,(R u101 Z1937 101),Z3231⟩,⟨(R u65 Z421 65),(R u71 Z1161 71),(R (R Z2270 u100 100) u112 112),Z3670⟩,⟨Z547,(R (R Z1390 u92 92) u123 123),(R u121 Z2532 121),Z3969⟩,⟨(R u48 Z762 48),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u62 Z2770 62),Z4073⟩⟩,⟨⟨(R u84 Z181 84),(R u84 Z1002 84),(R u57 Z2070 57),(R (R (R Z3311 u112 112) u120 120) u126 126)⟩,⟨Z456,(R u56 Z1202 56),(R u48 Z2330 48),Z3901⟩,⟨Z587,(R u94 Z1534 94),(R Z2591 u122 122),Z4008⟩,⟨Z790,(R u101 (R u65 Z1698 65) 101),Z2824,Z4101⟩⟩,⟨⟨(R u7 Z305 7),(R Z1046 u5 5),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3385⟩,⟨Z480,(R u57 Z1253 57),Z2382,Z3924⟩,⟨(R Z651 u69 69),Z1560,(R Z2646 u123 123),Z4029⟩,⟨(R u65 Z849 65),(R Z1761 u100 100),(R u57 Z2926 57),Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4144 u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,Z869,(R Z1814 u100 100),(R u121 Z2940 121)⟩,⟨(R u71 Z321 71),Z1064,Z2148,Z3413⟩,⟨Z485,(R u121 Z1274 121),(R u48 Z2392 48),(R Z3933 u60 60)⟩,⟨(R (R Z678 u30 30) u142 142),Z1566,(R u56 (R u36 Z2659 36) 56),Z4036⟩⟩,⟨⟨(R u1 Z44 1),(R u84 Z902 84),(R u101 Z1895 101),(R u62 (R u57 Z3112 57) 62)⟩,⟨(R u71 Z366 71),Z1129,Z2205,Z3506⟩,⟨Z523,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u57 Z2493 57),Z3954⟩,⟨(R u71 Z739 71),Z1590,Z2748,Z4057⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u84 Z945 84),Z1958,Z3239⟩,⟨Z436,(R u71 Z1172 71),(R u37 Z2287 37),Z3774⟩,⟨(R (R Z568 u44 44) u140 140),(R (R Z1469 u30 30) u157 157),(R (R Z2563 u58 58) u178 178),Z3975⟩,⟨(R u48 Z771 48),(R u94 Z1636 94),(R (R Z2800 u120 120) u126 126),Z4084⟩⟩,⟨⟨Z267,(R (R u84 Z1017 84) u92 92),(R u121 Z2093 121),Z3321⟩,⟨Z462,(R u84 Z1220 84),(R u48 Z2342 48),Z3906⟩,⟨(R Z598 u92 92),(R u94 Z1547 94),Z2610,Z4016⟩,⟨(R Z806 u112 112),(R u36 Z1724 36),(R Z2855 u120 120),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4157,(R u65 Z25 65),(R u65 Z25 65)⟩,Z882,(R (R (R (R u36 Z1839 36) u40 40) u44 44) u164 164),(R u121 Z2944 121)⟩,⟨(R u71 Z330 71),(R Z1075 u69 69),(R Z2166 u122 122),Z3427⟩,⟨Z491,(R u121 Z1280 121),Z2427,Z3939⟩,⟨Z700,Z1572,(R u84 Z2688 84),Z4041⟩⟩,⟨⟨(R u65 Z63 65),(R u84 Z906 84),(R u101 Z1901 101),(R u121 Z3142 121)⟩,⟨(R u1 Z389 1),(R u7 Z1139 7),(R Z2220 u123 123),Z3610⟩,⟨Z531,(R (R Z1367 u59 59) u155 155),(R u57 Z2506 57),Z3961⟩,⟨(R u71 Z746 71),Z1595,(R u56 Z2757 56),Z4064⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u84 Z952 84),(R u101 (R u71 Z1988 71) 101),Z3247⟩,⟨Z444,Z1182,(R u101 Z2304 101),Z3854⟩,⟨Z573,(R u94 Z1477 94),Z2568,Z4000⟩,⟨Z775,(R u94 Z1648 94),Z2806,Z4088⟩⟩,⟨⟨Z285,(R (R u84 Z1021 84) u92 92),(R u121 Z2106 121),Z3327⟩,⟨Z470,(R u57 Z1239 57),(R u62 Z2346 62),Z3910⟩,⟨Z609,Z1553,(R (R Z2618 u59 59) u179 179),Z4020⟩,⟨Z811,Z1731,(R (R (R u56 Z2881 56) u64 64) u184 184),Z4123⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z887 u20 20),(R (R (R (R u36 Z1844 36) u40 40) u44 44) u164 164),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨Z334,(R (R Z1100 u30 30) u150 150),Z2170,Z3471⟩,⟨Z499,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R u48 (R (R Z2456 u40 40) u44 44) 48) u64 64) u176 176),Z3944⟩,⟨(R u7 Z713 7),Z1581,(R u37 Z2716 37),(R Z4047 u60 60)⟩⟩,⟨⟨(R u65 Z68 65),Z910,(R u101 Z1933 101),(R u121 Z3150 121)⟩,⟨(R u1 Z402 1),(R u7 Z1149 7),Z2253,Z3651⟩,⟨Z541,Z1384,(R u121 Z2523 121),Z3965⟩,⟨Z754,Z1603,(R u62 (R u56 Z2767 56) 62),Z4069⟩⟩,⟨⟨(R Z162 u20 20),(R u84 Z997 84),(R (R (R Z2058 u100 100) u112 112) u120 120),(R Z3262 u123 123)⟩,⟨Z453,Z1196,(R u101 Z2317 101),Z3896⟩,⟨Z579,(R u94 Z1529 94),Z2583,Z4004⟩,⟨Z779,(R u37 (R u1 Z1677 1) 37),(R u56 Z2813 56),Z4094⟩⟩,⟨⟨(R Z297 u69 69),Z1028,Z2124,Z3373⟩,⟨Z477,(R u57 Z1248 57),(R (R Z2378 u112 112) u126 126),Z3921⟩,⟨Z631,Z1557,(R Z2642 u123 123),Z4025⟩,⟨(R u1 Z823 1),Z1758,(R u57 Z2923 57),Z4131⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z895,(R u101 Z1889 101),Z3105⟩,⟨(R u7 Z342 7),(R u94 Z1117 94),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3495⟩,⟨Z515,(R u94 Z1331 94),(R (R (R u48 (R (R Z2460 u40 40) u44 44) 48) u64 64) u176 176),Z3949⟩,⟨(R u7 Z720 7),Z1585,(R u101 Z2738 101),Z4052⟩⟩,⟨⟨Z87,Z932,(R u101 Z1938 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z424 65),(R u71 Z1163 71),(R (R Z2271 u100 100) u112 112),Z3706⟩,⟨Z548,(R (R Z1391 u92 92) u123 123),Z2537,Z3970⟩,⟨Z764,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u62 Z2771 62),Z4074⟩⟩,⟨⟨(R u84 Z184 84),(R u84 Z1003 84),(R u57 Z2074 57),(R (R (R Z3314 u112 112) u120 120) u126 126)⟩,⟨Z457,(R Z1203 u20 20),(R u62 (R u48 Z2332 48) 62),Z3902⟩,⟨(R Z593 u92 92),(R u94 Z1537 94),(R Z2592 u122 122),Z4009⟩,⟨Z795,(R u101 (R u65 Z1703 65) 101),Z2832,Z4102⟩⟩,⟨⟨(R u7 Z314 7),(R Z1049 u5 5),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3386⟩,⟨Z481,(R u121 Z1265 121),(R u48 Z2383 48),Z3927⟩,⟨Z652,Z1562,Z2647,(R Z4031 u60 60)⟩,⟨(R u65 Z851 65),Z1765,(R u57 Z2927 57),(R Z4137 u60 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2486943 ok2486943)
