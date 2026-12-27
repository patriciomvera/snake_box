import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375413) (lf 57349) (lf 57349)) (node (lf 12819095703) (lf 589891) (lf 12819095703) (lf 12819095703)) (lf 855787295844155546) (lf 68725987057741)) (node (node (lf 95117487743109) (lf 3440993) (lf 95117487743109) (lf 95117487743109)) (node (lf 12148121765) (lf 17047519332) (lf 12148121765) (lf 12148121765)) (lf 869299194305118384) (lf 130307497435301)) (node (node (lf 46732801155093) (lf 14227767303) (lf 46732801155093) (lf 46732801155093)) (lf 130304812916909) (lf 14027432133) (lf 892977)) (node (node (lf 6789122479188201341064) (lf 123156845821996) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1482805) (lf 103367511405016791359471638) (lf 3293443))) (node (node (node (lf 873787397950718084) (lf 3277119) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 87046200935750735069642768) (lf 16912449603) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115557073053) (lf 123709890928797)) (node (node (lf 1695903) (lf 3359091) (lf 1695903) (lf 1695903)) (lf 12282290339) (lf 55531042054213) (lf 130857387704518)) (node (node (lf 117108257235077) (lf 85772107743256) (lf 117108257235077) (lf 117108257235077)) (lf 4228243495) (lf 1695943) (lf 1728691)) (node (node (lf 102814874558611) (lf 123157382692916) (lf 102814874558611) (lf 102814874558611)) (lf 846777897163456660) (lf 66526963769431) (lf 3162383))) (node (node (node (lf 11074183301) (lf 3490121) (lf 11074183301) (lf 11074183301)) (node (lf 123708011454617) (lf 14362001487) (lf 123708011454617) (lf 123708011454617)) (lf 35738356211743) (lf 105784551419033653416149022)) (node (node (lf 11879456909) (lf 3342715) (lf 11879456909) (lf 11879456909)) (lf 101166882275464) (lf 44535120453701) (lf 7181459499)) (node (node (lf 47832447049751) (lf 136349643374616) (lf 47832447049751) (lf 47832447049751)) (lf 3288719405) (lf 102157552558725185994768402) (lf 16711876792)) (node (node (lf 88521223397517) (lf 125356540198966) (lf 88521223397517) (lf 88521223397517)) (lf 855784546461073558) (lf 136903762043093) (lf 3408153))) (node (node (node (lf 40133852274697) (lf 3539285) (lf 40133852274697) (lf 40133852274697)) (node (lf 1351717) (lf 138552693194836) (lf 1351717) (lf 1351717)) (lf 140200551866543) (lf 123709555343520)) (node (node (lf 10403111059) (lf 12080701492) (lf 10403111059) (lf 10403111059)) (lf 95669055742114) (lf 1679555) (lf 68726792233005)) (node (node (lf 13745439023113) (lf 125354795368476) (lf 13745439023113) (lf 13745439023113)) (lf 3959857203) (lf 119311307530437) (lf 16980345020)) (node (node (lf 1302559) (lf 136351925076026) (lf 1302559) (lf 1302559)) (lf 16711622809) (lf 6376087579) (lf 3195173)))) (node (node (node (node (lf 286739) (lf 3506485) (lf 286739) (lf 286739)) (node (lf 35736342749213) (lf 1695939) (lf 35736342749213) (lf 35736342749213)) (lf 106115557187757) (lf 68725718556701)) (node (node (lf 112711552966797) (lf 3391845) (lf 112711552966797) (lf 112711552966797)) (node (lf 15369412773) (lf 138555109113976) (lf 15369412773) (lf 15369412773)) (lf 869298094524989600) (lf 125909249589412)) (node (node (lf 83418980732527781374738436) (lf 15033171975) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 8707709976289488486564) (lf 14832738501) (lf 1007735)) (node (node (lf 7969822190145161560200) (lf 138550008840236) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1387137825643986964) (lf 119311441649815) (lf 3449251))) (node (node (node (lf 2483101701) (lf 3408193) (lf 2483101701) (lf 2483101701)) (node (lf 123705863954589) (lf 647240) (lf 123705863954589) (lf 123705863954589)) (lf 139100905971885) (lf 139103053717709)) (node (node (lf 2214731789) (lf 3539315) (lf 2214731789) (lf 2214731789)) (lf 15503646887) (lf 125908377247941) (lf 843877)) (node (node (lf 117110136348821) (lf 102264782405656) (lf 117110136348821) (lf 117110136348821)) (lf 11879702699) (lf 6510223433) (lf 8121147447)) (node (node (lf 120409073868947) (lf 138550545711156) (lf 120409073868947) (lf 120409073868947)) (lf 11437512784544503578662) (lf 66526426882073) (lf 3293455))) (node (node (node (lf 1105927) (lf 3260747) (lf 1105927) (lf 1105927)) (node (lf 1335331) (lf 15301640271) (lf 1335331) (lf 1335331)) (lf 106115691405495) (lf 1843297)) (node (node (lf 14026940553) (lf 3441021) (lf 14026940553) (lf 14026940553)) (lf 58827026571307) (lf 5436416069) (lf 8389501035)) (node (node (lf 100615582834835) (lf 98966515908636) (lf 100615582834835) (lf 100615582834835)) (lf 3288702993) (lf 14698602707) (lf 8255266875)) (node (node (lf 121508719730843) (lf 17047142454) (lf 121508719730843) (lf 121508719730843)) (lf 106115288719513) (lf 136903762043033) (lf 3195163))) (node (node (node (lf 10268778629) (lf 3539287) (lf 10268778629) (lf 10268778629)) (node (lf 29140078338053) (lf 126458199326806) (lf 29140078338053) (lf 29140078338053)) (lf 7084410014100092207262) (lf 7181459491)) (node (node (lf 7748434236364146507923) (lf 12483354682) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 59926672416811) (lf 119860593524930) (lf 139104127393965)) (node (node (lf 18143619751945) (lf 17046929436) (lf 18143619751945) (lf 18143619751945)) (lf 3691405347) (lf 119311307415701) (lf 17114710206)) (node (node (lf 6375612447) (lf 13087801408) (lf 6375612447) (lf 6375612447)) (lf 11585104751532957909034) (lf 14832853147) (lf 3309863)))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 1204357) (lf 1204357)) (node (lf 35736342732825) (lf 14362894422) (lf 35736342732825) (lf 35736342732825)) (lf 103916399665309) (lf 123709890978005)) (node (node (lf 385055) (lf 3359083) (lf 385055) (lf 385055)) (lf 125905692565637) (lf 680003) (lf 7986864231)) (node (node (lf 117108257235091) (lf 15435874311) (lf 117108257235091) (lf 117108257235091)) (lf 8707709976289488437388) (lf 14832738445) (lf 1007699)) (node (node (lf 50031738724379) (lf 105565196386356) (lf 50031738724379) (lf 50031738724379)) (lf 101716973740181) (lf 118761685827734) (lf 3178761))) (node (node (node (lf 2483200005) (lf 3522881) (lf 2483200005) (lf 2483200005)) (node (lf 88521223381137) (lf 15033172040) (lf 88521223381137) (lf 88521223381137)) (lf 9298023808194401697964) (lf 9298167940976811344076)) (node (node (lf 3288473609) (lf 3408249) (lf 3288473609) (lf 3288473609)) (lf 11879637157) (lf 1026937276964839618) (lf 843849)) (node (node (lf 7822230218758660702340) (lf 10201137176) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 11745452199) (lf 123159329751244) (lf 13798705064517816729654)) (node (node (lf 981886983952621714) (lf 12214362166) (lf 981886983952621714) (lf 981886983952621714)) (lf 105015777091751) (lf 66526426865737) (lf 3178773))) (node (node (node (lf 581639) (lf 3211601) (lf 581639) (lf 581639)) (node (lf 2886000675) (lf 16913129596) (lf 2886000675) (lf 2886000675)) (lf 106115691372719) (lf 12986944728738600517664)) (node (node (lf 7674638256168252833928) (lf 3383707) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 58827831894059) (lf 745549) (lf 8389501029)) (node (node (lf 118209782161559) (lf 10469531676) (lf 118209782161559) (lf 118209782161559)) (lf 12953460911) (lf 1744981) (lf 1711436586065690716)) (node (node (lf 121508719730837) (lf 12482838586) (lf 121508719730837) (lf 121508719730837)) (lf 136901614297241) (lf 136904298930329) (lf 3391773))) (node (node (node (lf 24740152582149) (lf 3277149) (lf 24740152582149) (lf 24740152582149)) (node (lf 10773348923200854310916) (lf 125359358771296) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1441187619047604256) (lf 1876069)) (node (node (lf 46730922074131) (lf 1597447) (lf 46730922074131) (lf 46730922074131)) (lf 11068532859376786292748) (lf 7315529805) (lf 1957999)) (node (node (lf 10330573015638421454868) (lf 105564659515436) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 12148170915) (lf 972894631594852500) (lf 17114710206)) (node (node (lf 4228112407) (lf 116561118134336) (lf 4228112407) (lf 4228112407)) (lf 105016045559987) (lf 53332555817045) (lf 3309867)))) (node (node (node (node (lf 1335431) (lf 3391803) (lf 1335431) (lf 1335431)) (node (lf 35736342700049) (lf 15302418532) (lf 35736342700049) (lf 35736342700049)) (lf 139100906021021) (lf 121510733455517)) (node (node (lf 1433745) (lf 3408241) (lf 1433745) (lf 1433745)) (lf 56628540137507) (lf 1728707) (lf 108203214782563297027211302)) (node (node (lf 86321931657349) (lf 16912449543) (lf 86321931657349) (lf 86321931657349)) (lf 4228259887) (lf 647239) (lf 679987)) (node (node (lf 10404369013426501148690) (lf 12080242740) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 846777897163571364) (lf 48934106603593) (lf 3178765))) (node (node (node (lf 11074084997) (lf 3227973) (lf 11074084997) (lf 11074084997)) (node (lf 123705863938193) (lf 16912449608) (lf 123705863938193) (lf 123705863938193)) (lf 35738356244535) (lf 9298154428528259072156)) (node (node (lf 5436219409) (lf 3506553) (lf 5436219409) (lf 5436219409)) (lf 828759099600830600) (lf 56630687899719) (lf 8121000009)) (node (node (lf 30238650343447) (lf 117657945423896) (lf 30238650343447) (lf 30238650343447)) (lf 16040452263) (lf 6107603027) (lf 2039992)) (node (node (lf 10477894764999764770828) (lf 13893025846) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 855785096552530086) (lf 53332287234073) (lf 3211543))) (node (node (node (lf 1630343) (lf 3391829) (lf 1630343) (lf 1630343)) (node (lf 11476983971) (lf 123159530176596) (lf 11476983971) (lf 11476983971)) (lf 140200686117023) (lf 123709890896033)) (node (node (lf 1812127763) (lf 10470088732) (lf 1812127763) (lf 1812127763)) (lf 96218878664867) (lf 876611) (lf 8389500973)) (node (node (lf 7896026205551489900678) (lf 13892812828) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12953460881) (lf 12544200349672429731860) (lf 1711436586065690716)) (node (node (lf 8117414157133615939732) (lf 117660227125306) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614280857) (lf 1117015867454554264) (lf 3178785))) (node (node (node (lf 9887797112474236461060) (lf 3277151) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 15369281699) (lf 17047486560) (lf 15369281699) (lf 15369281699)) (lf 1441187619047604256) (lf 7315693637)) (node (node (lf 29139004497941) (lf 1105992) (lf 29139004497941) (lf 29139004497941)) (lf 103915460059301) (lf 5167947789) (lf 140203773452463)) (node (node (lf 88520954929301) (lf 11543371820) (lf 88520954929301) (lf 88520954929301)) (lf 12282388627) (lf 65427317907479) (lf 3227907)) (node (node (lf 10805829783) (lf 126456722931776) (lf 10805829783) (lf 10805829783)) (lf 102816351084699) (lf 68725718605853) (lf 3440941))))) (node (node (node (node (node (lf 286725) (lf 3391797) (lf 286725) (lf 286725)) (node (lf 855771900802187414) (lf 1597512) (lf 855771900802187414) (lf 855771900802187414)) (lf 846779546229620890) (lf 53332555702301)) (node (node (lf 95118293082253) (lf 3490145) (lf 95118293082253) (lf 95118293082253)) (node (lf 11611185285) (lf 136354877866086) (lf 11611185285) (lf 11611185285)) (lf 869299194305118368) (lf 129757741859012)) (node (node (lf 29139004465157) (lf 14228185172) (lf 29139004465157) (lf 29139004465157)) (lf 130304812884133) (lf 14832771277) (lf 7315529777)) (node (node (lf 7969822190145161576596) (lf 125355869110316) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 29140480991253) (lf 103367511432038939215052822) (lf 3326211))) (node (node (node (lf 1089541) (lf 3326271) (lf 1089541) (lf 1089541)) (node (lf 87046201075363972919820304) (lf 16913031292) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 139101174472877) (lf 139103322218701)) (node (node (lf 927837191354318982) (lf 3391859) (lf 927837191354318982) (lf 927837191354318982)) (lf 15503515811) (lf 46734143692805) (lf 130857387704486)) (node (node (lf 117110136316053) (lf 94568200896536) (lf 117110136316053) (lf 117110136316053)) (lf 7449468967) (lf 1958095) (lf 15168323762)) (node (node (lf 120407060603027) (lf 125356405981236) (lf 120407060603027) (lf 120407060603027)) (lf 1499191) (lf 53332287348761) (lf 3211535))) (node (node (node (lf 13221666949) (lf 3162443) (lf 13221666949) (lf 13221666949)) (node (lf 123708011454609) (lf 14362992726) (lf 123708011454609) (lf 123708011454609)) (lf 34638576148527) (lf 12913153249393756454942)) (node (node (lf 14026940557) (lf 3375485) (lf 14026940557) (lf 14026940557)) (lf 101166882259080) (lf 40136939708425) (lf 109412288176133265261609002)) (node (node (lf 84022336846697872777953286) (lf 138548666662936) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 4362477615) (lf 14430150867) (lf 8389615723)) (node (node (lf 121506840682651) (lf 126456051843126) (lf 121506840682651) (lf 121506840682651)) (lf 12416639157) (lf 119311441764505) (lf 3424537))) (node (node (node (lf 9740205138888510980100) (lf 3359063) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 29140078338083) (lf 17047388244) (lf 29140078338083) (lf 29140078338083)) (lf 140200551866527) (lf 1013430876934635680)) (node (node (lf 12013723795) (lf 12214255623) (lf 12013723795) (lf 12013723795)) (lf 102266259734699) (lf 1794253) (lf 139104127590605)) (node (node (lf 48929945346069) (lf 126454307012636) (lf 48929945346069) (lf 48929945346069)) (lf 3557187619) (lf 117112149942421) (lf 139104060407996)) (node (node (lf 2214846491) (lf 138550948364346) (lf 2214846491) (lf 2214846491)) (lf 9150449853405433594008) (lf 6107586587) (lf 3227941)))) (node (node (node (node (lf 548883) (lf 3522869) (lf 548883) (lf 548883)) (node (lf 35736342749209) (lf 14227767363) (lf 35736342749209) (lf 35736342749209)) (lf 106115557187741) (lf 68725718491165)) (node (node (lf 918828892453707908) (lf 3424613) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 15369281669) (lf 17047683192) (lf 15369281669) (lf 15369281669)) (lf 1597507) (lf 1062975421309026468)) (node (node (lf 83418980840616371454885892) (lf 15033491552) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 8707655931444491223180) (lf 15906480325) (lf 974931)) (node (node (lf 1269787) (lf 17047060524) (lf 1269787) (lf 1269787)) (lf 1387137825643986964) (lf 118761685926086) (lf 3514795))) (node (node (node (lf 4630585349) (lf 3440961) (lf 4630585349) (lf 4630585349)) (node (lf 106113677910169) (lf 1695816) (lf 106113677910169) (lf 106113677910169)) (lf 139100905971869) (lf 121510330736797)) (node (node (lf 3288473613) (lf 3228023) (lf 3288473613) (lf 3288473613)) (lf 127005338427555) (lf 117111747289221) (lf 8121016421)) (node (node (lf 117110136283269) (lf 105563317338136) (lf 117110136283269) (lf 117110136283269)) (lf 11879702695) (lf 6510223377) (lf 7986798679)) (node (node (lf 837756402579759250) (lf 17047126068) (lf 837756402579759250) (lf 837756402579759250)) (lf 11437512784544503578646) (lf 53332287332425) (lf 3326223))) (node (node (node (lf 73735) (lf 3293515) (lf 73735) (lf 73735)) (node (lf 2617548835) (lf 16643981391) (lf 2617548835) (lf 2617548835)) (lf 106115691405487) (lf 53332690051105)) (node (node (lf 11879587985) (lf 3473789) (lf 11879587985) (lf 11879587985)) (lf 32438613270563) (lf 44535120437257) (lf 68726792478821)) (node (node (lf 118207768879251) (lf 100066027552796) (lf 118207768879251) (lf 118207768879251)) (lf 4362477585) (lf 14430134419) (lf 8255135803)) (node (node (lf 103914654638229) (lf 105565599039546) (lf 103914654638229) (lf 103914654638229)) (lf 136902151184567) (lf 136904298930389) (lf 3244315))) (node (node (node (lf 10268844169) (lf 3490139) (lf 10268844169) (lf 10268844169)) (node (lf 55528894341157) (lf 136353804124246) (lf 55528894341157) (lf 55528894341157)) (lf 9371810785588751483038) (lf 15504023779)) (node (node (lf 1220629) (lf 12885426183) (lf 1220629) (lf 1220629)) (lf 59926403964965) (lf 1679437) (lf 138554371768524)) (node (node (lf 48930482233365) (lf 98967589650476) (lf 48930482233365) (lf 48930482233365)) (lf 3691405331) (lf 121510330671253) (lf 2089150)) (node (node (lf 2080595991) (lf 12885491776) (lf 2080595991) (lf 2080595991)) (lf 11585104751532957909018) (lf 14698569883) (lf 3195179)))) (node (node (node (node (lf 1335429) (lf 3506487) (lf 1335429) (lf 1335429)) (node (lf 53328528777241) (lf 15033172035) (lf 53328528777241) (lf 53328528777241)) (lf 139100906021045) (lf 139103322218715)) (node (node (lf 9961593105864873607174) (lf 3244399) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 125906229436549) (lf 811075) (lf 7449927719)) (node (node (lf 99516339626131) (lf 15436144742) (lf 99516339626131) (lf 99516339626131)) (lf 1433647) (lf 8707854109071898083468) (lf 1007667)) (node (node (lf 50031738707987) (lf 12080144436) (lf 50031738707987) (lf 50031738707987)) (lf 103915996995733) (lf 118211594469526) (lf 3211529))) (node (node (node (lf 4630683653) (lf 3547567) (lf 4630683653) (lf 4630683653)) (node (lf 106113677893785) (lf 15301640264) (lf 106113677893785) (lf 106113677893785)) (lf 9298023808194401632412) (lf 8265136760400524181660)) (node (node (lf 5435957257) (lf 3424633) (lf 5435957257) (lf 5435957257)) (lf 12416508069) (lf 954875284410613892) (lf 8121016393)) (node (node (lf 7822230220957683957892) (lf 10201194520) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12819226795) (lf 114912791199888) (lf 2039929)) (node (node (lf 1286173) (lf 13087719478) (lf 1286173) (lf 1286173)) (lf 105015777091735) (lf 48933972287513) (lf 3195157))) (node (node (node (lf 1122439) (lf 3244369) (lf 1122439) (lf 1122439)) (node (lf 6644129827) (lf 2080847) (lf 6644129827) (lf 6644129827)) (lf 106115691372703) (lf 12986944728738332016672)) (node (node (lf 1204243) (lf 10200743943) (lf 1204243) (lf 1204243)) (lf 10994520702001000833058) (lf 876621) (lf 7315693645)) (node (node (lf 118209782145171) (lf 13087506460) (lf 118209782145171) (lf 118209782145171)) (lf 12953460909) (lf 51132995624981) (lf 208915598884972)) (node (node (lf 121508719730829) (lf 12482895930) (lf 121508719730829) (lf 121508719730829)) (lf 12953526453) (lf 1117015867454570708) (lf 3440925))) (node (node (node (lf 24740957921293) (lf 3162463) (lf 24740957921293) (lf 24740957921293)) (node (lf 10773348927598900822020) (lf 126458870415456) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 175926223028272) (lf 6778806341)) (node (node (lf 29139004465171) (lf 1105987) (lf 29139004465171) (lf 29139004465171)) (lf 11068532859376786243596) (lf 5436448781) (lf 7449960551)) (node (node (lf 10330573011789929414664) (lf 11543273516) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 12148170899) (lf 990909030104334484) (lf 3162371)) (node (node (lf 6375596055) (lf 117660629778496) (lf 6375596055) (lf 6375596055)) (lf 105016045559963) (lf 68725987057755) (lf 3326251)))) (node (node (node (node (lf 1335443) (lf 3440955) (lf 1335443) (lf 1335443)) (node (lf 53330676293657) (lf 15436636262) (lf 53330676293657) (lf 53330676293657)) (lf 106115557138605) (lf 139103053766813)) (node (node (lf 1302663) (lf 3441009) (lf 1302663) (lf 1302663)) (lf 56628540203047) (lf 1859779) (lf 131407143526599)) (node (node (lf 99516339658901) (lf 16912539772) (lf 99516339658901) (lf 99516339658901)) (lf 3154468903) (lf 778319) (lf 13651140118577370775602)) (node (node (lf 87421711769747) (lf 13893009460) (lf 87421711769747) (lf 87421711769747)) (lf 846777897163571348) (lf 66526426882133) (lf 3195149))) (node (node (node (lf 13221568645) (lf 3342661) (lf 13221568645) (lf 13221568645)) (node (lf 123708011454621) (lf 2080840) (lf 123708011454621) (lf 123708011454621)) (lf 35738356244527) (lf 9298167940976408625308)) (node (node (lf 82209907429036952849055752) (lf 3539321) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 101166882275492) (lf 98531217785703672605851654) (lf 991305)) (node (node (lf 47830836387863) (lf 123155503644696) (lf 47830836387863) (lf 47830836387863)) (lf 16040583343) (lf 5704933395) (lf 16711876792)) (node (node (lf 10478164982626875818004) (lf 116560447045686) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 855785096552530070) (lf 66526963769369) (lf 3227927))) (node (node (node (lf 1122313) (lf 3424597) (lf 1122313) (lf 1122313)) (node (lf 12013854883) (lf 125358553464916) (lf 12013854883) (lf 12013854883)) (lf 105015911309487) (lf 123709823844560)) (node (node (lf 82814444134824463330082835) (lf 11543085063) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 102816082665643) (lf 876635) (lf 7315497005)) (node (node (lf 7896026205551422750854) (lf 116558702215196) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 864788446912544912) (lf 12544182333624451366932) (lf 208915598770268)) (node (node (lf 8117414157133615939724) (lf 123157785346106) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12953526425) (lf 1794139) (lf 3244321))) (node (node (node (lf 9887797121270329483268) (lf 3318163) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 99517413499043) (lf 126459138850916) (lf 99517413499043) (lf 99517413499043)) (lf 175926222913568) (lf 59930162274341)) (node (node (lf 46731190542357) (lf 1695751) (lf 46731190542357) (lf 46731190542357)) (lf 95119232770189) (lf 7315628109) (lf 131407076245678)) (node (node (lf 84122774184073) (lf 13892943916) (lf 84122774184073) (lf 84122774184073)) (lf 12550824099) (lf 103367511432038939215151174) (lf 3252619)) (node (node (lf 12819112095) (lf 136352327729216) (lf 12819112095) (lf 12819112095)) (lf 7010609527555859234970) (lf 53332555767885) (lf 3457325))))) (node (node (node (node (node (lf 155655) (lf 3424565) (lf 155655) (lf 155655)) (node (lf 1318945) (lf 1695811) (lf 1318945) (lf 1318945)) (lf 855786745484361882) (lf 68725987057693)) (node (node (lf 112710479126669) (lf 3514795) (lf 112710479126669) (lf 112710479126669)) (node (lf 15369347237) (lf 138553901154406) (lf 15369347237) (lf 15369347237)) (lf 869299194305052832) (lf 129757741858980)) (node (node (lf 46732801187861) (lf 14362001415) (lf 46732801187861) (lf 46732801187861)) (lf 130304812884109) (lf 15906513101) (lf 663601)) (node (node (lf 7969822186296669536392) (lf 126455380754476) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 169328347856932) (lf 119311441748167) (lf 3350935))) (node (node (node (lf 872488965) (lf 3350935) (lf 872488965) (lf 872488965)) (node (lf 88521357631641) (lf 2080835) (lf 88521357631641) (lf 88521357631641)) (lf 139101174472861) (lf 123709890863261)) (node (node (lf 1187857) (lf 3424627) (lf 1187857) (lf 1187857)) (lf 12282355879) (lf 55531042086981) (lf 127008761233574)) (node (node (lf 99516339626117) (lf 98966247473176) (lf 99516339626117) (lf 99516339626117)) (lf 7449600047) (lf 1712209) (lf 8121147495)) (node (node (lf 120409073885339) (lf 126455917625396) (lf 120409073885339) (lf 120409073885339)) (lf 65425170161687) (lf 66526426882121) (lf 3244303))) (node (node (node (lf 13221798021) (lf 3195211) (lf 13221798021) (lf 13221798021)) (node (lf 7084274890716363292816) (lf 15033172047) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 34638576148511) (lf 12913153249393488019486)) (node (node (lf 10805715081) (lf 3391869) (lf 10805715081) (lf 10805715081)) (lf 1400875) (lf 5436416071) (lf 1941613)) (node (node (lf 84023517438318590189256710) (lf 17046896664) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 35737416605713) (lf 14698586323) (lf 8389615707)) (node (node (lf 121506572230805) (lf 136351656640566) (lf 121506572230805) (lf 121506572230805)) (lf 136901614297269) (lf 136904298930391) (lf 3490073))) (node (node (node (lf 84122371432581) (lf 3408215) (lf 84122371432581) (lf 84122371432581)) (node (lf 55528357404707) (lf 123159664394326) (lf 55528357404707) (lf 55528357404707)) (lf 140200551833775) (lf 1859683)) (node (node (lf 12013756563) (lf 12214919222) (lf 12013756563) (lf 12013756563)) (lf 102266259726498) (lf 1794255) (lf 139104127590573)) (node (node (lf 18143619768329) (lf 136349911810076) (lf 18143619768329) (lf 18143619768329)) (lf 3557187603) (lf 121510599237829) (lf 139104060407996)) (node (node (lf 2214846487) (lf 17047175226) (lf 2214846487) (lf 2214846487)) (lf 1531963) (lf 104576584825608357357961242) (lf 3211559)))) (node (node (node (node (lf 9518817198302440767492) (lf 3359031) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 53328528793625) (lf 14228676692) (lf 53328528793625) (lf 53328528793625)) (lf 139101174472891) (lf 105180088500219139439820828)) (node (node (lf 253969) (lf 3457381) (lf 253969) (lf 253969)) (node (lf 99517413499013) (lf 17047715964) (lf 99517413499013) (lf 99517413499013)) (lf 565315) (lf 129757741613220)) (node (node (lf 86321931657363) (lf 15301640199) (lf 86321931657363) (lf 86321931657363)) (lf 8707709976289488486540) (lf 13758931085) (lf 974899)) (node (node (lf 32437673631771) (lf 100067638165556) (lf 32437673631771) (lf 32437673631771)) (lf 169328347742228) (lf 118761685926038) (lf 3547567))) (node (node (node (lf 2483134469) (lf 3473729) (lf 2483134469) (lf 2483134469)) (node (lf 123705863954585) (lf 14227767368) (lf 123705863954585) (lf 123705863954585)) (lf 139100905906333) (lf 139103053717661)) (node (node (lf 5435957261) (lf 3252619) (lf 5435957261) (lf 5435957261)) (lf 127005875364007) (lf 125907840311429) (lf 6913040457)) (node (node (lf 6641530511650192507012) (lf 10201096216) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12819243183) (lf 101553310987325458780586000) (lf 7986798647)) (node (node (lf 981871590655615122) (lf 102266795671606) (lf 981871590655615122) (lf 981871590655615122)) (lf 11437512780695877238806) (lf 66526963769429) (lf 3457297))) (node (node (node (lf 188423) (lf 3342667) (lf 188423) (lf 188423)) (node (lf 2885984291) (lf 16644694136) (lf 2885984291) (lf 2885984291)) (lf 106115691405471) (lf 53332689952801)) (node (node (lf 14027071633) (lf 3506557) (lf 14027071633) (lf 14027071633)) (lf 58826892337187) (lf 4899512329) (lf 59930565189677)) (node (node (lf 100615985504407) (lf 102265050841116) (lf 100615985504407) (lf 100615985504407)) (lf 11879702701) (lf 14698569875) (lf 13946297033705294348346)) (node (node (lf 121508719763613) (lf 12482797626) (lf 121508719763613) (lf 121508719763613)) (lf 12416639129) (lf 123709622493337) (lf 3277083))) (node (node (node (lf 684626317392527492) (lf 3178845) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 55528357404677) (lf 138552827412566) (lf 55528357404677) (lf 55528357404677)) (lf 1581121) (lf 15369789603)) (node (node (lf 15944596496403) (lf 12886007872) (lf 15944596496403) (lf 15944596496403)) (lf 11068262641749675245580) (lf 5436448837) (lf 130307430383788)) (node (node (lf 48929945329673) (lf 100067101294636) (lf 48929945329673) (lf 48929945329673)) (lf 12282405043) (lf 990910679573217476) (lf 17114710206)) (node (node (lf 4228112411) (lf 12885549120) (lf 4228112411) (lf 4228112411)) (lf 11585104751532957843482) (lf 120960977617050) (lf 3244331)))) (node (node (node (node (lf 1597573) (lf 3522871) (lf 1597573) (lf 1597573)) (node (lf 35736342732817) (lf 15033983072) (lf 35736342732817) (lf 35736342732817)) (lf 103916399599773) (lf 123709890977949)) (node (node (lf 1187975) (lf 3285391) (lf 1187975) (lf 1187975)) (lf 1368103) (lf 1614019) (lf 6912794663)) (node (node (lf 117108525670547) (lf 16643981319) (lf 117108525670547) (lf 117108525670547)) (lf 3288719403) (lf 1695823) (lf 811091)) (node (node (lf 10404368998033204142098) (lf 13087703092) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 99517816152213) (lf 1777753) (lf 3227913))) (node (node (node (lf 4630814725) (lf 3178821) (lf 4630814725) (lf 4630814725)) (node (lf 123705863938201) (lf 15435874376) (lf 123705863938201) (lf 123705863938201)) (lf 9298010295745849426076) (lf 9298167940976811344028)) (node (node (lf 3288604689) (lf 3449251) (lf 3288604689) (lf 3288604689)) (lf 11208532105) (lf 1026932878448541828) (lf 991333)) (node (node (lf 1237015) (lf 13892780056) (lf 1237015) (lf 1237015)) (lf 16040452267) (lf 1728595) (lf 206716307161176)) (node (node (lf 51129237069845) (lf 12214403126) (lf 51129237069845) (lf 51129237069845)) (lf 105015642841255) (lf 66526426865689) (lf 3227925))) (node (node (node (lf 1237127) (lf 3227987) (lf 1237127) (lf 1237127)) (node (lf 11208532131) (lf 2080975) (lf 11208532131) (lf 11208532131)) (lf 140200686117047) (lf 12986944727638820388896)) (node (node (lf 1543675923) (lf 10201653272) (lf 1543675923) (lf 1543675923)) (lf 10994736874783114616866) (lf 876623) (lf 7315693613)) (node (node (lf 6715326495144419672198) (lf 10469572636) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11879686289) (lf 51133264076869) (lf 208915598884956)) (node (node (lf 6936696433977169445004) (lf 13893058618) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12416622745) (lf 1008925627905638552) (lf 3490077))) (node (node (node (lf 42334217707533) (lf 3211615) (lf 42334217707533) (lf 42334217707533)) (node (lf 11611185315) (lf 136354475212896) (lf 11611185315) (lf 11611185315)) (lf 175926223028256) (lf 59930162520101)) (node (node (lf 46732801122323) (lf 1597575) (lf 46732801122323) (lf 46732801122323)) (lf 97318390292645) (lf 6241755205) (lf 7449960495)) (node (node (lf 10330573015638421454856) (lf 13087637548) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 12550856883) (lf 990910679573102740) (lf 3187075)) (node (node (lf 6375858207) (lf 123158187999296) (lf 6375858207) (lf 6375858207)) (lf 105015911276699) (lf 53332555816989) (lf 3375405)))) (node (node (node (node (lf 1597587) (lf 3522875) (lf 1597587) (lf 1597587)) (node (lf 53330676293649) (lf 16643981379) (lf 53330676293649) (lf 53330676293649)) (lf 106115557138589) (lf 123709890928845)) (node (node (lf 1433735) (lf 3457393) (lf 1433735) (lf 1433735)) (lf 10847144907794593103878) (lf 1613893) (lf 127008828350631)) (node (node (lf 117108525703317) (lf 2080775) (lf 117108525703317) (lf 117108525703317)) (lf 4228243499) (lf 909391) (lf 1859795)) (node (node (lf 102815008792731) (lf 116560312827956) (lf 102815008792731) (lf 102815008792731)) (lf 828761849185206420) (lf 48934106603545) (lf 3244301))) (node (node (node (lf 10000375941) (lf 3227975) (lf 10000375941) (lf 10000375941)) (node (lf 106113677861009) (lf 14227767375) (lf 106113677861009) (lf 106113677861009)) (lf 35738356244511) (lf 53332690034775)) (node (node (lf 9731940489) (lf 3187075) (lf 9731940489) (lf 9731940489)) (lf 96768164659336) (lf 963883583311200390) (lf 7315742763)) (node (node (lf 47832447000599) (lf 125354526933016) (lf 47832447000599) (lf 47832447000599)) (lf 1450033) (lf 6107619411) (lf 16711876792)) (node (node (lf 10478164982626875768844) (lf 117659958689846) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 828762948696850582) (lf 66526426767385) (lf 3277079))) (node (node (node (lf 13745036271621) (lf 3473749) (lf 13745036271621) (lf 13745036271621)) (node (lf 12013887651) (lf 126458065109076) (lf 12013887651) (lf 12013887651)) (lf 105015911309471) (lf 123709823844512)) (node (node (lf 10134659219) (lf 11543830572) (lf 10134659219) (lf 10134659219)) (lf 102815948431523) (lf 12175328519692063703106) (lf 68726792429645)) (node (node (lf 1253401) (lf 117658213859356) (lf 1253401) (lf 1253401)) (lf 1466419) (lf 12544200348022960848916) (lf 16980476124)) (node (node (lf 8117414155484147122316) (lf 125356808634426) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 16711688377) (lf 6376104027) (lf 3277089))) (node (node (node (lf 9887797121271134789636) (lf 3342687) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 125905692565667) (lf 136354743648356) (lf 125905692565667) (lf 125905692565667)) (lf 106115691421881) (lf 13134568224772871192612)) (node (node (lf 29138736029701) (lf 1105999) (lf 29138736029701) (lf 29138736029701)) (lf 130303739125925) (lf 6241755149) (lf 139654017433774)) (node (node (lf 88520954929289) (lf 116559775957036) (lf 88520954929289) (lf 88520954929289)) (lf 12550824083) (lf 103366625961301253300994070) (lf 3260675)) (node (node (lf 10671579287) (lf 138551351017536) (lf 10671579287) (lf 10671579287)) (lf 855787295844221098) (lf 68725987057749) (lf 3522861))))) (node (node (node (node (node (lf 286727) (lf 3473717) (lf 286727) (lf 286727)) (node (lf 18144022470681) (lf 1597519) (lf 18144022470681) (lf 18144022470681)) (lf 106115557187765) (lf 68725718556749)) (node (node (lf 95118293049477) (lf 3539297) (lf 95118293049477) (lf 95118293049477)) (node (lf 12148056197) (lf 17047535718) (lf 12148056197) (lf 12148056197)) (lf 869299194036617376) (lf 1062975421309026468)) (node (node (lf 46732801122309) (lf 14362402902) (lf 46732801122309) (lf 46732801122309)) (lf 6936768500368374268044) (lf 14027432077) (lf 1657385143260282928)) (node (node (lf 7969822190145161576584) (lf 136350985551916) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 169328347856916) (lf 119311441748119) (lf 3416479))) (node (node (node (lf 1409359877) (lf 3375425) (lf 1409359877) (lf 1409359877)) (node (lf 106113677910173) (lf 2080963) (lf 106113677910173) (lf 106113677910173)) (lf 103915996946589) (lf 139103322218653)) (node (node (lf 1140957193) (lf 3506547) (lf 1140957193) (lf 1140957193)) (lf 15503581351) (lf 97926681079912863791333380) (lf 130857387475110)) (node (node (lf 117108525670533) (lf 100065759117336) (lf 117108525670533) (lf 117108525670533)) (lf 91277957943850287122169894) (lf 6510223437) (lf 8121147479)) (node (node (lf 120409073901723) (lf 136351522422836) (lf 120409073901723) (lf 120409073901723)) (lf 11437260579116744491030) (lf 48934106505241) (lf 3260687))) (node (node (node (lf 7231862348606289805445) (lf 3244363) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8265006124671624741008) (lf 15034081376) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 11732412989545260630046) (lf 12913148743045081579550)) (node (node (lf 11879456905) (lf 3416479) (lf 11879456905) (lf 11879456905)) (lf 32438747504683) (lf 4899528713) (lf 7315742821)) (node (node (lf 84023517546408279781031942) (lf 94568469331996) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 4362477613) (lf 14295916691) (lf 8389615675)) (node (node (lf 121506572230797) (lf 138550679928886) (lf 121506572230797) (lf 121506572230797)) (lf 12953526455) (lf 123709622509721) (lf 3522841))) (node (node (node (lf 9731907717) (lf 3490135) (lf 9731907717) (lf 9731907717)) (node (lf 55528894275619) (lf 125358687682646) (lf 55528894275619) (lf 55528894275619)) (lf 140200551833759) (lf 7181475939)) (node (node (lf 14161240211) (lf 12482723847) (lf 14161240211) (lf 14161240211)) (lf 1417261) (lf 1794243) (lf 130307497500845)) (node (node (lf 48930482233367) (lf 138548935098396) (lf 48930482233367) (lf 48930482233367)) (lf 3959873587) (lf 121510599237781) (lf 2089198)) (node (node (lf 4228128799) (lf 12885450816) (lf 4228128799) (lf 4228128799)) (lf 11584834533905444192282) (lf 14832853203) (lf 3227943)))) (node (node (node (node (lf 1106053) (lf 3408183) (lf 1106053) (lf 1106053)) (node (lf 53330676293663) (lf 14362001475) (lf 53330676293663) (lf 53330676293663)) (lf 103916399665325) (lf 105181121531399715726917660)) (node (node (lf 385041) (lf 3359079) (lf 385041) (lf 385041)) (lf 125906229502117) (lf 581699) (lf 1892455)) (node (node (lf 99516071190675) (lf 15301927012) (lf 99516071190675) (lf 99516071190675)) (lf 8707709974640019669132) (lf 15906611405) (lf 1007715)) (node (node (lf 32437539397651) (lf 102266661453876) (lf 32437539397651) (lf 32437539397651)) (lf 103916265447603) (lf 972895731106496662) (lf 3383707))) (node (node (node (lf 4630618117) (lf 3506497) (lf 4630618117) (lf 4630618117)) (node (lf 123708011454623) (lf 14362001480) (lf 123708011454623) (lf 123708011454623)) (lf 7084401006900703232156) (lf 139103053652125)) (node (node (lf 2214731785) (lf 3375481) (lf 2214731785) (lf 2214731785)) (lf 8486322024707295297670) (lf 125908377182341) (lf 991335)) (node (node (lf 7822122132367603810436) (lf 13087473688) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16040468655) (lf 123709085556881) (lf 7986667575)) (node (node (lf 981886983952629915) (lf 105565330604086) (lf 981886983952629915) (lf 981886983952629915)) (lf 11437512784544503480342) (lf 53332287332377) (lf 3358995))) (node (node (node (lf 319495) (lf 3178833) (lf 319495) (lf 319495)) (node (lf 6644080675) (lf 16912449615) (lf 6644080675) (lf 6644080675)) (lf 140200686117051) (lf 12986944728738600517712)) (node (node (lf 14027202705) (lf 3539325) (lf 14027202705) (lf 14027202705)) (lf 58827831877675) (lf 99135164195684672269221896) (lf 68726792478765)) (node (node (lf 118208171548823) (lf 105563585773596) (lf 118208171548823) (lf 118208171548823)) (lf 106114751783085) (lf 8043744303020015894674) (lf 2072701)) (node (node (lf 121506572181645) (lf 13087752250) (lf 121506572181645) (lf 121506572181645)) (lf 16711622839) (lf 136903762026649) (lf 3326235))) (node (node (node (lf 1155085) (lf 3244381) (lf 1155085) (lf 1155085)) (node (lf 55528894275589) (lf 17047404630) (lf 55528894275589) (lf 55528894275589)) (lf 35738356162593) (lf 15504007331)) (node (node (lf 29138736029715) (lf 548871) (lf 29138736029715) (lf 29138736029715)) (lf 11068532859376786292772) (lf 6241787981) (lf 138554371571884)) (node (node (lf 10330320810210796666888) (lf 102266124582956) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12550840499) (lf 990910679573217428) (lf 17114710206)) (node (node (lf 6375596059) (lf 13893107776) (lf 6375596059) (lf 6375596059)) (lf 11585104749883086422042) (lf 1810525) (lf 3260715)))) (node (node (node (node (lf 1204359) (lf 3359035) (lf 1204359) (lf 1204359)) (node (lf 53330676293661) (lf 15301640259) (lf 53330676293661) (lf 53330676293661)) (lf 139100906021037) (lf 139103053766869)) (node (node (lf 1302673) (lf 3309935) (lf 1302673) (lf 1302673)) (lf 30239724199971) (lf 1630403) (lf 56631493189671)) (node (node (lf 117110136283283) (lf 16644104312) (lf 117110136283283) (lf 117110136283283)) (lf 3288719399) (lf 663631) (lf 811059)) (node (node (lf 10404369013426501156891) (lf 12080185396) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 101716973625493) (lf 53332287348821) (lf 3326217))) (node (node (node (lf 10000343173) (lf 3195205) (lf 10000343173) (lf 10000343173)) (node (lf 106113677893777) (lf 16643981384) (lf 106113677893777) (lf 106113677893777)) (lf 1564735) (lf 9298167940976811278492)) (node (node (lf 5436088337) (lf 3473785) (lf 5436088337) (lf 5436088337)) (lf 11879637129) (lf 1630279) (lf 827465)) (node (node (lf 30238247673875) (lf 116558433779736) (lf 30238247673875) (lf 30238247673875)) (lf 12819226791) (lf 5839167571) (lf 2040024)) (node (node (lf 51129237020685) (lf 12214460470) (lf 51129237020685) (lf 51129237020685)) (lf 100617327796375) (lf 66526963769417) (lf 3162391))) (node (node (node (lf 1368199) (lf 3375445) (lf 1368199) (lf 1368199)) (node (lf 11476967587) (lf 117661971955796) (lf 11476967587) (lf 11476967587)) (lf 140200686117039) (lf 123709890961617)) (node (node (lf 1812111379) (lf 10469212167) (lf 1812111379) (lf 1812111379)) (lf 10994736881380318601250) (lf 745539) (lf 8389501005)) (node (node (lf 7895918115861830975622) (lf 10469629980) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106114751766673) (lf 12544200349672429731908) (lf 1711436586065690716)) (node (node (lf 8117288054694580748428) (lf 116560715481146) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 16711622837) (lf 1117015867454570648) (lf 3522845))) (node (node (node (lf 24740957888517) (lf 3244383) (lf 24740957888517) (lf 24740957888517)) (node (lf 12148056227) (lf 138553498501216) (lf 12148056227) (lf 12148056227)) (lf 1441187619047604256) (lf 55531981545509)) (node (node (lf 15944596496389) (lf 589831) (lf 15944596496389) (lf 15944596496389)) (lf 97318390292621) (lf 7315497029) (lf 13503516619794991923246)) (node (node (lf 10330573015638421438472) (lf 11543314476) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 12282388643) (lf 1761367) (lf 3195139)) (node (node (lf 10805829787) (lf 125357211287616) (lf 10805829787) (lf 10805829787)) (lf 105015911211163) (lf 68725718605909) (lf 3391789)))) (node (node (node (node (lf 1597603) (lf 3244351) (lf 1597603) (lf 1597603)) (node (lf 87045020344130017658339344) (lf 16644595832) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 139101174472885) (lf 139103322218709)) (node (node (lf 1433759) (lf 3482023) (lf 1433759) (lf 1433759)) (lf 11745419427) (lf 46734412161093) (lf 131407143297191)) (node (node (lf 99516071190661) (lf 2080903) (lf 99516071190661) (lf 99516071190661)) (lf 7449468971) (lf 1712335) (lf 1859763)) (node (node (lf 120407194837147) (lf 117659824472116) (lf 120407194837147) (lf 120407194837147)) (lf 846776247694688404) (lf 53332287348809) (lf 3326221))) (node (node (node (lf 13221601413) (lf 3424585) (lf 13221601413) (lf 13221601413)) (node (lf 123705863905425) (lf 14228774996) (lf 123705863905425) (lf 123705863905425)) (lf 35738356211759) (lf 53332690001951)) (node (node (lf 10805715085) (lf 3219847) (lf 10805715085) (lf 10805715085)) (lf 101166211170440) (lf 1035941177349128326) (lf 7449960491)) (node (node (lf 47832446984211) (lf 126454038577176) (lf 47832446984211) (lf 47832446984211)) (lf 35737416622125) (lf 5839151123) (lf 16711876792)) (node (node (lf 88521223397525) (lf 123157516910646) (lf 88521223397525) (lf 88521223397525)) (lf 855785096552431766) (lf 123709622509781) (lf 3375385))) (node (node (node (lf 40133852209157) (lf 3490133) (lf 40133852209157) (lf 40133852209157)) (node (lf 8338730055520019054755) (lf 136353669906516) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 140200551866551) (lf 123709823778976)) (node (node (lf 10403094675) (lf 12080021511) (lf 10403094675) (lf 10403094675)) (lf 102816082649251) (lf 1695949) (lf 68726792429613)) (node (node (lf 18143619768341) (lf 123155772080156) (lf 18143619768341) (lf 18143619768341)) (lf 3691421747) (lf 12544200349672429617172) (lf 16980476092)) (node (node (lf 8117414157133615890572) (lf 126456320278586) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 136902151184537) (lf 6241869851) (lf 3178789))) (node (node (node (lf 86321394720901) (lf 3408225) (lf 86321394720901) (lf 86321394720901)) (node (lf 125906229436579) (lf 138553766936676) (lf 125906229436579) (lf 125906229436579)) (lf 7121298999747529801888) (lf 130307497681093)) (node (node (lf 46730922074117) (lf 1695879) (lf 46730922074117) (lf 46730922074117)) (lf 130303739125901) (lf 7315496973) (lf 7449747505)) (node (node (lf 88520954912905) (lf 117659287601196) (lf 88520954912905) (lf 88520954912905)) (lf 6863008549520194945170) (lf 103367511432038939215151126) (lf 3285391)) (node (node (lf 12819095707) (lf 17047224384) (lf 12819095707) (lf 12819095707)) (lf 855787295844221082) (lf 53332555767837) (lf 3457327))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10e4547c34708e5 0x2a4e4f089871523 0x194254ac6b51381 0x195254bc5f50c7a) (w 0xeaa301c5270c06 0x18fc220857f0e32 0x168c2c04a998282 0x1cf254dc72f027a)) (q (w 0x8ec2424a9d87ae 0x8a40514a9f8842 0xfdc1864aa18472 0x231c4014aa3882a) (w 0x22c2553c8b1154b 0x1d4a554c8c5118e 0x1e244024aab8e8e 0x2abe20f875e955b))) (q (q (w 0x211a558c61f0eb9 0x3426e8779115a 0x2ad6075839e9567 0x2ade04b809908d1) (w 0x2ae6309862309d1 0x10ba55dc8c710b1 0xeaa55ec45508be 0x20c255fc593026a)) (q (w 0x21842388ac18f1a 0x2b161af83869587 0x2b1e02d833d0579 0xe12564c5490b25) (w 0x227c4464acb86c2 0x1de2566c807111b 0x2b3e006877b8ef6 0x24c3bb88bf0f45)))) (q (q (q (w 0x22d44154ad1801a 0x11d456ac8b315a7 0x2b66468880c95af 0x23444474adb904e) (w 0x2b761eb8738911f 0x1ce256fc54d0e45 0xf4c2404ae1878a 0x2b962e7873a95c7)) (q (w 0x231c4624ae787a2 0x1d54575c82915d3 0x2bac23a4aed88ea 0x2bb610d8aec95df) (w 0xc44186825705c9 0x2bce1b0838695e3 0x232257ac78b10bd 0x1d641c38af7955a))) (q (q (w 0x28ba57dc36115f3 0xba42394afd8b92 0x20ac57fc3e90ea6 0x1e1c3c48817118a) (w 0x1e3445d4b018f1e 0x8bc12180a29607 0x2c161358384845f 0x1eaa583c6050ca1)) (q (w 0xc423c2c0930f0a 0x4a41cf47ab8106 0x1e8445e87909613 0x5d23c8c09300c6) (w 0x228438d4b0b80b6 0x2c3e11f80a2961b 0x15ba588c6090ea9 0x2022589c1110a8e))))) (q (q (q (q (w 0x23444614b1595ea 0x1c6c3aa88a1162f 0x2c6622a876a9143 0x1f0258dc6c50ea5) (w 0x2c7e4018b1d918e 0x150c2c54b2182e6 0x2c963c6880a9647 0x22ca593c5a9145d)) (q (w 0x1cd445788b11602 0x189430a84e89603 0x2cae2a287229653 0x1632596c8b51021) (w 0x3840aa4b2f8a86 0x19ac3514b3183fa 0x2cd645a88b29667 0xfaa59bc36d0775))) (q (q (w 0x85c3284b398316 0x1e3440a4b3b8bfe 0xdcc08b839a902b 0x2cfe5748898967b) (w 0x11ea5a0c5430b1d 0x22144414b439052 0x11ea5a2c82f1107 0x187c2b74b4795d6)) (q (w 0x2d2e21b876a9693 0x15ba5a6c62d0ec1 0x2d462e58b4f8c42 0x1a225a9c66d0e45) (w 0x55a5aac71d0ac2 0x2d5e1dc83bd0402 0x21125acc50f0ddd 0x24c26e87a3117e)))) (q (q (q (w 0x203446887be96b7 0x1d825afc17116bb 0x170439d45678ace 0x2d8e336868896c3) (w 0x1d823dbc8bd0f6d 0x22543f74b65883e 0x23a401047ef8f9a 0x22d44454b67939e)) (q (w 0x2da62a380e89117 0x2dae1f083db13f5 0x269a5b6c59b0e69 0x825b7c3e107aa) (w 0xa044c14a0d941a 0x2dce372876496e3 0x1faa5bacabb1161 0x2a9441447eb917e))) (q (q (w 0x2de6372875e96ef 0xd4c14083d30571 0x2df645a87f896f7 0x2dfe1b9810f0735) (w 0x1fda5becb7d1009 0x2e0641487f7918e 0x1d6a3e4c8bf0f91 0x21fc32a4b838c12)) (q (w 0x14dc2ad4b858f0e 0x15ba5c4c59b170f 0x113c3b54b8b8a8a 0x2e3e13b8398971b) (w 0x22225c8c2c50805 0xd440514889918e 0x1fee44f87fa9727 0xb023ebc78d0fad)))))) (q (q (q (q (q (w 0xddc1de4b95854a 0x7ec0514b978542 0x23325cdc32d1733 0x11441df4b9d910a) (w 0x11340514b9f854a 0x2e861af83a8889b 0x217c3c588090719 0x11543b44ba38ab6)) (q (w 0x2e9e1af8388974b 0x1d525d4c2810585 0x2eb62ae8bab8e22 0x18245d7c7470ea9) (w 0x200c3c38b429763 0x29e25d9c38d1687 0x10a41cc4bb58ed6 0x2ee615482be976f))) (q (q (w 0x2eee28585090eb9 0x1f425dec66b0d11 0x9ec5db47d1918e 0x2f063728684977f) (w 0x28a5e1c66b0d05 0xdec0104bc58666 0xa141614bc786fa 0x2f2e16e83089793)) (q (w 0x156a5e6c3e10e7d 0xa940514bcf962a 0x2f4e2fe865497a3 0x2f5616082550585) (w 0x2f5e22b84590145 0x2f6605182db0801 0x1cd25edc7290e69 0x10943b04bdd8b42)))) (q (q (q (w 0x1cd25f0c62d17bf 0x11ec418c8311606 0x2f8e38e856e9607 0x189c5f2c42b0ec1) (w 0x2fa6313876097cf 0x1d825f5c45f0775 0x2fbe3168bed8832 0x28a5f8c5ef0ec1)) (q (w 0x7ec5e24bf3869a 0x7dc5e2c3ff0806 0x2fde1a8848097eb 0x1cd2225c44b0899) (w 0x1c3439a444d8b5a 0x148c3b68a5497f3 0x2fee2a1856e8edb 0x100a5fec11d0c5a))) (q (q (w 0x205c1f54bff85ba 0x9d415c478f8f1e 0x300e0ce80a29803 0x30163c388b10e69) (w 0x10dc603c76b13fd 0x302e38587349813 0x28a606c45f13fd 0xe2a607c46108c6)) (q (w 0x7ec5da4c1186c2 0x1ca45814bb5845a 0x1e1c42c855a9827 0x11ec58188290e16) (w 0x3056144839c8f0f 0xff23eac78b0fa9 0x103c1ff4c1788b6 0xd9c21c83ea9833))))) (q (q (q (q (w 0x211642284dc9837 0x1a121fdc2dd07f5 0xb6c6014c1d8cda 0x305e16d8c169807) (w 0x11760ce845d07fd 0x1d5260fcc170146 0xb741fe4c218e26 0x30961a98c009847)) (q (w 0x1e2c464885f1759 0x1e2640288090f12 0x23243c5c8b510b5 0x1d54575847690bf) (w 0x156a5d6c7470872 0x4042d983870e32 0x30a629b857e984f 0x2322615c1ff0355))) (q (q (w 0x2bdc3a94c2d916a 0x30c645f8776985f 0x1dd63ba884309b9 0x210e065832f0145) (w 0x1a12619c1210ae1 0x15142b64c3584f2 0x2c5e58b8816986f 0x162a61cc14d0145)) (q (w 0x12bc3444c3b8a92 0x255261fc28b187b 0x150c3914c418d76 0x31162a285729887) (w 0x4243b988bd0f61 0x32c05147b1801a 0x31265548752988f 0x111c3d388951041)))) (q (q (q (w 0xf6c2434c4b8126 0x13a2626c23d06b2 0x23444314c4f8a1e 0x3146080838c90c7) (w 0xe12622c6171889 0x2d1c3a94c53954e 0x1c3c3a94c558436 0x13402783ac98af)) (q (w 0x1d4c575847298b3 0x31763a3843918b7 0x3172553caa7070d 0xef262fc3470db2) (w 0x8b45874c6182a2 0x142c01d84b2845b 0xa2c15f86850d12 0x19ac61a4b0f987e))) (q (q (w 0x31962e4873698c7 0x11c4569cad30f85 0x2ae43ae4c6782e2 0x31ae44287c498d3) (w 0x9641724c6d9172 0x2241884c6f8662 0x13743bf884898e3 0x1a2a424c8710eff)) (q (w 0xa841dc4c738952 0x5f60be82b898eb 0x156a553caa70e69 0x3ac0ef4c778202) (w 0x31ee3928a8698f3 0xeea63ec5c90e75 0xd1c23d4c7f82a2 0x320e250855e9903))))))) (q (q (q (q (q (q (w 0x320a642c4a1170d 0x320e08285ff0b56 0x321e2d7821b02e1 0x163a644c64b02e1) (w 0x2c7442c4c8b82a2 0x32361088474963b 0x2722423c84709b9 0x54c1de4c8f8e52)) (q (w 0x324e29486549923 0xe7a64acb450ca9 0xf4c1cc4c97851e 0xaa41dc4c998512) (w 0xca619482e29937 0x2b9264ec1290735 0xf7c5724c9f87c2 0x1e8e3d180929943))) (q (q (w 0x1f0a3c6c78d0f8d 0x1b443a947c3916a 0x2e765ce87c48f8f 0x328e1ab834f0145) (w 0x329609e872f0755 0x1cea5abc2a116ad 0x217c2ac4ca78b8a 0x164a655c7591953)) (q (w 0x1c642ac4cad826a 0x2164658c389195f 0x4dc5684cb39006 0xd7c1c24cb58272) (w 0x32e63888558996f 0x11c465dcadb1949 0x156265ec43906ce 0x10441cc4cbf8bfa)))) (q (q (q (w 0x46408680209983 0x331608081769987 0x5da663c41d0741 0x217c3aa4cc981f2) (w 0x152c0744ccb997e 0x333e56b8734999b 0x2e62602cc051189 0x2e661de83bb066e)) (q (w 0xe1a668c6170bd9 0x20241c34cd381f2 0x3e43e2c7c5110a 0x2ae43b04cc99992) (w 0xeb255cca2714aa 0x1f140bb4cd586be 0x3366569847a99af 0xf1459b4cdb82ea))) (q (q (w 0xdbc207839e966f 0x16bc0808cd699bb 0x338656d847499bf 0x2c7c0b74ce3994a) (w 0x213426e4ce5870e 0x33a61e983a099cf 0x1d1c675c6050ea9 0x15d42a185d699db)) (q (w 0x32bc5534cef8ae6 0x22c44638859020a 0x22046494cf18e6a 0x33d658a855899e7) (w 0xf3c39c4cf7870e 0x150c2e0858c99f3 0x2e165c288c499f7 0x272267ec3dd0e71))))) (q (q (q (q (w 0x26aa67fca6f0e5e 0xf5c1d04d0195ba 0x4f41af8ce49a07 0xd7c07c8ce49a0b) (w 0x2e7e1e38b9e9a0f 0x155a684c66f0e45 0x22b43ca4b7596ea 0x342e3938bdc8f2b)) (q (w 0x34360808105043d 0x1d6a687c3170751 0x22b441c4d118bfa 0x22f43b9800c9073) (w 0x20c11881de9a27 0x345e0d081d89a2b 0xa0c5d3802101d6 0x97a68cc26104ea))) (q (q (w 0xb741834d1b85ba 0xa2c3424d1d84ea 0x348609a858c9a3f 0x3082691c45f0ed5) (w 0x1d52692c70d180a 0x1c24693c805185a 0x34a66928aa7070e 0x34ae38c870b154d)) (q (w 0xe1a696cc050ea9 0x1c2c67b4d279a4e 0x4046944d2f8e1a 0x17bc699c5b51a63) (w 0x34de15483be9a6b 0x18d631d84e30c69 0x53c4588b6d14c9 0x2ebc4628203118e)))) (q (q (q (w 0x102c0e480a313b6 0x3134243848306a2 0x8cc523890b0bde 0xf6c3a785510c6a) (w 0x1d641758cb68393 0x206c464880107d2 0x204440688b511a2 0x7440c081350756)) (q (w 0x1d1c1ac806b0912 0x115c22c89db0146 0xd7c0e48437089e 0xf6c58c89bf0e52) (w 0x8cc523890b0bde 0x7263a785510c6a 0x24ea31dc66b0d41 0x72669a89f50392))) (q (q (w 0x232439a87090ea9 0x201446388b51162 0x200e69283851006 0x201615386f90d45) (w 0x18c2408caa90eb5 0x1602692c4e109ce 0x16b44014d398a6e 0x28ca69dc5ef0392)) (q (w 0x155a69ec26b0d76 0x35063aa8d3f8e22 0x22d446388c910b2 0x1d6a6a1c8b31162) (w 0x302c2ab4d458db2 0x1d6c46488b510b6 0x1a3424e8d430db2 0x16b469d82611a7a)))))) (q (q (q (q (q (w 0xb9c5ac85ef0392 0x1aec4f541c98e9e 0x154029818090b7 0x116421a80a303a2) (w 0x121c244844f08ae 0x1ac0684d3b87b6 0x1cd45548bae9a7b 0x198439485951553)) (q (w 0x34f469d89b913aa 0x1224227843503a6 0xe0412083db090e 0x27aa0e9c5ef0e9e) (w 0x231c45887350b62 0x1b64394875b118a 0x165433048c5935e 0x351e35d88f89a77))) (q (q (w 0x1b646a4cc050eb5 0x353643188ae9a97 0x352a6a7cbd70ed5 0x353c4dc8d518e52) (w 0x74c1ac8d3b1a8e 0xb9c2f788c50482 0x8ec62041d38392 0x202c1c38661020a)) (q (w 0x352c46785951066 0x1b64394835f0eb6 0x17bc0e9892b124e 0x14ca0e9c1c91a6a) (w 0x231628185338a3e 0x62422781d10869 0xd640358c4d0912 0x195c32c83db118a)))) (q (q (q (w 0x1d3c1c089eb0caf 0x34d42d8893105ce 0x26ba32cc1d30392 0xe0432b48c59aa2) (w 0x17bc46282e70e9e 0x195c6a889268caf 0x34d42f781d30cb2 0x119c05141c98392)) (q (w 0x2c6442d41d388ca 0x19661ac8b928caf 0x28a0e4c6570391 0x28a32bc45308a2) (w 0x1aec51d48c58402 0x1abc35d8a349727 0x7260e48b92946b 0x34d611982410c69))) (q (q (w 0xeec1dc814d17a1 0x34ee29b855897a3 0x352e24e80eb0ab9 0x1a1e142866b0d0d) (w 0x1a326a7c2851779 0x52c2c64d518d8a 0x355638887509aa7 0x14dc2cd8b750e69)) (q (w 0x355e1af8c5296eb 0x25326acc3db0911 0x12124e7c9cf1652 0x35762048d5b889e) (w 0x34428880830c71 0x34a42da89449abf 0x358e04181d49ac3 0x359639387291379))))) (q (q (q (q (w 0x359e26f84e50c61 0x2f1a6b4c5e907fd 0x17a46b481d5010e 0x754601830c9ad7) (w 0x18d46b586310a22 0x2eba6b6cd671a4a 0x143c3184c2d985a 0x349431a8d6b1ada)) (q (w 0x845e383fa9adb 0x35b408681c50232 0x24ea0e2cd250c6a 0x1d421fdc5ad0b6a) (w 0x98438883110d8a 0x3ac0e78cb30ab2 0x22cc45a88c90bde 0x73e45888c710b2))) (q (q (w 0x35b40e1822717b1 0x2f6631a84211ace 0x247a0e7c1cf0e69 0x22543d34d6d889e) (w 0xbdc66181d48f4f 0x330e0ce840105ba 0x18c42878aa315e1 0x20c0e781d50bd2)) (q (w 0x108404c823706ae 0x2bc63a785510c6a 0x137e26f84e50c71 0x13962278a550895) (w 0x13a23f0c8bf0fc1 0x25326b7c8f511fe 0x1cd467888b3185a 0x31040828af2985b)))) (q (q (q (w 0x2ebc46788331016 0x330e5138cc29ae3 0x349a6b9c8f51651 0x540984d27820a) (w 0xbdc59481d5003a 0x28c225819d0802 0xd5c1a784210476 0x26cc4dc8b2885ef)) (q (w 0x4145c68d609aeb 0x1a326b0c5b51242 0x9846ab4d77850a 0x1e8445e87d89aaf) (w 0x87e049821f0fb3 0x15446b38af10895 0xb741864af18e9e 0x357c032850f0042))) (q (q (w 0x18c40ea85030342 0x2bc40e28d6b0106 0x10840e78d351a4a 0x7163a785510c6a) (w 0x18d42108d6d0909 0x7142a8874f1a6a 0x16c42d68a30838b 0x71642d81c51abf)) (q (w 0x143c63882830041 0x75431881a11a3a 0x2f6411b80831ad6 0x10840e78d2515e2) (w 0x73e3a785510c6a 0x32fc29b8591120d 0x16448588d50202 0x7142ec81cf00aa)))))))) (q (q (q (q (q (q (q (w 0x216442d85510e66 0x357c39a88b1118e 0x35620e2c85b06a6 0x1f6404941cf8842) (w 0x2bc635d89d08fb3 0x22d44648baf038a 0x17bc6af87351166 0x2f6635d89b4838b)) (q (w 0x7160e28d6b8e52 0x25da6b6c2950581 0x7140e48d798d76 0x29545138b28838b) (w 0x1d3c2a88d351ab6 0x112c6614d5b8812 0x1d3c2a88d350146 0x29541ab834f0812))) (q (q (w 0x25a21a7cb8d1ab6 0x1ca4678834f171a 0x2ca446c434f8bde 0x33c41a788f511fe) (w 0x273a1a7c5ef0e52 0x216c0e2834f13aa 0x22d44648baf19e2 0x17bc39487351166)) (q (w 0x28ac5018b28869f 0x16c45c68a3a91eb 0x27445948d7091ff 0x16c45158a0311fe) (w 0x216c0e285ef069e 0x23fe0828d28869f 0x16c42f78d751296 0xd3e0e2834f136a)))) (q (q (q (w 0x258247ac6bb11e9 0x157c24e84a11aa2 0x404659826110b2 0x156438887510bde) (w 0x231c08088c910b2 0x22c44908955116a 0x358439a8cf11166 0x71442d88f50e52)) (q (w 0x27424e7c5ef069e 0x35c44e78c2d0b62 0x7142f7872911ea 0x249c2d88d30838b) (w 0x17bc1a781c5136a 0x307a0e2c1c91af2 0xe221a7c41506ea 0x1cd4386870b19ea))) (q (q (w 0x23d665988c71162 0x17a462749cf8202 0x3ac13081d50622 0x8dc0418d291006) (w 0x359c69285ef0cae 0x200e210874f0aa2 0x357c40183c70901 0x200e42d8421038a)) (q (w 0xf1c48f8455077d 0x714401805500ae 0x1a7c2c9480390b6 0x307e1e484829457) (w 0x200e42d83531005 0x2ca2185c2610615 0x2ca640189e913de 0x30b6224845513c9))))) (q (q (q (q (w 0x195a627c3c90911 0x20c627893511aa 0x62c075810103aa 0x205c40583eb15e6) (w 0x230c46788d11066 0x30b41b08747175e 0x10dc210823b0bde 0x295432b4a9f953e)) (q (w 0x120c616c455123e 0x108411d8a9f06ae 0xbdc3b589e4989f 0x313c1e485510702) (w 0x35cc54f8357185a 0x313e0a8859085ef 0xd5c616876d05ed 0x8ec60f42f7953e))) (q (q (w 0x4043b589448edb 0x233c419880b15e6 0xbdc2f7876d175e 0x108454f8357185a) (w 0xbde0e288031652 0x349a3b6cc0d0389 0x1db44e583610e8e 0x1db617b894f0bde)) (q (w 0x301a401cca90ea9 0x11545c9476d8eda 0x2ca66b889e4953f 0x34d41e48a9f090d) (w 0x2ca254fc74f0aa2 0x301e2f784550892 0x303602a80570781 0x121260fcd331289)))) (q (q (q (w 0xc3416d8c0d045e 0x35a431c850f0a22 0x137c31a840906ea 0x137e603874f0aa2) (w 0x24a408285b51a51 0x137c31acd71129a 0x273a26fca9f0bde 0x144418646398b6a)) (q (w 0x32bc1c349cf8a1e 0x231c4058859153f 0x301e45d88b11066 0x30361e484090905) (w 0x30343b585ef1651 0x137c69a8357185a 0x307a26fc5510e9e 0x18d426f85ef171a))) (q (q (w 0x17bc17b876d09be 0x2c644c542f7838a 0x7240e282f712e2 0x7262ca865c838b) (w 0x10540ed83f7060d 0x343bd87ca85ef 0x7ac08384df832a 0x2bcc1c2824d01b2)) (q (w 0x202c1d583e907d6 0x2344419880d102e 0x1d1c1af88af1176 0x17f42d68aa88c6b) (w 0x76c60183068edb 0x2f1c1fe477b882a 0xc2a17fc08705fe 0x1d4c1c282c50d8a)))))) (q (q (q (q (q (w 0x2324405818b07de 0x22d441981d7102e 0x22cc45d80eb11a2 0x1ca439a8aa7115e) (w 0xfba185c74706be 0x137422286c1032a 0x205c2fb86070c6a 0x21343a388af11a2)) (q (w 0x22b43e58783104a 0xe14127800d0ef2 0x2bcc07a810706be 0x18d645d88331016) (w 0x18d43bcc8d11619 0x2a9c55488af0aa6 0x1d1c1af87290e6a 0x21360d083fe8c6b))) (q (q (w 0xb740438021178e 0x22ce20a83090622 0x13a401b850501a1 0x76c0d281a10262) (w 0x1dee20a877b03be 0x1f7a17fc41505fd 0x341388773117a 0x1040d081308ee7)) (q (w 0x20c17b81df03b6 0x22cc17f877a85ef 0x1dee336825e85ff 0x23d2459c0cb1735) (w 0x205a47ac5fd0b5a 0x20cc40e4b0d91a2 0x73e0e7885a903b 0x1d42594c26111e9)))) (q (q (q (w 0x2e6e2fe85ad180a 0x294c512863513c9 0x108417b844a978f 0xe0468c82fe85ef) (w 0xc243628b9a8897 0x98405182db0e22 0x18e42ac8083033a 0x17f408081df03b2)) (q (w 0x5450a892f0262 0x202c42c844b003a 0x22ec4588833118e 0x15441c087290e6a) (w 0x404594444b87f6 0x26cc49389bf05fe 0xbdc22585510702 0xbfe21085510702))) (q (q (w 0xc1a225c0670571 0x9840098b2985ca 0x37c4ed88f50262 0x76c0ef830b01d6) (w 0xe045eb84570106 0x2f1c1fd84210aa2 0x22bc468880d18b2 0x6cc394835f0e6a)) (q (w 0x216c0e782ff07f6 0x34bc554430b838a 0x26fc4d681010bfa 0x121247ac3fb124e) (w 0x71417f88f50616 0xbfe0e7885b0842 0x15441c082f70909 0x73c42d8421038a))))) (q (q (q (q (w 0x203462c8bc685ef 0x1ca439a88af11a2 0x7260d981c906be 0x4c400982831651) (w 0x20c0ed81df01be 0x7245eb84570617 0x72621085510702 0x12123bbc7770019)) (q (w 0x216c21081c50392 0x72617b82ff039e 0xfac041818b03b5 0x121440b843717ae) (w 0x2bcc4e4880111a2 0x26b408083610e8e 0x71417b81c9124e 0x7260e7885b0842))) (q (q (w 0x6840ec80dd0b25 0xc4416e80870042 0x2e6c52186c50612 0x32fc29a87110a6e) (w 0x231c42c85211412 0xbde13087351162 0x2e9c17b865f148d 0x22ec4ea88331016)) (q (w 0x16d408087350c6a 0x28144dc89350e52 0x72428f851511f6 0x216c21081b3038a) (w 0x112424241c9839e 0x72442d842105ef 0x1144185865685ff 0xe0417f84850842)))) (q (q (q (w 0x216c21081c50aa2 0x29520e7c1c9039e 0x7240e78523174a 0x182467841c990b6) (w 0x216c2048d58839f 0xc2e3048d2685ff 0x1c3438487291296 0x3461887b88893)) (q (w 0x14563d3809288a3 0x18d629b813d0afd 0x35740e781c912d1 0x73e0e4844910b6) (w 0x16d449086091ac1 0xbfc0e4885b039e 0xbfe30488fe839f 0x216c20482f7039d))) (q (q (w 0xbde17f8c40839f 0x18246b8865d13b5 0xbdc2ca85ad1882 0x112665c875485ef) (w 0x7140e481cf05ed 0x73e02a8b308393 0x12fa17bc33505c1 0x125c25e44bf892e)) (q (w 0x1bf629186fc897b 0x12c225ac4950969 0x12642a744b1892a 0xabe02b82ae8a9f) (w 0x56237dc5230df5 0x1540aa415980aa 0x56e02a815a82ab 0x14c20abc05502ad))))))) (q (q (q (q (q (q (w 0x14c036451f8a3e 0x12ce24a84b280db 0x210a298c371177d 0x117c3b847a78a46) (w 0x51602681449017 0x19120a3c04d028d 0x145c29646458a36 0x12ee02884ba8a5b)) (q (w 0x190a031c04b00c5 0x146c32046438a36 0x191e28d86468c83 0x129a28ec51d0ded) (w 0x12442a044a7891a 0xa76027829c8a83 0x305a0a1c04d0285 0x151466846f786ea))) (q (q (w 0x205e3938b6c901b 0x3312421c49b18d1 0x119c3b548598b6a 0x18d62ce863491eb) (w 0x2fd23c8c04b0f21 0x1cbc54c40a18142 0x23fe00a8b0e91f7 0x2f4249ac04d1969)) (q (w 0x1e0c0064a05879a 0x1df63be800c8f07 0x24a006c7810019 0x1e8404947818f4a) (w 0x24e3d480928f43 0x36a05dc7ad0175 0x1ffc19340db8f5e 0x137642584dc864f)))) (q (q (q (w 0x17922a0c8550a81 0x224436145e590d6 0x1e96451871a8d87 0x1c6a3d4c8a50e35) (w 0x229c38d47ad9152 0x1cc645587308e37 0x36a3a6c8c10e99 0x234436140db91a2)) (q (w 0x1ebe44f889c8d87 0xc9a05dc89f0175 0x22144204327913e 0x210644288668fff) (w 0x20622f2c8850bc9 0x231c3d24819918e 0x20fe45a883e8f4b 0x1ff23d4c8b50f51))) (q (q (w 0x22f443947fd9066 0x1e8645e87a09067 0x1eca3cdc8bf0f35 0x22fc41b47b3917e) (w 0x1dde45f8776906f 0x20f2422c8bf1089 0x22b43da483d915a 0x1eee45687ba8f6b)) (q (w 0x1f9a3f1c8ad0fc5 0x22b42a047e7915a 0x1cc645687308a83 0x323bec8950ef9) (w 0x21ec049400d90f6 0x137643d84dc8127 0x1e7a3cbc8250f2d 0x20943e7479f904a))))) (q (q (q (q (w 0x1fce41287f28f9f 0x1e0a411c8251045 0x126c0104783904a 0x125624a80208937) (w 0x82270c4e10041 0x122c01044998932 0x125e24b80208917 0x82273c4e70041)) (q (w 0x281c010482591e2 0x215650180209097 0x82433c9750041 0x2864010486b944e) (w 0x21ee4a9802090e7 0x82442ca1b0041 0x265401048919422 0x22764f48020912b))) (q (q (w 0x8244fc9b30041 0x24bc01048a3943e 0x229e5118020914b 0x13a2010ca150041) (w 0x54274401d803a 0x7e00f84e8802b 0x12ee28c848f0975 0x12f225fc521097d)) (q (w 0x23cc24544bd8a42 0x125e02c84968917 0x212a274c0491049 0x23e442a452191fa) (w 0x212e46e8866904b 0x21ca42ac91f10d5 0x236443d4867921e 0x21ce489888490d7)))) (q (q (q (w 0x283243dc9071121 0x238444a48859206 0x2256476889c9123 0x228a44ec8e5113d) (w 0x2354452489f922e 0x229648d88a69147 0x18d2010c90b0041 0x26c05046358e5e)) (q (w 0x211c36e82708143 0x1b766898acf0fbe 0xdec453c4950ae5 0x7444248a98e42) (w 0x6a60d484e69157 0x139c0d4837d0805 0x22d61af83aa915b 0x100a45ec7210ae5))) (q (q (w 0x22b62f488ad06f6 0x17e43058743108d 0x2da245fc75b0ea6 0x19c06848c186fa) (w 0x143c2858572918f 0xd8c1b28ace91a3 0xdf41bd84e691b3 0xdd422f840491bb)) (q (w 0x16ec2db893091db 0x24ec2de8a3091e3 0x16f449c48f191e2 0x2c9c49845a58b4a) (w 0x2a9440745a58b4a 0xd7c45a838711e7 0x842dd88a291f3 0x26fc2dd89269207)))))) (q (q (q (q (q (w 0x228c2d4887a921f 0xd4c1ed847e925f 0x25d62a285ec92a7 0x2656245852115a1) (w 0x1eaa4d9c78510f9 0x1b245ad47ab882a 0x242456849e98686 0xc1a501ca13148a)) (q (w 0x3592503c4150106 0x3840ad4a09965e 0x2b4c0bb4a0d83fa 0x1a1428584b29423) (w 0x28663358a158d12 0x227a50dc4a30abd 0x32f250fc01f003a 0x2d2c6524a238436))) (q (q (w 0x22ae00f88aa944f 0x290e00f801d10d5 0x291e00f801d16cd 0x2a6600e801f1095) (w 0x77c0ed81130361 0x343f882d49553 0x2c3e2938b5a801b 0x2c9e1b981130735)) (q (w 0x77a597c42d0ec1 0x1fbc16a4b31824a 0x4041c347ef832a 0x494089889e96db) (w 0x7400a8894974b 0x544484bbf803e 0x15625e3c01f003a 0x1adc4fb4bd18a76)))) (q (q (q (w 0x5454c4bf593d6 0x300e2e2865c9533 0x25a2606c76b1315 0x4dc06d4c178ed6) (w 0x5450f4c1f8a76 0x30c6362875c943f 0x1562523c015148d 0x31ac57a86351912)) (q (w 0x16bc400880910c6 0x12ea634c13d0a6e 0x197a644c781107a 0x17ec6734ca98a4a) (w 0xf2c39c4caf8be2 0x1a9419c86fc9967 0xdb41cc4cb58d42 0x19ac3424cc3878a))) (q (q (w 0x3ec2ff8558998b 0x218c3df4cd18b5e 0x5400e889c9a33 0x257a4dcc9b9003e) (w 0x1d9a692c21b0422 0x266c5e34d278de2 0x11d25e3c6e31337 0x2d0c5794d3196ee)) (q (w 0x34d635b89d09a67 0x12c0b94d5193ba 0x2bd463b4d59809a 0x545214d5b9012) (w 0x27be4f78bbe9487 0x122424184531945 0x5445543cb8796 0x2efe5bb83849157))))) (q (q (q (q (w 0x15626aec33b0df9 0x4c26afc5390be2 0x2c645454d6181be 0x2db26b8c9c51acf) (w 0x1b4c4234d7386c2 0x35ee14683a09aeb 0x35f624884930ef1 0x1562111c7d90445)) (q (w 0x5c26bfc5390bba 0x11d26c0c20b03e6 0x156a6c1c20b087a 0x183a6c2c491091a) (w 0x14dc5c4855909ea 0x145443688790c82 0x183a320cd7f0f42 0x156a436c77f10e2))) (q (q (w 0x21145c4c55909ea 0x145c28d86529aff 0x126424d87229b0f 0x13402581749b13) (w 0x35f41b389b09b17 0x363e5c4886c9b1b 0x364613d8c71003d 0x2d9a6c9c21708e9)) (q (w 0x23644234d95824a 0x366621b87689b2f 0x12226cdc7291319 0x1dac5294d9d8182) (w 0x1c9c6144d9f886e 0x22ae51f88aa9853 0x229251fc21b08e9 0x294400f8015003a)))) (q (q (q (w 0x368e22a83ba9b43 0x11d26d2c4450755 0x2e246734da78416 0x36a638887490e96) (w 0xbbc17684ff00f1 0x36ae336868a85db 0x1c8a6d6c2190f01 0x24345ad4daf8a92)) (q (w 0x2d6a524ca49142e 0x36c64bc88db12e6 0x36ce6ac8d8516b5 0x155a6dacc5911c5) (w 0x22726dbc491091a 0x4940104db986e6 0xfaa6ddc95f0226 0x212430641eb83d6))) (q (q (w 0x21262de8a2c8c1b 0x36f6106813902e9 0x2d6a6dfc21908f5 0x2d6a6e0c9091426) (w 0x228a6e1c91d144a 0xdc46ca4dc586e6 0x36561cc83a106e6 0x371e46b895116b5)) (q (w 0x36961b381391b49 0x2eba6e4c1e307d5 0x44c4424dcb95d2 0x372423a4dcd824a) (w 0x7cc3284dc9887a 0x44c4394dcf83ca 0x29146e0487392c6 0x23243c585569b83))))))))) (q (q (q (q (q (q (q (q (w 0x312662487349ba3 0x374e464878b0abd 0x37562a683730e45 0x111622284430f01) (w 0x32fa6ebc5fd15d9 0x3ac2ad4dd98b5e 0x14a41098bd29bb7 0x167469d4ddd8b66)) (q (w 0xdcc1b8889e9bbf 0x17f46e987509bc3 0x44c1cf4dd38b5e 0x16745c34de3884e) (w 0x252c092889c970f 0x258c09288729bcb 0x251c593884a90e7 0x37a642088129bcf))) (q (q (w 0x14e42fb8dd10ea9 0x1f3e3e78ce69ba3 0xfa41f586bd032a 0x37b61f580d91bd7) (w 0x1cda6f7cb1d02e5 0x2bdc5d74df18b8a 0x1d4c57b83849be7 0x37de1b9839a9beb)) (q (w 0x1d6a6fcc41d1299 0xdac3bb4b47968e 0xde424a4dfb86d2 0x5445a04dfd86ee) (w 0x14f429f8ab29683 0xeec1568c389bff 0xab61e486570772 0x12d21e4c6110cb9)))) (q (q (q (w 0x7e40aa4c398086 0x380e69081709c03 0x7b403d879b0f45 0xe22702c1bb037a) (w 0x17bc6544e07979e 0x2a9455d8c269953 0xe62705c8291c13 0x3836140836f081e)) (q (w 0x1dac1e7820102a9 0x162c2c8854b194e 0x37a431a4e0f8b8a 0xdf44264de9994a) (w 0x308e1bd8c22909b 0x381e014802b1c0d 0x2aec1c4803518ed 0x381c0bb87c1154a))) (q (q (w 0xa45084e1181fa 0x284607e8bb308f6 0xcde19b83390ed1 0x35ca709c3d71c19) (w 0x20b270ac47516ee 0x86c66f4e178f5e 0x32fc58a83869c33 0x16bc1af8101197f)) (q (w 0x387610784749c37 0x1ea44644e1f8882 0x26b43a389c69c43 0x1d5c59f87069c47) (w 0x15cc34087648eaf 0x389630f8760967f 0x291a713c28919d1 0x12bc6224e298c52))))) (q (q (q (q (w 0x38b6390856e9c57 0x1a92714c6171c51 0x19ac3914e2f8cd6 0x38ce4ea8a469c63) (w 0xdfc71ac0e50bd9 0x38e670b847a9c6f 0x1d843ae84290dd9 0xa1c13b8b669c77)) (q (w 0x38fe284868c9c7b 0x390634685690e81 0x38a2721c21302e1 0xf0c5ab4e2993aa) (w 0x107c64c4b5786e2 0x15fc68c81709c8b 0x38a671487609c8f 0x3142724c5cb0e75))) (q (q (w 0x263c4b7826b1ab6 0x26b26adc42b085a 0x1e340b8813d079e 0x3ec1088b8710c2) (w 0x128429b8d5b129a 0x2c740b84d5b8b32 0x392e1088559163b 0x27543118613148d)) (q (w 0x40447c4e4d8ec2 0x39465528b6c9c9f 0x1dac3b3833b0df5 0x395634789e51ca7) (w 0x2b7421b8e4f131d 0x1a9419c86fd0ed6 0x23a425e866b0d42 0x1744494813d0e5e)))) (q (q (q (w 0x276472a89df0e6e 0x356c72646fd9be2 0x27644e586fd13ba 0x174449487391be2) (w 0x26b237ec73713a2 0x1cda37ec6fd19f2 0x277e4eb88e98b96 0x23cc1d646fd8dfa)) (q (w 0x1bf61ee86fc9ab7 0x1ce2726cdf113b1 0x170439b46fd8dfa 0x291a72bc9d71cab) (w 0x27564ea861b0c5e 0x2792523c3590911 0x377a72cc6f10ece 0x119437d4bf197e2))) (q (q (w 0x39763b3876b1cb7 0x195272fcac108f5 0x143c3b04e618b56 0x39963af86ed1cc7) (w 0xe1a730c5291cc1 0x85c082847b16ee 0x11e456d88b49ccf 0x33f471c89ca9cd3)) (q (w 0x38e472c87069c73 0x272c4e885290436 0x30c437e89db19fa 0x20bc44186550bde) (w 0x272c10d85b908f6 0x276c4e8852919fa 0xf8439c4c318dfa 0x30c472cc9291c73)))))) (q (q (q (q (q (w 0x4046348b6c9863 0x1f140b84e6b86be 0x10b44a680f90f8b 0x4f473589d71c52) (w 0x272c37e89db0436 0x2762714c35f19fa 0x27442dc8e291caa 0xf3c4d686fd13b6)) (q (w 0xf8449483d7131e 0x272c618834712de 0x2cbc4a64e2999fa 0x220c32a85ef0bfe) (w 0x38a44eb8b6d1012 0x26b410d85b906be 0xf5c1e78929131e 0x30c41a3896f07c2))) (q (q (w 0x27442948cfd1396 0x1bf639c86fd13b6 0x19f2597c0450965 0x14ac5874c318e2a) (w 0x38a630b856e961f 0x15b2735c11b0735 0x1b1c6ba4e6d8a86 0x39be1428cc49aeb)) (q (w 0x1c1a738c5370af5 0x39d623c8e739c2e 0x1e2737c6e51cdd 0x1a0a73bc7a10f32) (w 0xa045db4b2f965e 0x39e65a28652976f 0x22d272fce5f110d 0x14a43294b5f96be)))) (q (q (q (w 0x1a1437184b29cf7 0x1d5273ec66d0d12 0x50a73fc56f0bde 0x84c5834e8181aa) (w 0xa0c0438b28960f 0xec02282be9653 0xdc02082be9d07 0x11d456981749d0b)) (q (w 0x14dc2fe8cca9d0f 0x3a263a187529997 0x3a2e1a189e916b6 0x2e8a744c6c91d11) (w 0x33143418261093a 0x1c4467a4ba38cd6 0x404610875516da 0x2c943c58a9e99eb))) (q (q (w 0x40467a88cf1192 0x3a361e8873899eb 0xe1a747c8e913b5 0x1e043bb88d901de) (w 0x188432e4e918f46 0xe1407e88d89d27 0x17bc2b74e95871a 0x4d41de4e9781d6)) (q (w 0x18fc31e8b5a9d33 0x10fc10e8b5a9d37 0x3a76239847b1c3e 0x1d4c27d85f3108d) (w 0x1d143aa4e9f8eaa 0x3652751c5f31d43 0x18047454d95884e 0x3a9e38987529d4b))))) (q (q (q (q (w 0x3aa607880ff0eed 0x2d3a755cdf113b5 0x12e469c4ead8252 0x1602757c72d027a) (w 0x17f43284eb18e32 0x3ad610d8eb38b5e 0x3ade1b8837316cd 0x152c0aa82010ed5)) (q (w 0x1a2275cc58b0b22 0x3a5c3aa4ebb84c2 0x21d43214e97870e 0x272a75fc8451d7b) (w 0x32942208ec199fa 0x33e44d68e5915b2 0xf742ca873a9d87 0x11040f389cb02ea))) (q (q (w 0x33e44d68e590272 0x3b1e1ee873e9d8b 0x2d42764c5950e6d 0x37a42bf89d70a6a) (w 0x81c0f489db129a 0x5cc0ba80eb041a 0x329440988411d92 0x4e476187bf1d8a)) (q (w 0x33e44d6872f1cb2 0x2d4620e8488840f 0xd7c761cadd131d 0x81e67c89ad040e) (w 0x25344eb862117f5 0x339468380eb0202 0x26b41eb898f06be 0x329c2e28e5919f2)))) (q (q (q (w 0x33e44d68e590272 0x82c76389ca97f7 0x276472c85c517f6 0x17f46494bfb840e) (w 0x1f0c44086fd13c6 0x396409c820d02ea 0x17044eb8cf9135a 0x165410389d913a2)) (q (w 0x8365fd89db0e76 0x170445a87091d2d 0x2b645528ae90a86 0x3864413882913ae) (w 0x263c220835f1c3e 0x8341ee83d71396 0x81c4ec8bfb13b6 0x26b437e89e30272))) (q (q (w 0x27a2103ce5919f2 0x22061a5820d8dae 0xd1414e86ad04e1 0x344c74887e50fbe) (w 0xe1421f824b0eee 0x2b645528ca5075a 0x4f40ba87bf0f82 0x274407e80ef0e5e)) (q (w 0x16542e08cd713b2 0x263c10d835f0e6e 0x274c1ee83d71396 0x33e44d688e7139a) (w 0x3a3c39c82071cb2 0x404682420793ae 0x33e44d6846f1d86 0x3a1a4f4c2071cb2))))))) (q (q (q (q (q (q (w 0xa046ca894d0422 0x27a4727898f07ae 0x4f4397834712de 0x39642ce8cf9135a) (w 0x2c845b649e9840e 0x167409e835f0202 0xe6c1b98e3c9643 0x3ec4a6841d198e)) (q (w 0x2fee1ee8e5901d6 0x276c4a6823b16a1 0x278c6ef8dd90c12 0xf7429b8e590dfa) (w 0x263c5fd8def17f6 0x16744f489cb1642 0x396467c89ad027a 0x37624f4c207067a))) (q (q (w 0x2ba455d85fd1756 0x17f42d78cf496a3 0x263c37e89e31757 0x3aac1038e5915ba) (w 0x191a103c9e913b2 0x1d0c3a2877f10f2 0x19545a3875509e2 0x16bc2fe8eb31b7a)) (q (w 0x20ac3e1882915d2 0x86c23d882f1106 0x272c4ed85771cae 0x26b472c820719fa) (w 0x273437e89e319f2 0x168c0ba49e993a6 0x1f0c4f489d9027a 0x276c10d847b1056)))) (q (q (q (w 0x81c72c8cf9135a 0x3b0a4f4ccfd1396 0x33e44d68e591642 0x331e2e58e9297f7) (w 0x8444a68bfb13ae 0x272c1038cdb040a 0x396409e89e919fa 0x39347648cf9135a)) (q (w 0x130c3c8420793d2 0x34e40b88c770432 0x20244318c6b15ea 0x381c21f84411002) (w 0xd7c0808e4f16da 0x167429b8add131e 0x37c44ec872f027a 0x396467c89ad13a6))) (q (q (w 0x86c23d49e9840e 0x277e4f489de97f7 0x39645fd89e993b6 0x32941b5810a9a0b) (w 0x2d6c3da843f1cd2 0x18f43028601108e 0x3a242948e7b0caa 0x5c409e872f0436)) (q (w 0x4f447d806100be 0x16542e089d913a2 0x27344e985510e6e 0x81c67c89ad11ce) (w 0x2ba4413886315b2 0x220c41587c31052 0x396410d8d05105e 0x1bf44f189df13b6))))) (q (q (q (q (w 0x110426587908c7b 0xeac0598557087e 0x3fc0b087090e22 0x2d443aa8c210caa) (w 0x18f44eb85af0bfa 0x220c4ef89db0436 0x20bc56c8abb15d2 0x274c68288271052)) (q (w 0x33e44d686fd13c6 0xeb2059c2071cb2 0x263c38483d71ada 0x278c2fe81010eaa) (w 0x16c67c89ad0dfa 0x132e72c820702c2 0x1d543ad87450419 0x1d0c3678752841b))) (q (q (w 0x8342f98ea48c7b 0x170473f420d8882 0xeac4ec87090a86 0x132c4eb820d194a) (w 0x26b447389cd13a6 0x278c058833d19f2 0x81c0b080eb0dfa 0x17042b744cb9cb2)) (q (w 0x19a414e49df8a86 0x218c3bc8a9b0d2e 0x92c1c246978e5e 0x1a5c29f810b0eee) (w 0x277c4ec872f075a 0x18044eb8ce70e86 0x17bc2fe86050be6 0x278c47389cd13a6)))) (q (q (q (w 0x3ac67c89ad0dfa 0x39641038161004e 0x98c748410b8f66 0x1f9c0858c928a7f) (w 0x1e143d187810f22 0x220c70f8475087e 0x233c4668ac1164a 0x239c4e984cb1186)) (q (w 0x2cc0588cf9135a 0x9c72c816d0436 0x83423a410b840e 0x2b6457488270997) (w 0xf5c5b04697901e 0xe1c4eb898f0f67 0x20a44ec8aa516a2 0x33e44d68475194a))) (q (q (w 0x1bf44f18e590436 0xd1c5d4896e9a0b 0xe1c5d4c98f07ae 0x341410688cf164a) (w 0x1a5c19e805b0216 0x81c0588e590436 0x278c67c89ad0166 0x274c4e688e70dfa)) (q (w 0x42c1af8ba88217 0x81c02d8cf9135a 0x2ce4f480b3067a 0x3b02085c2610585) (w 0x34c41c340b38166 0x1d6a0b2c16102ca 0x35542ab4207970a 0x17b237ecae91576)))))) (q (q (q (q (q (w 0xd7c51349e9833e 0x2e161338ace944f 0x23643bb80f3070d 0x14725d4c26704de) (w 0x1f9c3c04d05864a 0x6240fc81849a0f 0xf340a681869a27 0x35560588c4a9a63)) (q (w 0x8546b6c34b08f5 0x2cd45fc83869b2b 0x2fe6414882b154a 0x36f602d82a90579) (w 0x33c25dcc3cd1771 0x1da2678c5ad0bfe 0x3a826f7c6f908ae 0x16ec39a4e078bf2))) (q (q (w 0x3e42dd8d289c9b 0x5341df4e578c0a 0xd641a886570146 0x1b2c3a9435187b6) (w 0x109c58446578e86 0x396665c87508d97 0x546b7837f1b11 0x37c2f64e69803a)) (q (w 0x7c7344e7f8a9a 0x162c2e381549cd3 0x126424b887b0b26 0x5566b7801d003e) (w 0x287a623c1f7188d 0x290a747ca4d0dc6 0xdbc60c495992b2 0x9e424b86a49487)))) (q (q (q (w 0x324260cc66b0516 0x3e449b4c9186f2 0x31c15f4e93820a 0xddc24b4e978576) (w 0x2bd446484489d43 0x1d52752c809155a 0xdc0c34eab8bfa 0x16fc5a44eb38306)) (q (w 0x211c16887809693 0x3b060fe815685a3 0x2d6c0ca874907d5 0x2b42761c5150f9a) (w 0x11bc1f4824d062a 0x1bfc3614ad1843a 0x21d432346ff961e 0x109c1d04ec58eee))) (q (q (w 0x96c1b988949d8f 0x100c19982e09d97 0x232472c4ecd87fe 0xd1c4c14ecf95ea) (w 0xd1c4be4ed193ee 0xd1c4bf4ed393e2 0xbdc4764ed593e6 0x2324445867c91db)) (q (w 0x3b661438d029daf 0x3b6e1b7841307fd 0x3b76433811312c1 0x1dc276fc6f10e0d) (w 0x49476c4ee185ee 0x2e3e1b88b8e9db3 0x3b8e13b828710a9 0xe6c13b82871b89))))) (q (q (q (q (w 0xa2c1614dc59a06 0x3b9e36287069dcb 0x2b3a070c0e11d81 0xaa41de4ec184c6) (w 0x3bae38e85729dd3 0x31d2776cc3f024e 0xa0c1614c7586ee 0x3bc61aa80671ddf)) (q (w 0xb02779c28512e1 0xee277ac2bb0072 0xd6a77bc2a508ca 0x81a1adc2bb1d2e) (w 0xe7277cc2130c0a 0x21fa77dc3730226 0x26ec2fe8bd30dfa 0x227424e84af0d8a))) (q (q (w 0xdcc1b886890d0a 0x15c1de46fd8e3e 0x142425a4efd80aa 0x1d6a77fc5710ade) (w 0x52780cae90bde 0x12bc776862b0c32 0x23060d088c09ddb 0x350655d8ae91a81)) (q (w 0x81e3028217040d 0x3c0e13b82870931 0x151c78187210739 0x167c59189389e0b) (w 0x3c260e9876a9e0f 0x17b203fc07f03a9 0x9ac1c54f0b8c2a 0x16e42948ef89e1b)))) (q (q (q (w 0x15402b83be9df3 0x396e72d87669e1f 0x14dc30480fb1955 0x1c6e420871a9e23) (w 0x8041dc4f138b02 0x195c74f4f15877a 0x10540d081dc9e2f 0x3c6e19f8ec29e33)) (q (w 0x3c7633782a30d45 0x1a24195866b055d 0xdc74280430586 0xc0437740378026) (w 0xd6403382c29e3f 0x3c8e390858a9e43 0x15bc02180dd0935 0x49c4484f258ada))) (q (q (w 0xa9422d83b89e4f 0x1b415f4f2986ea 0x16425e4e979d2e 0x32d63358cb4897b) (w 0xede39083b70b25 0x261a225c2830895 0x49c44f4f2b84d6 0x3cbe1548e2e9e5b)) (q (w 0x1c1a798c379113d 0x297a799c0b7016a 0x16ac4a08a6b1682 0x167e2ca85b90b3e) (w 0x34428981c30359 0xbe417a82fd07fe 0x20400880450072 0x297c2a18a6a85eb)))))))) (q (q (q (q (q (q (q (w 0x2e3c76c885485f3 0x1c0c37f42fd964e 0x7c00e88548a27 0x169c3e246ff94aa) (w 0x184430e801e8e07 0x2d0657b875a8f8b 0x2e8279ac7110ea5 0x168c7214ce199c2)) (q (w 0x10e447c4e43827a 0x56e689815a9e6f 0x47c689c2870739 0xb0c19582ae9e73) (w 0xcae3048e4a855f 0x1eb665288150f59 0x1bfe52a80150dfd 0x11ec21d821d0f01))) (q (q (w 0x2cc4f04e4b88e6 0x12fe02c84be93c3 0x287a75bc36f1d6d 0x25ec54c4a1f949a) (w 0x29360948dcc92f7 0x25d2050c0970141 0x166c61449758c22 0x30a61b98de29533)) (q (w 0x22a2225c3550895 0xdac60f48a986fa 0x37361b08cd2983f 0x3aba6e8c7451ba1) (w 0x3bf45cc4de38b32 0x371e4ab8dc69733 0x37fa6e1ca531b85 0x6c5ab4dff8922)))) (q (q (q (w 0x2ca60098b2896af 0x332a73ec0131cf9 0x1c747924ccb8b2e 0x265627489949d5f) (w 0x3a6a6c8c4271b21 0x145c5874e9b8a36 0x190628d8640961f 0x3a2a289c5170a25)) (q (w 0x150c5a44e8b8696 0x307e0788c1e9693 0x2d5a5bac72716e9 0x3ec1954b578032) (w 0x1bf61b686fc8657 0x1a0a792c6170eb9 0x6942f64f3b8e3a 0x3cfe0d281dc9e7b))) (q (q (w 0x346a7a0c41507fd 0x3d0e1bd866f04ea 0x2c9c5c78ed91149 0x2d765ae83aa9e8b) (w 0x19723ecc7d90441 0x17cc5ad4f478b8e 0x3d2e300875a9e93 0x1ef628a87bd028d)) (q (w 0x2f5a6a9c54b1aa5 0x3d3602986610192 0x120c19680c71189 0xffa196c0530912) (w 0xb6c18348c5834a 0x32c655d8cb09e9f 0x3d4655d8ae91cb1 0x36e23c7c18b0f1d))))) (q (q (q (q (w 0x21c1884db986e2 0x3d562fe855e9ea7 0xfbc1c282eb0ea5 0x22c45868b2515d2) (w 0xbae1b088af1176 0x22f2199c333060d 0xdc46f24f57895e 0x22c27acc3a10732)) (q (w 0x4042ac4f5b9ea2 0x69446e8bfe9ebb 0x10b45b94bff882a 0x3d8608188d89ebf) (w 0x3d8e30b86291371 0x2a945748c21070d 0x1d74372842e9ecb 0x1c243a94f678ec2))) (q (q (w 0x398e731875e9ed3 0x2eca7b5c5c90979 0x308a5d9c0f90422 0x1aa45404f6d882a) (w 0x4c5ff801e9edf 0x22400f4f718032 0x2ffe00c801317fe 0x31ca7b9c35f1949)) (q (w 0x2a22639c27d0dce 0x2fca7baca7d0da2 0x2fce00c8d1d06aa 0x3a027a1c2a31e85) (w 0x114608380f508a2 0x25027bbc66f04bd 0x3d43bb4f798202 0x10dc6114f7b9b6e)))) (q (q (q (w 0x3dfe28781da9efb 0x5c27c0c37b1a11 0x1c341d34b1f963e 0x3e0e56c83af875e) (w 0x3dfa7c2cb771589 0x9d45f9830f033a 0x2ffc7b68d1d1166 0x3dc420a801905ba)) (q (w 0x296c080893c97e7 0x34760f8817097ff 0x2d1a7b6c3d7171d 0x2d8425e4f718bfa) (w 0x1cdc2c284bc9eff 0xa8c352837b0e46 0x1aa454245858cde 0x142c37745858b0a))) (q (q (w 0x19b413c86850d12 0x29fa528ca5117e6 0x1bfa2c2ca510b0a 0x1d9c52a4a519cc6) (w 0x186c00f45238a46 0x148c20c8e630ec2 0x19b461a45858b0a 0x30d61e98b8e94ab)) (q (w 0xe627c3c2111979 0xd145ad4f898786 0x3e3601e83109f17 0x164a7a9c2831ea5) (w 0x8743c24f8f82a2 0x3e4e1478cdc9f23 0xe6a7cac5bf1645 0x10e46c94f978826)))))) (q (q (q (q (q (w 0x3e6e0a483bc9f33 0x1d427cec5dd0ea9 0x1284368855710be 0x3e7e2a3849890bf) (w 0xe32320cea90c81 0x187c5b24f619ec2 0x3e8e36c87529f43 0x1d6a006c24d0019)) (q (w 0x3e9e36b8fa58c16 0xeb27d4c08703b9 0x1b5c3ad4fab8496 0x3ebe36b8f4a9f5b) (w 0x11cc7d8c5df1101 0x393a7d9c75507d6 0xd4c0e44fb5827a 0x3bc07e87828393))) (q (q (w 0x3ee611989529f6f 0x3a427ddc21d1ad9 0x10b45a64fbd84ce 0x3f0620b875e9f7f) (w 0x11ca7e1c4130ebd 0x104c3b04fc58872 0x1cf61e7873c9f8f 0x3aea7e4c4a118ed)) (q (w 0xdd41de4ebb893a 0x29b44ef8a609f97 0x185c31489589f9b 0x18646d04fcf8c5a) (w 0x3f4653089670c56 0x3f4e32884ef0ca5 0x297c4b2862d1511 0x299c372897e9fab)))) (q (q (q (w 0x2efe5df847a9faf 0x18b44a54fd98e1a 0x37f27edc9c71376 0x29b26fec56f0086) (w 0x3f765448a770b8a 0x287a664c2111991 0x3cf27efc6230c26 0x33127f0c6150a92)) (q (w 0x1e0a7f1c2610d8a 0x16cc7ae4fe581de 0x2d0c5b64f5d8e16 0x23fc74b4b43868e) (w 0x30e27f3c66b1832 0x30e62b6856f1776 0x3fa630b8629143d 0x3fae2b680430add))) (q (q (w 0x3f227f6c4250911 0x2d3c4b24fef962a 0x321a5a7c0eb01f2 0x99c36e4ff18202) (w 0x3fd660c82ba9fe7 0x3fbe2d98fef16d9 0x3fde731861b0dfd 0x1a327fcc61312b1)) (q (w 0x12b63738291095a 0x3fee4e3872f14d9 0x3ff64a5872f12b9 0x7540ef85e90361) (w 0x3fde7fb87608363 0x3ffe43386b71049 0x2fcc30d8015003a 0x4006291876116f2))))) (q (q (q (q (w 0x400e4d7872f13e5 0x40164a5872d12c5 0x27e64d7872d13f1 0x1c2c38485fd10bd) (w 0x25b4397897e90bf 0x2a862918aa0a00f 0xd3a051c5230145 0x148c5e2434f8a46)) (q (w 0x8be291822e978b 0x210a116c5230459 0x148c5cc48438a46 0x28162918a049733) (w 0x303a5ebc52317ad 0x148c0e94c0f8a46 0x22ce29188b283a7 0x328a00fc523003d))) (q (q (w 0x148c00e4ca38a46 0x562918014803b 0xab26c8c5231b21 0x148c1e542ad8a46) (w 0x3bb62918eec8797 0x39a2784c5231e11 0x148c0aa4e698a46 0xd46291835082ab)) (q (w 0x1f12623c523188d 0x148c32c47c58a46 0x3d362918f4c8cb3 0x2fca196c5230659) (w 0x12fc59145238a46 0x40266f88a6e97e7 0x298a675c70919d5 0x1840ba500b9caa)))) (q (q (q (w 0x11d41d2820d201b 0x31ac41588c917f6 0x16e410d8809155a 0x2bd47e48a80a01f) (w 0x2db454688091cde 0x170453c8a631756 0x1cdc6f88a3b0b2a 0x1cb43978a8714de)) (q (w 0x1c2c38683cf1392 0x278478d8470a023 0x10641d28139026e 0x20ac3b089691fe2) (w 0x17c40308b0d18d6 0x2ab42f785fb0bfe 0x33dc70c88011012 0x1704531810116da))) (q (q (w 0x29bc39b8a3b0b2a 0x27244ff872f0436 0x1c2c38683cf07ba 0x294c512891d0e66) (w 0x29ba2f8d0111316 0x27243978e1b2016 0x1c2c2f88a8d079e 0x272439790088be3)) (q (w 0x17c62f88a79079e 0x386e32a85dd0c8d 0xd0c3c2887d1cf6 0x20ac70f8fbb08f6) (w 0x14a44048aad1106 0x23dc500820c9e37 0x191a804c9b51452 0x123c4d88a9b9536))))))) (q (q (q (q (q (q (w 0x7d43c28b5b10fa 0x16e46c58d871cf6 0xd0c36b85f32012 0x11d43a987551d12) (w 0x20ac4648fbb17f6 0x2ab44318c6b1106 0x1c2c38488011012 0x3bcc66250098436)) (q (w 0x2fea779c6c50db2 0x2324265cfbb0996 0x11d2805c21b1056 0x2ab441590119696) (w 0x1ebc38350138436 0x11ec3788e72a02b 0x25b429483470ece 0x1d7421686c5136a))) (q (q (w 0x271c4a58fdb169a 0x404c1c380f9079e 0x86c2a885f10e1a 0x405e3788e749ce7) (w 0x1b144f087670872 0x3efc3ae84191daa 0x3e47fe8fcf169a 0x28bc2948f1b070e)) (q (w 0x17047fd89051482 0xe8c39787370b2a 0x1ccc386821b1ce6 0x29da739c46d0be2) (w 0x1cbc4df501991d2 0x406e2e085cb14ca 0x1cda80ec72b1379 0x39cc1e7901ba036)))) (q (q (q (w 0x270c3978a689ce7 0x4076396901ca03f 0x39e610d8e7908e9 0x40864e0872f14cd) (w 0x408e4da872f145d 0x4042812c01f10f5 0x409e7b488cf1582 0x86c62a8fe31fb1)) (q (w 0x68c2f64fe38e12 0x3ff4815c01d2053 0x401c3738565092a 0x2d54662868901f2) (w 0xa8c1598387068e 0x40247f18c3f00ae 0x39cc386866b1c5e 0xf3c80e901f2036))) (q (q (w 0x159639b85c1097a 0x408c2b286b72041 0x15961e787370b82 0x407a5aac61f1871) (w 0x18a44f74e73a03a 0x29ec39689c09fc7 0x1cbc72a89f294f7 0x15941e783dd135e)) (q (w 0x1dac1d985908acb 0x33263868cc88767 0x3f225bcc42d16f1 0xc643c84fc98b66) (w 0x3eec23d8ffd83e2 0x38646438e1108ea 0x404385821b0b5e 0x2ab4415880918d6))))) (q (q (q (q (w 0x2972803c70d16da 0x271a52ec9bb0e5a 0x3da2804ca850e5a 0xd1c5fd501b8d8a) (w 0x1d8423e876aa05b 0x1ebc7738cc4a05f 0x3f64378882d04c2 0x14a41a3876717f6)) (q (w 0x28b4737897d0436 0x400430d8e689dcf 0x25f42168e630ec2 0xe1407c826b12b6) (w 0x296c1c0870d070e 0x295c6f88a591dce 0xf3c52e89bb0e5e 0x15942f883dd13e2))) (q (q (w 0x16544808a3d1e36 0x296410d8a2d0e6e 0x26ec3978a571be2 0x15941ee89f1079e) (w 0x331436290269dcf 0xe948068e90a003 0x2fec70f84750632 0x3c5c4678ac10f1a)) (q (w 0x400452d8267159e 0xe1407e80ef04c2 0x3b9c530900f070e 0x165452c8a2d0436) (w 0x1cbc52b87371be2 0x28f44808a0b14ba 0x1c2438689bb13e2 0xf741e785650be2)))) (q (q (q (w 0x29762ea87368be3 0x1b8c3918e350039 0x7c439887809dcf 0x361c23a8343074a) (w 0x3c5e10d8bfb1f76 0x278419f83451d85 0xe9409b841908e2 0x28a44aa89770272)) (q (w 0x3fc21d2c70d136a 0x356444187331e2e 0x16bc52e857718d6 0x2ab441588090202) (w 0x192438685f116da 0x4006347815d0aca 0xacc60c85492051 0x19ac371868913de))) (q (q (w 0x27ac3ae8fc913ee 0x127480089fd129e 0x33dc2f78a5d18ee 0x2bd466881010b5e) (w 0x17c45b6870b1012 0x159432483dd0e1a 0x2b24734500182ba 0xe947e48a7b0dc6)) (q (w 0xe047f8821b026a 0x2ab44158801161a 0x2e246c28c6b1ab2 0x106408085af1abe) (w 0x2bd46689005085a 0x1c2c3868b6d1012 0x40243ae876113f2 0x29743999001097e)))))) (q (q (q (q (q (w 0x4042d78cf70bde 0xf7438685f10e16 0x5742b283cf0c92 0x15965149006874b) (w 0x19ac71782b30d11 0x40747e4901f2042 0x27e638584bd2046 0xacc60c854b1dcd)) (q (w 0x29cc538866b0d12 0x28c43ae872d1f92 0x15dc6f88fdd137e 0x31dc2f7849d13f2) (w 0x1c2c39b859519ee 0x202457a81010e66 0xe9438685f116da 0x406c34143a5879e))) (q (q (w 0x3f245398a710cd6 0x37c44df8a310e5a 0x165463b849d13f2 0x376455688c90e6e) (w 0x2db44048af5074a 0x17c438581010e1a 0xc6474843a5879e 0x1a34254902a8be3)) (q (w 0x1d4c3aa86c50bde 0x27e6384882915d2 0x39ea52ec1f102e9 0x31ac44181710af2) (w 0x15e638683871012 0x22aa2b2c5651459 0x398c3b088ab8c36 0xe9439c4a7b885a)))) (q (q (q (w 0x2964313895a874b 0x376658c89be9593 0x3f7652b872f1375 0x163a800c7090f8d) (w 0x287a802c05500b2 0xddc79850098c2e 0x40361ba87229e63 0x3a2a80dc01f1049)) (q (w 0x40763aa86010be6 0x407e317861b143d 0x18bc455502192ca 0x40a62d98a36a04f) (w 0x29ac17c85bf169d 0x16fc2c54b4f94be 0x40c653582f92057 0x197406e81cb0259))) (q (q (w 0x2d242c68feb0ec2 0x72e2a185bf0c3e 0x40225a4c37517d5 0x3a3a5f5c7611cc6) (w 0x40263b0875f0c2e 0x40ce25486e70d19 0x17fc3b0842512c9 0x2a2281acd2f0bde)) (q (w 0x1c3465fd035197e 0x220c32750378e16 0x40ee371875ca073 0x2c644e1503d8c52) (w 0x41062f78baea07f 0x35bc00e801f0929 0x1a22821c4af0952 0x7c0105045892a))))) (q (q (q (q (w 0x33da823c01d002a 0x11544e250498c12 0x412e541876b0e5a 0x16fc3918dfd1cd9) (w 0x40926fec61f0a86 0x3592812c015003a 0x188c81d504d9632 0x413e07281aaa077)) (q (w 0x41463978b191389 0x19741e4861d1cd1 0x11542278457045e 0x414e2df90050ed6) (w 0x14bc50f85490bd9 0x150c82950558cbe 0x16fc8218e6ca0a7 0x7424b8b22a0af))) (q (q (w 0x18742df87c5002a 0xde475047c58c22 0x41662a587229d43 0x416e1d28b931515) (w 0x91a82ec41907fd 0x7640ee81f9017e 0x9ac1a38fd8a0bf 0x41847df8986a0c3)) (q (w 0x38bc07c8a7d12ca 0xaa451b84bd0af2 0x29ac39785a3138a 0x29d44fd8a890436) (w 0x3cc43914579874a 0x28da830c66b187e 0x29f41d290638d6e 0x150c1d2906120cb)))) (q (q (q (w 0x3a3c4548e36a0cf 0x3a5c3428fd50546 0x2b1413080eb01f2 0x3c6c61f8723196e) (w 0x292c2a883810cd6 0x15dc10d8917122a 0x28dc2dc89c50a86 0x41941d2815d1512)) (q (w 0xe042bc906707c6 0xe9453a89fb02ba 0x22a63548a7c8af3 0x2a0c71bc6b1146d) (w 0x15e62bc83a51e37 0x38bc832c6b714f9 0x419e1548a37097a 0x1cac541872f138a))) (q (q (w 0xe1a834c3a514d6 0x150c8305013a026 0x41a451b906520c3 0x3c5c585506b874a) (w 0xcf44fc88830586 0x3da462a889f119a 0x1a1474b86c50546 0x574384866b1dda)) (q (w 0x16e4347821b122a 0x259483283a5146e 0x2b143e1826101f2 0x2714805900f196e) (w 0xe0451b906b07c6 0x245450e8a4b02ba 0x15e483485430aee 0x15e61d289fb14ea)))))))))) (q (q (q (q (q (w 0x27e631586190039 0x15e61d285791e35 0x28ba585c6b514cd 0x3f3c7e84f178d76) (w 0x3a847174fd18aa2 0x1ad4519500b8552 0xdd41e0500f8d76 0x18a4823506988be)) (q (w 0x41b635d8a30a0d7 0x1c8a566cacd0cf9 0x41be3358c3f2016 0x2c2e58584bd1c5d) (w 0x1c9c6b290718552 0x150c83750738af2 0x15e48399075a01e 0x41de10d9010a0e7))) (q (q (w 0x15e4394907317b1 0x29aa2bcc579146a 0x41ce1d29051a0a2 0x41362bc905b209a) (w 0x20343b581ff209d 0x40243918a1f081a 0x2f842a1866b207a 0xe9451b906517c3)) (q (w 0x32447f39064a013 0x57415483c7146e 0xa144c3504f874a 0x41e636286d90d0a) (w 0x5846cccd99074d 0x1c3435084b7099e 0x38c51585290b72 0x30fc14a82a3113e)))) (q (q (q (w 0x12742a1866b0e46 0x133c563870682c3 0x38bc35184b70de2 0x984344849d02c2) (w 0x20fc3d78ac5070a 0x23244658ad9164a 0x41e47b488c3119e 0x19ac1d2870d0a52)) (q (w 0x402454489c50b72 0x5861d2904f146e 0x58441fd06314f9 0x416c1d28a75074a) (w 0x3a820b0d04d0af2 0x1c7c15486a51dea 0x32447f3900e9457 0x35ac0ae82a9078e))) (q (q (w 0x5860b0904d0af2 0x1cae535872b1505 0x1cac392872714d1 0x5841d2904a8e57) (w 0x40fa563d05b0af2 0x1c9482d85790e52 0x261a0b0c161158e 0x31dc24e8d4f1686)) (q (w 0x86c5b6880915ea 0x16bc1d2870b0e1a 0x15e465f89fa8af3 0x4042d7870b0e1a) (w 0x1ba450f4579874a 0x2bd47e49006958f 0x1c2c3868b6d1012 0xe942bc8a7d1496))))) (q (q (q (w 0x29d40b08a5f13f6 0x29d42d79037074a 0xe940b08a5f0202 0x15247478f3a8af3) (w 0x17647e4858f14fa 0x1cac0ae8a37097e 0x31ac7f881351512 0x202457a8c77093a)) (q (w 0x1c342bc8bab16da 0x29d40b08a5f0b5e 0x27ea2ecc70b074a 0x1cb44e285d91632) (w 0x416c1d285791506 0x186c31789b88af3 0x27c435d85648bb3 0x3ff22b2c57902c2))) (q (w 0x361c23a84cd0162 0x38647f8847b1c22 0x20ac4418c6b0436 0x202457a8c77155a) (w 0x1c2c2dd870d16da 0x41b42bc856510b6 0x5658af2 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(6,2150098839976533167856543420432388),(10,14631403653),(14,14631403667),(15,14631403683),(16,1008895386771816544),(27,8449437548156976013445),(49,1188989885118226436),(54,83572548509828),(63,56825417187140972093513861),(73,14942214005766452543494),(80,846779546229547167),(81,95668115996806),(89,16711630906),(93,128451320029296518781566984),(109,124824616366432827151122451),(112,117658147291287),(133,101166882029605),(161,10256632915856673923090),(162,10256777031044749778962),(163,10256777044239291965458),(170,68010121052573418587717718),(171,963857191877664914),(172,963870386419859607),(173,4381530368342877960579801465110664),(176,1008923422505738265),(178,19647332203721133792616457),(190,55617081703874596701413527),(212,8080516166485946712196),(216,465521675725584822268471689356),(226,8154023897059201384501),(228,3914933429120342208410335322832949),(229,9335065929424987127960),(231,100065961246871),(233,1148522920622030982),(245,94905178124557991190716439),(259,37782916796574630708518941),(262,517249968874847473924858459855352206852102),(271,1582186419313723367543556622385158),(273,1947304459941199242945950717706246),(278,1013405584475758726),(279,1013416030708703366),(334,1324114368627269666),(342,69822587350213885338714246),(343,69520023849407255070130312),(360,65798611401359282513404559324264660998),(373,113945870734168820793319450),(374,6085386431465328322524682710548484),(378,2431064375634437656085536154981390103377748101),(379,131403183644834),(380,1117008714118381652),(382,9372067489118109999261),(383,4612231002366516043805),(389,4612235504314728464413),(403,128452426897000134244384806),(404,102266461061291),(405,309511609325692414002767011862),(406,7121289990347640987785),(409,57733144655100011179442316),(411,17114194087),(423,6899906537417474179206),(424,7121267468501616107654),(429,7084378482304959692964),(466,136897184047129),(471,1396149973036613654),(473,9408812373322172407991),(475,968382783818195111),(484,1013430327178862752),(485,75262753561000464883122310),(509,1008889887535603797),(546,119686534117683002794442758),(548,114860497212360430954651668),(549,828757450333233285),(550,1693419988264427605),(552,14124386227962115924295612256487645190),(558,6936818045462370312349),(581,89070240825411),(586,887298196832829572),(587,109412279795844),(588,950348591616016516),(589,1022406185653944452),(595,11953940561512800755716),(598,125907840114821),(600,125358554316997),(601,116561924366468),(602,125358017388676),(605,179227241021511),(606,1753287),(607,1884359),(613,517282369375199245499814467812648800165894),(622,14942340130748496445506),(623,1825580282690812405835944039596036),(624,923326993851793540),(626,869299743993495686),(627,986377388634980484),(628,89070240825351),(649,4605269957576641661647759859619637851299495942),(650,14794640053176776130566),(654,1648378493627318318),(655,15034097868),(656,89070240825423),(657,102815948365981),(662,12396644407632368042000),(664,1139511872942612643),(665,14027423888),(671,3434420939639401343435736071774076892465905668),(672,14647120165776485146642),(679,981902380739747986),(690,1008911877633646617),(691,1139530017032077461),(700,1008872295215046681),(706,1121499122492481660),(719,74960706550984906830979145),(722,117657945710681),(748,1139532213974704182),(754,129661795582611912733114394),(760,3434420939639604184864141953612790400483901444),(769,12986944725439058542621),(774,2150173130585465956269840052797468),(794,12617996332616766644249),(796,4464526443736230821913),(797,130857387729094),(798,208915598762029),(800,19737292142790171557908860174888274940958960720196609241120774),(801,1576312652513886238),(802,1576312652513853470),(803,1576312102422495262),(811,208915598762085),(812,106114751643782),(835,1062976521021980845),(843,423332035604668458008967032172087485792262),(865,124826092376219787239112746),(869,7859128224800969097373),(878,1393944955634238029669111417706056277599240196),(891,846779546565206189),(893,16040902830),(894,38052822938713582449111465738180673568),(895,17047437516),(897,215423631687444204203330945044),(909,12655015938597054988338),(917,136354878636151),(920,14647255291908456103990),(926,16711876791),(934,15053101678127867445306),(939,37783433363966485653487664),(950,4612231018859996028987),(953,247607956756579826726766428164),(954,14352044320389790793794),(955,14499438098204019703812),(956,15237560108916392214578),(957,8449410519962276364451),(958,14794586003383372529668),(959,14794766178158820032578),(960,14610172612439680614406),(961,15089733908562725355524),(962,15089787958356128956422),(963,299608089011346321410065956884),(964,11400650838089163898900),(965,3449173),(966,3547417),(967,15237708729900702588978),(968,23576710020813959689478148),(970,3252489),(971,3350793),(973,3219725),(975,3350797),(976,14351918195407746891782),(977,14462598659850004201478),(978,15385134061506068627506),(979,1076457628526428294),(980,15532708014095745040434),(981,71333523232275341860118673),(982,2474746155116667824822939088732185),(983,3481969),(984,1703885825068828578298268649308164),(985,136903627808949),(986,3252501),(987,3186967),(989,3252503),(990,1744480360882367976155257424183302),(993,3449113),(994,123709890945237),(995,208915598884965),(996,3219739),(999,10441334576763365851202),(1000,3416349),(1002,3514653),(1003,3547421),(1004,1947304454500553425822304321011718),(1008,3219749),(1009,3252517),(1011,3252519),(1013,3219755),(1015,17614096474918247351157474233877225490),(1017,3350827),(1019,3416365),(1021,3481901),(1022,3547437),(1023,3514697),(1025,37783433282890696774795284),(1026,140203236540591),(1029,140203705983159),(1030,139102919499930),(1032,207266331328604),(1034,3547447),(1035,206716306907221),(1036,3416379),(1038,3547451),(1041,3350847),(1042,89070240825416),(1048,176479737397336),(1049,3187039),(1051,3219781),(1052,3252549),(1054,3252551),(1055,16644866168),(1056,3514711),(1057,139104060465377),(1058,14499618272979467206722),(1059,14610298737421724516418),(1060,954829647429402649),(1061,774708206148550700),(1062,855787295844049043),(1066,139648849559684),(1068,84629271867924987473240072),(1069,12885893184),(1071,37783322642963599167496265),(1073,3383639),(1075,1026909785281298532),(1077,729668911339962396),(1078,2515281263158786803703400460992540),(1081,8486317514509389709340),(1085,963859390498111574),(1088,2535571098588731946571302363709446),(1089,3514721),(1090,954852191243370580),(1092,3416421),(1093,3449189),(1094,3481957),(1095,3383655),(1096,810737003167514676),(1098,864780198695960640),(1102,819744202422255670),(1103,1116981777828708472),(1104,37783433399989785114329138),(1105,729666712316706840),(1106,1134996176338190460),(1107,544758000333823975430472908932),(1108,136354743648359),(1109,9335047913376606036052),(1110,66801232054392092378579076),(1113,105015240040582),(1114,11437512784544503603222),(1118,990909029164671124),(1119,119697676230353639839383581),(1120,7859155234852317593747),(1122,8080529691580627828893),(1123,7674638256168252833925),(1128,1067470223769706644),(1132,14647012061241271173124),(1134,986391134744920196),(1140,16711950549),(1142,77077839386373590229467290),(1144,123155503849561),(1145,2548021),(1146,17114259615),(1148,4353710854812477866004),(1149,846844682201284956692020650015),(1151,1031448571831173253),(1153,67705823328126532246773849),(1159,8264961083725065166902),(1175,64683508779089959310008409),(1178,1582191373794443236556237485244420),(1193,7121298999746791473305),(1196,119860458913820),(1210,123709756711066),(1213,119860459044908),(1226,3286111874179291240596150509764612),(1229,119860459110452),(1241,12949965645805820968966),(1244,119860459126838),(1255,8154384221869138354346),(1258,1139532214243139642),(1263,1121517267924459668),(1264,12483231802),(1268,990912328638914717),(1271,119860459208768),(1276,121510330343571),(1281,554626153516774707917492453380),(1282,7010587004608242122886),(1283,56523776100114064710279313),(1284,7969952806628781662327),(1286,117659959255191),(1288,26598766346968594762637317),(1290,1031448573710205060),(1292,1040457422232387716),(1293,102762089264516543759417349),(1295,136354073247864),(1297,29319661151889998012088345),(1299,11438129791437348708377),(1301,1040432681274728624),(1306,1884281),(1311,1441205211435089945),(1313,855786745685713050),(1315,869298094524858513),(1316,564532698138107373520033136656),(1318,815240603533221972),(1320,139654957056188),(1322,15839568035),(1326,84628054283725385901481992),(1341,1139527265568399444),(1351,175926223028269),(1352,1441187618846335021),(1353,96723215991994990658592823),(1354,125356540370998),(1355,106389051204313617468227613),(1356,12618117933655130808342),(1357,58160661639863601241189436544296140825),(1358,16711876789),(1359,102770058275972434868215828),(1360,1013405584475791494),(1361,584365431650461100515561529484),(1362,3416373),(1363,4464643538975810011156),(1364,4462669911486872444990746554245260),(1365,208915598770235),(1366,3449141),(1367,139104060186805),(1368,139104060448981),(1369,2150158270771006118228631549427716),(1370,846776247694688277),(1371,864796144299327633),(1372,139654957113532),(1373,3416405),(1374,77076068507949713904205980),(1375,767587811868264345315175751730),(1376,3547457),(1377,1535763211222384672),(1378,169328482099220),(1379,9335169524311380041848),(1380,9335047913369357680668),(1381,169328750534692),(1382,11400574281844173340708),(1383,14647012050793696116740),(1384,1924905699427054138844654218362020541764606029068599607300),(1385,2629913),(1386,3088705),(1387,207262304419872),(1388,3383607),(1389,2629943),(1390,2039989),(1391,124259512238227),(1392,16711606453),(1393,869299194305093808),(1394,136903493353625),(1395,136903493345433),(1396,3416445),(1397,3121473),(1398,37783433305410892592562201),(1399,209461327675424),(1400,12483239994),(1401,169328750534676),(1402,3514709),(1403,3121461),(1404,37783433354950487688232980),(1405,37783433354950488090910740),(1406,1121515614495227976),(1407,63144820948320800601846590331817443373),(1408,20771662187728112083574090005259632685),(1409,4464643538976615301152),(1410,1387164214124494893),(1411,106390084249006641569308697),(1412,7859159751647963676829),(1413,1040449172807819350),(1414,3383611),(1415,262472608100405034160608231430),(1416,1711436586065502237),(1417,990910679572750483),(1418,2793781),(1419,3121467),(1420,17114341559),(1421,208923115102330),(1422,12581075792630986752020),(1423,11400484171913575448596),(1424,3210116305033915211784),(1425,118761685950662),(1426,3547445),(1427,846777897163399315),(1428,56826376503412194704334981),(1429,124259512524978),(1430,3449143),(1431,8707894651364618895525),(1432,66497856869815823421767813),(1433,130857387729062),(1434,3449209),(1435,1121500773102297238),(1436,11585253403306211369010),(1437,106389051217824416216391709),(1438,959370087072440467),(1439,626466878999102131233380147348),(1440,169882935984220),(1441,25692071982258723265708057),(1442,2892097),(1443,4612172457769041264672),(1444,1148520721666203798),(1445,2089023),(1446,139102516641949),(1447,614086265990507872682334429205),(1448,15385147560759205765140),(1449,125908175700131),(1450,9335079445721628975314),(1451,963870937719267480),(1452,138554371711148),(1453,2150158270771006118235229424582662),(1454,10367601628269349584918),(1455,2393542229418190921537392270819348),(1456,136903627808952),(1457,125907236061347),(1458,139102986444981),(1459,837758600931737658),(1460,7859114700806403817619),(1461,101715094208576),(1462,1387155418031472665),(1463,101715094208564),(1464,1026920231916568620),(1465,1139536614571606189),(1466,544986138285875268),(1467,2629941),(1468,139103590260893),(1469,869294245496012936),(1470,2531629),(1471,846777897163366547),(1472,2629933),(1473,1711436585125978141),(1474,982954919004746136508650536964),(1475,12544177830023884120084),(1476,12544182333624451440660),(1477,990912329042010260),(1478,17114341563),(1479,103366442524835),(1480,846779546229489707),(1481,2080889),(1482,828762948562706568),(1483,101167352012950),(1484,6789226075724264423568),(1485,37783433413511580186583125),(1486,3121433),(1487,106115154436246),(1488,11437512784544503603238),(1489,584377522457787383848156700692),(1490,9150400301163470823544),(1491,1387138925356941332),(1492,8053089726611606117099180201844742),(1493,563003285439946777),(1494,37782326356633139330547744),(1495,208915598639163),(1496,1711436583582261277),(1497,2398315446753187569689),(1498,88521357598816),(1499,1139511872942653613),(1500,1040432130243633288),(1501,16980222149),(1502,127008962543780),(1503,2398315447853504561184),(1504,1139536614974136484),(1505,129757876101316),(1506,56826413405900393277423750),(1507,9335119980317432512564),(1508,1031425481550176392),(1509,71333560175304735051776163),(1510,16711876761),(1511,11400484201054459166740),(1512,12544200349672429223955),(1513,106390084249003342833516576),(1514,101166882250888),(1515,1148524020670529670),(1516,12214804534),(1517,206716306915383),(1518,1693419988264427607),(1519,139102986444957),(1520,5172640921552978603837237143019640),(1521,1022438076189417620),(1522,139102986346653),(1523,139103321890973),(1524,139103321948317),(1525,1139547059462307960),(1526,139102986395805),(1527,139102516633757),(1528,102768029566469341289062420),(1529,126458334470357),(1530,15302393920),(1531,869299194305118383),(1532,1445722006745423892),(1533,1441205211434975257),(1534,9335025397028340605081),(1535,8412670144302153113621),(1536,6789194547778429411464),(1537,1121520017039089824),(1538,209465086230616),(1539,13909259411126936313876),(1540,12885426239),(1541,206716306915411),(1542,12752093228),(1543,1148522920890466438),(1544,1387141124380196884),(1545,4464508418342739378208),(1546,1031425481885761684),(1547,12751962140),(1548,1040457419145388178),(1549,11585104753182225391642),(1550,129757741351075),(1551,15237393441090730926099),(1552,208915598639155),(1553,855787295844180131),(1554,7121271969902220304520),(1555,102770058244438989998563353),(1556,815246651317002387),(1557,860289793879400594),(1558,106115691372688),(1559,169882936098924),(1560,13134568224771864559652),(1561,7969952822025031721093),(1562,106115490029731),(1563,990912329042010308),(1564,9335079442972849905874),(1565,120411020517574),(1566,1031448573777313925),(1567,125909249728645),(1568,10469974044),(1569,124259244089522),(1570,1139531116543770772),(1571,797232802361991302),(1572,4612235524110300315736),(1573,193137688850243785514731831302),(1574,106115624018065),(1575,972895730301067417),(1576,1387155418031357977),(1577,207261499015204),(1578,37783433354953237272592409),(1579,208915598770275),(1580,1396180759362289671),(1581,4612235516959917588528),(1582,4612172442925231693872),(1583,562985691509088301),(1584,7932928714643804045465),(1585,129757876101283),(1586,16711868569),(1587,217897094246408121622296969236),(1588,93393098625440303915671572),(1589,3514649),(1590,3088665),(1591,12483649703),(1592,71334187369106840803901597),(1593,8449626716386507464867),(1594,104465954168995),(1595,102761941677051505598177305),(1596,8117414157133615824917),(1597,139653412757623),(1598,136903627571353),(1599,7932955736791659724953),(1600,175926222888992),(1601,102762421346442267177951261),(1602,102762421305910970848714772),(1603,84628386424216046014742548),(1604,252563344724350988826827685894),(1605,7969961829224420925593),(1606,1441187619047448601),(1607,139650191532151),(1608,968375087236694163),(1609,12986944727638820331552),(1610,11843246595068828188704),(1611,8449455562006669402260),(1612,1031430430157873330),(1613,1040435979876753586),(1614,7859159753297432559773),(1615,16711852185),(1616,136903493427353),(1617,869292046472691846),(1618,11437373172956055093273),(1619,136904298913976),(1620,123705796304977),(1621,309521886043754414385807376404),(1622,118211594469399),(1623,123314344747336099095494722),(1624,1032535083446714748774889324564),(1625,16711688375),(1626,139653480751302),(1627,169328482099236),(1628,12544339963460102823956),(1629,11843201542577665228825),(1630,26296534919090384597680153),(1632,6899911045416557510813),(1633,1121499673590669476),(1634,129757876101284),(1635,1121520016568877213),(1636,35968790053255305612173320),(1637,4612235510914080219156),(1638,7932901677101242024083),(1639,4464643538976615415840),(1640,12544222866021097381913),(1641,1387137825643929625),(1642,11437512780696078565398),(1643,26598323611591230288461832),(1644,154485746171936),(1645,26598766324441800062976008),(1646,842272647731773588),(1647,29319587310865558299418632),(1648,35665710034614559919357984),(1649,26296534932601183614009369),(1650,16020111928430140967780360),(1651,15053020595190753755202),(1652,869298094323564692),(1653,1711436585864273949),(1654,1711436584387567645),(1655,74961665948361059875356820),(1656,4464643543925759844381),(1657,15495701921663319351328),(1658,4612100397977322299417),(1659,27808540860944495759736852),(1660,2039991),(1661,136903627808918),(1662,2040001),(1663,139652339515511),(1664,17047691316),(1665,1121499673456312468),(1666,1648378493627318335),(1667,10883930309550351187974),(1668,127007687327907),(1669,206716306989143),(1670,713079154663467799570886598672),(1671,93696104730988573316489263),(1672,1711436585126076501),(1673,828761849185075333),(1674,66497856833785376866992273),(1675,66497856896837421186056339),(1676,2810137),(1677,68311208692245968312369315),(1678,84628054283725385901482004),(1679,129757741858949),(1680,118761685925911),(1681,17114292407),(1682,1008892082800304153),(1683,2089071),(1684,4612231004565740625940),(1685,544983938993922068),(1686,4612235524110300184664),(1687,4390739469092807680020),(1688,7969817686545936883848),(1689,2398342471100536193044),(1690,12483076154),(1691,1040435979876753558),(1692,103367511405016791560798230),(1693,12544200349672563974164),(1694,7674638256168789745804),(1695,12544339963460102824004),(1696,15385147558010628513860),(1697,13909408032113864384580),(1698,208915598639149),(1699,1106041),(1700,4612231018860734283864),(1701,12544673261168878067794),(1702,3088727),(1703,127008962543789),(1704,15302344762),(1705,118761685459091),(1706,1582183947061197104456279076708358),(1707,207269015248949),(1708,1261056275853246471),(1709,11400619292548458135574),(1710,17047609535),(1711,12544222869320035377172),(1712,7822230220408129495172),(1713,56825896815999337094086801),(1714,117659958976631),(1715,136352395354232),(1716,8154447273364238590130),(1717,12214804599),(1718,175926222782481),(1719,14631403655),(1720,136352394838070),(1721,1387155418434150425),(1722,14610312254268725903426),(1723,129757741613229),(1724,11543715884),(1725,6936804533563640938629),(1726,1860053724232704050),(1727,65305221574669726230795419363173744660),(1728,84628312650750550461325332),(1729,1441187618846138393),(1730,1531272257522393108),(1731,1585320401054588960),(1732,801729803912790148),(1733,1261056276323049479),(1734,15237830327094399754299),(1735,31058292583779672107377354354880662830898529665044),(1736,71334666952927559860641949),(1737,1441205211435089949),(1738,175926222757905),(1739,2150158270771006118239079124484100),(1740,93701159931498304150749206),(1741,819754096349077556),(1742,7121289990347640938637),(1743,647231),(1744,138553096503420),(1745,9408708773487305965718),(1746,11437512782895235981337),(1747,1441187619047464985),(1748,8276064954694311554513083642109972),(1749,1062975419295498403),(1750,980472087565787576298069237766),(1751,124259512541362),(1752,425883413369146834369548369936),(1753,31060032041904160473561125012703293039438213578768),(1754,1396215947962236935),(1755,1531274456747122755),(1756,819754649997312054),(1757,8264956585624875040796),(1758,1040432131049029641),(1759,1441187618107891729),(1760,554629177676250378731163729936),(1761,76770700660638330011238416),(1762,75262569075544228357111832),(1763,386269332112014665571836854288),(1764,96725650673923516201844767),(1765,229256563753019),(1766,1387141124380139545),(1767,12986944727638819987479),(1768,562999987106652228),(1769,309521886043776930733535469588),(1770,124259512262803),(1771,37783433305407044301864985),(1772,1148541063234584630),(1773,12544457054851189850180),(1774,106390084249001692760350745),(1775,12544200349122673451028),(1776,1116992225403764856),(1777,103366957998189880329822233),(1778,55012803243485373355442204),(1779,465521072037501319192173183004),(1780,28412966877252667945926681),(1781,28683330126454147512456834814838538996538088325138),(1782,28683330126454147512456834814838538996538088325143),(1783,140203236270255),(1784,16711950551),(1785,169882935853115),(1786,4612235516959112183844),(1787,846777897163325587),(1788,7121294495048188510236),(1789,14499438109751106387972),(1790,76472897032374739971530886),(1791,262469585527588075253608267780),(1792,819743653069250706),(1793,693311711927117899916458008596),(1794,25942680003083386629978382538154258800297690316804),(1795,208915598630941),(1796,15384967403578830790681),(1797,11843192541426596880409),(1798,102816686710957),(1799,9408960997608574730392),(1801,136901748498605),(1802,25692072022796068251238425),(1803,3023169),(1804,29319587364910404303265800),(1805,7140274767832844158814675718635550),(1806,1441205211435089951),(1807,1441205211435032607),(1808,14056968488198980911154),(1809,1135009372893569078),(1810,139103322153148),(1811,1031430430157873300),(1812,9335038908376978964628),(1813,9335083946022519603333),(1814,990910679572963476),(1815,127008962560166),(1816,127008962658482),(1817,119860459159610),(1818,990912328639078547),(1819,16643981415),(1820,2039961),(1821,1139536064815923381),(1822,837769047567384634),(1823,1062975420973555876),(1824,75264340165654882039398549),(1825,84628386433217747979804692),(1826,1139536612759609522),(1827,2393557092557860895820887300947988),(1828,136904298897592),(1829,8032626513990533241755717719015430),(1830,1693419988264427545),(1831,35666447904377508301316118),(1832,1878047777414856729),(1833,2089190),(1834,16711868629),(1835,4612231007312170688537),(1836,940937193163728710173769506836),(1837,140203169145015),(1838,17114644663),(1839,194068164771872),(1840,12986944727638619004960),(1841,16980222140),(1842,139103523274924),(1843,29319587364910404303454237),(1844,981896881436541108),(1845,6936804533563976556697),(1846,990910679707459780),(1847,139103724937389),(1848,103367511432038939215175750),(1849,126458199982199),(1850,33249444896445932046254112),(1851,1582216129874555527191914881269764),(1852,29319919509901366918627353),(1853,12986944728738331959328),(1854,1139536614034538659),(1855,120960977117331),(1856,10256632915856673923093),(1857,108314244726917),(1858,101166211047557),(1859,26598766387492194846162952),(1860,25502392427),(1861,63140865323836744350787136037151031302),(1862,16711606425),(1863,9335169524312118607992),(1864,419240837358325359305714266051415610802180),(1865,954846687443263509),(1866,119997251088368065554096134),(1867,828753601908375684),(1868,828762948696850455),(1869,2150175607069896720337866078683142),(1870,435579043897361967706576557386363226685446),(1871,980563363679120083354257047618),(1872,109413689352324),(1873,208915598680155),(1874,11400650838089365364756),(1875,208915598770227),(1876,118780098020886115820675078),(1877,1711436586065600597),(1878,8302007727800892956829),(1879,68614657803417266240544902),(1880,103367511405016790554009622),(1881,7969822190145161576581),(1882,106390084249006641368277017),(1883,99517815881786),(1884,9408812373322172383384),(1885,125909248548901),(1886,1765463836863447070),(1887,262472306053458110236139733022),(1888,982944340424173133789904551940),(1889,234970917046957106232311787439121556788302328103043078),(1890,1927051767548320303795608844550148),(1891,6789217065776431997076),(1892,2039897),(1893,7084364974254520827968),(1894,6936818042713188614298),(1895,1062279495530088269697377804308),(1896,1026926279700283441),(1897,954868685662224433),(1898,963875884916981809),(1899,14056905428458348773412),(1900,1121499673456255109),(1901,1139515171880214682),(1902,68915450169053607925415964),(1903,1657456061760274480),(1904,1148522370128240802),(1905,139650124783762),(1906,1031425481549873285),(1907,76473302878764807875084435),(1908,1040432681274720406),(1909,1022438075987951764),(1910,125908376854661),(1911,828759100070363269),(1912,101166680776837),(1913,8523427191929986457664),(1915,1148519072331612335),(1916,4612172460518357049369),(1917,828761848245624979),(1918,101167352135815),(1919,8412688192243149996164),(1920,229263006474348),(1921,950359038251647110),(1922,7859263336088861835398),(1923,534854479576774011424604758040),(1924,140200014643334),(1925,1013430326775750810),(1926,11363649242107862163476),(1927,104465954168967),(1928,309521886043736399437541646361),(1929,2474746155116704740840080767598614),(1930,828762948696850591),(1931,14362288214),(1932,66497819940297229112336524),(1933,16644882552),(1934,15973802147),(1935,1135037411917013169),(1936,869295894159302789),(1937,118761685827763),(1938,139104060399829),(1939,64381941452015000288903220),(1940,102816686727343),(1941,9150359745673321422885),(1942,74961259858751870397988984),(1943,127008962560183),(1944,1116993324915392632),(1945,1657385143259897873),(1946,208915598770259),(1947,35665710021103761037115412),(1948,828761849185116293),(1950,990912328639144093),(1951,66499000599488434212601996),(1952,7010605019008093888666),(1953,127006143783075),(1954,76171513961048242526593148),(1955,1013430876867133593),(1956,170158797699037393845380075860786378047494),(1957,1711436585126076493),(1958,77077323008149414388957321),(1959,56826413396900891879309452),(1960,126035128867282862048190484),(1961,8707709976289488380037),(1962,102763306790159455309299732),(1963,8449599694786998206597),(1964,465521072074435340836689854492),(1965,113945870671136570301128724),(1966,102763085406710922584956953),(1967,1139536614571483293),(1968,983017480915911201266231123974),(1969,1139532216055283766),(1970,1878069770264682516),(1971,76473007690308537896304796),(1972,208915598860396),(1973,136903761911961),(1974,136901815607459),(1975,17047519335),(1976,37782916796572980434305056),(1977,11437373172956055117849),(1978,1135043460841013357),(1979,8523197496257114570915),(1980,9150269673679700271125),(1981,65305221540006800557070358328972984324),(1982,846779545894019135),(1983,136903493476536),(1984,127007687401635),(1985,1860020734655774742),(1986,176475307679764),(1987,26296534919090384597655577),(1988,846777347407757476),(1989,144294678971646624732516993322805295824902),(1990,71333560125763489279156357),(1991,968389381894627481),(1992,1012664271464551554390421651462),(1993,1031427131153162388),(1994,123709488275654),(1995,9334894775594569318548),(1996,11806353092076055748637),(1997,6789226075724599992467),(1998,1711436586065584219),(1999,959382729979379844),(2000,1139534415078629557),(2001,208915598884909),(2002,1711436585125912605),(2003,208915598516253),(2004,66497856833785376934101125),(2005,93696104699460626273296406),(2006,208915598639181),(2007,208915598680141),(2008,20771398447066532342024390612902699014),(2009,284378992093234247449779208708134702832377378155773958),(2010,35666521794940442994188313),(2011,123615100264523036400721926),(2012,7121298999746791448729),(2013,175928370536465),(2014,3434452247611263752108058764759410025710010372),(2015,139102516519069),(2016,139104060137645),(2017,139104060137653),(2018,1441187618846335024),(2019,139102986395829),(2020,102762421292397422382063641),(2021,842274297670320278),(2022,76171514105143635567362132),(2023,139103053717532),(2024,121510330073116),(2025,12986944728738331992096),(2026,9150580424255361155100),(2027,9335119972063175688236),(2028,4390617852658932023328),(2029,8154280603887161753628),(2030,963886880704618580),(2031,1139547060267884664),(2032,1013430327111540893),(2033,9335047916675745185856),(2034,1012654901366972714194714017796),(2035,8523427187534691762322),(2036,1139547059999383672),(2037,990910679573217413),(2038,9334921797191997849757),(2039,30528513261097222461079577),(2040,84628386424216047893815318),(2041,11419197076557505870962197447618498712027061600260),(2042,8523427187535362965650),(2043,139654956810397),(2044,9335065932722917834780),(2045,1135024766056366199),(2047,125355198398596),(2048,208915598860389),(2049,963875885588340800),(2050,118761685926023),(2053,1040457420286353540),(2054,124258908332215),(2055,1867897),(2056,175938973736992),(2057,77072599961546025733398548),(2058,1914090322020401200),(2059,72237302579017722930528288),(2060,1135044009590227040),(2061,981896878751776840),(2062,63140865403070649336481619414113042438),(2063,1139547059998924920),(2064,1139547059998621724),(2065,117659958960200),(2066,119861130395734),(2067,1139532215987970132),(2068,1116958684258934809),(2069,1013428127954256070),(2070,1441205211434950681),(2071,1148557007965921465),(2072,74961702810315758464843860),(2073,1031441426414936228),(2074,42041865882160797424355249276932497428),(2076,15827743316089871466576),(2077,139103590686925),(2078,139103590588621),(2080,208922041360443),(2081,125908712857797),(2082,69219341839938246098862212),(2083,123159933714528),(2084,309511609325692407407106564116),(2085,9408956496756249395319),(2088,9408956487960156373111),(2089,9408852905719825440948),(2090,614086269680437693564396380280),(2091,8449622216636043550933),(2092,124259243802771),(2093,139645963116569),(2094,9334908288042517373082),(2095,4543804502870635766708869174321300),(2096,74961924243311589108146296),(2097,16643981413),(2098,136354743648329),(2099,1117019715543687288),(2100,1148520721598955670),(2101,9335061429124230455392),(2102,15033376864),(2103,1040457422299873463),(2104,1040449173948670038),(2105,77076917076156864342171673),(2106,1040449725718257785),(2107,1441292075001192473),(2108,9150616509127808974957)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x159265fcc6b02e1 0x252a708d05b1632 0x17f42ff89c717be 0x26ec0808d2f0bde) (w 0x1ca40b085bb1c22 0x416c6ec85650af2 0x5862b285790e52 0x2a2a2b2cc8f1515)) (q (w 0x19bc757457998f6 0x187c2df85430e46 0x37665f68968991f 0x17bc63581710422) (w 0x16d45b68d2f1012 0x4d46478a630202 0x58438683750782 0x1c9c537891f0552))) (q (q (w 0xf02708c3a51516 0x323e6fe871f191e 0x15242f681a31ecd 0x1b8c34486ff1832) (w 0x28ec7e48a810cd6 0x2bd463b849d0eba 0x2db469788090bde 0x323c53181010b6a)) (q (w 0xe04385870d1c22 0x27fc48f82a902c2 0xe94545872714de 0x150c8378c38991f) (w 0x29bc0b0861f0b7e 0x37f61d28a8b0e4e 0x2a043358d5d0d45 0x202457a8a3b1f92)))) (q (q (q (w 0x323c6fe8a6316da 0x323e154870b0e1a 0x197a6aec1151e59 0x10b455086ed0a0a) (w 0x384602d82bc9bfb 0x2af466483010606 0x169c7178dfd12ca 0x1dac2328a37097a)) (q (w 0xe0430f8ab10ec2 0x29ac48b81610552 0x38bc53e4cc9874a 0x1c2c51b84bd1f92) (w 0x2db44048af5074a 0xaa43868cc914be 0x33261d289fb191e 0x177c168818d0c1d))) (q (q (w 0x2bd41f483eb1712 0x20044048d2f161a 0x2db44f080a50b66 0x74c51b886f0202) (w 0x1cc452f843708be 0x33242bb81cb0ed6 0x292c50e8915122e 0xe0438587090e1a)) (q (w 0x1a3c32483a502ba 0x584647874f0746 0xe040e58f1685a3 0x1cc6393816102ba) (w 0x2a3c5338fd71745 0x4042da8bf90d6a 0x1c9c38589f314ae 0x28b2437c76b086e))))) (q (q (q (q (w 0x402c82c4cc98d76 0x19ac344828b1832 0x12748078d2f8552 0x2db44048af518ee) (w 0x332438585b50e1a 0x323c168873110de 0x1cc68008a7c85a3 0x1cc2437c3a520cd)) (q (w 0xe1c55688c920c2 0x5841d2870d169e 0x2a2443785770aa2 0x2c6c5d1486f874a) (w 0x1674398870b0e12 0x232408083a514d6 0x1cc63868b6d155a 0x31dc53e849d1a5d))) (q (q (w 0x1cc451b85b31f92 0x202457a83a50e16 0x21bc52f870d16da 0x1cc616883a51512) (w 0xaa483a87271615 0x16d4424486f8e62 0x2c2e35d8a389093 0x1b1436c868712ed)) (q (w 0x232463b8f69093a 0x2db44048aad15ea 0x1aec385870d145a 0x21bc585900f1092) (w 0x1c8a168c2d10e62 0x30fc44f873181c6 0xbe453585bf0b1a 0x2b646cc486f8aa2)))) (q (q (q (w 0x29f4800870d1186 0xa54151869d10de 0x5740e58a890b16 0x16fc2c681350702) (w 0xbe42b2816114d6 0xe9416889c50e5e 0x2ccc8324b1b8aa2 0x2c6e1d28a371636)) (q (w 0x41947f3801b10dd 0x28dc58d869f0d36 0x29ac17c85bf0b16 0xf8c0b089c50e5e) (w 0xe94168838102ba 0x1cc444e469b8aa2 0x2a54437c543187e 0x2c8c50482a30d3a))) (q (q (w 0x1a763948d650b7e 0x19ac7f3801b10dd 0x16fc504869d152a 0x58434d87291aca) (w 0xb441c0815d07c6 0x1a1c4c3469b874a 0x1a767b486c50db2 0x287c1d785491959)) (q (w 0x3da2437d03b1696 0x1a7c4378a8920f2 0x1cbc535866b0ece 0x200456c8161074a) (w 0x1c345b68aad1192 0x3f2451b486f852a 0x36ba504c3a50e16 0x3f9c2a485ed01ca)))))) (q (q (q (q (q (w 0x1a74544903b143e 0x3d7463b85ef093a 0x19ac4378a370b66 0x2bd44648a0914fa) (w 0x2db45358809155a 0x1c344e28a5f0e5e 0x5741f181610e16 0xe9416885650702)) (q (w 0x2a3c4b6469d8d36 0x15943b584371a9e 0x1274556882b074a 0x2db44048af518ee) (w 0x16d44d7870b0e1a 0x1a6c34e87291376 0x3f244da486f85a2 0x202457a886f1382))) (q (q (w 0x1a7439489bb16da 0x1c2c38682d10d36 0x15e672e857885a3 0xb44541872d138a) (w 0xe942bc469b874a 0x1a6c39287291386 0x414c83942d185a2 0x5841d28a8b0702)) (q (w 0x2ce482a457985a2 0x10dc2278bd713c2 0x2bd47ae85ef0ed6 0x2db44008809161a) (w 0x1c343358805045e 0x414451b89170e12 0x297c0b08a8b05a2 0x29f20b0c3a50af2)))) (q (q (q (w 0x297c51b81611fde 0xe94385870d0af2 0xb441d28a8b2096 0x1ca458c8bd882c3) (w 0x586168905b02c2 0x1ce40b083d11289 0x15bc08e8964845f 0x2a2a168c5ef0c0a)) (q (w 0x10415c422f845e 0x1a475981851166 0x3a144598180874b 0xaa41df83bd1456) (w 0x2a2a2bcc069079a 0x319467f469b99f2 0x8bc5458161128a 0xe1475d8556845f))) (q (q (w 0x233c4648b250f16 0x21be1078ad08d3b 0x11c242fc5ab10bd 0x74c5024a0996ee) (w 0x184461b4ad19dfa 0x2c6e34586e7143e 0x27825a7c6e50d15 0x170c1684ba39a46)) (q (w 0x15dc2fe8a5f05f2 0xd54600889e85a3 0xe94798444b8896 0xf3448b83bd077e) (w 0x1cae833872a9803 0x245c1de85791e61 0x1d4a61bc2a9079a 0x30da647c49d1dae))))) (q (q (q (q (w 0x1041614c3782a2 0x30dc25f8590995b 0x5844a0872b02a2 0x464086889e99ff) (w 0x366611881811a5f 0x1564679c78b19e5 0x259410b81050bfe 0x1c2c0358d991bfb)) (q (w 0x2b42757c1611282 0x12fc53a8eaf076e 0x170c2e38a5f146e 0x30dc1e681510b2a) (w 0xa840b089410e56 0x3abc53a4cff99fe 0x170c2e38a5f146e 0x30041bb81d30b2a))) (q (q (w 0x54467f83bd077e 0x25044fd83cd0e56 0x8bc0b08cf9122e 0x1d74792906a8e57) (w 0x1c247554c019562 0x55600a815499ff 0x3d22755ce631cd1 0x1d54744843f0dae)) (q (w 0x20ac46484730ea6 0x3f64556820f043a 0x3abe384870d070a 0x5400e801f10cd) (w 0x232470f901c9d77 0xe147578aad1056 0x24e2757c7090e1a 0x28a76bc9270e5e)))) (q (q (q (w 0x38e476b4ef58462 0x2f3c1c34ed782c2 0x11ca5e7c70b0e1a 0x28a78bc43f0686) (w 0x60c0c4814f00d6 0x3cee5a58a8e9e5b 0xdfa7a4caad1056 0x15246d7861b1e7a)) (q (w 0x28643718011002a 0xe141308cc51cfa 0xd1c73389211e92 0x24ec33583810e1a) (w 0x1cdc2e089371be2 0x31940b08e6f1246 0x3d26117872b1dae 0x250c67f85fd0d39))) (q (q (w 0x170449d89371e92 0x1cdc6328df10b2a 0x584385870d0cd6 0x228a34ec72b1dae) (w 0x1adc4984f49803a 0x5847b3c93d1ebb 0x1cac76b869d18ca 0x2dac63e90028d3b)) (q (w 0x1cac0b0869d1256 0x249c396893e8d3b 0x58434e8e7318ca 0x10e44f0469d8e56) (w 0x3b5e3738a1e927f 0x227a5e0c2851781 0x38127ebc28b04f2 0x157423a84f9005e))))))) (q (q (q (q (q (q (w 0x1f5457a882b037a 0xd0c1c38809155a 0x399c08285ff0696 0xbe385870d042e) (w 0x1b14693cd270e0d 0x98441686850f5e 0x261c1a38fd908f6 0x28dc10b85291782)) (q (w 0x5844a08bfd12ca 0x27ec117872f14d6 0x27143968a830cd6 0x25925fec69d0e56) (w 0x292c1738b79005e 0xbe34e89fb122a 0x3cf42c681fd08d1 0x152430d85ed0ed6))) (q (q (w 0x347c31784b283fb 0x7f4747875d1786 0xd1c7338965100a 0x2ff452f802f130e) (w 0x2a0c117870d0cd6 0x27143978a6b0e5a 0x7f634e89fb0e56 0x2ff62a18fe91871)) (q (w 0x7f634e81fd107d 0x4d4138824b074d 0x3b5c2a48b4b0b1a 0x2b64338822f05ce) (w 0x2c941c380311186 0x1f8450e8eaf0e1a 0x292c70f8fbb0f46 0x233c5608f17122a)))) (q (q (q (w 0x1cbc53582d10eaa 0x271438481611282 0x27ec0fe8a890e56 0x3cec4c343a78d3a) (w 0x1f841d386848fc3 0xb443aa88cf1582 0x250411787090cd6 0x29ac3968a8302c2)) (q (w 0x271475782610e5e 0x28740fe8a890e56 0x1a744fd89151496 0x3d1a0fec69d107e) (w 0x1d9c37c822d1fbe 0x1d9c11742d1922e 0x25941858a5e874f 0x140c50f86150792))) (q (q (w 0x1be411686611e8e 0x245c384870d074e 0x7f453a82d11512 0x1cb4541872f14d6) (w 0x5844a0872b138a 0x2a4a0fec69d045e 0x1b1420c87071c2e 0x1bc480f875d0ec2)) (q (w 0xd1c73389650ece 0x8bc386802f130e 0x29d429485c314be 0x29ac0fe8a370b8e) (w 0x27140b089410e5e 0xbe34e89fb0e56 0x1e2c2ab849d0d11 0x33fc75788c904c2))))) (q (q (q (q (w 0x19ac0178a890bfa 0x245450e8a4b0e16 0x297c2ca872d1506 0x171c53a89fb0b86) (w 0x27143978a6b03fa 0x1a740b089410e56 0xbe34e8a3720ca 0x8ac05141fd99fa)) (q (w 0x3ac0c0422d847a 0x1bc419e87568617 0x245c6f78f2c874f 0x5ec2c6469d8b86) (w 0x227c4c382a3184a 0x3ac09081111e1a 0x1d4c4678b250d3a 0x150c53e87090e1a))) (q (q (w 0xbc0b089410b86 0x2014796417b83fa 0x5844a089170cd6 0x30dc4a0469d83fa) (w 0x3cca395c16103fa 0x1a3422286f10d8a 0x9e41f58acf1666 0x227c4f082490546)) (q (w 0x80c0c5819b033a 0x20140358bd70146 0xbc384870d00d2 0x245c48a8a1d1496) (w 0x271433581611282 0x2f4c24e830b03fa 0x1ebc44189650aae 0x41407a8b0d0f16)))) (q (q (q (w 0x232446588cd020e 0x1c243aa88031186 0x5840fe89410e16 0x66e39585290bfa) (w 0xc2e15483510581 0x6044b280c71fd9 0x8ba222c0eb020a 0x4082395c02f1632)) (q (w 0x297c2d59035020a 0xbc8178a371fd2 0x1cbc53582d114ea 0x5844a0822f138a) (w 0x2f8452f47e183fa 0x1cbc535802f045e 0x40d2549c1fd138a 0x3ac5f0ca370b56))) (q (q (w 0xb4453a802f0306 0x8bc4e2872f14d6 0x1f840fe81611282 0x40d2612c72b1526) (w 0x16543b58bd7088a 0x29d40178917184a 0x27143978a6b05a2 0x7f40b08941045e)) (q (w 0x30963958a930fc2 0xb4453a8be1005d 0x8bc4e2872f14d6 0x2a4c0fe81611282) (w 0x30de020889e97c3 0x1f840c480eb17c1 0x7f439581611282 0x2f84082896499ff)))))) (q (q (q (q (q (w 0x2a4c3f0832d084a 0x7f4017872b184a 0x1f8680f8760865b 0x113c1bf825b1c5d) (w 0x161c2c4876b0e46 0x30940a5832d19fe 0x1cac4e2872f14d6 0x7f44a0802f0702)) (q (w 0xcb6335822f02c2 0x2daa2c3c76b045d 0xbc0b0894108da 0x170c5fe458983fa) (w 0x2f3a549ca6b14be 0x111451b85ab0942 0x5840fe8941005e 0x4cc0208f20979f))) (q (q (w 0x19647968489084a 0x11645eb8bcf0296 0xb4453a8a7d0b0e 0x1624549855114d6) (w 0xcb439589c50e5e 0x8bc48b8def045a 0xbc0fe81611282 0x3cac1c542d18702)) (q (w 0x2c9432c84890846 0x1c2c386855b10c2 0x2f3e0fe8917005e 0x52c2128d9d0361) (w 0x3ac082844512ca 0x11642278bd7179e 0x165451b84a10b0e 0x29ac2c48a9305a2)))) (q (q (q (w 0x29f439589c50e5e 0x8bc6f7822d065a 0x7f44a08917005e 0x20c0d8422f82c2) (w 0xb4615483508363 0x7f401790511515 0x5840358940865b 0xbc545858717ae)) (q (w 0x318a222c1fd122e 0x2f5c28f80d1060a 0x7f448b8a8b0b0e 0x31cc2c4802f0912) (w 0x15ac58d472b8cd6 0x10d413e872b0cba 0x52c090811d113e 0xe0422281870312))) (q (q (w 0x161c227866b045e 0x5844a08a8b065a 0x1624017848903fa 0x29d42d5819a84fb) (w 0x8bc54481871e9a 0xbc2c38a370b12 0x5844a08a8b065a 0x3ac401419b83fa)) (q (w 0x1c242fe85ab0d3a 0x8bc54485890e16 0x7f4545832d146e 0x1a343628af8888b) (w 0x4cc21a82910086 0x17bc0c480eb03a2 0x111453a865d1e9a 0x9f452f819b0296))))) (q (q (q (q (w 0xe04384870d0912 0xcb42c481611282 0xbc5458587089e 0x19640fe822f1512) (w 0x2a2c2c3891708b2 0x1d5a0cdc1fd005e 0x3b0c6f58315063e 0x193c24f81e90bc2)) (q (w 0xfa41f5855717a6 0x2334586878b1106 0x41407a88c31192 0x17f429488030eaa) (w 0x171c51b8a5f14ea 0x2940cd85950b86 0x10dc2278bd713c2 0x1c2c384870d0b0e))) (q (q (w 0x245450e8a4b005e 0x2a240b08941122e 0xcb40fe8a8b045e 0x297c42f8a368337) (w 0x1b44196858902f6 0x2a24545819b14fa 0x4ca0bdc1fd045e 0xf2430a869f1d0a)) (q (w 0x1d9c2978a1f1876 0x19747a686610312 0x2f5c0bd8a751aa6 0x245c01783810b0e) (w 0x162454581611282 0x29d2099c1fd065a 0x171c51b8a5f10be 0x66c53e81330b86)))) (q (q (q (w 0x2a240b08941065a 0x8b2099c1fd045e 0xbc54581331bde 0x5840fe8941122e) (w 0x2a0c3968d708267 0xbe01781fd0266 0x34da099c4af1865 0x3a841de417b879a)) (q (w 0xf3415485791c5e 0x7462fe8bae8337 0x7f64b685d916e5 0x28a117c62f0029) (w 0x18bc4f7427d833a 0x7c7a442918c36 0x2140ef431f802a 0x10c344432d8c5e))) (q (q (w 0x111635d89308793 0x402a0b0c02f02c2 0x127e38f82a911fe 0x41c22b5c3bd201e) (w 0x15aa2c3c02f0e4e 0xbc0b08151079a 0x1ca45ec82a90b0e 0xbe0178a35005e)) (q (w 0x58608b812b1b11 0x2e3c1cd8c370731 0x1864315899a8ad7 0x152c0a9858c8b0f) (w 0xe741438efe8b13 0x7ae0f58dec8cc3 0x1a7613b8287113d 0x221234fc5451e79)))))))) (q (q (q (q (q (q (q (w 0x2292386c10d0232 0x227a395c10d0232 0x1c32396c10f023e 0x3d841c2470d823a) (w 0x14469c89048eaf 0x1464644485f809a 0x36e0cb80da946b 0x20920cbc2831109)) (q (w 0x3543d84a938d76 0x17fc0828d3a81ab 0xf0412c83fc8f63 0x6846b180a284b3) (w 0xcc41fe4af9802e 0x160a198c45b077e 0x8ba22dc04d00a2 0x2aec54f422f8c36))) (q (q (w 0x186c8234a9f954a 0x2f3e5fc84729637 0x2a645f0cd4d0e69 0x30961128ef497fb) (w 0x30ce03582310301 0x28a453c499114d 0x4646198181044a 0x47c1ce4c3780d2)) (q (w 0x33fe44188b89913 0x347e13b828710f5 0x34de13b82871109 0x34ee13b82870041) (w 0x320a6a6c2a50571 0x28a6b1c5ff19e6 0x9d415c834d06aa 0x36763588a3a9ae3)))) (q (q (q (w 0x37b63908ea11915 0x6140c180c51731 0x104c1cc4def82a2 0x153e2f5854e9c2f) (w 0x3f8a750c1f10afd 0xf4439d4eaf8c2e 0x3c3c7e5846a87a3 0x15402b809b013a)) (q (w 0x11ae090889e813b 0x3b0e1548c191771 0x15c26b1c2171ac5 0x15413b8f03092a) (w 0x48c0c2839d1e72 0xa247cf8efe80ab 0x14c091839d04ee 0xd1c581405380d2))) (q (q (w 0x191a781c98b1deb 0x1b947e04f2b8a72 0x3d1e1b787229e7b 0x3e5a7a4c0b70fb1) (w 0xfc25a4f4d86de 0x13402783ae9ec3 0x3e461078f909f2f 0x41aa7cfc1051589)) (q (w 0x4647d44fc18c2e 0x3f2e146839e9f53 0x11d27eccd210755 0x3fbe0828fed9f0a) (w 0x33da5e5c27b1795 0x8bc5b94ffd8a76 0x10b44b5422f8832 0xdf456f50018856))))) (q (q (q (q (w 0xf661ec873a95bf 0x6b26bdc11f1af5 0x3d45e841ad83fe 0x400e1bd872297a3) (w 0x6b61fe81ad0805 0x18c2803c37d0e45 0x76404482fb115a 0x98c1c242fb83aa)) (q (w 0x2c9c7ac48ad91b2 0x22727acc94b0856 0x10ac5938277050e 0x3d3a7acc94b1eb2) (w 0xa8c3524f4f869a 0x39ae1ea8e6aa013 0xd1c6498b4508ed 0xe6c1b9869ca017))) (q (q (w 0x40765c7872d0742 0x1952817cde10739 0x3d47fe50358172 0x2c5658a855e9ffb) (w 0x3ea281bc24b0539 0x155a7d4c1a50c36 0x2324445878b1862 0x1e045d487569117)) (q (w 0x31044b247578f46 0xe7414486609753 0x48c02980550a8e 0x1562a28e2880a7) (w 0x19861b9810f0739 0x30c613a82a30579 0xe72714c2090ead 0x1ba43b1503b8e3e)))) (q (q (q (w 0xd1460947638c5e 0x98c3bb87a3043a 0x40263379008a07f 0x28ea825c42b1fed) (w 0x2d02826ca810d6e 0x3b1a827cb050dbe 0xfec49b4ec78236 0x31dc49643fb8b76)) (q (w 0x4146248848d1416 0x32c27fec3651ff9 0x186c18f4cb1954a 0xaa41ad50538c5e) (w 0x17ec2938654a0ab 0x18ce6b486328bf7 0x183e5c485df0c1d 0x18ce3b08e630c65))) (q (q (w 0x35a629c853b0329 0x3d941c385f71b2d 0xa547084d97954a 0x23642a087789c23) (w 0x3e2e31e8f8a8a83 0xe6a82dc6e30ec9 0x3712830c36d078a 0x1b946bb4dc587ae)) (q (w 0x362c636844ca0cb 0x285a636c5af122a 0x419e249848d0cfa 0x2ede1b683c3176d) (w 0xe6a835c0251ced 0x212a838c36d0786 0xe6c143828106e6 0x41ce7b683d71a06)))))) (q (q (q (q (q (w 0xd2c2958c9508f1 0x10412b8d88992b 0x37c1e28cc3013a 0x363c65c409da0c2) (w 0x2e3c6dd839a84af 0x416a6c7c36d0786 0x222c3a8505b8c5e 0x41d63e887c09117)) (q (w 0x3b7283dc5231749 0x3b764b089830a46 0xe623dec04d0f79 0x3d1283ec40f051e) (w 0x41ec4b24f458822 0x2e944b2507b930e 0xfe01f84b2a0ff 0x271a259c36f1c2d))) (q (q (w 0xd42af4e178786 0x420e1b389e0a103 0x10406e82550041 0x330c59b90610772) (w 0x153400e4255878a 0x417c78c80e90112 0x9fc60e40e98342 0x421610c87a2983b)) (q (w 0xa0413b82871095 0x14dc2cd85589097 0x4226143886aa10f 0x4ba845c09f05c1) (w 0x1d52846c04101ba 0x181c422508f8bee 0x14c4396839aa123 0x9dc45250938852)))) (q (q (q (w 0xa3413d889ea12b 0x42660358188a12f 0x6ba157c2af1d05 0x2ba458841af8bd2) (w 0x3a167428e969d07 0x2c4284dc84d0d39 0x3a246cb509d95d6 0x18466d4d9795d2)) (q (w 0x2e740b8509f8432 0x38242518d96973b 0x16cc67a86070202 0x30a46f28cdc8947) (w 0x189400e50a19296 0x20c5e250a38c2a 0xd446c50a583b2 0x42a62968706a14f))) (q (q (w 0x42ae0d090a303b1 0x76404381a11121 0x76a856c52303be 0x94414e50af9542) (w 0x36b61058daca163 0x2c42859c1e90fb1 0x2e7610880fb173a 0x75285ac12510f5)) (q (w 0x22400e50b787ee 0x22748518f199e32 0x148c850828d072e 0x2fb21cbc94b12da) (w 0x1ba44dc50a18c4e 0x7400a901aa173 0x16662cc8c84a037 0x11d41a583431c51))))) (q (q (q (q (w 0x38a65608b2508e6 0x23647488dad1ad9 0x42ee1af8b6c9adb 0x3212842c20b2109) (w 0x16cc10880fb163a 0x3a1481d88fe963b 0x32161eb82891d2e 0x210e37288431781)) (q (w 0x77c5e0c087113d 0x40ee2f78b749d0b 0x95a85ec5b50e69 0x86458142578e22) (w 0x236c4b98db11d16 0x1cd44588ae91d12 0x38361e18e0ca17f 0x11e610c834b08f1))) (q (q (w 0x28da6b6c3631ad9 0x31446b68035184e 0x2b04592878b16da 0x245450e88cf1192) (w 0x127481d4c279496 0x84407d8170a077 0x35b401a855aa183 0x2b045538c510e32)) (q (w 0x22c455d88bb164a 0x35b608085b50e6a 0x11ea861c211199d 0xd941c34215842a) (w 0xae2863c0f5218b 0xdb46dc50c980d6 0x3d862868f609b73 0x3f0261ac41f1869)))) (q (q (q (w 0x19241fd4fc18c3e 0x2e860178ba087f7 0x33c245ac02f1169 0x19b46394cf1805e) (w 0x167e2db859e98e7 0x3ce2865c61b1ebd 0x103c5e54f3987aa 0x11761ba845c9797)) (q (w 0x1d8a51ac0511469 0xbc7274763885a 0x3cde0178f369c9f 0x23fa7dac72f1f69) (w 0xf3456850cd8cd6 0xcc61ba833095a3 0x30da6b8c0191ae1 0xdb412a4c37801e))) (q (q (w 0x40761ea901c84ab 0x3d127d4c4151f51 0x10b43f04f4587ae 0x42ae20a90aa8fc3) (w 0x23e2553c02f154d 0xbc5af48f9805e 0xde145803696bf 0xe922bcc00f0af1)) (q (w 0x105457c43a5801e 0x9661bb825895f3 0x41aa029c3d500a5 0x1054856506b814e) (w 0x3d2628b8f48a15b 0xc2a670c02f19c1 0xbc861430b878e 0x2761b6809ca187))))))) (q (q (q (q (q (q (w 0xbd23d6c72f0f59 0xdbc83e42f5812e 0x1ec62cb87b0a0fb 0xbaa025c04b20d5) (w 0x87464a42eb8e8e 0x3dee0838f7a992b 0x3e2a17ac4e305e9 0x9a481f4f8b867e)) (q (w 0x11cc05a90b2a07f 0x40744d3506b88ea 0x14e42f2501d9282 0x3a166978e848bcb) (w 0x39aa859c7130755 0xe82735c41906de 0x2d147304e3d9c7a 0x2d162ff821708ee))) (q (q (w 0xdb476d809d07f9 0xf2450a50cf8826 0x5400f8d888793 0x39e073854ea1a3) (w 0xe822a7c5ff19e5 0x2e3c5938ba50d3a 0x2d765ae90c0974b 0x41ec679c28119b9)) (q (w 0xf0c1dd50d3930e 0x54c0208d88a1ab 0xe641cd8b8f1e1e 0x3ba2020c3c321aa) (w 0xf0c64d41538786 0x3c3e35a8a169dd3 0x425a1e0c2a90781 0xa1c84a50d7a156)))) (q (q (q (w 0x1acc3558a32a12b 0x4ac08b88a2a1b3 0x3a64fc80e8a1b7 0x437608a81271145) (w 0x437e5478b77196d 0x48424c8c73003d 0x31ce2a290430aea 0x12fa870c0450929)) (q (w 0x4442354e319c62 0xa5456c8ba08223 0xe641b88a4c88d7 0xa0421390e38742) (w 0x16e42d38a64a1cb 0x43a62088c9ca1cf 0x15b47f581150929 0x3ac67588ca4a1d7))) (q (q (w 0x43b608a81270041 0x15ba877c12703bd 0x3e47f650eba1d6 0x218c7584fed8422) (w 0x415a758c13d15b2 0x168c5174c3b9876 0x415e8738a3121ce 0x281a584c4111611)) (q (w 0x42ba503c083216e 0x2cf42b550af8112 0xdd41e190e88ad7 0x17dc29c8802967b) (w 0x150c7188c3aa16f 0x1b3c6734c3b8b7e 0x1afc1784e318dc2 0x77c8558bc0a1cf))))) (q (q (q (q (w 0x33025e0c523082a 0x33061ba82890786 0x227a874c5f31c61 0x2c22878c12b022e) (w 0x73c2f64b0986de 0x266a87ac59321e7 0x3db444250f78c2e 0xf5c2158ed9164e)) (q (w 0x104c2b38f4ca1f3 0x43ee2948e789e9b 0x2c240ec81a10d39 0xf0c2b550fd8252) (w 0x35745e0456b86da 0x104420789469783 0x44061a58756a1ff 0x2b645748c211949))) (q (q (w 0x55a881c8271052 0x7444e415788ba 0xbba882c96d0a46 0x1d825c0cbfb1702) (w 0xa8444f51079f82 0x442e09e8a6aa213 0x44361a38bb7130d 0x437a887c7170cf9)) (q (w 0xa6449a511184d6 0xa661d483ab0536 0x26e2695cd2b0ab5 0x422425949b9918a) (w 0x46c71e44b3929a 0x2dfc5c784b31cd6 0x22b456744b387aa 0x41c134838c915b)))) (q (q (q (w 0x25b2735c8ad1c7b 0x2cbc34250898a46 0xfe286803e965f 0x97a852d0a503b9) (w 0x239413e429f853e 0x314213ec2db1296 0x33044b650a7a14e 0x423a660c9471306)) (q (w 0xd2c581508f8e8a 0x261288ac5b52227 0xff288bc96d1dd2 0xe841e183ff04fa) (w 0x1c9439491170502 0x43fc1b78437222a 0x3c3a13ec0a501d6 0x2ba474590bf192e))) (q (q (w 0x3eb2787c7351162 0x3ac7878fad8c0e 0x1cd44588ae9211e 0x22ec3c68d8b0b6a) (w 0x43fc1b78b030e6a 0x3ba44884f0f8b6a 0x1c943948c4b11c6 0xf9421b827d1e1e)) (q (w 0x38344e0427d86de 0x43fc660836f192e 0x110407589118d6a 0x13dc3bf427d84fa) (w 0x1d6c6a08db70e86 0x2ba48478abb0eaa 0x43fc83990d29983 0x42fe3b5891c9e1f)))))) (q (q (q (q (q (w 0x29227e9c6471fa5 0x9f478751158da2 0x3eb4745427d81d6 0x362c6c29119a11e) (w 0x22c43c68abb15d2 0x1ca460987351176 0x38346f2511b8b6a 0x44c88b86c51b22)) (q (w 0x31043928f69118a 0x31ac57488b90e6a 0xcf405881770f82 0x36462da90ff06de) (w 0x2ba43038e8919cd 0x20a424690b71006 0x11ec3c387090e16 0x36462da8d911606))) (q (q (w 0x44c09285231329 0x1400388db11ae 0x24446c885150002 0x446c22388211046) (w 0x613e83e5086e 0x11ec39a87011ed1 0x31ac574882b1172 0x7c40b887c10f86)) (q (w 0x613e85b50002 0x3db46f38ed9128d 0x3c3c83d8e1307ae 0x2e245ad4005a1fe) (w 0x17dc2f24007a16e 0x62c521427d8e8a 0x600080048bcb 0x3b745e18c1d10e5)))) (q (q (q (w 0x4943c3849d0cf2 0x3da4362891101d6 0x16d45818c410e4a 0x1423d882915d2) (w 0x60008319087e 0x1607d84412235 0x362c0bb80b10a29 0x111c4108cc10f82)) (q (w 0xcaa33cc60901f6 0x20a2195cb9d0e22 0x19e4410847b1982 0x7c43048005088e) (w 0x3a0a002c5b50656 0x11ec58188290e12 0x162da80050632 0x2c401284ff1c09))) (q (q (w 0x1e343eb8177037a 0x2c443ad8cb910c2 0xcac026860901f6 0x9427c8e048cf3) (w 0x5dc0de855f0162 0x23243c687d70f16 0x182407d8679119e 0x2c42195c32b009a)) (q (w 0x20a455d8ae91972 0x182407d832b08f6 0x29242078c968657 0xd2c7d686d11b62) (w 0x1d6c847844106de 0x458887430c12 0x4bc4258f8c8cf3 0x1e1e2078a4301be))))) (q (q (q (q (w 0x1e1a439ca9d130d 0x5743ad86790d8a 0x18240d984370aa2 0xcac2ca8873067a) (w 0x19e61f28001000a 0x233c3eb85e50375 0x3ec21b88730cf2 0x16541f280050c12)) (q (w 0x30322f2c0010656 0x1f440dd818b1486 0xac03146798c12 0x111c04681f102de) (w 0x1dfc42388210f2a 0x1f4c3c5855d091a 0x290c7d6818b0376 0x3ec1f2843710e6))) (q (q (w 0x1c443a18609211e 0x1f042d985951622 0x19e4414847b0bca 0x3ec1f280050656) (w 0x312a002c4370002 0x6ec0de81ed0156 0x179400288cf0fae 0x42fc33c882908f6)) (q (w 0x430480fb086e 0x3ec33c400587ca 0x1418c847a8157 0x10dc00080ab1052) (w 0x163938bfc8003 0x3e8a055c3470001 0x2c0c414870915d2 0x16d400080ab08f6)))) (q (q (q (w 0x17961248ee08657 0x1d6a136c26d0cf9 0x426c4b246798dc2 0x29d412a89be8f0f) (w 0x272404e8a8a84ab 0x287459b89b0813b 0x23c04684468fa7 0x181c3708b468faf)) (q (w 0x98455a817690e7 0xb1417882ef0096 0x305a025c36f07fa 0x2a7454549118822) (w 0x1c1c37889958ee2 0x12c2ca8e77015a 0x20ac3e1843f0882 0xb485f882d0f5e))) (q (q (w 0xff416282f105de 0x1fdc1b784371222 0x283a025c47b1052 0x1e2056ca1d1be2) (w 0x1f5e3cf88230fae 0x12c12a80ad19ce 0xbc4177802d07ca 0x10dc48883fd058a)) (q (w 0x11ec41487f706de 0x2b63b58a248097 0x34e443a848f1089 0x110431a813d0c86) (w 0xb43eb42558b3a 0x1f4c17882ef19ce 0xffc1fe80e1058a 0x24441b783e5086e))))))))) (q (q (q (q (q (q (q (q (w 0x3da4025857704aa 0x18f443986d91ee2 0x218c3fb8ae9211e 0x2ac23d88271052) (w 0x421b815d0656 0x2ac36c8b468097 0x602586090002 0xc9438384c90a59)) (q (w 0xc94854404b811e 0xb417740ab811e 0x307c3fe8acf05e2 0x1d6a195c8c3119e) (w 0xcac847863d2122 0x16540af855e8657 0x14743488995075a 0x181c27984f90e0e))) (q (q (w 0xbbc73b824b09a6 0x1ff43c587af05e2 0x233c46488cb15b2 0x1b6404988971186) (w 0x2112264c3690006 0x1324847863d1f5a 0xb14195824905ee 0x2b41ff83fd0316)) (q (w 0x1b64173836f1222 0x42fc6d69085217e 0x10fc10882190416 0xcae000846f086e) (w 0x9cc3a186690d85 0x2ac13e86b70eea 0x1f8c41988510c8a 0x1e43ce87990f36)))) (q (q (q (w 0xbbc383802d09e6 0x23343fe87af05e2 0x1b6446188cf1196 0x1e2139c31d064a) (w 0x9f617882ef005a 0x3c407f85e51565 0x13242d9855a8993 0x1e2c44c804b0156)) (q (w 0x1e6413e87f90fee 0x21143ba871110a2 0x423c31e8fad0ea6 0xc740c5809d04e6) (w 0x2b462583ff07fa 0xf941c090bf1222 0x10dc17386d906de 0x31d476c8d88813b))) (q (q (w 0x238c208884d078a 0xdbc024891511ae 0x190c0af857c8093 0x2ac6e88b87098a) (w 0x1e6c41988510096 0xb427980790f32 0x1ebc17882ef0e0e 0x232c43187fd0f16)) (q (w 0x1b6446188cf1192 0xc74192859d0a6e 0x1c1c26280aa805b 0x1fdc43188990af6) (w 0x21e413e86430fea 0x1dd43bf879f109e 0x1e618e832519ce 0x1f4c208884d02ad))))) (q (q (q (q (w 0x3da403c89511362 0xb4847863d1f5a 0x14dc2ce80491896 0xcac36c809d0aee) (w 0xf9421b846d02ba 0x86c10c820b0422 0x2cc2024c00108de 0x1bfc42a86250112)) (q (w 0x25a461188c5109a 0x1dac04eca791316 0x12421b90ff06de 0x410282110436) (w 0x36cc0428c788093 0x6427586250146 0x1dc419a82f702aa 0x2b630386788157))) (q (q (w 0x55e507890516b5 0xffc1fe819d0155 0x371c6e18411118a 0x423c31e80ad1b82) (w 0x22c43c68abb15d2 0x10fc39487351176 0x8141b784370746 0x86c10c820b0422)) (q (w 0xb9c02485b50002 0x9ce7748c7a8157 0x1b6413e432b8e6a 0x2b4262cce70f3e) (w 0x1ff4574908f0c7a 0x272419588bb1162 0xff41628b4b144a 0x864108836f086e)))) (q (q (q (w 0x1242da800108de 0x104462040ab8156 0x12400082110156 0x1ff44d884c48157) (w 0x2b431e908f1176 0x1c9c39a88b115d2 0x96417044c98b6a 0x3841fe82e70992)) (q (w 0xdbc1ff815d0aee 0x131212cc2190422 0xc7412c841112a2 0x2b412a8c4b0626) (w 0x2ba442f908f0c7a 0x22ec45888630ffa 0x15dc3938735115e 0x8441f284370156))) (q (q (w 0x11bc10d82190416 0x12602485b50002 0x12487f8b4b0139 0x410282110436) (w 0x3f2a000c36f086e 0x2f847384049824a 0x3da439a409d8e4e 0x226c055cae9166a)) (q (w 0xd1c36c87071132 0x66cf800084ab 0xb3c1658ea9000d 0x2b8454540078e8e) (w 0x10e45a589c904b3 0x36fa262c00113c2 0x3eb4264cb5b1d16 0x2ba484784d39d12)))))) (q (q (q (q (q (w 0x13ce45d88b11582 0x15f628c8e711481 0x2894529891d09e5 0x10e44e4836d0656) (w 0x2d2c4f2843b087a 0x421b84c50b6a 0xcae1e28ca68003 0x267a1e2c5c51d71)) (q (w 0x230c43186352176 0x2c7a262c8cf164a 0x40485d859d027a 0x55e520815689e7) (w 0x284423d8d971051 0x40410c834b0bcb 0x391a322ccf50c0e 0x1792334c1e703e2))) (q (q (w 0x179667a86070202 0x1e2c5b690a7170d 0x40446788c9164a 0x1d143a184c88cf3) (w 0x26345d589be8993 0x1e668478ab28d23 0x34723e9c6bb132d 0x232474547d783ce)) (q (w 0x1fe61a58d328feb 0x134e41588c909a5 0x3d944144823a11e 0x134c5568d729067) (w 0x7d4334484f9896 0xb474480788cd3 0x1914427402d8db2 0x356203cccf50bee)))) (q (q (q (w 0x16742bb885f1a32 0x15f628d857c909f 0x423c48a8a4b09a5 0x290426948519192) (w 0x134e464908f120a 0x314469580351b2d 0x22ec4588b251576 0x16d469487350c0e)) (q (w 0x226e2da8aa690e7 0x232441149118202 0x294c48e88729047 0x21ce080802f144a) (w 0x42ec4cacaad1045 0x24744e4843f0882 0x44d58a2514a6 0x2a2c2e2873d1696))) (q (q (w 0x26ac5d58a7910e6 0x2d2c5378b4b0002 0x190c10c89b28e7b 0x218c635863502e2) (w 0x33dc40088090bee 0x10fc1af90bb027a 0x19a45d58a53123a 0xbc08085370b3a)) (q (w 0x290e0008b4b1356 0xc642ce85370059 0x1bfc297865e805b 0x262c1a78415118a) (w 0x25a42f28aa1005a 0x181c30483130632 0x33d403c85ef0bee 0x290c4e483750c8a))))) (q (q (q (q (w 0x1cf429b859d0cd2 0x289448f8a53123a 0x2eac53c8101005e 0x10dc00089ab13ca) (w 0x26546b9402d9696 0x2894016843b087a 0x2d2c48e8a531356 0x86c63640018002)) (q (w 0xb648a89090e52 0x86c6c38cff0e69 0x1e65258a450e52 0x144a189c5ff0375) (w 0xac2ad87110e2a 0x191c3298e7b0f22 0x21e46af81771b0a 0xc031434f8a2a))) (q (q (w 0xd3c32382d31cf6 0x1e043ca81771abe 0x24c3f8851510f2 0x259c3128a768007) (w 0x144e00e90d085a7 0x444a2f2c4b91471 0x35bc28946698432 0x430483a83128a27)) (q (w 0x2f9237fc21b01f6 0x398c50f473da03e 0x290e19a86fa932b 0x144a319c4130c65) (w 0x29265f28e630c36 0x191a54ec439138d 0xa041cf4ab59366 0x14ae29586549663)))) (q (q (q (w 0x2e764ed8439137d 0x21625f0c0730f21 0xc643c687d71aaa 0xd3a42cc8bb06c2) (w 0x2bd463588010202 0xd3e10d88091106 0x289e4008ad9144d 0x2ad25fec8d91ca1)) (q (w 0x11ea55ace7b00c2 0x1cd45538bf910b2 0x20a242cc101005e 0x3eec02e881f17fa) (w 0x1de202ecc4b088e 0x2429d82d50d82 0x1ef41a78da90fd6 0x2c457a87a30f0a))) (q (q (w 0x34cc40088091686 0xbc02e8d7306c2 0x4040bb81710fae 0xb561af8aa680bb) (w 0x216428c851b0139 0xbc080884f0b3a 0x1b8c5e1434f89e6 0x21fc328453b9776)) (q (w 0x188c374875c8f7b 0x213e2098ab8903f 0xd7c07d889b1515 0x42844b4884f1356) (w 0x10e44f28001151a 0x2d0e6f88b4b1392 0x104c31981a514a1 0xa319c36f1db6))))))) (q (q (q (q (q (q (w 0x24748168bfb1f76 0x20ac2d7821b14a6 0x2ab46358af51106 0x10fc85d88011012) (w 0x26ac0808a790882 0x27945378b430c66 0x10dc0008a8d0872 0xe5a589c90aa2)) (q (w 0x262c13985b51de9 0xc1b68ab90852 0x2f9c4b484370422 0x2a2c5a58001151a) (w 0xc5a58a6f0656 0xcae6058cd084e7 0x1e34643813521a9 0xdb421b87351176))) (q (q (w 0x31ec4b480fb0b5e 0x29bc0208ee90856 0x4546800306da 0x2d2c1398a79086e) (w 0x1065a5800304b2 0x279412cc361154d 0x18ce4b490a104e7 0x16d40808001151a)) (q (w 0x2162528cb4b14f2 0x294c48e8a510422 0x1044d580030746 0x29465a58a8b0b6a) (w 0x2474528821b10b1 0x26ac00183a314a6 0x2d2c54585b50082 0x21646f88a7890b3)))) (q (q (q (w 0x34ca42ccb4b14de 0x10b44f2898b068e 0xc6402e4a518832 0x247441487c117f6) (w 0x86c5a58a2514a6 0x37644f2405d8b5e 0x2a7c6b985ef0bfe 0x21642d7805d154a)) (q (w 0x2a3402089ab0202 0x2d2c00183a30002 0x84407d81ba8007 0x2d2c8258a8c8083) (w 0x3b8c1cc405d8002 0xdb483883c30226 0x2d2c02e89688377 0x2aec458881680bb))) (q (q (w 0xc3b085ef1bbe 0x21660008b4b151a 0x17407d8b4b1516 0x2d0e09a90c09573) (w 0x84455c84291e05 0x16740008a8d00ba 0xc5a58a8b0e4e 0x216420c827280bb)) (q (w 0x4040008a8d12d2 0xc2ce805d1356 0xd3a139cb4b1516 0x1744d582730422) (w 0x1760018b4b1516 0x279421c8cf91391 0x2a347fb84191696 0x2d2c4b4805d0002))))) (q (q (q (q (w 0xd3e21581ba84e7 0x62c4e4813d0dfd 0x10dc2368edb219e 0x16740008b4b151a) (w 0x1bfe139805d0006 0x2cdc661908d20c1 0x21664f284391392 0x10dc2a8815d0dfe)) (q (w 0x9cc0d9805d1696 0x4d43e190c08dff 0x29e442788589573 0x10dc2a8815d0dfe) (w 0x1740008b4b151a 0x272237fc2730366 0x104c4f2843915c2 0x45a58a8d0dfe))) (q (q (w 0x33e402e400180ba 0x44d584f31392 0x2d2c00182730422 0x2a245a88a748003) (w 0x2b48478f8a8007 0x11d4384883080bb 0x1bfe10d8dd704e7 0x261c83d90d7073d)) (q (w 0x1c1a418c96506de 0x2ba43d7875b1952 0x1b642398829105a 0x1d9c3788831068e) (w 0x213e4b289171542 0x21e475a81390c8d 0x2b6466088830756 0x1d144138829105e)))) (q (q (q (w 0x375c23a87130e12 0x29d442cc21b0bfa 0x2a245258001109e 0x31c40aa4ae188c2) (w 0x3c5c7448db10502 0x82c7f083471f5a 0x11cc19e84750432 0x423c00088bb1582)) (q (w 0x76a59bc8b115d2 0x20c43d8aa32146 0x1744bf85230092 0x29045078907181e) (w 0x2ba4231836f166e 0x22bc56c8f971162 0xcf423a820b040a 0x445d8ac108e6))) (q (q (w 0x36ec55182fa920f 0x148c02480830f56 0x242c02e8c0f1302 0x154448380791426) (w 0x3e5c4588ae906de 0x82c10288af15b2 0x11cc19e84750436 0x2b845ed88bb1582)) (q (w 0xa043d542fb8002 0x246c60783471312 0x2b04239833d05f6 0x45708bdb1176) (w 0x25444ab911885f7 0x11cc10582fb12ce 0x2b045748f9708ea 0x22bc45d88b115b2)))))) (q (q (q (q (q (w 0xbee570800117b6 0x14944148f010cbd 0xd1c36c825508e6 0x124593889c8a4b) (w 0x14944b683970a46 0x2a843b38fe10de2 0x26f44a588e506de 0x149637f89be872f)) (q (w 0xbec4e389c5072e 0x20aa17dc4610002 0x1b6423988290156 0x442c40ab868e) (w 0x429289c48f57 0xbec2da90288a4b 0x82c88c42fb8ed6 0x2b04574847508e6))) (q (q (w 0x16d45ed88bb1162 0x273447389d3135a 0x216600089e313c2 0x3f84607852f0a25) (w 0x55c6d988fd0cbe 0xea40af83171b8e 0x181c38987430756 0x81410582190bde)) (q (w 0x11cc847875b0ea6 0x1e3455d8ae908ea 0x22ec4588ad91582 0x2b843948bdb115e) (w 0x55e362836f0002 0xe5a427c461109d 0x442785b502ae 0x343c5ad415788c2)))) (q (q (q (w 0x82c30387130e86 0x423c3ad8753014a 0x2ba4607847508e6 0x284c4858ad91582) (w 0x1eac45788bb1162 0x2b8403c872917b6 0x29d2016c02d0002 0x149203cc5b50b5e)) (q (w 0x1b140ab8079005a 0x1414287865e805b 0x55e5508fe10a26 0x29dc1cbc21b199d) (w 0x29b42da872902ae 0x246c4b38a89138e 0x11841b78001005a 0xb642c876b05f6))) (q (q (w 0x1d4c3aa84fb03d5 0x2c3457483ab211e 0x55e45788b115b2 0x37ac0f580f102e1) (w 0x423c3a9875509f6 0x20ac5868ae90f86 0x423a88271052 0x44c66640f18e8e)) (q (w 0xc2404390971bc2 0x35a40038987061a 0xb1418a87a30f92 0x2c343c583eb07d2) (w 0x292c3a388c31192 0xcf44b28915143a 0x287452580012232 0xc6c1d742fb922a))))) (q (q (q (q (w 0x181c5ad81eb061b 0xfa484787550d7a 0x20a456c8b0d15d2 0x1d1c2398c5d104e) (w 0xa8c7bb452586ce 0x2ca46148de1113e 0x1c4c386fb0502 0xc543d187c91ad2)) (q (w 0x1e2c1f583e9058a 0x1d4c46188c9161a 0x149419e82fb0d8a 0xf9400080f10432) (w 0x287452583670e8e 0x1e4b28767122a 0x189430a87210a25 0x1c2ca865d0b1a))) (q (q (w 0x2a840f081ff0402 0x29ac3b3833b08d2 0xf94236891712ca 0x3c617487ee800f) (w 0x4dc18b82510d7a 0xfa4239908f0ea6 0x36941d583a907d6 0x2b645868ac115d2)) (q (w 0x2f6c45788bb1162 0x400385b50e52 0x3c2a003c3670e8e 0x2f644e241e18a92) (w 0xb43b580070403 0x1ca40ab8bda800f 0x29d45098a4506ce 0x375c0038079137e)))) (q (q (q (w 0x1e01680010e8e 0x6546b485df0ab1 0x1e143e48da907d6 0x57c18b8219210a) (w 0x369423a8473026e 0x2b0455d83ab0752 0x22ec4588ad9161a 0x16d40008bdb115e)) (q (w 0x271c0abc3670e52 0x24645278a211512 0x3c2003c02d000e 0x4dc18d825109aa) (w 0x55c239908f0ea6 0xea46d283eb07d2 0x2b045748f970756 0x22c456c8b0d1b1a))) (q (q (w 0x1ca45ed88af1176 0x16d43a3800106ce 0x82c02e8830805b 0x2ba423a8473040a) (w 0x443488651582 0x3c648a8a1d1496 0x3aa443e90b70c85 0x82c18b90850f0a)) (q (w 0xebc23a847306d2 0x233c56c8ac1194a 0x4f42ce80011186 0x28745258fa305d3) (w 0xbee0528649122a 0x11d4239820b00b9 0x203c56c8ae9104e 0x20c417d8713194a)))))))) (q (q (q (q (q (q (w 0x1dac2308c0f1542 0x245c00080f10c6a 0x259448a8a1d1496 0x11d43898cba81e3) (w 0xbee000821b1bae 0x233c1748ac108f1 0x2782174c2fb0002 0x3c617d8a7501e2)) (q (w 0x1b04303821916b5 0x11d42398d83062a 0x209c1f4908f0eaa 0x203c56c881915d2) (w 0x1d1c1b38ca50f5a 0x287448a89c501e2 0x1c29b80011496 0x190c18b89b281e3))) (q (q (w 0x3ac431a83af0a32 0x218c42f8ad9027a 0x446223cc5770b3a 0x86c23c89b1136e) (w 0x11cc847820b0432 0x2b04574885f08ea 0x22bc45d88b110c6 0x407887270e6a)) (q (w 0x3c6003859d0aee 0x190c43a8ea91afd 0x17840f786c104a6 0x86c320908483df) (w 0xda418b820b0432 0x32941d7847508e6 0x22c456c8ac11576 0x2f6c00288af1176)))) (q (q (q (w 0x271c09e859d0002 0x24645278a211512 0x2e92003c00701e2 0x3c600389650786) (w 0x21631280851551 0x41c45ab8b272169 0xf0c77e42538786 0x216271808488f3)) (q (w 0x212c2588125008d 0x19ac24d80c30192 0x36bc684865f0346 0x1bec2a4861503c2) (w 0x74c55080850a26 0x117c232846706da 0xdb423c40858ece 0x11e61408f8888cf))) (q (q (w 0x1dac05584670109 0x42a8815d04a6 0xdb423c40858b6a 0x2160428c4084a7) (w 0x119e2da80010dfd 0x21623380851b1d 0x3eb41a182531b61 0x2ba484783471d12)) (q (w 0x86410584731162 0x1cd445d8ac108ea 0x21400085b50e4e 0xe62042c00701e2) (w 0xdb470b8b27212a 0x1c04289670746 0x278462f89c4800f 0x25942088427130e))))) (q (q (q (q (w 0x3c65778752810b 0x25b2129c0ab12dd 0x4129802d0156 0x310420884270b6a) (w 0x55c4f14085810a 0x259c54489c70822 0x21448c8a4f1442 0xd1c36c8c5a810b)) (q (w 0x27843a38427130e 0x94e00089650822 0x4152233c2e304bd 0x260c77b89850512) (w 0x11b435a83c30d5e 0x16d400080ab06da 0x94c620842704a6 0x11e65858a8884a7))) (q (q (w 0x1e003808504a6 0x3292042cae91a89 0x2b6457482539d4e 0x1b6423988271052) (w 0x217c0f744b1868e 0x2aec42083e907d6 0x204c28d84931032 0xeac6f487ad101e)) (q (w 0x14dc2bb813d06ce 0x2b7400341ef8b3a 0x7be3a381ee800f 0x39e2249c45f0771) (w 0x43d585170a36 0xdac1b48ab289ab 0x13562d784d486d7 0xa620f7c72f03dd)))) (q (q (q (w 0x335c56c806100be 0x270a14cc35f1002 0x271228bc9a51f6a 0x2142292c9a71f6a) (w 0x271485d8f17155a 0x44622acc9a7143a 0x3e5c85d89991326 0x22c456c8b2515d2)) (q (w 0x45ed88af1176 0xbc1a18d6c8c83 0x26344d888e3136e 0x423985590c82) (w 0x269c85d89c48c83 0x2f6c017898c8dff 0x20ac2ac47ab8e6a 0x1bfc7278aad0272))) (q (q (w 0x156600089a7138a 0x2b0423a820b0c81 0x15642da87ab1176 0x378c4cf45598002) (w 0x218c85d8997134a 0x19064148aa5104e 0x208a17dc2fb09a9 0x131c75844d59e2e)) (q (w 0x423a8e87104e 0x131e397813d0b66 0x1314321874505d1 0x11cc3c2911910fa) (w 0x190a174c0011e2e 0x423c75f44c590f2 0x2ba431a8e891f5a 0xba4413882910c6)))))) (q (q (q (q (w 0xdaa174c4c70432 0x32947448fad211e 0x20a402f8ad915d2 0x82c23a8e87104e) (w 0x37c44cf813d05d2 0x237c4c989970b66 0xba632480011332 0x20ac5078f1709a5)) (q (w 0x42ec7da8139155a 0xba600082e91c9e 0xd0c88c86790f01 0x20a423a84730416) (w 0x26f42d984a30c8a 0x26c447189b7136a 0x46f882e9131a 0x2ab441584d485d3))) (q (q (w 0x242472790bb0272 0xbec4d08a13148a 0x156417480010d22 0x292c6cb42fb800e) (w 0x38245fc8d59006a 0x314441587c30b66 0x20a47b28607154a 0x8e40e9436b8202)) (q (w 0x131e3e989a68947 0x82c1a18c271d15 0x11d423985f70c0e 0x28dc2d9836b19ea) (w 0x45258a1d122a 0xd433d877286d7 0x34ac8288753068e 0x2aec5748c511ab2)))) (q (q (q (w 0x22ec4588b250f1a 0x42f4389836306ca 0xdac2da8911179e 0x574263802f0202) (w 0xeca1b2c0010aa2 0xd921b5cca70b8a 0xbee17d800719f2 0x29b46f8889b1511)) (q (w 0x44e3835f1f6a 0x35b21b2c9a90202 0x2fe41a184750416 0x246400085b5179e) (w 0x4040178a21149e 0xecc67c8a888767 0x38621b2c9a906ca 0x41af8e4f02ca))) (q (q (w 0x2fe423a43b394ee 0x4d41e78b4889a7 0x20ac05987c31fe2 0x134c54484751c2a) (w 0x86c2d783b3138e 0x26a4080836514ee 0x1e000800705f6 0xbee0038be71881)) (q (w 0xbec1b2cadd12c9 0x1cf217dc00717ce 0x11a21d9c00715ba 0x1cbc75844d383f6) (w 0x15662158a4889ab 0x181e394821b1de9 0x2de42ec904712f6 0x176630d8ebb0c36))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,46733606772761),(1,1032518164241236803756746809364),(2,4464535452587035107350),(3,9408974431431575175193),(6,2150098839976533167856543420432388),(10,14631403653),(14,14631403667),(15,14631403683),(16,1008895386771816544),(22,3691708069447567644828602737066009),(23,974901),(27,1031425481952632965),(31,14228693133),(32,85837127776389938362400793),(36,6936791021115491459205),(37,7464758662494753738325969695277103),(41,972894629648547993),(42,1139531116745236628),(46,63140865311457343588993939417979928582),(49,1188989885118226436),(54,83572548509828),(60,1117015858863579161),(63,56825417187140972093513861),(66,229256563753005),(73,14942214005766452543494),(78,4464535452587035107398),(80,846779546229547167),(81,95668115996806),(85,4612231002365173940269),(86,1711436583582408749),(89,16711630906),(93,128451320029296518781566984),(106,1703885825068828578299368362262532),(109,562193327265861663952377045139369488449555),(112,117658147291287),(115,117661972979867),(116,304928395351236802528041623586290516787347),(120,4612235516959917588512),(133,101166882029605),(136,9150544416351278243960),(153,8449581680390569140357),(161,10256632915856673923090),(162,10256777031044749778962),(163,10256777044239291965458),(169,1040432131384688790),(170,8302016730050466136150),(171,20106297634201758772541553767451140102),(172,963870386419859607),(173,4381530368342877960579801465110664),(176,7859128224800230776966),(178,19647332203721133792616457),(189,1040435979809398934),(190,55617081703874596701413527),(203,7822198700708967104596),(205,8523427186984063516806),(212,8080516166485946712196),(214,65893393987040003075834002),(215,995397782834741403),(216,3813553571473073569255707299168401),(221,1144017671727521949),(226,8154023897059201384501),(228,3914933429120342208410335322832949),(229,9335065929424987127960),(231,100065961246871),(232,1711436584387780667),(233,1148522920622030982),(240,1013430327111295130),(245,3501383072076922303766703468608220092350824471),(247,309514027251132128707582812185),(254,76473007546187850315120684),(256,16644489270),(259,37782916796574630708518941),(262,517249968874847473924858459855352206852102),(266,1441187618107924497),(271,1582186419313723367543556622385158),(273,1947304459941199242945950717706246),(278,869290396399902854),(279,9335083928427649278085),(297,940928126220081597704435064857),(298,37783396470467342312677421),(299,3791295484243229327861710183860627337149382676),(300,544983937383309332),(310,107598382897339360809951237),(313,4538444026070335733792),(318,6085386449600359341903236829511696),(328,1139532214645792832),(332,28226566255130734176163003240853208431646587691028),(334,1324114368627269666),(335,8338730058269066559651),(342,69822587350213885338714246),(343,569511964457112511368574075013),(360,8523265057399088816262),(361,9298154421375527026716),(362,544983937114873876),(372,616562148356898259279226085401),(373,13909408013969573388314),(374,6085386431465328322524682710548484),(378,34564086254850300066267488124841107589),(379,131403183644834),(380,1117008714118381652),(381,77077322850464045346291737),(382,9372067489118109999261),(383,4612231002366516043805),(389,8523265057397478064262),(390,11437260579116543205398),(393,85837312243812533516058644),(399,119860458881048),(403,128452426897000134244384806),(404,102266461061291),(405,931033672701822173589773983769),(406,76472122102460217629507729),(408,6936818046012461801622),(409,57733144655100011179442316),(411,17114194087),(423,1144053405855424669),(424,7121267468501616107654),(429,7084378482304959692964),(434,99516272279580),(437,9408960997608574730423),(459,36574359911841474718187545),(466,65289041744179733653012613),(467,72239848432393217249083472),(471,1396149973036613654),(473,631404129721699620002398961689),(475,968382783818195111),(480,1040435979809603734),(482,77078208492409444191617176),(484,1031448573710205077),(485,75262753561000464883122310),(488,136903694672025),(492,136903694655641),(509,954846692007223385),(546,10201538584),(548,114860497212360430954651668),(549,614073876456572016607731187832),(550,1693419988264427605),(552,14124386227962115924295612256487645190),(557,12618104422856315822087),(558,846779546565075101),(563,559605119375428575655932231843),(565,1860078459486134325),(572,16913465468),(581,89070240825411),(585,9408681751889541742758),(586,887298196832829572),(587,109412279795844),(588,950348591616016516),(589,1022406185653944452),(591,1040457420353495219),(593,77077322895553924133265542),(595,11953940561512800755716),(598,125907840114821),(600,37782141889194051502448665),(601,9334899277543049216028),(602,125358017388676),(605,179227241021511),(606,1753287),(607,1884359),(610,1801492633882411038),(611,16644472884),(612,4237577169922159561787197415239810013039108102),(613,517282369375199245499814467812648800165894),(617,7084410014100092207265),(618,124824837894019089818902553),(622,14942340130748496445506),(623,1825580282690812405835944039596036),(624,923326993851793540),(626,869299743993495686),(627,986377388634980484),(628,89070240825351),(633,3210116305033915269145),(649,14631403698),(650,14794640053176776130566),(651,569507430837354673612937216025),(654,1648378493627318318),(655,15034097868),(656,89070240825423),(657,102815948365981),(658,614073272251709428302598357017),(661,12986944727638819995665),(662,12396644407632368042000),(664,1139511872942612643),(665,14027423888),(669,139103724937421),(671,3434420939639401343435736071774076892465905668),(672,37729437877603243063081003623757857707406319992836),(679,103064505186860938148708381),(684,139100369076381),(690,139654621216887),(691,1139530017032077461),(693,9150544430646942933112),(700,1040432129505411205),(702,12618536781614682906703),(706,1121499122492481660),(707,995412627718119476),(708,118761685704851),(716,12544240881519320178708),(719,9150476873897981190217),(722,117657945710681),(748,344402978190789359624341623258447304204313),(754,1134975282731212871),(760,3434420939639604184864141953612790400483901444),(765,12986944725439595782176),(769,12986944725439058542621),(771,36573585108045337215737881),(774,2150173130585465956269840052797468),(775,473729549459023703516738106775474431811604),(793,628950012816643622050333949972),(796,4464526443736230821913),(797,130857387729094),(798,208915598762029),(800,97024783490217179672403993),(801,1576312652513886238),(803,1576312102422495262),(811,208915598762085),(812,106114751643782),(816,828761848245592211),(820,4464643538976615112721),(835,1062976521021980845),(843,423332035604668458008967032172087485792262),(845,17047150712),(846,1116992224464355448),(847,990912328840470685),(865,124826092376219787239112746),(869,7859128224800969097373),(878,1393944955634238029669111417706056277599240196),(891,846779546565206189),(893,16040902830),(894,38052822938713582449111465738180673568),(895,93096438515141102671667225),(897,215423631687444204203330945044),(902,729669461565677652),(909,12655015938597054988338),(917,9297888682611179692156),(918,9150400301163202388088),(920,124258908037267),(934,15053101678127867445306),(939,51177326554227825285614408649511403526),(945,139101979648157),(950,4612231018859996028987),(953,247607956756579826726766428164),(954,14352044320389790793794),(955,14499438098204019703812),(956,15237560108916392214578),(957,8449410519962276364451),(958,14794586003383372529668),(959,14794766178158820032578),(960,14610172612439680614406),(961,15089733908562725355524),(962,15089787958356128956422),(963,614075690398798355597750108188),(964,11400650838089163898900),(965,3449173),(966,3547417),(967,15237708729900702588978),(968,23576710020813959689478148),(970,3252489),(971,3350793),(972,517249969057406495145456789707487119982596),(973,3219725),(975,3350797),(976,14351918195407746891782),(977,14462598659850004201478),(978,15385134061506068627506),(979,1076457628526428294),(980,15532708014095745040434),(981,1693453527530020952),(983,3481969),(984,12544222867120810532893),(985,136903627808949),(986,3252501),(987,3186967),(989,3252503),(990,15348127970173423124512),(993,3449113),(994,123709890945237),(995,208915598884965),(996,3219739),(999,10441334576763365851202),(1000,3416349),(1001,12080586804),(1002,3514653),(1003,10330573032681254363156),(1004,1947304454500553425822304321011718),(1008,1139547056777699448),(1009,3252517),(1011,3252519),(1013,3219755),(1017,3350827),(1018,69787005302761323715306171338552754182),(1019,3416365),(1020,2398342471099462352913),(1021,3481901),(1022,3547437),(1023,3514697),(1025,37783433282890696774795284),(1026,140203236540591),(1029,140203705983159),(1030,139102919499930),(1032,207266331328604),(1034,3547447),(1035,206716306907221),(1036,3416379),(1038,3547451),(1039,139103322087597),(1042,89070240825416),(1049,1445724206037114900),(1051,3219781),(1052,3252549),(1054,3252551),(1055,16644866168),(1056,3514711),(1057,139103590686893),(1058,14499618272979467206722),(1059,14610298737421724516418),(1060,116556353445913),(1061,99516876472364),(1062,855787295844049043),(1066,139648849559684),(1069,12885893184),(1071,12618536781614682906631),(1073,3383639),(1075,1026909785281298532),(1077,729668911339962396),(1078,2515281263158786803703400460992540),(1079,234973840262091569683185329389895085664624758602383364),(1081,9371509005924031701017),(1085,963859390498111574),(1088,2535571098588731946571302363709446),(1089,3514721),(1090,954852191243370580),(1092,3416421),(1093,2535603290470768222057908778074148),(1094,3481957),(1095,3383655),(1096,810737003167514676),(1098,864780198695960640),(1102,819744202422255670),(1103,1116981777828708472),(1104,37783433399989785114329138),(1105,729666712316706840),(1106,1134996176338190460),(1107,66498779121444518171295876),(1108,136354743648359),(1109,9335047913376606036052),(1110,983017480915911197966488092676),(1113,105015240040582),(1114,1396149973036736534),(1118,990909029164671124),(1119,119697676230353639839383581),(1120,7859155234852317593747),(1122,8080529691580627828893),(1123,7674638256168252833925),(1128,1067470223769706644),(1132,14647012061241271173124),(1134,986391134744920196),(1140,16711950549),(1142,77077839386373590229467290),(1144,123155503849561),(1145,2548021),(1146,17114259615),(1148,279253417023684628),(1149,846844682201284956692020650015),(1151,1031448571831173253),(1153,67705823328126532246773849),(1159,8264961083725065166902),(1160,544982287713189913),(1175,64683508779089959310008409),(1178,1582191373794443236556237485244420),(1183,837735505751171127),(1193,7121298999746791473305),(1196,119860458913820),(1210,123709756711066),(1213,119860459044908),(1226,1139547059797852280),(1229,119860459110452),(1244,505136966941684891957255708726),(1255,8154384221869138354346),(1258,1139532214243139642),(1263,1121517267924459668),(1264,12483231802),(1268,990912328638914717),(1271,119860459208768),(1276,121510330343571),(1281,554626153516774707917492453380),(1282,7010587004608242122886),(1283,31739131955413126791725489957255676049),(1284,1391648023146528800),(1286,117659959255191),(1288,26598766346968594762637317),(1290,1031448573710205060),(1292,1040457422232387716),(1293,102762089264516543759417349),(1295,136354073247864),(1297,29319661151889998012088345),(1299,11401236303289929605145),(1301,1040432681274728624),(1306,3763460089245669244944),(1311,1441205211435089945),(1313,16040902827),(1315,869298094524858513),(1318,815240603533221972),(1320,628950011488640165685447884820),(1322,15839568035),(1326,84628054283725385901481992),(1341,1139527265568399444),(1351,175926223028269),(1352,1441187618846335021),(1353,89070240825465),(1354,125356540370998),(1355,106389051204313617468227613),(1356,12618117933655130808342),(1357,58160661639863601241189436544296140825),(1358,9297978736455878959163),(1359,15384998937023700443156),(1360,1013405584475791494),(1362,3416373),(1363,544983936980631572),(1365,208915598770235),(1366,3449141),(1367,139104060186805),(1368,139104060448981),(1369,2150158270771006118228631549427716),(1370,32154117729938268279675278348276878766857215090694),(1371,864796144299327633),(1372,127245013827513481737510937),(1373,3416405),(1374,77076068507949713904205980),(1375,767587811868264345315175751730),(1376,3547457),(1377,1535763211222384672),(1378,169328482099220),(1379,9335169524311380041848),(1380,9335047913369357680668),(1381,169328750534692),(1382,11400574281844173340708),(1383,14647012050793696116740),(1384,1148518522240049296),(1385,2629913),(1386,3088705),(1387,207262304419872),(1388,3383607),(1389,2629943),(1390,2039989),(1391,124259512311955),(1393,869299194305093808),(1394,136903493353625),(1395,136903493345433),(1396,3416445),(1397,3121473),(1398,37783433305410892592562201),(1400,12483239994),(1401,169328750534676),(1402,3514709),(1403,3121461),(1404,463042169349179571497212215443),(1405,37783433354950488090910740),(1406,1121515614495227976),(1407,63144820948320800601846590331817443373),(1408,20771662187728112083574090005259632685),(1409,4464643538976615301152),(1410,1387164214124494893),(1411,106390084249006641569308697),(1412,959369537115160733),(1413,16912449657),(1414,3383611),(1415,262472608100405034160608231430),(1416,1711436586065502237),(1417,990910679572750483),(1418,11400502217102437416980),(1419,3121467),(1420,17114341559),(1421,9335061429123290472544),(1422,250090185208498724753669038102),(1423,11400484171913575448596),(1424,3210116305033915211784),(1425,118761685950662),(1426,3547445),(1427,846777897163399315),(1428,56826376503412194704334981),(1429,124259512524978),(1430,3449143),(1431,1062975421309157580),(1432,846776247694762132),(1433,130857387729062),(1434,3449209),(1436,11585253403306211369010),(1437,106389051217824416216391709),(1438,959369537249517725),(1439,626466878999102131233380147348),(1440,169882935984220),(1441,84630378686097803329118233),(1442,29319587400945799197491229),(1443,4612172457769041264672),(1444,1148520721666203798),(1445,2089023),(1446,139102516641949),(1447,9335083949869669654692),(1449,125908175700131),(1450,9335079445721628975314),(1451,963870937719267480),(1452,138554371711148),(1453,2150158270771006118235229424582662),(1454,19607898000342084483055836563415179286),(1455,217896187293811511616619069460),(1456,136903627808952),(1457,125907236061347),(1458,139102986444981),(1459,837758600931737658),(1460,7859114700806403817619),(1461,101715094208576),(1462,1387155418031472665),(1463,101715094208564),(1464,1026920231916568620),(1465,1139536614571606189),(1466,544986138285875268),(1467,2629941),(1468,139103590260893),(1469,869294245496012936),(1470,2531629),(1471,846777897163366547),(1472,267424367335060721241883443225),(1473,1711436585125978141),(1474,982954919004746136508650536964),(1475,12544177830023884120084),(1476,12544182333624451440660),(1477,990912329042010260),(1478,17114341563),(1479,103366442524835),(1480,846779546229489707),(1481,2080889),(1482,828762948562706568),(1483,101167352012950),(1484,6789226075724264423568),(1485,37783433413511580186583125),(1486,8264979114614571147327),(1487,106115154436246),(1488,1396149973036736550),(1489,140200014446650),(1491,1387138925356941332),(1492,16644276252),(1493,563003285439946777),(1494,37782326356633139330547744),(1495,208915598639163),(1496,1711436583582261277),(1497,2398315446753187569689),(1498,88521357598816),(1499,139100503318701),(1500,1040432130243633288),(1501,16980222149),(1502,127008962543780),(1503,2398315447853504561184),(1504,41210631956251213171186702333485752440),(1505,129757876101316),(1506,56826413405900393277423750),(1507,9335119980317432512564),(1508,1031425481550176392),(1509,8707705475438841536675),(1510,16711876761),(1511,36573252963067569612652564),(1512,12544200349672429494291),(1513,106390084249003342833516576),(1514,101166882250888),(1515,1148524020670529670),(1516,12214804534),(1517,206716306915383),(1518,1693419988264427607),(1519,139102986444957),(1520,1582206226354794655486273055170564),(1521,1022438076189417620),(1522,139102986346653),(1523,139103321890973),(1524,139103321948317),(1525,1139547059462307960),(1526,139102986395805),(1527,139102516633757),(1528,102768029566469341289062420),(1529,126458334470357),(1530,15302393920),(1531,869299194305118383),(1532,1445722006745423892),(1533,1441205211434975257),(1535,8412670144302153113621),(1536,139104060350560),(1537,1121520017039089824),(1538,209465086230616),(1539,13909259411126936313876),(1540,12885426239),(1543,1148522920890466438),(1544,1387141124380196884),(1545,4464508418342739378208),(1546,1031425481885761684),(1548,1040457419145388178),(1549,11585104753182225391642),(1552,208915598639155),(1553,855787295844180131),(1554,783714856385847430),(1556,815246651317002387),(1557,860289793879400594),(1558,106115691372688),(1559,169882936098924),(1560,1040428282556997768),(1561,6789108968389319229585),(1562,139101174407331),(1563,6789185531782209126533),(1564,9335079442972849905874),(1565,8449622216635842207922),(1566,1031448573777313925),(1567,125909249728645),(1568,10469974044),(1569,124259244089522),(1570,1139531116543770772),(1571,797232802361991302),(1572,4612235524110300315736),(1573,193137688850243785514731831302),(1574,106115624018065),(1575,972895730301067417),(1576,1387155418031357977),(1577,207261499015204),(1578,37783433354953237272592409),(1579,208915598770275),(1580,1396180759362289671),(1582,4612172442925231693872),(1583,562985691509088301),(1584,7932928714643804045465),(1585,129757876101283),(1586,16711868569),(1587,217897094246408121622296969236),(1588,93393098625440303915671572),(1589,3514649),(1591,12483649703),(1593,4645216558143371616924891262107782),(1594,104465954168995),(1595,102761941677051505598177305),(1597,139653412757623),(1598,136903627571353),(1599,7932955736791659724953),(1600,175926222888992),(1601,102762421346442267177951261),(1602,1121522213444698264),(1604,6789217068525211033733),(1605,7969961829224420925593),(1606,1441187619047448601),(1607,59544208851537449188081700),(1608,968375087236694163),(1609,12986944727638820331552),(1610,3579082729848245305361),(1612,1031430430157873330),(1613,1040435979876753586),(1614,7859159753297432559773),(1615,16711852185),(1616,136903493427353),(1617,869292046472691846),(1618,11437373172956055093273),(1619,136904298913976),(1621,309521886043754414385807376404),(1622,828759098459750533),(1623,123314344747336099095494722),(1624,126033911292098154030465044),(1625,16711688375),(1626,139653480751302),(1627,169328482099236),(1628,12544339963460102823956),(1630,26296534919090384597680153),(1631,15827702749603867836436),(1634,129757876101284),(1635,1121520016568877213),(1636,14228070484),(1637,4612235510914080219156),(1641,1387137825643929625),(1642,11437512780696078565398),(1643,26598323611591230288461832),(1644,154485746171936),(1645,26598766324441800062976008),(1646,842272647731773588),(1647,29319587310865558299418632),(1648,2398355982999265525792),(1649,26296534932601183614009369),(1650,16020111928430140967780360),(1651,15053020595190753755202),(1652,869298094323564692),(1653,1711436585864273949),(1654,1711436584387567645),(1655,74961665948361059875356820),(1656,544988886930464797),(1657,102816485318804),(1658,4612100397977322299417),(1659,27808540860944495759736852),(1660,2039991),(1661,136903627808918),(1662,2040001),(1664,17047691316),(1665,1121499673456312468),(1666,1648378493627318335),(1667,10883930309550351187974),(1669,206716306989143),(1670,713079154663467799570886598672),(1672,1711436585126076501),(1673,828761849185075333),(1674,66497856833785376866992273),(1675,66497856896837421186056339),(1677,68311208692245968312369315),(1679,963869837133758550),(1680,118761685925911),(1681,17114292407),(1682,1008892082800304153),(1683,1657464857853296688),(1684,4612231004565740625940),(1685,102763159175672818578137108),(1686,4612235524110300184664),(1687,9150314730021503279224),(1688,7969817686545936883848),(1689,2398342471100536193044),(1690,12483076154),(1691,954862637879017556),(1692,103367511405016791560798230),(1693,1008905833407463520),(1694,7674638256168789745804),(1695,12544339963460102824004),(1696,15385147558010628513860),(1697,13909408032113864384580),(1698,208915598639149),(1699,1106041),(1700,4612231018860734283864),(1701,12544673261168878067794),(1702,6789226074625692434568),(1703,127008962543789),(1704,15302344762),(1705,118761685459091),(1707,207269015248949),(1709,11400619292548458135574),(1710,9150544416351546679416),(1711,12544222869320035377172),(1712,7822230220408129495172),(1713,250093207633782273364854218781),(1714,117659958976631),(1715,136352395354232),(1716,10404346509172259651611),(1717,12214804599),(1719,14631403655),(1720,6789181033131055235208),(1721,1387155418434150425),(1722,14610312254268725903426),(1723,129757741613229),(1724,11543715884),(1725,6936804533563640979589),(1726,1860053724232704050),(1728,84628312650750550461325332),(1729,1441187618846138393),(1730,1531272257522393108),(1731,1585320401054588960),(1732,801729803912790148),(1733,1261056276323049479),(1737,1441205211435089949),(1738,175926222757905),(1740,5030493192607359946244923663122552),(1741,819754096349077556),(1742,2080871),(1744,138553096503420),(1745,9408708773487305965718),(1746,11437512782895235981337),(1747,1441187619047464985),(1749,1062975419295498403),(1750,119686534126683053747281926),(1753,31060032041904160473561125012703293039438213578768),(1754,1396215947962236935),(1755,1531274456747122755),(1756,99517815881782),(1758,1040432131049029641),(1762,9187325324953306431512),(1763,386269332112014665571836854288),(1764,96725650673923516201844767),(1765,229256563753019),(1766,1387141124380139545),(1767,12986944727638819987479),(1768,562999987106652228),(1769,309521886043776930733535469588),(1770,124259512262803),(1773,12544457054851189850180),(1774,106390084249001692760350745),(1775,12544200349122673451028),(1776,1116992225403764856),(1782,7969961814379738636420),(1783,65289927187904619238072468),(1784,16711950551),(1785,169882935853115),(1786,4612235516959112183844),(1787,846777897163325587),(1788,7121294495048188510236),(1789,14499438109751106387972),(1790,41209232222365490847230883399251533877),(1791,262469585527588075253608267780),(1792,819743653069250706),(1793,693311711927117899916458008596),(1795,208915598630941),(1797,11843192541426596880409),(1799,9408960997608574730392),(1800,96768029417481),(1801,136901748498605),(1802,25692072022796068251238425),(1805,7140274767832844158814675718635550),(1806,1441205211435089951),(1807,1441205211435032607),(1808,14056968488198980911154),(1809,1135009372893569078),(1810,139103322153148),(1811,1031430430157873300),(1812,8782533445845597685855752194072582),(1813,9335083946022519603333),(1814,990910679572963476),(1815,127008962560166),(1816,123315045777652445849600045),(1817,119860459159610),(1818,990912328639078547),(1819,16643981415),(1820,2039961),(1821,1139536064815923381),(1822,1387155418031431685),(1823,1062975420973555876),(1824,75264340165654882039398549),(1825,84628386433217747979804692),(1826,1139536612759609522),(1828,136904298897592),(1829,8032626513990533241755717719015430),(1830,1693419988264427545),(1831,3136225745947647483926),(1833,2089190),(1834,16711868629),(1835,4612231007312170688537),(1836,940937193163728710173769506836),(1837,140203169145015),(1838,17114644663),(1839,194068164771872),(1840,12986944727638619004960),(1841,16980222140),(1842,139103523274924),(1843,29319587364910404303454237),(1844,981896881436541108),(1845,983017481616946023962465419270),(1846,990910679707459780),(1847,139103724937389),(1848,103367511432038939215175750),(1849,126458199982199),(1850,33249444896445932046254112),(1853,12986944728738331959328),(1854,1139536614034538659),(1855,120960977117331),(1856,10256632915856673923093),(1858,41210530464962942217978345482055991416),(1860,25502392427),(1861,63140865323836744350787136037151031302),(1862,16711606425),(1863,9335169524312118607992),(1864,419240837358325359305714266051415610802180),(1865,954846687443263509),(1866,119997251088368065554096134),(1867,828753601908375684),(1868,828762948696850455),(1869,2150175607069896720337866078683142),(1870,435579043897361967706576557386363226685446),(1871,980563363679120083354257047618),(1872,846786653651262990050518360095),(1873,208915598680155),(1874,11400650838089365364756),(1877,9335034389382376636596),(1878,8302007727800892956829),(1879,1139532216055365696),(1880,1022574139008421547254860931097),(1881,7969822190145161576581),(1883,99517815881786),(1885,125358956970084),(1886,1765463836863447070),(1888,982944340424173133789904551940),(1889,8523427186984063484040),(1890,1927051767548320303795608844550148),(1891,6789217065776431997081),(1892,2039897),(1893,7084364974254520827968),(1894,6936818042713188614298),(1895,1062279495530088269697377804308),(1896,1026926279700283441),(1897,954868685662224433),(1898,963875884916981809),(1899,9150652539580336939128),(1903,1657456061760274480),(1906,1031425481549873285),(1907,76473302878764807875084435),(1908,1040435979809628338),(1909,1022438075987951764),(1910,125908376854661),(1911,828759100070363269),(1912,101166680776837),(1913,8523427191929986457664),(1914,4464643538976615276576),(1915,1148519072331612335),(1916,4612172460518357049369),(1917,828761848245624979),(1919,8412688192243149996164),(1922,7859263336088861835398),(1923,534854479576774011424604758040),(1924,140200014643334),(1926,11363649242107862163476),(1928,309521886043736399437541646361),(1929,2474746155116704740840080767598614),(1930,828762948696850591),(1931,175926222970927),(1932,66498963701488990584733843),(1933,16644882552),(1934,15973802147),(1935,1135037411917013169),(1936,869295894159302789),(1937,118761685827763),(1938,139104060399829),(1939,64381941452015000288903220),(1940,102816686727343),(1941,12913148740845991256094),(1942,534855083523274098506038673542),(1943,127008962560183),(1944,1116993324915392632),(1945,1657385143259897873),(1946,208915598770259),(1947,2398342472200383283220),(1948,99517748945029),(1949,175938973737005),(1950,139103590375597),(1951,66499000599488434212601996),(1952,7010605019008093888666),(1953,127006143783075),(1954,9298280512273314455676),(1955,124258908332213),(1956,237708969987889299084955287558),(1957,1711436585126076493),(1958,9335029899526711738549),(1959,6936818041063988297868),(1960,126035128867282862048190484),(1961,8707709976289488380037),(1962,102763306790159455309299732),(1963,8449599694786998206597),(1964,9334881263696174563356),(1965,113945870671136570301128724),(1966,10201374744),(1967,1139536614571483293),(1968,15302434957),(1969,1139532216055283766),(1970,1878069770264682516),(1971,15302066200),(1972,208915598860396),(1973,136903761911961),(1974,136901815607459),(1975,17047519335),(1977,11437373172956055117849),(1978,1135043460841013357),(1980,9150269673679700271125),(1981,7971828801270361396126752725704710),(1982,846779545894019135),(1983,136903493476536),(1984,127007687401635),(1985,1860020734655774742),(1986,176475307679764),(1987,26296534919090384597655577),(1991,968389381894627481),(1992,123616244075262640916799494),(1993,1031427131153162388),(1994,123709488275654),(1995,170428463505415),(1996,11806353092076055748637),(1997,6789226075724599992467),(1998,1711436586065584219),(1999,1387155418165714973),(2000,1139534415078629557),(2001,208915598884909),(2002,1711436585125912605),(2003,208915598516253),(2004,76472638606797828695203973),(2005,93696104699460626273296406),(2006,208915598581837),(2007,208915598680141),(2008,20771398447066532342024390612902699014),(2009,284378992093234247449779208708134702832377378155773958),(2010,3210116308882340356121),(2011,123615100264523036400721926),(2012,7121298999746791448729),(2013,175928370536465),(2014,3434452247611263752108058764759410025710010372),(2015,139102516519069),(2016,139103053717600),(2017,139104060137653),(2018,1441187618846335024),(2019,139102986395829),(2020,102762421292397422382063641),(2022,76171514105143635567362132),(2023,139103053717532),(2024,121510330073116),(2025,7140274767832659691373938421792798),(2026,9150580424255361155100),(2027,1117018612743422072),(2028,767588114284240732905093390386),(2029,8154280603887161753628),(2030,963886880704618580),(2031,1139547060267884664),(2032,1013430327111540893),(2033,9335047916675745185856),(2034,1012654901366972714194714017796),(2035,8523427187534691762322),(2036,1139547059999383672),(2037,990910679573217413),(2038,2398355982999265452057),(2039,25692072022793869227982877),(2040,84628386424216047893815318),(2041,11419197076557505870962197447618498712027061600260),(2042,8523427187535362965650),(2044,9335065932722917834780),(2045,1135024766056366199),(2046,414379549934395411),(2047,125355198398596),(2048,1139514620110077996),(2049,124258908332195),(2050,118761685926023),(2051,124258908332179),(2052,15503769763),(2053,240188176162170665285416493088),(2054,124258908332215),(2055,1867897),(2056,175938973736992),(2057,77072599961546025733398548),(2058,1914090322020401200),(2059,72237302579017722930528288),(2060,1135044009590227040),(2061,14631403592),(2062,1116996069734383640),(2064,1139547059998621724),(2065,117659958960200),(2066,119861130395734),(2067,1139532215987970132),(2068,1116958684258934809),(2069,1013428127954256070),(2070,1441205211434950681),(2071,74960190033167836387508344),(2072,74961702810315758464843860),(2073,1031441426414936228),(2074,106389051208817214545461265),(2075,1324114368627269669),(2076,15827743316089871466576),(2077,995403827665100885),(2078,139103590588621),(2079,90551810770939383988772501663127280812403616542507014),(2080,208922041360443),(2081,125908712857797),(2082,69219341839938246098862212),(2083,123159933714528),(2084,309511609325692407407106564116),(2086,2080996),(2087,4612140932570844381229),(2088,12544740816812287483957),(2089,1139532212296941592),(2091,123159664336921),(2092,124259243802771),(2093,1139536613564973213),(2094,9334908288042517373082),(2095,4543804502870635766708869174321300),(2097,16643981413),(2098,139103590449325),(2099,1603406818917769252),(2100,1148520721598955670),(2101,53171067177950769392573696896862978054),(2102,15033376864),(2103,1040457422299873463),(2105,1121499673456181292),(2107,1441292075001192473),(2108,9150616509127808974957),(2110,1031427131354554541),(2111,9150400301162933714972),(2112,102762089264516541343498245),(2113,102262634897459),(2114,118477608307068424572575750),(2115,12544330956260780974100),(2116,6899902028320287932460),(2117,94569476931743),(2119,208915598630997),(2121,626472620068435594633603653752),(2122,1135006622973837436),(2123,9150400307211321622648),(2124,7969822190145161560209),(2126,1445724208050642973),(2127,26599061548916969174122513),(2128,139103321940125),(2129,123709890470035),(2130,4462595634781988683334969405374598),(2133,68008977214817165452148883),(2134,544750141209241382111973376052),(2135,4564086916403296427452000604733574),(2136,1324114368627302439),(2137,11437535333329435811862),(2140,9335119974267702583350),(2141,1387155418165714969),(2142,1693419988264329241),(2144,84628054382822719511273494),(2145,36573252963067569612496921),(2146,169328347611155),(2147,169330495365139),(2148,6789194543930004414609),(2149,1139536614504374429),(2150,1040457420353355909),(2152,981896880899375238),(2153,9150427333204111622172),(2156,15301812327),(2157,7859128216003466666008),(2158,7859042644861767557144),(2159,2398355982999265583140),(2160,887299847174111366),(2161,6936804533563037032532),(2162,828761848849604692),(2163,90673532134729138473115660),(2164,1010196855010560369844457848877),(2165,66498890031626627358892166),(2166,8265100700813488201824),(2167,66498779238544706290942085),(2168,9150544426797242687608),(2169,8117553796211532824727),(2170,66499000721098271287066776),(2171,9335047913926362038324),(2172,9335174014164628906068),(2173,29319919509897518627930137),(2174,5030582339705136544983239137403000),(2176,419244659132234348366789034495456584114182),(2177,97020909124471417293168665),(2178,539803519245128170964003504172),(2179,139102516641888),(2180,9150409311110766297208),(2181,9150548896854583746583),(2182,76473708499944100902477873),(2183,13134568224770857787428),(2184,3726535070953660391469),(2186,4624698907589541901336720502407184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18d623a821b208d 0x2f9473186b50bb1 0x176600385b50856 0x17641b68559000d) (w 0xd9217dc2fb0766 0x14ca17dc2fb1882 0x1dac32f8ab70a0a 0x267c65e820506cb)) (q (w 0x263c4c6846d1be2 0xecc0ab89a68767 0x237c4cc898d068e 0x1d745f490011326) (w 0x2524850898f0c4e 0x131a0abc2fb000e 0x55e17d815719f2 0x11321d9c54921e9))) (q (q (w 0x349a2acc72915ae 0x1b141a389970a52 0x17663b0875d2002 0x1764317861b1335) (w 0x423a882d0f5e 0x268410d8949000e 0x27820abc2fb02ae 0x423a8e1517f2)) (q (w 0x149453542fb8202 0xd7c1b089ac8a4b 0x191619d84688bb3 0x1dac1b281fb0ece) (w 0xd9685081fb8eba 0x29d233cc46d0c4e 0x42f4348c987205a 0x2ab4552882b1162)))) (q (q (q (w 0x2fb421685d916da 0x1a4239ec02f0ec2 0x2a7c85e88290fc2 0x1e439e85ef180e) (w 0x29c2348c101005e 0x191239eca310d6e 0x15242f6876b033e 0x1cf437190470ece)) (q (w 0x29920cfc75d17da 0x28fc4df819f1f6a 0x17645b68aad1056 0x19e4000846d17da) (w 0x2a7c4148634833f 0x1a4408080011d92 0x186c31785ef0cf2 0x37c44af419f833e))) (q (q (w 0x2ab44ae882b147e 0x252c5d490bb1f6a 0x55c0038001033e 0x1d243a58256833f) (w 0x1b042ef886c84af 0x95c3bc83e907d6 0x300c02c84a28c6b 0x128e313836b0ed6)) (q (w 0x2f3a2bec57d0c69 0x27844b785b5068e 0x78231ac1010002 0x14bc50f82571672) (w 0x74c32e865f0b2a 0x189c324874f0ed6 0x78650e8a4b122e 0xb3c16385df1b65))))) (q (q (q (q (w 0x2e2412b83e907d6 0x29ac29b859d1bbe 0x814105821903c2 0x292c50e834708e2) (w 0x19243a78001130e 0x35a43078cf683c3 0xb1c28a87cd10e2 0xd8412b83e907d6)) (q (w 0x11c410582191d92 0x283c4bf8ed504af 0x423689051482 0x192408080070e9e) (w 0x202457a8801161a 0x55c6b98aad1056 0x2e24828857c8c1f 0x183c29b859d1bbe))) (q (q (w 0x22c485e81e10946 0x218c6358af51056 0x20245568aa5161a 0x18d46b983611002) (w 0x5745f490a1085a 0x1c3a780010aa2 0x67c0ab8101005e 0x33432d41e18c92)) (q (w 0x1714601805903a6 0x25521b5c36b0ed6 0x20244b08af50b32 0x25342178d730dca) (w 0x1d741b5895d1a46 0x4041c0846d0ec2 0xdac3118ff886d7 0x1c0f08c4112ca)))) (q (q (q (w 0xbea0f0c19f02ae 0x29d21b5c9db0436 0x20ac4588a3f217a 0xdac6b98aad154a) (w 0xdae017800100f2 0x2c34080834704ad 0x284c4048af51002 0x20ac51f8909148a)) (q (w 0x95e0008d73155a 0x10b43b18b1b0ec1 0x20ac51f82571302 0xdac0598d73155a) (w 0x1c3a780011a46 0x1e0f0819f02ae 0x34942d78d2305f5 0x67c0f0800712be))) (q (q (w 0x427423a400782ae 0x67e25f83b282af 0x423a8ad52179 0x17b41f9876083c3) (w 0x78212bc6130a92 0x1f3c0cc436b9aca 0x1047d68139026e 0x2b643e88ae90756)) (q (w 0x1c243a187450e8e 0x55c41388290e26 0x2874544860908ea 0x84400089c51496) (w 0x1ca40ab89c68083 0x402081e10e12 0xd1c50440418422 0x105c20989870dfe)))))) (q (q (q (q (q (w 0x6660008257132a 0x11b40cc8fdf03f5 0x1c020876b0422 0x6646b581e08333) (w 0x2fc20ccc0070422 0x1f044f08abb0826 0x1cbc5ae90c106ce 0x1494535859d027a)) (q (w 0x95e07d8001138a 0x844020819906d6 0x1c240ab4041800e 0x666108800103c2) (w 0xf04834836d085d 0xdb40a9436b8552 0x2e8a1b5c36b157a 0x454481570e8e))) (q (q (w 0x2d0c0a941578422 0x1c941b687c3150a 0x11d40f089a91056 0x55c2da81992186) (w 0x1020abc2110002 0xc0c6de43c19cba 0x269c217836119ae 0x6cc236833d221a)) (q (w 0xc0e4f080fb0422 0x269c09a842906d5 0x2a943e18d732182 0xc0c23888291056) (w 0x1d743b5845f13c2 0x55c1e0846d0ec2 0x1c0d982110082 0x1040ab8fdf0002)))) (q (q (q (w 0x6e20abd029000e 0x234053814701b2 0x20ec3db879700c6 0x1aec35a84a7106a) (w 0x2e2486081770056 0x1f4455d87c30ab6 0x20a4415870b0e4e 0x55c2da847503c2)) (q (w 0x84400080410746 0x364a015c00701f6 0x3ec00080031052 0x1e54031400394ea) (w 0x942f0864710ee 0x5dc64986511b9e 0x220c18981bd2182 0x20ac41787d10f86))) (q (q (w 0x15dc64a84751052 0x3ec108800104ae 0xc53a85ff00f2 0x394a001c0070056) (w 0x43041b6813502a6 0x20ac54f87c3134e 0x17fc00184751052 0x3ec108800114ea)) (q (w 0xe003802b00f2 0x2cd44148abb0655 0xdb474c40419056 0x26fc86082a90786) (w 0x1ca43e189a114e6 0x78441580410e4a 0x1e400190c308ea 0x1c10880010056))))) (q (q (q (q (w 0xa015cadd0007 0x3ed4536404185d2 0x1044e389a91be2 0x10600180010056) (w 0x28bc53482991f3d 0x26f45208a0f133e 0x268a03cce7301f6 0x4f47da8997163a)) (q (w 0xd1c4b5408d8002 0x3ed404684711086 0x51e10880010c82 0x145c0a386b11369) (w 0xf14000821100f2 0xac0208007097e 0x267a03cc15d0006 0x51e00089bd1fda))) (q (q (w 0x38bc3df82951f05 0x409e808d2182 0x11c424e8e0a811b 0x25b41598347177a) (w 0x55e0008e6f1c5e 0x2c9423883432201 0x166409d88611582 0x26d40ab89c1163a)) (q (w 0x26c447189b7131a 0x8440008739011a 0x37c425e814701f6 0x1c020802b00f2) (w 0x33e400140418006 0x11d2020c04100f3 0x3b24020408d9066 0x2b4c23a40418006)))) (q (q (q (w 0x26847f689be8277 0x324c4cb41478002 0x20a44178a9f1106 0x3b240a385ff08ea) (w 0x3ec10880010056 0x1e40208003000e 0xeac38987c68007 0x209c4148ad915d2)) (q (w 0xae575875a800f 0x11ca020c21b03c1 0x1a3c37d4079862e 0xc6f88a8a828f) (w 0xc56e8a8a82af 0x3ed434d89c88373 0x55c53781b91356 0x34020abc0030002))) (q (q (w 0x6e60018a791756 0x95e1eb842b05f9 0x1b3416486f50d85 0x211403d84a70cce) (w 0x1e443c9879b106e 0x32e42f0802500c6 0x360464a8e610abe 0xc4c0de8b3b02ee)) (q (w 0x289452980fb0bfe 0x2aec3e888270006 0x17ec41587c31052 0x423a882f1106) (w 0x1a62012c5af0436 0x29437980630986 0xa5415480a3150e 0xef422e83310f26))))))) (q (q (q (q (q (q (w 0x31dc5598777079e 0xd8c01489c9026a 0x357c1ae87170e32 0x42ec7f8817714a2) (w 0xbec5b68c51218e 0x95c4d5802f0202 0x6e4546802512d2 0x289448f8a53123a)) (q (w 0x2a94413888f1516 0x20ac3e188291576 0x11d441788830bf6 0x29e42d7821b0002) (w 0x2152012c00302ae 0xa0429180491852 0x2ba4239805d1316 0x82c1b784111582))) (q (q (w 0x7844f288bb1162 0x27242b2802d17b6 0x2894529891d0002 0x6644b485b50e66) (w 0x262a016c003004a 0xb40dd84270156 0x6644b485b50002 0x26aa016c003004a)) (q (w 0xc012802d10e6 0x8445f38968805b 0x159402081e114f2 0xb454680250e66) (w 0x2ae40a940498006 0x78423a8c7b1056 0xdb41a789690422 0x942da80010092)))) (q (q (q (w 0x126001802d151a 0x16d400090c30c65 0x29e4080802d151a 0x1244d5802f0082) (w 0x11a000c003004a 0x42ba001c0670506 0x428c426801d08c2 0x130c69c40258342)) (q (w 0x231c0df8002805b 0xd547a985050a16 0x266c0ce80870146 0x23141ff889105b6) (w 0x148c470884d07fa 0x12609e8b5e8083 0x76202ecd4f0df5 0x281a033c1dd017e))) (q (q (w 0x1ee0518aa106aa 0x21c5948335060d 0x21c1998b2882a7 0x55c0a9876882af) (w 0x55e1378b8482a7 0x29ac17c85bf0b19 0x66652f8135027a 0x261c0b8834719b1)) (q (w 0x6e60008a750332 0x11d40ddcadb1169 0xbbc0d08b9083c3 0xdbc58482610d3a) (w 0x29c17842578822 0x98c3f6878105ae 0x22b4744843f0882 0x269c07781e1196e))))) (q (q (q (q (w 0x1fdc5528ae904ae 0x11ec66d8829004e 0xf940dc83470db2 0x297c50e8a4b122a) (w 0x29d40cc89871512 0x2ea013c001138a 0x3a4455984ef00ea 0x9a43a2816d01de)) (q (w 0x3a2421f844104c6 0x78465b8753158a 0x2ba412b875b134e 0x20a441687f7154a) (w 0x9c1a386d908f6 0x27145448a750332 0x292c50e8a5f130e 0x34da013c001122a))) (q (q (w 0xf5c59390e3193a 0x341203ac41106de 0x295c38384b10d62 0x224c6f88a2d09de) (w 0x98c3a288ad1566 0x3a243a980ef01fa 0x2ba43d78ac5196e 0x2d1c414882d154a)) (q (w 0x267476986d908f6 0x282c4be8a6114b2 0x42368a3d1202 0x5b65a581e0814f) (w 0x12c44cf41b9827a 0xeb4349851c84af 0x12c409e8707087e 0x2acc532889309de)))) (q (q (q (w 0x3bc3a289df159e 0x1d4c131826901d6 0x1ebc65b8ac51d12 0x20b456c8aa515d2) (w 0x11ec2f788271052 0xbc1af8347168e 0x291448489810db2 0x23a453b89a11426)) (q (w 0x23a44df4299814e 0x1d414c82c99376 0x15ba013c0270002 0x329453582f90b7e) (w 0x209c4d38ad90252 0x664310847503c2 0x271453a843906ce 0x2602174c00114be))) (q (q (w 0x29dc4df82fb98be 0x26ec62f8a6085fb 0x299a181c00112fa 0x23a41814313a222) (w 0x9c4f082e905fa 0xba620890fc804f 0x22b4239833f1b59 0x6ec54742fd904e)) (q (w 0x32dc1348e908377 0xcae5a581ba8607 0x297c31082e9134e 0x261c0008199040a) (w 0xba64e2802714ea 0x2064574882715fd 0xcc63a3880f15b2 0xba4199cc5f13c1)))))) (q (q (q (q (q (w 0xba64e28a89130e 0xbf219ac25105ad 0x2b6407780fd154a 0x4f47b988f9101e) (w 0xbf46f88a5685fb 0x28f44808a0b133a 0xc4c4cf42fd8002 0x2d2c47482fc8627)) (q (w 0x32dc131830285fb 0xbcc12682d6869f 0x1d4c26484fd05e2 0xdae31e86d90eb6) (w 0x2ab43fd882b1192 0x1e8c3f5834f100e 0x864105843f08de 0xef64848a451426))) (q (q (w 0x6ec547815f1f09 0xbf44d083bd0783 0xbf6000807507ca 0xbf44be8cc71301) (w 0x41648001040a 0xef680c8a6085fb 0x298217ec00105fa 0xf160008c5f11d2)) (q (w 0x41e288e912f9 0xf1417d8a76878b 0x417e89e10592 0xaa013c02705d2) (w 0x417c36f84750bde 0x6845b48a7d086e 0x2c2434e82890f0e 0x6cc236841106de)))) (q (q (q (w 0x1c405d42e98252 0x4dc51b8acf00c2 0xeac587884716b6 0x3da430085f31b4a) (w 0x245436c83470eb6 0x2ba44168a1d1496 0xb1c16582cf1052 0x2b643a38b0d07d2)) (q (w 0xd9c10d8475104e 0x57417489e10872 0x452f821b0c92 0x162c7c084be80e3) (w 0xd3a174c54321d6 0x10fc1a2820d15ee 0x18045a342fb8882 0x3a7c3a28e311566))) (q (q (w 0x9a40778acf0f06 0x32dc562863d04c6 0x2fec4148aa515d2 0x2a941a742fd8436) (w 0x11d409c83c59052 0xcfc34b82fb0756 0xbc1af82fd068a 0x27145448071134e)) (q (w 0x24545258a1d130e 0x2782038c0270436 0x21ea17dc43900ea 0x3bb477d839d06e2) (w 0x4a41eb828916c2 0x11c63a38fa288bb 0x20a4574807513c2 0x417d821b08ea))))) (q (q (q (q (w 0x32f42f78fcc8947 0x28e41a385b92016 0x29847a2812913c2 0x417d821b0946) (w 0x329422e89828947 0x1d1c56c8ae90f8e 0x2784413882906ce 0x25f44c4807508ea)) (q (w 0x86c00082fb0946 0xd1419f830285f7 0x32dc17e813904c6 0x28f4505899d116a) (w 0x3e5c4148aa50002 0x86c23a882715b2 0x1d543848fd88607 0x401417485ef1842))) (q (q (w 0x209c56c85c10a86 0x86c23a882915d2 0x283c1a382fc88bb 0x3e5c12b8f731482) (w 0x86c23a882715b2 0x17bc52a90ea84af 0x1d1c3a987550d8a 0x150c22e900513c2)) (q (w 0x20a457482570b82 0x1e0a12bc21b08ea 0x4dc24e824904da 0x1c3c73690eb19ce) (w 0x17bc30085f3000e 0x1b7c3ad8f690ea6 0x22244cc89931346 0x18f44138ad91f2e)))) (q (q (q (w 0x150c802882915d2 0x348445a426d8b82 0x2b642e0854304da 0x1b7c129426d904e) (w 0x299a129c9a3133e 0x94c1af8f73160a 0x2ba4181825704da 0x209c4148ad9154a)) (q (w 0x94e10d8b4b08ea 0x6cc2e08fd105d1 0x98470842579236 0x32dc0ba83ad067a) (w 0x2c943c6881508f6 0x9b61af802f1582 0x2da4202908b02b1 0x229408a837d0342))) (q (q (w 0x95e77682570b0a 0xbf6556882b2059 0x95c53f826b196e 0x57421b843913c2) (w 0x78212bc00114c2 0x39545368303827a 0x26a40008a610436 0xbec12989a904ae)) (q (w 0x25ea129c02700e2 0x4014174862b0c32 0x83212bc5c10a86 0x1dca106cbfb1f76) (w 0x3f407784058496 0x2a941d68ac5196e 0x834413882915b2 0x4f42d1826d119e)))))))) (q (q (q (q (q (q (q (w 0x86c338825712fe 0x25cc46d800112fa 0x25ac1af802f12f2 0x2624013807105f6) (w 0x95e21c89e104a6 0x2b1465b80fd1f79 0x3eec10688cf164a 0x2aca136c441087e)) (q (w 0x117613387450c02 0x1f1c3ad80fd01de 0x2ba45628cb70cae 0x1b441368829154a) (w 0x25cc46d82571306 0x1c417d896b12f2 0x95e1298989004e 0x4d409e8cfb12fd))) (q (q (w 0x25f44b5825703c2 0x86c00082fb04a6 0x3152129c071004e 0x1d436c83471c46) (w 0x388a03ac001138e 0x2d1c62a85ef05d2 0x86c2e086d9068e 0x271c00089bb11ca)) (q (w 0xe1c07788ac84af 0x1d0c17dc84705d3 0x2a9430085f30e26 0x20a45a38c551422) (w 0x168c81686d9068e 0x26c410d8257137a 0x271c4b689b711c6 0x1c4c30082fa84af)))) (q (q (q (w 0xbee31e87530eb6 0x25b403a82571319 0x9e013807104a6 0x3f542368bef03f5) (w 0x452f81b30e9e 0x1d3c7ea8be480e3 0x38aa03ac0010366 0x23141bd88dd1aba)) (q (w 0x278420c87651d1e 0x94e48b84370872 0x43ec50885dd1d89 0x15dc51b85b92016) (w 0xd1c10d8a1d122a 0x4dc09c82632216 0x297c12981bb21be 0x6cc000874f1faa))) (q (q (w 0x1c417e8a748377 0x95e1358cb684a7 0x94c12b81bb14f9 0x29d44e28075134e) (w 0x1c6013898700e2 0x1d65f2862d21f1 0x11b4564836514b1 0x22aa0ddc0010366)) (q (w 0x278420c8bed1cc6 0x1b1473a42538872 0x17bc378875d05fb 0x28b4294900b0ece) (w 0x11b439b85951da6 0x6ec129821b0002 0x6ee000802700e2 0x17044d08a23133d))))) (q (q (q (q (w 0x94e1a3873711d2 0x280c26f82c707cd 0x32dc07e80ef04c6 0x284c1b384391e6e) (w 0x86455288191212 0x3dcc65e880f0416 0x17045328347027a 0x176c21c873711d2)) (q (w 0xd1c80b876686cb 0xdfa251ca2f0a52 0x2cac15e825b1dce 0x5d433f868100b6) (w 0xcf40758c6b188a 0x3dcc65e80491026 0x16542e084a3027a 0x151421c86c50e6e))) (q (q (w 0x86c81e875d1cd2 0x40f4734825306ca 0x17042a18c3882eb 0x96e1a38cbc84a7) (w 0x268410d8253133e 0x18b45f7817511d2 0xd960d9800100ea 0x29c2251c8e914c9)) (q (w 0x203c552825711d2 0x18b412984a31ee6 0x86c12d83128987 0x10e431682530986) (w 0x2fbc4f0817506ca 0x1d40d981bb0c5a 0x5d6000802700e2 0x20b429487af1a4d)))) (q (q (q (w 0xd1c4df8bfb136a 0x1b1400089bb11d2 0x5d47ed81bb8eba 0x9c038874f0366) (w 0x86c18141758002 0x17044c0897f04a7 0x44be873711d2 0x25ac5f789e10872)) (q (w 0x1d40ba897d12da 0x9e000802700e2 0x29f41308c8f0ae5 0x297c391866513f2) (w 0xa2453e86df0002 0xe7478287470d3a 0xdb41e1812913c2 0x452f8917167a))) (q (q (w 0x16fc8378bf280e3 0x3f429f40758a86 0x2bcc56582190876 0x2c946e4847b151e) (w 0x230c4678b0d1582 0xd8436c83470ea6 0x245469189e10e8e 0x1c44d38a1d1496)) (q (w 0xbea038c9871512 0x2a94574838701fa 0x315441487130e8a 0x5d636c8347205a) (w 0x3a7a12dc8d905d1 0x9a174c8470e8a 0x3cbc72d407180e2 0x1d603a84bd0ed6)))))) (q (q (q (q (q (w 0x434217dc42b0ad5 0x117c82d88c5109a 0x3c6a181c41906ea 0x1a12189c54320de) (w 0x98402a8be31d1e 0x175c6998acb01d6 0xd1c316815d0626 0x40b44148aa50436)) (q (w 0x452f82fb134e 0x1d418189e114ea 0x20fc0008a5f122e 0x33e4013898700e2) (w 0x42cc3a94027804e 0x20a456c8ae91ed2 0xbca038c475104e 0x1e8c6fd87771f56))) (q (q (w 0x427c02f80ed036e 0x209c56c8cdb02e2 0x20ac3e188290fee 0x29aa03ac21108f6) (w 0x28dc03a85a71876 0x110421c89e106de 0x29d40cc8071087e 0x1d6c7b485ef0c0a)) (q (w 0xd1c23d882915d2 0x297c50e8a4b122a 0x261c10889c50002 0x261c4b28a890db2) (w 0x2ab44158c8081db 0x269c07c8ac5036f 0x259410889c501da 0x297a076c987004e)))) (q (q (q (w 0x99416b42fba062 0x1e1403982f305e2 0x1c3f9843f0882 0x195c7b4819919ce) (w 0x17e43fb8ae914ea 0x2d1c41486050c16 0x41a38c5f08f6 0x84450e8a4b122a)) (q (w 0x1dc5f042658dbe 0x29f2181c2f30b4e 0x259454480ed04ca 0x3b60138987138a) (w 0x99652c85c114c9 0xc4e4ad88e912bd 0x329c52b8b4b0961 0x29c0008a5907ae))) (q (q (w 0x10fc2208074814f 0x299482b813d00e2 0x284c522890916c2 0x1d6c7b48e491462) (w 0xd1c23d882915d2 0xf5c05386d90422 0x260203ac2110532 0xf5c03a897d1c92)) (q (w 0xb2410880010532 0x418983bd0002 0x3dfc31d896280eb 0x1c1c4b086b10de2) (w 0x1ebc4aa85290d6e 0x40b44a4882d07ae 0x251c0ba86d9068e 0x259c4a888d712ae))))) (q (q (q (q (w 0x40b2053c00112b6 0x364a015c6d90056 0x21fc5608ae9041a 0x25dc2dc8c93110e) (w 0x25e44b988db0436 0x8320bac6050056 0x5d44b6420d9192 0xe72015c6050056)) (q (w 0x390c1d680eb06ba 0xa547fd8a6d027a 0x29fc642828916c2 0x5741eb8a390d6e) (w 0x2b640008a61138e 0x40b441587c3104e 0x28e42dc8e0282eb 0x390c53685c10a86))) (q (q (w 0x1f0c0ba89a901f2 0x26244e3902d1056 0x86c053802b14c2 0x9c00080ed00ea) (w 0x187c23681fa8057 0x1daa03ac00114be 0x2ac4747897507e6 0x5c2053c61f0ec2)) (q (w 0x1fec21f84410606 0x201c67288f918d6 0x29f412b826b1012 0xd7c07c8a6b014e) (w 0x1d420989a70396 0x2ac430f86c50ec2 0x2714525815d0332 0xd1c108800114be)))) (q (q (q (w 0xb3437a832680eb 0x21d45678845052e 0x4dc323843f10ee 0x5c46c08ab500be) (w 0x16e473d834702ee 0x19ac0cf8a1e80bf 0x12a42578de10e46 0x17d402f80eb19de)) (q (w 0x16e464986030bde 0x292c48a815d146e 0x20b410889c5143a 0x20bc441882b0f86) (w 0x150c2bb8a75205a 0x1d441f800114be 0x1e4421b830c814f 0xbcc162807307fa))) (q (q (w 0x29f436a86b71702 0xdbc1cf82610512 0x3ac07b89e10826 0x390c65e88fb19b6) (w 0x29c535813d0b46 0xd1c10889c51496 0x1fdc413886315b2 0x40b441587c31052)) (q (w 0x17a053c07514ea 0x16e464986030bea 0x20bc441882d0422 0x40b441587c31c86) (w 0x269c07c8a3700bf 0x259403a8a75014e 0x292c50e8987138a 0x1d60158027122a))))))) (q (q (q (q (q (q (w 0x844024cb4b0091 0x32f44f040a781f2 0xf5c7a6873a81db 0x3dc0b6894881ef) (w 0x39544ae813d01da 0x252c18983470436 0x9c000895b128e 0x2962076c02b00ea)) (q (w 0x3e402f80f79be2 0x25f44dd8add133a 0x28b451e89011416 0x28b209bc0011caa) (w 0x267407c80490b4e 0x44dd8a5715ba 0x28ba0b6c1370422 0x283c07c84a300be))) (q (q (w 0x17e4cf89051482 0x172c4d080f90091 0xbf20bac2110b2a 0x17bc378875d1696) (w 0x220c2948c930ece 0x40b4053882f132e 0x17c39b859502ea 0x12202fc211068e)) (q (w 0x25fc4b580f91d92 0x17e09b821100be 0x17c4b68f630375 0x1d4076816d15ba) (w 0x334122402b8056 0x2ebc57b8af280bf 0x1ac48378a8280eb 0x150c51b86b714fa)))) (q (q (q (w 0x29e015800114be 0x2d243b480e111d9 0xf0c5ab843308be 0x96c45f40e18ad6) (w 0x20a41348aa515d2 0xd1c36c847b1766 0x11b40ae80e1134e 0x287452589150056)) (q (w 0x8444c3800114be 0x2a24053802712ca 0x15cc46884b481c3 0x2aca076c61f1562) (w 0xbcc54b860300ee 0xb2c16787f71106 0x168c5c08829105e 0x1b540768a75205a))) (q (q (w 0xa1c0698a7d068e 0xe74130869d0512 0x2d5c4f081611e0a 0x15ac1b683c30826) (w 0x292c48b891502ba 0x297c5358211143a 0x2af43b540778002 0x452f807717d6)) (q (w 0x29c0708965130e 0xaa013c02b004e 0x3be2013c02719f2 0x3d9443f402b8da2) (w 0x54c6f040779926 0x259486984270d96 0x364a053c28105ce 0x34e21c8ced15d6))))) (q (q (q (q (w 0x25943658eed1bc1 0x1c2070c28114be 0x2d2c25f866b20f2 0x15dc000819905f6) (w 0x33745e5816081db 0xcf421c89e106de 0x221c5608bfb1b26 0x3be42dc86c51926)) (q (w 0x8440008a5f122e 0x3b453a8a370c0a 0x414080e10422 0x278419e8c5c826f) (w 0x54e17390d3014e 0x40cc8b4b00e1 0x5847be8d9282db 0x103c1b78cdd1582))) (q (q (w 0x34c3ad89e1119e 0x8440b68a750c0a 0xa0409b8f7502a6 0x27140008a5f122e) (w 0x410c34541379512 0x287c30c83b282a7 0x1c8c33584bf2066 0x11a43b5416d8a86)) (q (w 0x3a5c30c89e9066e 0x1a147768ed711ba 0x11b40ae816d0e3e 0x452f8543122e) (w 0x8320b6c027050a 0x29d455681999056 0x3e47f680ed158a 0x24540b689650422)))) (q (q (q (w 0x3b64e28a1d1496 0x20fa0b6c0f91589 0x4dc4d383e301da 0x2a24013846d02ba) (w 0x178c2f0857e81db 0x18842918bc0826f 0x410c6f08b2a833f 0x6ee3358d4f187e)) (q (w 0xdbc66e8f4302c1 0x24fc03841618502 0x2a0c0dd8f7502c2 0x271409e89170d62) (w 0x5860008a5f1512 0x278419e8f7518b9 0xb9c86980a701c2 0x28da053ca5f1512))) (q (q (w 0x29c1088a6b02c2 0x172053c001138a 0xa0c7a7883f095e 0x148c426889f010e) (w 0x452f8027082a 0x10dc21c89e10ed2 0x22047d28e8a80bb 0x20ac464847b1c0e)) (q (w 0x259407c8ac5155a 0x24540f0844100ba 0x3865448a1d1496 0x2ba44138fb30ea5) (w 0x203c56c87471032 0x1740cf8f7313c2 0x82c10d896514ea 0x9c07082050422)))))) (q (q (q (q (q (w 0x297c50e8a4b122a 0x2a241af813d0002 0x3b453580a7134e 0x269a02ec9c5004e) (w 0x3efc4b284291fda 0x2fac20b89e10872 0x1744e2800114be 0x4ec0b7405d804e)) (q (w 0x4d421b8d7100b6 0xa845cb8c751e2a 0x4ac08b8211113e 0x109c1ce896501d6) (w 0x15ac1b683c30502 0x1b7202dc00114be 0x1af406b85df01fa 0x2b2c5d78753049a))) (q (q (w 0x2ba41f483eb15e6 0x209c4148b0d154a 0x29e1b0874708ea 0x2ab430085f30fe9) (w 0x35e57980751a66 0x18142d18f650f79 0x16fc32e40e181f2 0xb9c0538ba281db)) (q (w 0x269c50e8a4b122a 0x1745a58a8900b6 0x3ec43a9413b804e 0x20ac46483eb08e6) (w 0x1d44008aad161a 0x5861b0874715e6 0x3a4429e824f0f51 0x11cc3a983431102)))) (q (q (q (w 0x2ab441388c31596 0x1d1c017881b161a 0x5be0b080fd06c2 0x62c0eb80831e11) (w 0x584075816f07d6 0x2784535874706c2 0x29d4310819f01da 0x82c10c821b12ca)) (q (w 0x2d2c09d82050422 0x9c544805b134e 0x28745258917122a 0x16e02e800114be) (w 0x4406f84b51889 0x287c3b5880d1856 0x3efc40f8ab10dca 0x1d7206fcbeb082e))) (q (q (w 0x2a94579413b9fd2 0x29d45a58a3f1052 0x105c07c89e101be 0x3efc5f589a712ca) (w 0x9c02e805b176e 0x2b1202dc00114be 0x14f40ca405d963e 0x93c126877907de)) (q (w 0xd2c3d18e910f92 0x2b04592847b070a 0xbc46188cf161a 0xd2c62540df86c2) (w 0xd54594419f8686 0x10e40f041bb8132 0x456e899c8397 0x3dc10d84ca83f7))))) (q (q (q (q (w 0x20ac5058901147a 0x26ec5628aad1192 0x3de02d800103f6 0x3dc52b8a271589) (w 0x453081fb1376 0x33e402d40f780b6 0x65a07bc0f7041b 0x1184231807b004a)) (q (w 0x383c3b580591fc2 0x2aca012c4150a46 0x21d474f87451fa6 0x3a241258777159e) (w 0x2a945748883196e 0x20a4417813902c6 0x2d2c51f81e119c2 0x15dc5058901147a))) (q (q (w 0x9452c80ef01fa 0x3ac0fd8e9312b6 0x44dd800102ba 0x16410d8a5880b3) (w 0x7ec749895b004a 0x96000815d01d6 0x300c40785ef1b95 0x86c0af8a590756)) (q (w 0x278421c80a7040a 0x7ec017835f004a 0x28f402d802705ce 0x3dc5308a0b1202) (w 0x3232012c0011376 0x256c02ccca515b6 0x2784213835d0872 0xa047099073073a)))) (q (q (q (w 0xb9c000899d07ae 0x40dc8a5682c7 0x65e0008a5702c6 0x2214007828300f5) (w 0x1dac855846108c6 0x65c102821b14b2 0x1ee0008523082a 0x137a0cbc439014d)) (q (w 0x65c105816b026e 0x32dc1f483eb049a 0x204c55288191082 0x1d1c21c8f73101e) (w 0xd7c4ad807b13c2 0x58c74980fd01de 0x9452b8fdd027a 0x9c173815d1376))) (q (q (w 0x282c4808a3d00b6 0x3dc075800114c2 0x21347934025841a 0xc1a03dc523082a) (w 0x3d3c0ee83f9188e 0x229c8568283010e 0x213403d85870082 0x1064708523082a)) (q (w 0x338a03dc3d721c9 0x3de21c83670436 0x4de4c689a1133e 0x252c4da802b1381) (w 0x1bf4720839c8057 0xac77c85290d8a 0x324a015c94b136a 0x2b7409b41638c0a))))))))) (q (q (q (q (q (q (q (q (w 0x65e4f08e5511d2 0x1e043f386950539 0x23ec1d78369062e 0x2b644318eb1194a) (w 0x168c63381710f7e 0x6e609e872f0436 0x267c0dc88e91341 0x238405180a51caa)) (q (w 0x118c4c688df1332 0x16c0138e1308c2 0x943b58197086e 0x161c033419780b6) (w 0x22420dcc41507ee 0x6e418382831182 0x303c0ac83550106 0x148c20a804108c6))) (q (q (w 0x440c6c9404191c2 0x10dc47489a10c0a 0x267c02089490ed6 0x384c4c689a91caa) (w 0x16c012802702ba 0x2992020c19701d6 0x6e64df8b9d19c6 0x324a015c3d70055)) (q (w 0xfac4ae8a2f036a 0x2b645868883194a 0x10e423a8827105e 0x34943a381b90056) (w 0xf5c075839d06ba 0x10e402c402ba0ae 0x271c4b38a6d00b3 0xe74724835d0056)))) (q (q (q (w 0x41eb828100f6 0x23a409b402b81d6 0x1044f08e550056 0x9402d8027032e) (w 0x4112015c05b19f2 0x1061428eed0936 0x1d6c70384ff2229 0x1f5446481bd1d12)) (q (w 0x2b142208809155a 0x20a423d83191f76 0x271a03dc6051eca 0x10e44d889b701ae) (w 0x20ac6da84751b06 0xe1c4008aad15b2 0x9206bc21b005e 0x17209bc05b1caa))) (q (q (w 0x21ec44e813d0b46 0x65e10d80eb022a 0x5945208a0f0331 0x335c026813d155a) (w 0x86c1af805d158a 0x65e093819682cb 0x43b20ccc73700b5 0x186479f4197832e)) (q (w 0x10541be80e88373 0x18640d281d881d3 0x25404d8d6f048e 0x148c14290330082) (w 0x28a04ac0e9082a 0xc45e81df0142 0x3d3c00784ab0c56 0x5420a8283010e))))) (q (q (q (q (w 0x2547ff80870372 0x6642e5819701d2 0x11b40ae8523082a 0xac012805b004e) (w 0x23a402d4003826e 0x4f43814095804a 0x415c0b28a6d1472 0x4f4536409b86be)) (q (w 0x29b202ec16500ba 0x1742d1895d00f6 0x2b14556882b08ea 0x2d1c31f819e80bb) (w 0x181436880e1011a 0x252c4e389c1137a 0x17602e88e3136e 0x3e44aa86b112c5))) (q (q (w 0x237203dcd250136 0x410c5958057095e 0x15e6a7866b0d4a 0x3a243e3845d0eb5) (w 0x20a45528ae9070a 0xd7c09e81e104da 0x5d4132408d8da2 0x172c1c0800112be)) (q (w 0x942e5807b0137 0x181403b407b80b6 0x271c4df89b501f2 0x258203bcd251296) (w 0x235c4ab895d011a 0x3f4077896712a2 0x1ec02b805d01f2 0x349425e80770136)))) (q (q (q (w 0xc0cc85950b96 0x9402d802707ca 0x582001c1370056 0x4e45368a41141e) (w 0x10e479b804d027a 0x290450780a6804b 0x10e40f0804d027a 0x17609e81ca80af)) (q (w 0x1de53b825314d9 0xe147448f170019 0xfa45528ae9104e 0x22d40b7880f15b2) (w 0x284c522890914ca 0x86c07e80ef02be 0x15c012820b0432 0x3621c80770e8e))) (q (q (w 0x26d441680610175 0x2d6c3cf847b00fa 0x17cc6738b0f1102 0x2ebc74487530c02) (w 0x3bc21d843d01be 0x35c05380f901fa 0x26fc71189bd0436 0x26c447189b7138e)) (q (w 0x27842ec8095001a 0x9c17381370006 0xe02d8cf90056 0x10dc22f8fed1375) (w 0x256c709899d0ed6 0x3fb2006c00114f6 0x256c4dd80258872 0x344f08add133a)))))) (q (q (q (q (q (w 0x3667c800114f6 0xae07c85a30091 0x384c73190f70ec1 0x159c6814049882e) (w 0xf5c14084290e76 0x267c1b3805880af 0x15c4a48e55131a 0x1244f08cf91f7e)) (q (w 0xac8124049801a 0x185c7b18fcf1f82 0x389473187611a4a 0x39a2015cfbf082e) (w 0x2ac43728b550a8a 0x257202cc5cb103e 0x252a012c9bd004a 0x1cda02ecd2500ba))) (q (q (w 0x404a030c9bf0136 0x2784012805d01f2 0x15c02c80610bb2 0x3efc0248e550056) (w 0x16c0018027001a 0x963148e68801b 0x3602d8cf90019 0x1dac21b88490155)) (q (w 0x2ba43f5836a804f 0x22c48428ac10ffa 0x9c4be402b9176 0x9e006800114c2) (w 0x1d4c2ef86e10c19 0x1d1c1758baf1b9a 0x2ba431e88bb164a 0x110401540499162)))) (q (q (q (w 0x12c46098735087e 0xae62f87290b52 0x11ec562816b0e69 0x23245608b25166a) (w 0xdaa02bc729119e 0x8643f5834f16fa 0x2a3c23d90850882 0x404202ccc5f1e2e)) (q (w 0x233c5608c410422 0x196c0fc805e80b7 0x16fc2a1858d01da 0x150c75687c500bb) (w 0x814808405f8b7e 0x188402d406181da 0x16e4678ac100c2 0x1dac3b3833b1541))) (q (q (w 0x2d1c2f780ed00ba 0x150c80283470db2 0x351202ec46d0b7e 0x17410280ed0bde) (w 0x3b202dc15d00b6 0x7844a382050c42 0x150c2c681351fda 0x25b44b58b4b0b7e)) (q (w 0x11b40ae805f00b6 0x1a9c357891280b7 0xacc17b8497114e 0xa1c64e83fd109a) (w 0x2c24310841104ee 0x15fa02ec36f0252 0x4f42d48515098a 0x15fa030c95d12ae))))) (q (q (q (q (w 0x16a43a2853d1f3a 0x1de4ae8dc7027a 0x13443708f3500c1 0x18646b863d00ee) (w 0x1de21f833f08e5 0x1d1403dc6430afd 0x17742bf407d8e22 0x1d543a98e310a7a)) (q (w 0x14543c2887900fa 0x148468f813d011b 0x7647cb81a10916 0x104421b8277050e) (w 0x4a4324805d1612 0x22bc4318ad90c42 0x59c58040958e6a 0xd9c21c83310756))) (q (q (w 0x345c425409b8e8e 0x29e0948b090822 0x2ee1b384391949 0x251c31080a712de) (w 0xaa053c2050422 0x273447389d3068e 0x169439a402b93b2 0x2b0464040d782ba)) (q (w 0x359406fc0d71176 0xa1c0d0892e81c3 0x2c2404a81d904ee 0x18409486210822) (w 0x218c5608ae900ee 0x35c45788bb1162 0x19240ae809b0056 0x8641058211040a)))) (q (q (q (w 0x2ba471187528057 0x1cd421b88b100ba 0x252c36c85a90156 0x384108802b137a) (w 0x2c244a3402b9aca 0x260c44082891c0e 0x21e403e86b50ea6 0x10e4220896f0a2a)) (q (w 0x25cc46d8c1308ea 0x2ba4457886312f2 0x22ec5608f171162 0x22bc56c80a70e6a) (w 0x4f42d486690e6a 0x1924015896d12fe 0x34013805b1aca 0x123c24885808057))) (q (q (w 0x146428d858280bb 0xd7c62c4061811a 0x17403b806111be 0x2b644318ac115d2) (w 0x1cd445788bb1162 0x3a52030c13d0b52 0xf1203ec25b04d2 0x15c1e08059087e)) (q (w 0x3b545208a0f133e 0x864105846d120a 0x37c105821900c2 0x1aec429852c80af) (w 0x95403e875b09fa 0x2c943fe8ae905e2 0x124625831d064a 0x2ac10588bb1162))))))) (q (q (q (q (q (q (w 0x16a477a86690e6a 0x26344de83470db2 0x15c4d888e3136e 0x1266b286490002) (w 0x110412586691d21 0x3dcc1d68cb7087e 0x22bc45d8ad9164a 0x16a4553873501fa)) (q (w 0x25ac4bf835f027a 0x236c4b9897912da 0x16c6b2802b0092 0x3bd2015c027001a) (w 0x29b42d480498e52 0x2c24426909480af 0x10dc21c89e30822 0x1f9c2f2829c80b3))) (q (q (w 0xebc19f83691b5a 0x16423984d5194a 0x2b0402b821112ce 0x1cd445788bb15b2) (w 0x4f43948919149e 0x17c0068a6d0b52 0x2624013846d02ba 0xcaa02cc02b138e)) (q (w 0x150c2df858d026a 0x32dc21f853e80b7 0x3f456c8b251ee6 0x1cd455388af1176) (w 0x15c2d4820b0432 0x26a41af805b14da 0x26244e3872900b2 0xac5278a211232)))) (q (q (q (w 0x41da015c027001a 0x1ca439a88bb1582 0x213469d4057801a 0x86c69284111612) (w 0x16600684370092 0x12402c821b13b5 0x16600680ab0872 0x16402bc0571301)) (q (w 0xac0ae88f1004e 0x1f46d64027801a 0x26845098a4500b3 0x2b6451f8f9708ea) (w 0x2b0403b8b25115e 0x242402c405b9176 0x1244d08a13148a 0x22ec5928ac1205a))) (q (q (w 0x16c21f87290e6a 0x34394873500ae 0xac0ae802711e2 0x11046d34027801a) (w 0x3bd43848c548093 0x243c10d83470db2 0x574013896d137e 0x181a013c00d0056)) (q (w 0x26244e38a770b76 0x9e006802b004e 0x24f2015c1e714b9 0xf0c68940578d6e) (w 0x9fc24c405986da 0x56c0c2405b8526 0x10e41988ca480bf 0x1f636f8aaa80c3))))) (q (q (q (q (w 0x3bfa046c03b055d 0x33ac39a40958b9e 0x20a44158ae9166a 0x220c38286548137) (w 0x86c39a8ceb119a 0x16ec04d8bfb0c0a 0x123c43c8a9a814f 0x2e45ad85151896)) (q (w 0x13c4388874303ea 0x1d5458386551b0e 0x362c6768e070eb6 0x218c3c68ae91106) (w 0x22bc45d88b11172 0x26c5fd8319014e 0x29e10d85bb0c0a 0x2d6c223813d00b9))) (q (q (w 0x1d5427887430e8e 0x1c9c28a88210eb6 0x2ba445788630c8e 0x145443c86551162) (w 0x361c45d878d1b16 0x86c2dd865103ea 0x35c2055c8b91106 0x314c39a40b98542)) (q (w 0x37e01785bb01af 0x12f2070c61f0ad9 0x1aec4fd40e98b82 0x3c947f1875c81db) (w 0x4e60068940826f 0x11ea0adceeb0d15 0xd845824161842e 0x11d41048e8a82cb)))) (q (q (q (w 0x211a0b3ce0708e6 0x5ae31e875b0c02 0x5be1a583430fb1 0x394a0bac5231245) (w 0x2ba422441858d1e 0x10444a741979576 0x3fe07f8a1a8333 0x157a0cfc0f91c85)) (q (w 0x1d4446680fb15ea 0x395454541b98c12 0x40068a6314de 0x125424c856c837b) (w 0x35bc00f8015003a 0x7ee2ec83848397 0x3760bc80dd1c01 0x3e9c5ad8e8b0429))) (q (q (w 0x2a9a0bcce891c0e 0x3ac0938115125e 0xea40f881448413 0x21c46e420d875a) (w 0x8560d281dd214a 0x163a10cc6051a89 0x3c82122c54b0296 0x1fa481b42478516)) (q (w 0x2bc3c880930972 0x5c43eb83210052 0xeb469c838902e6 0x218c592878d1ee6) (w 0xbc42b886115b2 0x24e09e810106be 0x18f4056908f108d 0x5ce2cd809c815b)))))) (q (q (q (q (q (w 0x4312129d0c70f31 0x43a43a9425581de 0x21c877425b8eaa 0xfac58b875284cb) (w 0x9fe2dd839684db 0xc5c05a8d072161 0x11d41d483e91b92 0x2b0440a881d1f8a)) (q (w 0x2d621c83670e52 0x1d1c3a987011f89 0x21143f2829c852f 0x177c18d82510d7a) (w 0x209c58683eb07d2 0x10e41b383a9052e 0x233c3a9875509f6 0xa5e3a38729016a))) (q (q (w 0x5241bc8c3315a1 0x43245684299879a 0xabe1e683770542 0x364a164ce53150d) (w 0x26e2dd80a70136 0xe841cc871f0791 0xb2e56c8abe814f 0xb3639785a91891)) (q (w 0x17c201cc03901a1 0x2c0c0f880b10052 0x86c0b8817708ea 0xe1c1b1838d005e) (w 0x2c601785408053 0x15ba068c36107dd 0x3b920b8c5430b86 0x67482e417780d2)))) (q (q (q (w 0xbde206876083e3 0xe3217dc8ad0159 0xd60838d2b006a 0x2d6a17ec285169d) (w 0x324c73d85f303ea 0x58a181c34308de 0x397c6494163842e 0xc4e7528ac4861b)) (q (w 0xbea190c609153d 0x41c07a8b2515d2 0x1cd455388bb1162 0xc9e00f82e485f7) (w 0x2c2195c739122d 0x141c29940b1849e 0xcde1a984848663 0xd3e1af810519ed))) (q (q (w 0x245c1ee8d470655 0x3442a432b9a8e 0x3c00b8d4706cb 0x38e448b43698032) (w 0x22541b488d51a8e 0xdae34784be86d3 0xb221c4c66b0591 0x1a9416443978d42)) (q (w 0xece35182c8875f 0xb22154c2a90591 0x1be416443bd8cde 0xa8e15182c88783) (w 0xb22153c2a70591 0x318c16442ab8556 0xf1634382c88787 0xb221e4c8050591))))) (q (q (q (q (w 0xab416443f3998a 0xfe65dc82c8855b 0xb22206cbc30591 0x306416444479432) (w 0x117671782c88893 0xb22234cf430591 0x3fd4164446f9fce 0x124686682c8890b)) (q (w 0xb220cdc19b0591 0x15e4164430b8616 0x12c66a782c88947 0xb2225fd06f0591) (w 0x28ac164417b82f6 0x131677982c88987 0xb2224fc49f0591 0xb4416444c99666))) (q (q (w 0x132e65a82c885a3 0xb22268cec30591 0x30c416444d5a012 0x13c65de82c889df) (w 0xb2227ece6f0591 0x326c16444ff9e5e 0x141e77482c88a0b 0xb2228bcf1d0591)) (q (w 0x1a3c04642c98a76 0x14663478a42811b 0x64007801706d1 0x1c64655400f8656) (w 0x2ab476740178e26 0x41400b838b1012 0x1a2443340178c12 0x240c07088848033)))) (q (q (q (w 0x125424c85950b6a 0x40aa070c00f1146 0xcae0078499092e 0x3ac07c8fd1114d) (w 0xb5444e4369801e 0x38424c849b201a 0x4442836902ba 0x3c3a78891112a)) (q (w 0xb5412c8b6685ab 0x2254000888506d2 0x22440ae80e10e9e 0x1abc27f8e6881c3) (w 0x1d743b084230dda 0x1384273849701c2 0x3444a42d5801e 0xb54391837f1632))) (q (q (w 0xb5600784990936 0x229c86883930ec1 0x2d9444a8001110a 0x3c27084e705aa) (w 0x11640f7815485ab 0x2f9c24188a5086e 0x36e41c883930476 0x2214098812f06da)) (q (w 0x228c32484e109ce 0x287a097c00f10aa 0x43ac44885cb0412 0x138427386210252) (w 0x125c7ca835d0932 0x1a2c4334131801e 0x1d1c16686b50d8a 0x3e8472488a5143e)))))))) (q (q (q (q (w 0x4b46dc83950722 0x4bc7ca887b0262 0x138424a84e7092e 0x4be00788a30936) (w 0x13842738b8d1c65 0x4be42a812f001e 0x287c409892f197d 0x4f43978e490756)) (q (w 0x8446dc83910872 0x1384273886b025a 0x3e5443d835d01d6 0x125c4518001110a) (w 0x2a9c50f4131801e 0x22440aac5950b96 0x4c4310812921d6 0x3ac24c84e109ce))) (q (q (w 0x2254000888506ba 0x43aa098c00f1146 0x2244096862102aa 0x444281311d6e) (w 0x139c1ae812f112a 0x3ac451849909c2 0x162c497412d801e 0x4b46c4412f8b2a)) (q (w 0x342c7e0412d801e 0x4442885505aa 0x2ec6dc8d888263 0x2d9c09888af15b2) (w 0x126424d80e11e8e 0x38ca05dc00f08da 0xb2c41341319e8e 0x36e421c8f990e52)))) (q (q (q (w 0x2ec43d8d8906ba 0x11b40708499092e 0x44428fc11f9e 0x139c09840bb801e) (w 0x3c24c849b09c2 0xf9405d82d48263 0x11b407088550262 0x219c36f8ff28177)) (q (w 0x1d0c3a286c50d16 0x1d543ad80fd04c2 0x22447b28cb704aa 0x22c45928ae90262) (w 0x227439487351176 0x15c480685ef0b2a 0x13a42458495114e 0x221424c849b0a42))) (q (q (w 0x38cc05d88a50002 0x38600784e109ce 0x3c24c8497025d 0x860968020825f) (w 0x13a424580eb0052 0x1e34453815d0a42 0x1cd445d8ac1164a 0xbc2f78001110a)) (w 0x12d801e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5704785945),(1,1148556451498172441),(2,4464535452587035107350),(3,97020909241572704186195990),(6,140195786137625),(7,135),(10,14631403653),(11,37782916756040582982565917),(12,68311540670582851644719204),(14,14631403667),(15,14631403683),(16,5977429708948670283872),(18,76472712533407704160846004),(19,9408974484765070073881),(20,29233467442514989572536451664111882163536412180486),(21,10330573032681254363144),(22,6936876264897720782571608570249225),(23,974901),(26,102770058406576824061960197),(27,1031425481952632965),(28,62870636617056572025176197),(31,14228693133),(32,69218862265124727035150470),(36,1441187618577702937),(37,7464758662494753738325969695277103),(41,972894629648547993),(42,1139531116745236628),(43,125354526711832),(44,100617461858437),(45,8449559144797226287238),(46,12618104419557713666070),(47,534854781291855219797137703048),(48,309511306356264159109513060377),(49,1188989885118226436),(51,8117414155484147122321),(54,83572548509828),(56,37782916652445147303510038),(58,563000534916046868),(59,1441187618577834029),(60,1441187619047596071),(61,58160661691857385122657342692778033174),(62,1711436584656003117),(63,56825417187140972093513861),(66,229256563753005),(70,59546385837584914976907367),(73,6916519578589406715916121169666054),(74,75264044945690457300697220),(77,4612231007312975994905),(78,4464535452587035107398),(80,846779546229547167),(81,95668115996806),(83,8449563652246419710116),(85,513166580958621092431371072901723399069712),(86,119697676230340995455664173),(88,37729437877598590521691979848138297912028869738500),(89,16711630906),(90,8782585452324528456806313499222022),(92,6789226072975619637384),(93,76470535493303298679119897),(104,11585104749883287748634),(105,4612122903329330618397),(106,1703885825068828578299368362262532),(107,4464643538975810011172),(109,562193327265861663952377045139369488449555),(110,100066363891861),(111,4464548944141980303385),(112,401137308370832761545598386201),(115,117661972979867),(116,136903762026695),(118,136352327344192),(120,4612235516959917588512),(123,3579060199205322022937),(127,102762089264516543759458309),(133,101166882029605),(136,9150544416351278243960),(150,3286111874182058517951473948991513),(151,5977429707298463227993),(153,8449581680390569140357),(155,1139540462392574016),(156,1148554254622851137),(157,1139547061006016632),(161,10256632915856673923090),(162,10256777031044749778962),(163,16040444007),(169,8707894651365021622436),(171,119989614136321549866778630),(172,963870386419859607),(173,71335072956957909446852756),(176,1441205211434975261),(177,106390084249003342028087325),(178,1387164214527172653),(179,63144820480365259176496424994962907142),(181,8032775075258835173467764929609773),(182,1387138925356883993),(183,1947304460243541378314050268758022),(184,990910129816936596),(185,544987237797503046),(186,6899816456628497383448),(187,1031425481550012549),(188,63144820480365258807557029473636556806),(189,855784544783220838),(190,55617081703874596701413527),(194,2089063),(203,15385147558010628513812),(204,7084401007450525270044),(205,8449433028613490393190),(207,84628386433217749590450201),(212,8080516166485946712196),(214,65893393987040003075834002),(215,995397782834741403),(216,3813553571473073569255707299168401),(219,169878908936224),(220,309521886043736398336889167897),(221,6936813536363775402117),(222,65976469561369),(226,8154023897059201384501),(228,3914933429120342208410335322832949),(229,990911779286196428),(231,100065961246871),(232,1711436584387780667),(233,1148522920622030982),(240,2398355982999265476630),(245,3501383072076922303766703468608220092350824471),(247,309514027251132128707582812185),(248,9334908288042517389469),(253,1387210952025743396),(254,76473007546187850315120684),(256,16644489270),(259,37782916796574630708518941),(262,6288235307460345269194200354848786),(266,544759812911009261866332618886),(268,1711436584387452957),(271,1582186419313723367543556622385158),(273,1947304459941199242945950717706246),(278,869290396399902854),(279,9335083928427649278085),(290,972895730300821651),(291,1031430429889142917),(297,4237560836368202573109454476705966270445568004),(298,169328347652115),(299,1387164214258737197),(300,544983937383309332),(301,1010273924621969205002758537261),(306,66498779238551853317988485),(310,37783433354933995416469530),(313,4538444026070335733792),(318,6085386449600359341903236829511696),(319,4464643543924417740825),(328,1139532214645792832),(331,51510120437478266527277065374001455110),(332,9408663722645611774099),(334,1324114368627269666),(335,8338730058269066559651),(337,11208515686),(339,11745419366),(340,12282290278),(341,96218475946086),(342,58337423106461691351711846),(343,9408663733091710558361),(356,139103590522982),(360,7121267468500743536742),(361,9298154421375527026716),(372,980563363679048020811141709890),(373,13909408013969573388314),(374,6085386431465328322524682710548484),(378,34564086254850300066267488124841107589),(379,139102986444987),(380,1117008714118381652),(381,170161290427447714954627966904913216512006),(382,1139536614974324909),(383,4612231002366516043805),(385,263409090249937834912967881976542579777309193615310854),(389,7121267455305463152742),(390,29319845722921223789608992),(393,37782326460230224411271188),(399,119860458881048),(400,126035128777207018860814356),(403,981896881436475563),(404,102266461061291),(405,8302003224198044074116),(406,76472122102460217629507729),(408,14026932365),(409,6862751811348434706477),(410,10994736881380318601255),(411,869299194305028256),(423,27808540860944495893979165),(424,7121267468501616107654),(429,7084378482304959692964),(434,5977402678003311845401),(437,1630311),(452,15369789542),(459,130857051930726),(466,65289041744179733653012613),(467,72239848432393217249083472),(471,124258102853734),(473,130857051668582),(475,968382783818195111),(478,15235047526),(480,140203772993638),(481,129757741342822),(482,1062975419295572070),(484,140202900578406),(485,75262753561000464883122310),(488,136903694672025),(492,136903694655641),(505,129757741351014),(508,824248902031048806),(509,954846692007223385),(514,247607956756588835575288610820),(518,129757741613158),(546,10201538584),(547,1031440873907322982),(548,1031415585207107686),(549,614073876456572016607731187832),(550,1693419988264427605),(552,14124386227962115924295612256487645190),(557,12618104422856315822087),(558,125907370295398),(563,559605119375428575655932231843),(564,102815948365926),(565,1860078459486134325),(567,8449437539360077660262),(568,208915598368813),(572,16913465468),(578,8449437544858575323238),(581,89070240825411),(584,1031425480878760038),(585,9408681751889541742758),(586,887298196832829572),(587,109412279795844),(588,950348591616016516),(589,1022406185653944452),(591,1031425482019987558),(593,824242854515744870),(595,11953940561512800755716),(598,125907840114821),(600,125907236135014),(601,9334899277543049216028),(602,125358017388676),(605,179227241021511),(606,1753287),(607,1031441426750562406),(609,828762948764041318),(610,8449473545614222213184),(611,16644472884),(612,130857252995174),(613,139653346279526),(616,8449433028613221974118),(617,7084410014100092207265),(618,13288890470),(622,14942340130748496445506),(623,1825580282690812405835944039596036),(624,923326993851793540),(626,869299743993495686),(627,986377388634980484),(628,89070240825351),(631,792728653112868966),(632,125907236061286),(633,3210116305033915269145),(638,139103590260838),(639,125907370434662),(642,855785096552530022),(643,855784546662498406),(649,14631403698),(650,14794640053176776130566),(651,15973245030),(652,16040419431),(654,1648378493627318318),(655,15034097868),(657,102815948365981),(661,12986944727638819995665),(664,1139511872942612643),(665,14027423888),(679,103064505186860938148708381),(684,36573585094534538803470368),(708,118761685704851),(719,9150476873897981190217),(722,117657945710681),(748,102266795630643),(774,2150173130585465956269840052797468),(796,4464526443736230821913),(798,208915598762029),(803,1576312102422495262),(811,208915598762085),(812,106114751643782),(816,828761848245592211),(820,4464643538976615112721),(846,1116992224464355448),(847,990912328840470685),(891,846779546565206189),(902,729669461565677652),(909,12655015938597054988338),(917,9297888682611179692156),(918,9150400301163202388088),(920,124258908037267),(934,15053101678127867445306),(939,51177326554227825285614408649511403526),(950,4612231018859996028987),(953,247607956756579826726766428164),(954,14352044320389790793794),(955,14499438098204019703812),(956,15237560108916392214578),(957,8449410519962276364451),(958,14794586003383372529668),(959,14794766178158820032578),(960,14610172612439680614406),(961,15089733908562725355524),(962,15089787958356128956422),(964,11400650838089163898900),(965,3449173),(966,3547417),(967,15237708729900702588978),(970,3252489),(976,14351918195407746891782),(977,14462598659850004201478),(978,15385134061506068627506),(979,1076457628526428294),(981,1693453527530020952),(983,3481969),(984,12544222867120810532893),(985,136903627808949),(986,3252501),(989,3252503),(996,3219739),(1001,12080586804),(1003,10330573032681254363156),(1004,1947304454500553425822304321011718),(1009,3252517),(1011,3252519),(1019,3416365),(1020,2398342471099462352913),(1021,3481901),(1022,3547437),(1023,3514697),(1025,37783433282890696774795284),(1029,140203705983159),(1030,139102919499930),(1032,207266331328604),(1035,206716306907221),(1036,3416379),(1042,89070240825416),(1051,3219781),(1052,3252549),(1054,3252551),(1055,16644866168),(1058,14499618272979467206722),(1059,14610298737421724516418),(1060,116556353445913),(1062,855787295844049043),(1066,139648849559684),(1069,12885893184),(1071,12618536781614682906631),(1073,3383639),(1075,1026909785281298532),(1077,729668911339962396),(1079,234973840262091569683185329389895085664624758602383364),(1085,963859390498111574),(1088,2535571098588731946571302363709446),(1089,3514721),(1090,954852191243370580),(1093,2535603290470768222057908778074148),(1094,3481957),(1096,810737003167514676),(1098,864780198695960640),(1102,819744202422255670),(1103,1116981777828708472),(1104,37783433399989785114329138),(1105,729666712316706840),(1106,1134996176338190460),(1107,66498779121444518171295876),(1108,136354743648359),(1110,983017480915911197966488092676),(1113,105015240040582),(1114,1396149973036736534),(1118,990909029164671124),(1119,119697676230353639839383581),(1132,14647012061241271173124),(1134,986391134744920196),(1140,16711950549),(1145,2548021),(1146,17114259615),(1148,279253417023684628),(1151,1031448571831173253),(1153,67705823328126532246773849),(1160,544982287713189913),(1175,64683508779089959310008409),(1178,1582191373794443236556237485244420),(1183,837735505751171127),(1193,7121298999746791473305),(1196,119860458913820),(1244,505136966941684891957255708726),(1255,8154384221869138354346),(1258,1139532214243139642),(1264,12483231802),(1271,119860459208768),(1276,121510330343571),(1282,7010587004608242122886),(1286,117659959255191),(1290,1031448573710205060),(1295,136354073247864),(1306,3763460089245669244944),(1311,1441205211435089945),(1315,869298094524858513),(1318,815240603533221972),(1351,175926223028269),(1352,1441187618846335021),(1353,89070240825465),(1354,125356540370998),(1356,12618117933655130808342),(1358,9297978736455878959163),(1359,15384998937023700443156),(1362,3416373),(1363,544983936980631572),(1365,208915598770235),(1366,3449141),(1367,139104060186805),(1369,2150158270771006118228631549427716),(1371,864796144299327633),(1373,3416405),(1376,3547457),(1377,1535763211222384672),(1378,169328482099220),(1379,9335169524311380041848),(1381,169328750534692),(1382,11400574281844173340708),(1383,14647012050793696116740),(1384,1148518522240049296),(1388,3383607),(1389,2629943),(1390,2039989),(1391,124259512311955),(1393,869299194305093808),(1394,136903493353625),(1395,136903493345433),(1396,3416445),(1398,37783433305410892592562201),(1400,12483239994),(1401,169328750534676),(1402,3514709),(1404,463042169349179571497212215443),(1405,37783433354950488090910740),(1406,1121515614495227976),(1409,4464643538976615301152),(1413,16912449657),(1414,3383611),(1415,262472608100405034160608231430),(1416,1711436586065502237),(1417,990910679572750483),(1418,11400502217102437416980),(1420,17114341559),(1424,3210116305033915211784),(1425,118761685950662),(1426,3547445),(1429,124259512524978),(1430,3449143),(1431,1062975421309157580),(1432,846776247694762132),(1434,3449209),(1439,626466878999102131233380147348),(1440,169882935984220),(1442,29319587400945799197491229),(1443,4612172457769041264672),(1444,1148520721666203798),(1445,2089023),(1446,139102516641949),(1449,125908175700131),(1452,138554371711148),(1453,2150158270771006118235229424582662),(1457,125907236061347),(1458,139102986444981),(1460,7859114700806403817619),(1461,101715094208576),(1462,1387155418031472665),(1463,101715094208564),(1464,1026920231916568620),(1465,1139536614571606189),(1466,544986138285875268),(1467,2629941),(1468,139103590260893),(1469,869294245496012936),(1471,846777897163366547),(1473,1711436585125978141),(1475,12544177830023884120084),(1477,990912329042010260),(1478,17114341563),(1479,103366442524835),(1481,2080889),(1482,828762948562706568),(1483,101167352012950),(1484,6789226075724264423568),(1485,37783433413511580186583125),(1487,106115154436246),(1488,1396149973036736550),(1491,1387138925356941332),(1492,16644276252),(1493,563003285439946777),(1494,37782326356633139330547744),(1495,208915598639163),(1496,1711436583582261277),(1498,88521357598816),(1501,16980222149),(1503,2398315447853504561184),(1506,56826413405900393277423750),(1507,9335119980317432512564),(1508,1031425481550176392),(1509,8707705475438841536675),(1510,16711876761),(1512,12544200349672429494291),(1513,106390084249003342833516576),(1514,101166882250888),(1515,1148524020670529670),(1516,12214804534),(1517,206716306915383),(1518,1693419988264427607),(1519,139102986444957),(1521,1022438076189417620),(1525,1139547059462307960),(1526,139102986395805),(1530,15302393920),(1531,869299194305118383),(1533,1441205211434975257),(1535,8412670144302153113621),(1536,139104060350560),(1538,209465086230616),(1540,12885426239),(1543,1148522920890466438),(1544,1387141124380196884),(1546,1031425481885761684),(1549,11585104753182225391642),(1552,208915598639155),(1553,855787295844180131),(1554,783714856385847430),(1558,106115691372688),(1559,169882936098924),(1562,139101174407331),(1563,6789185531782209126533),(1566,1031448573777313925),(1567,125909249728645),(1569,124259244089522),(1570,1139531116543770772),(1573,193137688850243785514731831302),(1574,106115624018065),(1575,972895730301067417),(1579,208915598770275),(1580,1396180759362289671),(1582,4612172442925231693872),(1583,562985691509088301),(1584,7932928714643804045465),(1586,16711868569),(1588,93393098625440303915671572),(1589,3514649),(1591,12483649703),(1593,4645216558143371616924891262107782),(1595,102761941677051505598177305),(1598,136903627571353),(1599,7932955736791659724953),(1601,102762421346442267177951261),(1604,6789217068525211033733),(1605,7969961829224420925593),(1608,968375087236694163),(1612,1031430430157873330),(1615,16711852185),(1616,136903493427353),(1617,869292046472691846),(1618,11437373172956055093273),(1622,828759098459750533),(1623,123314344747336099095494722),(1624,126033911292098154030465044),(1625,16711688375),(1627,169328482099236),(1636,14228070484),(1637,4612235510914080219156),(1641,1387137825643929625),(1642,11437512780696078565398),(1647,29319587310865558299418632),(1648,2398355982999265525792),(1649,26296534932601183614009369),(1651,15053020595190753755202),(1652,869298094323564692),(1656,544988886930464797),(1657,102816485318804),(1658,4612100397977322299417),(1659,27808540860944495759736852),(1660,2039991),(1662,2040001),(1669,206716306989143),(1670,713079154663467799570886598672),(1672,1711436585126076501),(1674,66497856833785376866992273),(1675,66497856896837421186056339),(1677,68311208692245968312369315),(1681,17114292407),(1684,4612231004565740625940),(1686,4612235524110300184664),(1687,9150314730021503279224),(1688,7969817686545936883848),(1690,12483076154),(1692,103367511405016791560798230),(1694,7674638256168789745804),(1695,12544339963460102824004),(1696,15385147558010628513860),(1697,13909408032113864384580),(1698,208915598639149),(1700,4612231018860734283864),(1701,12544673261168878067794),(1702,6789226074625692434568),(1704,15302344762),(1705,118761685459091),(1707,207269015248949),(1709,11400619292548458135574),(1712,7822230220408129495172),(1713,250093207633782273364854218781),(1715,136352395354232),(1721,1387155418434150425),(1722,14610312254268725903426),(1723,129757741613229),(1724,11543715884),(1725,6936804533563640979589),(1726,1860053724232704050),(1729,1441187618846138393),(1730,1531272257522393108),(1731,1585320401054588960),(1732,801729803912790148),(1733,1261056276323049479),(1737,1441205211435089949),(1738,175926222757905),(1740,5030493192607359946244923663122552),(1741,819754096349077556),(1742,2080871),(1744,138553096503420),(1745,9408708773487305965718),(1746,11437512782895235981337),(1749,1062975419295498403),(1750,119686534126683053747281926),(1754,1396215947962236935),(1755,1531274456747122755),(1756,99517815881782),(1762,9187325324953306431512),(1764,96725650673923516201844767),(1766,1387141124380139545),(1767,12986944727638819987479),(1768,562999987106652228),(1769,309521886043776930733535469588),(1770,124259512262803),(1773,12544457054851189850180),(1774,106390084249001692760350745),(1776,1116992225403764856),(1782,7969961814379738636420),(1783,65289927187904619238072468),(1785,169882935853115),(1786,4612235516959112183844),(1787,846777897163325587),(1788,7121294495048188510236),(1790,41209232222365490847230883399251533877),(1791,262469585527588075253608267780),(1805,7140274767832844158814675718635550),(1806,1441205211435089951),(1807,1441205211435032607),(1808,14056968488198980911154),(1809,1135009372893569078),(1811,1031430430157873300),(1812,8782533445845597685855752194072582),(1814,990910679572963476),(1816,123315045777652445849600045),(1818,990912328639078547),(1819,16643981415),(1820,2039961),(1821,1139536064815923381),(1822,1387155418031431685),(1823,1062975420973555876),(1826,1139536612759609522),(1829,8032626513990533241755717719015430),(1830,1693419988264427545),(1831,3136225745947647483926),(1834,16711868629),(1835,4612231007312170688537),(1836,940937193163728710173769506836),(1840,12986944727638619004960),(1841,16980222140),(1842,139103523274924),(1843,29319587364910404303454237),(1844,981896881436541108),(1845,983017481616946023962465419270),(1846,990910679707459780),(1848,103367511432038939215175750),(1854,1139536614034538659),(1855,120960977117331),(1856,10256632915856673923093),(1858,41210530464962942217978345482055991416),(1860,25502392427),(1861,63140865323836744350787136037151031302),(1862,16711606425),(1863,9335169524312118607992),(1865,954846687443263509),(1867,828753601908375684),(1869,2150175607069896720337866078683142),(1870,435579043897361967706576557386363226685446),(1872,846786653651262990050518360095),(1873,208915598680155),(1877,9335034389382376636596),(1879,1139532216055365696),(1881,7969822190145161576581),(1885,125358956970084),(1886,1765463836863447070),(1888,982944340424173133789904551940),(1891,6789217065776431997081),(1893,7084364974254520827968),(1894,6936818042713188614298),(1896,1026926279700283441),(1903,1657456061760274480),(1910,125908376854661),(1911,828759100070363269),(1912,101166680776837),(1914,4464643538976615276576),(1915,1148519072331612335),(1916,4612172460518357049369),(1922,7859263336088861835398),(1923,534854479576774011424604758040),(1926,11363649242107862163476),(1928,309521886043736399437541646361),(1929,2474746155116704740840080767598614),(1930,828762948696850591),(1931,175926222970927),(1932,66498963701488990584733843),(1935,1135037411917013169),(1937,118761685827763),(1938,139104060399829),(1940,102816686727343),(1941,12913148740845991256094),(1942,534855083523274098506038673542),(1944,1116993324915392632),(1945,1657385143259897873),(1947,2398342472200383283220),(1948,99517748945029),(1949,175938973737005),(1950,139103590375597),(1952,7010605019008093888666),(1955,124258908332213),(1956,237708969987889299084955287558),(1957,1711436585126076493),(1960,126035128867282862048190484),(1962,102763306790159455309299732),(1963,8449599694786998206597),(1964,9334881263696174563356),(1965,113945870671136570301128724),(1966,10201374744),(1967,1139536614571483293),(1968,15302434957),(1971,15302066200),(1973,136903761911961),(1974,136901815607459),(1975,17047519335),(1977,11437373172956055117849),(1978,1135043460841013357),(1980,9150269673679700271125),(1981,7971828801270361396126752725704710),(1987,26296534919090384597655577),(1991,968389381894627481),(1992,123616244075262640916799494),(1993,1031427131153162388),(1996,11806353092076055748637),(1997,6789226075724599992467),(1999,1387155418165714973),(2003,208915598516253),(2004,76472638606797828695203973),(2006,208915598581837),(2007,208915598680141),(2011,123615100264523036400721926),(2012,7121298999746791448729),(2013,175928370536465),(2015,139102516519069),(2016,139103053717600),(2017,139104060137653),(2018,1441187618846335024),(2019,139102986395829),(2020,102762421292397422382063641),(2023,139103053717532),(2024,121510330073116),(2026,9150580424255361155100),(2027,1117018612743422072),(2034,1012654901366972714194714017796),(2036,1139547059999383672),(2037,990910679573217413),(2038,2398355982999265452057),(2039,25692072022793869227982877),(2046,414379549934395411),(2049,124258908332195),(2051,124258908332179),(2054,124258908332215),(2055,1867897),(2058,1914090322020401200),(2061,14631403592),(2062,1116996069734383640),(2064,1139547059998621724),(2065,117659958960200),(2067,1139532215987970132),(2070,1441205211434950681),(2071,74960190033167836387508344),(2073,1031441426414936228),(2074,106389051208817214545461265),(2076,15827743316089871466576),(2077,995403827665100885),(2078,139103590588621),(2079,90551810770939383988772501663127280812403616542507014),(2080,208922041360443),(2081,125908712857797),(2084,309511609325692407407106564116),(2086,2080996),(2087,4612140932570844381229),(2089,1139532212296941592),(2092,124259243802771),(2093,1139536613564973213),(2097,16643981413),(2098,139103590449325),(2099,1603406818917769252),(2101,53171067177950769392573696896862978054),(2102,15033376864),(2110,1031427131354554541),(2111,9150400301162933714972),(2112,102762089264516541343498245),(2113,102262634897459),(2114,118477608307068424572575750),(2115,12544330956260780974100),(2116,6899902028320287932460),(2119,208915598630997),(2121,626472620068435594633603653752),(2123,9150400307211321622648),(2124,7969822190145161560209),(2136,1324114368627302439),(2140,9335119974267702583350),(2141,1387155418165714969),(2142,1693419988264329241),(2145,36573252963067569612496921),(2147,169330495365139),(2149,1139536614504374429),(2156,15301812327),(2157,7859128216003466666008),(2158,7859042644861767557144),(2160,887299847174111366),(2163,90673532134729138473115660),(2165,66498890031626627358892166),(2168,9150544426797242687608),(2169,8117553796211532824727),(2178,539803519245128170964003504172),(2179,139102516641888),(2180,9150409311110766297208),(2183,13134568224770857787428),(2184,3726535070953660391469)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478455 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4c6481832b125d 0x4442815d025a 0x1d3c0018854825b 0x4c2096c12d02ab) (w 0x554000888502ba 0x2ba45d780e08263 0x1cd469488b101d6 0x4c40968155005e)) (q (w 0x4be0ae812e825b 0x1cd43948db90a25 0x229c82080e08263 0x3860078001110a) (w 0x2934435809b0041 0x5744588ae901c2 0x4c409688910002 0x224427084e7025e))) (q (q (w 0x860aa800f025a 0x287a04dc73306c9 0x84452809b0176 0x8600784e109ce) (w 0x21ac7e8870d114d 0x252a04dc00f0aa2 0x38c205dc9ad2112 0x1d4c5d782eb0bbe)) (q (w 0x3864588ae90e8e 0x4b6302881117b9 0x4be2fe85ad1a91 0x1392051c00f0145) (w 0x3c5e24131801e 0x82600787a682ab 0x2f5a165c00f1409 0x3c60742cd801e)))) (q (q (q (w 0x74e00781d285ab 0x1382195c00f1165 0x3c24c4365801e 0xe4600784e686d3) (w 0x12521c9c00f0935 0x3c6514395801e 0x125600788dc8847 0x36220d4c00f0351)) (q (w 0x3c1564499801e 0xf2e00783ca855b 0x19621a8c00f06a1 0x3c0cd449b801e) (w 0xc2e007830a8337 0x8b2270c00f1e59 0x3c168422d801e 0x139600788a685a3))) (q (q (w 0x31ca273c00f1e09 0x3c875451b801e 0x10600780408a43 0x43820e4c00f0391) (w 0x3c6124525801e 0x85600782148a5b 0x6b2007c00f00b5 0x16e00d82dd0a46)) (q (w 0xa7a0d6c3591a79 0x441a14fc37b05be 0x33f44fa42df882e 0x14f60a3880a8a77) (w 0x2b4429680970361 0x6c61e682991dee 0x30dc29fc14d0145 0x156e1e685048a83))))) (q (q (q (q (w 0xffa2b2d06d14e9 0xddc39141318262 0x30b41654567877a 0x12fc2a384848ad7) (w 0x170c6f745798552 0x16061c487228afb 0x29e22c1c2e71cc9 0x24ea2c2c733001a)) (q (w 0x132a2c2c5851c72 0x161e1f087411ed6 0xbea2c5c1052091 0xdd424942fb805e) (w 0x9dc1e9839c8b1f 0xde47cd459986e2 0xe1407981568b47 0x1ac56845a7870e))) (q (q (w 0x3c40f1816e8bbb 0x3c63a38c5d04da 0xf340f1c1491691 0x15962c2856484db) (w 0x19e033815503b1 0x5561a9841b15c5 0x41b453a85650a75 0xa940be8b9e8a77)) (q (w 0xd34051417d845a 0x1b141f9456586aa 0x17860d28f408b0b 0xaa074c0e90e6d) (w 0x3a2c07e879500c6 0x9fc01482e90606 0x362c4588ae91606 0x22e44418d870f1a)))) (q (q (q (w 0x3eec2f986010436 0x16ec39a88bb1582 0x1d14055402b805e 0xe14018827080c7) (w 0x3452942e9958a 0x24cc39983dd13da 0x42ea181c73907c2 0x23a429d45e3964a)) (q (w 0xc0c35d8a4a8bcb 0x17c614283f28607 0x14ea2fac50f1c7d 0x172c29d423b8476) (w 0x17162e2853a8b97 0x14ea2e8c5d10a75 0x189c29d45cd8b9a 0x8e611c853a8bf7))) (q (q (w 0x14ea11ac2350a75 0x188c29d46038c42 0x183e312853a8c0f 0x14ea30ec61d0a75) (w 0x171c29d452f8a5e 0x16fe2df853a8b8f 0x14ea120c2410a75 0x184c29d46118c22)) (q (w 0x185630a853a8c27 0x14ea114c2290a75 0x8fc29d42438486 0x187e331853a847f) (w 0x14ea310c65b0a75 0x197c29d46238cba 0x147e324851e8a77 0x175a2eac6490ba9)))))) (q (q (q (q (q (w 0x192431845d78c92 0x189e32486368c4b 0x6b22e9c6490ba5 0xf6c0be41ad847a) (w 0x72623681c882fb 0x28a2025c3190095 0x174439d423d8606 0x18b62e2873a8607)) (q (w 0x1882318c33b028d 0x1982066c623019a 0xa245b846338512 0x17ae2f587228c6b) (w 0x12f231bc2a90991 0x18ee27f82a91922 0x312a320cf7914bd 0x8f449a4643847a))) (q (q (w 0x192611e88be8c8b 0x1e0232cc23d1101 0x8f4423465b847a 0x197e11e87a08cbb) (w 0x1452331c23d0f45 0x8f43c24515847a 0x19ae11e8ce68ccf 0x1dfa337c23d1089)) (q (w 0x8f43ba4679847a 0x137611e84dc8cff 0x2d6a306c23d0c19 0x8f41114681847a) (w 0x1a1e11e8dfe8447 0x3a720f5c23d03d5 0x8f4745468f847a 0x1a4e11e8cae8d23)))) (q (q (q (w 0x392a34ac23d10dd 0x8f43ec4697847a 0x87e11e821e8d33 0x40fa34dc23d1f21) (w 0x8f43ab46a1847a 0x1a9611e906a8d47 0x4212353c23d1b59 0x8f471446bd847a)) (q (w 0x1b0e11e8ab28d83 0x59a365c23d1c61 0x8f40bc4167847a 0x1b3611e8d7482f3) (w 0x5ba056c23d0159 0x8f4049416f847a 0x5ae11e816a8127 0xa2129c23d04a5))) (q (q (w 0x8f40704029847a 0xa5e11e829681c3 0x96a05ac23d0169 0x8f417d425b847a) (w 0x3c611e80f085f7 0x157c24e86b10819 0x202457a89eb0b66 0x4043ae85ef2176)) (q (w 0x26bc495813713e2 0x24aa09bc3cf07c2 0x1ccc080823d96d6 0x110c05782228dbb) (w 0x31a465284f31642 0xe1c4008ad91b4a 0xdfa057c02f06c2 0xe2422487231cfa))))) (q (q (q (q (w 0x164c2f6836b0346 0x23e45d08135052a 0x2bc4f985491812 0xf3c1f089af1256) (w 0xd841c3880115b2 0x253c1488bed0166 0x4dc37189ef11d6 0x2ce4c886dd0aa2)) (q (w 0x337c57a84cd0abd 0x42ec10985ff1012 0x1cdc4d785c506be 0x27ac36e85b3079e) (w 0x88e3998b6a8427 0x84e11182131255 0x20045c388630059 0x42ec0498b21027a))) (q (q (w 0xbc47583cf135e 0x27cc36e89eb0b3a 0x8f44c880b30426 0x38d444a402d8e66) (w 0x13541c48c3f1656 0x1cdc2e084bd0a8a 0x27c475789eb0d62 0x4dc37189ef005a)) (q (w 0x17441ec402d9322 0x19603280468127 0x17e0b88b1300bd 0x1972059cf591319) (w 0x69403341379072 0x84e2e284bc80cf 0x22344648c570cf9 0x88e65b8807155a)))) (q (q (q (w 0x285211ec74715f5 0xa461c4828911fe 0x1d821bfc2d50ed5 0x138c37543d98c26) (w 0x13ce0a38766899b 0xaa233eccc914bd 0x10f470e46dd8d5e 0x1bb60e9876a8dd7)) (q (w 0x63e0c781910d85 0x120424180a10935 0x1d72050c3d306de 0x1b2c7a541918c0e) (w 0x332456e8a5e8903 0x1bd62ca86228de7 0x134211cc2390145 0x2b3a0cdc19b0292))) (q (q (w 0xc5412686a70062 0x11d45658af304aa 0x2b0459283e908e6 0xd8445788bb161a) (w 0xddc1bc8854862b 0x1be621f847289a3 0x18ca37dd0c71cd5 0x13442b5463387aa)) (q (w 0x2b64357829689a3 0x156621c8558852f 0x338a2b5cc051555 0x15ca37ec43906ce) (w 0x460088117096a 0xcbc2b2844906b5 0x15e424f8f150a8e 0xd6e15484bf0c6e))))))) (q (q (q (q (q (q (w 0x416225ac02f19a9 0x16ac6b1457986e6 0x194405b864e8c6f 0x1bfe1518390816f) (w 0xf60ec803d03b5 0x662380cdf91395 0x40e20ccc701080e 0x2745ba88b90982)) (q (w 0x4372260c5a10e6a 0x5d6494892102ea 0x1c062e68fc11625 0x1184231823115f1) (w 0x1054086884d05aa 0xd1419f865a8e07 0x98c56786970e0b 0x2b2385cacb0dd6))) (q (q (w 0x2c94056cae90df6 0xda237dc8bb1162 0x2ed4051470f8a8e 0x12bc0ad4717847e) (w 0x16fc591415b8516 0x1c9e3eb86428e4b 0x29fc4ee84711305 0x1ac26182ac8e7b)) (q (w 0xab616883cd0616 0x30b41e6817d090d 0xadc1a842d180d6 0xd6426842b785a2) (w 0x10c3448f6e85a3 0x60438f82ad05a2 0x8ac15b83cd029a 0x126c229876b0936)))) (q (q (q (w 0xb460888a5e8087 0xae40be83b5090d 0x10e1e682b70086 0x31320adc15b09c9) (w 0x2a2c0218ad108aa 0x10e67c82ad0d5e 0x28da0bec6af0559 0x368c54542b795fa)) (q (w 0xc2e3568a7c8573 0xf341bc81490571 0x29f435482ac8573 0x33e402182b91fae) (w 0x3bba0bec17d0087 0x23d405142ad80d2 0xd361a68d4c8573 0x1dea02cc11f00b1))) (q (q (w 0x1abc53543298652 0xd4671c84bd09fe 0x29aa229c3cd0a81 0xd445338e8d0d6a) (w 0x130e2e883d086a3 0x164a268c6dd18c1 0xaa42a5815106d6 0x15061a883cd1922)) (q (w 0x5ec390836b1915 0x164e0a883cd18fe 0x1cec356c6af13f5 0x22542c983a50552) (w 0xf340a88b970a82 0x1ab22c9c17d06a2 0xd442c9817d0b92 0x5f42a088950946))))) (q (q (q (q (w 0xd441e68151172e 0x31fc1b583b68a83 0x5440bd83cd077e 0xed45cc417b86a2) (w 0xf3475983a5047e 0xd442e3817b02a2 0x1ac11f8186876f 0xaa41b58c4e8b27)) (q (w 0xedc356cded18c2 0xede1a883cd0b8e 0x5441e68eb30d59 0xe946f646ad86a2) (w 0xd440a883cd076a 0xcac65643a582f6 0x1ab46f7817f02f6 0x5ee1a883cd074a))) (q (q (w 0x5445cb8d53092d 0x5fe0bd8351079a 0x5fc645824506d1 0xd440a88b9702f6) (w 0xf34268417b879a 0x269a0bfc3510e42 0x5fc17c8a371bfa 0x12641528f39186e)) (q (w 0x1c8429a854b18c2 0x15041e68151172e 0x5ec2e48595076e 0x3e3c1a8417b86a2) (w 0x128c24b417b82f6 0x5ec1b582a91922 0xf341a88151172e 0x5ee35a89a282a3)))) (q (q (q (w 0x5fe1f3871307d9 0x916257828b008d 0x12f44cb86b309fd 0x269c0bd81510aee) (w 0x19bc75e417b9d1a 0x187430880148517 0x219c355889e854b 0x25c05c83d11de2)) (q (w 0xbe61e685930292 0xd5417c82a90581 0xf341aa8bc9079a 0xbe62e88e368583) (w 0xbe415485a30895 0x403a17cc5d1079a 0xbe40cdc6af0336 0xf2429f42c18582))) (q (q (w 0x2b440e9871f077e 0x2e520e9c2a9079a 0x227a17cc0a30aca 0x2e41a682830986) (w 0xf340a4814d0146 0xcae3768a8a8173 0x66c05c81870ba2 0xbe205cc3cd0582)) (q (w 0xf3405c823f176a 0x1ac35781d28173 0x66e371801c830f 0xddc150844b15a1) (w 0x4842e942c18036 0x53469880b90302 0xd340a885770146 0x3bc41e680690506)))))) (q (q (q (q (q (w 0xb020a6c89f079a 0x2a2c1e683770bba 0x2c940858c108583 0x5ec05c87b110c2) (w 0x2594075810f05a2 0x1ac1aa8d990302 0x5241368ad113c2 0x5441e6814d06f2)) (q (w 0xc2a085c2c11516 0x1ac1aa8a371792 0xde42d18ad10552 0xab2087ca8b079a) (w 0x1aa40e9414d879a 0x536545814d06aa 0x44412280810571 0xa0c1a682c11516))) (q (q (w 0x1ec20e9c069079a 0x167c0e98a5f0a9e 0x29f402c817b0172 0x15dc51b84bd029a) (w 0x14b44b2820502a2 0xf340348283069a 0x43c160889f0216 0x2642798a8a80b3)) (q (w 0x21fc55d87b08133 0x1a404c83f88173 0x32c16140998656 0x227c16881490302) (w 0x2b4403583cd0542 0x119a065ca8b1e62 0x32c15f410b877a 0x3cc4568806b079a)))) (q (q (q (w 0x442424940cb9516 0x3cc454583cd03c6 0xf34330889e821f 0xa8419482ae829b) (w 0x29f40878f311516 0x16542c941d38d52 0x1d1c3048ccb1006 0x184c74742458a6e)) (q (w 0x1ec2136c7610ebe 0x2a2413682171586 0x25942178105048a 0x5ec1dd8d99086e) (w 0x74c44f814d0292 0xf340a886a914fa 0x3cc4568806b068e 0x43c4f080cb1516))) (q (q (w 0x32e4c3804313f6 0xaa42d1810b113d 0x3cc477b810f0196 0x16454583cd0132) (w 0x32e7eb883e8133 0x6bc59f410b8132 0xb44544854716d2 0x2ba43d8821914be)) (q (w 0x85c23b88291576 0x43e4b2801b068e 0x3ac122826d1511 0x164c2e6818114be) (w 0x5ec217810f047e 0x25943548a7d0512 0xeec6cc82a9086e 0x42c00d81490b46))))) (q (q (q (q (w 0x544568809700d6 0x278404c8a8b079a 0x1644c3804313f6 0x10c1bc80ca8087) (w 0x22a415440438132 0xdd40f184931fae 0x2a2c1e680990086 0x1660068a8a8087)) (q (w 0x27ea04cc5eb0bd9 0x10c4a08d6700b2 0x184c3038a1e80b3 0x43e006898a8217) (w 0x5264918e39130d 0x1cda0a6c3390771 0x85c73041af8ba2 0x78e2e2873683a7))) (q (q (w 0xd9211fc5e310c1 0x522122c115024e 0x33f44b8410f821e 0x13c2087c987021e) (w 0x35e40874149893a 0x12f429e84fe821f 0x9e4806829f0a86 0x18d41f9426d8cda)) (q (w 0x1d0c3a2865c853f 0x4de09b84a6855b 0xae67d68e8904a5 0x163215fc00f073d) (w 0x19b480142c1a1e6 0xbe63028d2c85a3 0x209a185c7e70cb5 0x11043514297852e)))) (q (q (q (w 0x2b043608d951e2e 0x8742954329964a 0xce622083aa8657 0x1ddc7bd9081174d) (w 0x16fc2b7435197a2 0x17cc69643698a86 0x1ca472643798e8a 0xed62df858c874b)) (q (w 0x1644e243b78a86 0x16e42db89408773 0xefe01687388777 0x10ac07686b713ee) (w 0x7b426f40ed884a 0xb3c3a480d107d2 0x2d32068c36109b6 0x409c5ef40ed81da))) (q (q (w 0x8e2076c0ed13e2 0x9a41c241ed8452 0x5ac3a988ad0e26 0x2ce05989c682d7) (w 0x8a6107821d0cc5 0x2ce05983d51319 0x354211cc413220d 0x3f3c3b043e79b9a)) (q (w 0x122422c849a87db 0x172c39d43f98906 0x8b422b8bf68897 0x1a221fcc3db07f2) (w 0x165c2ab4467872a 0x126610b8b468927 0x1262251c46107f9 0x102408744998c0a)))))))) (q (q (q (q (q (q (q (w 0x1ccc00689908813 0x136e1c4839689a3 0x1ce2268ccfd09a1 0x1344492873316de) (w 0xaa423744d19356 0x16f44cb446f8c76 0x131a279c4d1134e 0x18fc75044c789a2)) (q (w 0x127e24f85048a57 0x14f66d085fb12b1 0xb4e29e860705a5 0x14f61b283910c49) (w 0x28e2142c285021d 0x295a2a0ca2d0bfa 0x1a3a2a7c9390002 0x96e12d87450902))) (q (q (w 0x96a1c9c3bd0725 0x449e425b8c7a 0x164e6f98aca8903 0x167e36c8b41196d) (w 0x7c00a801d092d 0x1776865810e8b73 0x346a2f1c6d91be9 0x132a1c9c89f0726)) (q (w 0xcc09b40e981d2 0x35040cb874309ee 0x2ba48478d2d0eb6 0x40b40b089208067) (w 0xc6c0bf4137868e 0x110c56c8b0d1742 0x24ac64f89f082c3 0x4194792904282ff)))) (q (q (q (w 0x11ac22e44438dca 0x43c54786b1104e 0x39544988443097a 0x10e439c83e1126e) (w 0xa5422e417f82fe 0x2d2c23081471742 0x399c109876b0ece 0x1cdc7cf880115b2)) (q (w 0x134467c892706be 0x414c5f6421395ba 0x24ac1a382128887 0x3cf4087893705ee) (w 0x17a41688ecc8427 0xdbc731831f0bce 0x24c2235cf3d0826 0x14dc49c81e303a6))) (q (q (w 0x21fc67c8927069e 0x17bc39b8595153e 0x84c23584d1020a 0x2e344954213926e) (w 0x1a32109c9210426 0x1c441478f931a96 0x2ec458884d113c2 0x308455d87331cce)) (q (w 0x43c302875b0d8a 0x11ec4148ae90432 0x1654783434f842e 0x17c41b5893102c6) (w 0x1d6c10c86c5021e 0x20bc49b8ae91106 0x85c23d834f1052 0x1ac42f841638c0a))))) (q (q (q (q (w 0x1cdc2ca82070d8a 0x58c1a3810f0a52 0x5e20b1c9311256 0x150c25e42079192) (w 0x11ae7448680869f 0x43a265cb73021d 0xa3c08745318a62 0x184c303831e851f)) (q (w 0x63e3a4818e8bd7 0xa2a303c5eb0ec1 0x17ac3ae41f383e6 0x181c109842e8bd7) (w 0xe041738cfd128a 0x15e2a881b300ae 0xebc29983b1156d 0x7b439c83890a76))) (q (q (w 0x1dac3b3833b028e 0x1d7435b893d0dc6 0x15c49085fb17da 0x33f44a28577097a) (w 0x15c0f1893880af 0x15c56e892480af 0x179449b40579262 0x1b942f5405780ae)) (q (w 0x15e7b38057021e 0x51e02b84451281 0x1bac34b83430cb5 0x33e44a042139f76) (w 0x10a4087433b888a 0x10a638d857a8763 0x2672217ce1b0ca5 0xcec493457b8de6)))) (q (q (q (w 0x17ee1ca85708bd7 0x26d2183c307021d 0xc945d046078b6e 0xb6c08743238646) (w 0x27c11584e085b7 0x10847dc409f87b6 0x7260e4810e8457 0x18d635281f50515)) (q (w 0x38413182691fc9 0x16ec39a80df04b2 0x3edc365816a84b3 0x98c0778b2515d2) (w 0xde455388bb1162 0xbc2dd83a501be 0xbc12c40df86be 0x14cc29d416b86c2))) (q (q (w 0x18ee2e3862284b3 0x43a17cc74705f1 0xb9c218463d9796 0x106e20d810e8863) (w 0x43a213c427021d 0x10840874415882a 0xd5e1ab810e8843 0x43a140c281021d)) (q (w 0xa34087435586aa 0x9ee13d810e851b 0x43a13ac275021d 0x103c08742838506) (w 0x105e20b810e881f 0x10d2329c6e5021d 0xb9c219443585ce 0xc46188810e8867)))))) (q (q (q (q (q (w 0x43a184c309021d 0x1b9c087468d8dd2 0x226044810e8d2f 0xb8a187c30f021d) (w 0xb9c17042e385ce 0xd4e1a9810e85c3 0x43a216c42d021d 0x21c08742dd85ba)) (q (w 0xc06180810e810f 0x1bba182c305021d 0xb9c04546a385ce 0xb6616c810e8117) (w 0x43a040c081021d 0x2dec08740838106 0x1aae37b810e8d4b 0x43a356cd15021d))) (q (q (w 0x108c08746b3939e 0x1b2e4a9810e8847 0x3b421e5c3cb021d 0xbd408746dd85ce) (w 0x1b96611810e85eb 0x43a256c4ad021d 0x3efc08745238a46 0x1ba65bc810e8dcf)) (q (w 0x43a376d033021d 0x424c087422f845e 0x1bce7d4810e8ddf 0x43a37bcec7021d) (w 0x13f4087471ba0fa 0x1cee84b810e89fb 0x43a3a0ce85021d 0x146c08747519e7a)))) (q (q (q (w 0x106020810e8a37 0x43a3abcac7021d 0x2cc408741bb8376 0x9e17380268ebf) (w 0x43a10ac215021d 0xb9c5ac47639aee 0xbf617e810e8eeb 0x43a3bdcf5f021d)) (q (w 0xcdc087426584ca 0x11a6234810e866f 0x43a277c4ef021d 0x12c408743c5878a) (w 0x17c62f8810e8963 0x43a0aac155021d 0x178408745658aca 0x16e02d810e8bc3))) (q (q (w 0x43a3bfcd7b021d 0x6c408742df85be 0x1e0678c810e8363 0x43a381c703021d) (w 0x33cc0874785a172 0xb9e173873c8f0f 0x43a1a6c34d021d 0x8ac08743938726)) (q (w 0x19e0338780821f 0x27da115c3b1220d 0x3dc53644818902 0x48c86d40f79286) (w 0x1e4659590428e7b 0x3aea3c9c0211145 0x1e564b086190c56 0x30631e80c1061d))))) (q (q (q (q (w 0xc3e00e80150f25 0x28e231ec6170029 0x1adc4da47978d6e 0x250c0b189208f33) (w 0x12062408a5a8f37 0x26bc4dd8001124d 0x7e00f830e8f3f 0x1cdc2e880571285)) (q (w 0x17d430a831e80af 0x24c40008a2c861f 0x250c0008a608f43 0x1d1c2fe88a08f47) (w 0x96a3d3c361005e 0x50419c425b8d36 0x2be08080ae8283 0x2c94446910f1e19))) (q (q (w 0x9ac36f886110ba 0x1c545668f0c8673 0x9ac19c8fc90e32 0xce636f84a10202) (w 0x157a38ac61305a5 0x8fe0808609047e 0x39c42bf8dcf1469 0x345c3a0457f9d36)) (q (w 0x24823a0c5231a5e 0x253c4b4800d1c72 0x136a3d4c73319fa 0x136e35887af1dbe) (w 0x1cd23d4c7a91751 0x1d3c38a47ad8df6 0x6543a583e88e2b 0xa7404881610636)))) (q (q (q (w 0xd8401784390752 0x622048cb0d15b2 0xca3d8c11f00d2 0x8486d47b78d76) (w 0x8609181170256 0x42613880090211 0x21f2095c37116a5 0x1b1418447bd8cce)) (q (w 0x161613085848613 0x98c30681930f05 0x2ebc07082eb04d2 0x2ba445d8b251596) (w 0x16fc2c440e19162 0x8ee11d87a88327 0xbae1b087470bc5 0xe1a2c4c0f90f51))) (q (q (w 0x1c6638c8711185e 0x6240c1806b0a7d 0x180c3d4453f8e2e 0x1f062cd87ac8f7f) (w 0x28523e1ccf900b1 0xd6c24885a30892 0xf340be83890552 0x13fc1a784be86b7)) (q (w 0x3c5c1148e60869f 0x19bc56080331106 0xde445d88b11172 0x16b43d586d70d92) (w 0xce1d185fd025e 0x112601786d1025d 0x1a82248ce1f0cb5 0xd7c1c28e1f1e2e))))))) (q (q (q (q (q (q (w 0x1cd445d8b251582 0x148c3d444bf805e 0x168e37387a889ff 0x27fc5c98cfd1515) (w 0x10843d447ab8002 0x10fc41582068f8b 0x5b47f68aad0882 0x5e42208166840f)) (q (w 0x20ac4648f171f4e 0x5b60b687a882cf 0x1ac435b80e91501 0x3a65c98a8b1476) (w 0x2a2c3d585871289 0x41340748a631726 0x4743d440e99b3a 0x5e611a87a8823b))) (q (q (w 0x3e1a2c3c6091a89 0x4ac1ca47ab868e 0x19e4fc80668f8f 0x366a094c1290f51) (w 0x8c41bf47cf805e 0xdfc07447d181d2 0x1594141830686ff 0x1da63b480e88fab)) (q (w 0x1dac074432f865e 0xfc41fa807e8faf 0x1f44074876b05aa 0x1734290407f8232) (w 0x16b417d43f18c06 0x123c04e8a0e87eb 0x185430780148a43 0x225486384be8fa3)))) (q (q (q (w 0x22ec59280e907f2 0x10642d6802f0e6a 0x13a424583f5114a 0xdbc4488375113a) (w 0xdec03f837d06ba 0xbf435a88668fb3 0x112401947e1872a 0x113c0874033805e)) (q (w 0x1f844528033112a 0x22441ba889d0e3e 0x1fc274848b06de 0x3a43ec837d06f6) (w 0x1a2c35c88668067 0xe143ad82610d8a 0x2ba445d8b25072a 0x165401787351162))) (q (q (w 0x26c2b888250bde 0xcc442870d09ca 0x1c841ae871f0366 0xdec03f8891072a) (w 0x227a019c36f06fa 0xdec03f80331c72 0xb4c5f6403386fa 0x26e1c881b3114a)) (q (w 0x21ea087c033035d 0x125c2ca859b1e46 0x94c133801885a7 0x32dc7d68e8904c2) (w 0x22c40838b2515d2 0x1c7c39a8aa71176 0x13a4245839506ba 0x22441ba889d005e))))) (q (q (q (q (w 0x43c44f82d306de 0xcc39083f1110a 0x26c1bd807f06fa 0xcc03f837d06f6) (w 0xce26889a68033 0x1e8203fcaa50159 0x23c799851d0d62 0x17f43ee88970442)) (q (w 0x423c5c1867909ba 0x1544744875b1f5a 0x11ec0f388990db2 0x24b403f882908e6) (w 0x249a04dc34711a6 0x317c357864119f2 0x1afc16b851d15e6 0x2a417982f104c6))) (q (q (w 0x1b642a8808f1e66 0x1fc414847b1132 0x224c3f687fd068e 0x24b446990c7115a) (w 0x26c4678b251c7a 0xbc427c804a815b 0x3a4c18e87190aba 0x2b4110865b0c12)) (q (w 0x79c44c86d90aa2 0x1fc414847308f6 0x23243c587fd068e 0x431c45688530fb6) (w 0x2c9471e892d11a6 0x1c1a025c09b119e 0xc74192827d0a4e 0x12647dd80ad8cb6)))) (q (q (q (w 0x431c456879d0096 0x233c59287fd1c7a 0x11cc23d81e70136 0x234c03f88291132) (w 0x250c36c8347125a 0x26e3d089ea8097 0x43e7e085cd0395 0x13820b6c42502d9)) (q (w 0x5620e5c7170b8e 0x3760fc80dd06d2 0x227a0acc2a304bd 0x8d438187410fa2) (w 0xca43d484150a46 0x1d020f3c915143a 0x169a0fcc415046a 0x1ea40b38649155a))) (q (q (w 0x233c3ad85ef03f2 0xd7c48a8a1d03ce 0x4e43a786711eea 0x233a09cc9fb01d2) (w 0x10e455580f10d82 0x2a417941e786be 0x1d0c27a87fb0d02 0x110421f8bbf0e8a)) (q (w 0x413c2f18223100e 0x9ac65b9111068e 0xc0f389e10272 0x19c44fd80e91eea) (w 0xd7c3a78915143a 0x4e63d189fc8007 0x3ac07c87bf06d1 0x140431041f9870e)))))) (q (q (q (q (q (w 0x16ec2ca861d0ada 0x5742d288490a86 0x8d65a580e88443 0x16547f581931049) (w 0x169442485430b76 0xdac2b3419382ba 0x150c2dd81930e4a 0x64e0ae85a51092)) (q (w 0xed40e785ed2035 0x169442485430b76 0x64e0ae81930442 0x8840c986112035) (w 0x3a20c9c5bb1092 0x1b8c08741cf8782 0x31bc18342219802 0x1ea213ec6a506a6))) (q (q (w 0x186c3d442d38c32 0xda61c083be85af 0xdae3d4842103b1 0x3a20efc1df0f51) (w 0x103c37243b588be 0xefe21b843913c2 0x69c26680c10145 0xe4c155805b0806)) (q (w 0x6c207871b05ba 0x9ec29883710026 0xfa416281588037 0xefc58888c3161a) (w 0x106c09189fb14be 0xd9c3a38399073a 0x1bdc3d4801b13c2 0x14c413d83bd1512)))) (q (q (q (w 0x6e02189c506e2 0x29f414f830102ed 0xe8444f8a370d6e 0xa0400d872d0cc2) (w 0x1bbc3bf8de08037 0x1cec1cc405b8762 0x3065bf877f1bc2 0x69e2ae85350255)) (q (w 0x29f41408b630e59 0x11a13dc01b0d52 0x37843458069060a 0x29f4140839d0e3e) (w 0x9ec00d80c10d52 0x48c257902e808f 0xdc40468de084f7 0x10c00d8281008e))) (q (q (w 0x227c07581a68087 0x18cc0218c89182a 0x9ec52f8609093a 0xa043548a7d008e) (w 0x1e2c21387a90036 0x16c54480c11192 0x11c13d8a5f1762 0x278414086a914fa)) (q (w 0x304213840f0f52 0xf5402d8a890036 0x27ec62e89c48037 0x11e5c680e88087) (w 0x3e408080ed0f51 0x1dbc1d3848680b7 0x3a2046c655040a 0xb1c10f40c187f2))))) (q (q (q (q (w 0x10dc16683e9014a 0x10d43a381b3011a 0x193c0f48b8d13ba 0x2334586888317a6) (w 0x16ac294875b1186 0x328452d8a330bfa 0x1b648078a7d01d2 0xf6c0ae890d08da)) (q (w 0x5f44e089a306be 0x1962046c0c10e9e 0x1d54555816f0be6 0x209c461847508e6) (w 0x16a405840c18e8e 0x1af4334834b177e 0x1f2c3e687c90a2a 0x401784df032a))) (q (q (w 0x2aac27d860c8163 0x93405883ee81db 0x10ec21e83610012 0x1a9c3fc4009961a) (w 0x3bc3ef87e30cbe 0x10f4004877304e2 0x26074800d0876 0x2c601785bb06f1)) (q (w 0x17c2077c5bd0325 0x1d4c36c86c50d5e 0x3bc39a88b115d2 0x5be0178745201e) (w 0x35f20c9ce210ea5 0x656017874706c2 0x3a20d3c6bb1401 0x3c542b2424d8ece)))) (q (q (q (w 0x9d41bb82a1055e 0xb6c2514275879a 0x3471c893684f7 0x114a14fc0e90e66) (w 0xa7c33e42a1869a 0xabe20887a88557 0x1c12166c4150f51 0xc5c11443059d82)) (q (w 0x196218bcc590752 0x34e40a8434d841e 0xd3402888d31b6a 0x83c3dc83171d02) (w 0x13dc23a84730cde 0x218c5608197091a 0x350c389874315b2 0x4bc45788bb1162))) (q (q (w 0x439a8d2d06f2 0x2492028c5fd0b5a 0x5ee155800102f6 0x1a3c34d90350ccd) (w 0x5ec4c68e1f087e 0x220c45d8ac111be 0x13dc33580511172 0x36dc1bc812f1a86)) (q (w 0x1d0c39a88b11576 0xaac2d685fd1a5a 0xe1433d87b680a3 0x4bc6a18c2100a2) (w 0x36dc57488bb164a 0x17f439a88b11576 0x131a028c2ab0b5a 0x7c2028c051005e))))))))) (q (q (q (q (q (q (q (q (w 0xc420bdc0a305aa 0x25c2b280810506 0x2dd47958556832f 0xa0e21c83a883e3) (w 0x11942e9852d0311 0x22943b5857700d2 0x271c14c83cd02a2 0x2b3c124824b0506)) (q (w 0x250c48c8a210426 0x33c43d487330002 0x2b2c1b088af15b2 0x2aec01a90c71582) (w 0x2bcc07585ad1162 0xbc22688bb164a 0xbf216ac2ab01d2 0xa8217ec77b2076))) (q (q (w 0xbf443380690376 0xf340a881b10e3e 0x6c6133842d0532 0x33c43d4824904c6) (w 0x3ac565826107ca 0x113445d8b2515e6 0x6ee000833b005e 0x1eec5678e8100b9)) (q (w 0x5442bb885f0426 0x41d1833b0376 0x1bac57988af10c6 0x2aec01a90c71582) (w 0x113445d8b251162 0x156202ec5ad005e 0x16b46db89b10c96 0xa0c0fe89c08533)))) (q (q (q (w 0x2b3c0ab842d0496 0x36d410982990e16 0xd407482d500ba 0x16b41b08acb218e) (w 0x22bc56c8cf10f52 0x2aec45d8b251582 0xaac017844d1162 0x416c117910480bb)) (q (w 0x10b44e089ad0bba 0x17841968eba83fb 0x2ffc00c817b0a5a 0x1dc41e084fd13ba) (w 0x1ea421680eb0d5e 0x98c1c3805d19e2 0x92c1d4843704ce 0xd8c45d8b25070a))) (q (q (w 0xbc22688af15b2 0x98c13381fd0556 0x2c9467887a9070a 0x174017844d1176) (w 0x1ab20fec3630556 0x1c0c0bd88670232 0x120400c89dd0902 0x1ef2117c4cb13ba)) (q (w 0x14dc2a986470656 0x36d425f42998a72 0x129a150c02f06be 0x1c1c0f886bb0db6) (w 0x1e0c19288791076 0xa8447186430efa 0x7d4326864b1b6e 0x38f41a390c71f76))))) (q (q (q (q (w 0x16b435a8a8f1dea 0x2c9456088af15b2 0x1ebc4588abb1176 0x7c6017844d116e) (w 0x1bcc0bd8785032d 0x64381889d04f6 0x10b44d6879f0176 0x9ec11740bb8f52)) (q (w 0x277424085230032 0x3aea0cbc42d0996 0x18bc30d86af09fa 0x1ea423686b5032e) (w 0x7d615580e919e2 0x5ee13d86ad02f5 0x1740fe81f103e9 0xaac26380e900a2))) (q (q (w 0x7d635a819683e3 0x1ea4074846d0bde 0x27520fec2ab19e2 0x11b435a81971a46) (w 0x3a40f8805100ba 0xaac2638cf10f52 0x127c2c789dc832f 0x10dc35783cd0552)) (q (w 0x2b040cb86b5151e 0x174017844d1176 0x3a40f8833b00a2 0x65e1558001098e) (w 0x32dc35083050df1 0x7541fb87d483e3 0x2294231852d010e 0x1c0c3b5827b0e56)))) (q (q (q (w 0x8be00c84150a46 0x250c4f180e91e76 0x144000805d032e 0x22ec5608cf10f52) (w 0xaac263802f089a 0x2d2409a800480bb 0x271c4f183cd02a2 0x38f486384bf0e16)) (q (w 0x22ec5928ac10b5a 0x44a1802f089a 0x3a20cbca211232 0x2a640a8422f845e) (w 0xa0c4e381438286 0xd43dd8acf0496 0x2b2c10986eb218e 0x16b411789e306c2))) (q (q (w 0x218c56c8cf10f52 0x22ec5928ac1115e 0xbc22688b11576 0x288448c80011286) (w 0x131c02e80e9032e 0x7c20cbc2ab00a2 0xc7417641f19c3e 0x2c0c239821d0452)) (q (w 0x23643bb879d0e0a 0x8be017838506c6 0x98c3bb87b90285 0x218c67885ad045e) (w 0xe8c3fe8ac1115e 0x431c71e80010676 0xbc22688bb164a 0x123c04e81508287)))))) (q (q (q (q (q (w 0x419d85ad0286 0xbc22d81508287 0xaa61078ef48543 0x218c2d682a10286) (w 0xcec017844d115e 0x7d20a1c2ab0002 0x83c32885ef0dd6 0x33c43d485ad08da)) (q (w 0x22e444188bb1582 0xaac074802f089a 0x7d43d442a18286 0x11b415580e919e2) (w 0x2bcc0dd845085ab 0x22ec592800105aa 0xaac074802f089a 0x6c422841bb8746))) (q (q (w 0x6ec2f7908701d6 0x1429081351692 0x54413a857708b6 0x33c43d485ad079a) (w 0x22c455d88af10c6 0xcec1d1802f089a 0x50c155800101d2 0x131c02e82610542)) (q (w 0x11b40fa41b1832e 0x3a445d8b251596 0x1ea4017844d0286 0x6020a1c2ab19e2) (w 0x5440028135030e 0x32c410280eb079a 0x6c40a185ef0ca2 0x22c42d680010676)))) (q (q (q (w 0xbc22688b91106 0x131c0cb80e900ba 0xaa411740058556 0x431c65b89b111c6) (w 0x2b0467885ad1c7a 0x113445d87fd164a 0x640bd4143805e 0x32dc05d417b885a)) (q (w 0x33c42368acb0286 0xbc22688bb164a 0xaac263819701d2 0x51445a4143800a) (w 0x273410984390f76 0x3ac2f78e1f02f6 0x36146db89b1013a 0x123c477800b125a))) (q (q (w 0x33c43d485ad0002 0x22ec56088af15b2 0xbc22688b11576 0x2702005c2ab01d2) (w 0x2b3c0ab824b0506 0x431c01a8db50426 0x22bc56c85ad06c2 0x2aec45d8b251582)) (q (w 0x276017844d1162 0x10b42f784cb03fa 0x2c1558cf10f52 0x1740cb80050286) (w 0x10fc03c4145898e 0x2b0412583510452 0x22ec59288b11576 0x1e62d6802f089a))))) (q (q (q (q (w 0x13045ba84ed094d 0x20dc3dd8157041a 0x2e8421f82290cb6 0xd7c6da803500f2) (w 0x2c944578ad90002 0x2f4432780b71176 0x194410788b11576 0xbc22688b91106)) (q (w 0x416c73440358b5a 0x1e621689c10bba 0xf9403c86710139 0x2c0a280350176) (w 0x17467887a908da 0xaac263819701d2 0x1c2a005c143000a 0xd601783611b6a))) (q (q (w 0x13402784b511c5 0x2a3c21b89b8809f 0x26b420c801920b6 0xd40f8879f1382) (w 0x33c43d485ad08da 0x431c1358e3d1582 0x2b6402788bb164a 0xaac017844d115e)) (q (w 0x2a4434d874c8033 0xe0c6be8ef51e2e 0x135c26c8d851362 0x50c005804f0032) (w 0x2b0455d8197000a 0x22bc45d88b115b2 0x144263802f089a 0x24b2002c2ab0b5a)))) (q (q (q (w 0x2e50e80011c72 0x38f48638ec10709 0xd611a8a8e8033 0x38e400084430095) (w 0x2a947cf87a913c2 0xcc01a82ab1052 0x38e44984051800a 0x1a4c14d82291cc2)) (q (w 0x2e8402880d10122 0x1ddc3c187e5046a 0xe1400c82630f96 0x220c7cf8e3d218e) (w 0x20a44178b0d154a 0xd7c0008035104e 0xaac00280330016 0xd658c80e88017))) (q (q (w 0x1382028c69d19d1 0xf6c11685c30222 0x49c08a88a480bb 0x19e1be806680f3) (w 0x28c048c27b01d1 0x51c0028940813b 0xe4205bc2ab0002 0x148c10a8115024e)) (q (w 0x1a34314875c8177 0x194c7b34143803e 0x5160a186170eba 0x514006c00d01d1) (w 0x61e10885a282f7 0x2c3c21785770bad 0x24333874910fa 0x2ec4ee8d831596))))))) (q (q (q (q (q (q (w 0x3e402a87a9085a 0x176c01480eb01fa 0x19a44868a170e66 0xd0c45786b50ca6) (w 0x220c3c68b251606 0x22ec56084751172 0x185c3ae802f0e6a 0x5140c3817b0286)) (q (w 0x1ea416f83e68013 0x22ec59280090dce 0x1d74329802f0e6a 0x5ec0a18617028a) (w 0x260a2817b01de 0x1c9a014c697003d 0xd0c45d83610f1a 0x19a439a90c3154e))) (q (q (w 0x84407c802f1606 0x5740044055840e 0x7a05dc0010556 0x1624694414389d6) (w 0x1a2a0a2c5ef0c06 0xe520c3c71d0ac6 0x1c8c33690431cfe 0xd740c38feb0ada)) (q (w 0x1d4c362838d04c2 0x22c45748aa70e26 0xbc39a88bb164a 0xaac0778145201e) (w 0x12a480d41878002 0x403c0c385751716 0x3bc00082ab028a 0x1c742b0868a830f)))) (q (q (q (w 0x410c0d485ec832f 0x15cc39184af0cda 0x2bcc4e8835d028a 0x1d4c3628187032e) (w 0x22c45748aa70e26 0x22ec592838d04c2 0x403c01780ef0e6a 0x1b0a0cbc0010556)) (q (w 0x39fc1c880230d92 0x51412a81a70bb6 0x34a427d836311ee 0x61c0cb85691b56) (w 0x1d4c36280010556 0x22c45748aa70e26 0x2c941c68261201e 0xbc07787351176))) (q (q (w 0x91402a87a88047 0x15a46d580232036 0x1d4c3628187032e 0x2a9c1c6871304c2) (w 0x69c00082ab201e 0x22c457488bb164a 0x23dc01780ef0e6a 0x1e045d789d08047)) (q (w 0x1b5c36c815b0c1a 0x183202ac7a90d8a 0x57402a875b0286 0x5bc07c80eb028a) (w 0x8c4588ae91d12 0x4155802f0e6a 0x1560d380ef201e 0x2744291826d004d))))) (q (q (q (q (w 0x1b0c36b80e91556 0x1d3c00082ab0492 0x3b45d7402791ee 0x9c02a869f13a2) (w 0x3f43d4816f1d12 0x69c807802301f2 0x2c9412a88b115d2 0x51401787351176)) (q (w 0x1aec00082ab01de 0x3a2401580aa8047 0x2c45fd83190cd2 0x2c94574802304fe) (w 0x1cd445d88b11582 0x8e077802f034e 0x22ec5608235147d 0x9e077802f0e6a))) (q (q (w 0x1392015c6f10ed1 0x105403c826500ce 0x1ec53640558a46 0x7e40af87110e96) (w 0x278c1b08af3062a 0x2884333887d00aa 0x81410586031232 0x11d43d480bb0686)) (q (w 0xaac8618a8f08e6 0x218c33480230002 0x22ec5928ac1115e 0x9c077802f0e6a) (w 0x7b43d44023846a 0x36011800c804f 0x8e71c903d003d 0x110c09b84db1059)))) (q (q (q (w 0x12f4294817f1252 0x1704498833b124e 0x3c9439b86c50b9e 0x154423683470046) (w 0x39a2011c00d0bca 0x243a88f2515ce 0xe0481e80230ca6 0x17fc05c81d28047)) (q (w 0x3e7c5bb8f9880ab 0x1d4437489e10f52 0x1ee78b849080f3 0x2a9441380191f76) (w 0x1e4005880f15b2 0x51c19d892706be 0xa7c71c88d3125a 0x3439983810046))) (q (q (w 0x3a24348868e8047 0x1e670f908f1f5e 0x1cdc10685770ba9 0x32dc08382710496) (w 0x19c401790c7158a 0x1eec1af804b0aa2 0x387c7dd865b0fc6 0x1e44618ad91e2e)) (q (w 0x234c49680231286 0x1e44678b25001a 0x8c4a1892d11a6 0x16546a04079801a) (w 0x1b143b18737093a 0x1e44148ae90eb6 0x8c4a185fd0096 0x33e43cf4079801a)))))) (q (q (q (q (q (w 0x1e6236855100f2 0x1ed43f180310211 0x2c941098387070a 0x2ae1b0800d1582) (w 0x2aac36286b10be1 0x19c449880ab119e 0x1e4236816311a6 0x8c4a1873313c2)) (q (w 0x19c02040b1801a 0xf9420a852302ea 0x11b40b1879b0162 0xaac00680231286) (w 0x1ac4498404180f2 0x1c3c1be87230712 0x3403c82ab0f26 0x9e43c8868880cf))) (q (q (w 0x3bb4033866d06f6 0x1e4155846d0f36 0x11ba033c00d0046 0x249c1e789310d62) (w 0x10403389e118be 0x3401189430e66 0x3c4c6e881f28083 0x12e424e86650852)) (q (w 0x1b241f987630d0a 0x10e407886c50dae 0x24b4469802f0e8e 0x162c02582851262) (w 0x250c0f189390a6e 0xd7c2e5829f0046 0x1cdc2ca8cf9124e 0xf2033c00d0082)))) (q (q (q (w 0x111c01481ed034a 0x6141f983890792 0xc3c0338929082a 0x14dc142858b0f52) (w 0x172c1af829f0096 0x1cdc49389390b2a 0x8c4a18cf903c6 0x8e00680e90082)) (q (w 0x2ba41c285850eb5 0xa643d34029954a 0x1dcc239824f0876 0x1d42c981070d2a) (w 0x654586874706c2 0x193c4678ac11186 0x1e2c2d58bd10a52 0x220c730820f1192))) (q (q (w 0xf62fe81d1119a 0x2a020cadb151d 0xd7c017838118b2 0x8e71c80228017) (w 0x2ab43c4848d02cd 0x19e30481051f3e 0x1e61418c5f0809 0xeac2ef86d703d5)) (q (w 0x1d1c2c98c1b1556 0x2b641af802f0872 0x2ab44648801161a 0x96c34c40b1996e) (w 0xbcc5df84410152 0xd7c0068347151e 0x3c5c46488070ff6 0x2e665b8aad1056))))) (q (q (q (q (w 0x1e41d580d91835 0xd7c0178ad9161a 0xeaa03cc7470872 0x37240f2881b165a) (w 0x1e441380c108ea 0x3401784390e8e 0x354562407986be 0x2b64552807f0756)) (q (w 0x98c54788271052 0x2ee1af800d005e 0x27c2060c3df0605 0x30c19840d58556) (w 0x6e56e801a8187 0x42c206cc36d0a0d 0x184c5b240ed8636 0x3fe2d980fe81fb))) (q (q (w 0x1ec2050c4070141 0x414190410987aa 0x50e1ea8290826f 0xafa008c5470021) (w 0xf3429f41458e42 0x506397814082b7 0x146a0afc3670505 0x167478841638a8e)) (q (w 0x2be00080ae82df 0x3420bac35f05d1 0x115407440d189b2 0x61622780e882ff) (w 0x3a20c3c46501d1 0x1164074419588ae 0x6a623180e8832f 0x1ea2074c46101d1)))) (q (q (q (w 0x68c3d441a18342 0x6c60e087a88347 0x1ea20cec19d0f51 0x70c3d441bb838e) (w 0x6960d287a88383 0x1ea20e1c62b0f51 0x46c3d440898112 0x44e08987a88237)) (q (w 0x1ea208ac1150f51 0x10743d4410d821a 0x74e21287a8838f 0x1ea20f2c42b0f51) (w 0x10643d441ed8816 0x7ce11987a883e3 0x1ea20fac2310f51 0x6fc3d441f9846e))) (q (q (w 0x49609287a8837f 0x1ea2093c1270f51 0x21c3d441198232 0x7360e687a8810f) (w 0x1ea2041c0830f51 0x8943d441fd844e 0x82e30a87a8840f 0x1ea2109c60f0f51)) (q (w 0x109c3d44215885a 0x7660ec87a8844b 0x1ea20eec1dd0f51 0x76c3d441d783ae) (w 0x7560ea87a883b7 0x22a0d5c1b30355 0x6cc21a408b8366 0x8a60d98626844f)))))))) (q (q (q (q (q (q (q (w 0x2120d9c1b30865 0xa240a440858bfa 0x4040b48033099e 0x374a0a4c5b30e66) (w 0x29c24e81990e8e 0x154414483d709e2 0x5a45d5899082d3 0x21fc6ee8bd30292)) (q (w 0x27ac2d98529010a 0x1f5a042c9fd0db2 0xb020a4c24d0c62 0x17bc29a89f30b8a) (w 0x157c7aa8c77170e 0x574562880915ea 0x27f456e89910202 0x27bc4d789eb0b66))) (q (q (w 0xfcc278849d0a16 0x26441b48739079e 0x2140f1416995ba 0x202425b84bd0ffe) (w 0xa141598cb708ba 0xf3c4d7816904c2 0x2b744c883690e72 0xd2431f821e810b)) (q (w 0x1c1c5e9864f0682 0x232c46687af1106 0x98414280171a22 0x5e4fe85fd11d6) (w 0x155c19e901510b9 0x13c4223849d02ee 0xe5c29b86f1002e 0x16ac2948f6b13e6)))) (q (q (q (w 0x2dac5e68c650bfa 0x27ac042892b035e 0x13141c485510e66 0x2b744c8836913fa) (w 0x156a00bc9eb0d62 0xf3c3164085876a 0x5e00b8bf482d3 0x66637884370ed1)) (q (w 0x124a073c0e707fd 0x39c39141e38a6e 0x7c40b289ca81cf 0x2dac5724165842a) (w 0x334c0b2421f8e66 0x5940cf83ec82cb 0x203c4098aa518d6 0xd7c3eb84371ee6))) (q (q (w 0xf3c4c889f7135e 0x172c39c8add005a 0x24ac72a89f30e6e 0xb600b80d5043e) (w 0x1da20b2c6b113d5 0x13144fb419f876a 0x87e01689fd0da2 0x8be1eb8ecb1829)) (q (w 0x232455590071395 0x1c3c10f802d13fa 0x27dc1c48c3f112a 0x12f426a89eb0d6e) (w 0x59400b80d50b82 0xcc08b822e805b 0x22540168b2d096a 0x117461f89af052a))))) (q (q (q (q (w 0x27dc1c484d519f2 0x12f44f587330d6e 0x59400b80d50b82 0x4f467c89ae805b) (w 0x173c4f9892b005a 0x5e00b80d50b82 0xed40cf851907f9 0x45e1698b8a805b)) (q (w 0x1a120b2c6111715 0x67e36286d9050a 0x5c200bc0170e6d 0x1efc2b7421f823a) (w 0x76a117c5cd023a 0x7cc24441db8106 0x7c4f7423187b6 0x12f42f3858c803f))) (q (q (w 0x65405142338b72 0x71c2444195832e 0x1ac0ca42378476 0x16d47ad90bc848b) (w 0x95610887be849f 0x8212dc0010555 0x9dc1cf42658dca 0x9943c3426d86e2)) (q (w 0x9c60f8876084cb 0x9d6043811903bd 0x143c28180390621 0x1a8c1f940398102) (w 0x9ee314863c8103 0x38ea13fc00d098d 0x8445e84ab1eae 0x1e4c236800101aa)))) (q (q (q (w 0x57413f837106e6 0xa463cb8a7e8507 0x1ce414cd00f107d 0x1e4c0108f570537) (w 0x3540ae837106e6 0xa7e13f846d0002 0x6f2150cc5f1381 0xa7a030c9c500c2)) (q (w 0x26d214fc27f071e 0x1ae446788f7016a 0x18486c82a100fa 0xa446a8874707ae) (w 0xdbc1ae829f0742 0x5743c98f5706da 0x35401088bd0a4a 0xdcc1b8846d0002))) (q (q (w 0x77a030c28304fe 0x6f437e82050422 0x3d841b686b5138a 0x22f40ae87931eae) (w 0x11b400080d50042 0x9fc56e837306e2 0x271437e81bc80fb 0x8941088add0d6a)) (q (w 0x9fc030836d00fa 0x1f68078a7c80c3 0x1e4c0108f5700c2 0x3540ae837106e6) (w 0x9fc56e846d0002 0x1e4c7ab836f1aa2 0x354010815d06e6 0x9fc1b8846d0002)))))) (q (q (q (q (q (w 0x1863d581bc8043 0x11b4000827b01a9 0x5741b883730f26 0x1a2a05ac27f0042) (w 0x1c7c25782930eea 0xdcc3c9800101aa 0x11b4010815d06e2 0x352141c0b504fe)) (q (w 0x1e4c2368001054a 0x840ae837106e6 0x10e43a38aed04fe 0x2d456e89c51512) (w 0x9fc1b6836f13c2 0x271a149c0210bde 0x2ba459a8755074a 0x86c23a88291056))) (q (q (w 0x11b400080d5054a 0x5741b883730f26 0x842f7827f06da 0x86c12a429f8526) (w 0x956236800101aa 0x9540778273053d 0x271a139c2930042 0x1cd438487290eaa)) (q (w 0x20a44158ae9166a 0xa863948a94853f 0x1962154ca9d13c5 0x388c3a38049139a) (w 0xaa4696875b0e8a 0x22c456c8ae91b6a 0x11ec1508735115e 0xdbc1ae8273053e)))) (q (q (q (w 0x9fc07785ef06da 0x9ec149802104aa 0x84236800101aa 0x9fc1b883730f26) (w 0x1c7c1468c3d02ba 0x5741b883730f26 0x11b400080d504fe 0x34b2139c2830093)) (q (w 0xd1419f82a900c6 0xa8423d84750e6a 0x9cc05a82a5053e 0xa4c07782550092) (w 0xdb43c980210bde 0x9fc1b7837306e2 0x574236800101aa 0x12620782648043))) (q (q (w 0xffa031c0830145 0x1d6a05ac2cd033a 0x3a8c50b890d0cb2 0x18043484255841e) (w 0x83c50b890d04aa 0xb5c75d420f9d46 0x2d212ac7611cc6 0x2b7403e40b58352)) (q (w 0x9ce4678aaa84cb 0x38b2024c4370091 0xa1c1d08109039a 0x14340ee41cd87aa) (w 0x462b980110342 0x3aea13dc1e507d9 0xd640ca427f8386 0x82610487688507))))) (q (q (q (q (w 0x652146c243148d 0x7e4051429386ae 0x4c40ce80a2853f 0xa8604388668263) (w 0x70e0e1808903bd 0x1f5a152c04713c1 0x33f453e42a9832a 0x4c17287d48567)) (q (w 0xafe80782b28027 0x24f212ac21504a9 0x9944d1800d035e 0x29f415f89f70583) (w 0xb961e889c085ab 0x31f4519805514cd 0x268c006893d07c2 0x15615f89f704ca))) (q (q (w 0x154174cc9f14b5 0x3449e8a7d05aa 0xafc4fb82651346 0x6aa02ad00f04aa) (w 0x29f212ac623176a 0x9944d1800d00ae 0x403c15f89f70e9e 0xb560f8858280af)) (q (w 0x3449e8e6705d1 0x1541a382651346 0xbb615f89f700ae 0x209c56c8c9f0015) (w 0xb544ee843908e6 0x3449e835f05da 0x1541a382651346 0xafc4fb805714fa)))) (q (q (q (w 0x15474689c080ab 0x9944d1800d127a 0x403c15f89f714fa 0xb0402389f680ab) (w 0x84c119405794fa 0x4d42e286230b22 0x24f40578e4f14ce 0x65c211848907be)) (q (w 0x270413289a3121a 0x10dc3e2823b0796 0x188a119c7d714b6 0x8cc2e582c18f7e) (w 0x7aa119c9dd0476 0x1d440085f7161a 0x1b5c0838af31e6e 0xd8405880f100f2))) (q (q (w 0x1e621c800d0e8e 0x285c48682ab05ca 0x24f42e8805514fe 0xb0413289a3001a) (w 0x3449e81790ba2 0x15c4ee823313ee 0x15e53e82651346 0x27dc3e28185066d)) (q (w 0x15e807805681e3 0x7640ef81a10541 0x49c43341eb859a 0xb2a093c1eb022a) (w 0x120a119c3cd2132 0x7cc1ef84890526 0x2eac49e42938f8a 0x296c13289a30526))))))) (q (q (q (q (w 0xa4e02a8a7f00ae 0x93c16d82610611 0x2ffc21180a30c72 0x7cc0fc81fd127a) (w 0x9944d1802f01e2 0x29f452d85fd0f8a 0x15453f89f70526 0x1db44ee40f180ae)) (q (w 0x9944d1802f01e2 0x296c02b805514fe 0x3c64fb829314fa 0x1acc01c82dd0a79) (w 0x7540d281a10c4a 0x49a01cc08303be 0xc1a127c0f10f2a 0x6fc43388bd008a))) (q (q (w 0x10041be81c10362 0x108c05182db0122 0x1b9412781f903fa 0x3c44fb87c5030a) (w 0x93e1698eba808b 0x27dc3e281c303be 0x1e3c0ed40f181e2 0x1d457985ef1002)) (q (w 0x65404180f101d6 0x27743a38361086e 0x29fc13289a3008a 0x1f5c4fb87c500aa) (w 0x1140fc82a8808b 0x1494183404593ee 0x7040d881bf117a 0xb6c048840106fa)))) (q (q (w 0xf8449e40f18dca 0x9944d181bf801a 0x28c1aa80388383 0x15c02a81a901d2) (w 0x172450641a9859a 0x75406381890302 0xe616680830072 0x189405182db0d65)) (w 0x31e16681a5033a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,5704785945),(1,614076292537116624464803979317),(2,954862085170012225),(3,97020909241572704186195990),(4,9335011851584909254700),(5,767598087811063153258106626093),(6,4362510361),(7,1031440325292630162),(8,37887460537408838023171579112817057820),(9,56826376494396197141782572),(10,14631403653),(11,16711680064),(12,983017481616946023962801184774),(13,99516070953004),(14,14631403667),(15,119860459208856),(16,12013019161),(17,136904566120501),(18,76472712533407704160846004),(19,95668316930076),(20,126038965866616885126537266),(21,1556591),(22,846779546565230695),(23,974901),(25,12080578612),(26,1581239),(27,1031425481952632965),(28,23021427519329459610060472346562587183307511136284),(30,20771215915285735669712365418925359110),(31,14228693133),(32,170978420703277),(33,614076294640067977311995519024),(34,1026875694917189660),(35,1581243),(36,7859155248040752177196),(37,76167934828761751721713688),(39,170436516552711),(40,74960522106095706399981688),(41,972894629648547993),(42,16980410468),(43,1026875697064673308),(44,16644497528),(45,9334381299257760227349),(46,614083247107535168464842072184),(47,544758907138968248728580948104),(48,36270172930911075087654937),(49,783713206043770908),(50,59243416382305122873606277),(51,37782068102213908239196166),(54,83572548509828),(56,37782916652445147303510038),(58,563000534916046868),(59,1441187618577834029),(60,170157800757738334887011842763388350595078),(61,119695462494940364082905094),(62,16644866148),(63,126035128763685774618370054),(64,9298190449625474580525),(65,79724055724060),(66,842273747578855526),(67,77524495597596),(68,112709404557340),(69,918811848412078109),(70,564558995226446797216294903853),(72,846779546229661740),(73,136901345615968),(74,75264044945690457300697220),(76,1017934476763349170),(77,116561118691400),(78,6936818042712248942636),(79,7969961819875954598036),(80,106115624296629),(81,11678236816),(83,8449563652246419710116),(85,71946493753004694249879103506168905734),(86,36176269269439748493924609624036497089239648960518),(87,215427258686286506518579978246),(88,309504959495711182306547105820),(89,6715303961746609700892),(90,842270997523824668),(91,9335169510564934385729),(92,20771378097804237154147269260521734150),(93,170152150909944602714554302090080684130308),(96,136902150922336),(97,1712269),(99,41875164804690357448653886271862964252),(101,136350516002936),(102,120960775757920),(104,52174369198478483303354660162113683460),(105,4612122903329330618397),(106,14228652116),(107,4464643538975810011172),(108,104465887043686),(109,562193327265861663952377045139369488449555),(110,66498779211523657947078752),(111,2535600811264852208619538729869318),(112,4203860628720701194880199083786597897947283462),(115,68312204969557683284172978),(116,12819325103),(118,161635054739495),(119,8120901657),(120,4320623719619147641706117264146460),(123,623986462939549739302179528759),(126,1139531115201470560),(127,12544200348022356516869),(132,972877036053012613),(133,1139547059998621792),(134,84122639949852),(135,9335034403127479705696),(136,9150544416351278243960),(137,99515802738716),(138,117107988783132),(139,986407079945338908),(140,84122639835164),(141,99516071190556),(142,117108257234972),(146,99515802624028),(147,4624934147632066130414607108767772),(148,117110136283164),(149,125908175724707),(150,37783396506507135588950045),(151,4612231018860734324821),(152,58337607614448571002257436),(153,8449581680390569140357),(155,15385147555811403669533),(156,1135023667216056444),(157,1139547061006016632),(160,11437373174605322534943),(161,8449563648396920823910),(162,8449559148646590742674),(163,139098422247448),(164,103),(166,8818399452329718202543),(168,12282175574),(169,8707894651365021622436),(170,106115624247340),(171,119989614136321549866778630),(172,8338730055519884828774),(173,7969817694242115584096),(175,11437512786194039496742),(176,15237276347502231412762),(177,69219120713224584116248620),(178,986407079945338976),(179,126941823042827803957633030),(180,136903627563104),(181,2535600811264852226633937239351302),(182,93096623032126379108245529),(183,37783433354947741056475161),(184,990910129816936596),(185,544987237797503046),(186,93098061459255695694463010),(187,1031425481550012549),(188,88520954478620),(189,9335011851588600340524),(190,12953510041),(191,12953575607),(194,12953575611),(195,12819292335),(199,2494924568084579732527707745992708),(200,139104060285024),(201,37783433399995283075121202),(202,12953575568),(203,12953575583),(204,909375),(205,1139541013222342803),(206,102815008776220),(207,125909249007725),(208,102814740275228),(209,120406926319644),(210,120409073868828),(211,991299),(212,4624914333942345547435951937388572),(213,837756402512576541),(214,936854835633987724),(215,16711360608),(216,88521089064988),(217,9298023808194400591901),(219,169878908936224),(220,309521886043736398336889167897),(221,121506437898268),(222,65976469561369),(223,9187505471133934166069),(224,1121521663956779073),(225,64382863906313925277614108),(226,8154023897059201384501),(227,106115557138460),(228,58336574317525924315570220),(229,7932928709694323851360),(230,534854478949706340898704498716),(231,16040452198),(232,1711436584387780667),(233,139101174472732),(234,6936696432327499284508),(235,8117288053044910587932),(236,8117414157133414563868),(237,66497856775236931906011164),(238,8117414153834476961820),(239,8117414157133011845148),(240,2398355982999265476630),(241,12544222869869724082244),(242,139100905971740),(243,170159130087173402502007377056232668069894),(245,4624934139773125956702035671089180),(246,106115557187612),(247,309514027251132128707582812185),(248,139100906020892),(249,106113677860892),(250,88520954880028),(252,106113677795356),(253,1387210952025743396),(254,106113677910044),(256,16644489270),(259,88521357598748),(260,104465484226718),(261,121510732496924),(262,6288235307460345269194200354848786),(263,940903343240743474507094040609),(265,121509792972828),(266,139100904849436),(268,1711436584387452957),(271,990910129816936476),(272,9335083945472763830368),(273,37782916814578032423903268),(274,103915995889692),(275,9298010295745848385565),(276,9298154428527721324573),(277,1139527815860584492),(278,106114550341785),(279,959382179619274780),(280,869298093987930140),(281,65289004846194584146092180),(282,63),(283,7121271974300937355292),(284,1139527816263934048),(285,106113677393948),(286,4612172457768638652436),(287,309511609325629358112036331545),(288,106113677860960),(289,106113677795424),(290,106115691126921),(291,1031430429889142917),(294,238),(295,8412710710240883802140),(297,517280375533227853162701372656582060457988),(298,544758906142713448415682625565),(299,1387164214258737197),(300,990904078946140256),(301,14227611673),(306,15302303844),(310,103366241050772),(312,139102986395676),(313,237502901092411),(314,66497856775236381344890908),(317,139102516584476),(318,477901681540682710804130234412),(319,8412710712990266851356),(320,12148056108),(321,12953575601),(322,15369281580),(325,32040076422541273087885342),(326,869298094524735584),(327,125906229436460),(328,16913301628),(331,794795288617486432798153039878),(332,2031844),(333,1867960),(334,1324114368627269666),(335,869290396399943708),(337,11208515686),(338,12952993850),(339,11745419366),(340,1581200),(341,14227767361),(342,1783494180170465346),(343,103916399665180),(345,125357278560356),(347,977365239832690760),(348,7708078258233902662065700428890116),(351,15302402148),(356,139103590522982),(358,103916398542876),(360,125908175773859),(361,121510733455388),(362,1139536062600028188),(363,139103053766684),(364,96218744381484),(365,102816082649132),(367,1139527816263237676),(368,95668988559405),(369,102266259726381),(371,14020660528482165227565),(372,1121521661809295444),(373,562982392571469860),(378,34564086254850300066258477625709207596),(379,139102986444987),(380,37783396506501087670788125),(381,2535600808545470140301020286525446),(383,4612231002366516043805),(384,130304812916780),(387,6936768498718703976492),(389,1328587180855132166),(390,29319845722921223789608992),(392,8707709976288884260908),(393,37782326460230224411271188),(399,119860458881048),(401,1396176911071617071),(403,981896881436475563),(404,1072086601833347569394869575686),(407,12752134319),(409,6862751811348434706477),(410,10994736881380318601255),(411,869299194304921644),(412,37782658488106155097038873),(413,12282167320),(423,125908377067622),(425,12953460780),(429,125906363555942),(434,112710814679172),(437,66498041242677669202853916),(444,4612231018859996078168),(447,1532048),(452,15369789542),(456,120407396073604),(458,108312768168068),(459,130857051930726),(466,1693419986854797337),(471,124258102853734),(472,139100905971756),(473,130857051668582),(474,12819325111),(475,118211795402848),(476,16643981366),(477,1116976276981882953),(481,129757741342822),(482,1062975419294990380),(492,139102919295072),(502,139102516641820),(505,129757741351014),(506,2535600811265553234433935929614342),(509,954846692007223385),(516,106115557187628),(518,129757741613158),(523,139100906020908),(525,106115557138476),(536,9298023808194401697837),(546,10201538584),(549,136903493353568),(550,1693419988264427605),(558,125907370295398),(563,8449626689445586681988),(564,102815276777516),(565,7707625161601091249859906739765254),(568,208915598368813),(572,16913465468),(576,1026937276159164516),(578,8449437544858575323238),(586,120409074065540),(589,12953460894),(598,125907839787052),(600,125907235553324),(601,9334899277543049216028),(605,179227241021511),(606,1753287),(609,136901479833696),(611,1474612),(612,130857252995174),(616,16711581748),(617,7084410014100092207265),(622,1824016129241743426),(624,65289927187899670227787924),(627,959382731456159892),(631,792723153742512172),(632,125907236061286),(633,98962019614745),(638,139103589679148),(639,102815276302364),(642,855785096552530022),(649,14631403698),(651,15973245030),(654,1648378493627318318),(655,14027423841),(661,846786653761943454492775669791),(663,114912723607648),(665,14027423888),(669,120960239009888),(672,1135023660840230984),(679,963886878691082305),(693,4612231018860734251067),(700,124259243827347),(701,14227767348),(702,64987621946024667106189460),(703,144821575918031372891922556058394426221936355184036847113920970758),(704,125908175700070),(705,139103523274797),(707,1711436583582146589),(713,563000534916046884),(716,106115020120212),(719,4612100379833232891940),(735,119311441764448),(738,136903762042976),(739,119311441272928),(742,119311307055200),(745,1117012018962530401),(748,102266795630643),(754,16711852128),(757,10200989720),(762,125908914118820),(765,65289853518010367826083972),(771,819721659145199670),(776,121510733455456),(777,139103053766752),(782,121510330736736),(783,990910679237263456),(785,120960775880800),(786,9298154428528259072097),(790,136903627571296),(793,125906229338259),(794,3568263527441137181737739875197353055163187206),(795,30528955996465791177760797),(797,990910126260166752),(800,9150539907251877355541),(802,163424709612943488351884935172),(811,208915598762085),(813,1783450743219552262),(814,1783483732595408962),(816,828761848245592211),(817,1765436344710070278),(828,1806001730732261442),(831,1751958535203815490),(832,262470491963644309505084358662),(835,32039744327097051387052036),(838,139104127393836),(843,130307497500716),(846,1116992224464355448),(849,138554371571757),(853,846779546565206060),(865,262470491963644302907209203716),(869,7121298999745919000620),(870,1783485382601162818),(878,1026926274868027437),(886,1031441426414862380),(890,120957017260121),(893,113945870567539482871308294),(894,3210026235240525332505),(895,986380137414033510),(896,1139527813981954144),(903,117112149655684),(906,139103052759068),(907,95668317397088),(920,124258908037267),(926,959366237305085976),(939,9335169524311379607596),(943,846776247694557228),(948,1949886),(953,247607956756579826726766428164),(955,14499438098204019703812),(956,15237560108916392214578),(964,11400650838089163898900),(965,3449173),(969,729666712316706881),(970,1026942225370349596),(971,16912449637),(972,12214640694),(975,954868686333870134),(976,116558433681473),(978,15385134061506068627506),(982,2535600817612524553450721301078022),(983,3481969),(985,136903627808949),(989,3252503),(991,121510329843740),(992,2535600817612487659962573881974790),(993,1499256),(994,106115556016156),(995,8449554649994765680772),(999,100067638714487),(1001,12080586804),(1002,6936741470522259316780),(1003,190),(1019,3416365),(1021,3481901),(1022,3547437),(1030,139102919499930),(1035,206716306907221),(1036,3416379),(1042,89070240825416),(1054,3252551),(1055,16644866168),(1069,12885893184),(1073,3383639),(1075,1026909785281298532),(1089,3514721),(1093,2535603290470768222057908778074148),(1094,3481957),(1103,1116981777828708472),(1105,729666712316706840),(1110,983017480915911197966488092676),(1118,990909029164671124),(1145,2548021),(1160,544982287713189913),(1183,837735505751171127),(1264,12483231802),(1290,1031448573710205060),(1295,136354073247864),(1351,175926223028269),(1352,1441187618846335021),(1353,89070240825465),(1359,15384998937023700443156),(1362,3416373),(1365,208915598770235),(1366,3449141),(1367,139104060186805),(1371,864796144299327633),(1373,3416405),(1376,3547457),(1378,169328482099220),(1388,3383607),(1390,2039989),(1391,124259512311955),(1394,136903493353625),(1395,136903493345433),(1396,3416445),(1400,12483239994),(1401,169328750534676),(1402,3514709),(1413,16912449657),(1414,3383611),(1417,990910679572750483),(1418,11400502217102437416980),(1426,3547445),(1430,3449143),(1431,1062975421309157580),(1442,29319587400945799197491229),(1443,4612172457769041264672),(1458,139102986444981),(1462,1387155418031472665),(1471,846777897163366547),(1473,1711436585125978141),(1479,103366442524835),(1485,37783433413511580186583125),(1488,1396149973036736550),(1493,563003285439946777),(1494,37782326356633139330547744),(1498,88521357598816),(1501,16980222149),(1507,9335119980317432512564),(1513,106390084249003342833516576),(1514,101166882250888),(1516,12214804534),(1517,206716306915383),(1521,1022438076189417620),(1525,1139547059462307960),(1530,15302393920),(1533,1441205211434975257),(1535,8412670144302153113621),(1536,139104060350560),(1562,139101174407331),(1567,125909249728645),(1569,124259244089522),(1570,1139531116543770772),(1580,1396180759362289671),(1583,562985691509088301),(1601,102762421346442267177951261),(1612,1031430430157873330),(1615,16711852185),(1618,11437373172956055093273),(1625,16711688375),(1627,169328482099236),(1636,14228070484),(1648,2398355982999265525792),(1656,544988886930464797),(1658,4612100397977322299417),(1659,27808540860944495759736852),(1660,2039991),(1662,2040001),(1669,206716306989143),(1670,713079154663467799570886598672),(1672,1711436585126076501),(1690,12483076154),(1695,12544339963460102824004),(1698,208915598639149),(1705,118761685459091),(1707,207269015248949),(1709,11400619292548458135574),(1712,7822230220408129495172),(1721,1387155418434150425),(1737,1441205211435089949),(1755,1531274456747122755),(1762,9187325324953306431512),(1770,124259512262803),(1773,12544457054851189850180),(1776,1116992225403764856),(1787,846777897163325587),(1807,1441205211435032607),(1809,1135009372893569078),(1811,1031430430157873300),(1814,990910679572963476),(1818,990912328639078547),(1820,2039961),(1822,1387155418031431685),(1826,1139536612759609522),(1831,3136225745947647483926),(1834,16711868629),(1835,4612231007312170688537),(1836,940937193163728710173769506836),(1841,16980222140),(1843,29319587364910404303454237),(1844,981896881436541108),(1846,990910679707459780),(1848,103367511432038939215175750),(1854,1139536614034538659),(1855,120960977117331),(1860,25502392427),(1862,16711606425),(1863,9335169524312118607992),(1867,828753601908375684),(1873,208915598680155),(1877,9335034389382376636596),(1916,4612172460518357049369),(1931,175926222970927),(1935,1135037411917013169),(1938,139104060399829),(1940,102816686727343),(1945,1657385143259897873),(1948,99517748945029),(1955,124258908332213),(1956,237708969987889299084955287558),(1960,126035128867282862048190484),(1962,102763306790159455309299732),(1963,8449599694786998206597),(1966,10201374744),(1974,136901815607459),(1981,7971828801270361396126752725704710),(1996,11806353092076055748637),(1999,1387155418165714973),(2006,208915598581837),(2007,208915598680141),(2013,175928370536465),(2016,139103053717600),(2017,139104060137653),(2018,1441187618846335024),(2019,139102986395829),(2026,9150580424255361155100),(2036,1139547059999383672),(2039,25692072022793869227982877),(2046,414379549934395411),(2051,124258908332179),(2055,1867897),(2061,14631403592),(2062,1116996069734383640),(2064,1139547059998621724),(2065,117659958960200),(2081,125908712857797),(2097,16643981413),(2099,1603406818917769252),(2111,9150400301162933714972),(2113,102262634897459),(2119,208915598630997),(2142,1693419988264329241),(2147,169330495365139),(2163,90673532134729138473115660),(2168,9150544426797242687608),(2179,139102516641888),(2184,3726535070953660391469)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478455 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x144404384950c49 0x62616681d507fe 0xe4063832f0145 0x19201cc189033a) (w 0x1aac1fe80a305ea 0x1424281803906ea 0x6740dd862510ce 0x7ac0c481a50342)) (q (w 0x3449e80550352 0x1140e082651346 0xe627f82cd00ae 0xe408c810d10cd) (w 0x114006893d09fe 0x28ca01cc2651346 0xe44ee803d807a 0x15453f890d0556))) (q (q (w 0x9944d1804500ae 0x268c0df80448073 0xe4572806584ca 0x268c022800d127a) (w 0x6c43ea403984ca 0x13fc200837d10ce 0xb3407482db0122 0xe40fa82070146)) (q (w 0x268c022800d127a 0x243401e40c784ca 0x9944d1804500ae 0x15453f80c713ba) (w 0xa5416c825e807b 0xec670826110ce 0x270402f84390162 0x2c4c02a8a7f142e)))) (q (q (q (w 0x474716857517c6 0x268c022800d127a 0x5343b4403b84ca 0x9fc716803b030e) (w 0x296c08e85cf022e 0x31c4ee8065007a 0x8140fa82070146 0x114006893d0072)) (q (w 0x93a01cc2651346 0x1408e81270386 0x24f402b803914fa 0x9944d18045001a) (w 0x3c201dc4ff059a 0x81c05180e90412 0x24f4166803b03ea 0x29f400289a3001a))) (q (q (w 0x11413280570072 0x29f43ca80048077 0x11413280570072 0x11d4467820e807b) (w 0x10e414b8fc50156 0x29fc50b890d1382 0x142a889a300aa 0x99402b803914fa)) (q (w 0x17e01d89dd008a 0x114006893d079a 0x22ea032c2651346 0x15f2058cd0b0156) (w 0x2c453385c31c5a 0x243401e805f00ca 0x29f4002811d0aa2 0x3449e80570072))))) (q (q (q (q (w 0x277413289a3008a 0x3044fb40398076 0x15453f8039011a 0xee03e89f704ca) (w 0x28ca01ec5fd1a89 0x6bc53e87ad0b62 0xe40178a17121a 0x9944d1805514fe)) (q (w 0x203c005404594b6 0x24341fa807f14fa 0xd7c02a8a7f142e 0x296c13289a31382) (w 0x2e01c803b008a 0x2e0058c9f00f9 0x8ec0c281ed0905 0x299c2e286228077))) (q (q (w 0x17bc01d89dd015e 0xf7451985b31cb2 0x27dc11d890d0db2 0x202457a8bff001a) (w 0x296c5b68aad1192 0x15453f803906be 0xee49e82651346 0x22c401d90bd14f9)) (q (w 0xbc52d8b6d154a 0x9944d1893d06be 0x1161ee844a8077 0x268c00689f700fa) (w 0x1b3c070405784ca 0xbc39a856b0dc2 0x24f402b803a80bf 0xec06f82b28077)))) (q (q (q (w 0x2c49e800d13ee 0x29fc01c8a17121a 0x270413289a300aa 0x29f201dc4c30017) (w 0x12040a8803b0f82 0x268c0178a17121a 0xe402a8a7f04ca 0x8ca01dca5b0016)) (q (w 0x1734716815b030e 0x1efc49e8179023a 0xd44fb803b001a 0xee00582651346) (w 0x3449e8ae70015 0x22b43ce80ac80af 0x14ac59287fd1c7a 0x2a3c7dd8ffd119e))) (q (q (w 0x165c36c86dd0eb6 0x5f40a889f70a6e 0x20a44328899127a 0x24342fe807f1756) (w 0x29fc01c802f142e 0x2c13289a300aa 0x15c4fb40658076 0x19452d82651346)) (q (w 0x1abc1ba808480af 0x22c4574803905ce 0xec02b8a7d1a16 0x2c006893d02a2) (w 0x9944d1805513ee 0x196659800a80af 0x4c40fc835908fd 0x27741ba8f2903da)))))) (q (q (q (q (q (w 0x24f40328a7d02d6 0x15c0bf817d078e 0x268c50b890d0076 0xe402a8a7f04ca) (w 0x16cc67a400b8016 0xba449e40398c12 0x268c486800d00ce 0x2c02a8a7f04ca)) (q (w 0xee0e787168017 0x27dc0058cf91381 0x39c2005c2bf00fa 0xa2c41e85550976) (w 0x1d143a182ad0eb6 0x218c3bc88c90282 0x1aa4252867315b2 0x32dc1118801155a))) (q (q (w 0x14dc368835f005e 0x11cc0cc8f3280ab 0x3c5c32d834b08f6 0x2b6456087af0282) (w 0xae446188cf1196 0x1b441af90c702ae 0x36a02bc26f04ce 0x1b0c3e680f5027e)) (q (w 0x423c7d68e890cf2 0x2ab456c88c90282 0x99c13780571002 0x1561af853700aa) (w 0x2d4048806303bd 0x18e00b89fa80af 0x1d82032c2150ec1 0x21638a807d83ca)))) (q (q (q (w 0xca046c215220d 0x51c03e8091801a 0x4943c9407d8e2a 0x2be0a38942815b) (w 0x2c656e822b1511 0x952060cb251f3d 0x31e7e085cd0e02 0xe54480031389)) (q (w 0x6c01980db835e 0xb3405a809c81bf 0x2d635a80de813b 0x1ad406fc1af00b1) (w 0x1adc02a40e1816a 0x1b4401981e700ce 0x24b4057894115ba 0x1ad4000892711a6))) (q (q (w 0x1f0a02ac54f01aa 0x15607080550d6a 0x1542bb81510169 0xc7a05ac00b17ea) (w 0xdfc066820b0426 0x249c0f3806713c2 0x25042e288d3125a 0x35400080af0da2)) (q (w 0x250456e81690066 0x15435a80d50002 0x15605a8bf50016 0x36c01980930531) (w 0x1ad4049c0df0016 0x6bc41f40af8016 0x249456e8940816b 0x402586b50002))))) (q (q (q (q (w 0x2bc00580d500aa 0x6bc14c405597ea 0x2fd406a8001028e 0x1794001405580aa) (w 0xe8c02a800b0007 0x894094875e815f 0x1c402489e0819b 0x12609e86d10dfa)) (q (w 0x29ac01080cd0422 0xcc56e80b11282 0x1545fa800b015e 0x6f44a040af8126) (w 0x2fd405785771caa 0x112a057c09300aa 0x3364a08927079e 0x340198add0771))) (q (q (w 0x2fd405780cd819a 0xa057c09300aa 0xf5c22540038746 0x1a74387801081b7) (w 0x4a4136839f050e 0xbc2008c2af0f7e 0x1cc3f883ad066a 0x1d4c34084dd0e26)) (q (w 0x20a43fb8ae90cae 0x10fc220860b0bf2 0x2cb40388b4708f6 0x278400881670422) (w 0x245450e8c5f068e 0x1cbc00586df0042 0x25045448a6b027a 0x24c001803301b6)))) (q (q (q (w 0x2fd402a80af0016 0x442bb81bc8023 0xc01980db1282 0x24c02a8bf50016) (w 0x1545fa8093019a 0x43c063880c8007 0xb7c34680330012 0x30043a7808d0162)) (q (w 0x18411c89e08023 0x51c03e800d0066 0x1540018011016a 0x2440a3401197ea) (w 0x441dc81af01b6 0x403c02a8bf50006 0x2b7400d89408007 0xedc06e86228023))) (q (q (w 0x287a030c5bf00ab 0x16fc02a861d0c22 0x4f41db8a6a80ab 0x420c6524071826a) (w 0xdaa039c437030a 0x3ac0c581b50bde 0x2ba457983eb0eb2 0x1f63a38aa51032)) (q (w 0x11452b85b3145d 0x8fc3e2408d94d6 0xa3451780330942 0x1141ee8add14ae) (w 0x26ea048ca6b137a 0x1f40b7880f194a 0xa3401987c50bb2 0x1141ee8add0da2))))))) (q (q (q (q (q (q (w 0x1d1c0ca8243086e 0x1e6203ec18513c2 0x23cc65b409383de 0x26ec2bd807304d6) (w 0x278421b80450126 0x6bc7ae4073830a 0x295c19c8a2e8127 0x1f1411b80730066)) (q (w 0x65c24d862d008a 0x24c1ee8195051a 0x1f40468090808b 0x24c0ca83dd0c5a) (w 0x1cc56e822680e7 0xf740ca828d008a 0x20fc01a87d7030a 0xc2a022c0030016))) (q (q (w 0xfac16380ed031a 0xa8c878407387d2 0x39fc0d585ec80fb 0x236308854502ca) (w 0x116148900f0089 0x11f40c283d91d55 0x2b743ab8aae8123 0x160a048c09101fa)) (q (w 0xc022809108fa 0x2460858b64808b 0xd43eb900f0089 0x35840ef40038006) (w 0xc14d404583b6 0x15c0fa809c8007 0x24e08980ac80af 0xee4056ce8d0f31)))) (q (q (q (w 0x1ec5008156815f 0xbc1af8cb718b2 0x2b047dd88c315b2 0x34444678b25218e) (w 0x28da03dc0af0da2 0xcc03d80d5193e 0x1adc5fa80030022 0x2c35b89310016)) (q (w 0x1ee148800b0d6a 0x2b741dc80490379 0x35410d800d0066 0x2c03d86b50002) (w 0x2a22024cbf50006 0x344d48add201e 0x12603d804917ea 0x1ee0fa82070145))) (q (q (w 0x1b34343874b0f49 0x2be36386d30cea 0x15c0ee80870929 0x43444f4057834a) (w 0x408403240b18232 0x7a032c0491c72 0x194731876105ae 0x2c35a8049042a)) (q (w 0x13fc058805680cb 0x38e46418a3680af 0x35205ac01b0066 0xca443080b517d6) (w 0x2c71c8a1d122a 0x2fd400180650092 0x24c200dc01b0066 0x400889250c6e))))) (q (q (q (q (w 0x2c00d817b01aa 0x2fd400180650092 0xa7200dc00b0d6a 0x149c0c740b58d52) (w 0x58418d870707d2 0x2bc05a83430646 0x1f947f4817114d6 0x3cc13381570eee)) (q (w 0x2bcc65b80eb0206 0x2c3455287af143a 0x1340048c9f15b2 0x3544138829105a) (w 0x3fbc6c981e119c2 0x10e410b8033005e 0x105c69a86b506ce 0x2c032801b0762))) (q (q (w 0x265fa80030092 0x6e62288bd0a25 0x17ac024ce390771 0xee456e84d1001a) (w 0x2fd400580090d6a 0x1adc05c8a388013 0x2b64446804f20ce 0xe8c12b8801100e)) (q (w 0x2c13580630daa 0xed40168504809b 0xee41f0879906ea 0xbac67c89c6805b) (w 0xee4135802d13c2 0x2c031800d0096 0x24019804d01aa 0xed43548504805b)))) (q (q (q (w 0xf84005879906ea 0x18c00680d50096 0x10c4019804d0772 0x3d72016c009005a) (w 0x1341dc802d193e 0x240058033001a 0x2dfc412402d80c6 0xe8414382770d6e)) (q (w 0x12e1ea811b0016 0x12942bf404d805a 0xb3c44590230a6e 0x16542e482b7058e) (w 0x218c441873f07d2 0x2334354821d161a 0x34443a38bad1186 0x28e42a088f71402))) (q (q (w 0xe8c1a386d50d6e 0x64a032c3670872 0x408c29b81e30cee 0x81408485c9056e) (w 0x23245d688250f16 0x34442fe86b70e8e 0x98433083670746 0xe741b8879707aa)) (q (w 0xd1c36a806504c2 0x278483183d50016 0xc08d804d055e 0x35401680630012) (w 0x1adc3d0404d8016 0x136031800b009a 0x173c04a81cd00a5 0xf54831812909ce)))))) (q (q (q (q (q (w 0x14e016804d0016 0xf5c6e280210735 0x278462f80f68043 0x4a43d98021055e) (w 0x4f411a800680cb 0x25040de8bfb0e5e 0x13402980651512 0x241a3800b0006)) (q (w 0x2a003c02d00c6 0x13600383b9015a 0x14e21b86a901b1 0x34444678ac108e6) (w 0x1b5406a879f0272 0x14c23b4065868e 0x1adc49889b50436 0x1b5455588cf1582))) (q (q (w 0xabc4f08797068e 0x13403281290042 0x2c01680070772 0x1e03180090006) (w 0x8620180e905c1 0x1e00586b5000d 0xb6493800d1319 0xdec058902103bd)) (q (w 0xb14037820507fa 0x7c417782f308f6 0x2ab44f087fb1056 0x10dc21c8e39100e) (w 0x9ac003911104ae 0xd1c00586d50066 0x12602480630012 0x249c88882d5127d)))) (q (q (q (w 0xcc00680490676 0x18c00380090016 0x12e0f2804a8093 0x40746e28f6d0125) (w 0x352026c1e50702 0x12c026800104f6 0x403c00380630092 0x1261a38e66800f)) (q (w 0xcc71c83b906be 0xee40db8cb68097 0x85c02580d5193e 0xc005803304d6) (w 0x347ae80070012 0x2c35a800b0066 0x2c56e90628007 0xe52001d00f0006))) (q (q (w 0xc5fa400786e2 0x120c14182308007 0x260f983db03a6 0x1d82005c1850141) (w 0x33f4001404b9faa 0x1d3c02540038532 0x1360fe829e8097 0x8c2029c3a50889)) (q (w 0x9f2031c7c506a6 0x6140ca80bf018a 0xf4c20d81550912 0x120a032c28106a6) (w 0x37dc028406f832a 0xf4c0e38b8f20fe 0x2240d28a1e80a3 0x2c4044c1df03b2))))) (q (q (q (q (w 0xb5c755409389fe 0x170c51740958ec2 0x2b633880028143 0x2ba45558047131d) (w 0x1f3c0cf87351162 0x2be001838909e6 0x2d634484a90101 0x2fe00183890512)) (q (w 0x3a5a057c0af00ca 0xf4c6f0839d00fa 0x2bc0198c3f0512 0x1f6001815d0712) (w 0x7c2a28dd50f8d 0xe2461f84b10dda 0x57400fc003051e 0x1f603e84c7017e))) (q (q (w 0x2d200fc0bf003d 0x262057c0030712 0x11e204cc6110a8a 0xe240a9407d80fa) (w 0xa9c24240b58006 0x60c270849b0296 0xf6c08e81f3013e 0x117204fc0030b86)) (q (w 0x27c38784bd0546 0xc1c48c3f045e 0x228c1b9839c817f 0xf4c74b82a30e7a) (w 0xc1c48c3f0512 0x18cc2cc8466818b 0x48c1c48c3f0512 0x131c03e80c50006)))) (q (q (q (w 0x1a24003839c80fb 0x30fc1ea82890c66 0x1e00181230712 0x7e263807d003e) (w 0x7c03ec34f0005 0x3161448002803f 0xa063c6850005 0x12a400140cd8d06)) (q (w 0x36e371800281b3 0xa06ec6970005 0x1a2400140df84f2 0x3a661f800281c3) (w 0xa076cc990005 0x391400140f1978e 0x3d6713800281e7 0xa07bce7d0005))) (q (q (w 0x3a3c0014037806e 0x40e256800281fb 0xa085c4850005 0x4cc001410da086) (w 0x44e50a8002821f 0xa08bc1630005 0x91c0014125965e 0x3e0078002824f)) (q (w 0xa094c4f10005 0x1174001413187e6 0x4f616480028267 0xa09fc3c30005) (w 0x103400140a7814e 0x52e1c480028283 0xa0a6c4c90005 0x2b40ba41518bea)))))))) (q (q (q (q (q (q (q (w 0x5560bb800282a7 0xa0a1c1430005 0x2b43b941578c66 0x5862c0800282b7) (w 0xa0a2c1450005 0x66c001416385a2 0x59e258800282cb 0xa0b4c6ed0005)) (q (w 0x13f4001416b878a 0x5d6142800282df 0xa095c12b0005 0xa400140238046) (w 0x5de1ad80028053 0xa055c0ad0155 0x884001417b9eae 0x206040800282fb))) (q (q (w 0xa03cc0ad00f1 0x4ac1ca4003833e 0x7c56e84d0815b 0x28c15382bc803f) (w 0x7640fe81f900da 0x3a43e282d30346 0x59c08683530296 0x68c0eb4115822a)) (q (w 0x60e08680e082ff 0x173411787bf022d 0x54c1248394822f 0x52c074811502ce) (w 0x19fc3ef88bb164a 0x2ba47518e891f5e 0xa20a9c0531162 0x14c45881530c0a)))) (q (q (q (w 0xeec498402986be 0x2bc014405381de 0x68c2f64029803e 0x54e38782d30722) (w 0xa4130805301ad 0xa600f835f005e 0x97403680bd060d 0x1f140a9872309de)) (q (w 0xc0c18ef90a8a 0x25040a580e906a6 0x1b601480af146e 0x151c175900713c1) (w 0x5d4130814b0196 0xa600f802900da 0x3a5c0c182a302a5 0x11aa036c14b01d2))) (q (q (w 0x387c7dd83791f5e 0x2ba445d8ac11e2e 0x2f601787351162 0x2f44958e5700d9) (w 0x22bc56c804f003e 0xf8c01780530e6a 0x1b600f83810052 0x35e4a0800d13f5)) (q (w 0x14c0368d570e69 0x7c017802901ae 0xa8c1ca40298402 0x3a40b38115075e) (w 0x52c3df8061097a 0x45607281aa80db 0x12543eb85ed032e 0x60c2a280990c22))))) (q (q (q (q (w 0x1b6036814b01d2 0x2643088e350721 0x3a5c0c182a30a8a 0x1b41f1814b01d2) (w 0x2bc014801f0702 0x1aec077893080db 0x54e55288b10e6a 0x61e1308cb7005e)) (q (w 0x5e00b802309a1 0x9840a9804703f5 0x61c01689af005e 0x1d3c00f838100da) (w 0xa5425e81328047 0x200402a8ad9075a 0x250465b835f00e2 0x9840178023138a))) (q (q (w 0x1d3c0368029003e 0x8c0d38a1c8047 0x72014cb0b0047 0x3754056401d9e4a) (w 0x314094810d0a8a 0x1f4c016c14b01d2 0x27ac0b683ec80ab 0x3407c805b136a)) (q (w 0x16c5628bd880b7 0xbc39a88bb164a 0x14e222805300aa 0x1561c880e51019) (w 0x4cc07882a30132 0x30040a580e9005a 0x20340ff811480b7 0x39a404c806d8fae)))) (q (q (q (w 0x3442d82f703a6 0x36c25e805b0702 0x51c8838c0100c2 0x52c01480531f82) (w 0x340168032801b 0x1c3c07e813e8053 0x14e0a580e90a8a 0x4f4098801d0195)) (q (w 0x12e0e9804a803b 0x58407e849500d9 0x12c0748053003a 0x34544802901ae) (w 0x1f401185510296 0x7606d8512801b 0x5a011ccfd0019 0x360068023005a))) (q (q (w 0xe4407280e30405 0x1c8c0ca80a3045a 0x151403582a70546 0xd4c0c182c30576) (w 0x52c1ed80e902ea 0x18443114023801a 0x60c56f83948053 0x3a40ba816708d2)) (q (w 0x273405e402d8296 0x13c55589cb135a 0x22bc4588ad915d2 0x87a025c02f0e6a) (w 0x274451780d305a6 0x16dc30385a113d6 0x5d400181830096 0x8c016800d0296)))))) (q (q (q (q (q (w 0x14cc30f404f803e 0x2342f6809703ee 0x60c08b85450c22 0x52c0ba802d02d2) (w 0xe42029c00d0b9a 0x151456f8163021e 0x2c2c027805280b7 0xc0558272809f)) (q (w 0x34c48a85510296 0xb44f0802313f6 0x13c4e28a89003e 0xac4057402380a6) (w 0x27c23f84bd0266 0x341ed81f303da 0x5c406c8228805b 0x28451780e100b6))) (q (q (w 0x2b14096826101d6 0x2c9435d89b50b3e 0xb410c8605119e 0xbc006814b0006) (w 0xe0118185003e 0x2f640178d5b196d 0x98415a8181026a 0x12f40998295015e)) (q (w 0x176408e81f3013e 0x2ba016c00d07b6 0x26d42cf804f84c2 0x7c01686050d76) (w 0xe58580230006 0x4341b286a30199 0x1c3c391849506fa 0x52c07480af01be)))) (q (q (q (w 0x27ac62f89d0805b 0x1b6402585b70c0e 0xc585801f005a 0xb401140038046) (w 0x12f4153805c805b 0x52c1cb83b30a2e 0x1cc40c0404b801a 0x1c3c25e8133056a)) (q (w 0x32c116805d0222 0x12c05781cf01be 0x52c074800d07b6 0x14e62f89fa8097) (w 0x271401689e10096 0xe01180031512 0xf6c113828d00dd 0x8c0068241017e))) (q (q (w 0xc016801f0702 0x12e0278cb68007 0x2ab4464847115e1 0x176153814c809f) (w 0x12e027804b17b1 0x12c4e2805313c1 0xc016801f0046 0x5bc001c07d08f2)) (q (w 0x147c0d682a8803f 0x3a4004813d0116 0xc00f800d0296 0x16340a781aa8013) (w 0x16c10f8b13101a 0x8e2a185c30c2e 0xb61bd837d1525 0xb4012810d1cd9))))) (q (q (q (q (w 0x170c2a1810f1886 0x34001814b0046 0x15e409585fa804b 0x150c08780250246) (w 0x96006814b0b86 0xa8c387805502c1 0x3a401284bd0266 0x39a2025c0030296)) (q (w 0x4340a080db005a 0xa8c38781610096 0x12f40a580e90266 0x5ea012c003004a) (w 0x5ec1c8402d8242 0x185c6ea81610256 0x34091814b0a8a 0x3c06d80b48097))) (q (q (w 0x48c2b9801b0a8e 0x3e006804b021a 0x1e00680070049 0x16c5da808d02f1) (w 0x6e2e6817d0052 0x57a003c07d000d 0x27ec14a84390082 0x271400f80090266)) (q (w 0x8c25e8033005e 0xb424a89e10296 0x15140b0800d0c2e 0x4ea004c0070006) (w 0x1c001800901fa 0xc7f4800e8013 0x2400d400f800e 0xc006814b001e)))) (q (q (q (w 0x3464f800700b2 0x1e01f83108007 0x260aa86ff0215 0x5d41a9800702d5) (w 0x31409840078006 0x126c0a78180801b 0x47c0aa80690ba6 0x38411683950212)) (q (w 0x55c06282a70546 0x3e001814b0286 0xdcc01b83950251 0x3cc61a80f5018a) (w 0x332200dc41f07a6 0x1b14097401f8006 0x722011c9a9000e 0x1112012c137009a))) (q (q (w 0x7247a881f30202 0xa658585ad0bfa 0x1b1401481371615 0x11344588023000e) (w 0x2c2a011c5ad0f9e 0x22c45748029807a 0x8e01187cf089a 0x3e7c4c782f91351)) (q (w 0xa42d687c50812 0x22ec4588b2515d2 0x8e3e7844d0046 0x1bea014c1cf00b9) (w 0x22c455d85fd1b6e 0x8e011801e805b 0x5d436582450585 0xb4012404186a6))))))) (q (q (q (q (q (q (w 0x263430387351162 0x8c4dd88e3138e 0x8e00187cf0052 0x960e980470129) (w 0xc0128cf11991 0xe52011c0230fa6 0x3d45c78373006e 0x275a016c3d301da)) (q (w 0x1ca4585856b025e 0xc1fd86c50016 0x6e44934037801a 0xdc4dd89c71c46) (w 0xfec24e802d038e 0x3400780e10d8a 0x52c00583d3018a 0x2e6a016c0230006))) (q (q (w 0x1b142d685fd1a7e 0xde07080c7093a 0x8e011801b0059 0xb64588abb006d) (w 0x8c001800510b5 0x1ca40168734800b 0x16b40a5879f0272 0xe82016c00301aa)) (q (w 0x384285811b1e3e 0x6cc18040378296 0xdc79c80a706de 0x55c151839502aa) (w 0x3400183d50286 0xde0a580c501c2 0x1401180c5005a 0x68401080e6805b)))) (q (q (q (w 0x8613681450a96 0x3d1c1cf85351bb5 0x2a44259892906de 0x2aec35d89eb0002) (w 0x2f6c45d88b11582 0x5bc0f280d50b5a 0x52c06280e1093a 0x2cc3cf404b8006)) (q (w 0x1d3c1c080030096 0x12e011802d000a 0x3d1c4f58f9913a1 0x2b0455d85570a6a) (w 0x2f6c45d88b10d76 0x52c06a85ff0b5a 0x314094849d0006 0xd1c18689b4809b))) (q (q (w 0x5bc02689af042e 0xc06a85ff0b5a 0xb400280230096 0x8e03a82a4800b) (w 0xb601980030c82 0xb41ed822d0081 0x1452f85fd0f8a 0x1472016c0290006)) (q (w 0x3ccc1a480a921ce 0x193c0f48d0d011e 0x28dc2d5852917a6 0x2b1400c87db1126) (w 0x21fc44c8b250ffa 0xf436c807f119e 0x297c2fe8a1d122a 0x1061af846d0006))))) (q (q (q (q (w 0x41418985ab146d 0x17f44e28041005a 0x14019800314be 0x1060a88624805b) (w 0x2a22015c02b0e0d 0x3d52016c005005a 0x16bc07d88c90f16 0x12743a389410eb2)) (q (w 0x3844f0800f0d8a 0xf4c062800d00a2 0x17f40a5802d0016 0xc0028a5f1512) (w 0x20c24a809c8017 0x1042f481d5010e 0x3dea007c2cd0112 0x232413186630f16))) (q (q (w 0x387c01e859f1f76 0xb62fe831300ee 0x56c56c824b02bd 0x27840e885931186) (w 0xa40ba807b001e 0x2a242fe8a1d122a 0xc52f80011282 0x4140758ffd005e)) (q (w 0x28dc2d58313020e 0x2c4fd89c50bfa 0x1452f80331512 0x20a4016400f8006) (w 0x28dc2d5800f00fe 0x271450e89150066 0x2c4fd800314be 0x82007c0051512)))) (q (q (q (w 0x1c8c001811b055e 0xdc00740218296 0x2c4fd80011282 0x2e002800314be) (w 0x52c0a085090249 0xe2a007c7650006 0x504130849d162a 0x4640eb402d8262)) (q (w 0x4a4089807b007e 0x2b7c01280cb01ae 0x3c07e82d7034a 0x2c001814b03e2) (w 0x3e01480050066 0x52c0a08bbb0249 0x147201bc00b0006 0x98c06888930646))) (q (q (w 0x431c71e80190e0e 0x2c3455287af196e 0x209c414882d15b2 0x27ec21c8347151e) (w 0x278401b86c5004a 0x297c50e8915001e 0x14a44e2835f0006 0x5bc0028a370066)) (q (w 0x304430400f8016 0x32c094849d0abe 0xb407e814b15be 0x17fc51b85ab020a) (w 0xcc4e2835f001e 0x14005800314be 0x2e8405280728033 0x203c5868437032a)))))) (q (q (q (q (q (w 0x2a7c40087d70e22 0xd7c48a8f9f19ee 0xc52f81050bfe 0x16ac0b789e10066) (w 0x297c4e2800f146e 0x6400580050006 0x6402489fa8033 0xc52f816f001e)) (q (w 0x2c01989c506be 0x96c4fd400f800a 0x14001801b203a 0x6600783810016) (w 0x96007800b03ca 0x278421c8b45146d 0x644fd8413068e 0xc52f816f0036))) (q (q (w 0x3c0058005138a 0x1bd417d4005804a 0x714488892d11a6 0x11047a4802a8017) (w 0x2ec03b847b086e 0x1fc13488291132 0x3bc02f400f8172 0x282c48089d7126e)) (q (w 0x962d882fa8033 0x4c193820b0089 0x65406e8083060e 0x1f1419b8007032e) (w 0x9c001835302ea 0x1e00280470052 0x11c236800b0031 0x1c3e985d91616)))) (q (q (q (w 0x11c01480270006 0x166c17d400b800a 0x1aec47b8a01145e 0x13c1c380eb0396) (w 0x2c2c2ec83db1992 0x11c00580630fa6 0x2e00280290006 0xc009c6bb0135)) (q (w 0x832015c00b0033 0x1eec12584bb02e6 0xc432e8253107a 0x3eb48478e890c6a) (w 0x3c5c65b90c7158a 0x2b645608b2515d2 0xd7c45788bb1162 0x9d4105901a805b))) (q (q (w 0x28bc6a988250206 0xb45ed88170b2a 0x26d44f588f71402 0xb340ae800301aa) (w 0x11a401480270d76 0x1e2013c7d30f9e 0x26d447b89d11402 0x354013885b0d76)) (q (w 0x9e58580030fa6 0x23ac4f5835f0049 0x3a012c9af13ce 0xd1c36c88f71402) (w 0x16c43d6402d8d76 0xb447189b1136a 0x2c2c00180d5004a 0xac0ae87d3004e))))) (q (q (q (q (w 0x2e3e780050016 0x2e0c24e86c502d5 0x232430481050f12 0x23242c34025955a) (w 0x3e7c0128f9f155a 0x16c44da401f803e 0x7c00189bb05fe 0x2e3e9800b1616)) (q (w 0x384285808100c9 0x7e006814b018a 0x29a00cc00b0032 0xa8c1ca81551e3e) (w 0x641ea814302ae 0x31400680e10a16 0x2e00580030296 0x1d8200cc36f0041))) (q (q (w 0x3da010c71503a6 0x38d40b0402581be 0x11f409383910a9a 0x9473486130ec2) (w 0x4f402387d7032a 0x36c0c840258006 0x14012800a804f 0xb638a82708057)) (q (w 0x1c5c309863b145d 0x1aec04d901b102e 0x2f62018c0d5004e 0xc445d8b251f3e) (w 0xa400180d50fa6 0x184c12c4031805a 0x1f5c55b84d31cd2 0xac01380290062)))) (q (q (q (w 0x72015c0050016 0x761b78fc70c26 0x3140a5837102b1 0xde6ea81648063) (w 0x1f5c55b84d304b1 0xdc1ca80150c26 0xa400e82e30062 0x314006812901b6)) (q (w 0xac00d814b02de 0x3f0a005c0050016 0xec126400d803a 0x287a00ac6130c46) (w 0x17bc07f401b8426 0x9440c586450bda 0xfa41f58a370636 0x2b645868af51742))) (q (q (w 0x29ac40088090a92 0x1d1c0f78d731c9e 0x6140ca89e1014a 0x297c50e87d7086e) (w 0x27141af80050006 0x14bc50f401d8016 0x1400587d7032a 0x8f42f780298a76)) (q (w 0x11c4f080070db2 0xc32080050476 0x2c0198941003a 0x297c4a08a370072) (w 0x1e00580330006 0x2f5400480b102fd 0x324067800b07b6 0x82c29d87d7032a))))))))) (q (q (q (q (w 0x14ec06180050482 0x1400382410416 0x90400280288013 0x6c0048007000a) (w 0x1e002800b0012 0x297c08286090045 0x2a2401980070006 0x15a003c01f0016)) (q (w 0x1a8c0924009859a 0x1e44f080090037 0x287448a814b0066 0x44a08a89138a) (w 0xc52f800713f6 0x14105800b09c6 0x6402189e08013 0x4436c83470033))) (q (q (w 0x44a08a890012 0xc52f800713f6 0x19c01940098016 0x6c008401d922a) (w 0x52c2718009003a 0xc52f8001138a 0x2c544800713f6 0x6e16680928013)) (q (w 0x6c36c8347001d 0x1e44f08a1f0426 0x271450e89150066 0x25040bc80091512) (w 0x297c00389fb0002 0x26002800b0006 0x2a2436c80191281 0x40048011068e)))) (q (q (q (w 0x1c4fd800314be 0x3ce408940098016 0xdbc001814b018a 0x44e2801d1282) (w 0x27ec0018a5f0012 0xccc0058a89000e 0x4004801d0022 0x297c544800713f6)) (q (w 0x1e00589c50006 0x2dc55b817904b1 0xb404289fb0fae 0x2c00187150042) (w 0x260028007004e 0x14003802501ad 0xeba007c00b0066 0x200456c83a9052a))) (q (q (w 0x171c21b84bd1f3e 0x297c0a580150fae 0x2400280070006 0x2714019835f005e) (w 0x2c50f800f0016 0x260028007004e 0x73c29987170a75 0x184c3eb824d156e)) (q (w 0x44a08a1f004e 0x24048800d13f6 0x2c52f8007004e 0xd4000c003000a) (w 0x40bb80030026 0x5a000c00100b2 0x456e800119fa 0x292))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2599 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h52 h56 h58 h63 h64 h84 h100 h111 h117 h120 h122 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3563,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z748 71),(R Z4079 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,(R Z1497 u125 125),Z2343⟩,⟨⟨Z285,Z3760,Z285,Z285⟩,⟨(R u84 Z901 84),(R Z4157 u63 63),(R u84 Z901 84),(R u84 Z901 84)⟩,(R Z1654 u128 128),Z2586⟩,⟨⟨Z456,Z3921,Z456,Z456⟩,Z1117,(R u101 Z1932 101),(R u56 (R u52 Z2872 52) 56)⟩,⟨⟨Z593,Z4010,Z593,Z593⟩,Z1288,Z2194,Z3325⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3610,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z780,Z4099,Z780,Z780⟩,Z1540,Z2368⟩,⟨⟨(R u71 Z331 71),Z3833,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u84 Z945 84),Z1726,(R (R Z2641 u116 116) u123 123)⟩,⟨⟨Z481,Z3939,Z481,Z481⟩,(R u7 Z1146 7),(R u101 (R u71 Z1997 71) 101),(R u121 Z2944 121)⟩,⟨⟨Z631,Z4027,Z631,Z631⟩,(R Z1340 u122 122),Z2229,Z3382⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3658,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z803,Z4116,Z803,Z803⟩,Z1559,Z2404⟩,⟨⟨(R u71 Z363 71),Z3872,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R u84 Z1021 84) u116 116),Z1819,(R u37 Z2719 37)⟩,⟨⟨Z512,Z3957,Z512,Z512⟩,(R u56 Z1186 56),Z2086,(R (R (R Z3104 u116 116) u122 122) u128 128)⟩,⟨⟨Z680,Z4044,Z680,Z680⟩,(R Z1393 u123 123),Z2252,Z3433⟩⟩,⟨⟨⟨Z159,Z3715,Z159,Z159⟩,⟨Z864,Z4138,Z864,Z864⟩,Z1594,(R (R Z2486 u111 111) u128 128)⟩,⟨⟨(R u65 Z424 65),Z3904,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1072 u69 69) u117 117),(R u101 Z1890 101),Z2773⟩,⟨⟨Z548,Z3974,Z548,Z548⟩,(R u57 Z1242 57),Z2145,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z705,Z4062,Z705,Z705⟩,(R u84 Z1440 84),(R u37 Z2291 37),Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3569,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z761,Z4084,Z761,Z761⟩,Z1528,Z2348⟩,⟨⟨Z293,Z3776,Z293,Z293⟩,⟨(R u84 Z905 84),Z4165,(R u84 Z905 84),(R u84 Z905 84)⟩,(R Z1658 u128 128),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z462,Z3925,Z462,Z462⟩,Z1124,(R u101 Z1936 101),(R u57 Z2919 57)⟩,⟨⟨Z598,Z4015,Z598,Z598⟩,(R (R Z1312 u28 28) u58 58),Z2205,Z3333⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3615,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z788,(R Z4103 u100 100),Z788,Z788⟩,Z1544,Z2372⟩,⟨⟨(R u7 Z336 7),Z3841,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u84 Z952 84),Z1755,(R u56 (R u52 Z2648 52) 56)⟩,⟨⟨Z485,Z3944,Z485,Z485⟩,(R u71 Z1158 71),(R u56 Z2028 56),(R u57 Z3003 57)⟩,⟨⟨Z644,Z4032,Z644,Z644⟩,(R Z1363 u28 28),Z2233,Z3388⟩⟩,⟨⟨⟨Z88,Z3666,Z88,Z88⟩,⟨Z811,Z4120,Z811,Z811⟩,Z1580,Z2435⟩,⟨⟨(R u71 Z367 71),Z3876,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1027,(R u52 Z1830 52),(R u56 Z2755 56)⟩,⟨⟨Z522,Z3962,Z522,Z522⟩,(R u56 Z1198 56),(R u121 Z2102 121),(R u57 Z3123 57)⟩,⟨⟨Z688,(R Z4049 u63 63),Z688,Z688⟩,Z1426,Z2259,Z3443⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3724,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z881,Z4142,Z881,Z881⟩,Z1600,(R u57 Z2506 57)⟩,⟨⟨Z436,Z3908,Z436,Z436⟩,Z1080,(R (R u101 (R Z1904 u69 69) 101) u117 117),Z2799⟩,⟨⟨Z557,(R Z3979 u63 63),Z557,Z557⟩,(R u57 Z1250 57),Z2158,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u7 Z714 7),Z4066,(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1469 u30 30),(R u101 Z2311 101),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z770,Z4088,Z770,Z770⟩,Z1532,Z2356⟩,⟨⟨(R u7 Z314 7),Z3801,(R u7 Z314 7),(R u7 Z314 7)⟩,Z909,(R u37 (R u1 Z1677 1) 37),(R u52 Z2599 52)⟩,⟨⟨Z470,Z3929,Z470,Z470⟩,Z1128,(R u101 Z1940 101),(R u57 Z2924 57)⟩,⟨⟨Z609,Z4019,Z609,Z609⟩,Z1317,(R (R Z2221 u111 111) u123 123),Z3351⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3619,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z795,(R Z4107 u100 100),Z795,Z795⟩,Z1548,Z2376⟩,⟨⟨(R u7 Z340 7),Z3859,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u84 Z997 84),(R Z1759 u100 100),(R u56 (R u52 Z2653 52) 56)⟩,⟨⟨Z490,(R Z3948 u100 100),Z490,Z490⟩,(R u71 Z1167 71),(R (R Z2058 u100 100) u120 120),(R Z3024 u63 63)⟩,⟨⟨(R Z651 u69 69),Z4036,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1372,Z2237,Z3412⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3690,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u1 Z823 1),Z4129,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1584,(R Z2458 u64 64)⟩,⟨⟨Z386,Z3881,Z386,Z386⟩,Z1038,(R u37 Z1875 37),(R u56 Z2764 56)⟩,⟨⟨Z529,Z3966,Z529,Z529⟩,(R u84 Z1213 84),Z2117,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z697,(R Z4053 u100 100),Z697,Z697⟩,Z1430,Z2268,Z3452⟩⟩,⟨⟨⟨Z259,Z3746,Z259,Z259⟩,⟨(R Z887 u20 20),Z4147,(R Z887 u20 20),(R Z887 u20 20)⟩,(R (R Z1627 u28 28) u30 30),Z2541⟩,⟨⟨Z444,Z3912,Z444,Z444⟩,(R Z1100 u30 30),(R u37 Z1908 37),Z2806⟩,⟨⟨(R Z569 u28 28),Z4002,(R Z569 u28 28),(R Z569 u28 28)⟩,(R u121 Z1270 121),(R Z2167 u122 122),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨(R u7 Z722 7),Z4070,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1474,Z2330,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3591,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z775,Z4092,Z775,Z775⟩,Z1536,Z2362⟩,⟨⟨(R u71 Z321 71),Z3827,(R u71 Z321 71),(R u71 Z321 71)⟩,Z932,(R u101 (R u65 Z1703 65) 101),Z2620⟩,⟨⟨Z477,Z3935,Z477,Z477⟩,(R u7 Z1137 7),(R u37 (R u7 Z1971 7) 37),(R u57 Z2928 57)⟩,⟨⟨(R Z625 u5 5),Z4023,(R Z625 u5 5),(R Z625 u5 5)⟩,(R Z1336 u122 122),Z2225,Z3372⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z799,(R Z4112 u100 100),Z799,Z799⟩,Z1554,Z2380⟩,⟨⟨(R u7 Z344 7),Z3863,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u84 Z1017 84),Z1773,(R u52 Z2661 52)⟩,⟨⟨Z499,Z3952,Z499,Z499⟩,(R u71 Z1174 71),(R u57 Z2070 57),(R (R (R (R Z3100 u116 116) u122 122) u123 123) u128 128)⟩,⟨⟨(R Z673 u30 30),Z4040,(R Z673 u30 30),(R Z673 u30 30)⟩,(R Z1389 u123 123),Z2241,Z3424⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3708,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z849 65),Z4133,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1589,Z2476⟩,⟨⟨(R u1 Z398 1),Z3898,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1050,(R u37 Z1883 37),(R u56 Z2768 56)⟩,⟨⟨Z544,Z3970,Z544,Z544⟩,(R u84 Z1225 84),(R Z2140 u58 58),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z701,Z4057,Z701,Z701⟩,Z1436,(R Z2275 u100 100),Z3469⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3754,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u84 Z894 84),(R Z4152 u63 63),(R u84 Z894 84),(R u84 Z894 84)⟩,(R (R Z1631 u28 28) u64 64),(R u52 Z2553 52)⟩,⟨⟨Z452,(R Z3916 u100 100),Z452,Z452⟩,Z1107,(R u37 Z1912 37),Z2850⟩,⟨⟨Z573,Z4006,Z573,Z573⟩,(R u121 Z1277 121),Z2189,Z3321⟩,⟨⟨(R u71 Z736 71),Z4074,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1490,Z2339,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3564,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z754 u111 111),(R Z4080 u100 100),(R Z754 u111 111),(R Z754 u111 111)⟩,(R Z1498 u125 125),Z2344⟩,⟨⟨Z287,Z3762,Z287,Z287⟩,⟨(R u84 Z902 84),Z4159,(R u84 Z902 84),(R u84 Z902 84)⟩,(R Z1655 u128 128),(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z457,Z3922,Z457,Z457⟩,Z1120,(R u101 Z1933 101),(R u56 Z2875 56)⟩,⟨⟨Z595,Z4011,Z595,Z595⟩,Z1296,Z2195,Z3327⟩⟩,⟨⟨⟨Z35,Z3612,Z35,Z35⟩,⟨Z782,Z4100,Z782,Z782⟩,Z1541,Z2369⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3835,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u84 Z947 84),Z1727,(R (R Z2642 u116 116) u123 123)⟩,⟨⟨Z482,Z3941,Z482,Z482⟩,(R u7 Z1148 7),(R u101 (R u71 Z2000 71) 101),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z632,Z4028,Z632,Z632⟩,Z1341,Z2230,Z3384⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3661,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z804,Z4117,Z804,Z804⟩,Z1564,(R Z2406 u63 63)⟩,⟨⟨(R u71 Z364 71),Z3873,(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R u84 Z1022 84) u116 116),Z1822,Z2722⟩,⟨⟨Z514,Z3958,Z514,Z514⟩,(R u56 Z1191 56),(R u121 Z2093 121),(R u57 Z3110 57)⟩,⟨⟨Z682,Z4045,Z682,Z682⟩,(R u84 Z1422 84),Z2253,Z3434⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3716,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z869,(R Z4139 u63 63),Z869,Z869⟩,Z1595,(R Z2487 u128 128)⟩,⟨⟨(R u65 Z427 65),Z3905,(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R Z1073 u69 69) u117 117),(R u101 Z1891 101),Z2796⟩,⟨⟨Z550,Z3975,Z550,Z550⟩,(R u57 Z1244 57),Z2152,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u7 Z707 7),Z4063,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1443,(R u37 Z2294 37),Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3570,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z764,Z4085,Z764,Z764⟩,Z1529,Z2349⟩,⟨⟨(R Z298 u69 69),Z3778,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u84 Z906 84),(R Z4166 u63 63),(R u84 Z906 84),(R u84 Z906 84)⟩,Z1659,(R Z2592 u122 122)⟩,⟨⟨Z465,Z3926,Z465,Z465⟩,Z1125,(R u101 Z1937 101),(R u57 Z2921 57)⟩,⟨⟨Z599,(R Z4016 u63 63),Z599,Z599⟩,(R (R Z1313 u30 30) u58 58),(R (R Z2217 u111 111) u123 123),Z3337⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3616,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z790,(R Z4104 u100 100),Z790,Z790⟩,Z1545,Z2373⟩,⟨⟨(R u7 Z337 7),Z3853,(R u7 Z337 7),(R u7 Z337 7)⟩,Z956,Z1756,(R u52 Z2649 52)⟩,⟨⟨Z486,Z3945,Z486,Z486⟩,(R u71 Z1161 71),(R u56 Z2031 56),(R u57 Z3013 57)⟩,⟨⟨(R Z646 u69 69),(R Z4033 u63 63),(R Z646 u69 69),(R Z646 u69 69)⟩,(R Z1364 u28 28),Z2234,Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3668,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z814 1),Z4126,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1581,Z2439⟩,⟨⟨(R u71 Z368 71),Z3877,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1028,Z1831,Z2758⟩,⟨⟨Z523,Z3963,Z523,Z523⟩,(R u56 Z1202 56),(R u121 Z2106 121),(R u57 Z3124 57)⟩,⟨⟨Z690,Z4050,Z690,Z690⟩,Z1427,Z2261,Z3445⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3739,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z882,Z4144,Z882,Z882⟩,Z1603,(R u121 Z2516 121)⟩,⟨⟨Z440,Z3909,Z440,Z440⟩,Z1083,Z1905,(R (R Z2800 u117 117) u120 120)⟩,⟨⟨Z559,Z3999,Z559,Z559⟩,(R u57 Z1251 57),Z2161,(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨(R u7 Z716 7),(R Z4067 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1470 u30 30),(R u101 Z2320 101),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3578,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z771,Z4089,Z771,Z771⟩,Z1533,Z2358⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3821,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z910,(R u37 (R u1 Z1678 1) 37),(R u52 Z2601 52)⟩,⟨⟨Z472,Z3930,Z472,Z472⟩,Z1129,Z1957,(R u57 Z2925 57)⟩,⟨⟨Z618,Z4020,Z618,Z618⟩,Z1320,(R (R Z2222 u111 111) u123 123),Z3352⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3620,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z796,(R Z4108 u100 100),Z796,Z796⟩,Z1550,Z2377⟩,⟨⟨(R u7 Z341 7),Z3860,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u84 Z998 84),(R Z1760 u100 100),(R u52 Z2655 52)⟩,⟨⟨Z491,Z3949,Z491,Z491⟩,(R u71 Z1169 71),(R (R Z2060 u100 100) u120 120),Z3052⟩,⟨⟨Z652,Z4037,Z652,Z652⟩,Z1373,Z2238,Z3413⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3691,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u1 Z830 1),(R Z4130 u63 63),(R u1 Z830 1),(R u1 Z830 1)⟩,Z1585,(R Z2460 u64 64)⟩,⟨⟨Z387,Z3895,Z387,Z387⟩,(R Z1044 u5 5),(R u37 Z1876 37),(R u56 Z2765 56)⟩,⟨⟨Z535,Z3967,Z535,Z535⟩,(R u84 Z1219 84),Z2124,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z698,Z4054,Z698,Z698⟩,(R u84 Z1431 84),(R Z2270 u100 100),Z3454⟩⟩,⟨⟨⟨Z261,Z3750,Z261,Z261⟩,⟨(R Z888 u20 20),Z4148,(R Z888 u20 20),(R Z888 u20 20)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u52 Z2544 52)⟩,⟨⟨Z446,Z3913,Z446,Z446⟩,(R Z1102 u30 30),(R u37 Z1909 37),(R u56 Z2807 56)⟩,⟨⟨(R Z570 u28 28),Z4003,(R Z570 u28 28),(R Z570 u28 28)⟩,(R u121 Z1271 121),(R Z2168 u122 122),Z3317⟩,⟨⟨(R u7 Z723 7),Z4071,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1476,Z2332,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3593,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z777,Z4094,Z777,Z777⟩,Z1537,Z2365⟩,⟨⟨(R u71 Z327 71),Z3828,(R u71 Z327 71),(R u71 Z327 71)⟩,Z935,(R u101 (R u65 Z1704 65) 101),Z2632⟩,⟨⟨Z478,Z3936,Z478,Z478⟩,(R u7 Z1141 7),(R u37 (R u7 Z1973 7) 37),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z626,Z4024,Z626,Z626⟩,(R Z1337 u122 122),Z2226,Z3373⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3641,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z800,(R (R Z4113 u63 63) u100 100),Z800,Z800⟩,Z1555,Z2381⟩,⟨⟨Z360,Z3864,Z360,Z360⟩,(R (R u84 Z1018 84) u116 116),Z1788,(R u56 (R u52 Z2664 52) 56)⟩,⟨⟨Z500,Z3953,Z500,Z500⟩,(R u71 Z1175 71),(R u57 Z2074 57),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨(R Z675 u30 30),Z4041,(R Z675 u30 30),(R Z675 u30 30)⟩,(R Z1390 u123 123),Z2242,Z3425⟩⟩,⟨⟨⟨Z141,Z3710,Z141,Z141⟩,⟨(R u65 Z851 65),Z4134,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1590,(R (R Z2482 u111 111) u128 128)⟩,⟨⟨Z410,Z3901,Z410,Z410⟩,Z1051,(R u37 Z1885 37),(R u56 Z2769 56)⟩,⟨⟨Z545,Z3971,Z545,Z545⟩,(R Z1232 u120 120),(R Z2141 u58 58),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z702,Z4058,Z702,Z702⟩,(R u84 Z1437 84),Z2276,Z3471⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3756,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z895,Z4153,Z895,Z895⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2560⟩,⟨⟨Z453,Z3918,Z453,Z453⟩,Z1108,(R u37 Z1913 37),(R (R Z2855 u117 117) u120 120)⟩,⟨⟨Z574,Z4007,Z574,Z574⟩,(R u121 Z1279 121),Z2191,Z3322⟩,⟨⟨(R u71 Z739 71),Z4076,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1494,Z2340,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3566,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z758,Z4082,Z758,Z758⟩,(R Z1499 u125 125),Z2345⟩,⟨⟨Z288,Z3763,Z288,Z288⟩,⟨(R u84 Z903 84),Z4160,(R u84 Z903 84),(R u84 Z903 84)⟩,(R Z1656 u128 128),(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z459,Z3923,Z459,Z459⟩,Z1122,(R u101 Z1934 101),(R u56 (R u52 Z2878 52) 56)⟩,⟨⟨Z596,Z4012,Z596,Z596⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2198,Z3328⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z785,(R Z4101 u63 63),Z785,Z785⟩,Z1542,Z2370⟩,⟨⟨Z334,Z3837,Z334,Z334⟩,(R u84 Z948 84),Z1729,(R (R Z2644 u116 116) u123 123)⟩,⟨⟨Z483,Z3942,Z483,Z483⟩,(R u7 Z1149 7),Z2011,(R u57 Z3001 57)⟩,⟨⟨Z635,Z4029,Z635,Z635⟩,Z1360,Z2231,Z3385⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3663,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z805,Z4118,Z805,Z805⟩,Z1565,(R Z2407 u63 63)⟩,⟨⟨(R u71 Z365 71),Z3874,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1023,(R u52 Z1824 52),Z2753⟩,⟨⟨Z515,(R Z3959 u63 63),Z515,Z515⟩,Z1196,(R u121 Z2096 121),(R u57 Z3111 57)⟩,⟨⟨Z685,Z4047,Z685,Z685⟩,Z1424,Z2255,Z3437⟩⟩,⟨⟨⟨Z178,Z3718,Z178,Z178⟩,⟨Z871,Z4140,Z871,Z871⟩,Z1597,Z2488⟩,⟨⟨(R u65 Z430 65),Z3906,(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R Z1075 u69 69) u117 117),(R u101 Z1895 101),Z2797⟩,⟨⟨Z551,Z3977,Z551,Z551⟩,(R u57 Z1245 57),Z2154,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u7 Z710 7),(R Z4064 u63 63),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1447,Z2299,Z3500⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3572,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z765,Z4086,Z765,Z765⟩,Z1530,Z2351⟩,⟨⟨(R u7 Z304 7),Z3780,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z907,(R Z4167 u63 63),Z907,Z907⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z467,Z3927,Z467,Z467⟩,Z1126,(R u101 Z1938 101),(R u57 Z2922 57)⟩,⟨⟨Z602,Z4017,Z602,Z602⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z2219 u111 111) u123 123),Z3339⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3617,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z791,(R Z4105 u100 100),Z791,Z791⟩,Z1546,Z2374⟩,⟨⟨(R u7 Z338 7),Z3854,(R u7 Z338 7),(R u7 Z338 7)⟩,Z961,Z1757,(R u52 Z2650 52)⟩,⟨⟨Z487,Z3946,Z487,Z487⟩,(R u71 Z1163 71),Z2033,(R u57 Z3014 57)⟩,⟨⟨(R Z647 u69 69),Z4034,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1365 u28 28),Z2235,Z3395⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3670,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z817 1),Z4127,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1582,Z2444⟩,⟨⟨(R u71 Z369 71),Z3878,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1030,(R u52 Z1834 52),Z2760⟩,⟨⟨Z525,Z3964,Z525,Z525⟩,(R u84 Z1209 84),(R u121 Z2109 121),(R Z3129 u63 63)⟩,⟨⟨Z694,Z4051,Z694,Z694⟩,(R u84 Z1428 84),Z2262,Z3446⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3742,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z883,Z4145,Z883,Z883⟩,Z1606,(R u121 Z2523 121)⟩,⟨⟨Z441,Z3910,Z441,Z441⟩,(R Z1097 u30 30),(R u37 Z1906 37),(R (R Z2802 u117 117) u120 120)⟩,⟨⟨Z561,Z4000,Z561,Z561⟩,(R u121 Z1265 121),(R Z2164 u122 122),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩,⟨⟨(R u7 Z719 7),Z4068,(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1471 u30 30),(R (R Z2325 u111 111) u125 125),Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3579,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z772,Z4090,Z772,Z772⟩,Z1534,Z2359⟩,⟨⟨(R u71 Z319 71),Z3823,(R u71 Z319 71),(R u71 Z319 71)⟩,Z917,(R u101 (R u65 Z1692 65) 101),(R u52 Z2604 52)⟩,⟨⟨Z473,Z3933,Z473,Z473⟩,(R u7 Z1132 7),Z1958,(R u57 Z2926 57)⟩,⟨⟨(R Z621 u5 5),Z4021,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1322,Z2223,Z3353⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3632,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z797,(R Z4109 u100 100),Z797,Z797⟩,Z1551,Z2378⟩,⟨⟨(R u7 Z342 7),Z3861,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u84 Z999 84),(R Z1761 u100 100),(R u56 (R u52 Z2658 52) 56)⟩,⟨⟨Z493,Z3950,Z493,Z493⟩,(R u71 Z1171 71),Z2064,(R (R (R Z3075 u28 28) u58 58) u64 64)⟩,⟨⟨Z659,(R Z4038 u100 100),Z659,Z659⟩,Z1378,Z2239,Z3415⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3701,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z840 65),(R Z4131 u63 63),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1586,(R Z2461 u64 64)⟩,⟨⟨(R u1 Z389 1),Z3896,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1046 u5 5),(R u37 Z1880 37),(R u56 Z2766 56)⟩,⟨⟨Z540,(R Z3968 u100 100),Z540,Z540⟩,(R u84 Z1220 84),Z2128,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z699,Z4055,Z699,Z699⟩,(R u84 Z1434 84),(R Z2271 u100 100),Z3456⟩⟩,⟨⟨⟨Z263,Z3752,Z263,Z263⟩,⟨(R u84 Z891 84),Z4150,(R u84 Z891 84),(R u84 Z891 84)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2548⟩,⟨⟨Z450,Z3914,Z450,Z450⟩,Z1103,(R u37 Z1910 37),(R u56 Z2810 56)⟩,⟨⟨(R Z571 u28 28),Z4004,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u121 Z1274 121),(R Z2169 u122 122),Z3318⟩,⟨⟨(R u7 Z725 7),Z4072,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1485,Z2333,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3596,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z778,Z4097,Z778,Z778⟩,Z1538,Z2366⟩,⟨⟨(R u71 Z328 71),Z3829,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z940 u20 20),Z1712,Z2636⟩,⟨⟨Z479,(R Z3937 u63 63),Z479,Z479⟩,(R u7 Z1143 7),(R u37 (R u7 Z1974 7) 37),(R u121 Z2942 121)⟩,⟨⟨Z628,Z4025,Z628,Z628⟩,(R Z1338 u122 122),Z2227,Z3375⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3645,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z801,Z4114,Z801,Z801⟩,Z1556,Z2383⟩,⟨⟨(R u71 Z361 71),Z3866,(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R u84 Z1019 84) u116 116),(R Z1813 u100 100),(R u37 Z2710 37)⟩,⟨⟨Z503,Z3954,Z503,Z503⟩,Z1182,(R u57 Z2076 57),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨(R Z678 u30 30),Z4042,(R Z678 u30 30),(R Z678 u30 30)⟩,(R Z1391 u123 123),Z2243,Z3427⟩⟩,⟨⟨⟨Z152,Z3712,Z152,Z152⟩,⟨(R u65 Z854 65),Z4135,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1591,(R (R Z2484 u111 111) u128 128)⟩,⟨⟨(R u65 Z415 65),Z3902,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1054,(R u37 (R Z1888 u5 5) 37),Z2770⟩,⟨⟨Z546,Z3972,Z546,Z546⟩,Z1235,(R Z2142 u58 58),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z703,Z4059,Z703,Z703⟩,(R u84 Z1438 84),(R u37 Z2278 37),Z3472⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3757,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z897,Z4155,Z897,Z897⟩,Z1633,(R Z2566 u58 58)⟩,⟨⟨Z454,Z3919,Z454,Z454⟩,Z1109,(R u37 Z1914 37),(R (R Z2856 u117 117) u120 120)⟩,⟨⟨Z577,Z4008,Z577,Z577⟩,(R u121 Z1280 121),Z2192,Z3323⟩,⟨⟨(R u71 Z742 71),Z4077,(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z1495 u125 125),Z2341,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3568,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z759,Z4083,Z759,Z759⟩,Z1527,Z2346⟩,⟨⟨Z290,Z3764,Z290,Z290⟩,⟨(R u84 Z904 84),(R Z4161 u63 63),(R u84 Z904 84),(R u84 Z904 84)⟩,(R Z1657 u128 128),(R Z2590 u116 116)⟩,⟨⟨Z460,Z3924,Z460,Z460⟩,Z1123,(R u101 Z1935 101),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z597,Z4014,Z597,Z597⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2200,Z3331⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3614,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z787,(R Z4102 u63 63),Z787,Z787⟩,Z1543,Z2371⟩,⟨⟨(R u7 Z335 7),Z3840,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u84 Z950 84),Z1735,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z484,Z3943,Z484,Z484⟩,Z1151,(R u56 Z2025 56),(R u57 Z3002 57)⟩,⟨⟨Z641,Z4031,Z641,Z641⟩,(R Z1362 u28 28),Z2232,Z3386⟩⟩,⟨⟨⟨Z87,Z3665,Z87,Z87⟩,⟨Z809,Z4119,Z809,Z809⟩,(R Z1579 u63 63),(R Z2408 u63 63)⟩,⟨⟨(R u71 Z366 71),Z3875,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1025,(R u52 Z1828 52),(R u56 Z2754 56)⟩,⟨⟨Z519,Z3961,Z519,Z519⟩,(R u56 Z1197 56),(R u121 Z2100 121),(R u57 Z3112 57)⟩,⟨⟨Z687,Z4048,Z687,Z687⟩,(R u84 Z1425 84),Z2256,Z3439⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3722,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z873,Z4141,Z873,Z873⟩,Z1598,(R u57 Z2493 57)⟩,⟨⟨(R u65 Z431 65),Z3907,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1076,(R u101 Z1898 101),Z2798⟩,⟨⟨Z553,Z3978,Z553,Z553⟩,(R u57 Z1248 57),Z2156,(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨(R u7 Z713 7),Z4065,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1468 u30 30),(R u101 Z2307 101),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3574,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z768,Z4087,Z768,Z768⟩,Z1531,Z2353⟩,⟨⟨(R u7 Z305 7),Z3784,(R u7 Z305 7),(R u7 Z305 7)⟩,Z908,(R u37 (R u1 Z1672 1) 37),Z2594⟩,⟨⟨Z469,Z3928,Z469,Z469⟩,Z1127,(R u101 Z1939 101),(R u57 Z2923 57)⟩,⟨⟨Z605,Z4018,Z605,Z605⟩,Z1315,(R Z2220 u123 123),Z3341⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3618,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z794,(R Z4106 u100 100),Z794,Z794⟩,Z1547,Z2375⟩,⟨⟨(R u7 Z339 7),Z3858,(R u7 Z339 7),(R u7 Z339 7)⟩,Z969,Z1758,(R u56 (R u52 Z2652 52) 56)⟩,⟨⟨Z488,Z3947,Z488,Z488⟩,(R u71 Z1165 71),Z2052,(R u57 Z3015 57)⟩,⟨⟨(R Z649 u69 69),Z4035,(R Z649 u69 69),(R Z649 u69 69)⟩,(R Z1366 u28 28),Z2236,Z3401⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3689,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z821 1),Z4128,(R u1 Z821 1),(R u1 Z821 1)⟩,Z1583,(R Z2456 u64 64)⟩,⟨⟨(R u71 Z370 71),Z3879,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1032,Z1840,Z2762⟩,⟨⟨Z526,Z3965,Z526,Z526⟩,Z1210,Z2112,Z3158⟩,⟨⟨Z696,Z4052,Z696,Z696⟩,(R u84 Z1429 84),Z2265,Z3449⟩⟩,⟨⟨⟨Z247,Z3745,Z247,Z247⟩,⟨Z884,(R Z4146 u63 63),Z884,Z884⟩,Z1614,(R u121 Z2529 121)⟩,⟨⟨Z443,Z3911,Z443,Z443⟩,(R Z1098 u30 30),(R u37 Z1907 37),(R (R Z2803 u117 117) u120 120)⟩,⟨⟨(R Z567 u28 28),Z4001,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u121 Z1268 121),(R Z2166 u122 122),(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨⟨(R u7 Z720 7),Z4069,(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1472 u30 30),Z2329,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3589,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z774,Z4091,Z774,Z774⟩,Z1535,Z2361⟩,⟨⟨(R u71 Z320 71),Z3824,(R u71 Z320 71),(R u71 Z320 71)⟩,Z928,(R u101 (R u65 Z1698 65) 101),Z2610⟩,⟨⟨Z476,Z3934,Z476,Z476⟩,(R u7 Z1135 7),(R u37 (R u7 Z1962 7) 37),(R u57 Z2927 57)⟩,⟨⟨(R Z623 u5 5),(R Z4022 u100 100),(R Z623 u5 5),(R Z623 u5 5)⟩,Z1328,Z2224,Z3359⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3633,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z798,(R Z4111 u100 100),Z798,Z798⟩,Z1553,Z2379⟩,⟨⟨(R u7 Z343 7),Z3862,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u84 Z1002 84),Z1765,(R u56 (R u52 Z2659 52) 56)⟩,⟨⟨Z496,Z3951,Z496,Z496⟩,(R u71 Z1172 71),(R u57 Z2067 57),(R (R (R (R Z3099 u116 116) u122 122) u123 123) u128 128)⟩,⟨⟨Z670,Z4039,Z670,Z670⟩,Z1381,Z2240,Z3422⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3707,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z843 65),Z4132,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1588,Z2472⟩,⟨⟨(R u1 Z392 1),Z3897,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1049 u5 5),(R u37 Z1882 37),(R u56 Z2767 56)⟩,⟨⟨Z541,Z3969,Z541,Z541⟩,Z1222,(R Z2138 u58 58),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z700,Z4056,Z700,Z700⟩,(R u84 Z1435 84),(R Z2274 u100 100),Z3458⟩⟩,⟨⟨⟨Z264,Z3753,Z264,Z264⟩,⟨(R u84 Z892 84),Z4151,(R u84 Z892 84),(R u84 Z892 84)⟩,(R (R Z1630 u30 30) u64 64),Z2551⟩,⟨⟨Z451,(R Z3915 u100 100),Z451,Z451⟩,Z1105,(R u37 Z1911 37),(R Z2832 u63 63)⟩,⟨⟨(R Z572 u28 28),(R Z4005 u100 100),(R Z572 u28 28),(R Z572 u28 28)⟩,(R u121 Z1276 121),Z2170,Z3319⟩,⟨⟨(R u71 Z733 71),Z4073,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1487,Z2335,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3609,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z779,Z4098,Z779,Z779⟩,Z1539,Z2367⟩,⟨⟨(R u71 Z330 71),Z3830,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u84 Z944 84),Z1723,Z2639⟩,⟨⟨Z480,(R Z3938 u63 63),Z480,Z480⟩,(R u7 Z1145 7),(R u101 (R u71 Z1988 71) 101),(R u121 Z2943 121)⟩,⟨⟨Z629,Z4026,Z629,Z629⟩,(R Z1339 u122 122),Z2228,Z3380⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3654,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z802,Z4115,Z802,Z802⟩,Z1558,Z2389⟩,⟨⟨(R u71 Z362 71),Z3868,(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R u84 Z1020 84) u116 116),(R Z1814 u100 100),(R u37 Z2716 37)⟩,⟨⟨Z509,Z3955,Z509,Z509⟩,Z1184,(R u57 Z2080 57),(R (R (R Z3103 u116 116) u123 123) u128 128)⟩,⟨⟨Z679,Z4043,Z679,Z679⟩,(R Z1392 u123 123),Z2250,Z3432⟩⟩,⟨⟨⟨Z156,Z3713,Z156,Z156⟩,⟨Z859,Z4137,Z859,Z859⟩,Z1592,(R (R Z2485 u111 111) u128 128)⟩,⟨⟨(R u65 Z418 65),Z3903,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1060,(R u101 Z1889 101),Z2771⟩,⟨⟨Z547,Z3973,Z547,Z547⟩,(R u57 Z1239 57),(R Z2143 u58 58),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z704,Z4060,Z704,Z704⟩,Z1439,(R u37 Z2285 37),Z3488⟩⟩,⟨⟨⟨Z284,Z3759,Z284,Z284⟩,⟨Z899,Z4156,Z899,Z899⟩,Z1653,Z2573⟩,⟨⟨Z455,Z3920,Z455,Z455⟩,Z1112,(R u37 Z1915 37),(R u56 Z2869 56)⟩,⟨⟨Z583,Z4009,Z583,Z583⟩,Z1282,Z2193,Z3324⟩,⟨⟨(R u71 Z745 71),(R Z4078 u63 63),(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1496 u125 125),Z2342,Z3540⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
