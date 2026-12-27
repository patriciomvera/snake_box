import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2478430 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3424615) (lf 286725) (lf 286725)) (lf 15369347237) (lf 1712209) (lf 132507057823917)) (node (node (lf 1695889) (lf 15301927012) (lf 1695889) (lf 1695889)) (lf 62125695688745) (lf 53332287234073) (lf 17249018073)) (node (node (lf 86871620378758) (lf 1409091) (lf 86871620378758) (lf 86871620378758)) (lf 4228341807) (lf 6510338139) (lf 3490053)) (node (node (lf 14966595743) (lf 125357748158536) (lf 14966595743) (lf 14966595743)) (lf 927851487757353094) (lf 127558852591782) (lf 3195197))) (node (node (node (lf 4630585349) (lf 3506545) (lf 4630585349) (lf 4630585349)) (lf 22542605918217) (lf 132505178579089) (lf 69826438324327)) (node (node (lf 10805715085) (lf 10201096216) (lf 10805715085) (lf 10805715085)) (lf 132503030833297) (lf 6241869851) (lf 1711436585663037500)) (node (node (lf 10805780617) (lf 109963645616186) (lf 10805780617) (lf 10805780617)) (lf 1144019871287591070) (lf 53332555735073) (lf 3358995)) (node (node (lf 53330676293657) (lf 2031695) (lf 53330676293657) (lf 53330676293657)) (lf 8560262142083443769540) (lf 128108608659625) (lf 3342663))) (node (node (node (lf 581639) (lf 3506557) (lf 581639) (lf 581639)) (lf 102816082665643) (lf 102762974726248130400632900) (lf 62129856946281)) (node (node (lf 10403094675) (lf 105563585773596) (lf 10403094675) (lf 10403094675)) (lf 170428463366166) (lf 53332555767885) (lf 141304359002305)) (node (node (lf 1286173) (lf 116561118134336) (lf 1286173) (lf 1286173)) (lf 1597507) (lf 6913040483) (lf 3391773)) (node (node (lf 8264866511433774596240) (lf 16644833376) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1794243) (lf 8855486620552901755048) (lf 3375445))) (node (node (node (lf 110512261177481) (lf 1409159) (lf 110512261177481) (lf 110512261177481)) (lf 3288719399) (lf 6375923735) (lf 8892402629997261095088)) (node (node (lf 86321931657349) (lf 105564391079976) (lf 86321931657349) (lf 86321931657349)) (lf 104466155389082) (lf 139103053766813) (lf 141303419248833)) (node (node (lf 990879889489035404) (lf 15301640259) (lf 990879889489035404) (lf 990879889489035404)) (lf 97926090784102505085681668) (lf 107598678076771388835266596) (lf 3195179)) (node (node (lf 93469629776035) (lf 17047683198) (lf 93469629776035) (lf 93469629776035)) (lf 14832738501) (lf 62129722712165) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3539307) (lf 1204357) (lf 1204357)) (lf 3154452519) (lf 53331750395921) (lf 139104127590605)) (node (node (lf 1695903) (lf 16107233392) (lf 1695903) (lf 1695903)) (lf 62125695639569) (lf 136903762026697) (lf 2072811)) (node (node (lf 18143619768329) (lf 1695916) (lf 18143619768329) (lf 18143619768329)) (lf 69823216705567) (lf 6510338079) (lf 3178761)) (node (node (lf 18144022470681) (lf 138551887888456) (lf 18144022470681) (lf 18144022470681)) (lf 44535120453701) (lf 57731273498697) (lf 3375425))) (node (node (node (lf 4630814725) (lf 3424627) (lf 4630814725) (lf 4630814725)) (lf 57727649128457) (lf 8265082710607389065360) (lf 110621361578709332567638062)) (node (node (lf 11879456905) (lf 13892780056) (lf 11879456905) (lf 11879456905)) (lf 417827) (lf 1810651) (lf 14020088509751603462204)) (node (node (lf 32437673631771) (lf 123157785346106) (lf 32437673631771) (lf 32437673631771)) (lf 35738356162593) (lf 12986944728738332016672) (lf 3277077)) (node (node (lf 88521357631641) (lf 17046683727) (lf 88521357631641) (lf 88521357631641)) (lf 8560262142083443769480) (lf 136904835915977) (lf 3457353))) (node (node (node (lf 1630343) (lf 3408255) (lf 1630343) (lf 1630343)) (lf 1053944579064422562) (lf 102762974726246480931749908) (lf 62129856716849)) (node (node (lf 46730922074131) (lf 10469629980) (lf 46730922074131) (lf 46730922074131)) (lf 1384601) (lf 53332555702301) (lf 141304358904033)) (node (node (lf 51129505521685) (lf 131954281152576) (lf 51129505521685) (lf 51129505521685)) (lf 811075) (lf 6913024035) (lf 3244321)) (node (node (lf 1335331) (lf 131956697071716) (lf 1335331) (lf 1335331)) (lf 1679437) (lf 7449976939) (lf 3490133))) (node (node (node (lf 1207006482650996740) (lf 12886007872) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 7449468967) (lf 1540282755513368598) (lf 958563)) (node (node (lf 14295441557) (lf 11274936360) (lf 14295441557) (lf 14295441557)) (lf 68723839311901) (lf 139103322218701) (lf 3162371)) (node (node (lf 4228128799) (lf 16107044931) (lf 4228128799) (lf 4228128799)) (lf 125908377215173) (lf 129757943210148) (lf 3178801)) (node (lf 1315073083908046852) (lf 14832738445) (lf 62129722662989) (lf 3473761)))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (lf 6912598055) (lf 62127843385361) (lf 9298240007368016167116)) (node (node (lf 5435957261) (lf 16912539772) (lf 5435957261) (lf 5435957261)) (lf 97318524526761) (lf 136904298930329) (lf 2089179)) (node (node (lf 10330320810210796666888) (lf 15436447846) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 106115691405487) (lf 69825364451359) (lf 3244301)) (node (node (lf 53330676293663) (lf 15033172047) (lf 53330676293663) (lf 53330676293663)) (lf 99135754527527676485877768) (lf 57731273269289) (lf 3506497))) (node (node (node (lf 13221601413) (lf 3449251) (lf 13221601413) (lf 13221601413)) (lf 10920940892388331929608) (lf 6107603027) (lf 140203907735783)) (node (node (lf 14027202705) (lf 126454038577176) (lf 14027202705) (lf 14027202705)) (lf 1351829) (lf 1794203) (lf 2089087)) (node (node (lf 10404369013426501156891) (lf 16644522042) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1441187619047702560) (lf 123709622460577) (lf 3473689)) (node (node (lf 123708011454623) (lf 126458065109076) (lf 123708011454623) (lf 123708011454623)) (lf 876635) (lf 132506789388457) (lf 3195211))) (node (node (node (lf 40133852209157) (lf 3539327) (lf 40133852209157) (lf 40133852209157)) (lf 130304007577765) (lf 119311307415701) (lf 13577312605488510992432)) (node (node (lf 46731190509573) (lf 125354795368476) (lf 46731190509573) (lf 46731190509573)) (lf 16711491737) (lf 68725718491165) (lf 141304224751841)) (node (node (lf 85837127663781805736230924) (lf 13422362691) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 46734412161093) (lf 55531981545509) (lf 3260711)) (node (node (lf 6644080675) (lf 131956831289446) (lf 6644080675) (lf 6644080675)) (lf 6241755205) (lf 7449960491) (lf 3424599))) (node (node (node (lf 112710479093893) (lf 13422878792) (lf 112710479093893) (lf 112710479093893)) (lf 12819243183) (lf 5973385289) (lf 811059)) (node (node (lf 14295408773) (lf 125355600674856) (lf 14295408773) (lf 14295408773)) (lf 4362592315) (lf 121510330736797) (lf 3252619)) (node (node (lf 6375596059) (lf 16912449603) (lf 6375596059) (lf 6375596059)) (lf 125908377182341) (lf 1892455) (lf 3424567)) (node (lf 11611185315) (lf 663631) (lf 132507057873125) (lf 3375461)))) (node (node (node (node (lf 873787397950718084) (lf 3408241) (lf 873787397950718084) (lf 873787397950718084)) (lf 783718705347707014) (lf 101553901350691461298487312) (lf 62129856929839)) (node (node (lf 3288604689) (lf 92369177608216) (lf 3288604689) (lf 3288604689)) (lf 97318390276241) (lf 1117012018828214424) (lf 1144052859522465978)) (node (node (lf 10330573015638421438472) (lf 17047060606) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 140200686117023) (lf 140202833862815) (lf 3260687)) (node (node (lf 35736342732817) (lf 15435874383) (lf 35736342732817) (lf 35736342732817)) (lf 119311039013061) (lf 62129453998121) (lf 3195205))) (node (node (node (lf 1105927) (lf 3391869) (lf 1105927) (lf 1105927)) (lf 1342104577880973346) (lf 1744981) (lf 140203773452463)) (node (node (lf 1812111379) (lf 139648178307096) (lf 1812111379) (lf 1812111379)) (lf 4228177943) (lf 53332555816989) (lf 1720444884026638398)) (node (node (lf 102814874558611) (lf 13087801408) (lf 102814874558611) (lf 102814874558611)) (lf 12953575585) (lf 9445746397716005191840) (lf 3244315)) (node (node (lf 123705863938193) (lf 139652204838996) (lf 123705863938193) (lf 123705863938193)) (lf 1794253) (lf 136905372803273) (lf 3342667))) (node (node (node (lf 40134926016521) (lf 10470088732) (lf 40134926016521) (lf 40134926016521)) (lf 1062946280693907596) (lf 118761551593620) (lf 13577312604388730732592)) (node (node (lf 117108257235091) (lf 138548935098396) (lf 117108257235091) (lf 117108257235091)) (lf 11584834534455804051482) (lf 139103322218715) (lf 141304224555201)) (node (node (lf 720662262378037388) (lf 14227767363) (lf 720662262378037388) (lf 720662262378037388)) (lf 55530236715013) (lf 107598678076773038304280644) (lf 3424553)) (node (node (lf 87650737709102135901454371) (lf 16644964464) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 14027432133) (lf 1941739) (lf 3277149))) (node (node (node (lf 9961593105864873607174) (lf 14228185172) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819226791) (lf 5973286937) (lf 8389566549)) (node (node (lf 204823) (lf 138549740404776) (lf 204823) (lf 204823)) (lf 4362592287) (lf 8265136760400524181660) (lf 3326211)) (node (node (lf 86441664369572614550798358) (lf 13422420040) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 8412670172895966150788) (lf 13208364209916567142438) (lf 3359035)) (node (lf 125905692598437) (lf 1712335) (lf 130307900350637) (lf 3506533))))) (node (node (node (node (node (lf 286739) (lf 3457383) (lf 286739) (lf 286739)) (lf 15369281669) (lf 53331750395977) (lf 139104396091597)) (node (node (lf 1302663) (lf 15435874311) (lf 1302663) (lf 1302663)) (lf 62126769446959) (lf 123709622493385) (lf 16712016089)) (node (node (lf 1253401) (lf 1597612) (lf 1253401) (lf 1253401)) (lf 4228341791) (lf 69825498701915) (lf 3514795)) (node (node (lf 14966579355) (lf 126457259802696) (lf 14966579355) (lf 14966579355)) (lf 8486430125394151096454) (lf 130857387475110) (lf 3277117))) (node (node (node (lf 1409392645) (lf 3539313) (lf 1409392645) (lf 1409392645)) (lf 57727112241189) (lf 132506252353737) (lf 69826438324271)) (node (node (lf 11879456909) (lf 13087473688) (lf 11879456909) (lf 11879456909)) (lf 132504104607889) (lf 6376087635) (lf 1711436585662906428)) (node (node (lf 14563942553) (lf 12482895930) (lf 14563942553) (lf 14563942553)) (lf 1144019321196232862) (lf 12986944728738600517712) (lf 3391763)) (node (node (lf 53330676293649) (lf 2031823) (lf 53330676293649) (lf 53330676293649)) (lf 7969930299079227113608) (lf 136905372803303) (lf 3375433))) (node (node (node (lf 1122439) (lf 3539325) (lf 1122439) (lf 1122439)) (lf 102815948431523) (lf 102762089264516544363790356) (lf 62129856946257)) (node (node (lf 84672462880915) (lf 10469531676) (lf 84672462880915) (lf 84672462880915)) (lf 1581225) (lf 68725987057749) (lf 141304358969585)) (node (node (lf 18143888236565) (lf 123158187999296) (lf 18143888236565) (lf 18143888236565)) (lf 565315) (lf 7181475939) (lf 3522845)) (node (node (lf 8265006124671624773784) (lf 138553498501216) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 1925315) (lf 9150634525732254580904) (lf 3391829))) (node (node (node (lf 6198790635083801870468) (lf 12482723847) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 4228259887) (lf 1540282755513466950) (lf 9445818464107209818288)) (node (node (lf 10537345173) (lf 11274838056) (lf 10537345173) (lf 10537345173)) (lf 35738222026781) (lf 123709890928845) (lf 9482770506747171569856)) (node (node (lf 1302559) (lf 15302418532) (lf 1302559) (lf 1302559)) (lf 97926681079912863791333380) (lf 107598678076773038304034852) (lf 3244331)) (node (node (lf 1351717) (lf 139654889193596) (lf 1351717) (lf 1351717)) (lf 15906480325) (lf 68727060930667) (lf 3375457)))) (node (node (node (node (lf 1335429) (lf 3309933) (lf 1335429) (lf 1335429)) (lf 56628003282983) (lf 62127843418129) (lf 139104127590573)) (node (node (lf 1695919) (lf 2031623) (lf 1695919) (lf 1695919)) (lf 62126769446929) (lf 119311307448473) (lf 2072795)) (node (node (lf 48930482233367) (lf 14228488276) (lf 48930482233367) (lf 48930482233367)) (lf 8523341871) (lf 69825498701855) (lf 3227913)) (node (node (lf 35736342749213) (lf 139651399532616) (lf 35736342749213) (lf 35736342749213)) (lf 44535120437257) (lf 57731273498665) (lf 3408193))) (node (node (node (lf 78582687194285503361908741) (lf 3506547) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 10920688686960707141640) (lf 8855378520966094717072) (lf 110621361574202983892762670)) (node (node (lf 14026940553) (lf 116558433779736) (lf 14026940553) (lf 14026940553)) (lf 417811) (lf 14832853147) (lf 17249050861)) (node (node (lf 32437539397651) (lf 125356808634426) (lf 32437539397651) (lf 32437539397651)) (lf 35738221944865) (lf 12986944727638820388896) (lf 3375385)) (node (node (lf 106113677910173) (lf 17047347326) (lf 106113677910173) (lf 106113677910173)) (lf 8560262142083443753096) (lf 136904835915945) (lf 3490121))) (node (node (node (lf 1122313) (lf 3441023) (lf 1122313) (lf 1122313)) (lf 95119232770189) (lf 102762974726248130400518164) (lf 62129722695761)) (node (node (lf 15944596496389) (lf 13892812828) (lf 15944596496389) (lf 15944596496389)) (lf 2039977) (lf 68725987057693) (lf 141304358904001)) (node (node (lf 85837127663781805736280084) (lf 16644571200) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1614019) (lf 1876069) (lf 3277089)) (node (node (lf 2617548835) (lf 16644866148) (lf 2617548835) (lf 2617548835)) (lf 5436448837) (lf 7315742819) (lf 3539285))) (node (node (node (lf 1207006483456327693) (lf 1105987) (lf 1207006483456327693) (lf 1207006483456327693)) (lf 7449600047) (lf 1540282755110715414) (lf 958547)) (node (node (lf 10537312389) (lf 13892911144) (lf 10537312389) (lf 10537312389)) (lf 1423205656064114716) (lf 123709890863261) (lf 3187075)) (node (node (lf 6375612447) (lf 16107724912) (lf 6375612447) (lf 6375612447)) (lf 117111478853765) (lf 127558718357668) (lf 3309873)) (node (lf 1315106069256880132) (lf 15906480269) (lf 68727060930637) (lf 3490145)))) (node (node (node (node (lf 1335443) (lf 3309935) (lf 1335443) (lf 1335443)) (lf 88859811084653856798556166) (lf 62128917192721) (lf 1957999)) (node (node (lf 2214731785) (lf 17046683655) (lf 2214731785) (lf 2214731785)) (lf 106114751783085) (lf 136903761928345) (lf 2089147)) (node (node (lf 10330573015638421454868) (lf 16107536496) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 106115691405471) (lf 8523603999) (lf 3162383)) (node (node (lf 18143888220177) (lf 15034081376) (lf 18143888220177) (lf 18143888220177)) (lf 99135754527527676485861384) (lf 62129454227529) (lf 3522881))) (node (node (node (lf 11074183301) (lf 3187075) (lf 11074183301) (lf 11074183301)) (lf 10920940892388331913224) (lf 5704933395) (lf 132507192058031)) (node (node (lf 7674638256168252833928) (lf 131951596797976) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1343636) (lf 1810525) (lf 210015244632158)) (node (node (lf 10404369013426501148690) (lf 138550948364346) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 11806208975238779502624) (lf 141302345375905) (lf 3490073)) (node (node (lf 88521223381137) (lf 131955623329876) (lf 88521223381137) (lf 88521223381137)) (lf 12175328519692063703106) (lf 136904835899593) (lf 3244363))) (node (node (node (lf 40134925950981) (lf 10200743943) (lf 40134925950981) (lf 40134925950981)) (lf 130303739076749) (lf 121510330671253) (lf 111225344864161882050265136)) (node (node (lf 10182728842672787832836) (lf 126454307012636) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 136352328122520) (lf 105180088500219139439820828) (lf 141304224751809)) (node (node (lf 88521223397517) (lf 13423370312) (lf 88521223397517) (lf 88521223397517)) (lf 55530505183301) (lf 59930430971973) (lf 3309863)) (node (node (lf 2886000675) (lf 16644882534) (lf 2886000675) (lf 2886000675)) (lf 7315497029) (lf 7181459499) (lf 3473751))) (node (node (node (lf 112711552966797) (lf 1695751) (lf 112711552966797) (lf 112711552966797)) (lf 16040468655) (lf 5973385241) (lf 679987)) (node (node (lf 1237015) (lf 126455112319016) (lf 1237015) (lf 1237015)) (lf 35738356244511) (lf 139103053717661) (lf 3260675)) (node (node (lf 4228112407) (lf 16913031292) (lf 4228112407) (lf 4228112407)) (lf 7822338331541218279556) (lf 13208364209916567371846) (lf 3473719)) (node (lf 125905692565667) (lf 647239) (lf 139104396091627) (lf 3391845)))) (node (node (node (node (lf 1089541) (lf 3441009) (lf 1089541) (lf 1089541)) (lf 1035923583082487942) (lf 123709085556937) (lf 69826572574823)) (node (node (lf 5436088337) (lf 11543969816) (lf 5436088337) (lf 5436088337)) (lf 132503030833321) (lf 1117015867454455960) (lf 2072701)) (node (node (lf 10805780631) (lf 105565599039546) (lf 10805780631) (lf 10805780631)) (lf 864796144299262110) (lf 1008928926708908190) (lf 3293455)) (node (node (lf 53330676293661) (lf 15436734566) (lf 53330676293661) (lf 53330676293661)) (lf 128107132035269) (lf 132506789404901) (lf 3227973))) (node (node (node (lf 73735) (lf 3416479) (lf 73735) (lf 73735)) (lf 1342130966160039970) (lf 51132995625029) (lf 9372026984762365821102)) (node (node (lf 1812127763) (lf 92369446043676) (lf 1812127763) (lf 1812127763)) (lf 170428463464486) (lf 68725718605909) (lf 17249067247)) (node (node (lf 120407060603027) (lf 109964048269376) (lf 120407060603027) (lf 120407060603027)) (lf 17248559281) (lf 9445746397716005126304) (lf 3277083)) (node (node (lf 123708011454621) (lf 125359358771296) (lf 123708011454621) (lf 123708011454621)) (lf 1925325) (lf 136905372803241) (lf 3178833))) (node (node (node (lf 40134926082057) (lf 11274616839) (lf 40134926082057) (lf 40134926082057)) (lf 1062944631225090188) (lf 120960574849172) (lf 141303419363565)) (node (node (lf 10537312403) (lf 139648446742556) (lf 10537312403) (lf 10537312403)) (lf 11584834534455803985946) (lf 123709890977949) (lf 141303956250849)) (node (node (lf 990879889489084564) (lf 14228676692) (lf 990879889489084564) (lf 990879889489084564)) (lf 55531042086981) (lf 107598678076773038304280612) (lf 3457321)) (node (node (lf 11208532131) (lf 138554572243056) (lf 11208532131) (lf 11208532131)) (lf 14832771277) (lf 1958123) (lf 3162463))) (node (node (node (lf 1187975) (lf 15033171975) (lf 1187975) (lf 1187975)) (lf 16040452263) (lf 53332287332425) (lf 7852564565)) (node (node (lf 188435) (lf 139649252048936) (lf 188435) (lf 188435)) (lf 8523358271) (lf 9298167940976811278492) (lf 3350935)) (node (node (lf 10805829787) (lf 13893173320) (lf 10805829787) (lf 10805829787)) (lf 1630279) (lf 130857454854342) (lf 3391803)) (node (lf 11342749829) (lf 1695943) (lf 139104127639725) (lf 3539301))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3506535) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1368103) (lf 62127843418185) (lf 139104396091565)) (node (node (lf 1433735) (lf 15436144742) (lf 1433735) (lf 1433735)) (lf 35737416572945) (lf 136904298930389) (lf 140754200363224)) (node (node (lf 18143619768341) (lf 13423181896) (lf 18143619768341) (lf 18143619768341)) (lf 8523341883) (lf 53332690034719) (lf 3547567)) (node (node (lf 8191210140627843104918) (lf 131954818023496) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1035941177349128326) (lf 1908841) (lf 3277119))) (node (node (node (lf 4630618117) (lf 3359091) (lf 4630618117) (lf 4630618117)) (lf 26940786663433) (lf 132505178546321) (lf 69826438291503)) (node (node (lf 14026940557) (lf 109961363914776) (lf 14026940557) (lf 14026940557)) (lf 8855301943827497287824) (lf 6376087579) (lf 1711436585126035516)) (node (node (lf 7969714099905612644488) (lf 13893058618) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1581121) (lf 106389051217826615441096736) (lf 3424531)) (node (node (lf 87046200935750735069642768) (lf 16912449615) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 8560226109437932765320) (lf 132506789404873) (lf 3408201))) (node (node (node (lf 1237127) (lf 3359103) (lf 1237127) (lf 1237127)) (lf 129204227498147) (lf 102762974726248130400632852) (lf 62129856946225)) (node (node (lf 1220629) (lf 13087506460) (lf 1220629) (lf 1220629)) (lf 1581209) (lf 53332555767837) (lf 141304358969569)) (node (node (lf 18143888187405) (lf 125357211287616) (lf 18143888187405) (lf 18143888187405)) (lf 581699) (lf 6778806307) (lf 3522847)) (node (node (lf 8265006124671624741008) (lf 139653010145376) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1925339) (lf 9150666052578913616040) (lf 3424597))) (node (node (node (lf 7379454317793297612932) (lf 12483354682) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 7449485359) (lf 1540282755513466902) (lf 9445818464106941382832)) (node (node (lf 117108525703317) (lf 13087604776) (lf 117108525703317) (lf 117108525703317)) (lf 68723839311931) (lf 139103322218709) (lf 9482770506746634698944)) (node (node (lf 2214846491) (lf 15435874371) (lf 2214846491) (lf 2214846491)) (lf 117111747322053) (lf 128108474179749) (lf 3309867)) (node (lf 55528088969251) (lf 13758931085) (lf 68726792478821) (lf 3408225)))) (node (node (node (node (lf 1597573) (lf 3211631) (lf 1597573) (lf 1597573)) (lf 6912548903) (lf 62128917192777) (lf 130307497500845)) (node (node (lf 927837191354318982) (lf 2031751) (lf 927837191354318982) (lf 927837191354318982)) (lf 11216124826914795094032) (lf 136903762026649) (lf 2072763)) (node (node (lf 18143619751945) (lf 15033794656) (lf 18143619751945) (lf 18143619751945)) (lf 8523341855) (lf 8523604059) (lf 3326217)) (node (node (lf 35736342749209) (lf 14227767375) (lf 35736342749209) (lf 35736342749209)) (lf 48933703852041) (lf 62129454243913) (lf 3440961))) (node (node (node (lf 13221568645) (lf 3539315) (lf 13221568645) (lf 13221568645)) (lf 10920940892388331929636) (lf 8855446076609906966672) (lf 132507192090855)) (node (node (lf 11879587985) (lf 123155503644696) (lf 11879587985) (lf 11879587985)) (lf 3959840803) (lf 1827035) (lf 17249050845)) (node (node (lf 50031738724379) (lf 126456320278586) (lf 50031738724379) (lf 50031738724379)) (lf 11806208975238779502624) (lf 141302345490653) (lf 3408153)) (node (node (lf 123705863954589) (lf 123159530176596) (lf 123705863954589) (lf 123705863954589)) (lf 630851) (lf 136905372803301) (lf 3539273))) (node (node (node (lf 22541129293829) (lf 3473791) (lf 22541129293829) (lf 22541129293829)) (lf 130303739125901) (lf 121510599237829) (lf 62129722499121)) (node (node (lf 46731190542357) (lf 116558702215196) (lf 46731190542357) (lf 46731190542357)) (lf 2039961) (lf 68725718556749) (lf 141304358772929)) (node (node (lf 85837127663781805736280076) (lf 138551351017536) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1630403) (lf 59930430972003) (lf 3457315)) (node (node (lf 2885984291) (lf 138553766936676) (lf 2885984291) (lf 2885984291)) (lf 6241787981) (lf 7315742763) (lf 3359063))) (node (node (node (lf 95118293082253) (lf 1597575) (lf 95118293082253) (lf 95118293082253)) (lf 11879702699) (lf 1777753) (lf 958515)) (node (node (lf 117108525670533) (lf 116559507521576) (lf 117108525670533) (lf 117108525670533)) (lf 1423205656265465884) (lf 139103322218653) (lf 3195139)) (node (node (lf 2080595991) (lf 2031683) (lf 2080595991) (lf 2080595991)) (lf 125907571875973) (lf 129757741613220) (lf 3359031)) (node (lf 95119098552483) (lf 8707854109071898083468) (lf 68726792429645) (lf 3514795)))) (node (node (node (node (lf 1597587) (lf 3342703) (lf 1597587) (lf 1597587)) (lf 127004935774371) (lf 101553310987325458780586000) (lf 62129856929895)) (node (node (lf 3288473609) (lf 17046757502) (lf 3288473609) (lf 3288473609)) (lf 132503030849709) (lf 1117015867454554312) (lf 1925307)) (node (node (lf 10330573011789929414664) (lf 2031788) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 140200686117051) (lf 105785658228184424664121374) (lf 3211535)) (node (node (lf 35736342732825) (lf 15301640271) (lf 35736342732825) (lf 35736342732825)) (lf 114912455614661) (lf 62129454227497) (lf 3547567))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (lf 8560081976655523119240) (lf 745555) (lf 140203907735727)) (node (node (lf 1204243) (lf 16644243480) (lf 1204243) (lf 1204243)) (lf 4228276263) (lf 53332555817045) (lf 210015244632126)) (node (node (lf 87421711769747) (lf 139650460008506) (lf 87421711769747) (lf 87421711769747)) (lf 1441187619047604256) (lf 9445746397716005191888) (lf 3522841)) (node (node (lf 123705863938201) (lf 16644735060) (lf 123705863938201) (lf 123705863938201)) (lf 1695949) (lf 136904835899561) (lf 3260747))) (node (node (node (lf 22541666230281) (lf 10201653272) (lf 22541666230281) (lf 22541666230281)) (lf 792728653582860428) (lf 120960776315076) (lf 13577312605488510795824)) (node (node (lf 86321931657363) (lf 131951865233436) (lf 86321931657363) (lf 86321931657363)) (lf 1531963) (lf 105181121531399715726917660) (lf 141304224686305)) (node (node (lf 88521223348365) (lf 1695811) (lf 88521223348365) (lf 88521223348365)) (lf 55531042054213) (lf 64328745918501) (lf 3375401)) (node (node (lf 6644097059) (lf 138553901154406) (lf 6644097059) (lf 6644097059)) (lf 5167947789) (lf 13355938164705535475754) (lf 3490135))) (node (node (node (lf 918820095555379332) (lf 1695879) (lf 918820095555379332) (lf 918820095555379332)) (lf 12819226795) (lf 6510288969) (lf 1666395640378834994)) (node (node (lf 1677910035) (lf 131952670539816) (lf 1677910035) (lf 1677910035)) (lf 69823350956091) (lf 139103053652125) (lf 3285391)) (node (node (lf 6375596055) (lf 17046683715) (lf 6375596055) (lf 6375596055)) (lf 8412634141899923931268) (lf 13208364209916567371814) (lf 3506487)) (node (lf 15369281699) (lf 778319) (lf 132507057873069) (lf 3424613)))) (node (node (node (node (lf 872488965) (lf 3457393) (lf 872488965) (lf 872488965)) (lf 1384489) (lf 132505178579145) (lf 62129856897071)) (node (node (lf 5436219409) (lf 102264782405656) (lf 5436219409) (lf 5436219409)) (lf 106114751766673) (lf 1794139) (lf 68726792364093)) (node (node (lf 14563877015) (lf 12482797626) (lf 14563877015) (lf 14563877015)) (lf 1144019871287689390) (lf 1843297) (lf 3326223)) (node (node (lf 35736342700049) (lf 16107044943) (lf 35736342700049) (lf 35736342700049)) (lf 128107668906181) (lf 136904835916005) (lf 3211591))) (node (node (node (lf 188423) (lf 3441021) (lf 188423) (lf 188423)) (lf 1342130966965370923) (lf 46734814781461) (lf 9372022478413690945710)) (node (node (lf 82814444134824463330082835) (lf 11544002588) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 170428463464470) (lf 51133398294557) (lf 1153061708313116862)) (node (node (lf 120409073885339) (lf 12885549120) (lf 120409073885339) (lf 120409073885339)) (lf 17248559265) (lf 9445746397715736690848) (lf 3326235)) (node (node (lf 123708011454609) (lf 126458870415456) (lf 123708011454609) (lf 123708011454609)) (lf 1794255) (lf 132506789159081) (lf 3211601))) (node (node (node (lf 79791760533807327459983364) (lf 11275395112) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1062946280693858444) (lf 990910679573102740) (lf 9445818464107210014928)) (node (node (lf 117108525670547) (lf 11544100904) (lf 117108525670547) (lf 117108525670547)) (lf 11584825526706189451290) (lf 139103053766869) (lf 141303956250817)) (node (node (lf 990879889489084556) (lf 15033172035) (lf 990879889489084556) (lf 990879889489084556)) (lf 46734412128261) (lf 107598382910851810972958756) (lf 3506473)) (node (node (lf 11476967587) (lf 139654083887216) (lf 11476967587) (lf 11476967587)) (lf 15906513101) (lf 16040943787) (lf 3211615))) (node (node (node (lf 1302673) (lf 15033491552) (lf 1302673) (lf 1302673)) (lf 1450033) (lf 53332287332377) (lf 141303956185305)) (node (node (lf 253975) (lf 12483657786) (lf 253975) (lf 253975)) (lf 69823350956079) (lf 9298154428528259072156) (lf 3449251)) (node (node (lf 10805829783) (lf 116561655005256) (lf 10805829783) (lf 10805829783)) (lf 6912811079) (lf 130857454854310) (lf 3440955)) (node (lf 15369314469) (lf 1827023) (lf 139104396091621) (lf 3359079))))) (node (node (node (node (node (lf 1106053) (lf 3539303) (lf 1106053) (lf 1106053)) (lf 2751782947) (lf 62128917192781) (lf 132507057627309)) (node (node (lf 1433759) (lf 16107044871) (lf 1433759) (lf 1433759)) (lf 62126769446953) (lf 123709622493337) (lf 2089213)) (node (node (lf 13745439023113) (lf 1409103) (lf 13745439023113) (lf 13745439023113)) (lf 69823216705583) (lf 8523620447) (lf 3383707)) (node (node (lf 1318945) (lf 16644636744) (lf 1318945) (lf 1318945)) (lf 1646665) (lf 62129454243941) (lf 3350935))) (node (node (node (lf 4630683653) (lf 3391859) (lf 4630683653) (lf 4630683653)) (lf 26940786647049) (lf 132506252353681) (lf 110620845065368920025317422)) (node (node (lf 10805715081) (lf 10201194520) (lf 10805715081) (lf 10805715081)) (lf 483379) (lf 14967087323) (lf 14020088509751603462204)) (node (node (lf 1269787) (lf 116560715481146) (lf 1269787) (lf 1269787)) (lf 35738356260897) (lf 12986944728738600517664) (lf 3490067)) (node (node (lf 87046201075363972919820304) (lf 16913129596) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 8560262138234951729288) (lf 132506789404841) (lf 3424585))) (node (node (node (lf 1368199) (lf 3383707) (lf 1368199) (lf 1368199)) (lf 129205167038635) (lf 102762974708232082422267924) (lf 62129856913457)) (node (node (lf 15944596496403) (lf 109961632350236) (lf 15944596496403) (lf 15944596496403)) (lf 2040001) (lf 68725987057741) (lf 141304358969537)) (node (node (lf 33537319477269) (lf 126456722931776) (lf 33537319477269) (lf 33537319477269)) (lf 680003) (lf 7181492323) (lf 3178785)) (node (node (lf 8265006124671490523280) (lf 126459138850916) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 1053962173398220994) (lf 1925227) (lf 3473749))) (node (node (node (lf 1155085) (lf 12885426183) (lf 1155085) (lf 1155085)) (lf 7449468971) (lf 1540279456575832086) (lf 9445818463007429755056)) (node (node (lf 10268876933) (lf 109962437656616) (lf 10268876933) (lf 10268876933)) (lf 68723570860061) (lf 123709890928797) (lf 9482770504547611443392)) (node (node (lf 2214846487) (lf 15436636262) (lf 2214846487) (lf 2214846487)) (lf 125907840344261) (lf 129757943210180) (lf 3326251)) (node (lf 55528088969221) (lf 15906611405) (lf 68727060930661) (lf 3440993)))) (node (node (node (node (lf 1204359) (lf 3244399) (lf 1204359) (lf 1204359)) (lf 6912532515) (lf 53331750363153) (lf 139104127393965)) (node (node (lf 1187857) (lf 16912449543) (lf 1187857) (lf 1187857)) (lf 11216124835161333678096) (lf 136904298930377) (lf 2089195)) (node (node (lf 48930482233353) (lf 15302230116) (lf 48930482233353) (lf 48930482233353)) (lf 96114251527134608856825886) (lf 6376087583) (lf 3195149)) (node (node (lf 53328528793625) (lf 14228774996) (lf 53328528793625) (lf 53328528793625)) (lf 99135754527523827993837576) (lf 62129454243881) (lf 3473729))) (node (node (node (lf 11074117765) (lf 3252619) (lf 11074117765) (lf 11074117765)) (lf 10920940888539839889416) (lf 696403) (lf 140203907735787)) (node (node (lf 14027071633) (lf 125354526933016) (lf 14027071633) (lf 14027071633)) (lf 3959840787) (lf 14967070875) (lf 140754468831452)) (node (node (lf 10404368998033204142098) (lf 131953878499386) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1441187619047702576) (lf 123710025113761) (lf 3424537)) (node (node (lf 123705863954585) (lf 125358553464916) (lf 123705863954585) (lf 123705863954585)) (lf 745549) (lf 132506789388489) (lf 3162443))) (node (node (node (lf 22541666164741) (lf 3506559) (lf 22541666164741) (lf 22541666164741)) (lf 97318390243469) (lf 121510599237781) (lf 13577312605488510992464)) (node (node (lf 46730922074117) (lf 123155772080156) (lf 46730922074117) (lf 46730922074117)) (lf 16711688361) (lf 68725718556701) (lf 141304224751857)) (node (node (lf 85837127663780156267462668) (lf 139650862661696) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 1613893) (lf 59930162520133) (lf 3309861)) (node (node (lf 3422855203) (lf 139653278580836) (lf 3422855203) (lf 3422855203)) (lf 7315529805) (lf 7449960547) (lf 3408215))) (node (node (node (lf 95118293049477) (lf 13422362631) (lf 95118293049477) (lf 95118293049477)) (lf 11879702695) (lf 6510288981) (lf 811091)) (node (node (lf 14295474325) (lf 123156577386536) (lf 14295474325) (lf 14295474325)) (lf 1564735) (lf 139103053717709) (lf 3227907)) (node (node (lf 4228112411) (lf 2031811) (lf 4228112411) (lf 4228112411)) (lf 125908377247941) (lf 1062977070777794724) (lf 3408183)) (node (lf 11342749859) (lf 1695823) (lf 13429734148749317144652) (lf 3539297)))) (node (node (node (node (lf 1597603) (lf 3375473) (lf 1597603) (lf 1597603)) (lf 127005338427555) (lf 101553901283135817486237712) (lf 69826572574827)) (node (node (lf 5435957257) (lf 85772107743256) (lf 5435957257) (lf 5435957257)) (lf 132504104607919) (lf 1008925627771322520) (lf 1794235)) (node (node (lf 10330573015638421454856) (lf 16912842876) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 140200686117039) (lf 140202833862875) (lf 3244303)) (node (node (lf 53328528777241) (lf 15302516836) (lf 53328528777241) (lf 53328528777241)) (lf 119311039013063) (lf 57731139051561) (lf 3178821))) (node (node (node (lf 13221798021) (lf 3375485) (lf 13221798021) (lf 13221798021)) (lf 1400875) (lf 679955) (lf 140203773485287)) (node (node (lf 1543675923) (lf 138548666662936) (lf 1543675923) (lf 1543675923)) (lf 4228276247) (lf 68725987057755) (lf 210015244501054)) (node (node (lf 102815008792731) (lf 12885450816) (lf 102815008792731) (lf 102815008792731)) (lf 1441187618913386528) (lf 8302034753247350751392) (lf 3195163)) (node (node (lf 106113677893777) (lf 138552693194836) (lf 106113677893777) (lf 106113677893777)) (lf 1679555) (lf 128108474212521) (lf 3293515))) (node (node (node (lf 40133852274697) (lf 10469212167) (lf 40133852274697) (lf 40133852274697)) (lf 1062946280693907620) (lf 120960776315028) (lf 13577312605488242360368)) (node (node (lf 10268876947) (lf 16644276252) (lf 10268876947) (lf 10268876947)) (lf 11584834534455804051498) (lf 123709890978005) (lf 141304224686273)) (node (node (lf 121506572181645) (lf 1695939) (lf 121506572181645) (lf 121506572181645)) (lf 46734143692805) (lf 59930162274341) (lf 3408169)) (node (node (lf 6644129827) (lf 139653412798566) (lf 6644129827) (lf 6644129827)) (lf 7315496973) (lf 16040960235) (lf 3539287))) (node (node (node (lf 918828891648401540) (lf 14227767303) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040452267) (lf 6510288921) (lf 8389566565)) (node (node (lf 2080579607) (lf 16644374568) (lf 2080579607) (lf 2080579607)) (lf 4362592303) (lf 9298167940976811344076) (lf 3293443)) (node (node (lf 6375858207) (lf 17047249022) (lf 6375858207) (lf 6375858207)) (lf 8412670170696942895236) (lf 13208337187768711561254) (lf 3522871)) (node (lf 11611218085) (lf 909391) (lf 139104127639781) (lf 3457381)))) (node (node (node (node (lf 2483101701) (lf 3482023) (lf 2483101701) (lf 2483101701)) (lf 26940786663461) (lf 132506252353741) (lf 69826572574767)) (node (node (lf 82209907429036952849055752) (lf 105563317338136) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 132504104607917) (lf 6376104027) (lf 1711436585663037532)) (node (node (lf 14563877013) (lf 13087752250) (lf 14563877013) (lf 14563877013)) (lf 1144019871287689374) (lf 53332690051153) (lf 3375377)) (node (node (lf 53328528744465) (lf 16107823216) (lf 53328528744465) (lf 53328528744465)) (lf 128107668971721) (lf 128108608659657) (lf 3227975))) (node (node (node (lf 319495) (lf 3473789) (lf 319495) (lf 319495)) (lf 96218878664867) (lf 51132995510293) (lf 1974385)) (node (node (lf 10134659219) (lf 102265050841116) (lf 10134659219) (lf 10134659219)) (lf 170427658059798) (lf 68725718605853) (lf 141304359002361)) (node (node (lf 981886983952621714) (lf 13893107776) (lf 981886983952621714) (lf 981886983952621714)) (lf 1153027620231053472) (lf 9445746396616225063072) (lf 3375389)) (node (node (lf 7084274890716363292816) (lf 131956428636256) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1925327) (lf 136904835670185) (lf 3342673))) (node (node (node (lf 79791760605864921497911300) (lf 1409031) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3288719403) (lf 6376071191) (lf 9445818464107210014896)) (node (node (lf 14295408787) (lf 102265856147496) (lf 14295408787) (lf 14295408787)) (lf 11584834533905444192282) (lf 121510733455517) (lf 141303956119745)) (node (node (lf 990878240020267148) (lf 15033983072) (lf 990878240020267148) (lf 990878240020267148)) (lf 55531042021381) (lf 107598678058756990325784612) (lf 3522857)) (node (node (lf 11476983971) (lf 16913465468) (lf 11476983971) (lf 11476983971)) (lf 14027432077) (lf 1941613) (lf 3277151))) (node (node (node (lf 1433745) (lf 15301640199) (lf 1433745) (lf 1433745)) (lf 35737416622121) (lf 48933972287513) (lf 17249018089)) (node (node (lf 83573018345606) (lf 12886310976) (lf 83573018345606) (lf 83573018345606)) (lf 69823350956063) (lf 1826911) (lf 3482023)) (node (node (lf 12819112095) (lf 123158724870216) (lf 12819112095) (lf 12819112095)) (lf 98531217785703672605851654) (lf 1071984270166769830) (lf 3522875)) (node (lf 11611185285) (lf 1958095) (lf 132507057823949) (lf 3408231))))))
set_option maxRecDepth 524288 in
private def p2478430 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26e407780e911b622e44f0868d126a27ac369894f05c61b444e281970d5626e4165868111f62b0c178898b0662120456f8aee8e5f20c4397467d93d61a1c4d5868912ee1aac4dc89fb146e2b2433e89e08e0b1c1439a47158e2a01e24f5c687135625dc5568b030d0e25dc4d586ab151626e23adc455023e116a355c68712ee26ac55686891652236c4f586ab165d060e0c1813e8d571a1c59488db0d1a24d4592894f13c20bc415382cd11721aac522875a96531a343438935164a2ca44a74b2b8f1a1dc456d4ae98b521a12573c07304b51d6e3ad82b30d0e2c944a7897713562ab45748ae68eb70ac4595868712ee1a244d589eb164a2ab434688951232183c0f881ff00e61abc00c815f02c204d43ad89e10da2071403f80ad03b91d6e34382cd13c11bfe37f875a965f2c0c3574b2d80f21eec419871296571a1c592894f0d1a24d446d8b2993c20b3445c82a705e203e40ca80cd08e629c2593c2cb13c12c9634382c713c12c8e1ee83db0d5d2c8633f8568963f2804119475990621d6258ec20105652c6e1f2856c9633166c2b44b17819a2bba58aca5b0a552c4e15382f1041a2b6c53a8230961f2c3c4f04b118da22712500ca010eb12c3e16588fa961b10340d08393066a28043d34b0b881a14aa584c2e316111ece3d983b2961306541984b078eb6207c3984b05823228be51787c29607183c48c4b018fe61d5a543c5410ab120962a0842f088e2a1c3e0884710492bfe1aa85930ac52bf623e81a102252bee2af866f088d2bde23d8af695f30d545444af786aa110a577c19715dd2bd62478af38b661a12578c47f15df016c08c4ac38d0e25dc4d58aad0d122b0a576c6090ad12bae1b7856c95d325dc34489ab13d6038c35788b915d2253c36989e095d325dc34489ab13d61abc0d089c50da227823dac7d90deb0ecc37a87b495cf0cd413e891915cb01cc12e4ae384120c0415d4ae18fda1cca56fca010e5d2b762cc840d07212b6e10682ba95b303e445c4ad785e21a84506832e95ab162c106822c838f071c1f08aac95a7068452f86a095a3137422d4acf89ca121422e47cd908e1f320e7c1cf03d51e1638c88110f092b360c080ad01192b2e1b4859f0ad52b2622a86890d160dbc1e34ac785f60cba562ca03106d2b0e4fd87af86ca115214bc2a3052e0232375c6eb0f5e0eca555c2bd057603ec108820f13fd071e35785f30c062aaa0e1c1c300fa071a049c09501260cd2560c42f08c92afe17886a3141a0cca55ec83d0f8b20c43e24abb860a0af255cc7b107652ade10281e0956b0c144a74ab385f624d237dc68d0d26278a189c6fb0f710c4618883129563141c35b429185220232092c0e502492abe2dc8684955b1a24555c68b078d2aa6528883694e7130c29547fd94e61ff2553c24304ad2a960f882b295470804550c60b0ad1284650881508e8320ec3a04a9f8a6a14fc0c081be885b2a3c1d383a906ce10b254ec2f106592a5e5048576951b2a5c5464a9b903e20fa54cc3690ad52a5e1d483a706ca10b254ac34b069a0e9a549c25504ae0fac03a431386260232548c8190cb109c63f6884082ff09c40bf808c951f0fe41fd83a88e871c143a147f390761fca546c3a9074e0f641bc46fd8dfa1f9a545c6af0d1227ea544c42f088d1cde41a87368ec320d43b04a1194221d024adc95b00312a1e217867b0ce92a16249848b13692a0e1b48566950321e44c7808c8feb20c43fa4a7f923e219400c4a7d859a0b2447b475190221d42518ca31065d29ee2ce868494f321141994a7794a21f8a53aca030ea929ce423881694e30af40898a6f8eda211c3954a6d80f20ecc38a88350f6129ae1e284fa94d31e241984a6789ce115a532c5ad0d09298e2428a6189ca115a52fca0d066d29762938a5b8f221fae3f687ea907320e441d87e494b303e415f47078f121c1c3b6866d1481295e505881894ab294440b4a318d6a21165188844900320c440047778e0a1dda529c4c50336149a528c847108928fe3368a3e949f2004418884a949b0684525ca45066929262838526948f065419b4a378d121a2c51b4a458f12290e383876d148303e415e4a3f85f603e435b82bd147b212c3b8c8310ee128de3558a37078d28ee4258a3990621f4251bc36f0acd28d6334820d0ae928ce0d083349463211c3c44a2f90761cb2516c6750d462094423883681b3036422b4a2b899e1a8a514c8250ce91c2603c805f0e2620cc3844a2781de0aca512c5750ce20afa511c0f9054e0afa510c06d04b91c7603c86fb0e39287e2658526943316b450c4a1d8c02286e1008568943318042b447c983420cc2381c7030f91285e16588e683bb097412c81dd049128560d08a0e942728341984a1190761e2a507c3310d4628363c58a0b907620e2504c7f1140f211c3fe4a058f12280e423876c940320c43c649ff800a01e437688350e291c460a8814b00d204ac38886f1800a1bbe37886ee93fb207c3fb47938e0a1e4a4fdc4dd09de0f1a4fcc83b0f8527de06282b293eb00141d986ef105e1eca4f9c3c509f91da638988330ed127c63478691078d0f0e1e1801893df08342ba89ed8ce20aea225c0f908ee119a221c4430cd6112a4f5c4e109ea0f1a4f4c2110c3a15d207ec0fd0a120be44f3c4650ce60af2264c407099214aa25cc4b90a02149a4f2c36908a9) (q (ReplayFast.packedGroup 6 0x1a24345860f173f005c00a8a7e973b005c00a88029737033408c8113009e01545cd84c50a56110c1f8834317312e6e4ae899117332cc415d4add80b6120456e483b802e20ea5cbc2c711c12cc61048b30968310bc2838b40972b0b1c48d4b93894a0c7a5c6c96f17192e4600b801510392e3e36986d112852e3648a8b8b858e23fa5c4c0f915712d6e3e087e3088614ac1a7840107552cc61038b24957304545378aba952b0d5c2214a8d8eea1ea42334733819a1b4c36886cf1276250c4a484c5032e1ccc4bbc40d12e71cbc598495792ae22f24b7c8bd113623f44b5c2a705e2259e5228b0892c70334262852b08860fc41a18b2492bf16742b5856912b70f8c1b9495785c623f24a9c95305e223f24a9c3310f1a1cbc08c805b120924e636789038b461a12472c8e911c627fa462c95d132221ec4ff48a38d2a005a43cc4a909e221b634a801490c3211c5be825907ca116a423c3e707c6116a149c293053a211a42cc8f10bce23d2423c311011a04dc170483b802a20aa41ac34b08b520ce30085f5002e1fb2418c24104861e1c046482f806201d2416c015102110b62168a8c8033222400c482990fa20a2413c891104d207e42a881e903b223440e481190d22042415c87912b5202644288089007216440147ed91021fb23f0c8950fc11f6e42e87da8fab21843ea47b790e21eda1e3c875078d0d36024834c868321ac1a0438587f60e121c0c3fb07010e0e1fd83828f0f21d43c3437f87e60d141bf43c790da0f1a00bc017078d003600683c6802b00541e3401992d60062414c95f0031209e4b98018903f228c00c481d92de0062408c939003120264b380189007231400c47ed92c600623f0c97700311f6e47280188fab240c00c47b792a600623c3c95700310f061e08018869b0d3400c4341868200621dbc3b700310d2e1a580188df31e1c37c473d8f0e1cf2386c7870e190ece3f083b280f31f8403c40058fc20012379c8110de51e7e417879e8f5720d455c46ed906a1bb23ccc8350f311e0641a87808e1f20d4387470190661c023cac8330fb505e63ca81788ebf1e543af472190621c8238dc8310e351e9e41887a68e3f20ec38f471390761c4a3bdc83b0ef51c5e3f6871680571fb401547a98fda1f523a6c7ed0f55076640f81d88e8b207c40e4727903e200a392c81f0f5102f642380bc8ceb20ac33a4723905a19d2390c8290ce91c7e41386748bab20242ea43b38f6e0eca0ecc74d03b105e63a28178817b1c8405e471b8e4a02f238bc72701791c4e39180bc813f1c7c04f40798e3601e2380c71300f11bde38b807880571c0401540058dee0012379c6f300091be637c8004871311d41c44a8d952a2a32187c287061d2d665ac8b5a964b00f459248258cf6209257dc67b15f52afe1728abe8ecf0fdc3b34b1788f62c5a0e3c34b038d1c2601d8708970711cc5c1443d8cd610f257fc67b15fd2aee1538aba842700fc109462987ee18a220bc3f1082d0d8e1a183628c4f0fdc313462b87ee18aa28ac3f50a290d861a1836080bf00ec02f405d807601721bfc04106fd10561f8841488330fc420c4acd87fa2b321b9c34b06e5018e021806288570fe4215442987f210a2080c0450201086e023821a8433011c10c437586960dd21bbc34b06ed18ee1ff863a8a370ff428d4385869a0e121c0c34d070118f61ff863c87070d341c140ff808a03fa032c04300c91cd63438734970f186c5c2c5410ae92e0e2178b8181f2119238cc71900f11bb6376800496ff0d541c74a298c9e196430b828914d91ec612282568eff1e543bf4779908e1de20bfc0ad02fd1ce64238a28852b0a8414a808c8ddf09140f0431f825e00143778738863b0c7c043831c8ecf0ecc31387b1106a2032189c23b07660c4c3b34003825e000c11d4b7d87ce0fa412c4ac395861a8a4f8c92513e12dee1ed83e70cc515be300856e96f3144c2868a6c96ef1ad434f86130bbe198a5bac43d08812dce5b980788713148c1c4846296e71c4c419874696e30ff41fc853c8f0b081415d430f85020a24187878500f11c66408871896df177c34f4b6d9252141c49a4b638c0e198a5adcb5b16c50de61a5837896d71694318866489fb050427e4b698c5e17d43314b6784fa198a21ec66f087a157a5b2c42f08892d8e332866707ce175c1e34b618c261ad25afc3e107b60e825aec2ef15b52d6e1a5834d074127ce1dd89f296b30ffc1fc866496af10bc2334b55881a19625a9c5af0acd27c6432808c923f1a4c48f89f096a307b41218254969f090c0f04b4d8272056a5a5c4350a02118a5a4c83d0d3d1ba641986e900091e6e417879a968f03e408a47c390760d3c3e18440968b03d408a470b905e1c2a5a1c6310af52d0607c819708ca1f4629386fd8dfa1f4259fca6f022d2cf650387549677132c35147b98f720eca59cc66d0d4528165208a0506612cde08b8adf066d2cd62a0858b15aa2c042ad476d908e1db415f4b3389e6115a598c7e70a552cbe33c84c308892ca617882a7148a0cb2592c0f701ea27fa56bc2e515ad2a1e1aa8a869607016c206839295df19cc2224ac98cf21a9c561cabd0889295e52b8658955b0df42bb4a9b853a0a4c04647698ed201e2545c1970a551fde34f8a9b0fed28de2408b0a8e671204577427184e21cca4fdc6770bce1a8239ac0c50d56) (ReplayFast.packedGroup 6 0xcee02d85990465000e4a586c113c21b5c4ec86d913822684445896d054e2454001833b11ae290c2628197174a11f439587c10fc62e6c26485270a561dc4281884b0d6a185c285841314d90cee345868913460cec3c082b103fe05840398b908f03268c1598ae5002e0d42001c91512961b044f086d713b21b644e089a1111625b415385df0c16272c0018a43032e03341538ba508fa1cac3e087e31452046408981e503ce01544b14003922a182c4e585df12961b5c4ec86d913821b044f089a1111625b415388d70f02031452180028f03183c2fd89a3154a05840ad806f172204ec40e40038e560a9c5d2847d145207940f38ba1031e067c3c08b9900f21c643b2873b00052e8608c811300aa2c92514c8170fe21f043aa85950cf60a9c5d2847d177e158c2ad877106b619bc42584450d6e12d4285851f145102e603b80b917412f1e027822e817b10cc07a80bc978b2424489860317792e6e23e851d032e2e6a5dec00d17792efe2ca856306860d7c5cc8055051208ca5c7c0150fd92d6e219844496831b4c35f894e81730b1c05c88fe905b005c00a800d10211cce36988fe81731ccc05c86d30d7e2ad205cc7330da602e44a04733858e0bb634586af0c1e17ec49f896f002e20b205cc6d3171e1afc3678937127a11f44a7894905da2d0439982a7174a24f449b8867148211f4153876f0eea1dc45df877b15c2212c39d82d90d6e05c425280b896830a9c5d2893d10ce065c0c7819f0e3201e439d87651482000e3b787710ef6212c16c82d70d6e1ad425285d100050bb615386d30d7e253c3678949174a2e3c23e893d126e219c3c08bc505da1cce39980cd168213145c4804b009e01545cc8a030ee22d6c42585a90d6a186c4a34bc5854e2e9423e893d126e219c3c18a41177f1dd43b887eb10961adc35a850b0a06185c38c86f5082613042954781832e063c0cf82ed0f021c525d2c2090c3e0aec51e86b497430b1c44f407780ee152619282d286a303ac06d881c839b24945d0407780ee24cc48b82f1054e22dc1a88bbf136e073417882a7116e2e942a48a40961b016c14385991619152623682f1054e224445b89a5111e26dc3b787750ee21dec57087a9109615244e1848f13120e0421780f91706016c233811509fe045c1be80c50a7606340ce89d502b60584093806d00e61a0c215863f178a2d0c4f14bc58d6a0b7c1338bb18ba201e440986268a93280c3c487750f522b843b9872708da0bc445b89a7134a25c444789b70a3a068419a828504fe0a1c5e1842f01f22e0c225849715fa045c2848387018a03240678225045201e438e86f702b6058437888130f4201cc0e4837f104e15242ba813b002a171c3144ba5839a0bc415388b714820bc445b87730eea280c39387a90f121a145d289c30a7213fc5c14ba58b0a068419a828713b6168c2dc85ad13aa26244e6820d149b1504556435192ce23620e6c68105e20a9c45b8a4105e222dc5018789039a278c36286c313862ec44ed41cd8ee2212c50187890eea1ea43b987250dfe1dbc4fc877b05e222dc4d28971111e1ad435b84ff149a270c36d853713b61004143861f0c36185c19a818d033a1c0403c871d0f2e1d943d081cd0f7211cc21780f908ce0dfc02d859906a20e4a526c77110960ebe1788ab080ef01dc1d78925113a29345d0c96f1741293636886bf0d9e24a449a892f03420bec14383350f1229445b686b6875f0ebc45588a9149a1afc45c86d1115a0bc45d28bc38ee22f064258ab0974b1b3c45982870d7e22e436888ad114e214c45082f1054e2b6c55d82bb0412081c5d28851109e1e4c3a687a9066a068c0c8871d0dee1e8421780fb08de141c378846306fe1664206805306ae0e4a5d2c6bf11721b4455888ac949b25bc5d243af875e29325dfc06f01d605821d7c6cf0d7e1b4417882a714820bc43b787730eea280c3b8877b13f21bfc39287a90f12212c5df83af138a2ec44ee43af85e21ad435b8507075d02e609780b901ea044a1d7c3f705e221ec4ae89bf050e187c30d8617066a06340ce870100f21c743cb87650f4207343dc8473085e03e4233837f00b616641a884050725073615383af093e129416f823b0002081c0e6822b045a016c087810d0b2a0d8c2214bbf935a2ec44d94bb7880e29b25bfc59716fd293635786890d1627ac2ef860f0c0a182c526896f176d293617882a707fa0fe44cf853b050e29344c94bb785e2005400b80190fda0a1c2ca8bb90ee6280c3b887450f12212c32c83350d6e10040d084ff0a7620a25dac5d1176700143b2823a92df1abc344868b0c1e003203bc07712de03ac0b0802f05652e363d387eb176d01de5c68bb3076a020404483bd00ee05840ae80db027d2ece47e889b05e20a9c5d986d10d9e2ed25ddc1a1176d2ece17886af0d121a2c4f58bbb14061dc43c4884b0d6e13fc5de860307ba14ec5d94bbd802a005c3ea4bbb85e22ee61538a40976f11f402d8599081a2bc41c9843f0a552ed65228bb3921a244c5d8c1a1050e0cd2580c05b0b320a1c57f8b0104652ebe0f189f696831b4c35f894f171e13142368b4092ef065c262847d12ee2c5a5d6c6af0d121a2c3078b9097572b6c53a822c97330c141538b991575281615382f114092ea63c48ba794a22ac25d2c6af0d121a2c3078ba3802e005440f4ba18d5e))) (q (q (ReplayFast.packedGroup 6 0x1cbc3f34c93924e16146498cb5124216a44964cb58a82179c0d084c308fa0a1c33c8923123a1a7c41b8843166a281c38281e303ce07944f489f7174132ce2c8837d071e0d3c2b34cb18a0e1aca569c6770bce2b4a657c7cd14a2118c5f486b2981b078c115443d88f6130c33c86a3107a1fd43e2883706aa165c57b8ca9194a11042f685e50ce610cc21e87b9181a079c37c4c878cf203342678c8718f132b62c0857b04f709ec10c4cab888e28bc08a456f840215ba654c3550b2e156433784408e7b1b6c211848f0a7d173616c80bb025f0b5c16c85cd025e1cf43dc4ca7819a06545784ca58cf210c425d8c830d45328e2ce895a99431ea43ba495b8b0215ec31c82190016076c5ec895b0ad5320646980eb19012a262398a88993f1b1457a4c9d81b60aca64dc67908fa130c643869e99330fc41f98c1f17a20e4264bc7250f8d291e1438a4696cb11cc5b24a7388fa104c0cf8a72992711f42f3859500b60d546494c95860a0a9c5588a3d1481324e33c84c3081a1a7c1c987a71079324623e8b2e942b19e42618a14991f0a9c1828adb191b28f403b4c8b8a760e7c29c4c8986060c0437b4ad385ca0a1c5694c87907a1f142214c8587ca0582641c83d0f8a1102631c99118c5320646980db101131fe0d084c30a5611041e5841682cb0bcc0b2833098fb03ac06d882a855b0ab42a2871e855f0abc219871e98f709a4132822c98f30b9c515416582ca0b6263bc2650ecd31d62a1855895c70a9c5714c47854e03dc6234c738f6615143784c7190ae230c5364c6f857208c2636c27f05fa0cba635c7f313f20d7c0f38afa98d30a9c56d480b860a1ad2147c76b051d17be2f783b31015319e21884408c47188c35a4c65910e25a45364c6390f625745364c61850a067419b4c5f831e03dc08b47b58c2e1ad2269c7b509a505b60b682d898bb233c06d80eb1051316e26685eb0d3d31661a3834308810d8e0148362985f15146174c578b3e15a262ac90710be24045364c538d5e180c2f98bdd8d162f72628c2a7060a2902627c2bb16620af2626c19d0ded2f8620084231312016c5f04c4b809e079c11941cb8466072c1184c498ba208ea614cc290af9311e18182bc98072ff460185e90f5517862f485e10aae1ee437c84330192111a622cb2d0829310e4d38017001a0054413483b931e20ea620c68b17471a24454800d174530fe344868b10592e3e61b8b8e987b20b43018948987701540c98118987318143078c34986f17f43048c35933e005c006801500312e3e4e489970c06005c0068b8e85db0bb447f4c33850e23fa618c30d06161c52617c1e50ab530b606d80eb14fd30ae02a819d02312e8e45486890d162e8a614c20503c608b2613c2e303360cc260ac1f115ca005a26acc15088a0f4426a401f845a007c1184c2581b603ac40f46198dda1bc438a86190f65303e1538c0e984712d42934c21807a00ec08b4c1f87e20fdc32b4c1d879a0f2c22147d987e20fd42944029809e00a411946f58f560f4622283d1088d135637a87d909a9306e1a38343088d30660c682f30661305e142819d06693056218849f0889304e2528c12861305d4184416982d205ac35b41a796e6069a609c0bb063d30461fb83f50d65303e1a383490e7130360f28545087a1ce2183c3071817187c35a4c0397fa158c1ad87aa8123000c46f88ed11f223dc04886af0d121a2c5ee860f11b92f764758c0281232264471885b11d21b4c36886bf0d9e238447788fb11ea024445d88dd181603145ee4c0b91d6056c0b08aa500e601bc3ed813b0d1200525eecbdd11313026309857c89931c844254091834211f417882a705c603342628b090f121e2c3c88a030ef229443a087eb05760b5c35b86b502a2132429582690ba202444b14bdd81f2141c5ee475185e20a9c198878914061de45288abb05760b5c16c8c010d6e1ad407a80f704d2074c252812f04261d4439d4c0788da2a22602c20111b9300e0068017002a1f6a600c2f500ed07ae002874f03d52ffe30d86b297fb17842a1855a97f710c425a844497f3185c2f0865086130c2435b4b5386ce2d4a5fbc9a30d5e17cc301868b17212fd63f5875c97e708b4102857c810f021c03e82a497e32954328483b801a20ea5f7c2f516112fb609582dc905b24fc4164beb88fe2f2a5cec00d17392fa61bd8be78c2615ea5f2c5850b661674490892d0c3620825f1c4170dd61eea58bc0cd098a2c5c39689f915ed2f861aa839297bf06840ca88ce97770a1c0d08bbb06692f76217847d15fa11945c6c7cd0e55208620686571046206c410870517192f6e23e80cd098a11125ecc59d0ad12eee3c887eb0f1a1e9c3978bba8c7715ec2c0827b0c752f5e3598a3b08c52f2625a84c10f711e5617a832f108a01de30d86b4800701dc0018bc88e8f03e421784730ede1dd44fc8ae10f52111408a81131706127c02a816b034e14543ca874697ab1bdc3cf837e97a708342c58bcc97a31e9c40d4bcf841a2f362a085769797165c1aa8afa9793277c5cfc2c71299000e03b8003172a24c2360c00d173d02e62d4857c800701dc05c894b00060c144f086c11759000e0018bac977f18143574bad973624525c8c00d17212e6e4d1896f175928a603c87190eca1cec11d812f05bd000e4da80031169258e281850b14d91e0602a819f0231) (ReplayFast.packedGroup 6 0x70e0e186d1039a23f20e1c1c3124a13a426c86c1104317ec47e45c18ebe0cea0e1c6d1038516ae0ca8445145e044a0e1c9250d5e1a2c34484e90d81000e4988821124e19e433d89331256339c49882c719b224a466d8821124e19ec49586790b56170461688bf197224bc53f889d126233a446f81c3000625dc27c892107c233762d9856699b72084493867b125619e44998cdb19b32084493867919b929fe2e085ab01ce035c53f4cb99262249441089270cf219ec499892b0d9e254e2d681c6904317042d580df01e229fa2e0c9310b8220844998677125616b42d9892f124233a446f8679124e16ac074889d00b603bc45f80c5058e246c1748195148e1e343978479023120862e0867f0b8233a446f8953125e2e04493867b125616742d9892d1242339449482cd058e2274410891a970323f438381cd0bf632e24a9c5c10b5a24ac33d8927124a1c1c30185f30d16005a383c6af0d1232e22e0c5c119d622722e0c9310e0e33a446f85ab018a254c4978b81126619e433b892712560ac407782c7117e15ac48d82e9032a0da452389210f1a016c2e04b8d88ca2e340894b818d0e03e4383866d126a2e043ba82bd05f62e525c0c0f919d2237c2d580c515c21ea408a8b8100b61b444908ab3891e1a124a9c953156624cc367892519b2249c33d81c7125533664a98ab312661c1c67488df0b56121422784891242016c36785ab058e03bc48d86af17be03e43018cd8956716ac33c8677124e24ac22881f50ad5254e3838ce911be16ac06286850d9e1b6c36e89331252246c33c86770342249c4958ab301de28744ab89528e0f11b423c8921126211cc4938707125e2ace49885ab0d0a1b3c499867705622a64495470788e6249c23c892108da16ac07788bf0e0e24cc33b892b03ea2a62383c2c7123606543428ce911be1afc559870699d30b2c4984cbd93d22c9265cc92509ba32e25f2c197022516ae4988a6312620b342d5466b86fa32f22d5cbe50b56249c33c8933126219ec49589250cd624bc36781c78bfa071c2b3466b913a24c4163891b0cd60bec677466b92620b1c48d828719d224a40d0866a99df16ac49386790d5624ca676c7a9100920862c782870342208430d86aa97cb16ac4938679126624c433d892b058e246c67489290b5a24bc675889d050e06845f286aa99d70b344984ce98b56249c498867b125619e44998ce78da23396492868b0d12336c3608cdf89d21aba669c59700b62c361198b07022d2b465f88cb094c70b2c46f45ab8b56334c495867712662494568845b09de33822d5c93119a624ac33b8933124a16ac244836508ae13746704a3f859a2272383c2870cd71c1c19a45ab869e24c4669892b0cee24cc5318929124219ac51f8457127212cc49785930b561b4c35f891b126a0b2c17d82cd11be22742408b0c8b57103434285ab058e0b3446f891b113a016c0d08481072614ac3f4c7250fd128fe4988cd3125619dc4998a6319be24c4246889d19a624ac33b89330da61afc48d893516da28fa671c2870675338634486c099bf24c4246889d19a624ac33b893314c61a1c4f582c716da28fc48d466b92420d3c4988cd3125619dc4998a63125219ac492892d0b12337c23a837d0d0e1a245b686c108c633143e9848d0e4a22741c782cb00b6237a66fccd3125619dc66ec68b1265336e49285f70c121b02669ccd3056533663368925022e1cac50182bd05f6247c49a4cd7958a0afa66ac205041a16044964cd3840223f258fcb1f066d32e627786c0970319ac5b68b8099430be45f0c19106612d9e3a2878e8b831cbc08c44bd948232845c143838db61a142d185b9070505be0b78415859623e20b7c16f139a16cc4c484150eba05bc4e685b31312016c2ce89d516ce276c2c282c7129a0a1c65c416f96ce276c2c289a512e2223c0b789d50b52262420a87f9097a1f2c3828be0897b0d5423f867b019a110c2238beb097a19bc0f38cd4882b2b845f0416f8a9608745b389db19a616142b885c1173e0e1c66b835b06be150428e80cd134a25c44478195050e05bc0f28557187611cc20a4c3b850e083439587311406281c37f89e90462015459282bf058232fc17c8714882b2e8461d811313d2187407a8a070df2205c3df84150ca505be1438ad50eba2b842398ccc80d3052c0a8816f00d21c3c38a4cd788e60b1c4a681950cf603346688a8899ab15640f285e096cf334c2c286db0b4616ec2dc85ad13aa23e44c489cd08fe016c1aa820d16ce2f866538b9e96cf150433d872b0e5a1cc450387f30dfe1c942ba855904622f8430985df16cd334e4e18cd3139a16b42d985b513b626244bb88f899a703344e18197098a11f433d8b6519a31f2c667c705199b03e40894ccb8e4e1dca664c45508ae00d41ba4cc789c6107c29f4cc588b20f8422b4cc3809e032c08c4cc188ce11a421b86f10a1f1ecc28786f6997f0aa415586ec997b164465e86710cde2b6c6508462997b08342bb8807100a1ddc3d48adb0ce6118a5b1c2a108422d8a65dc0e905651f4623e87d11705297e52f86a892e722744978b95124e25cc49482870b0a19fc34185390a7e100465b8755102e19642f3892b0b661674490892d00b632e61068230996f13fc649c7cd170525ce493847d0986068447e8c93125616cc100892113ee10344b98af0996b)) (q (ReplayFast.packedGroup 6 0x1ad41abca3d058100a61c38973147e2194014892f06ae0bdc17d89350d861a144ad8485070224a407c8b431a31256e10e835705f624d44b98a3f005224bc361868508da016c1c3886510c62474491892718761eb43eb8bf11256256c4968ca981f20df45ab495b8702256a5f8c2fb126a25cc51f86c30d0a11b402d8d2d06aa24b41c7837b168500a651f8479147e016c0e189330052249c1ab82f717e2121449481a119f203e428f85df0bce2c34680892c97e30d5c17d8935147e25cc0e189330d0a1b144948cf90bbe179c4958a1b11f90d5e51f897306ad18ae60486b4805325cc014862a8e6f2fc435a462b947e0d5e02d838710ca0e0407c8cd5026308c453a82c0805328fc02d81c31266218c48e892305ee0bec17c8c3b0f5a208c014880d0e2a104432c86570722178c1be862a8053248c48e8863147e016c61d87cb12e600a41188755140604c465f82bf01f228fa15ac6c50d0904c651f8003019e0d5c54440298e6e248c48e8863147e016c61d87cb0f5a0bec49a82f908720e1c10e81c31266000c106820705720ad44968aad022a1cac39886ff19c604c437681e7005224ac1c7837b12b504c621980bd088a1284267813098770be417b87050ebe31bc11881cb033a0ae438a8115155b032406786ec92e728fc0e189330006218c48e89230b0a2ab449685a90b3a168c490892b125e016c2f3828712e60bdc17c8c3b117e33e44948cb7124e11fc1aa8bd1080a104438a8ca90e0a1d7c11881cb18960ae43768d3181920452654c3550f961fec6548c751a5f12ec5364bd18cb22f441c94cf9850e016c24081a1081a19644118c6f8e0a1d7c6378116996f12145334c3b850e06541748a5f148e12fc268878b0f1e282c3a28d130cb210445364973955a24b42d1892f050e070c499859d1256179c51f85a91242016c2c28003123a248c61d8231189632dc3c5878d0f1e27e43f98a0b0e5e1d1432c840d082224a45988973124e121453388bf05d21a824b9c1c3126624bc2f38a3f00b6040c001843908fe32a408b84b3030e25ca65bca3f155a24b42d4892100b616142d1892f050e30ec11882090b3a24ac62581cb038624cc0018863123a248c60b832f066a28cc59882e9031a24a434188bf0e2a33e43768a67124e11fc06484331955299e0778a6698772ab449685a3125e0a1c0e189330b3a24ac2f38585147e1d543ac878d10360cbc19a8a330cb20ba40c38929080219fc34188bf0a7e14f42738cb7124d2ab62c28a3f10c62474491820d187624bc2dc85ad124224ac02d8d2d155a1e4c3bb875f182e0aec160822f04620aa415580f703ce09fc4ff4aad8b0a30ec49785b9124216b44958541041a2ab2696c541147e016c1068863123a248c6968aad900e2ab2696c2f905ee1ddc3af822f0462079c0f28285164a1c54694ccbf057d30ee1068585147e0a1c61d892100b608c43aa8a031a5219c452c4d29947e0a1c2c2820d1876248402d82310eaa281c5564c3b850e08342c28a3f038624cc0018863123a248c2d9892b0bce150459a81e303ce079461d8d2d05ee0be46948773107e03e415f8cbf0d421c541938055056603140884d2d841a28fc69487731a5703e41604d298b6624ac2a081c31266179c143820d0b0a000c37f89fd0e4e1d1411885590aee1964025834f06f6100434183a29a4f01dc30d8bf09a4b1b0c3424d2394161d5a690c28503460cda68fc2fb0c360a1c5184d1d8a1214045364d1b8e4e1f1a68cc51f1259345e2448aae94af179c32c46a994ae1aa268ac0030d42177c2f38a831255344e2f186a09a03078c6804d118c3e185c5364d0f94a21ada686c33115be045a685c197143d325e64b83929a130d3c683c4b308a9341634f88390a452e1e2c38b869a0701dc35a8be712592d2e68186b68a3f016c2c8837d08ea000c431891d1246068408b872b0e5a1cc43e68a0714161c945a5846708d20e4433785090a3e100c20789310ae629b40e185c90d3e24ca681ca3b08d134065ec892a956716e45594cff8b5a15aa509c6a105f6284a67ec34f0ab133ee0f182b299f30d3c1aa8927090a03bc273845c99db33b423441cd881a14a20e1c1c3058e246c0e686bf125224d45b682fb17821dc451c8b23147d33de35c8a5514fd33d632486b499e703e408b4ce597b233942b34cf1885e118a675c2fd05060cd266cc4dd08ad2ede2098bb6964703e44a9c477148219cc23241cd8596073246fc66f0ac11c1e2d6856707b209ce333865d04e618f20e6c8df12a624ac0e6892f164616e44908ceb059a22740e6892f038624a43838cd9124e2c5c45f4b23859a22740e6892f058e246c0e18929124a1a2c34489eb0d820bec3018b230cba199c309827d0d6a33be4228a3299d7181447e4ce997521f22673c673189d254e0e6892f124a254a672c03706e533862c4854119c107360e68a629703296c19a4a7f881a166432b41cd839a2e04493482189122ba20e6c2c71236070c49481cd117e000c21782cd113a03e40668bdb145e2bf20e6cce5104223f449281cd0c1e29fa672c2c712360a1c0e1892919b21aac45f82fb03362ea419a4707924a1c1c2f986030d161b02670c7cf0fa61fcc39287270abe0e3c110857699b715cc400884b1961336649286af09c213d46704cb9885e11142318c2d93f21f3a53fc4e10d81) (ReplayFast.packedGroup 6 0xb9c4604839832e132c29588390d4934d63fe865095a3161c30d8ad085fb0bf431286b48fa7179c3e94d338a46190c6584d198fda036c46844c9875e0a9c2644ac38cf22b0a68ac9db0d7e2772681c3e306f1336e48b86bf12311b4e66d86dd0da6276a66dc9490d9e253260bcc17129e1b0c4a44cd58db61b7c4a44c7f88ae115406f834a98f319dc2f3864c98e730c438a850b0d6d19362a085870ab51926283864d196219243228d048c9b21244278a0b0fd61a7c3268522973b179c5ce4c178d8e1b744ee4c0d92861b744df4bd78cf231e25cec69f0c3620dc5038b958a82161c2ba4b6d96da11cc23b89ac96db22ac23788ac958b0a9c1728adb158a1a8a016c02d06f12cb62678b6496370d542c98657103227e43f98afa9197232c5ce4b0586fa11d42838cdb0cde2f5a577c9a30bee18245c84a6380b6120408c4a3f8d1a1a5c621427984ea09e40f049ff87d62c6a4b9cadb148222c2498c5f50f6124ae2f286a09253111c33785589247150c6394797897e1a8a374c6e90f2e0d82490c59b1439092612e82550bea092248fc29b15c924762cd8b4290cb000c4984863940627e457782bc8007000c531470786e60eec38347d38b0e349a3d0ca0b0f33130c351462b8fba1452253c209040e27fa1b1ccb5022d000e0018b94838703e423c837d0386119c339866f057e332c2bb41c38fae1f4c3bb8727057e19c42bb40298b462d0a001c1c3126625cc0148921094e0bec49a82b512520d8c49384890c56129c17d893512e628fc014892106c6249c24486850d8624bc14382b5125206840e18933124a000c22c8365123d000e00182b101de22fc495864b85d2297a315c4b3099622fc296c0ef08ad0d8e4318923094e0be417b852d0e3a1e8448e81c3126628fc4b9802912420bec49a82b51252068438a886506c6130c23e800301f20afc106820706fe2ab45ab8c2d16c914b651f89730052248425382fb126a0ad4494847d0342070c49980550a5a24bc53987ef0e0a33ca296ca3f00aa0a140e1893312e600a449084a705f624d415a8929098611f40d082ef00061b0c07c87d1022e13fc39687310d7a27e437f863116ca24b4062820d0a3f30341594363947e25cc0148921094e0bec49a82b5125211f40d082f905ee070c499800310c62474491877515c20d8c02a8cf286c7068423e84c30eea1fac2958b2d0ee61bfc3b78a0b13f21c5438e87990f7e147c14384070d3e179c2f1864b0f560d8c25184408a3f068423e84c30eea1fac295876f1416105c1e7869e894f00a449089730c5624bc25389350a5a147a432c47d0ce60aa465f8aad009e2c14648452d891e1b6c34244a78c5624bc296892710ca129c1bd8029124225cc51f82b50d8624a4342847d070a0e5c5b580f904fa31fc5ab462b805224844b98b6d126a0ad4315892896db14b449384a706f628fc0e189330006218c48e892316da11cc07c8b5705821f5c3e78a3904121e4c505884b182e316c35a86b70c2e2de25b6c1c3126614b44938a3f0006218c48e89230ede280c3b88a0b0f12212c62d8c170d6a1adc30b861f16f118ae143852d124e129c1bd8a3f038624cc48e892314661e243c88a030f9a1fac539862b019e339c225492b8bbe179c2b4892a8c5714b44938a3f038624cc00184c314661e2c4fc8b648a5b00a44908973147e070c49984890d0a14b449a82b50d8624a449781a1050e0cd43c4878b1406282c31580ef117e132c1748b39148118ae001845708b212cc1b4892b0bce1a7a296c52d147e21942538029124212244b98685038624cc3588cd5070a2db407c86db125e0a1c68182c1040a34543c48a510c5534560e1893312e600a449084890d6233545b686850db624bc1438ac705d2299c45f4d038ede280c50587891a2a0cd41748187117e139c0778537072a117266ac4a706f628fc35b8851109e1ddc3d480f9148219cc235452d89fe00a4490848912e61a140e1893319aa24d428f86b70db614b4428892f08ae1e4c14380ef158e0ba445f4cd5947e03e4253837b005224844b982b50d8624a44978477050e11a463fca330f261f5a596c1a108fa130c29344a7805224844b98a3f038624cc00188631246129c49a8cd50ede1dd450189f90f521fac3c48c17056a24a423b8a33050e09fc49786c31a2e249c2178b8318fe142459642b5891e0ad266aca3f01f225cc66a82c09a0332fc38a44a7947e03e4014892112e60874081851f014e24bc1ab892d094e0b044a9c2050b01129e10e8a3f020625cc01489210a3e029c49787711096340a1abc20d06ae01da053c48f0db6108c1d083a9005a018c05380a90e7a14f42538b588a3f1ac451f80f912522db45588851109e1ddc3d48952805325cc51f8865070e016c014828704fe24bc1c080f908f2340468c89351a5a24a436d851e9a5b068455881170e0a214228fc973005209fc143892f070e21941c08d011a3224d451f80f90d0a147c496857b0b02184c102895a9a331b0c342851f168624b228fca3f08f203e4106851f058224a43ba84850f5232a44934d01947e11e407c8287125e016c17d8329126a045c3958b4314061f34496820d06fa0afc67cc67308cd30ee35b8a770a4d2fc62f281e513e900a61c38973005216642c8892f125a28fc432838101f22d0c2c0857b126a081430982fb12b7)))) (q (q (q (ReplayFast.packedGroup 6 0x367c6d28d9b1b52340c6ce89df0bbe0a4c128801b11f20a4409b82e102fe28fc1a3c3e702b9006e4a689cd136e090c15980c501c622dc5ca894d003608742ba89d50a8208341a34b9585f61bea2bac94d0b52078413782a5015202c46d883ab0fae123c38280f915fa270a1a3c67b129a006c1a389db0b2a09f41188055009636ac0f3821d12e226940e48d2b0ede1dcc3ba87f30e4e2b843d48559069e36c44ea8b95197a186c57e89e30aea270a6d8c5a903c209bc15280b1074a0eac1bd846d1b5b10bc6d643478eaa280c1a389d51b5f083469543478eae1fcc3aa87cd140609f44ed85951b56079c10e89a50b520784102826f054a023c05480b1068e27b42ac834f07560e94236837b1b5b03e42334dab83c2081411687550eae280c3f989ed0ab536a61218d9f05312d3e6ce8522853307c412d4215842a2d3a148c01116a20a641484da7939627642f389de8fa723c447a88fb0fa623ca6d2c1f31b32096a575c1f30c1a2baa6d1c8ef050e26fa6d0c63f1b2a164c4784d998bf236626cfc69700e6228a6cec60f0bf6005a5a5c8ef11ce23cc44c850706fa03e45a54d9b83e2289a6ccc60d002d163647788e70b1a23ca6cbcd971b32271c2c789c89b33162c2ca89d09b2f23c447a858711e536566ca85950b3226026cac9c90b2e26126c9c5e70ac536464a786c51285363e4f089c10d9227626c6c3f70e2a01e43768813003e0a1c3144d8b939e1b0c4e4458d91ea163447d4d89860a0aea535c3bb14d5361e24489e49b0b033c6354b5b81922d6a699c5031a65360e1ec845c9b0319941ee865e9aff17cc3574d7d833e35de02a81169ad701e44094cf3941635d2651c5bd08512d3606b81b516992ebe17d89ce96e71f24537cd0f0f1112de49586a10d4617b425b8a6c8b7f132c0cd850708ea30ea26acb730349006e4c485bf1386276c2cc828700b611fc21c89a5111e25c42ba89e305f62eec0c6819d032a2ebc26a82090e2a29bc106898900b6275400d833b0eba2b845a34a6f966232fc08a8a6f0579006e0f1801b03ce257c4e644d584621d543ab8a0314a227e415d866d0ce61adc35a861709a92ebe06480cf020a2eba5ddc28700b611fc5cfc3350f1a1cbc67945bf93b62eec17d82f11af2278a2bacb9f0b7e1b1424785750d0916fe21c85bf1af12ebe25381308b7f0a9c16688b705e2105407c89b70702262435889a512e2087402d8d771aa2276c52089d5050e16643b98a03194604c437f89cd040e312c1aa847f00b61cac3aa87a304620e4c1048411164a045408b80c9031a129a2bac585091e16e464f85a90b7e276c4e689d511f208345d78d7d0f121f04349893305e208342a082870a3a0a9c56d87730eea1c9c3d485750c2a35ac46c8a67136e19ec5c1842f08e613526b5c19505c60cb25d7c5b913b616a44ea820d1afa1d545d78d6a9afb280c07c82c11af70bc46bcc69310c935de4f18cb19ade23e44c483811aa200a44ea4c098a8208342c585771002212c35b4b4f83da2d3a360c11714de0b022f0c2cd116d111e33d87cb0ff6111c5d7855e8b57081460445238c0e17d462144d598361352231c0cd0b5502f606480bc87131a4c34786910d8105ce26186790d4620dc5288cb108de1f34217850708c620f43e2844110821fac1c48ab104d62b040b983f7007a149c291809b0dee1e7c1bf83cb0e021eec30d84168aab15542f044d587ea135230cc3f70c3116ae33c85aa980719ec6014d678076359a6a1c3431a8533b623c8cec925319ec4944d758cf21a7a688c3f71a212ede1f88bb69a3b19dc3504ce787ea3472253c03f094d0d1e1a38ce68a1f0fd42874b7987ea2de24b1c3f512c510b6547842c9a7f11e469f4d3d8cf234f25cec67717391ba61a186e88f4319e43d04c65933a3192638c8c918e135ce10e80909067181c41948e590b623926b8c2e7167532a62388ca8923f181c48f40a78b72029a1c1c0490705316e33c8c5a817b0aac05e47b18bf21ec2495c67712552a1e2c48a869adf1b6c5594d258b4634925a9c5ff16a52f1661c8bc4981b33546064c7d81de31f2612c0e3184930e62fd8c38986f17dc61b4bbd8dae2efa492c90917791b0649286c09723268c5c84a3f8d2a28fa417c3e5105d0e1602483848f6307cc3d84d6d82c2056c03781390fc1353e4d5800d1a9d35ae2c782870459359e02a8d669ad304546158d67809e34026b2ca411ac71ddc3914a71854e0bc45384d61858e253a2d5c4cf0b551ff63fe85789a37150433d842f06fa11c41aa85771a36111a383c2030e0e159a6afca07179935766a8898a9ab702ac0314be581f211dc5f24ac585e22b126accadf022535461068d509aaf177c3524d5589ae138c00b4d53859a22e26a8c5910385353e4d58017002a1f826a6c78d0669352e2a085890ab535262fd86ae9a0b141c25e4ce5881a12042f385071a09325e2bd863b0776175c672438180920e02582cc97088116362c6861b16092f362c48bcc9a8f103c0d1852a9a8b04e40af46fd8dfa11a2526c5891499350e1a9835913e934fe2a0858906aa19ec6548d3f0abd35061aa867b0abd346646880eb1a3119d623387a90ce92b2621784cf019a2b2269fc7a90ff133b61be80f919da15ca41cc481081a20e2543c67b150d34f650586a29a7704e40614d3988b2115c1f083749a6f) (ReplayFast.packedGroup 6 0x2f61748a46811708345c3408194f201da00fc9090636007c4d386bf135602f4040899b191e0226346886481030c6c33f8346803f02f4163893f050e08744aa887301160fbc2a583ff1336086c2c7820d0102347c4d58293065e1e243c68a030eb22b6c116801f05520aac0e780050e9d02061008875077a022404083bf076a0ba417288cb10ca327458e80eb0f0e20c40f043ef858e24fc18d869b017a0a1c040821d0c7e022c1528875077a02241df83b5132e18442f3867715ae21941f782e9119619fc1a3899b166a078c1598c9d0e1d0fbe33b80bd0bce09e44d58293065e1e2c5058d1c86370b1c49f831b05f602f414383ef1326141c1fd43ef858e24fc18d82fb017a0ed41de83bf07de232c0448081059a22a40df819516e2123c242897b1776263a1f7c3ef132602f4163893f050e0c6c28382fb07f70fec1feca330f12280c3e68b2287f3078c58f43ef859a22a4163831b127e0fbc247868312f60d1c6a8899a87df03e405e82fb050e25541f783f907fa14f429a818709ce0cd44c787890f1a11cc50187cd0e5e0b045208b83022e08242898d66914719e41aa85e7088220ce55e869e8ff3061c04847d396ce195a1ffc59d068d0c6e18d89aa817b268c05e83fb859a22a205ec3fb133e0fe41ff89a30fa619fc330827d0d8626ac36d8993017a24fc17d8ba914651f4e4d183fb133e0fe41ff865d0b76168c2dc88eb133635444bd431b811602241fe83ff0d7a1a4c18d4293876a0a4a3a6c2f1184d1c3e12b80eb106115960d1871c873b116c22b8565006e0e741ba4523841a0b02290c2a71b110fee4d1899f07f6265c300890887f72424290899f07f60ef41ff8c390a461c3c4cd85a30af51c3e2ef870e8e9315041be8a97150d1c3e387821d058e24fc3a4897b0b720b346b788a9132606843a6898f0986141c3e8474d87f602041fc848907422a3c1b580628e931c3c163893f0e92263c1be874d1326141c17d8c088e9b022404083f907fa1b6c16684850a6a2dc427381be8e93162c54383550ff21d3416688a900b611fc1be838e8e1f26ac361869307fa0ffc35e808b01120b1c18d4333850a0cca290c8eb0596268a1a3c3fb07fe15ea149c2f107110a460ca8b2884f32b1c0d2ca0d0d4102f616389a2815313d4270801680d7123c1c0402b8486367c6cd801b11460f2409b8215197a00ac47088e310b623b40f8825504b6078413e85df0c0e081453e88f504a22264047869311f60bec6d68d2a8057228c09b8279052236a41ee860700161a5c1218d9f1b4a366c68185df042a32f400d81f104aa078412882b304fa081405482cd018a00ac4a08949113e16543a4893b0b520eac1d28b6d12860dec2178b2f185a112a015c1f104f20acc06282cd0486367c12a8137042a32f445182911b52181c12880a903c2081413e83dd00161a5c6d28d9b1a06177c00d802b136622cc0358d950e922612035c8b313660eac4df80f909862bf4679872c8057367c451813704f20a446d483e7048607c412a8215197a181c12880ad02ba049c15980c5059a02a404781e1040a09f41ee800b0d2e36946cd8d030792006c0e481410b2a069417d82f705f21a4c45c8975112626a44dc87150e1e01ac0158b250dda148405e843313161f0464883ab138900ae0f3801f06be013c015875c852304dc65e86970486367c6d28013128909e609b8cbd042a228c6cf824304f218fc0f8825504b609441f380ad1066058213cc2431b3e228c0f8825b0c0e27620f6c6790cee26ba0bfc18702c104de00882431b3e0a4c45180110486367c3e98b9502fe09e40f6829104b604dc1a3427984f21f4a5cacb5104f11f4e6d8801b00221a5c1218d9f1b4a0b8434981370522238447d82fb172a09f414a87d29b6735444c24db1843a090c6cf81f104aa2c1c0f04dab9aa224ea60dcd5113012c1e137821a95b329d456a4a6f89862e72451c697114509e60f8824303c209e410d41a58d260692419c0e305a51d2e2ca867703ce0d7c6c941a5997a08546cf8243034a07c4128c25503c209bc15241a58d2e090c6cf8d9b0036004c65e807f00fa0c8445182e107920f9c1ee8127172a023c0e48251015a07840b0820503491d2602d847f06aa08c43ab89f90fe624a2290c05b08fe08c45838114834b03142f382870b2a19dc0a088330ede1dcc3ba8a030ee227e43f98a0b0dfe1d143c4884b0d3e08c400f8c1f0cb2194419a8521007606943a48bf90c3e1adc0b484ff093e318c29b8d1108da306c4ac4749818a25d44dc80e3097622e40c68619055610cc38b41a5807604240b381a50e921d2c385871900ba187c1c6838b125226e2419c83301c60b0407c88aa9067179c2ca867705760b04537883301c603e44504a6f81c62b62419c03d050e1cdc1fb861f1066344438a84bb197e1a7c691801e9067059c0ba8a6f0669004e65e82150036366c00586970486367c6d2801312c221fc4d781f104aa096c0f0827d0bbe20cc102826f13920a940478693139e2ebc45183c90566038c6d68dab058136b633c876f14061dc4505878910961a7c19a86b5097605a46884dab81f222ba1d5c48f0b520eaa65ecd9f04860044149c29317292d3e5be84f685331fd42ad401b9b3e090c34b801b169e0a6200dc2431b3e006c5cac1f104a915d62398dac8037002c00886970486)) (q (ReplayFast.packedGroup 6 0x1dac146419183e22a9a07dc4c505f6066c61d40238046066c17d89b5098a283c4ef8be10f221fac04fc50714a5008e46b88f701c6008c4da82fb1b9626844b689df139636ec283846f085e130c0b98ab118762144424884f0322068c19587770ebe27e450587a9165e110434f89e7016e009c2ab8553094e08b2011c9b501c6372c6dd82fb08de141c6e788510eee213c3d489e701f603f4426872710921fcc3af8a5101c6372c4e5888b12da268408182b303c61894011868d0991008e3f989f90b2e0d5413d8bcb0abe158c26084b50b9627b43d587b91246082438a856500a6008c142840f013d189617d858b0a822b6c4f7862515aa1bcc1428d009b9f0bec5584db1840224525ddc2e510ca2454159802b03fe2072379c1e71b9d16fe04b852a80bb1bcc246805d1381137626e8bba80bb1bcc246805d1295122e1068a4c80bb01743798439091612346d882fb1baa261c2df89de9bab1bcc02e84391b620bec65ccba917c3309c0444b81850e2e040e648758d1221d2379c2cd0de52bde2d681c68de71bcc4e04aa38b3e2a8a379c6f3059a252a379c2cd0de5283e33c895f85d2283a2b2c1910ac91bce02e846d05f626d446b84c50336141c61d40e58f0a15f2038c03d007e0b0202ec05d091a270402e848d12960174246807111ee1234072846d05f6141c4d0896d1116277c55888511092213c3c9877714161ea407e89e7122a03cc58e89cb0e521bcc43247298cee0b945718ac7050a12da379c0e5091a0acc0ff8be080e30174245812300e100c601883748d3b1a74220400b8b3a002a24acc5b1a2109ee1aa89f916ea2bdc22081e503ce10cc069c6f30e52034a0edc591130d0176166805d138104762c0857b03b609ea02ec2cd00b9002e65685810016076c4af405d929623dc17d849500ba047408f846d150a222c4b689a1070e15c40a081031b96272c6dd89151ba62f84264c865054e13225f0c02b1a762072264c42f0a0e0ebc26488511092213c2a189f90f5233c41bf877719721e742608be09ba707fc1594cb9885e32e41af844099730aec15e820701f61bb4379879d0e520dfc0698cb89ba30aec15e80fb094d15fe30982050afd373e1af855e80bb01744e9470b84121d9a02ec94b11ee12546e78dd105f60e1c283811f020626844458a85139636ec2c58541041a343c3aa87890fe20bfc63683310566068c0f186f7045e157c385835f00b9374624a82fb0a0e11b454289cb1b7610bc2a084c910ca343c3aa87c10fc620dc34689df09861a7c29384410656155c56a4dcf823e372a6ddcdbb1369373610181f51039372e58e89149b9334e401b84589b8f11bc4da4af98cf62be2234cac108d12cce0728b3288d311a41be897c9b8716f46e14dc5801a0dca529c46f14a5370e21283a89b830a1c3ca4dbf846e07826dbc6130d71308e2818c22886f10dc05b84668367141c6db41a9835206ca6dec6b505fa18844b14ce18cf633826ddc67b139536e636786050d121a2c35784f506e136de0b984c3064d33861aa8ce09b6b0a5412e4db191ae12344664da9865e0cc414284d4864f1adc193852696770ba459d4da58fd62c2a5f0c4b50f550bfe17f8be099e3141c6784bd587e62f526cfc03d00822d5a3adc1e50de101c627980e502c21a2434580710eb60dbc1f2837480e31a2c344800d09ea01c40b04b7586aa1fcc4fc8b7515ed36760c8852698f7035c073881c94031d9c6368a0118f5325e2ce8c969b33309c422c845075d32163c9832e8b9b1a5434b8b9109e2321422d416d82da17326c8c68f0d22005a6c4c5f90ad9360e357860f18812a8648a86070bea2e420fcc1f91541355630685f917213476178886485070bdc141832e836706cc0464d038d861b144df4cbd801a005400b87ec81c316742c040d581c2035440e40b18cba02c432f4c3d89c62e4261cc56d0c1a17e45c884d708a9296e52d833694ff0a1c53f46378c6e160a60ac4e109ea2e425ddc4ef06e12e56348836f0ad52dc627884df00292d9e0ad815f02fa02840e24b119b0614fa1b8c015001a005c414436f86e20dbc581c3c715fb005400b834a957b005400b800d10112ade31885a50cb92a6e00b87b68be725242f98c3c90e7130c4394a97935a13b44664a8f9b221b7c36389c494f329e458889e294f31afc36289c2935726e435f89b68433076c10c49a78c6215f24d1c4791305267e55b823093370d3c2408b02932f265c473858911e5265e2cb858b130502a635587350d5a115c4dc401f803e02a2015c01f005504de00f81368027007c0094993803e36724c7c01f1b3125ee00f8d548037007c00d41c7803e071a4b7c01f1829003600f800c802b007c00a4955803e25ba43cc01f10f121b600f886c927f007c54d4017803e005a14ac01f05290a5e00f82968623007c188408d803e0232484c15902c212ac09f48eb8bda134a454c455006a115a43ac4dd09de2e42439c833192120c6344868b17211f4e2ef8bd88f0f00c44ff83728e9f16542ad470f89d21364384c689172116ee23f898688170da422e43ff844a045a1fdc9b711b213c426f8c4287df274c2dd89d0877f1f4c19a43bd80421c220f4c03706e90016002874f03d1007e4d182cb003e23aa1dac5eb0d49007e00f89a2868f03ac037815e8637102c32c4293850e0cba0e7c4a7057d) (ReplayFast.packedGroup 6 0x282c34f85df0cc6095c33382470482169c31e46238f121e2c5288a0b16ed0e2e61d85030716179c6e78aa90d3d0cee33c85ed0c462d2207dc2e510c9008659980fb0042294c19d82fb05962434066819502822a0c27cc27d1b461b3c302868d0d161a2435784f904ef2df41f48b7b04ee0772541cb6d01f20f4a19dca5305f60b2c0108a5301f62ccc19d44f58eaa1d5c5018d8501250f4e6ac833486772db447788cf121a36e44df8729137a368c4ae899107a6061c0ce818d150613d419787890f161e345018759067513d6467890d1b7226fc43d89910d361ad430f87190f060bac16a809109c213d43448370950725744c8885110921ddc3af833b867625fc55189bb0b2a361453ac22d0466313c1048d668457033c064810d020a129c1608a7504550f4e39489bd10f625744c883350f121e2c3c68a0314a21fcc3978759067625fc55189bb0cf616546c2822d04662ff4104820700aa2e845568c4f01921c5433886b70de214443a7855f07a61eca529c02113810ef626280cd05ea068423e8b09077a017e3c887eb034211f4083805e8b7f036c2df48df83421e0414287018e5e353235cc8c301b603ac1a045bf81d600622b2c8bb11ba00ac06d80eb0fb5008607d8021192a1a3400143bd8f1a1e4439787eb0b7e04621c5c28b08262c5419a41078a1630ea04fc2011225017e23e852b18461e243c5878d14a227e4397847d18421ae408c8443183a0d0c02f4097841208ac08382c0812732fc627402185f6008202fc38b1b9e1592010c8df11ae131407d80cd1342068423e802113b2017c4288849109e1e4c38289f90fd60cd4675811908862f2c5db8a53050e0ef202fc02113b2237c46b84c501f60334445896d034211f402f878d0f221cbc3f5811918462f2c2958dd50d6a025c688405f91ae2fbc044402191be235c26280fb019a222c4d081a108fa18fc04988511092213c3c9870513f21fac19a811908862f2c2958bb7004230741c5841700be1eec13f8700812718fc46f88d7098a03ec066888b12da26840d0847d01261e2c3c6879113f21cbc3f584430232308c5e5852b012e307454140938c7e245446f88d7098a03ec066888b1342068423e8335013e1fbc3f2870513f21fcc08c844301260d3c61d86b50a160994146805b04522a444c3835b139616bc2b74a918a061ad431f888b12da36f44e98c77124217242e78dbb0ab6272a04fc09f11ad2a0e1c5856491bf237c3738915123f2a0c5cd48df87aa2454356c1f7123e20c213dcbcb04f5188e1e583cf11bd159620b87bd0f761eac311870087ab2ccc169406987aa01a2193c6ad1ae503ee599832711661efc5b688ad077e225c28380fa877f1b3c62084f50c061aba193cb330f7e0b2c44c8b6d166622b43df82fb064e131444b863f10a6228445383bf018a309454888af0aca229439488b10b52379c344863a8acb0a1c2068b1b0c3e185c5e485651703141c5c04a9183ea377a1dfcb33115a1efc17d8327096a13042598de1115e0efc45282b305f61ca44588de70b52087408e43bf8b2a0a1c10e88ad10a6228434d840d0d1a02440c38b81066a0efc285878d1a221d6402c8232864f2ccc5b6832694ff1ca445843278f7e2ccc6f283270f7e2ccc4568a7f115e19ec062842f17821f142224a7f966622b453f821d018a18fc39488b10b3a17dc1bd856b069e110c3e087cd19e129fe5998ddc864f1efc59988ad1bc637941598729116222bc10e885311422a442f48de90b2a0a1c33d8b750f161f9440c8849176e0cbc5e583271a2229fa548c729116222bc2ca8287043a2a446f4c8a51bce16a408e4a918cf610345ba8a909bcf0dec6788a391781378e3df8b331bc6379616588989bc71efc5998de19bba377e39488b117b2182c44d4ddd8402226a3dfcb3311691c36307882c80bf11f4221852b0232025c60e838b082e017c38687be9bb713d4270882c9b9f1ad46e786b69bb3233c5ef8235899e283a025c04b04691da60278118851b1da41464dd786b6110a6eac4c1080e14aa6e7c50b1a2109ee13d86b49b3b140c35b43278a060c9a680c5b30ad12cce1668b3313c133d61b48458997332e45ab4cbb80b2129a56ccad915b532e63ce837e86bb0d740688448955732fc5554c8d8afe1ad260ac37d0b42274a5f0c27d065d237e3fa87c511be1102069c67305521114220835f01a52f2e2858d9c84f70cd4295826504f52ede0d18335013a14aa599c2c900452a0e3448c148d730fdc1fa86b88ed719dc14385e704f11ca617d876a80470b3401189c08cd305640ad80730d2e13da2aecb3915b512de2ae86690ac5008e166802312950bfe33b84b680470b34011405d8b662a0a011c02300ba23dc4ef82fb1562214442487930eee282c17f88d70b9b066c174833085ff2454074888b12da268458e89cb0236219417282ff0e51046e0748cbb1b3607fc40e81390186046c2e6405d85f6008c02e8b331972235a204cbb70c4e1d9c40a84090e39257e0cd84cb12bd23f648b82e511f92e1615584a68bef167408e863b0bee2f6257bc20917a919360f1864c954f344435a4a5388f62c2a527c5411ac51dae30d858f00ee323452789ee8c4b148451e86b68b9702ec5d944c98702002a011c2cd004511be3678af68047008c4a5440f841a2e12195c20d0a4109ee04e807919ea))) (q (q (ReplayFast.packedGroup 6 0x23cc47a88e911c6216c33c82cd11320bec03b876910a221243c987f31416237414182e50006159458e82b310b21934478428398b60bec33c8ac705060cc43518d130516063469741378bd627444b4899d110e008416688b305f61da446a810505ca244c00181370b7f16fc15981ff11be0062082c2fb0cf228ac636833118c206340828a21106e1a8435184cd14da172435a88510eee36ba082c679097610c435188371406148c0858105158528ae3c48a21940636ba507c05500b631124adcc1114aa307a2f5c021059a1ca4458870f11a617ac17289110006247e09b8c81056607fc40488df90c623166a280730d2e21b2431c4db09d621b22f5c2fb12ca266414386790ed62b1c13c89c70f121e2c2f58a030ef2282c48886a30976218c04bc0970005218e469813719022c720b2c6a102ca04ba422cc6d066205ac6d4480f85f61e245018a071a1e148c2308bce84e309c408947bf833a015c59b4769832a08d2387c2e9148e1b9e50684a281030bd417180808d5b1be4310850d0f711a763878bf689f310bc23884f88c7b13345bc45ef922a16ae0ff81f1103913e633c84cf1906128a270c5ed16f10cce0cc8332894719e41748a2a87ff1a7454343d389761a8a0fdc5891a3507be1e981f703de07ec3ea43d391ba07fc0f887da80bf0814290402180be270402f8021077b0b2c4774321833a1c52010c05f0042270213aca0314a214842d586b4804300840f182b300be09d44e1868d00be09d44e1890d0d620c9421c802103c60bec59988ad043a000c1538321028236e462e8da3003e35cc0c38a4a8643087421c88cf09f20a46171829084eb017c35883250042078c17d8b33115a37640a0827518ba0aca13ac3250d622ccc02f88ad05f637640a08679121a00840f1895d10f62644015800305ca0a9c1258274812f0a9c190402180be1ac419284390042270c04b800305ca2ccc45682fb1bb2050433c895d10f6264448683bd18ba0a9c12586a30d42133425d838b05ca257443d8991183231b46308a6d0bca2c744dd424b906e092c50182070a410ef602f890d0d620c9421c80211386025c00182e5166622b417d8dd9028219e44ae887b132207240f882a7049609d635186a1099a12ec13a838b8f12280c3bc832182da2aea13ac2e5043a257443d8991065e30646368c611b4629b42f28a191375092e15382e5106e210c501877914a21e4c55d8ae3188e0b5c16c86b70d6a318405d81b38ba2129451440d383ea15a204bc6b1064a10e402f8b33115a0bec01089c31bb2050433c890d0056317415981ff105204e4334818701f206cc11e84b3012e034a11ec13916ce030a0d9c3250d622ccc21c8b6c81a70f4c08981b310c61caa04bc43900be1ac41928021166622b417d89c31bb224340a0802b18ba0acc0ff8829027219a40c38b6d064a1ac4599805f115a033c17d84390042270c6ec890d0056050462e82b303fe20a405a8b1d137619e44ae887b0496034c19a87890f161e345018a5114161d6435b86b50d3e025c56a85e50bce17b43138767101e203425186f1197e151439040d3921a00ac4148139016a0b544e18325166622b44ae887b132209f413f8285077a282c34f85e501a6058c190807f04ea07141c5815a81a721ec4c8871501a61d8411e43bd8ede06cc04980f70e29092e19286b11666017c45682fb087200844e18dd90056050462e82b303fe20a409c8d3b05c2092c0ac81d982fa04020d9c76f0e5a0ffc16040d392ba21ec4c88715094e23140498cbf0a8a07643b9405f83661ac4192805f01a613844ef88f711ae245448f86ad0dcd06ce0d9805f01a60ef404489de89c3034c19286b11666091e10e82d28367091c069c0d305f606ca069c3250d622ccc165889900be0bec06981e30bde225c31e82b3000622dc1df88b3050e078c21c8c25108a0cd40c3889b1ae6007e0ab84e1003e264c122825a8c7b0c943588b3300be17bc44b80d303c60acc612801b113517be17d85ef1b32000a2f7c3250d622ccc02f868d116d0cee53b81cc816f0cec46c405f8cf2034c0f180b700be0bec4af8a1505ca21941e5c6e30565017e23e81a1098619e40f182cb05f6257c50a8c3b05ca0fd42818003056603142b2863d11be046402f872b0e5a1cbc5198a5113f233cc3f382870d6a3164221852b0b92155c1e585ee816f1ac41928b33116a130c33c869b01a6078c19286b1166610e4165889905f6257c05b88970fca282c351889b05ca000c0158c2505651b8e48a835111ad18f623e88df044e017c5194247864a1ac43df40d38d620c9421c824705960bec069462384c209944ad40d381a606ce2838b8314761ada0d1c0cf0ed1034e599889905f6008412380b7174e1f8a05bcb33116e2db433c895f112e130c42988a1114e2f2c283842f02e606cc29382e510a2212442781a31136000c3bb89f90f5200ac2208b2f13ce309401380b7163a374406988ae87ab29fc459438b8d2e2d3a1a8c02b06a1091e59980210dc60f5417d8246867703ac413427b80563092123c8b508fa068444589df098619e450a8a0f05ca245443288d703ee00ac1a88b1d1396091c3f187ef0fca29443c98a0b0d6a0cd434f861304fa177c6d38ae50cc6197c5108ca2848f24544b684c318760fd433c821d0a56100419d838b13b20a6c311827b1092) (ReplayFast.packedGroup 6 0xc4c0098137004210e417d801b139a1674085878914061f340878109016d043e08e837b0ae9042e4e6810313b623e41438335030e065446c810b0122245c26d84eb0402310c2fc8bd8821723644e681090562080c0fa8827027205640ad83e9147d04264e6859d17b215ac1f18a3e8037004c09b88f906260bec4ed828700360cd43c48511140602de5dc80028037004c4ed88f90b2a19ec1ca831305f6040c14389a512e2223c21c8187032a06340ce80b70ede1dcc3ba877113f21fcc37f884b189604240f2801b0006024418384b30e2a2ab43768433055e154422441098b2a0a1c6258ae1033a063433d822b046608b4084810f0412129c6b4871508662d6c38b84a1180502de2ca89a512e2223c05b800315c62aec5cc8715021613d462540b78b2a26944b8888f05aa006c05b875514a20bac35a87830c3e1c6205bcc4b14e9006e46c81e30566245c00d80b6872b004c09b88f906260bec4ed8287072a27342ce832f0f121f3423980f916ae2fa45184395850e0cbc3c687590f1229443bc8a0312e2223c2ca8c4b072a144400182a7188e148455d82d90d6e081c07a8b928a230e5446c878f0e8a0a1c2ca8bf90f1a1d64625878914a226944b8888f0ac617a448b801b016e0acc0f181ff045a08cc413820700aa02d425386f10d6e14443d940b791b2036c05b45bf850e0cbc3c685950f4e11fc02d83550726190c518456391b21e343ac82870b2a312c3c78745134a25c432886590c26245c00d8561131216a45f981e30566327405b45618b2a19ec3c587f30f12280c1aa84110ab219c46274395819a1e34397878914a2280c4d28971111e1ad435b861f08e603e452085131ad10c4e00985e0813f0a9c143832f0f121e2c3c78a030ef229443f9874517f214845718abb05ae0b6435a86b7040e0c2425280bb013e17a4189409f95fe19640f38411080a1862009c137002623d41098021013e0b94174891300060d0446a409f8cf215c401082fb0ed20e542b085df013e2f622b0c8d505f6267444386a11226092c1a08002872b0bec3b488d512d2267444386790042272411185ed0bca244c1a080030496017c3518789097631b46308c1918c90d0601585be84470bec33c86a1142609e441b883d031a067413f8a0314a21fd438e871501261ad440a835f03ce189c2e7856084270b344594175906e210c528879301a7211435b405f854e280c3bc8a5115c60b6435a86b7094a1d9a01ac6a115ae20dc41e8a030fea148410f8562802704dc51d801300420bec3b488bb006a0b9446e80030aca025c46f81ee806b0bec3b486790ae200d402f85df180a2f6202fc59d0d4220dc5018a5111ba1ad41008613012e15f402f8002806b1da4474885b0cf2216447886a1106e210c41e8a030ef229443c987f50d6a0cbc198861f0c8e0a2c0c680790ea600d404b80030a420a9c16b81d30425025e2b282b2806b078c0f7855b0ac602d42a2835f11c9004e143801307e20fdc608895b109a16142ca8745132a195448385df1435004e51d870f050e04dc17d809705ca000c1a0859d0026177c2b38bd901a6080401b82b10faa22f434b813902ea0cd40c3815902b60fa434a8924802710e435880210b3a0a1c33c801302ea0cd40c3822304022c745ec856b018a18342fc834f006a0dcc31d848f072a1ae434f84b30a6e13fc35b884913f22a2235cc679107a1f145444223833a06342cc82871202217c23980f90d721cac41b8c5b1b5a34ac5208223041208ac6b446b981f211cc42f857114061f346958af716ad05d62ce87891406294435a86130afa081469540138a961c3c14386790042147439b86130c2e187c2bd857d040a05d419a818d033a1ae462d869f09763154638801304022c7464e80eb06991ae6421883d107e1d7c3e287450462294c32c41758e6e187c3c4878b0f1a1e3c5018a5114161d643a286b718b608c432c803b141e05d416043418e1e008424a85e706811256468890f0056346415981ff11be1fb21a0c70f050e19e42ca87370c2e187c5418aa318b61a7c25984bb14fe0cd40c3818d033a31c41a08495007a00ec01f8130868300ac35c82b302b607fc09c834094ff165433c87890f16280c3f98a8700e20a1c2ca86790e6e187c551869f0976316c30b8a7f0f652a8e2ca828700421474421883d107e1e4c3af87c50fea1d1419a8659031a294c118803f152329dc543c34306921562541c595050e19e4480885f14ee316c34f84bb0f661ee453f8335031a067438e4a7f8b2a19e43c4878b14061fcc3a58c2f0de203d415582bc94ef20dc4218a030f261d7c19a8c4b031a06740498714812f1c3c1438679065e1e243c5878d14061de45288a0b0eb21ad462d8d130d421a8c30986410bbe179c25d8a2112c2243c3d9809711a2258443f802b1a320acc0f181ff045a08cc3f68207009e02d43784a5580d6325a529c03b021e043460e8a0e947728ec525c2cd113128ee33c813700420bec1668a2a82d304e4431815a81371a7c14387370c3e20dc421883f14a21e4c3af8745066a19640b4809b09aa00ec01f8230945728ac17282e91136225c001802b184a0acc0ff88df103d28ae143832f0f121e2c3c68a5114161d6435a86a10c26177c2f38641115e28862ce8c2917b104de09b864d91f2276c39489d48bd7016c1184137826e)) (q (ReplayFast.packedGroup 6 0x4c01086d1006a123c574802d08de027a016c021006a123c21c831f014e0e0c016431f8026008418f803487ff0b34458431f891e1b4416686850b520f52189c2cd113500d601a802100260c4c138c6d10d6210e41ca82db04e20c7c4c18d1f13090b6e36882da872b1b441ff868d12ae13b434486af0d161824492431f88721ac436882710d1a000c18f839509da1a24357868b0c1230dc00a800d002e0a1c3ca880887ff182c10084470ada1a243458dc4872b23546e088d2862700d4010801306260e5436889050d121a2c2238015001a2a6a1cac021002618fc368868d00060e5417183ff08d10e56368868d000618fc1ca86890d162e3c66f8cbc872b18fc368839508320ffe27686af1afe0ffa20cc6d108ce22f2189c02100261b4418984190d1a000c17188c7120a13b422389550d5e35243458993002a1eda20cc985050e00d420c80128627365401a802100261b4418989c909421a3400182e311a2243c27684471a921a2c65e44a1850e106656387890d1a280c62880028627008400986d106261284346800305c61062250c3550cf60bec02d847f0206008400986d10d3610e41438c990d1a000c171846909da024435781870bbe0cd45808bd10f12079c2088a03181e2e62234c95708cf111c344868b1195111e274860f0d5d0c4e01086d106261a3400183950833235427686af0d120ffe3458bc4872b0bec0ca80cd194e1cac396872f140627e43f9878d0a422fac10f832c863f329c56f8bee86270d5417d805b08fe0a1c1978c990f161e346c287a707260e3c1a285bf0ac100d6166803485b716b42fe84c90e0e15a201ac02100261b4401a889b0c0a1abc2748c4084e3295453d4035887200d4264809f859a0f5201ac013059a365401086d11166214c45088a7114a22bc17d868d113a027c1718897113613b46c140138042004c01a842f059a22dc4d28971111e23e421c80a7131211fc02d838105f6354407c89d50b4613244e682238cf6165c1aa8cab0192033c00d89530d81006e0c6819d094e04c413f82230eb6006a111c4a70e2a13d4117412184fa197a082c19d051900b6211848f0b720e841d48121005a2d7c39e40b78f12211201ac013004200d416680a7016e0b9417481050005029e2478383014d02de01082cd1132238c42d88e705f61da405b838101f20264479810500062aec3b8884b16c215ea082c6970209026617d867919521f5c3e78a390f26282c425832f06621a8435186b70d6a0bf404c85c90c7902de166889911ce0bec3b486790b4616b447980b711e1059651e8aba820b22ec46e80970aca09c40f740b78a8210bc69f8d6503c60a9c04b8002806b004c05b803502090426378831f0ec60b6c1338c48806b168c33c80210db618fc21c8d6f0d0a0e04264846d006a0b941748003092a088c0b2810912090bae3eb8a390eee212c64682c082cb19e40b2424b8bda179463b42238702231c0b2c42f01f2016c1aa8cab018a04be08e82b2806b10e426485710cf20bec0b280350b2e25e44a8886f044610bc07c85ed0bca15342a98ca50f661ee43cf837f08ce19d43eb82a905561e4c38286f9025e033c08a41658ed219e4010899510fe25844c0805b01f2125400182a71576092c55c84bd0ede280c35180c90a1a1dec3c484cd02c900d62b8843909920bec1898381006a25e44a8886f120a088c21780f90bda17941758ca502121ecc001879f15760dfc54642eb844617942f6842f0cf20d7c2a7855705d61e243e68a5117061ad42868a0085d703e4630833118da06345ea8715197e19d2097c05501f20cc4636818d17aa359c33a40358ed215c433c805b06aa3294175842f01f232ac064810900060a9c01a8abb097a17b43b783f50a261dec38f8349025d0bae1aa8ca500b619e4483885f1202088c21780f90bda179417543138ed219e446388571192230c468842f01f2088c02d83550bda179465282eb99561ee406480cf0df2248c10382a91ac60b02087c2690ecd041601080130db62acc05b8013021e00842d6810505ca0ba4001822b1aa2287448241058b5a041450e8910820b354408242af8bbe1a82087c0b7002618fc17d810e84e3218c09bcd4500e621b2087c10f1836271a087c7690cf2008421c8997026e0b94001822b0a82043c4bc895110de083407c842f08e60b043b787730eea1ddc6c2871f0e4e1ea422382a90556103c234835b0d59043e23f805b021d08ae469891f122104de09b8983020b25e44a8886f020904de239842f0cf2016c1aa8ca51aa2220c4cc896501f2088c65585ed0bca032406787b312461bc410382a903ca08bc3af8722821f0d5433c842f06fa0e3c3d289f90fe60ffa085c195019a09c425140b7802602dc16685ad143a226a05bc01305f602dc2d180210db618fc1668d6f0d0a22bc452838108da0d5427c88971136042c17281090005042e2cb867906aa226c44b88a71142214c2b880210a3a32940ba86a1125617b437587bb0212227402f87890f460cbc42282850c4a10641128392821300ac65640b7802600846b78021016e0b941748003092a265c16686791162229444d88970a8208341aa802b184a0acc0f1855f0fe2281c52640b785f60b34010851d1162214c45388af114a162c407835506fa0cbc1988c6d09f23024142816b09a9006e0c68c4c8027) (ReplayFast.packedGroup 6 0x173433687890f16280c5058adb0d4a1f4c45840e5915a0bec192867712be226c44b80ef1b360394172889d056607fc40f813390f208f2072c2fb114e228442980d5956202de42888490f26282c6908ca118da0bfa02fc2cd00be02dc06840d38db62992068cb1d113502de16682cb113203bc158889705d202dc4598a19113502de17d863f050e2b1c05b83d50f1219b4518859d1406184c072405f890a0b341658899115e19dc02f80b71166029c6e482b2816f0bec31f8a2b07a9017e16682cb11320bec457889b090a03bc07880410562225c174876b116601ac05386db114a165c02f8789101e294445886b50b462f9a02fc2fb06622b1c0c3827d198e24c41ba897b08a900b633b802c8047121c011404181e2037c40f403f808200fc2bb4025802600144ec8021004a15444ef4025802626844b6888b116a00144ec80210a3a0bec33c802510ca0a9c1728a7d01a2235c05b817501c606d44e986a30966133448a892102b6272c093892b05b2017c3bd87891092034a068c0d105ca0a9c00282350946062c0cc88371086280c3bc8a510f26148416b86b5158e09845d840b7854e083456d8575140602da012c013134225b444588b500420bec16a8133004a0352099c013116a26844b6888b0042034406ac8d701c606d448a816901a9034633c8235099e128c0c58199106e20f45018a511a1e1f1435a82fd0c4206ca012c679000a0ba411a84cf0946062c0cc8837108620f452887930e861f1435a8ac704ca1c6403c87150e76204c31383b10b9e10bc51682ab197e04cc0688449004a053a0e9c1690b5506ce38a842f0c4a0d745bc416d8bda15620b2c3cb1229028e0fb82b2800b004c17d80a302da23dc4b6888b03a610e423980f902ca15c43468865054e2aec25e876f0ee61dd450187710a1a144c4fc87f30e4a1ea43c4884b16ae06cc48a830703f22a9c1c18dbb139617a420285930009059600980a301f2274c2d0816510c913e652886b489eb2ab404f416d814608740b6445f847e078218fc5e708fe228c266831e83a718fc0e940d58b560aca051c0a30c7e074c0098021116a235c0da84ed122a038c0b0815b154a01cc05d813b0e1102ee06a84f48147028c00984f88147168443282e300260a9c4b6888b05f60a1c2df832f0f12280c3bc8a510a422aec16b82d90d6a081c05d85d1014603445d940a380261684432863f05f60b8c143832f0f120a9c3bc82d7046e074c051859508bd028e0a089cb122a0804305856d04b6095c051882e88bf0bec2d0886505c60a1c197878914a21adc35a8013054e1de416b85d105b2280c55d80bb0a42081c3c585bf12da222c11d876308be31ac378464794a2302a31eca5102e21ada2d0c63f0d1a074a27cc4f911ed07e62d081f88b970a1c642403b87e200ea23dc47b0b9502a634380a8863f19ec18f462580e22aaa311c67719c9186623b8d2c88130fdc204403b8076283a2fec2fb1389172e33d8b748b7f0c2c5d24575860a18922b1c349124515862c487488aa700ac6b645518daa1a722a7c2f51b31153633d86f2881f162c207451189c62c4226ec6771b250e0e0208bd480c301846e1428b89ca1372054c0a913d50a0e1c38da080d701ac1c1403187ca00c20e9c01313be026e009809b13b106ce0ce828b0669026e28882fb0ed2026c10e801312da222c4d0854d10ca0b941538751031a06741418a030ef206cc29081d305ad0a0e3c48837050506ce1538a030ef2294455d82d905ae1adc35a830701ea06ca2a6c2fb00262454288876901360f2e0fb83ca8a23026c00984f9859222d204dc01313be004c04d89d889ab0ba426a88d48137026c0b6c1030026152204dc01311ee0a1c0b6809a88cf08ac496416d80260bec0b6835185ca0ba4233416d802626844b68679065e1e243c58a030ef2282c2518c5b0d421a8c23384bb054e05b415e409b8cf2004c010851d1342272c6d388b50b2a1dac17282e9122a219446b8351036a00ac17d809b09662d3427ac16100de207226ac2e512260d0449744a18402025a233c91510ca1b8c58e444785ca37020b2c16518010c862478ae8821f0bec08287890f16280c5288a0b1a7a0b0435a892b099a043a082c2fb158e0cc43118104863f11fc1aa85931252156406480cf1245027e0c68320800b11fc1aa8aff0726156449480510a8a0324002403588e22be2016c61b0bce1a8441b8a5105f61ad2009c2cb00421ac421c8013005a027c16680a705b500b601a8103005a23c40108013013e029c34688e7000611fc1aa84471176033418f893911e60a9c412431f805a0084009809f088e22ec01a8103014e239c18f88f0888f1b442768c52863f0d5423f867b032a03346688c06813f00b401080130da21a34001809f05c622ec46e84ed088e35245ee409f8042004c016868d00060bd447a803508720a9c4b381030d3622ec3a884ed0ff100d6525802d8042004c368803515ea004c01086d1006a123c574802d0206029c6cb868d00060bd404f82e308d213b435786890d16177c5e282871a4e2444223895513260054404409f85ea0084368848f15d2027c33d831f13a210662a082a715b61dbc217871e863f0bd41438dc1065e220c4b287890f1a1e3c1538a030ef21d643a28ba505ae0b642908abb18962fe40e985ca813f271c6e089c8805b))))) (q (q (q (ReplayFast.packedGroup 6 0xaca2bec2e505ea33a422445658702111c23684e182060bec2708b4a888f16742bd811d0ad2111c2b544e185f61124250c50708a72ac4428884f0eee1ea4591444992fe35444de44478bae0ff634b836e81b30b2c06c428381f20ff206cc26100a2008c06c886505ea121414180d311ea1124479859d04ea1e24223444985ea01dc4288793088f2fbc107428385ca0bd424282830b3a009422982750f122fbc175428385ca0bd4069828313a20a9c1438a45158d0a0e2238db281a7121406940d984c20144011844905d2121414180d90456354425040d9890a167406c8a671179112624280d308910ff650187cd07f9134e6a8890488931214224859d01b22374242859d01b2244c229c287017503661008b1d0ad6114c06c4449889223d4479861b05f61ad4428879306620654250c4a111b9112622489851aa2274222ec19514d1112614387291306244402d859904022c7456380f101be1e3440487590486267a130c05100460b2c1308435802623b2130c4c9002609844be4405802626cc20282e9121623340158c7d163910161438d1f017626c205bc0b708ad03b6076816087071cac08941b38c0e199a028c051082a01444c480230366016c1c1826513850e0e4c48d5113aa03e417d805b08f2121401289db050e05fc0c3819511b203bc273838282ff1c0408b409380b6165c0988209065e34343df87890f1a027c50187591896024a028c051036605fc16588f087fb33e4520417f9302008c02d817f05ca0ba4432849507f905fe4c0802300b605fc1fec265137505fe4c0802300b611e4358848507fa234407784e708ba00c45d780f902fe34321fec195175e0c1e07c8d0c80a306cc011805105ca2194183810305d20c9416588bb0aca025c0f781391b92030c242887916cd0c1e02882e510ca06cc183802287ab22a463f430785d2040c183824b06ba0f2e28382fb077f03e41d8c26517860ff411282c086bb289c0778325121a00ac199c1ff026620a2125c8c70496233a183c38105d2121407c828300b6165c6a8822b004a299c17d88d50bce0a1c39b81310c2608142c1428394ce231a05bc455115203741a54051816e06cc011805105060b2c17fc27911dd0a0e16580d5890a19dc479802510b2284c0ca820e80a3008c06a8a1700460b2c028427985f633a2028c8ef0342014206aca1701aa06541658211890a083e53388ba81ab0b2c028c5410b1209e433b885b11c611e407c837d05f6284c0e18d0d066217b42f2820f0422014402b87890f9a330205bc1b3050602dc4c1897912a221bc17d876b130a009406a897e816f0a0c01180b703650bae53388d4816f016c1c08333060e0bac05b81e304ca289c46742eb84ca257205bc05b0b2e0bfc1ae80b70b4611e433b82fb01f209940fc8d0d05d621ec3c48837031a067463686a1125617b46318b79086a119205bc9bf12d2267444380b686bb220c4cc8965016e26f2183c33300b612141ae80250ed6016c46a830701de139c0c3838388ba00c40b0435d9346234c07784e705f603e422e8d0d006205fa199c05b032a0c1e17d80f908f2343217fc6770bce338c69186a0804b12140124283804619dc141895110de0bec07c82fd8a461dbc501877114161e2442586a11256318463684e10d6d0a0e6a8802284f30fdc1fa8cec83670b2c01181b3002625f447689ad0497016c13240b785f6068433b80b716e6284c58f86b50a06092a132c2fb01f2186211acd5112f906ce165823503c6008c0d986db002625f4476826505f623b402d806b08da03e46a889b10b4607e439589f7022908d601181b3002625f44d788ed0b2e08d2132c90304c335444d8423585f6016c0358d511362168c0fc875512a608ba0fcc0f9140613e42bf82c0836706cc00981e3136e26bc47689b30cee179c143890b0ed62b5c1748927119a0acc0158c7c83671474009898d12b225f44db89af11da26cc14186770bce338c3aa875714a21fcc5058bfd09ba1a8434f835305d2134c24f82fb0d6d046e26b8c3c806f00dc1a540e58c7615ec08e85d717b1036634a869706de115205dc2fb0b3a2b1c3c4878d140629443ac86b50c2615f410282bb0cda09e42ef86411441017e0298cba804b1b6c48140238d620c94012805f136a22d407482c900462ccc53089df0176272c08d89b481771ac4192802500be22d459989b50592008c48a80e511ae06d42738d9b01b202ea072c02500be22d433b89b5064a0b2401180e905d203943c58a0b0d46062e259845681cb0ba433b802500be26d445a8a7d064a0b2401180e50d622ccc17d89a111160cc41998c6d031601e440981b30966135c27186a3172220dc2e38a03140e294435b86b50c4e148c2308bd2836703a422b41998a82358c56d40e581ca272c08dc0e91b9503963588325166603a40728a6113bd03963b582e505d22454432811b11ad017e16688ab059a0394456805f116e0bec0cc88b317520efc44b8c270d1a22720ccc2cd00be22dc0cc80e5115a06cc66c845709de2e8a0d9c2cd0596226431f83d5050e0bec3418489114a0e042838be719ed066616680e5115a017c45b80ef112e1a342a7889c82eb081405c40e5859a017c45b84850da213943578c4107c6115202fc2cd0596226402f88ad01ca22bc06882cd05f60b2c44c80ef0562225c17484cb12be) (q (ReplayFast.packedGroup 6 0x1224016803b01732b2c1588cf480770094009848901a600ec47c82e9041d00ee0698025005a008c08180510026122401d89a512e2223c4ed89cd050e0bec0388335032a299c46c40718b2a05a201dc02302060094028851d05ca0ba426a8865092a0a1c17d86770b2a179c4ad80f90e6e184c30f803b0d3e20dc41e8a030fea01c4548403b850e02e410282c102621dcc50187450f12196419a83cd031a00ea069c02d0ae2008c00980d311f2035447840d38046040c012805101a626944b8888f13b62734143859505f62b1c0b4c7890f1a1e3c5018a5109f2191c3ac87451482185c62582a90d6e0aac378850d0a261bdc3d985e90635034e2b8802302060094028848901a625a44e482eb01f719dc17d80f9032a0cc450987890f1617b42f28a0309f2282c16087970e15034e143802500460bec56380bb8f1203e450184f90582184c0ba402d8046040c01280510026122421c8385017600b4055c5b306d20e9c1d080ab19ea03c403140bb8c9a008c17282e908ce0bec07c84d506ae083a016c64d017623c4479802d11e902ee28e802301a602ec43282fb12d226741c589c881a702ec4e8820d05f603e448982c10682280c22e88d48177347c3b589c68027008c069801311da0bec07c80bb0b42141c1d840bb802623b40118025020601441a882870e5226c40b480bb080a03ea0b4c025091e004c476872913622ba414382fb12b221dc4c68023020607b44d785e70ed616544858ad70e6e0ba4432861f119a29dc015869f18fa12cc15981ff105605a46a28533037201cc0318379075507363678d168103004c04040e58d622ebc67440d990ca0a9c1568aba81a7004c4db40618846018454f40af859623b2028c2cb014d0096012805101332704283802301270bec229405180a2026443282f50126009401182a71482280c3c48b09122a026e46b81f7144d01460288025136a00142a889d881331a34028409380460394012c2cb004902064d887291365009617d805100460094346886508de020404988e708f223bc0d080d88127004c4768cb7060d020623780810126026c04c824a813732544df409981020e0435885f70135024e2b2809909d90206358808101a60b6a040c27107021ac40e68cb70bee02044c187291309020602d80930afa0a1c0ca8081134602ba0e6c3810d620d4464b83951b8226c206cc8ef0a0e239c1c086b111ea16340e6859d0af61f8c5288db6804b0bec02880230d1a219406c802511ce092c4c28265192a25fa132c6cf09ca2efc482424b850e092c4bf8cef075d092e65b8291118d009606c80250aca0cec367824b11de06842838c3b0966314a125c05b04961b3c2798d7f0d5e1a2c301826506e1092e02d856517be0abc125433b804a159423488f511de141c1d781a1067511a6012856501b2016c6ca8469144e078c2d582330eaa280c5dc45ab992a368a2a7c68108ad11a602d8bdf173e0a1c6d1854f11a9024e47a88d500b611e407c8195167e2aea012c0d9196e1a34183805b012600942be819517de11a43c489a3140631a22becd5111a511a6368857d06622c24234457d89ca12143c6872f0232031422b430791762fbc07c878914062aea049c47900b6024c18388d48127365402d86d1050e3264057819511a2215c461846901f2024a057c4e5090a1b4419a87890f1a294439786b7023213fc06285390a6a2b3c1ec80af0855036627680d90af9168600989ac8afb004c64a89ac81330d4400988ed013226b2276c01312f90d4600989b281b31b4406c801311da016c23c835109da1a2434586af0c0620ea1a8c8cd060f0654157c2e3060d0366368851d002623b44d980d9152e1abc344868b1076183c48540d9850e0a4204dc5650d621634224809983422e02028c05105f6008c4ef80d906a2261c1c081d303fa02644da809b0f120cc40ca8a2711ad026e23c8283182a11e414181f906fa274a04cc02313be25b417d835103fa222c33c809b013216c44e981f9163220dc157410f81e2037c40e410988fe2bc40d180c90df1036602889df134225b401189cb0cee03644e081a10afa0bec4af8021122a235c4da81f701de059464e88651776043c2818b7281b301444e589df134225b4011851d01b2219417a857d02120e2e1538a41055b0b9417a86770ede280c3b8877b14161e2442582d912561a843518bef0d6e12944754109843a01444ef89871342222c4b681090045043e15382e505ea19dc50983310bda0e2a084c47f05ca0d546528c87000a0bd407c8099021230640874109885e19dc3c4878b0ef229444fc82ad0d6e1ad454485130192033c08440d980a215f401189df139619dc48a81f70b4226d406c816505660ba407880df142620742ef81910536369a2d0c2fb0046277c3b481648afb01440e9c02301cb040c2a440d9922a061c0ca88d70dc6074c51340518596036447c802301b203942be80508aff3254432457d93860e044c4805b0902068427089d50b3a160410282fb01f21b02270cd511311039616580d9002626dc02880230d6223e44c483811aa227542ce802501c9036616580d884c303c406f882881b30364028802304c21ac4192838109c2167453d857b023a1b9432d8bd889c313842b2c47908ee25fa130c0d904c2014401183810aca219417282ff0afa167408e856b08a2) (ReplayFast.packedGroup 6 0x280c239801d01f20a0c084852306fd072e0b88005164d0426143800512ea26a4449859900b6072c1188209013e04220bac00502e227840028171044627140ba81b2844700140b889751352224c00e84391ade01ac4c582cb08fe23ec02d842f01f235444eb85a30992088c4e742478f16282c4fd42298bce297a0b8c01d02e206540668247045209e40ca8be515be0cc213cc18d138509c652e8330848f11cc12342658e5a098e4fc824b819a19e45964247831a09940b88195003a091c1658271049605bc4ed82b5050e098c4c44271845223e2123c2cb048e32c20a8c15107ae1a9a132c171031a065400e822913bd098e1968adf194d092e0b88473048f10bc07c846284531b9c19842278982375a107c4ff097907be5dc886482e30014355817081770b2c05d88ba833b01ac014417182e223644b889a5033a00740f789c3034211f4107833103471e243c68a030f9a1cbc0d180f9148203f41608d7d1709083e0b88415033907be4b889a5111e007436282cb11f232c44ed828703ae24cc153847301f22ca425e8a41030e13fc3b787730eea27e437f8ae10262262415a848f193e2ba46458585139a2754259867b162604345b24131850e007402d85990262072c08a820909e9075e48b802b01f6209c068c86301a1006e07c8473085e23e41438971134a223c00e84391312354402d859913aa13244e6867b06aa32ac06280c9019e0acc00d81e319a502ee081806b00a200a405d4171833a001400e817502e21a4c00141718cf205c20eacadb19962f4a0b8c473085e03e415382bd097a35943b7877507ea0d243bd89f90f520b5c16c8d9f02e1074e2ff85af0cb907362e58842833b06744ef4171894a05c42e981d70a2a1f7455686f4833b19e4217801d134225b44458d79054e29046b2876f14061dec505878905ae03943518331065e306412f85d3099a06745364175942a00760028175003a06ce35589e2831b0014355407180e20aca0bac01d05e205a634386931265046621082a1036500f65568cbf007a1c7a080cd551229007668e801d000a1a4c4d440bb8afa231a00ec005003a0ba434986950d2e246446d8d4f005601cc07d87e101b604e405d815902fa040c08040fb81d6374a00ec005003a061c0ca81a101f5042e6a887b681f71a4c34a8697138a246446d8d4f005613ac039855302ba030407587e0807b075415f401d81f600f43c5801d04c60cda00ec0fb08e60072082c915012b0b2c46e401d803a01a63738336807b282c251401d821600f426780cd0946210c41e87050e861f1408c81510886025400e806881f70bdc17c8473000a03ec6bd889281f705a400280fb020a05d43d0872d199905d60ba8005031a333c421418d8e321f7c0728515085e03e45c6417598562b7c630416985f211cc0b4800501f604140ba8837108620f43e28705140619e40c68c590e0a308438a80cf197e03242538a58831b308438c87df0f9a130c25d8515170505d60b4800501f6041406780c902ea0eb426684a7167234f43b78a5882eb05a400280fb020a19e4351817518421cac3e68d9e82eb10fc26180e5019e032406280050e321f7c28a80f902ea0cdc649878882eb039438c87df0a2a19e45c187d70f9e1c143bb87f3022e089c1128229057e03546b38961163a24020b4c473000a031407d810518c21e343ac828500aa2cdc15c851e820b1a4c47d409783de025a07dc2cb02c9039633c83d281b313341da40d58ac6157a069c0230ac6157c5f8855881a3036c46240bb81b634ea05cc00700de07fc6da4025916e034417482e5112e226c13d889c804712ec6334021801e001c40f400580260bec011800509422702002c03b000a00940098020813311dc5244021890613943d78830800b004c4da8013000a27640108551007501c60fb82d28077004c04c803b00260094241807106d224541008c3881270da42db81fd0ad501c600989df139619dc012803b0906008c48a82fb00e223dc53388d7032a0ba450983310bbe369c3c484230b7a0a6c5288b610cc100ee009803b136901c6011801302060c94123403b8026277c009802305f61da407c80051342222c01d821d02ca219417282a7157612f450185130f12041201dc1d300270b2c01d802301260bec0098507077d004e01180250172122401d809300e20bec00989391b4602ec19a80d317bd024e4778507012501c605c8013004a073401280b90912004c03880d389e614b2038c0230206009405c8385015600ec5ef80d305f601c44e880f91786148a038c2870e5228cc4cc8965110601c44e340d38d6221ec4ae89910bfa26fc6d189bb00e20cd2055c489015502e6011801300761684040cc95011100ee00980250046040c24780a70da22ba401d8081086900ee24784e50d121a2c016c8a908aa0d945814013804a008c358832500261224016803b10421b9431f80b901a603544e183cb11f1034e01180d300460bfc2b8802304f210e40118103064a25744c889bb01f203ec467890d01b2366c0778333144d00ee0128013091200b40118103070a039406a80ab007503964e188f913aa083417d80f917860b0206ac02302060b94174886505f612841ae88ce8077008c01d80d384f2270a01dc02305fe00ec07289ba8077008c33b82fb01f209e443d895d05fa26f2016c0250026))) (q (q (ReplayFast.packedGroup 6 0x5cc4a786910d2620b448d8b53054e251452782be826b0bac10682cd113e029c4a4868f0d2a17642ed894f1236197c182852104fa1dcc3b886ff109604d449d848f1562250a09ac5910bd504663918777057d018e03588ff154a15c417e894505d60b3444f80a7070a252415981ff10220bfc03186970d2a1a4c416860704e6107c20e83d907b6250c49d845b047a250458b88c080c725340f1858b0ae2246c17388c100c604d441684a9023104d6153868f0bb2176c4a7865f060a09f456c4119905a1a4409d80c302be056c5b382530a6209ca031c21d10d20ee41dd81190c0e01cc34c806305ea057c09a8295011a18d46c042f5896613c41ed84eb07c2250432e8943074a0bd449d847b0ffd0bfe4a486870c0a076461f868907b609ca17ec06b163a23fa17ac6130c62103c4a340a785d61a12035c2eb129201ac49d85b9014e1a1216dc19717ca253439784cb038f1f9c04c40a780d624ec2448941085e123c4a18493113e11b44a485b9018a0bac07c82db128a071c283894f056211bc053894d0cf22cbc3e2883d16de34020e3c42f15821f3c4fc8b2f038e253216dc06b1276124c44f894905d603e42448941085e123c4a1846d018a24f449b867b023e1f043e58a030f9a281c3828b83089604542838509129e0b2c470826b06f600a44a3426b841a148c20782bf04d6359a08fc42f165e2d944a684b303b101ae17582db128a01ac166889f023e29ec4a38d5104f1047e4a282f5129101ae4a482db128a01ac17e8b33023e05d217ec94900d60b6c4a285ad070e0bac24b868485b701ac4a18387018a0b3444f838105fa250407788c117ca1cac5288279059a227c0358943129235444a385a31686253c2bd85070c261aca053c4c30d0e2532035c2cd014e250403582ff1289029e4a48485014d01ae4a4806b1282121416680a78596029a035c2cb08722524035838711c20b3444f800b05b50bfe06282fd859a227c23f83550cf610bc07c8cab00b609e616588e084cb099413c42eb90ce24f449b86d3181a305c166889f05d600f44a042eb99aa2524166889f11fe305c60682eb0d9e0bfc17e830781e2374a17fc24303e21a0434b8695105a181c12d83e507d2115217ec2cd05fa21a440880df0d0231fc22c8a6b07c21a5c41642fd9b3603ec06e8810807b130c33c8507085e128407c87d117060c34185819f0fae1f3c38a877713f23244067803c85ef1a541fe42f58412114467f42eb992a246a053c8e1113e1b6c053890312760b6e6a8894685770a241408a6c856b179434f42af859a22aa156c58f0f121e345018a070eb2148c15d89ed13d227bc07b80f5055218546c642a1854e1dfc3bb82bb05ae09ee1028dbe817302e4037834702f6058213cc0cd17c908ae00289b9003622e2111c48915e50846357868b1325082601980df102207c447f41d98d5e1a2c2f94133940e280c30d858f041a289206ec0dd0265075e06f82b283970014399891483670bc463441a391fa23fa0cecacb03ea080c1a6410587ee35ac31440bb8d0e012e05d88f90d262194172810500960a9c1788a4114061e243e488ef04221a4c4b5886482eb1b0c53241719abe1e8a098c78d0f4e0e4208dc5f90ad1044e2658b0a820b006c47680bb8596012a04dc5e7135d012e34389df0096006c4da88f7020a1ac404d869310ca0b9417883310f1607dc5138a0b02ea235c4e5867713f605bc6c7409b803626d40ca809a80971a1c47b81050096006c0b881950206006c4da89df017606744e58da70d2619dc68e80d88097277c08288f70346272c33b801b136a026c02589c100c305bc6bc404b820a23dc00d89b50536026c0a083250206012c211848316d22dac08d838500c1012e08288f7003626d414d809b032a07dc4c383810226012c5a189d2809711e407c837d0b1204c40e1872b040a012c08b411388f2041447b801b136a026c0ca81f70c7e03e42d383ef06fa04c439589f70225068e00d89b5033b07dc0bac6910d1e35541b7856c82e3026c4da416f85e235c450685cc82cb179c41c41319af60a0a06cc1a50661034650586a08037001400d80d901a224d417281b281a3001400d80d901a2236c17486fa81a30014355801b000a10e40818919005603ec3f080db0272034433481d90185042e0ee806d0119042617482e5117d035626084b5087e0352028c4eb09b60f1a00dc0050d56006a00ec7ef0e0a2f9200dc17113be01444ed888f12e2269400e801b10ca0a9c16588f9050e10bc23980f914821dcc3ba8a030dfe2b843c481091312042c51989c282171b1464f8321139a275433d81988213016c09881168037276c4b889a5003a006c4e181a108fa0b2c47c8287034628ca00dc9db03ae23640b782cb056a006a072ca0b0d3d02ee172886505d205942a4405180a205c44e189df01b2039447c81750cf600743498865054e10bc52087750f52112c1bd80290332275204bc613081d014606c80e50212036408182e905ca21942a4810300a202ec0ce822b039600ac07d80d10216025a0e5c9051aa223720bac17113be27342d68a1d122d05c606c82e51af1042665889de81cb0b2c4ef82e905ca059443240d982e2001406c818d13c503660b8800502ea27740e588fb12ea26a400e867905261e243c5878d14161cbc3ac80e501b2344c3d587b90f3a) (ReplayFast.packedGroup 6 0x295a010c007003620ac00280f9069611640628c7d10060654538800e80230d346a88028801f001c3f083b70711001e1da80070022003c0108005008d00864468011000e003c022800f0022001c3f08d7b001e004400380490f6e01ec44680511a2e006401088290fb60a1c021847b041a0f2c40f847701f221ac01c8a3302fe01541564051800e0044007888d00921edc01087e10d8e1b0c408867f074501260078011000e22340248005008901260078011000e020c00c87db111a01243f080510051020e0038011001e22340418045858e2042021c011000e003c0108829111a010c022818703360684401881f091a0492041c3250022001c00780211052223416683a5103d01ee007800700220ec41e5881e808f0f4c4084021911a0044003800f07560ed444682c7000e004400787db00421edc03d8047003101ee21183a8808f001c008800f111a204400287e10d8a1f6c01087b715e61fb4042808300f608a441381391502006c0234229850e00440078007000a1f842f3867701c32b5c6bc40218022003c003888d00420384028cd51008f0b3440f40218022003c003881105fe00641438387004201ec21580050fc2223436280850106012402383af09460f1c28b85350a7a12cc26b8051072a061c5408803104e19ec174822885ff00440078007102200143f0888d075e11ba070c88101c20bfa0cec19d05fd13ce4d382fe889315c422444ed8ae215f2223c44705fd09d613a82fe89ab240c17f41f983f20bfa264cae905fd047608e82fe8983132417f44af992e0bfa005c00b05fd129655b82fe894718dc17f44978ae22c1a10ac21505fd125649082fe89272d0c17f44918c760bfa23dc82105fd00a601482fe88df349417f4469923a0bfa233ccaf05fd118e65682fe88bb315c17f445397b20bfa228cacb05fd112e53d82fe842f085c17f443f8c660bfa21ac63905fd10b631682fe882f167417f44158ae2170a202c5a905fd0ffe2cf82fe87fb169417f421b8ae2086a1f7c58305fd0f7e2c082fe87b715ec17f43d78c620bfa1c2c57107090f362cd82fe877f168c17f43b18022003c003882b00360efa1d6c3e307ce11521d2c011000e003c40883a5050e016c1f740e1911a012402380e0874b0044003800f000a02ec3f043a3911a01ec02480430022001c007842d09120f32010c3a310ba22340088007001e0ec440880050fc20b4405d802087470f4c1d2888d0022003c0038811075a2234042808300f60124021801b15020d9424483a307b611521d2c011001e001c1e98811074a2224143887107ae016c1ef807b010a020c00d8a81111a0044003800f090a0fbc41443df911a01ec04280830022003c00383d310220f5c438805b074a222400287e1050e354444283ef10fa1b1453d86871102224433b85e715ae0f7a1f7c47901f200140088007001e1f84042808300f606840bf82f107bf1a4c4f843d7875a22321dfc3d310d10e9644683bf112a00141d243bf877e0f4e163888c877f22343618011000e003c40883bf10e2345c20e83a9079b20ac249801b00410efe0088049111a0ed401482ff10ba0efc1e5c2cd11190efe6a88020876b0b2c44643b1859e22321d4c88d0092010c2dc83a8875f22346a883ad859a21521d5c48510561244010801b074b0b1c434439589b213a41e3438b8be219721bcc149022d0dc61ef842a86bb08046c44357916636cc47a43518182060a1a4c413051219621a3c8410d3d0d0652d8b0a8637130c2f38d748227066c08942ff85fe0d044a380050d26275a17fc9d3059a24b41a489d50682251c1728347000a275c4e982f1054e22c417f8351137a1b142428a4101f21dd45018ae10f120a4c4e88d171306268c02d8117022a061c062851106350d461a08947116200144eb82ff125a0d244ea82e505e20a9c3e48789140625ca1a4c341128e001434389d6868f26c44e98341128e006c1ff4341858e274a185c30b0c8d0cee14082308667064c6bb432782520b62190c69b064d071e3e281c681db1fd4175406f80de03b218dc6910d1e2af217fc0bb11610bf62d98a9885eb263c2b642eb8cee179c2c9855884e7282c353409d833e0154295809d0465094e031894a830712bc0c1423d90ea2fda0eac37d03a907665268a091a9502fe05f80fe82e70dac1b28afc8273120c054412f878e005c00680150696115208fc2890461046630685f9105901ae2a0820d0231018e4a4806b05962384166889f00c624ec1c08d51128e168c09740fb8b22293459e822e814f17ec3864063929216e405384891282123c4a188ff0872147403183870206252424b8d51014e168c4a34063929224ec2dc8063128e03ec490894481f7252449d85b904a627e4217867b17b62304031894708fa040c28e843900d60bac433893d126e03e40ec87d70f9a047c38287770fc6033c0648aa51afa03ec40881cf12361a5409c823d02e619a4259818708820d6c13982bf058232fc6188693129d09ce06480cf08fa081c2538aad0a121ef420b8524839f0a9c62381ce84a7018c4a380a708da25243e781d981f22d5c5c1837b0a0e2d0c4a74063859a227c0318daa82e723046ed81d8826b033c54a4063826a018c175820d059a227c0538489091e25044a180f90ae225240b9894d0d0e30fc34585f3083a09ca0b9c42f0cf2)) (q (ReplayFast.packedGroup 6 0x12c4256815d00da09340f0820501fe0c7415380f9030a0afc0218747191e085a128c15504a10fc633c887284a306b40dc8043047e0942108c94b01b603ac408802b12362514108894d0cf610bc1e283b911c207c4071889f0282031403180ff0c7e0a9c07c861100d612a41d084b102ba01b418e84ad030a010c10b845e863b246c153842f05de0c7452086b10ede1d1c4fc8c908743055412e83a104b5084606d80eb102200ac48d81f101c6227c00f821112960e8c64a8734854b10e4152437388720dcc2b642538c7e094a152c2530bbe036c075881103e2038c31f83f1129a179c4a2856d054a0f841b9c3731a02252a152c1f10ada0a941dc83731a020b4a152c02b03e20fcc043826f027e0a921f9c7b112dd0a9600b89ff15ce0e840ae426f8dde0914137825b00da0a921f8c8e101b603ac408802b03e2038c00f82110d121a2c1908c3f12de2b9c1d0c087015a0fda0efc0d10596252a068c0e3070a006c00288b907ea0e84071801b01d6036c40f802b113a001433c83f111320b942ef81f1117222d40ef83f301a21dba1f9c2a705e21e140f043a181c6006c1d0801b01c60fcc45a43f7847e010a1f9c0eb01b6038c00d881f03e2001445c83f307eb1a1c45b43f3803600ac44e8899000a22e40ef83f504b5077e17282a705e208dc0ef83f287eb01cc6c84199885e06621f9c2d70efa1de43b8878915b60a4c45983bf09e50fc600d83a1859622d21c2c89b003623fa01dc9a10076263416382cd09c500ee1c2803b114d0e1616689a0807700ec23b89a107ea0fcc163893d034203e437e87d880770e1426d89a107560e5401d438589b626941fb83f1074226544d083a509ce13a42c2899d0bce193c40b881b140e1e9c16682cb114e23a4207847b12f2016c1c244e989aa0b2c47485b9059a25e46a888a689cf1a144d043a189ce0e844ce403b927a00ec4d444e793420e9453289a0874f0f541e9848687430e844d0419d87fe06721d0c3a107ee0fcc1d282cb089613a447443a1874226542c98587134211ec4bc43a1874e163c1d043a78b0a06744bc85990743139c474419d871206741b4845119ea0e9c1d081fd040603a46ad44e987e20b1c49e8287041a1ff432b44e78596268226dc68709b626a2272c41f0ccd138e49e801b114d136e4d08005058e24f220ec043009210fc33240d38cee034a1a3c5e7068d09ce33b8272856b19dc15a41d3883a074a145c3890515136628e86e4838314740e041c58a3a071226bc51d09f5131e28e84f68937147424d44298a3a10a2252c51d0a3502ae29e80aa894714dc055448f8a7602aa246c5390155121e29a80aa890b14fc05541bd837a02aa0d6c1ad015506be0d780aa836306c4055448389b602aa224c4d9015510ae26b80aa884f109c05544238a5e02aa20fc4230155106e28c80aa8807145c05543d5883e02aa1e9c4e301550f2e27580aa878f13a405543c3883602aa1e0c6c901550ef627380aa836b06d405541b9837202aa1dbc6e101550ed636d80aa8763121c05543af89ca02aa1d5c6df01550ea636680aa874b121405541bb837602aa1d1c6d101550e5636280aa87231b640554389890602aa145c6890d160a2a1c2c3f307e211e41c84367891e02aa1a5c9151226242c48283318d86345a188c47b07010bfe07c876c859f100c263852a84eb0c1413a42ad8cc60f641ce4295860a0a82130c41d0949091e2ef8452815702ac4e0421984de0862055c2cf015626b400d82fe81bb19e42678833049502ae1de80ab048e122422440ab8622091c35882c712860b4447780ab052a1122055c0ab13760b1c4a182d101ba23ba0d2c2e90bce19dc0d28a46848f02ac4dd834b059623bc1638943000a27141b380dd921a0ab42f389430cee0a1c56b88650206091c13082b303fe20a406e817f119e2f7c259864a848f00144e282ad1b36233c5ef8d7b05d2091c1984367937e340c26a434b86ce0d2c161894286cf0d9c05589bb09121a0c1c082ad0cee0b1c4a18005138a124c4df85e701c10d9e341848907020b1c4a180051b46124c4e240ab81560d9c2448381082e0f6c16382cb128604740028453138a175c5ca436781561224165844911dd0d2e00282d1138902ae0558311938a001417fc2c7128502ae055844b05fe0e040cec19d01be33d217fc4170d760f6a055c2c71286040c16888ef070a02ac22442d1843a02ea156c9c1055a250c0028a7913d6270a167c2cd11590ab616389c085170a2c016429786ce337214ac9c5137e340c68b4229946e1fa456e4173843a0b3c16889491166001405d89dc800f001c0b941a9800e06a201bc007006d042e003810a816f001c05b417f800e0f5209cc007106904960038c7e8137001c49f408d800e0d2a042c0070781020e00383c280f7001c1db4051800e0a52024c007052d011e0038acc808b001c1884043800e023201cc8470c21008620b856a8033026c4d9401189121162007c0050fc2003c3438826801f0d3400d882b0206207434d80050fc2012c10e800f0cee1fb405587b708f20042007c0070d3600143f0804b103a006c415801108f211dc23687b7105231fc362800f09662b142644011869a006c415881d000a03e434d87e1009608740108485091220a43db81a100b600446a881170032118c20b8731050e166420687ed0e8a) (ReplayFast.packedGroup 6 0x53a22ec31305a223742cc828709a606840e589170bce11745aa422386260b4446e89150036242c002891909a6072c48b8905044613de48784f595a635e2188c3bf0622124a0e5c69b039613cc47f800513d513ce1638914898308741c38d5108960e9426044d3922a0b1c1898103122a23fc1c2800505a2242c48c88dd074a0e5434284d312260d2c275cd51077d134e275891709a6179c47f831305a223746198677000a038448c44eb922a23fc0028919072a27aa269c91511fe001448c83950626040c1c2890b074a0b4446e890f0446134c225432f841a179c2ca808b173a281c40084b3102e212c1974313862624520e5c915122e072c66d44e789ce2452168c00505a22462274c3670991139e36186dd1232001447f44e5858623da271c4f307ae0ff41c083ee89b7093431544b18ce20b62042c12b0e25020e2a085891a8101ee041808500f6135c09744af876e2762256c389083e12121b0c361091d129e2a28738856f19cc15b84648947037c078807a829b278c0a68a7888c30e9405489e2829b2c3c36789dd029a2d0222fc2cd0455053648c80b7050e10342c982cd1172016c240845d0cb205343d687ef15ba0e4c294855708c2334a0a6c48100b60a1c0a6445d8902016c1438593029f208c0a6c79318de28ca086c14f029a032c086818906e608ba21ecb4113d510760f38bc6816f107416688b90456065446d83bd016d10760d08d52816f0e946cd80b687ef03dc16082f91ac1047e02a811e86f7317c119822f05020a2410380ff1a620dca026c289009a08ca197c61b17fe193c157c4ff0802121a005c38b06ce002a11ac22d167a293200cc019121507b6095812d07e5006600c89b48263080422e40978e4e025c331412188ba1e1c2b640198242177c21e892700320b1c4a0800513721a1c16589b711da0b9415382f103da12541df84d507ae00a416689af08da19741bd838b072e22ac200897d0f92165c02d813083db0b2c47682af058e250456d8a030f121f2420e81ed0d0900f617282a705e208d200cc1210bbe00f44dc8687136e10f44938019058e2504172820108a626cc15382f1059623b411acb2b052507b62dc8235077d04864da8121137200f6002803c824326d401e89b50d0e26dc22f843d124e0bc415383f7136a1a1c4db82e5059623b409086a103da125453282cd15b622ac501841d0f121f22090c8371086280c3c98adb065e0efc1eb812087ef0fdc4db860f0bf61a2c41d43f7936a0fdc300845f936602bc157843d124e0a9c163894105ca0bc4522829287ef117c0f6843d124e0b941fb89b30d42210c3c989b505e20a4c05743f787ee26d41638941000a1a444dc443d88be1a4c21e405180a2198a0d8c1b1037a010a22fc941058e26d221ec005137110761b3823487ef181c2fa883a871f16f4272438b86ce0e02015c449078e00aa1b0c3b7037a06c420e42a38856279214bc3d30856353a105c12b018e052a0fec42d071503ae0de82a3067d004e169801311c103461b0879b0371029e0748aa48123082c6734037800a0a1c05d89188067029c0fe80d10cfa004c5cb80a703ea00dc10080d10cfa004c04881e300661a1c14b83f700c60b3449d863f1866166444f805b08fe03ac20b84af0ace0dec1a7838f0b821eb2075c0d10cfa004c05381f5006e0fdc49d80630b320804619868d0006078c07543f7858e034214bc0d10cfa004c019803d858e250201bc0d10122029c34586890b6600f42b38015006d00f60688091052d00ee01d803c857700ec15d426b807609aa0e7c03b039d0fd601d8be281ab00ec06a40d38076034a1f9c03b13e90c7e01d831e80bf00ec02f409f8076027a146c03b05190fc601d856287d700ec6e843b38076350a1d0c03b18e50dce01d84a6864300ec21e431d80761552187c03b1911069e01d81a6854b00ec627426f807630c2129c03b1805094601d83b2849b00ec3d5424580761c72108c03b0e2901e601d807883bf00ec59841b980761eca0d6c03b1731060e01d8a2882af00ec18740ff80762c92075c2a7060a08345d540d19b62029e33e80050d161a2405382c3129620b42da8aec814f00cc345868d014e0b1c1628aef106223dc2b683e10d5e0cf419040a78d1a219433e80050d161a244a5882d11c2018c3048c8f08a500ce33e868b0d120dbc019856d0c12001441682c715dd00ce344868b06de00cc05384ef08b607d406f807a814f1a243458201124900ce345868900660034277845a81231a2c34486090c162492015c0051059007e071838501a2077c01d88e101b603ac408802b123607c40e4893701c6227c43380c508720a9407f8091003e253433c82531292029c23e84c307e233cc64d869f08661dbc396834f107a311c571878105ea1fd438a89450e961bb2053c0db01d620440f8809101fe094c4a580a70306055c122826f04ad055e015801712de01cc0ab41838056176400b83eb07ba05740c1848f0d02128a0abc087027e0572053c157079620b412285d904b5024607f82a501b603ac40881f101c6227c0488253018a0e84053894d085e0fc2048c15501b603ac40881f1035a06e4021823f04aa0144128401f8056007c34d809081ff0ee415288e101b603ac408802b123607c4071889f0282031421782110d160dcc4a686010cf225241f8848304a2)))) (q (q (q (ReplayFast.packedGroup 6 0x89630786d7053e09dc5de417596c600da089c5df040215b2048c35d006d01a644f84cb0336001445c82e910a62284089806911661b0c0ba83310b5a11b4452838108d20df416588990b220894167852b143e351c20082b5066e1e2c3c68a0b0d4a177c32e8613100215e40488572856b09f433382718c0200da112c59106fa1f8c3f787e50fce281c3c98a0b0f4e0cdc352827d0bbe197c6598613044a15e2089c8ab113e001445c808d8cf20182034cde50996227c0cd82e9050e01a4455808d08da12241a0406985d2066c034408d913e00dc00288b90d36044c1388475114a02346c342718d0a16cc23a88a483eb0ba42f3867704e2297a089c89f03ea044a138c2871bc907d60028d7b1171044e265819b000a22e417488a10b9a09c43c4878b0f22281c50587eb0d4a14ac1e7811311660d2c3618175114a1a1426a88af1a8e161415a837d03e9044e26582e90d4a001445c869b0226179c01b88a5115e361c0468af286830d04452444981f22ab465c442d955a1e721fbc29f067d0fa651780f908e60452005c00b08950f1e4ee800500c50d364e7800512890d1621780f9148211cc5464329885a2e42189c449078e2e42098c131006d07ce0f9803685a30994460426b802e003400a834c8403080401b42358c1a00da111c08d006d07fe00d88ae83b3136c23540ff83fe00da04fc20d0b2a107408f86770bce30bc07f82810c3a194201fc6770bce16542a0820d140e15dc1a289e9170e00fc50181d907ee03e413582bf0a460a9c0ab8b350462078c0f382c70eba0acc65f894f15c2031404f811083b3083450180f9057e0a9c6bc41cd8b2a0b42012c5e70445000e6f28005117222dc2598003115e19dc1898d788007001445c88b7004a000c45981750b5a113407dc56f006d000e259803704021a4c0e6800280b32284429867707d222cc68b8311114a164410680fb08ea076411a8a4d00b217b42f2827f100a339c3f5866b0652149a1f4c677050e179c2ca8b3508f6229424f80e510310c4e17282f1158a1a8c18888430b9622ca114c4810342141203dc2b3060e075c227807b04861a5c26b83e707d2096a046c2290d26000c28c831301190dae17282f10e9a0dac3c584531416355a189c247020609e646c82e30a21091e17284fa811b146413c808d04521a4c00186c309660c4c1668025116e22cc0e6c2f1007a091c0e6431380061b0c00283131b16345427c88d48627000c2f08313059a22ba189c2870bce19dc18982cd112d0c4e17283128a33023451342fd8176226213cc2290596012c5254229858e018c31f84d90d26000c13c82c700c60b3444f894d011a12cc28c89450a36137c46082e7032e08a42ef883905fa24ea114c2cd113e018c22982fd12760df4114451b858e046422982fd059a36ac44f4519858e253403185e7096619dc34f883d0f4e165404685190952145228cc2cd113e018c0778d9b193a2044340817908b2266c49d4515859a227c4a680630bce12cc33b869f10861c1446084d705ce05941f0893b002203145f2408d858e12cc0f181f703fe07c410082cd05621a0428984df08b20d3c046887900061454031894d11c225142ca851789ba179c33b87f68a2b34e422c8007000a1454172868f13c5145600284591a72001c27d868f1171144e22c83e10952135a288c4fb116d142e28488b7115e225c45280050cee066c45c86a30d8622cc6d288408a130b3444f4505850e0d0227dc1a1140913e633b816e82cf05ac0b389e682e305c45bf44f784ea20da279c417029d139e2618d7486c70c3413783731a5103b61aa85e711461a7c33780ed10790bae2cb847f06aa27e43f98d8505d5025602d859708fe0d5458283930f4a27e43f98d8501290bae04a8440806b065c1b181ca80470d5421789f90fe600d4220802305d6033c06484cd07e1134e200848e893f179c5aa40918a8e0242248c29f006d117623c80f9022a031422c43f98572047c20e80fe870b11c41b7c42f11450dae3c4878b1406282c2ae434b8d862aba189c4cb0336297a0e6c1cd0d490b4669a840e856f0834537832e84d309a429542a38a061aca134c49f0a51080e220843308620fca0fac541007e2f342b9826912c618a4082880d0a0a0932016c489005907a6208865881ef063c18680f68397132c54541a394061f3415b82be82f30dac078845882db0e2415140f781ee18f4285817881e7116c42381e905650256337843300bb05b40694037922a0c4c26981cb122e0254273891306961b1c47f82d111ba13dc1898103012a24541a586c7070a242c02e88bd01de23fc16888dd09ce244c01b84d30342072c1b789050902166402d8a2701de078c0fa8203161a2c7c00780f31a76068a1b7c48919e901761898095122a0d2c36388ff05a2237408183851216139c48984d30342072c48b82e9099602f43c5879114161fac3528a370bbe179c482805d121d0d2e48a809509ce072c26982c709b1053e1ed8491023a175c22940958626040c04a84f30709025648a809512160c4c48a814f122613cc47f800512320d2c6a88310829f24540a78b8a84471924568414f8396134c189800500360b4448c890b11ba0a1c111805b0902166422e890f029e166402d828703420c945aa85df0d1e1a44349836f03460fe42b6414f86260b4446e84d30342) (ReplayFast.packedGroup 6 0x18fc16588e110ce24dc21c82cd00560e54274800b12763654037835500b611fc33c801b085e03e40118cab0f9e1cb43ab87a5019a03240678b83022e0e4c0b58411034e0dcc19d405388720b3416582c70056214c4508899116e017c041846d06ce0e2c452808b00de014c0148213070a133c44b801f0565014e2cb8355041a122c1be856103f61ffc0b88ce10bda10dc4fc87f300a6034a045c2cd116e0b2c44c82c7113e00ac1ca800b011614141094083859a22dc1658899058e227c21c802b072a020c4578a650896084c045c03d1af1020e015839500be0b3445b82cb113210e4041821306961354452820d056603140fd4083805619e416682cb11320b1c44f80778bce0a1c070405f859a22dc33c82cb11322284163889f087200ac1ca81e3040203fc0f8806f103e02d403b86850b0a020c10985e7050e2cd426488a515fe1fc43fd87f514061f343c9875f103608b4119865900be0e3417c81670669020e1ca834b09aa020c452407783c60b3445b86790596226421c836707161a0c45280770426124c041c48b1412020a03bc1e30bce0a1c59a811c80df07fc4a2402b80de0b2c16682c70056001405b822b11f622e41d283b90d0a236c2c28077131602f41e380ed08960d34045846081db001445c8d5d11f502f627588b881170ba402d800512ea0a1c2f380bd163e1e343c781e303ce1cbc3ac874513ee08c432c81110822077a03bc02b000a01bc166822b074a0ee446d88b9059623ec1638af31a2e0d341e381a50516278a015c2c700de253c015894d05962384433850900c601dc4a08679011603b42368367127603e4260805b0b320d3401183550f9e1cb43d28b83022e0e4c27f818709a503b6163806f129e00ac4a682cb11c2018c0768af309d20cbc1a640ed80de0b1c4a7802b129a01dc34285850116250433c82cb11c2219c2848063127611fc02d84c1069a008c1aa87cf0f4a2e0c157839281170b1c03b894100de253c015894d0596238428484b302321a14076858501160d3208cc06306ce24ec1c284c1069903b633c8063056e132449d847f01d900ae1768689005501de163806f00ee25341d782ec80ef0b1c4a78063059623841dc88c100de0e9408c834d00ee210c382832f08f624ec34d8509060e04dc1ba83d3039904de02d83a508b904663428585058e0b2c47085090117112c579820d038624ea03bc69b074a01bc2a585e70cee0cbc34f84b3039901be1d183b507560f1c0a7894f129a01dc4a083b900dd01de1d183ab029e25344a7807710ca0b2c4708867126e14241da83c70cf219fc08c84db056633ec1ae834d01fe179c2ca8811016a04dc34f8837107a281c3fa808b0e96156c5fe84dd185e1bc4337835b037211cc2868466826f12cc26788c10d2e04da08cc509003e0ac4460818b069a15a434b81188317179c06e414f829e10e422f414f876a0eac1e380050746278c4dc83b9059a0a5a03bc3b507560f1c1d1818b00ee00144f1814f137203a41dc8296829f0ed41d583c700ee0e8c00289e3164e23ec14380b7031619e400f88db099e2afa03bc3a3075625344a782cd03160ed41e382a309e613dc1f183b901be03c41048405102227ec1a6829510a201dc0a744f797ae007c46044f387560a8c153850908a7290c41b418b85960eac0c582a7129e0c141d1894d10ce24dc28483b5078e238415981e3040203fc0f8834d1022179c33b8595016a19fc22989fb0d3e10141dc894118b612ec52187f117fa30bc3a583f288a7323c27b418b876a0eac1e383a3000a02dc4f18b2711f60b94143803d153a1e2c50589fb069a080427984530716177c16686a5031608aa202c2e51a6d0f9624f856887c708ac4a043b9877a03bc1d28456852f01bc46d8b27151e22e44dc82e911f602f41d2878b141627ec4e7814f07721154048829687732a3c59388fb05ee00f449a406f875600144608941074a01bc0a7834d0bce19dc0e684b308560f4c34f882d106e1a54432867f04e907361a6800508ae11544548209077204bc1dd869503990ee61dc8697039b0dd4432840505ce13dc4fd412f88aa05fc097869907c60f94121825a829f0b2c0ce84170702053a037c3a50756001428482cb11c201bc2ec83ad105a18440b68daa80df186c037834d0bce08340e68b9d04fa12cc0bf8c8f03222192037c201164100de0378036844b089401b43f787ee00da03dc07b006d09de13b80368147028c01b405180a200da05bc0b7006d04de09b8036814f029c01b4307860e00da10ac215006d125624a8036817302e401b4119823200da038c071006d042e08580368237046c01b4505943200da26dcb1d006d127e4c780368903366c01b447595d600da235c931006d092612480368137026c01b446990c200da1f5cb51006d0d76552803686832a4c01b406d80da00da11fc23f006d093e12780368487090c01b41dd83ba00da12dc25b006d096612c803680e701cc01b425784ae00da12ec25d006d0cde2fa803685eb181c01b41f183e200da14dc29b006d07de0fb8036853b0a7401b421393b226cc16389490036084a167c2a705e22edc1f542b59afa0dcc1b182c084ab03245a24191832200da0b9c17313b1090612080368273095401b406f80de03bc6cd8c9d02710a8e1788ab4853f0bd401b428f85460aea03cc079051d)) (q (ReplayFast.packedGroup 6 0x19dc1a3881108da24ec3f5840d03962dc446040358d1e004a016c68700250096165802100060b1c47082b30006004c1638063069e12cc0f18201128a1654343851712990086163802108b60d3c009835d008e0b2c34380030016018c284894d11c224ec23b80f9081a166402d803511820e4c3d68705022e061c01b8161040200c2010c0130d0e000c00580c501de008416380630a12253446082cb032e132c4708015127627944a286770bce2f9426580e50e59005600a8a36804303bc0628003001611b424482c700c614244a688c11276103416581970396238400accb514c5004e163802100060094176868102fe002c00182c70a12008401282ed002a23040cb867f087a0b34165801306ba0314345868900c61a3401688651276323c13a872b14c500961638021000613bc61f4021858e00840f880ff0402000c005894f00c614244a68209069a204431f84d9004a12cc265845708b6230424480311a8a15fa012c4770cee018c012847b0c4624ea010c0030016289c15982c7118203144a782db0a1100760cb801d0131000e0028003164e23ec16688b9007e12241c0898b1aa20c1c010800f03ae1a0c08e4021800a000c01089e3064a00fc16688b9164e23ec244898b1aa20e0405b800b00a62194223834d0cee016c23680f9022e1cb450584811676236a01fc003000a2c9c47d800b0042278c192803f009607c424088db09961a5c432816f06d619dc1a6404b807e12a40bf403f80060084005803f10ca012c513807b0d2a04ba025c3070006001416688b9001600840f8800f02fe037c43c8512807f0014001802113c60b3445c80b700a500860018005064a1a6c01989eb069a05344c5848901510056077854e80071a4c432868f00c20b34348868700060c94005802105960d7415980ff05fa020c00a8cc50912012c172805909e201cc0b0815f02f6071403f80ad021500863498865059a000c00580ef05960bf40108331007d008616682cb05fa03bc34980030042002a030c2cd0d221a1c001800b00c20bd4423869301de0b2c01082fc80c31a3c6c8800d802a0034041405990ca0b3402c833105960bf401fc0610e9a00fa030c789140606ca02cc865059a008427d8de48097138445b403f918e13b444b403d8336132c50885cc8043219413c8865021213ec01e88b28007002c01f869b00b2088c001820100421134225400380b2018400188d109be13c43478cbc800700fc34d800b00b2088c1668003009613d4030800b00b200fc34d82230622235426f84f10d1e30d2030c03f0d36002c02c8223059a000c025831108f612cc174809f0cee018202cc0591af1027e4c082291391022e33b855e8107003c40f4059859a02ec023803f0016020c26582e902821a6c192809f03c608040fb817f08da022c457850b00b2226205dc083007e002c0f882cd013f027c04584f9115d027e20b811b1729022e17484fa8107002c01f808309020b3444b808583421a4c02988648107021404180e90081020e0238381010a1a4c432803f059a0b9416582a705e2136c0148899010622ca042c03f1af2091c005405385ca2812023c48902fd00fe00582cd02d200fc1718687116e236415382f1034202ec077804708ee03e4520877515c2045c02d89890912115a023c169007e0b8c34384390d1e0fea01fc2cd000a002c01f89eb0a2100fe35f85108057282c3f986770a82179c67e809e801700ac1ca86b113d60b34165802b072a002c00c83a5077200fc17e869100a622dc46c81950d1e05a462182e307a60eb466284a3010a1154158847508f600c41ec825b04ba1214243823f008d021617881b314061e24196828713b60cc42704053805635e401582cb059a00fc17e8395001600641dc83a505ca014c23d846f08960a9c1788083130a22cc46a805b08f203e45208195167d020e14987890f16280c5058a4113f622ba029c03f00560b2c1668395001600641d283b905ca0bf434282a705e200f40d9876f0ee61dec39382d705b2014c0418a6515e60d5a041c6b1010a0d2c44388d501062722042cd5110de231c4c0808382520a44207828504fe17440824053916616b419888af03aa229201fc02b072a002c00c82c7129a0b1c28482cb11c200ac1ca803f08f624ec02d83a50772230449b86850b0a03e423c80830e561cfc3aa8052810700ac1ca803f08f60e04163893b0a1211e407c8063074a112c4a285e70596238402d83b91182219c49b86b10d0a161450187790f9a020c3fd88230116031415880f101be0454408872d0e621bfc04281e70d26219415382e7057e081410f81e107de08dc30982dd0ca604ac20881ce813f0b9c68386a6810b179c33b8c2f09ba1d3c5fe823306b20d4c338866f05020a2415e84650a1e05dc378808502ad022e3fd894500c633ec26e834f08b1020e16588e1126e142438287430ebe014e08b8333022a05240a38143028a03140638cfb021900fe16382cb11c214241d2802b072a00fc4a28af3098224ea01fc2c7059623842848063007e150416380630bce19dc0158395074a1a142c28559069e116407880df102211541e98d9080170b3416582c700560e54029801b00c62534470800b1aa224ec1b38af300de020c12588c1003e0acc0f18c79007f00fc3f84083807e1f0202fc09f057d002e163801b00c6) (ReplayFast.packedGroup 6 0x100c03140e18856000a064c001116902ee000896c816f03244ec80b70b1e02ea064c585092a03ec1b481da817b00044da40b98782018a053c3bb078a131a01fc3b701d5009e01389b501d2136c162808d00c6032401389b5007e03a41d8845707a6039a01fc9cb004e26d405380c901d20b140468063129629f4070886501ca277c33b816f017a01644ec8aa101da116c05c8125150a048c01f837481db13c4073c68f17210396162808d01af1a1c03140c9858a0234043c69100c5009e162808d0d560b140468063004e35e201bc03700c5009e0138439010e36ec162808d00c6252c53e80bd006f27643488aa0804f10e40438dbb13960b14046806312960b2453e8037056203fc070886501ca277c06b80bd01ce009c0da86910d1e2e44064803e804f10e46e3802681cf018c4ec83d713be21946dd805902de363c34880e70d1e2e441ea82610cc60ddc12783ec81cf1a444f98b9104ee086427140bd8c7e0a1c05e40e5858a023435540e393b201f40318d8f084e0144333841507ad00de162808d00c61a4c01b40d785e2106201bc0d70566021c4e582c5011a252c53e80c518f6038c02c86ab006d035e162894b10ca10e40438dbb011a29f44ec82870d5602f64ef8da715ad021e162808d00c6021c3488100810f080421c80bd0242035c043886481af0804159825b048631ea043c0bd0872080409082c5092a252c1648a7d05aa035c171825b04ba0164043826d01c606a464e890881af252c17882a713b2080412d823705261e243bc82d6817b136c162894b14fa038443281b30ede1dec17882a70592038c07380d700b20b8c05e823705ad02f610080bd092e086c03f834081c30b1404680d38d26018a056c2a709620b741808bb2806f001403189df05d2133c33b8865054e0bc401b80ad03320f5c3488d9115420f541308051130e106c0d78355015611b422182a10f95009e21784c312da034c41b8843107a210450187cd0f261f143f580fd0882111401382cf1af1034e0698d7881bf058402c40d5854e1c82069c67905ca1e6201ac6d70069033e1bf8545085902f66e680bc8193120c1e58b90817b078440e401d8996141c23b80f9003a128468580cb018e0c343f187ef14061c1415a40bb8402114205bc9870b32276205ac001130e165c4e540af89be016203dc2d705b208ec096807a815b000431f83b7011a363a054c0010cce198c20a843e813f00044a5409980020236002894a810b03bc02c402586d205b40124083800223da03dc2510ec901de1de805880df09a418e40698376016201ac68d0069018e00089e080c30b9c35040598002235a02bc3b703620fda026c2f70ad90106051821501d2037c078800f0081012e14d838e808f0ac422c403f80e6058201bc9df0cf205ba01ac035003206343448001129608944184035800208f2016c7f313f2361412a80d28053031c5a2402583e60a7a00fc4990909004e02b828c801b30b45c1400b84ce0412001c01700190006163800300260064000800b003e009428488c1005209944a6402980160094284800300260064000801f1182065c26280c50066251433d801513d50096009800513d6000c00980190036000400f82cd0016225c115808d116d004e000800300160b3416380290d7e1b0c109802d1156142445b801f0986225c0098025115d00b601486bf00060b1c005802d136e02144a0402d80521afc16380010016006c00f82d1129900a600182cd058e0004062800b0456253c1f18509003e2304262801c802b071c5b24001858e0b34000800309b601bc4d74013916e01a444b40018002000c00980af000a000c4dc80190d8626ac109800b059a13d445540138002004c00d82cb1495004e166800b002a004c001802d042635e4361801b1142214c261867b05e20b943cc8ac510860c8401484d507ae0efc3c988a5072e2f84332402d802a19ec03b8012804b066c0fa401580360b340c688b68027000c22f40018006002c03182cd0a1224dc433894106ba0b2c47082b303c6080407f806f102219ec2ca8013129a00043e087cb0f8e280c52887050ebe27f45fe8687129e03dc0168025096e312c2f48645051d00060018941059a0804037800b0a121a1c05a80630b2a250433d81e308fa219c49b894f002a1fc43fd8a0314a20c2c07b87050ebe0094000804f019e01345fd8227022a0fe45534025816a11f44338937004900b605a847d10ce24dc1af802581f20ad200ac0630b2a250433d81e308fa219c49b8bfd004200543f3884b004a0d6c0168c2f055200d401b8253096a34ca01bc94110ce09bc68240358552081c2ca867b08fa104c0cf811f0a561d5421d84a6805b11f437683f31b3a308c0cf826e804b19ec5fe84b715f6157c2f480d50a8a080a010c35f019e2bea00ac0630ee21d64397859503c6250423e893706f601540d680888027002c0318509000625041ae82b301fe2044166820100de078c16588e10cf6130c1a387a90e06179c05a859508fa219c2178b6517061104067850106360d6c41e83f10531004661786f1061e2902001c0130006002c01084b300220314077844f058e018c2848209005a230403d82230596065c43288e1002a24ec57989450d221452008c2c7004a0d7401084b30006002c0318509005a253401a84db0566251407f84590022))) (q (q (ReplayFast.packedGroup 6 0x4d422d804f00920acc07982ac81a30a9c2a0820d0ab20bfc3f840c780fa0ce40cc40a780fa052419c806d03ba029c06f40a989220494158825d00da05540e64097815611dc001408382a60b8203dc00f037e02d42c5804e80d7003c033c2c30105013e096849103810126096812502d201240c7403d878a05da00dc14d00fa01240e1400f81ae057c04f80ab000607540df8677009e05cc14d801b017a040c0fb807102de21940e2830703ae0acc00780c507d6019c01e404f813e000c0df80ab003602f40d0810300e20ba406c400381ae000a025c3ad199100de036819b00270d4406f400380260b0c001402b80d20cfa011c2ef026e07ba009c0ab00d6277c47b804b0046000c0a881bf01a6219415380f90026177c2f38da7005612441068047057e107c04b8772802703e4069886505ce0a9c47b81bf0cee004c0158541041a162c02382bf07121dbc3f98a0b0ab23424353402b800627642488151025a00dc0e080e300fa06e4031401381f2034c43282a711ee06fc009820d008e0afc1c4802b0edd011e6a88986802723dc0df85950006034c43282e7054e19dc445896d0872054407c807b070e0e240638c2f008e1a9c25984bf09a2115c0bf80c50562013c0f380bf01a21cac009876f0ef60b6416e82ef046e078410b80a8802703e40a88a41057e0bbc1108111030e004a068c2a714061de415f827b05b902fe09581ed0dd231d2027c0f90b2a19dc26e874f17fa19bc12680d10f3a013c1bf80bf0e561d540888c4b03120aea05fc0f914061f3462381d8808f19dc063810301f2034c43282e7054e25b441b884314061de43828a41057e0bbc102804703c6079c11082b3018a043c08881e1032608dc5f681ce808f05442ca80d310ca13741a780470566043c05f81e1046e08fc16e81b1024e0cfc04d81570309031e0a880f901a6219417382a70fe21fd4501883d14820afc35382ef040a12cc22b817f0562078411f80a98362004a03dc0f90c7e034c43282e7054e23dc0df867712da261c2e2805b015201ec0f38381018e1a9c051872b14060afc10283de818f210c38288371406016c07c818d08f20ccc06381ce80f719dc2ca8c2f00b60a9c445896d09ba1d3c5fe834f06a60d6433781ed00f612cc25f845b0766031407a8713015b1cb40c6407b83da19bc17382a70cee1a9c1398837107a1dbc3ab877915c608bc03d80ad0572031c38d40a98ff61fd4382883d0d4e028e07c818d08f20de2035c2c70005012e011800111ee277c4da80ab0206133c0018151037e034c43282a70096177c2f38da7092201ac20f86670cc60ff43098135081e06c4403833f0eee2d72035c0030922054404a80e3080201f405481b1067d012e17381091369008e0018069036e02ac0018151000200644ef80d310ca0a9c47b8dbb000601a40a881bf0046001c4ec80370922038c0e64023911625b40348151070e008c177833f0136055c0438123172205c41e1848e804710bc07c806b08e629046b28775023e15143d48448800f1654239888b0206261c24c805b06aa008c3e787a517060e4c27f800680270cfc04d81570919000e0138159013e07540df800101c222d403882e9032a03640b9814f0026261c00183370095004e0ca82e901f20004445821d08f201044328291054e0bc4520876f0eea1dec57080e905ae045c12f8012808311e407c8041038a028c1be80c505060e0a06cc6770bce281406c81c510c901c6042807081c3000406b89de80070e2420f8003074e0384243400381ca039c001414f829e363a0acc09f017a032600d80ab804e0322003c4010155000e256841f0302056407280a1031604bc001800705ea0fb20c5c18b02ea000a0eac027023901763f989f90cee19bc219854d00b90436505810c838304941fe818f9b020702083c18f020d073603e833e83730cfc2118662836f02140dc807708b60e240db41c782c201cc06f41c585f6034a017c25904ae00bc03a41c3884a198a0e0c12d035506fe00089ca83770e041ed41b9810a01dc22b41b78062037a004c0091a7106d600d80bc836712a407b41af800216ec0644095800202520afc00113bd01f60a681490085000e001882c807f01fc03e815f007d02564b6888b1396261c47b8095019106ae043812304d60f6a0d4c087034f048c5c841a585be304c35b419b80da05720ccc06d01bd063623c8b4683170cdc0284141828207020bbc14109ad05660a081be80eb050403a405982b201620aec15d00b1056e0ad805882e30f2c02c416b890601620b4c1ab00b101b6036805882ab055402c4167836e016206dc0db00b101ce039805882c313c402c413d827a01620a9c15300b104ee09d805882bf1ac419140638d7a018a0abc41b00c505461d48062829f0e54031414d8632018a0a4c31700c5051621a8062826f0c5403141358c6a018a097c62f00c504b61eb8062824b1b2c03141238d1e018a015c5870055047e00d8746823b000416940958cf6025208cc67705d5008e2388022821b19dc34f4071800201c2085c3b706c100f6174803c821311cc56440e985c603a2026c1f3009903461a180d0820b07cc1f240ff879a07f207ec47f026903ee00086e281ef000455040f1800217ba013c001004d03be052837081db099c5da40eb89a20542074c2f3064d039e1e9800281cb) (ReplayFast.packedGroup 6 0x440018005013e06fc248803d083e005c333880707fa1ddc195403d8006001404f802900d21244008821d004606bc01684010cc6199c01e841502e205ac194403d8012007a016c8b5130e016c0df8355016a0874445896d012a0e4c26687ad0f4a1c1401640078022222c4b688b5000600241098c8f000e0e1c005c2a700060c140df867b085e002c1a280cf1ac9001e0018011004606fc45a8009000a027c01480690cf6001a017c9f90fe6017418f40298002008c00788b501ba033400184cf0d36001404f81bf0bbe179c6d3804f092200a44c3801704c61ffa014c1bf111625b402d81190159008e0018005013e00044ef83910d120c4c5d6401b95760c1418481a4802f107c33186670c26103c1fe4009800602641628023002e000c014804f003600044ec84910012107c01f842b07a606cc331802f0bba2e4200dc029009e005c1c4801b001e06fc00089d90922002420f842b07a606cc5ac8663172206442c283fd0c2617740878541081e095c22c87ff03c60d3c3f9808a805306fc00d86770006179c05580290002006c31f801707121a6c01e817902fe11540f8824306ca012c0c8825b053a01d2025c6950c21005e001801b001e00040558023130e005c024c86505ce0c14153805b08f203e45c48a410ede1dd43bd8ae105b2050c08b40178002005c01ec42b07a600c634a8b90802f000400d8023002e27642488031021e064434b80f6802f000c0df85e7015619dc00b802990ca0a9c182845300c1005e055800105aa0c1c0148d390092043c21583d30d2a005a014c00f0006087431f85c5130e016c445896d016a06fc33b846d070203e40258115022e028c01483330196051c0c486a306e620dc501803c8097354400181bf0bce19dc395872d0e621c1418581f90fe6282c3a2830d185e1a7c025821109a212fc3b0824d1a2208e42a185d4809f0eac257401b8002277c1c8801a8063116c0188491001e087418380f300ca0dd412c83d9048206c402b80b3008901260bf81f104860122025c28903d1012622a804b0062096a01ec2bf05820aac1b1402380d206da00dc3af175900261c4817900120edc24884ad02fe06c40de81f1047e04e412b82f500e9004600180670119003e001800500ce027a005c473085e000c0df8a41097a0d146b2876f0a1a0dfc2a189f90f3a0f441264009876e01a403b84ac8007000c055800b01c200240df806b04ca003c0278001136a065c2ca85e7111625b433b82e7054e35c40b28837108620f44c387790e0a1fd4008827d035230bc1e4846906ca08dc22c82dd08da330c05f40118bce165433b8d71107a1fd4617819705ce132c4218743041620fc3a2875f106e1de40b286a91896194420380ed017e0b72007c4cb0bce03145f2810d0e59002e004806b015600040708003037e002c00889b48017002c0078001010a0cf40e381a88023013c2ca85e7098604343f28a730ede000423e888b12da19dc15384e7107a1f143fa801080170024000888b12da01ac05580e1000606fc0698865003626d404281230016071c02c400b837e000c070800f015601ac004800101a621944b6888b0016006c011816902ce010c0a28063010e1292011c001136a021415385950bce25b433b80230d3e12cc22d834f01a1008e1068837108620f441f8a030ebe1fd43a2805e80370a9c2ca85e70cee130c23e84e7021a20f43b787e50f8a1fd4539801196b61d2c008400b8002034c432896d05de01f419c808f001626d404280c7038e02bc0d3400b854e179c26184e7021a20f43b787f50e960a92004c06b0156040c007800101c2000c0df89d9024a124403d8009009226d4011833f001604b40918063010e060407b8b9102821084028400b801e00044ec8125092206fc00180e1015601ac03d8009009226d4011833f1116040c192803d06ba006c0a0808f00fe0284027867705aa0b9c005824906060c040f18079048a2b5459a88150eaa17945038629081d00f6158803d009f034c432403d8002043c0e480c5041a065c265888b12da040c33b82e7007a103c309806309fe06040a080a1009e09742ef86a7106e11dc07c81a2807b0b9c33b88070ffe1d0c3af8a0b029603ac20e86a70bca07b2011c197099600044ec81250922222c33b869b05de04dc0a6807d0292219404782e7009e002c096803d0bbe1a9c41b8a03004500f60ba80b100a2029412e81dd007a0e72005c2a715b61dbc3b9877b0e4e0b5c16c840f0ba204a4005404f811e0004445896d018a043c0e481f108d6013c096817500b3021c5c8404f854e0b9c33b820d15b61dbc3b9874114161bfc075841d0e21012600480ab01c20994001401b82fa05ec15980c301e10026007800113b20494248806b043a013c4da808500120cfc0b48167008604d402486630cbe006c20a839f07361162004c085001e002406380af01ed013e00089d90092003c00089d9024a000c07080ab012e013c248833f02d2059c021813500c613fc0c384c30cc610042928c930fc5013e21c80d309221a6c03e833900da013c05380c700b212ac07b404f8152012604380f68037003c001804f009205842144009801e021409280d3092202ac08180010006053403e81490672031c03681dd00b202bc097813f0036126c0044049801e04942488085018e0cfc0b481670086)) (q (ReplayFast.packedGroup 6 0x14c0208864800b027c001c067000202ac002804700660b1c4ef8027000a000c003800b0012054400c88b501a6219412587c10586280c47b820d1445002600588b5136a00240028007058623dc12580f902661f02004c00b00060024109400b80060124008800d07a6002a006c003071200940bf400b809a2e42001c001004e277c0038003116a09944da40038586001c45a88f7000a222c4b6801d01f2083423b81970006132c1c380d310ca0b9c153800b057e1dbc3b9877514161c9c57087eb0d4a28d46be81cb09720f3c2e4864307e9002e6b882a719ad001e00082c5000e277c45a800509ca083400689b50cf2015c02c800910ca2764153800f001612cc0b580f9085e11cc02a82bf002e1f0c3b7400f991e0012006c38900ee021401c400b82a201a40158037091e0e7c1cc80228013008400a4007858a001c4ef84e5000a22d41068059005e2194153800906ba207400f804b09ce0bfc41b4009800a016443282a7041a031400482ff0f810026261867916c9001e00389b4800b000401980051296002c06489b4800b009c002800f13be002c4da88b50012004c006801b006213f41f383e10051006e0a8801a8063002c4da8005001e00340a8848f03520f741ec802980ae005a006c4ff001a092a00dc1bd036201f40a280628027003c0434009800a003c00d800902e206a2004c005001e034c03481510012002c0148499090a03bc009815c80530014007806902a2002424780ef0352057406f83dd07b203042f780168037003c161801a801f00cc013800b136a00c447b88b5006a00a44c3847f00b6219400780c5171100a601a8865060a0a9c45a808d001626d401d8029007a143425e403b807600d44328305054e22d44ef808d001626d4002849d007a276420f84bd148213fc3b7810b13f2092c0b5403d870e00d44328305054e22d44ef800b136a25b452083450ede1dc41bf8a0b10961e7462d87b5049900d645a803111ee277c00589b5006a261c02c84cf007a0d3c02580dc807b033423f805b07d2110a014c00513b2013c20f802900862e4201ac8b500b2277c00589b501ba177c01f403185860232017c0db001d006e01d801b010e014200dc03f003600ec02b802f08c6021c1354009825a00d405c8009006206aa01bc06902a21234015c06902a2055c01b809b00fa00aa00ac3b7083e124400a8666801304b40dd40058066002c4da80050192252a002c9df0586002447b800b136a19e4261896d111602ac01e847d13b201744c3805b12ee166402c8865008a210c41e88410e0a1d7c3e287eb18be095407e8a7306e608bc00281d1085e0352022c40d0b32016c23e80570cf2130c00584e718b6177c2f1804b008a0d3c12e8393160a026c3d187a70862058c50187e7049a2b8c539821080bb00fc04380548013277c00580091369016607d800e80170004005803313bd002e4b6869b0002002a001c0b700050096012800280af080400140558202000a028c1050005013604880028097044c0014005800a07aa019c033000501260b68002808b0484001404381fe000a01fc131000500f624a800280770ffc00140398816000a01ac3cd000500c60e98002805f046c001402d8126000a014cb530005008e2b58002804316bc001401f86da000a00dc2350005005e2b68002802b09c4001401186d2000a005c0ab13be002c00180990021002e272800b00060046007810f08ea06a2005c0070016003c001810f033a261c0248003009a1a5c24f400f89b6000a003c003010a136a002c54b000702ec00080ab0006001c002808113bd001600180ab000202642728007000a002e445801c800b000c04c8003000e00140448c9501550016003800301560014000801113b2003c2bf816702d2010c042833906ba0004183800b0482207407b813b05c100460018007015618fc007857f010a002c34a8038801f001c001857f010a071c0008017015e00c2005c16902ce026c02280430482020c12c4005817a000400280ab037e001c0018197019a131433d8014800b000c002809f0016277c007803513b1003e0558103000610e4002809f0016277c445896d001e1a344328011096635cc19e8bac802306fc2ca800708fa000c00881e703ca006c4288849109e21343bb89f90fd61d140d683490826067c037401b837e00440f281e700060a9c2df8305000e1ed46ce801f14061de455d801b01ea2eca00fc1bf03ca079c2ca800708fa19ec00187c1102e2d6c18e86ed06920e82008c003000e11f41828107054e16fc64781bf0b2a0044501877914a2148455d880b0f6a367410380f50812060c02a819f051214ac5fa82328023000c003847d060a041c15385bf037e165433d87550f821f8c3f8809d16b60084108837304a6140c2ba400b8002001c0018009911625b4013803b1169001e00480bd004e00040018029000a027c0038069003d001e43280230006001404f8007009e222c4b688b50022323c0058003054e0c140df847f06de12ec016876f148100b623f83550b2a00ba003c003000a027c0148069000e007e07d801702e205ac018401781be056c039813d0061001e45a8003000a027c014806910ca0c141538007002e06cc00f841f041e123a00fc865000e005c0d980110046000c0048005013e00a403481af003e1004016401790ca) (ReplayFast.packedGroup 0 0x270006047400180ab000200140da8071032a00cc4ef802d130e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478430 : (runProg 6 (evenMask 217) (s2478430,get4 s2478430 0) p2478430).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h27 h43 h60 h64 h90 h92 h94 h122 h125
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u59 := (R u57 (R u43 (R u27 Z3015 27) 43) 57)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478430 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3787,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u90 Z908 90),Z2011,Z2792⟩,⟨⟨(R u71 Z322 71),Z3928,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1189,Z2241,(R u92 Z3097 92)⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R Z4003 u22 22),(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,(R u27 Z1564 27),(R u43 Z2383 43),Z3336⟩,⟨⟨(R u71 Z740 71),Z4108,(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z1813 u107 107),(R (R Z2644 u113 113) u123 123),Z3599⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3831,(R u1 Z39 1),(R u1 Z39 1)⟩,Z973,Z2053,Z2817⟩,⟨⟨(R u71 Z362 71),Z3946,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1224,(R u37 Z2285 37),(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R u92 Z589 92),Z4053,(R u92 Z589 92),(R u92 Z589 92)⟩,(R Z1604 u91 91),Z2450,Z3401⟩,⟨⟨Z777,(R Z4126 u60 60),Z777,Z777⟩,Z1865,Z2677,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3878,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1051,Z2138,Z2860⟩,⟨⟨(R u65 Z418 65),Z3965,(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2340,Z3294⟩,⟨⟨Z652,Z4070,Z652,Z652⟩,Z1659,(R u57 Z2490 57),Z3452⟩,⟨⟨Z806,(R Z4150 u60 60),Z806,Z806⟩,(R u101 Z1898 101),Z2696,Z3707⟩⟩,⟨⟨⟨Z186,(R Z3902 u22 22),Z186,Z186⟩,(R u7 Z1135 7),(R u43 Z2188 43),Z2908⟩,⟨⟨Z477,Z3984,Z477,Z477⟩,(R (R Z1494 u89 89) u94 94),Z2365,Z3310⟩,⟨⟨(R Z704 u94 94),Z4091,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1734,Z2566,Z3519⟩,⟨⟨(R (R Z859 u89 89) u113 113),(R Z4166 u60 60),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,(R u101 Z1936 101),Z2754,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3809,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u27 Z922 27),Z2026,Z2796⟩,⟨⟨(R u71 Z331 71),Z3932,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1201,Z2263,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z551,(R Z4007 u22 22),Z551,Z551⟩,Z1569,(R u43 Z2389 43),Z3351⟩,⟨⟨Z759,Z4112,Z759,Z759⟩,Z1819,Z2650,Z3614⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3837,(R u1 Z45 1),(R u1 Z45 1)⟩,Z989,Z2059,Z2830⟩,⟨⟨(R u71 Z366 71),Z3950,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u57 (R u27 Z1250 27) 57),(R u125 (R u101 Z2310 101) 125),(R Z3184 u64 64)⟩,⟨⟨Z602,Z4058,Z602,Z602⟩,Z1614,(R Z2460 u64 64),Z3417⟩,⟨⟨Z785,Z4130,Z785,Z785⟩,Z1869,Z2681,Z3656⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3882,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1075 u69 69),Z2142,Z2869⟩,⟨⟨Z444,Z3969,Z444,Z444⟩,(R u92 (R u90 Z1434 90) 92),Z2344,Z3298⟩,⟨⟨Z665,Z4075,Z665,Z665⟩,(R u37 (R u1 Z1678 1) 37),(R u57 Z2503 57),Z3471⟩,⟨⟨Z811,Z4154,Z811,Z811⟩,Z1905,(R u37 Z2703 37),Z3713⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z3910,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,(R u7 Z1148 7),(R (R u43 Z2195 43) u59 59),(R u57 Z2916 57)⟩,⟨⟨(R u90 Z482 90),Z3988,(R u90 Z482 90),(R u90 Z482 90)⟩,Z1516,Z2369,Z3317⟩,⟨⟨(R u7 Z713 7),Z4095,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1752,(R (R Z2589 u113 113) u122 122),Z3545⟩,⟨(R (R Z885 u22 22) u26 26),(R u101 Z1940 101),Z2765,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u27 Z935 27),Z2030,Z2800⟩,⟨⟨(R u7 Z338 7),Z3936,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1209,Z2268,(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨(R Z567 u28 28),(R Z4012 u22 22),(R Z567 u28 28),(R Z567 u28 28)⟩,Z1581,Z2398,Z3375⟩,⟨⟨Z768,Z4118,Z768,Z768⟩,Z1843,Z2657,Z3618⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z995 u28 28),(R u57 Z2070 57),Z2837⟩,⟨⟨(R u71 Z370 71),Z3955,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u92 (R u90 Z1328 90) 92),(R u125 (R u101 Z2322 101) 125),Z3211⟩,⟨⟨(R Z623 u5 5),(R Z4062 u60 60),(R Z623 u5 5),(R Z623 u5 5)⟩,(R (R Z1629 u28 28) u64 64),Z2479,Z3436⟩,⟨⟨Z794,Z4135,Z794,Z794⟩,(R u37 Z1885 37),Z2686,Z3663⟩⟩,⟨⟨⟨Z156,Z3886,Z156,Z156⟩,Z1115,Z2158,(R Z2881 u64 64)⟩,⟨⟨Z458,Z3974,Z458,Z458⟩,(R u92 Z1440 92),Z2349,Z3302⟩,⟨⟨Z678,Z4079,Z678,Z678⟩,Z1723,Z2551,Z3503⟩,⟨⟨(R u1 Z821 1),Z4158,(R u1 Z821 1),(R u1 Z821 1)⟩,(R u37 Z1910 37),(R u37 Z2716 37),Z3719⟩⟩,⟨⟨⟨Z291,Z3916,Z291,Z291⟩,(R u71 Z1163 71),(R u43 Z2225 43),(R u57 Z2927 57)⟩,⟨⟨(R u90 Z486 90),Z3993,(R u90 Z486 90),(R u90 Z486 90)⟩,(R u27 Z1554 27),Z2373,Z3322⟩,⟨⟨(R u7 Z720 7),Z4099,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1758,Z2594,Z3575⟩,⟨(R u90 Z895 90),(R u37 (R u7 Z1962 7) 37),Z2780,Z3775⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3827,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z964 u91 91),Z2035,Z2810⟩,⟨⟨(R u7 Z342 7),Z3940,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1220,(R Z2273 u107 107),(R u125 Z3155 125)⟩,⟨⟨(R Z572 u28 28),(R Z4016 u22 22),(R Z572 u28 28),(R Z572 u28 28)⟩,Z1589,Z2418,Z3386⟩,⟨⟨Z772,Z4122,Z772,Z772⟩,Z1855,Z2666,Z3633⟩⟩,⟨⟨⟨Z88,Z3874,Z88,Z88⟩,(R (R Z1044 u5 5) u22 22),Z2117,Z2850⟩,⟨⟨(R u1 Z392 1),Z3959,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u27 Z1358 27),Z2333,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z631,Z4066,Z631,Z631⟩,(R u92 Z1638 92),Z2484,Z3445⟩,⟨⟨Z799,Z4139,Z799,Z799⟩,(R u101 Z1891 101),Z2690,Z3670⟩⟩,⟨⟨⟨Z160,Z3898,Z160,Z160⟩,(R Z1126 u94 94),(R (R Z2167 u105 105) u122 122),(R Z2885 u64 64)⟩,⟨⟨Z470,Z3978,Z470,Z470⟩,(R Z1470 u61 61),Z2358,Z3306⟩,⟨⟨(R Z699 u94 94),Z4085,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1728,Z2562,Z3510⟩,⟨⟨Z833,(R Z4162 u60 60),Z833,Z833⟩,(R u101 Z1932 101),(R u125 (R u101 Z2734 101) 125),Z3746⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3922,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1172 71),(R u43 Z2232 43),(R u57 Z2952 57)⟩,⟨⟨(R u43 (R u27 Z503 27) 43),Z3997,(R u43 (R u27 Z503 27) 43),(R u43 (R u27 Z503 27) 43)⟩,(R u27 Z1559 27),Z2377,Z3327⟩,⟨⟨Z728,Z4103,Z728,Z728⟩,Z1763,(R Z2619 u59 59),Z3589⟩,⟨Z903,(R u101 (R u71 Z1988 71) 101),Z2786,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3789,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u90 Z910 90),Z2022,Z2793⟩,⟨⟨(R u71 Z327 71),Z3929,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1191,Z2260,(R u92 Z3098 92)⟩,⟨⟨Z546,(R Z4004 u22 22),Z546,Z546⟩,(R u27 Z1565 27),Z2385,Z3337⟩,⟨⟨(R u71 Z746 71),Z4109,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1814,(R (R Z2646 u113 113) u123 123),Z3602⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3832,(R u1 Z40 1),(R u1 Z40 1)⟩,Z974,Z2054,Z2821⟩,⟨⟨(R u71 Z363 71),Z3947,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1228,(R u37 Z2287 37),(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R u92 Z591 92),Z4054,(R u92 Z591 92),(R u92 Z591 92)⟩,(R Z1605 u91 91),(R Z2456 u64 64),Z3403⟩,⟨⟨Z778,(R Z4127 u60 60),Z778,Z778⟩,Z1866,Z2678,Z3652⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3879,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1054,Z2139,Z2862⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3966,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u92 (R u90 Z1431 90) 92),Z2341,Z3295⟩,⟨⟨Z653,Z4072,Z653,Z653⟩,(R u37 (R u1 Z1666 1) 37),(R u57 Z2493 57),Z3458⟩,⟨⟨Z807,Z4151,Z807,Z807⟩,(R u101 Z1899 101),Z2697,Z3708⟩⟩,⟨⟨⟨Z188,Z3907,Z188,Z188⟩,(R u7 Z1137 7),(R (R u43 Z2191 43) u59 59),Z2909⟩,⟨⟨(R u90 Z478 90),Z3985,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1503,Z2366,Z3313⟩,⟨⟨Z705,Z4092,Z705,Z705⟩,Z1735,Z2567,Z3521⟩,⟨⟨Z864,Z4167,Z864,Z864⟩,(R u101 Z1937 101),Z2755,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3816,(R u65 Z22 65),(R u65 Z22 65)⟩,Z924,Z2027,Z2797⟩,⟨⟨(R u71 Z332 71),(R Z3933 u60 60),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1202,Z2264,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z553,(R Z4008 u22 22),Z553,Z553⟩,(R u27 Z1571 27),Z2392,Z3353⟩,⟨⟨Z761,Z4113,Z761,Z761⟩,Z1831,Z2651,Z3615⟩⟩,⟨⟨⟨Z61,Z3840,Z61,Z61⟩,(R Z991 u28 28),Z2060,Z2832⟩,⟨⟨(R u71 Z367 71),Z3951,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u57 (R u27 Z1251 27) 57),(R u101 Z2311 101),(R u125 Z3186 125)⟩,⟨⟨Z605,Z4059,Z605,Z605⟩,Z1620,(R Z2461 u64 64),Z3432⟩,⟨⟨Z787,Z4131,Z787,Z787⟩,Z1870,Z2682,Z3658⟩⟩,⟨⟨⟨Z141,Z3883,Z141,Z141⟩,Z1108,Z2143,Z2871⟩,⟨⟨Z451,Z3970,Z451,Z451⟩,(R u92 (R u90 Z1435 90) 92),Z2345,Z3299⟩,⟨⟨Z675,(R Z4076 u60 60),Z675,Z675⟩,(R u101 (R u65 Z1692 65) 101),Z2541,Z3472⟩,⟨⟨(R u1 Z814 1),(R Z4155 u60 60),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u37 Z1906 37),(R u37 Z2706 37),Z3715⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u22 22),Z3913,(R (R Z271 u5 5) u22 22),(R (R Z271 u5 5) u22 22)⟩,(R u7 Z1149 7),(R (R u43 Z2196 43) u59 59),(R u57 Z2917 57)⟩,⟨⟨(R u90 Z483 90),Z3989,(R u90 Z483 90),(R u90 Z483 90)⟩,(R (R Z1525 u22 22) u26 26),Z2370,Z3318⟩,⟨⟨(R u7 Z714 7),Z4096,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1753,(R (R Z2591 u113 113) u122 122),Z3550⟩,⟨(R (R Z889 u22 22) u26 26),(R u101 Z1941 101),Z2767,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3824,(R u65 Z31 65),(R u65 Z31 65)⟩,Z940,Z2031,Z2806⟩,⟨⟨(R u7 Z339 7),Z3937,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1210,Z2269,(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨(R Z569 u28 28),(R Z4013 u22 22),(R Z569 u28 28),(R Z569 u28 28)⟩,Z1582,(R u43 Z2401 43),Z3382⟩,⟨⟨Z769,Z4119,Z769,Z769⟩,Z1844,Z2659,Z3619⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z996 u28 28),(R u57 Z2074 57),Z2839⟩,⟨⟨Z386,Z3956,Z386,Z386⟩,(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),Z2329,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z625 u5 5),Z4063,(R Z625 u5 5),(R Z625 u5 5)⟩,(R Z1630 u64 64),Z2481,Z3437⟩,⟨⟨Z795,Z4136,Z795,Z795⟩,(R u37 (R Z1888 u5 5) 37),Z2687,Z3665⟩⟩,⟨⟨⟨Z157,Z3895,Z157,Z157⟩,Z1121,Z2161,Z2882⟩,⟨⟨(R Z461 u26 26),Z3975,(R Z461 u26 26),(R Z461 u26 26)⟩,(R u92 (R Z1445 u91 91) 92),Z2351,Z3303⟩,⟨⟨Z680,Z4080,Z680,Z680⟩,Z1724,Z2553,Z3505⟩,⟨⟨(R u1 Z823 1),(R Z4159 u60 60),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u37 Z1911 37),(R u37 Z2719 37),Z3721⟩⟩,⟨⟨⟨Z293,Z3918,Z293,Z293⟩,(R u71 Z1165 71),(R u43 Z2227 43),(R u57 Z2928 57)⟩,⟨⟨Z493,Z3994,Z493,Z493⟩,Z1556,Z2374,Z3323⟩,⟨⟨(R u7 Z722 7),Z4100,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1760,(R Z2615 u59 59),Z3577⟩,⟨Z897,(R u37 (R u7 Z1971 7) 37),Z2781,Z3776⟩⟩⟩,⟨⟨⟨⟨Z35,Z3828,Z35,Z35⟩,(R Z968 u91 91),Z2048,Z2811⟩,⟨⟨(R u7 Z343 7),(R Z3941 u22 22),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1221,(R Z2274 u107 107),Z3158⟩,⟨⟨(R u92 Z578 92),Z4050,(R u92 Z578 92),(R u92 Z578 92)⟩,(R Z1600 u91 91),(R Z2430 u107 107),Z3388⟩,⟨⟨Z774,Z4123,Z774,Z774⟩,Z1856,Z2674,Z3635⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3875,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1046 u5 5) u22 22),Z2122,Z2856⟩,⟨⟨(R u1 Z398 1),Z3960,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2335,(R u125 Z3239 125)⟩,⟨⟨Z632,Z4067,Z632,Z632⟩,(R u92 Z1650 92),Z2485,Z3446⟩,⟨⟨Z800,Z4147,Z800,Z800⟩,(R u101 Z1892 101),Z2691,Z3689⟩⟩,⟨⟨⟨Z161,Z3899,Z161,Z161⟩,(R Z1127 u94 94),(R (R Z2168 u105 105) u122 122),Z2887⟩,⟨⟨(R u90 Z472 90),Z3979,(R u90 Z472 90),(R u90 Z472 90)⟩,(R Z1471 u61 61),Z2359,Z3307⟩,⟨⟨(R Z701 u94 94),Z4086,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1729,Z2563,Z3512⟩,⟨⟨(R u65 Z840 65),Z4163,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u101 Z1933 101),(R u125 (R u101 Z2740 101) 125),Z3750⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3925,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1174 71),Z2234,(R u57 Z2954 57)⟩,⟨⟨(R u43 (R u27 Z509 27) 43),Z3998,(R u43 (R u27 Z509 27) 43),(R u43 (R u27 Z509 27) 43)⟩,(R u27 Z1560 27),Z2379,Z3328⟩,⟨⟨(R u71 Z733 71),Z4104,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1765,(R (R Z2641 u113 113) u123 123),Z3591⟩,⟨(R u90 Z904 90),(R u101 (R u71 Z1997 71) 101),Z2788,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3791,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z917,Z2023,Z2794⟩,⟨⟨(R u71 Z328 71),Z3930,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1199,Z2261,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z547,(R Z4005 u22 22),Z547,Z547⟩,(R u27 Z1566 27),Z2386,Z3339⟩,⟨⟨Z754,Z4110,Z754,Z754⟩,(R Z1817 u107 107),Z2647,Z3610⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3833,(R u1 Z42 1),(R u1 Z42 1)⟩,Z976,Z2056,Z2824⟩,⟨⟨(R u71 Z364 71),Z3948,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1233,(R u37 Z2291 37),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z594,Z4055,Z594,Z594⟩,Z1606,Z2457,Z3405⟩,⟨⟨Z780,Z4128,Z780,Z780⟩,Z1867,Z2679,Z3653⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3880,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1056,Z2140,Z2863⟩,⟨⟨Z440,Z3967,Z440,Z440⟩,(R u92 (R u90 Z1432 90) 92),Z2342,Z3296⟩,⟨⟨Z663,Z4073,Z663,Z663⟩,(R u37 (R u1 Z1672 1) 37),(R u57 Z2497 57),Z3467⟩,⟨⟨Z809,Z4152,Z809,Z809⟩,(R u101 Z1901 101),Z2699,Z3710⟩⟩,⟨⟨⟨Z191,Z3908,Z191,Z191⟩,(R u7 Z1139 7),(R (R u43 Z2193 43) u59 59),Z2910⟩,⟨⟨Z479,Z3986,Z479,Z479⟩,Z1504,Z2367,Z3314⟩,⟨⟨(R u7 Z707 7),Z4093,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1749,Z2583,Z3524⟩,⟨Z868,(R u101 Z1938 101),Z2758,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3820,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u27 Z926 27),Z2028,Z2798⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z3934 u60 60),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1205 u22 22),Z2265,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z557,(R Z4010 u22 22),Z557,Z557⟩,(R u27 Z1572 27),(R u43 Z2394 43),Z3359⟩,⟨⟨Z764,Z4114,Z764,Z764⟩,Z1836,Z2653,Z3616⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3841,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z992 u28 28),Z2061,Z2833⟩,⟨⟨(R u71 Z368 71),Z3953,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u57 Z1253 57),(R u125 (R u101 Z2316 101) 125),(R u125 Z3187 125)⟩,⟨⟨Z609,Z4060,Z609,Z609⟩,(R Z1627 u28 28),Z2464,Z3433⟩,⟨⟨Z788,Z4133,Z788,Z788⟩,(R u37 Z1874 37),Z2684,Z3660⟩⟩,⟨⟨⟨Z153,Z3884,Z153,Z153⟩,Z1112,Z2154,Z2875⟩,⟨⟨Z453,Z3971,Z453,Z453⟩,(R u92 (R u90 Z1436 90) 92),Z2346,Z3300⟩,⟨⟨Z676,Z4077,Z676,Z676⟩,(R u101 (R u65 Z1698 65) 101),Z2542,Z3483⟩,⟨⟨(R u1 Z817 1),Z4156,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u37 Z1907 37),(R u37 Z2710 37),Z3716⟩⟩,⟨⟨⟨Z287,Z3914,Z287,Z287⟩,(R u71 Z1158 71),Z2223,(R u57 Z2918 57)⟩,⟨⟨Z484,Z3990,Z484,Z484⟩,(R (R Z1526 u22 22) u26 26),Z2371,Z3319⟩,⟨⟨(R u7 Z716 7),(R Z4097 u60 60),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1754,(R (R Z2592 u113 113) u122 122),Z3572⟩,⟨Z891,Z1957,Z2770,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3825,(R u65 Z32 65),(R u65 Z32 65)⟩,Z947,Z2033,Z2807⟩,⟨⟨(R u7 Z340 7),Z3938,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1212,(R Z2270 u107 107),(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨(R Z570 u28 28),(R (R Z4014 u22 22) u60 60),(R Z570 u28 28),(R Z570 u28 28)⟩,Z1583,Z2406,Z3384⟩,⟨⟨Z770,Z4120,Z770,Z770⟩,Z1845,Z2660,Z3620⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1019,(R u57 (R u43 Z2076 43) 57),Z2841⟩,⟨⟨Z387,(R Z3957 u60 60),Z387,Z387⟩,(R u27 Z1352 27),Z2330,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z626,Z4064,Z626,Z626⟩,(R (R Z1631 u28 28) u64 64),Z2482,Z3439⟩,⟨⟨Z797,(R Z4137 u60 60),Z797,Z797⟩,(R u101 Z1889 101),Z2688,Z3666⟩⟩,⟨⟨⟨Z158,Z3896,Z158,Z158⟩,(R Z1123 u94 94),(R (R Z2164 u105 105) u122 122),(R Z2883 u64 64)⟩,⟨⟨Z467,Z3976,Z467,Z467⟩,Z1447,Z2353,Z3304⟩,⟨⟨Z689,Z4082,Z689,Z689⟩,Z1726,Z2559,Z3508⟩,⟨⟨(R u1 Z827 1),Z4160,(R u1 Z827 1),(R u1 Z827 1)⟩,(R u37 Z1912 37),(R Z2722 u61 61),Z3722⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3920,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1169 71),(R u43 Z2228 43),(R (R (R u57 Z2929 57) u59 59) u61 61)⟩,⟨⟨(R u27 Z496 27),Z3995,(R u27 Z496 27),(R u27 Z496 27)⟩,Z1557,Z2375,Z3324⟩,⟨⟨(R u7 Z723 7),Z4101,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1761,(R Z2616 u59 59),Z3578⟩,⟨(R u90 Z899 90),(R u37 (R u7 Z1973 7) 37),Z2783,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3829,(R u1 Z36 1),(R u1 Z36 1)⟩,Z970,Z2049,Z2813⟩,⟨⟨(R u7 Z344 7),Z3944,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1222,Z2276,Z3178⟩,⟨⟨(R u92 Z582 92),Z4051,(R u92 Z582 92),(R u92 Z582 92)⟩,(R Z1601 u91 91),Z2435,Z3390⟩,⟨⟨Z775,Z4124,Z775,Z775⟩,Z1858,Z2675,Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3876,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1047 u5 5) u22 22),Z2126,Z2858⟩,⟨⟨Z410,(R Z3961 u22 22),Z410,Z410⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),Z2336,(R Z3262 u123 123)⟩,⟨⟨Z635,Z4068,Z635,Z635⟩,(R u92 Z1651 92),Z2486,Z3449⟩,⟨⟨Z804,Z4148,Z804,Z804⟩,(R u101 Z1895 101),Z2692,Z3690⟩⟩,⟨⟨⟨Z163,Z3900,Z163,Z163⟩,(R Z1128 u94 94),(R Z2169 u122 122),Z2906⟩,⟨⟨Z473,(R Z3980 u22 22),Z473,Z473⟩,(R Z1472 u61 61),Z2361,Z3308⟩,⟨⟨(R Z702 u94 94),Z4089,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1730,Z2564,Z3514⟩,⟨⟨(R u65 Z843 65),Z4164,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u101 Z1934 101),(R u101 Z2742 101),Z3752⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3926,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1182,Z2236,Z3095⟩,⟨⟨(R u43 (R u27 Z512 27) 43),(R Z4001 u22 22),(R u43 (R u27 Z512 27) 43),(R u43 (R u27 Z512 27) 43)⟩,Z1562,Z2380,Z3333⟩,⟨⟨(R u71 Z736 71),Z4105,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u43 Z1773 43),(R (R Z2642 u113 113) u123 123),Z3593⟩,⟨(R u90 Z905 90),(R u101 (R u71 Z1999 71) 101),Z2790,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3792,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u27 Z919 27),Z2025,Z2795⟩,⟨⟨(R u71 Z330 71),Z3931,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1200,Z2262,(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨Z548,(R Z4006 u22 22),Z548,Z548⟩,Z1568,(R u43 Z2388 43),Z3341⟩,⟨⟨Z758,(R Z4111 u60 60),Z758,Z758⟩,Z1818,Z2648,Z3613⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3835,(R u1 Z44 1),(R u1 Z44 1)⟩,Z982,Z2057,Z2829⟩,⟨⟨(R u71 Z365 71),Z3949,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u57 (R u27 Z1248 27) 57),(R u101 Z2304 101),(R Z3183 u61 61)⟩,⟨⟨Z599,Z4056,Z599,Z599⟩,Z1609,(R Z2458 u64 64),Z3408⟩,⟨⟨Z782,Z4129,Z782,Z782⟩,Z1868,Z2680,Z3654⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3881,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1058,Z2141,Z2866⟩,⟨⟨Z441,Z3968,Z441,Z441⟩,(R u92 (R u90 Z1433 90) 92),Z2343,Z3297⟩,⟨⟨Z664,Z4074,Z664,Z664⟩,(R u37 (R u1 Z1677 1) 37),(R u57 Z2499 57),Z3469⟩,⟨⟨Z810,Z4153,Z810,Z810⟩,(R u101 (R Z1904 u69 69) 101),Z2700,Z3712⟩⟩,⟨⟨⟨Z247,Z3909,Z247,Z247⟩,(R u7 Z1145 7),(R (R u43 Z2194 43) u59 59),Z2911⟩,⟨⟨(R u90 Z480 90),Z3987,(R u90 Z480 90),(R u90 Z480 90)⟩,Z1510,Z2368,Z3315⟩,⟨⟨(R u7 Z710 7),Z4094,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1750,(R (R Z2588 u113 113) u122 122),Z3525⟩,⟨Z880,(R u101 Z1939 101),Z2764,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3821,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u27 Z932 27),Z2029,Z2799⟩,⟨⟨Z334,Z3935,Z334,Z334⟩,(R Z1206 u22 22),Z2266,(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨Z564,(R Z4011 u22 22),Z564,Z564⟩,Z1577,(R u43 Z2395 43),Z3373⟩,⟨⟨Z765,Z4115,Z765,Z765⟩,Z1842,Z2654,Z3617⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z994 u28 28),(R u57 (R u43 Z2067 43) 57),Z2834⟩,⟨⟨(R u71 Z369 71),Z3954,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u57 Z1254 57),(R u101 Z2317 101),(R (R Z3210 u94 94) u122 122)⟩,⟨⟨(R Z621 u5 5),Z4061,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1628 u28 28) u64 64),Z2470,Z3434⟩,⟨⟨Z791,Z4134,Z791,Z791⟩,(R u37 Z1875 37),Z2685,Z3661⟩⟩,⟨⟨⟨Z155,Z3885,Z155,Z155⟩,Z1114,Z2156,(R Z2880 u64 64)⟩,⟨⟨Z455,Z3973,Z455,Z455⟩,(R u92 Z1438 92),Z2348,Z3301⟩,⟨⟨Z677,Z4078,Z677,Z677⟩,Z1712,Z2547,Z3495⟩,⟨⟨(R u1 Z819 1),Z4157,(R u1 Z819 1),(R u1 Z819 1)⟩,(R u37 Z1908 37),(R u37 Z2712 37),Z3718⟩⟩,⟨⟨⟨Z290,Z3915,Z290,Z290⟩,(R u71 Z1161 71),(R u43 Z2224 43),(R u57 Z2926 57)⟩,⟨⟨(R u90 Z485 90),Z3992,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1553,Z2372,Z3321⟩,⟨⟨(R u7 Z719 7),(R Z4098 u60 60),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1755,(R Z2593 u122 122),Z3574⟩,⟨(R u90 Z892 90),Z1958,(R Z2776 u22 22),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3826,(R u65 Z33 65),(R u65 Z33 65)⟩,Z956,Z2034,Z2808⟩,⟨⟨(R u7 Z341 7),Z3939,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1217,(R Z2271 u107 107),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R Z571 u28 28),(R Z4015 u22 22),(R Z571 u28 28),(R Z571 u28 28)⟩,Z1588,Z2411,Z3385⟩,⟨⟨Z771,Z4121,Z771,Z771⟩,Z1849,Z2663,Z3632⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3873,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1023,(R u57 (R u43 Z2080 43) 57),Z2843⟩,⟨⟨(R u1 Z389 1),Z3958,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u27 Z1353 27),Z2332,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z628,Z4065,Z628,Z628⟩,(R (R Z1632 u28 28) u64 64),Z2483,Z3443⟩,⟨⟨Z798,Z4138,Z798,Z798⟩,(R u101 Z1890 101),Z2689,Z3668⟩⟩,⟨⟨⟨Z159,Z3897,Z159,Z159⟩,(R Z1124 u94 94),(R (R Z2166 u105 105) u122 122),(R Z2884 u64 64)⟩,⟨⟨(R u90 Z469 90),(R Z3977 u60 60),(R u90 Z469 90),(R u90 Z469 90)⟩,(R Z1469 u61 61),Z2356,Z3305⟩,⟨⟨Z696,Z4084,Z696,Z696⟩,Z1727,Z2560,Z3509⟩,⟨⟨(R u1 Z830 1),Z4161,(R u1 Z830 1),(R u1 Z830 1)⟩,(R u37 Z1915 37),(R u101 Z2729 101),Z3724⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3921,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1171 71),(R u43 Z2230 43),(R u57 Z2951 57)⟩,⟨⟨(R u27 Z499 27),(R Z3996 u60 60),(R u27 Z499 27),(R u27 Z499 27)⟩,(R u27 Z1558 27),Z2376,Z3325⟩,⟨⟨(R u7 Z725 7),Z4102,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1762,(R Z2618 u59 59),Z3579⟩,⟨(R u90 Z901 90),(R u37 (R u7 Z1974 7) 37),Z2784,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3830,(R u1 Z38 1),(R u1 Z38 1)⟩,Z971,Z2051,Z2815⟩,⟨⟨Z360,Z3945,Z360,Z360⟩,Z1223,(R u37 Z2278 37),(R (R Z3179 u61 61) u64 64)⟩,⟨⟨(R u92 Z588 92),Z4052,(R u92 Z588 92),(R u92 Z588 92)⟩,(R Z1602 u91 91),Z2437,Z3392⟩,⟨⟨Z776,Z4125,Z776,Z776⟩,Z1861,Z2676,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3877,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1050,Z2135,Z2859⟩,⟨⟨(R u65 Z415 65),Z3964,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2339,Z3291⟩,⟨⟨(R Z651 u69 69),Z4069,(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1656 u94 94),Z2487,Z3451⟩,⟨⟨Z805,Z4149,Z805,Z805⟩,(R u101 Z1896 101),Z2693,Z3696⟩⟩,⟨⟨⟨Z164,(R Z3901 u22 22),Z164,Z164⟩,(R u7 Z1132 7),(R u43 Z2177 43),Z2907⟩,⟨⟨(R u90 Z476 90),Z3983,(R u90 Z476 90),(R u90 Z476 90)⟩,(R Z1473 u61 61),Z2362,Z3309⟩,⟨⟨(R Z703 u94 94),Z4090,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1732,Z2565,Z3515⟩,⟨⟨(R u65 Z849 65),(R Z4165 u60 60),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u101 Z1935 101),Z2753,Z3754⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3927,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1187,Z2238,(R u92 Z3096 92)⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R Z4002 u22 22),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,Z1563,Z2382,Z3335⟩,⟨⟨(R u71 Z739 71),Z4107,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1788,(R Z2643 u113 113),Z3596⟩,⟨(R u90 Z907 90),(R u101 (R u71 Z2000 71) 101),Z2791,Z3786⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478430 ok2478430)
