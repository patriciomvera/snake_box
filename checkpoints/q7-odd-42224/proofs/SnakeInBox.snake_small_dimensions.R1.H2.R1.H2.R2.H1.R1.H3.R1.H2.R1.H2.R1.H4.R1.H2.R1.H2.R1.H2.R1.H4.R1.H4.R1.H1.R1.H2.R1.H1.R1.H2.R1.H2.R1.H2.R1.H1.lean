import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s1982893 : Store4 := (node (node (node (node (node (lf 155653) (lf 3691405347) (lf 15369789603) (lf 3244331)) (node (lf 46732801155093) (lf 860289795624386718) (lf 16040943787) (lf 3424615)) (node (lf 8117288054694580748428) (lf 14698569875) (lf 974899) (lf 8117288054694580748428)) (node (lf 56628540203047) (lf 68725718605909) (lf 2089087) (lf 56628540203047))) (node (node (lf 11074183301) (lf 12148056213) (lf 1062977070778040516) (lf 3506487)) (node (lf 7822230218758660702340) (lf 21878325319) (lf 139104396091627) (lf 3252619)) (node (lf 53328528793625) (lf 990910679573217428) (lf 1728691) (lf 53328528793625)) (node (lf 10920940888539839889416) (lf 123709890928845) (lf 70927023841393) (lf 10920940888539839889416))) (node (node (lf 9887797121270329483268) (lf 1482905) (lf 9076870068535266394278) (lf 3293515)) (node (lf 10330573015638421454868) (lf 15705260236) (lf 69826572574823) (lf 3506559)) (node (lf 15235080355) (lf 1777753) (lf 16577781975) (lf 15235080355)) (node (lf 11611234469) (lf 140202833862871) (lf 3178761) (lf 11611234469))) (node (node (lf 1812127763) (lf 16979959965) (lf 15638257833) (lf 3277149)) (node (lf 120407194837147) (lf 1513271052884082704) (lf 62129856946225) (lf 125356808634426)) (node (lf 125905692565667) (lf 1843417) (lf 17114833147) (lf 125905692565667)) (node (lf 26941189365801) (lf 106390194929471084095537184) (lf 3195163) (lf 26941189365801)))) (node (node (node (lf 1335429) (lf 12282388627) (lf 1053968771944571042) (lf 3178801)) (node (lf 117108257235091) (lf 1459212463857246212) (lf 68727060930667) (lf 3457387)) (node (lf 4228112407) (lf 51132995510293) (lf 811091) (lf 4228112407)) (node (lf 127005875298467) (lf 53332555767837) (lf 69826438225983) (lf 127005875298467))) (node (node (lf 22541666164741) (lf 11437512784544503578646) (lf 1062977070777794724) (lf 3350935)) (node (lf 47830433718291) (lf 14564335813) (lf 139104396091621) (lf 3375485)) (node (lf 10625473221738958618640) (lf 48934106488855) (lf 8523800663) (lf 10625473221738958618640)) (node (lf 11879653513) (lf 121510330736797) (lf 3162371) (lf 11879653513))) (node (node (lf 1433759) (lf 11585104751532957909018) (lf 9076870067985174806694) (lf 3342673)) (node (lf 10268893321) (lf 6241755205) (lf 140203907735787) (lf 1277980)) (node (lf 29139809902627) (lf 53332287332377) (lf 1908953) (lf 29139809902627)) (node (lf 7449485359) (lf 1008928926708973726) (lf 3326221) (lf 7449485359))) (node (node (lf 14161191059) (lf 1564735) (lf 15638241449) (lf 3440993)) (node (lf 102815008776339) (lf 16175079633) (lf 111225898279995991999184976) (lf 1835104)) (node (lf 125905692565637) (lf 14967087323) (lf 17114816747) (lf 125905692565637)) (node (lf 11215841098488869093392) (lf 1013431976714764496) (lf 3375389) (lf 11215841098488869093392)))) (node (node (node (lf 2483101701) (lf 1387137825643986964) (lf 59930162274341) (lf 3424565)) (node (lf 117108257235077) (lf 15369674949) (lf 62129722662989) (lf 3408241)) (node (lf 14966595743) (lf 12544200348022960848916) (lf 2056439) (lf 14966595743)) (node (lf 1035927981531660455) (lf 68725718556701) (lf 115457138711704186097745982) (lf 1035927981531660455))) (node (node (lf 10268778629) (lf 12819292311) (lf 108203214782563847118798918) (lf 3342661)) (node (lf 10256777044239291965458) (lf 972891882010476680) (lf 139104396091565) (lf 3473789)) (node (lf 2885984291) (lf 103367511432038939215151126) (lf 7986667575) (lf 2885984291)) (node (lf 58827831877675) (lf 9298167940976811278492) (lf 3252619) (lf 58827831877675))) (node (node (lf 2214731785) (lf 12550840477) (lf 62129454243881) (lf 3473749)) (node (lf 10805780617) (lf 14027432133) (lf 140203773452463) (lf 1376296)) (node (lf 55528357437477) (lf 15101272279) (lf 8389615723) (lf 55528357437477)) (node (lf 7449600047) (lf 70925010329693) (lf 3260687) (lf 7449600047))) (node (node (lf 1220629) (lf 69823216705583) (lf 16175145129) (lf 3375461)) (node (lf 1286173) (lf 5839167571) (lf 111225898279994892218925104) (lf 2064508)) (node (lf 8412526040113556504708) (lf 14967070875) (lf 16846119099) (lf 8412526040113556504708)) (node (lf 132503030833297) (lf 1859683) (lf 3522845) (lf 132503030833297)))) (node (node (node (lf 4630814725) (lf 1387137825643986964) (lf 13134568226422339960868) (lf 3359031)) (node (lf 117110136348821) (lf 125908377182341) (lf 68726792429645) (lf 3359091)) (node (lf 14966841503) (lf 121510599237829) (lf 2056419) (lf 14966841503)) (node (lf 57727649128487) (lf 139103322218715) (lf 1148555360443678910) (lf 57727649128487))) (node (node (lf 24740957921293) (lf 1499317) (lf 108203214782563847118569510) (lf 3162443)) (node (lf 963857191877664914) (lf 1044953874766004360) (lf 139104127393965) (lf 3383707)) (node (lf 11476967587) (lf 8191327264458147414166) (lf 2023607) (lf 11476967587)) (node (lf 1053937981860438178) (lf 69825498701911) (lf 3449251) (lf 1053937981860438178))) (node (node (lf 10805715081) (lf 16980074653) (lf 16175145191) (lf 3408215)) (node (lf 50031738724379) (lf 1712209) (lf 1144045712696983726) (lf 125355869110316)) (node (lf 55528894341157) (lf 15101272277) (lf 8523833435) (lf 55528894341157)) (node (lf 12819226791) (lf 70925010313249) (lf 3375385) (lf 12819226791))) (node (node (lf 46732801122323) (lf 11732412989545260630046) (lf 7181459499) (lf 3506533)) (node (lf 10805813403) (lf 14698586323) (lf 1085497268139327664) (lf 138553498501216)) (node (lf 56627600613411) (lf 1810525) (lf 1711438235534573660) (lf 56627600613411)) (node (lf 3959857203) (lf 7181492323) (lf 3375401) (lf 3959857203))))) (node (node (node (node (lf 286739) (lf 3959840803) (lf 15772475619) (lf 3309867)) (node (lf 29139004465157) (lf 1613893) (lf 9224444023324234498218) (lf 3457383)) (node (lf 4228128799) (lf 981902380739747986) (lf 1007715) (lf 4228128799)) (node (lf 10847144907794660253730) (lf 68725718605853) (lf 69827243663455) (lf 10847144907794660253730))) (node (node (lf 13221666949) (lf 1499191) (lf 1062977070778040484) (lf 3522871)) (node (lf 7822230220957885309060) (lf 15503909063) (lf 139104127639781) (lf 3449251)) (node (lf 53328528777241) (lf 972894631594852500) (lf 1126035161941164210) (lf 53328528777241)) (node (lf 10920940892388331929608) (lf 139103322218709) (lf 70927023841377) (lf 10920940892388331929608))) (node (node (lf 148437157003280) (lf 1384601) (lf 8781695141208057757862) (lf 3342667)) (node (lf 10330573011789929414664) (lf 5436448837) (lf 62129856897071) (lf 3539327)) (node (lf 15235113123) (lf 53332287348821) (lf 16577781943) (lf 15235113123)) (node (lf 11879686309) (lf 140202833862815) (lf 3227913) (lf 11879686309))) (node (node (lf 10134659219) (lf 102266662387868) (lf 16175145189) (lf 3318163)) (node (lf 102814874558611) (lf 15101206733) (lf 70926084202545) (lf 126456320278586)) (node (lf 125905692598437) (lf 1777817) (lf 16980599019) (lf 125905692598437)) (node (lf 62125695688745) (lf 106390194929471084095471648) (lf 3244315) (lf 62125695688745)))) (node (node (node (lf 1335443) (lf 12550824099) (lf 1876069) (lf 3309873)) (node (lf 117108525670547) (lf 1459221259950268420) (lf 68726792478821) (lf 3211631)) (node (lf 6375596055) (lf 12544200349672429731908) (lf 811059) (lf 6375596055)) (node (lf 127005875364007) (lf 68725987057741) (lf 115457138711704186634747998) (lf 127005875364007))) (node (node (lf 22541666230281) (lf 11437512780695877238806) (lf 1892455) (lf 3547567)) (node (lf 30238650343447) (lf 15638077637) (lf 132507057823949) (lf 3391869)) (node (lf 123705863954585) (lf 47834326425623) (lf 8523800631) (lf 123705863954585)) (node (lf 8560081976655523119240) (lf 139103053717661) (lf 3187075) (lf 8560081976655523119240))) (node (node (lf 11678236816) (lf 11585104749883086422042) (lf 1908841) (lf 3375445)) (node (lf 10805780629) (lf 7315497029) (lf 140203907735783) (lf 125354795368476)) (node (lf 55528088969251) (lf 123709622509781) (lf 16510681304) (lf 55528088969251)) (node (lf 3154468903) (lf 1144037465621479582) (lf 3162383) (lf 3154468903))) (node (node (lf 10403111059) (lf 34638576148527) (lf 15638241449) (lf 3490145)) (node (lf 120407194820755) (lf 16174948497) (lf 111225898279995991999184944) (lf 1867876)) (node (lf 6641602578041397330052) (lf 14832853203) (lf 17114816731) (lf 6641602578041397330052)) (node (lf 11216124826914795126800) (lf 1013431976714764448) (lf 3391773) (lf 11216124826914795126800)))) (node (node (node (lf 4630585349) (lf 169328347856932) (lf 13134568226422340206660) (lf 3473717)) (node (lf 117110136316053) (lf 14295801989) (lf 62129722662957) (lf 3441009)) (node (lf 10671579287) (lf 12544200349672429617172) (lf 2023651) (lf 10671579287)) (node (lf 1384489) (lf 68725718491165) (lf 115457138711701987074490430) (lf 1384489))) (node (node (lf 11342520453) (lf 12282290327) (lf 108203214782563847118798886) (lf 3211591)) (node (lf 87421443301523) (lf 1044949476048404616) (lf 139104127590605) (lf 3506557)) (node (lf 2886000675) (lf 103367511405016791359471638) (lf 2089207) (lf 2886000675)) (node (lf 10994736874783114616866) (lf 1826911) (lf 3285391) (lf 10994736874783114616866))) (node (node (lf 3288473609) (lf 16980074677) (lf 62129454227497) (lf 3490133)) (node (lf 7969714099905612644488) (lf 15906480325) (lf 1080995317913796782) (lf 125355600674856)) (node (lf 29139809902597) (lf 1777879) (lf 8389615707) (lf 29139809902597)) (node (lf 16040468655) (lf 53332690051105) (lf 3293455) (lf 16040468655))) (node (node (lf 29138736029715) (lf 69823216705567) (lf 1908905) (lf 3391845)) (node (lf 85837127537679366701088780) (lf 6107603027) (lf 1085498367919587536) (lf 2080894)) (node (lf 8412526040113757855876) (lf 14698569883) (lf 2072701) (lf 8412526040113757855876)) (node (lf 797232803100295312) (lf 6913040483) (lf 3178785) (lf 797232803100295312)))) (node (node (node (lf 10000343173) (lf 169328347742228) (lf 130307766132933) (lf 3408183)) (node (lf 117110136283269) (lf 1026937276964839556) (lf 68726792429613) (lf 3391859)) (node (lf 8191210140627843104918) (lf 121510599237781) (lf 2056403) (lf 8191210140627843104918)) (node (lf 57727649128457) (lf 139103053766869) (lf 1148555360443547838) (lf 57727649128457))) (node (node (lf 42334217707533) (lf 1499305) (lf 108203214782563297027211302) (lf 3195211)) (node (lf 1253401) (lf 181426532859980) (lf 1957999) (lf 3408255)) (node (lf 12013838499) (lf 9076798002144061571222) (lf 17114783975) (lf 12013838499)) (node (lf 1417261) (lf 53332690001951) (lf 3482023) (lf 1417261))) (node (node (lf 11879456905) (lf 12148121757) (lf 16175145191) (lf 3424599)) (node (lf 10404368998033204142098) (lf 62128917192781) (lf 1974385) (lf 1474612)) (node (lf 55528894275589) (lf 1777877) (lf 8523833403) (lf 55528894275589)) (node (lf 16040452263) (lf 70925010280529) (lf 3408153) (lf 16040452263))) (node (node (lf 29139004497941) (lf 140200551866551) (lf 109412288176133265261609002) (lf 3539301)) (node (lf 10537361557) (lf 14295916691) (lf 1007735) (lf 10537361557)) (node (lf 30239724216359) (lf 53332555817045) (lf 1711436586065690716) (lf 30239724216359)) (node (lf 3557187619) (lf 6913024035) (lf 3408169) (lf 3557187619))))) (node (node (node (node (lf 141839281831940) (lf 12550856883) (lf 15504007331) (lf 3440941)) (node (lf 46732801187861) (lf 55531042086981) (lf 1941613) (lf 3506535)) (node (lf 2080595991) (lf 1744981) (lf 1007699) (lf 2080595991)) (node (lf 127004935774371) (lf 53332555767885) (lf 69827243663423) (lf 127004935774371))) (node (node (lf 13221798021) (lf 11437260579116744491030) (lf 1044961022799544484) (lf 3359035)) (node (lf 1237015) (lf 15436792007) (lf 130307900350637) (lf 3187075)) (node (lf 53328528777233) (lf 990910679573102740) (lf 2023543) (lf 53328528777233)) (node (lf 10920940892388331913224) (lf 123709890928797) (lf 70927023743073) (lf 10920940892388331913224))) (node (node (lf 1302673) (lf 100067639099544) (lf 9076843046387410583718) (lf 3178833)) (node (lf 10330573015638421454856) (lf 6241787981) (lf 69826572574767) (lf 1245208)) (node (lf 8338730055520019054755) (lf 48934106603545) (lf 2023657) (lf 8338730055520019054755)) (node (lf 15906218149) (lf 140202699612375) (lf 3178765) (lf 15906218149))) (node (node (lf 10403094675) (lf 138550948823196) (lf 16175145189) (lf 3375457)) (node (lf 120407060603027) (lf 16174948557) (lf 70926084186161) (lf 1736788)) (node (lf 125905424130181) (lf 1794139) (lf 16980599003) (lf 125905424130181)) (node (lf 62125695672361) (lf 106390194929471083827036192) (lf 3277083) (lf 62125695672361)))) (node (node (node (lf 10872832132) (lf 12550824083) (lf 57731139264581) (lf 3375413)) (node (lf 86321931657349) (lf 15369609413) (lf 68726792478765) (lf 3285391)) (node (lf 6375858207) (lf 12544200349672429731860) (lf 679987) (lf 6375858207)) (node (lf 819750800968704162) (lf 68725987057693) (lf 115457138711704186634747966) (lf 819750800968704162))) (node (node (lf 1188963496839159812) (lf 11437512784544503480342) (lf 57731273482311) (lf 3178821)) (node (lf 47832447000599) (lf 14027366537) (lf 132507057823917) (lf 3416479)) (node (lf 725166411895472272) (lf 52232641372183) (lf 7986798679) (lf 725166411895472272)) (node (lf 32438747504683) (lf 139103053652125) (lf 3195139) (lf 32438747504683))) (node (node (lf 1187857) (lf 9224227823600260169882) (lf 62129454243941) (lf 3391829)) (node (lf 10268876937) (lf 5167947789) (lf 140203907735727) (lf 138548935098396)) (node (lf 29140078370853) (lf 14564384981) (lf 2056315) (lf 29140078370853)) (node (lf 7449468971) (lf 1843297) (lf 3211535) (lf 7449468971))) (node (node (lf 14161240211) (lf 34638576148511) (lf 1974505) (lf 3514795)) (node (lf 981871590655615122) (lf 1080987069898653840) (lf 111225344864161882050265136) (lf 1884262)) (node (lf 8412526040113757855906) (lf 14967070931) (lf 17114816699) (lf 8412526040113757855906)) (node (lf 132503030849709) (lf 1013431976446263456) (lf 3440925) (lf 132503030849709)))) (node (node (node (lf 4630618117) (lf 169328347856916) (lf 13134568226422340206628) (lf 3506485)) (node (lf 99516339626117) (lf 15369543813) (lf 68727060930637) (lf 3457393)) (node (lf 14966579355) (lf 121510330785989) (lf 2023635) (lf 14966579355)) (node (lf 22542605918217) (lf 105181121531399715726917660) (lf 115457101795695841518534718) (lf 22542605918217))) (node (node (lf 11342585993) (lf 9076653868811560468630) (lf 108202919607636519910162470) (lf 3227975)) (node (lf 118207768879251) (lf 1044953874094915720) (lf 139104127590573) (lf 3539325)) (node (lf 87650737709102135901454371) (lf 122610110881991) (lf 2023655) (lf 87650737709102135901454371)) (node (lf 102815948431523) (lf 53332690034775) (lf 3326211) (lf 102815948431523))) (node (node (lf 5436088337) (lf 12550774941) (lf 15638257893) (lf 3539285)) (node (lf 32437673631771) (lf 13758931085) (lf 1144046262788374702) (lf 102266124582956)) (node (lf 55528894308389) (lf 14564384921) (lf 8389615675) (lf 55528894308389)) (node (lf 12819226795) (lf 53332690018385) (lf 3326223) (lf 12819226795))) (node (node (lf 46730922074131) (lf 69823216672815) (lf 1925227) (lf 3424613)) (node (lf 10478164982626875818004) (lf 5704933395) (lf 1085498367919587504) (lf 126458199326806)) (node (lf 1368103) (lf 16846119067) (lf 14020102025499227553884) (lf 1368103)) (node (lf 1466419) (lf 7181475939) (lf 3457315) (lf 1466419)))) (node (node (node (lf 11074084997) (lf 1482917) (lf 130307766132901) (lf 3424567)) (node (lf 6641530511650192507012) (lf 1630279) (lf 68726792233005) (lf 3473779)) (node (lf 1318945) (lf 121510330671253) (lf 1859795) (lf 1318945)) (node (lf 10920688686960707141640) (lf 121510733455517) (lf 1148555359906676926) (lf 10920688686960707141640))) (node (node (lf 24740957888517) (lf 1499289) (lf 131407143526567) (lf 3244363)) (node (lf 18143619768341) (lf 1925325) (lf 62129856929895) (lf 3441023)) (node (lf 15235063971) (lf 9076770979996205891734) (lf 17114783959) (lf 15235063971)) (node (lf 11068532859376786292772) (lf 69825498701855) (lf 3514795) (lf 11068532859376786292772))) (node (node (lf 14026940553) (lf 16980025517) (lf 1908967) (lf 3490135)) (node (lf 10404369013426501148690) (lf 62128917192721) (lf 70926084202605) (lf 1490998)) (node (lf 95119098552483) (lf 14564368537) (lf 8255266875) (lf 95119098552483)) (node (lf 16040583343) (lf 106390194929471084095537232) (lf 3490073) (lf 16040583343))) (node (node (lf 46731190542357) (lf 140200551833775) (lf 16040960235) (lf 3359079)) (node (lf 10805813397) (lf 14698602707) (lf 974947) (lf 10805813397)) (node (lf 56628003282983) (lf 68725987057755) (lf 1711438235534458972) (lf 56628003282983)) (node (lf 3557187603) (lf 15504023779) (lf 3457321) (lf 3557187603))))) (node (node (node (node (lf 1204357) (lf 12282388643) (lf 15772442787) (lf 3457325)) (node (lf 46732801122309) (lf 55531042021381) (lf 62129722712165) (lf 3539303)) (node (lf 6375596059) (lf 46734814781461) (lf 1007667) (lf 6375596059)) (node (lf 127005338443943) (lf 68725987057749) (lf 69827243532351) (lf 127005338443943))) (node (node (lf 1122313) (lf 11437512784544503578662) (lf 1062975421309026468) (lf 3277119)) (node (lf 30238247673875) (lf 14564335815) (lf 139104127639725) (lf 3219847)) (node (lf 53328528744465) (lf 1761367) (lf 8523800679) (lf 53328528744465)) (node (lf 15637749925) (lf 139103053717709) (lf 70926889525345) (lf 15637749925))) (node (node (lf 1433745) (lf 11585104751532957909034) (lf 9076870068535266164902) (lf 3211601)) (node (lf 10330573015638421438472) (lf 5436448781) (lf 13503521126143666995246) (lf 92369446043676)) (node (lf 1351717) (lf 53332287348761) (lf 2023641) (lf 1351717)) (node (lf 4228259887) (lf 140202699612319) (lf 3244301) (lf 4228259887))) (node (node (lf 12013707411) (lf 138550546104476) (lf 1908965) (lf 3408225)) (node (lf 120409073885339) (lf 123709085556881) (lf 62129722499121) (lf 1753174)) (node (lf 125906229502117) (lf 6376087635) (lf 16980598971) (lf 125906229502117)) (node (lf 62125695639569) (lf 106390194929469984315408416) (lf 3326235) (lf 62125695639569)))) (node (node (node (lf 1409359877) (lf 1482805) (lf 59930162520133) (lf 3391797)) (node (lf 117108525703317) (lf 13758931077) (lf 68727060930661) (lf 3375473)) (node (lf 10805829783) (lf 12544182333624451366932) (lf 13651140118577370775602) (lf 10805829783)) (node (lf 1035923583082487970) (lf 68725718556749) (lf 115457138711704186634616894) (lf 1035923583082487970))) (node (node (lf 1188972292932182020) (lf 12819292327) (lf 61029808365639) (lf 3227973)) (node (lf 47832447049751) (lf 1044953874766020804) (lf 139104396091597) (lf 3441021)) (node (lf 1335331) (lf 103367511432038939215151174) (lf 7986798647) (lf 1335331)) (node (lf 32438613270563) (lf 8265136760400524181660) (lf 3227907) (lf 32438613270563))) (node (node (lf 5435957261) (lf 12550840493) (lf 57731273498665) (lf 3424597)) (node (lf 14563877013) (lf 7315628109) (lf 140203773485287) (lf 94569274638376)) (node (lf 24741763391493) (lf 14564384981) (lf 8523849851) (lf 24741763391493)) (node (lf 4228243495) (lf 53332690051153) (lf 3244303) (lf 4228243495))) (node (node (lf 7748434236364146507923) (lf 69823216705591) (lf 16175145129) (lf 3539297)) (node (lf 981886983952621714) (lf 1728595) (lf 111225898279995991730552880) (lf 1966192)) (node (lf 8412526037914533249156) (lf 16846151899) (lf 16846250171) (lf 8412526037914533249156)) (node (lf 132503030833321) (lf 1013430876934635680) (lf 3490077) (lf 132503030833321)))) (node (node (node (lf 2483200005) (lf 1387137825643986964) (lf 13134550210374361710628) (lf 3522869)) (node (lf 117108525670533) (lf 125908377247941) (lf 68727060930605) (lf 3482023)) (node (lf 14966579351) (lf 121510330785941) (lf 2023603) (lf 14966579351)) (node (lf 26940786663433) (lf 123709890978005) (lf 1148555360443678942) (lf 26940786663433))) (node (node (lf 756688309946753156) (lf 12282405033) (lf 108203214755541699262988326) (lf 3342663)) (node (lf 100615985488019) (lf 1044953874766020744) (lf 130307497500845) (lf 3359103)) (node (lf 11208532131) (lf 9076798002144061571270) (lf 2023639) (lf 11208532131)) (node (lf 129205167038635) (lf 69825498701915) (lf 3350935) (lf 129205167038635))) (node (node (lf 5436219409) (lf 16980074669) (lf 15638257893) (lf 3359063)) (node (lf 32437539397651) (lf 15906611405) (lf 1144046262788341934) (lf 1409068)) (node (lf 55528088969221) (lf 15101272277) (lf 8523833451) (lf 55528088969221)) (node (lf 16040452267) (lf 70925010329681) (lf 3227927) (lf 16040452267))) (node (node (lf 29139004465171) (lf 69823216672799) (lf 7449960491) (lf 3457381)) (node (lf 10478164982626875768844) (lf 14430150867) (lf 1085498367650955440) (lf 138552827412566)) (node (lf 30239321546787) (lf 9224371956933029675162) (lf 1711438235534573676) (lf 30239321546787)) (node (lf 3691421747) (lf 6778806307) (lf 3227943) (lf 3691421747)))) (node (node (node (lf 13221568645) (lf 1482901) (lf 130307497435301) (lf 3473719)) (node (lf 7822230220957885309074) (lf 21878194247) (lf 132507057873125) (lf 3539315)) (node (lf 18144022470681) (lf 990910679573217476) (lf 1859763) (lf 18144022470681)) (node (lf 10920940892388331929636) (lf 139103053766813) (lf 1148553160883421374) (lf 10920940892388331929636))) (node (node (lf 9887797112474236461060) (lf 1482921) (lf 9076870068535266394310) (lf 3260747)) (node (lf 10330320810210796666888) (lf 1925339) (lf 69826572574827) (lf 3473791)) (node (lf 11476983971) (lf 9076798002144061472918) (lf 17114783927) (lf 11476983971)) (node (lf 11068532859376786243596) (lf 140202833862875) (lf 3547567) (lf 11068532859376786243596))) (node (node (lf 1204243) (lf 16980025501) (lf 15638257833) (lf 3539287)) (node (lf 102815008792731) (lf 1513262256791060496) (lf 62129856946257) (lf 1523770)) (node (lf 125905424130211) (lf 14564368537) (lf 8255135803) (lf 125905424130211)) (node (lf 1450033) (lf 106389051217826615441096736) (lf 3522841) (lf 1450033))) (node (node (lf 46730922074117) (lf 140200551833759) (lf 15906726115) (lf 3408231)) (node (lf 14832345237) (lf 14430134419) (lf 974931) (lf 14832345237)) (node (lf 56628540153895) (lf 53332555816989) (lf 139105000063196) (lf 56628540153895)) (node (lf 3959873587) (lf 15772459235) (lf 3522857) (lf 3959873587))))))
set_option maxRecDepth 524288 in
private def p1982893 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x179a2e4c6290b910aee33182ba8087198c02145f78d4217da2ebc6a10bad18ae35086348bdf1a9c2f745ad8d4e16b22e5c6a50b9517fe31585fe8b9f1ab42e7465d8cda197223dc69708f504d634b81348c831a5c34a45f58d2e1a0a287c69d0a1d174e34f850e8b9f1a6c287447b8d1211ea15dc641057504d62fa81348087174c02145cb8b96010a2dac5cf008500162da80048f730d243dc4719889e1c6235cc3450d711ef61d087bc8f3f16943cf41818a5e06023cbc3530f2d1e2e0ff878a8373075c0dc48258982208e1f9843290431f442bc481f8a820a8c21f46b985e202b4198433f87220cfa2e8c1fd03f6054c2d842798b1a13ac0f1858b09d604340f385d104f116b62d680048c4b1ae4312481d8d5e15ea40dc50b0829170635c85c083db07c40f6804a8d17036c125463b810e16be06d80050b5e178a263c2bb098e18ec353868a8eb30cec28e84408d471d6410a45f3895a10a2094c0430252172c35285f2867f021435143398672145419f48198a9e15e240bc175044d20562a082a3067d204e2d5862c8ba317440214639899618e43ab46d982aa1b62408c1f70f4d203e2a781f70d4520362a7858e88b7116c26584f69017009c15b480985460cda403c2170bfb17f40cf43078a120c1c20b4805816a0cea401c2f106191ffe14e87fe8c23153c308480189ee13e416b847d05811ffe14182ae8da705640a686d28ffb07dc393459f84fa09fc025459d8b3e14442ce47fb85e20cca3fcc02703411fde23284208d470854308c6110d4615e23fac0a507660cea3a1c3b30c221d0c2c547f387fa0ffc26c41b9890206e23f8c1f9043116a635285a9000918be350862e8b871a842e147578a76132c21f465b815a048c19883e10eae196a3f7c34f06751fb633e85f88fd708543f4c72f06191f9e1c685788c87190c15d47e5842a183c05f47e382aa114c0d247b787e6113c32b87b708291f86063860f04291f7e0fb822a8fbb145418f47db8fa61e342bc47d98a0e142c2bd87d78cee10523eac3f907f61c123e9c38706191f46282830c8f9f02ac05387148f9b05543e5c1f7042d1f2610b87598a1a0c322fec7590bf91f1e1a9833a8f8b15dc3a484f08f8702b429882288c1311a421241e983d21824021476182460f9a33bc7610ced177e24785768b7f16fc2ef45cd8b9a010a108c1f902aa084430780c68f830fcc21847bf8e1e08623dec51b07de0b4418f47bb88ba152a2ddc5bb0bf91ee6091807d07120f9c18684e70a12105231ec63d05751cc62b086f28c9b1cc432647b78ce617ea1e9c3d301811ed620b8509061d1ece233854a8f630204187463f851a10820a7c14f034916ce15d85b30c7d1ebe0bd826b044d177633685dc8f5b0a5421245b98c22184c2dc85bb0d5e19dc2bd850308291eae0fc87268f530ff42a082a308ae11123cbc53508ba1e5a3d3c52f02fe089a346c4150a0615da32bc44f02fe067a076c523049a0be408980ec8c4f020410d41738d72195a0b6c16d001205ca2e8c5d10d1a189a3d2c3fd0522115c21247a387fe10823d0c091064518e628c85988b5716ac31c82ba8f3f13041dc85908f3b0fcc20a479b8a9e15da3ccc1f904321c7c2bb46a38d461aba3cbc2a3067a14742224371822a0dc41e5459385e20cc22c8c59309f616423cac55b048d1e4e28085070b1d1e4620b878f8e1e084a3c6c6af0c9f1a8c327478b8a5609bc11447898a0e15e23c3c291084117be31d82ba8b7b16f42f747858dba1e0e13d86f28f031bac25486ee8eff0f0429e859a8efb0ee42c740fb81f609323bdc46d0a951de617183ee8eef158c3bac56505811dce2d3838707cd1dc622086ec8edf1cbc187476d8a66152a2f5c6ad0bd504b61f483ef022204b23b5c5610afd1da62b6824c867b0a8c2a0833c827f04fc12647678aaa15e23b2c5350a6e0a923b1c51308451d8634b86b08ebf0a44212475d842e1d6e38784168eb316ec30945f18b7e17c2303c6970c0d19ce356867285370adc15a82d105351d5e2dc86688eab0bc4187475385d213e22f0c6a70bc1181630886a30c0907be36b81ef0ddd1d4617482b68ceb1a8c33a474f8a6a11542a5474d80860aec2e686a70c751d2e231854a8cd719b433546ab87c21aac35686668e931c6c348474789d6162c35b868e8d031a8c34046238b7e188a35bc6b90d6d1d1634087438d461af23a0c5670a451cfe1dc83e08e7b1af430ec6a30c391cee35e87398d46196a39bc48505b213b230bc5bf0c2d1cd617b83368e67030c307c60f0e631ab42ed46998aaa143c2bc86990d721aa2397c6530c291cb61c885788b831a64287402f808600bc2e586a50b811cae29784330a1608aa2eac6370b6f010c2db85d48e530e341f04727829a084a392c15904251c8e23184ad08451c860aa82128e3f1c0c35746538b7a194a38ec1f904291c6e35686aa86030c0429147198a5e0fcc0a8817f082a10cc38bc6710cfb1ae433e46198d72186201ec0f701ea00f406b80d50e2b001402185ad0d4e1732389c0f701ea010406b85c70b6300142d7c5b10b5d1c4620a870f8c261c3634b86768e1707dc10a470987360e9c16047078d5a1932382c005057616bc350863c8e0716e430847018aaa15da37fc6ad0c1d18262e586a50c111bf629880ad068e0cca0c0c181098610ca37dc291063d) (q (ReplayFast.packedGroup 6 0x17d430f43bf872e0efc1f547b782a2079424987b690b30a4421288578a3a0c8a3a4c79b0e9213aa421c84309361c34358857690ab14a41dc858a90a315dc3a484e8909f123c0aa85770e3e084a421c49b107d20de29a8445087e1fde0ed818c8f8b14dc1a8854a861f0c3c32680c282cf059c2f947b985d20d841f747af892e07943e24755868a1d523b9c3451005047e1a482dd024e1dca06ac0d5023e03d23bcc26f03fe20e439e87c28eeb0d243e9477183fe09bc3d3873d031509ae136826b0b691cb62aa872c8dab07fc3d740ab83fe02ac36a4747899215a42cb468b8c7a0fdc2d8460b8a1a0bd434541eb8c1607aa0a5c3f702951b8e25e8430829f00a40a746e1880200320d2c02902ae069236ac26d045107ce0cc81f3092217ba16fc2c305bd1a26254857e8cc30b0425786ee8c5f07e4414462d84ee09d42e6414b829610521cac2c9072917161bd83e08b57097c364441183c6073c0e8819f082213aa101c6430b56001431682030d120a2a00cc02900320692206c2db070a0f72164c30d05920c3a1cac5b30cc20e5216ac54108ae20da166c5cb0b9a18b42d682f5061a0c3c164828a826b156c1de81348423156c13884c50b1907ce0cc8419050a17ba012c0250da10786248863c804b0094378419b8982149c2c54199890e0fd420a416b85e60dec186413584e6163a080c28d0fed00e622884c10e8d009637280390d8a210c16685c7004903be20b867b0cf2185c32982170a1a1ec2012c62f041e1b5c012814d0c4e184c38686070c2a194c2ee861701021b7436f86eb0a7207e42a5834106c20d4c37486e70bd60bc441e87b1061a0a1c142837b01de01140f08101082a0fd41fb863d0c8616c42db80a902420302080c1e10bd607e40a6819b0332103410880c3024202a42da85b1035e04d2077c485081e15fc2a687310a52174a022c1bf037a00fc0d885ab0b89009637784a90afe098c28c85630aca108c2108775004a0b54168816b09e613e400581d303e6028402280ef020118be42785c788da1bba166c6c50ef220ec36280810ef2171c36c821b0c261c342dd860d059a112c31786e10daa124c20a845d07e61b8a317c8510dd5171e3bc8467059b020436b814d059a189c309870d0c821b7c0fc81e5029a1b74375853908a6124c2758415100e12ec1f883f302ea1dc2166c2cd0afe14642b18421051a1dd2166c6d703ca053424286270c26181c0df86d7029a189c30a86530bba102c040820f0dba098c29c80f10a961da41a083610dce1ba417885eb0f62213400a82cd051618bc2e34779909e112c23382610dbe1bac36481f902aa20a430686150c26194c33585bb0e1a21443dc86e910aa12142bf85630aca0d843bc82c090ab112c20a83f310a7117437648518d6e05540fc844b0102201c3f180290056117437683f302fa05e420a84850afe153439885270316170413982f50e29213e13086dd0dbe1b2429c81f90a9620a430a865306c20d4c37486e705e220f236cc14d0db121363d88015059a00fa425c29d097610fa424c62b0d2a0a7c10b8431108f17d4309484587e6113c20a484380721b6c420c2390db920fe0a88414907b0d2403e8389061920ee0f286d69073156c3be423387fa1154211418b8ab620ca0c4c45507fa0d4c15187a9087e08cc0c58189067a135417f800d08fa0a54210483785460ff43d4843f03b613540c6847d026e108a39dc73b065d20d61bd83850c851df6294877c9067149c260858c807300e437848318b6a18ac150482d8a5e05fc227882c87a702b417883490c1a18540b985dd0ca60f4a417c17f105b0fcc21b43d38c520f4c186476986a61eca01cc0390dbd1b2e1db83bd0e9917ae0158127018d00e636285eb00711ae601481a08bd7083c1118244844f0bd41864039905a089c13786e50dae00e436d4227905a1b9436b86db0072089c37481ff0ab61b5c35c87c30bd51ae6295861d0d7a163c1d9836107d5089e36d86d70dca089c01cc6f30a66097c01c86ca844f1b5c36d86e503fe156c11386ef0d721e9c37686ad04be00e235cc52b0dae187435e858f077217ae37383530ed1089e2ad852b03fe089c30e86bd0b1e16341d983b90976130437386b90dda0d4c151845d0bd5089e3e187a70f16089c37386a78d4e1bb2416c25d0db520ae22e84409053020410a482788ba1be61a9854a8def14642cb46cd8a6a1eea2f5c43f007b147419b4039904e1b7c0ff83410d9a01f41b083530df21bdc1c481230a6202b406085d90bb600f430c85eb04d600e411548278dbe0d04364836106a61b9c05682f10a6201f437483890246196c06083b3077200f439886f304d214cc2cd47998f8618a413483b30b3506b613581ac8ed31b1c365403d83fe17642ed86190c4a17ac11381ad007303dc0bb803900791c6624987188d971ecc2a5845d08da1bbc0f286cb0dda1bac37ac1510f6d1b2e24986ea8d8f14dc37346b98a6a14dc37a46ad8a6a11642a546a7814a05d43cb46a58a56089a0d6c1ff02f606b411384fb048d1a860fb866d042a1a7e37f861a8d3b0ffc291469b840a09ec3b44697841a082c006469583f607f42d8468987ee1702074c20d05f602cc074806e8d071b1c0aa86ca8cdb07dc114466383ee089a221c4430a26111a31ac5550f3118a629886b8800b18a400245e78c52) (ReplayFast.packedGroup 6 0x23ea388c7110425243611d86dd0a5e1bb422f86f91211242e36e852f0dd9242636e85310dcd241e1cf82c0920b1bcc294c52b0dba14a4481c23b0da10dbe1b785228c2318441094901869e0bdc27e85010e2a0c7c03882830eb914a6293852911fb1eec37647a5828e1e9247dc34d0df523d60ba86130b760682294c8fb0a5214ac293858109fe140437686dd0dce1b9404088fd0dd6055410b86150c2623d4329870d0dd21dd441e88f70de223fe45386c891fb136c0c448fb8a52149c37686e706a61ab437748f789fa23da47cc453082923de2498453107d23d622e87c4858b0f8416283e4851313f4144487b877221ea42fc5570ab2217c3e048f3800a18da3f4c3870fd120961ad8858892b12542be417782ee08aa3c6c17f1049170e3c685748893053410d402d805a170c2da403d807a1122478c17f04491a960ff86a491df063c11a48ed82aa06823c7c1550f1e2112475c4730a9523a61ac8854903f117440f48e782120302472c8df0ddd08b61c386aa844b08b428082248d1b184c381870d0d5e1a32415c5351055238e0408387069215d435a86af0c2e193c3e448e18c1e030246fc5a10de523763fa858e8efb153c3be44b7894a12da46dc6dd11b307dc3e144b7896e0b02352c26f0d49235e1ad86fa844f0204186407580ea089a46ac559076e162c26f83dc919f0e1c46741d18b1e07442c540c5824e00ac06248d39182223a468c7070f91233e24d81591191233624f842291970c7421048c98aaa1fc438f857a900b0bfc40248c78a9e0e0c3cd857909320df43a648c582a605242d848c38f261e9a454c44f07e614bc0bf87cd108e10da42bc389010a0bc41a187ea90ab23042a5435d8f0e0a441ae885685a312ac168460b85e6182a32dc5310cb51aae2d086aa8edf1d943bd45cb870e168c2a785790d521adc42a834302e60bc429483b9065e1abc327830b0d6619ac3be81d10b2604241f083dd00aa16d431582a10586172c32284c105c1150e284876e8313150c0c4486f8b5622a242dc34710dd182e282860a8823114c208465b8692196a399c52f0e651f6e295885a8027021c00940398a4e00e23a4c5a10e911e761a187da8eaf11443ce453b8a761d5a012c193004918e629d863891130d24444405988da0162080c4ab02011da629b876881d3022407446e385e60bd400286370c860a7c37148c18a661bca45fc7c30ba7188c2e9417b804e05ea45ec051005d22ee233875e8a8b144c2a2875e81f7144428b80fa9173169c2be4867815a0d1c43348b78e3e15f245ac51511670a4419148b187720edc42f48af82b2124c40d44d989f2136427b48ad8ada09ec2cc48ab8b4e1ba2454c6db0d9208640ac88a784c21b5a44fc2bd113d1efe24981590f7e206a452c2cb0b81228e08c83c88227058c36b406b80d6044a450c343070e0ee42a786af0cd21af42ba83dd09be215232dc2f10cb5227e15f83ae913b12ec2214789840e1e22446c48f10370fcc22684148d57123c2a786aa8fcf149c41246ab8aea149c35547898412003226cc47d09b1196e1c4865a8d571304354867d07e611342194113822602e2345c67510360862245c3910ee5001e003800b02dd111e1c686aa8727153c3f341d98a821184151844683ab07540ec8144832b065411543838aa2122c2bb42cb87ea1a2a041c4c1086501de10d821300ee020c28381fb0f1216c42bb838307262232144c417082a0b2c144489b87461d6e190831f00e20a0c3ad821a8bef17dc2da48998426142c20b489782aa106244ac4cb0a76165c08c85988e671e9c0bf850b08651c5617b834f064105ee1a280ad03ee0204399882882ef05ec0bb8714832b065406148278a6a209a437c0ad03ee2224437822a912714cc22c87568dfb0bc437e405986c20ba415782b7003e00dc02c805b0f720fb41b488008eaf132c31c8757088e10140ec818c8b5b01d403f85ac9123145419143bb87760ed43a6488f86b61dea039c5cd0b6a16b434a807304291e7624781550f391fa604087e90d6a1abc30b864f0d451fa604087890af220a428287e8911b122c31e488b8b421e6a244c4890aa215da25fc4c5097e1d322e8c21b0ba208523edc2f1070e1f6a444c2f101021f4a355c6ab0af1221e3a284388f83113429384c10f812096226882490db11b443648858506104a43dc6210c3a197435e887a90ff155c43f488385e20cba0f0c48703c1220617b831e90ff15643a647a18806148a279c39b06410a4e14987a085a3118c21082d103a713e427981d309b121f623686f88fe713e427981d30fe521160aa884490f70cc4282877c90e707dc040887290f3124c275472183ee1c823ddc53506b61eea051c67b0c2e086a04fc09f000e028a37cc5370df121de0aa841690eb0d3c2a5487387a620a2438c08107a61f32437c6530c4103be04080ee90db0d842a5485b88a205fc260822b10b610ca435c5390a9521a629985610a45219e09180c090cb119c210486382c205a4006472f869207dc04087d30e5e085239ac537069e1cd20edc1d903b616623b7c4ff05e20bd421b85ad0c660a7a0adc15b042d004e00880130edd03be0aa80ef0a1614243b7c76f042d21860fb880690bf0a7c315863c81df055407745d5886610c40be85d490bb177433580c10fea0f822eac5d5053d0ae617482b890b7))) (q (ReplayFast.packedGroup 6 0xbd422c874f0dd60d5437f871b0f9a15d403c808709320b2c2e782ef10110d5630d86bb0cda198c2c680a502ea12ec3ac42f58de21bb4408861b0e362062176c5a3101a1b0c311866d10221a9c331429b8dca00f437883870a9e168c1b1823d05361b9c1dc834305e21df445086bb0d82193c39c871b0cd60c2c263857507ba0a0c14e848f05b21bac23382ae85371b4436e853704821b6c09283550dd904961768124807b1b9411e8363007a169437786ad0dda1dec29b86e710060d0c36886dd03ee204430d86ff0e0e14a436482610f4100f601e8802851f13043cf84510d861afc31185f50e6500f6372828f0da208f436e8363010a0bd41d983b90dce14dc14d82ed0dda1b4436e82d5007a1bac184c60d0f990bd614786e5010a08f436886dd06c60bd437786ad0dda1c44306870a85eb08f41b1830905ea1b9a184c6d1047a1b7409286ed09b60a3c372808505aa02d437581750f9a1a7c331428f8d92200c368823d0dba0d8c147861f0dce0bd437786ad0dda05fc1e442f58dba1b941a185d3015e1b4409286ed08ba0bd430686650ce21cec1f883fd0dd6055422987cd082e0c241ee82dd08ad1cee22e853505e20d0c39d81750cc6188430e865d0d7a131c42585908e77117429a882b088a12ec14e873b0b21187e1b185370b0608f41b1828f0da21b7426d81250dda02d40ba83c98792178e12c86de851f1b9436886dd07660ee4373853705360bb4376845d051d0a6e37786ad0a961bb4231829b0dd5174e43d866c85eb0d0c30c81730d6e0bd22c1c77b0ddd0a3e16a82a3051e205222bc2f1081a0f7416c84570d761b04383865d06161ffc26344578b22163c2ac84be85db0bb422b85070f4d14ae1f985d288af1304228883305da1d14399443f87ba0c2c26382d90ffd0f262ad86a50e7a163a180c20d06010bb630e86bd0c3e17d40bf84510b0620ca14dc15503ee05fc408844f07e6186c30f86ff0ce617d43e68583060e173a147c3370192147414d8009106d063614d82b7056a002414782ed03190bd633184c707921642092c8110982187435e8590816b14dc22e80b481e70e2404287f7061a178c2da82f5024a03741f3804f01e508a60bf8822844b055c3cb403d8d6e18641518815014a1504112822902ea141c3c9858d076612ec01e42d58546150422b83fd05aa10fc295480384821b6a3fbc0850f920c3417a88c48faf021438547a18e4e1b5a3cec8f3054110fe222843f026e1fda3cbc287082d1dfe23b86ca8e23186435b88c28db319f435b84330a06066a351c091001911c623886a28da7141c28187108d9f1bc442186d68d470bac15b45018a021c24190468386e60c0a1aec6ef0dd61e041ae46618e3a1b7a232c3f3089e21da1aec46506b9160e2818583086518e604288570a0e1e722c5c6ff0e0e1a8a295c4a908ca108a294c389010a200a263c3b9110507460e884c70b15149636186bb0c2e19cc44c44478a9e111a280c5630f4113f624284b5107613c222dc2eb08b513ee3eb8576884f05a421344f78ad60f142cb443588c6215220dc379071a1c54164c08f0d910056164890b05920054484852506ab11741aa854a882b15842cc44038de614ac36e40b586aa0a8c3cb8443088a02d40648403080a003415b82b509aa0a3c176c04705d90f260ba829d1139005600a86c48593005411e86c4808b011435a42a7872e200214cc1230d910a5e13d820504690a2614b82c0840f1a3410941cb8ada081429140df8dde128433040d58b36039c06f83c8802b243405d820f002a0912022c6170e4d005614486d1002a03542a48341120a13fc27e8501040e020441487eb0c2a184c1bc85dd0ca6181c38687b105921bac0aa828706a60d8437386e910ae1f4c0b585eb0d921bc43b5848504c2096420a86d70dbe114c02281cb0ddd005600a828981aa152437c852c802b1b4406a834109fe140410380811052185432980150fa600fe1b086e8802b0ff42a484ff0682140441486150ca61ec41418421090a10940a380810592184c30385dd08161bc425a878110761b5c0df801506c20a2c3748631107a17ac2e4803e840f081c37241cb8412132c0ef82a709ed035605d820f048a14a442a844b040e241427f84fd09f6140429286e50da20204414860d0c2a184c312867d0b7a194c38686390dd6055420a841708ba11b424282850a5a1bb4377828911ee066437886d70ac21dac1bc826104ae089c36486df0692035437483c105321dfc2cb829d04d2167c25d8249048e013421a80d903961d3214cc3c1066e0ce428d82310efd081e294820704761b7429886e7069e0a62103c35b0da2081c292888f0ddd081e20d8639040e0a2628086eb0dda123c3c742078176083c122852910aa106c31c852d05ee112c18284fd0a021bb437586f10f1e05541038491090e124c44d89010c2a184c36b86e906f20eac12b85bd0e1a1b2436f841700f6048c07b80f5002a036440982888c7314943d9452d8dce14b4376441b8a52117442a4207920a14042928215042601c403d8206841318e4265822f0885081e0a3820704120984341420792221524103429988e62152104c6d30db21b3a103c56108361c24251831507fe1a74213820704120a6400643158a3a0c54213441b864a106c2bf491186b6152a487c485092e044c11948fb85ee) (q (ReplayFast.packedGroup 6 0x163c2c681cd0efd0dc604083490bba17ac329816b061a01d43b982ef0a1a1414373858f0b1a0ef41ae86c904b21b7c124879501b607342f085cc86bb14dc19ec12306a6217214dc29b0da20cf41aac1f7060d0cf614d86d10dd203a436280810c4e185430686b70ca60bd41c486c90c32178c0ecc83904761b9c36e881703b10a6e37480e90d8a020431386150c1a1adc32982f507121b241c2834902d617742f5829b0ab6178a184c6f90dcd07662ad818b0b1a1bb425d81d885eb0d243b986e70a6e0bd2183c23b0db90a6e2c6829b0b1d0bd6186877305de1414373858f10660d4c1d988090dd90b16107824480070d24166800301620ee43aa82c5051501ce2f5807285db229414542a1870a0b6c1f3429b877a12fa149c3ff08450a3e37f88d084ef004404081550056052416642338d2a084a074c0e90de5082e233842908460a5437041d18e4a126c45b407788be101403b418d8ff618cc150415b85f213ca092c5890875044606d85e7106903a6121803c8123021c0ad4077830a111201ec03d0dd101163398416807b0d8c11e803d0dba1b4402286f10b4601dc12086db03ee03a4048832106f21d3c37581550c21024611e86dd04821b6c37881f70856153c2d182ef05ee1b9c1dc874f0dd6055404886b70b820fd4088838b06fa213c0e841118c221bc2048c60d0e4101de40186d1047a1b74376817f008a1bc401e836303ee01dc08886e70122082c074c6f10b46023c074838d0d91044603b86f1047a1b740fb86ed0b46106c074832311660a0c3758155089e0fcc3c840e980e2203a03bc6f1047a1b7437685a30a2a0bdc373809100ee034e3d986ea80ef09bc36f82ef0de207dc2a78155089e0fcc17686cf0c1a1aa412a80770d9102462d1877d0e7a2042022c80301d2034c11e86dd007a0d8c092826f0dbe011429a818d0122022435140918a6a0c84280839b074e04441604045847a1b741b1803d01a603a4092826f0dbe07dc37386d10dda0a940bf823300e20224048800d008a1f34454860d0c320bb4195822a808b159c3758401008a09dc377878108c6232c34442778dda0ee42d2845105360a4423385450bf20ad40a387f884671b4411e86dd0dda05fc1b1803d01a603a409281f70dce082e191828311661bac0aa844f07e6105c33886190cfa0bb4115832b105d049637386d10dba082c35685350dde1694092807101120244006818d0dbe20e436186170e42086c3d286ea824b1b74368820b0d5a1bbc2d285350dce0c841918501024a0e6c1d382830dd60b040aa845302221b7c29288388223044410682930019082e37386ed054a0a3c40886ef0c361bfc339846d041601c406687cd05ea0ad2105c32306ba0a0c23240e986c614541198803007a08f41b1820b0dba1b4413b86eb11fa09bc36f81f705de03a4176c44f07e619f42e08585045109de28a87b2841708f428a80d30dce0ee436886dd06c60494375820b0dbe20e436186170e41049636886dd04ee049416ac74f0dd909de3a586ee841707dc10586ed01d2147430c86b70cc616440ba84bb1055082e0fb871101d3183416a40d3807a1b4411e86dd06c60bdc29b82410db609dc069826904de1b7c2b380e900e20224048800d041601140c6840102861bb4375824d11520dc414e873481d314dc17b871507360e9c16081110526003407483cb100909de29b82338b4a160a069c6d1047a0d8c01e82410db614dc17b86dd01a601c40448091001a09dc36f855b05da1834390821b0dd6051c0a684010dae12d4119427785ee01140c684010dda1bac13b830881a71b4411e8363007a090436d853705ee1b7419180d30dbe156c176860d0e420bd614886ea846708cc21186ed08c6049437742ed8c321adc46e866c81a71c541cd823d04821b6c29b86dd01a618340fb82d48223101c02240d385ee0c8c11e86dd0c3209dc33686ed014a14040c6833b041a0f2c0068111003e034a16ac2570f4109de30c87110fea23c20c6c405008902d62338786808b082c3a0403d86c608f436e86e5007a09bc36f80450b4a168c37882410db607dc0c68276808b200c11e86dd03ee1b9405a86f10a9e0cfc364803d04de1b7c368838704aa1bc436b80450af102d611e86dd007a09bc36f86e504821b6c0fb80b504ef1b9c12c88570d9104fe36f80f384b21b2205ac6e5007a09a411e86dd04de1b7c12086db03ee1b4413a827706c6063426d813f076e16242c380b50dda114407986eb02aa1e341f986870cfe17d428786170ce60c1c3e640f38dda114436e817f076614dc36f82410db607dc23382590d920214079838908720a7416a40f3810a0ecc0fb86870cfe1a1433e86170c4617c4383866b0d1e1f2c11580f3028e02941ea833b09fa147421142d586720cdc05280c905de08ac15a861b05061c1c188418d8a6e160a09fc327007a09a411e86dd04de1b7c368827504ee0d8c26d82ed0dda02d62b3845d05aa02d4151818d019200c440a833d06e2148417f813f00190bb60bf84c108a20a6c34782ed09de095c41d42ed89820b7416d85b510fe18ac0cd829f110d0a6e26086d8807b1b941b1803d0de2168c1c3829b0dde0bb437383b906860bc43be86bb0d821c1c32e866b08da10fa176c29b0dde1b9401e8363047a200c29b86f1070e153c2d186d10dba07dc17683b3076e) (ReplayFast.packedGroup 6 0x179430181b30b6e092c015812701b601843f2413984e2091c0e6858c81f70f0c36282210db61bbc0108147001a027409c846f00e208ec36e87cb0c1a186407d86e70a6e21d207dc0ad11b21e2c13486df01f6223a1e1c8d30ddd0efe37486dd10ce1b9a173c48f0b721a341bc88df11560fbc41584d1099e0fac1df83c305820b9c02544118de2123c346840d915616844744151918214d429c85370dda1b7437380ad02a1102628a83a3063d0f560f2843a82a319f430c84c108a205fc395409383ee0cfa02ec6e90b02024c36281230cde16941bc805d02a1024e049827f81d2005436d41518dce14dc18d83790d0e19bc37485a5024609fc1ea815107c50f5637386c30d0e1ba42d283d505b61eec3b486ed0dd6217c0cd427f8a6e0c6c1bc86870cde1ba42d283e102a30ecc39a829d05461bb43e080d2821f1bac36b81510da1012629f804904fe043c47743ad8a7e15b4204869a85271294149439391c21c2a19ac5610d110c0e2c088c108de152a17ec4110e1508be2ba850311f105060c786ad0282132c19a822f0b390a06206886684ef176c383824980fa122a102c53f0096167c268859880d714fc13d806a837313243a388a30b31038629e82590ed6076c25082c104ee0bf41e28377099a166c0708280831f116410441418d5a1164265844308820cd437b411786c21db42398244817307e43f5406b8b3609240a0806b022e095c34d80b9001606e20a0c59b04920814108823b0282095c0c781b9087a0e4a11ac1890c1a05cc30c81f711821e620edc4af075a1daa0c7c53f0b36063c11a41d78902075c269418f83b6063c0a0c00b0282148c1b6830285e70bcc186443b88a605440cf441b871203d21c9c69b0726072a081c10311cd10560408189068a104605688e0881b19343b94409837216621c7c38f092904162a9810480bb0d1c39f401d86b6119c14882b5055e017401b801d00362162096c54f0bbd00d617480350259101e11f805887eb14d422f854a86330c643d143d98c321e2a002c00507b10f9630081b287b3127424686428797005400143c987fe23321dbc7210d3e20421d3c4970af90e561bc8772872701b4341438b85e20c4219ec2f106790e162d188c686f7168c22342298a5e08a21aec3430a510cf627f86e28627005442440b18a9e02c217ac531117d0bb6298885a85a300543504229889e08a2166c5a307250a5e293878c806b00d423841cb8a7e072a147c5a30ef90a2e00a866280ef14d403b42778a7a13da124c5330829084629f829683fb0d843b741fb80f207f410a40b18aae156428280b083b311fc204418983ee20a2099c2bd05a101661b0876f00b1049638f821a820b0e042bc40c7892e13043a440b1872a1f42001c0e90d8a1ba4372834900061bc42d187e880e71b9c017c4730df1000e07486e90dca1b1400181d9000601cc07486e9005e1b7c13786dd04e209cc48186df03f21b943628349010207ec364866102461f8430a865304ed00be37486c50dca096436480b10712048c1a480810b161b442d285db0cce030406383e70212004416e802f04ea0c1a058c14d0053095c36b402589720b02001c0e90dd21b1437280030dde0e2c00186ef00e615cc07486e90dca1b141a4808101621b2412c86df0ab607e41388273042e183430a85dd0ca619ac2f5816b0b6e18c432483a706f20e1401283d90182031c014887d0dce0bc43aa80a905d9009636286e5069217ac3778025023a0b8443e83e507721b9a058c6ef01020e2443e86270dce18543298772800701cc37486e501620e243648003020a1b42001c0e90d8a1b9437486270c261c3430a866b0ca617742d280b107121b241bd837900e615cc1a480810bd6096436f802503f209bc1388273023a16dc2e685b50fc2030431885d70052000c22981f281631ba42d2807301d21b9436283490102189c30a8653061a1dcc17786e70a6e02c43688249020b0bd42f140b181d21b1404086e90c4e185432987730dce0d24186850905de01d4189860d0c4a0a3c35d86670bb619fc2d284db0bd604141ae86eb0d92096436f826f042209cc36e85b70b9a16d431b86310bc2175c30580b1018600a414582cd053e06242068133024a1bb217ac26f060d0a6e3b486e6820b02041a4828f0bb617ac35d86910cce17ec2d2845301de0a1c1428411020a195432886170e1a085c0cc850b0d2a23e446a863c820b0d24040816b0f920c343b986150c260bbc373870d0a6e0d4c0f9885d02421732039c0e90dd21b14372810500e60766377838b0dde051c0aa86eb0f02118c3b184290846152c15487f280e703a437481050d8a1b942d2807307121b240fd86d105361b7c0fc862f0c1a186435b81d8853701cc1c480f283f7053445340738b4a0d24040858b0bb61aec17a86550c2e20a4385850703f61e4c36e858d077a08ec26286d102a601ca124c33d0d9104461d68906820b1b9407486c50dd20d24040829b0b4a189c30686150c4a1adc2ee865302d60edc1ec838907a2030436482590dbe156c0fc87950492165423b810500c204421dbc0e90d8a189c30a86530dde0e9e040877306e321f4373429b81d21b1437486e50c4e183430a86250d6e0a6c377837107171b44237823b0dba21cc18443718bba0d2404085eb06e20e241c286c904b21b7c2ad81f90f2a)))) (q (q (ReplayFast.packedGroup 6 0x8e09a85330dca0bc437486ef0e8e008c44482270de20de400181db06ee0b02011c5330c96195430c86170046025631786de804715b42cd826904f6236a00dc2430d89002600486e90046006c377836108da0ae2004c0710012090404d80950d8a1b94364838904721b7409682810dcd00261e686ef0db60054004846d019d008611e86dc8013002437886db002a008401180d508160f3403886ef0d8a039c078809701fa1b94001813501be12c41a48533073e1b5c12c8159043618340b980e10112063c2658141053a165c37383b3110503862c086f10db61bbc36e80e1046a1b9a067c0e9019e1db2073c6db00e2027c04686dd01ce183c38540fd812e000c07f857e81cf1b7437786c500e21b24433837081ab1bbc375878108c610a2004c0710dde0024372809b012e1b6c364808d0dba1c2c38186af059a234a046c6ef0a72223a004c6ef001208e412080950dba1b1407e86c880131bbc038810708da1b5c01180210db6002404686eb0936056410d83870c2a1c0c32986af0af6141412187750d8902361c384290476121412186dd0d8a1c2c39787030a0a2072004c3cd060a1b6c09a85810dde01c4083846d0dae0e1c01180210da2053400486eb079210a42128435090a12ac28e80cf11920b0404f82450dbe039c03b4009879a0c1436d81350a661bbc038810708da1b5c00488cf0dbe15b4046812d047a09ec04f80d5075902363688023003601c436e815d0f9a023430a86c90ca604e2083c0230036008437781070db6045c09b86dd027a11b436286dd0dd606ec0ae81ef035605d4176807282bb0f3418281350a661b1436e86d10a9621c40a1c3530dcd04f637780210046045c375801b00e20234364846d0272195430b87d682730d74373836304860ad4368829d054622a437641378dde008401181170dd6041c36d807104761b440aa812d0dce0bc41a187d30caa185c36d8071043504d61e586f2825b21f4377411788c617ca083c0950d9208e412086c50dde1b7407ec37104ee018207dc4010e4503de12886c881db048c1bd40dd848209fa06dc7790db901f611f824100b9013e127810e8083079c0f1874c8003048c1a4839100fa036c33383e70e5203b432a864f0be21abc20d80f70e5a04142be8579020e013c16385510c8617bc2e485e70c8e03740008041092e0b82076c07d06920e4406d883d0492048c1a486670e520ecc2ed807d01da029406040ed8dce14dc17787c681b71c1c38d8820819705340fb817f0bfa084a047c1f90e49022636f86ed0dd61b6c0fc886f0c261c343b58485108a240a03bc69b04f6072c0a182550759018e1a487e88007005439885610005018603e886680a3020403d86e5007b0eac364400780a2001c375805d007a1bcc00386eb04420084044808f06be003442a840102c204ec20e80ed04cd00f600386eb0442008401e80610112023c006816104cd018600386eb00a2017201ec0070dd6014402e8581000e1bac02882210db600541af803d00ee107c20e84090a9501761ad801d0eca1eca003c0510da2088436d8015004201c40a3840b02da05bc00381c3038a0174065858100c203a403b86f101b6018c3a986ee8197014436880cb01b7113c47e40cb84420144205816d038a00840b7813d02761bcc076805d0db601c40a3821b08220f0a02ec05104420084205816f027604f409b816d038a001c36d8071028e112c06d86f301da1bc402e809d04360f0c07e8613091e1c3440d86ed0a920b9a02ec22100a2102c0b681c5004205bc09e813b028e001c06d86f301da1bc4225813703821b4436d8071011e0d7c132856d00ba1b7406587cd07860b9c309848f0dda1c3442240ed8e6221a418b857e81b71b6c00a858100c203a4225807100ee1bc403185c680ef0d641d1857f0ac6159406587bd0581018e26d858111ca153c24785df0d1a1a2c35740618b021b6c038809d0436098438186f100c21abc472854f0bbe1bba02ec2110a7e09ec076405180ba05740af800b04421b6c0108071028e086c309870d0486027407e80ff00a21ba41ac806280a3088436d823b0dba07dc00a805d02ba090c3628071028e002c10d86130e1a18542ee860d0c321b5c0af86eb025e064c07d88af0dda01dc15186e7015a23641a380c3018208ac0e7810300a217dc0c140638dae1bac37487b90dde22bc1fa86ec80bb0084006808b0d92022411086db00e2051c10d86130e061c34357805d0de2099c0b181c3038a1bac03186ef091e2234376823b08be1034096857d0de60e3408b86e880c7088436d8071028e086c38186af01161b2426d846f07860b343a986e880bb01c411086db028e086c30686b70c32008400680890d8a01a4031801501b6070c0e282570dbe07e402e86ef078611bc2ad823b09ea1b7425d826f0b2a1f0c1d986e70a6e1fba02ec07104421b6c0a3821b0c2e022c36481a700ba01c410d86150bba022c36480890d8a15fc288854b069e0d6411d83be81b701c411086db028e086c30b8021001a022c364806902e2098c234856701b61bbc46b805d86360e8c02e885481b712a42bf831d06361084289874a80c31bc409781bb0da201c4078808f04aa1b1436f87f10c1a1c0c31286b70d5e036c2d18819070618d4167806081b701643744061802a153c0fc8139026a0df42d982bb0c86) (q (ReplayFast.packedGroup 6 0x195430c86170b7e236411582170186030408181cf032a004445e4059802a07e42ad85c0809f05340f282190c0a06fa024c4130cf6185c3854005800a1b5a01bc2070da6142c27d4035898605f421c401f83ce068a005c467001614741ff870911ad002e14887870ebe128c00387090649002636b883b029a067a001c00b0da2002436d82410472000c362400980161b44377801f047a1b1401a86e5006e1ba42368361001100d6046801e804b15542e0401f841e002c377824506c611b4004400b8dde08fc121846f04761b6c362800b0dba151c096886d06b61b9c37488730dc90016253802480071bbc36e819308da0024001834106a60d6c1b086ed0dce242437286e905e202b4002801f0cbe1c1c2df862300c2031436488730db616ac37883870fa601d403f8035009100de377846d0012007c1a986ff0e0e1b9c05d83cd060a08e436d8889012a1bc201ac1ff015605da00fc0030dda064c00483410dde196400f8035080600140a1403580061bb432c801f0dba064c00486ef11260a7437e8142803f0c141e685350dde08e436d8135099622b436f862f0c2a194c00f856102821bc444486e6803f1bbc18282390db604d42658081002a14d40048341112a165c10283b3003e1b9c178832f0eaa116c175829d0506016c159401f8a6a0502002c6dd015a1fec314829d077214ec3794003806e000c36d82390dba05fc215890b04821b1400483410dde0d6c1b083530dca1ba437380ad05e200d402386c904be1bc42e583870de62304027861b0c42188c383871b0cba1f4c18580750c5201fc14183b3076a165c343801f0dd6059c36b800500b2155402440598e3615ec2e7849d0fa900162838201000a15ea027c22b03fe012612886de808f0bc403085db0e0e20f201ac42b0dde011c37885610eee159406f8034808f153428c82f10b961bcc2b5856d05821b7c08081ff0dd614ac115403780061b6c11c86dd02fe002401b85630ad215bc37886f30dbe09bc352861d0d7a0d841a986e9051e1b9a01bc0030db600243778037094215fc12f804586b60d8444f403780121bc4377854710fa0afc37786e706b60d8437286e90b9606e4379403585ca074a001c6ef0006055437580370a3e051c0a686d7022e0f2407d84ad0856064c004836106b60d8c10582a9051a04d416284f9058207c40f6859f009202dc1e380eb0235000e21580028067084c10d81f900f604fa001c00906b60d8c1b083530dca1b1404086e70dd204d410786ef10e6189c36e86150ca622243b9835d0de20de4001806b0d120222004c6ef001600cc3b680350dd61d3c0fe854b0a2604cc00482e9056e13e4068849f07da0fbc1b482c0806f051c0a687230dad002601986ef05d2077c01a86eb0a96145428b85130e9e1bb401986ef03fa002c12186d1047a1b7412086db001200dc36b872303da05840b4812b001a0fb4059811500dd00de0bf81f7029a084c30985bb1016067201ac00b00661db4379823d0dba090436d81f7002a090c36886ef0e42183430c867d0f8a1ab437386ed02fe1e9c1f9882d045208ac19585850b8100ce005876d01b9007e25d84cb04521bb2005c0090dde002c174801f111e07f402c8515056e0c840d482a6803f21ac37786e50d8a007c1a28370803f1bbc00584070dba1b6c37286c501020ba40fe87c5056e0abc3738027050602b4178830e80171b1437786e90016007c36d8239047e1ab443e854b10aa1b7448486d10dda1b9c1528515077205fc0568347056a0adc14182d900661b94314865f0cb216fc3118707018a08ac478862d040216b43aa403385060d1c05683b90dde1ab437686d1001201f419086eb06f20fcc22780330de2168c3bc83dd0dbe199c027804480670de41d586c902460f7c129866507b21b7a00fc6e90d8a0024377801f111e21f442a85150a721b9c19183210dba0d1c14883790dd600cc37883ab00a20a6417e403383ee1b1437483470772168c076877903a21b2436f802384aa1b5a00fc76d0269002e36686ef003e1db4005401f80461ba400f86db0d8a00243778037035200bc2a5885506061b9c28a83b9026a0d1c1918321055a20040ad839d0de203b436440238dd2007c019886b0489007e36280090dde08e411f86ad10fa152c42a86dd12121b9c28a8533077202b41a3800b006e007c19186e50b26172c32f86f10b7e01842d540098012087c36d400b80b6011c17584d880131bbc236800b00121b1406680230a661d943a880dc80471bbc236800b0a950026377887d0dde01c437380230de600243748135068e001c44785390a8a1b7437580ad03ee0e4c16882150242048c093826f04ea1c0c36486df0d5e09641c286f080131b9c00486e50dde0ba4236800b10da1d9429c82b702f61b72004c6ef05d21b9c05d820f08da002c0048071111e00d40fe8539013a0adc36e83a5004e02b40fb83ef023a1f9201ac2e908da022c0fe8059055e0c7401a40238dde11b43b6800b8dde11b4004807106820d6c1b1836106a61b9436286e7043e1b6c050809f026a002c034806700ca008c1d9809b0c9619540b986170c521b7438e80770dbd025609a86c50dca000c035809481371b6c09a86e5002a0bc437486ef1112089c378837904c2000c434876b066a096436b80e10f02076436f8209011e0a7430681731105) (ReplayFast.packedGroup 6 0xe4401f8239047e1b4406e86dd000614cc3d986eb091e15ec354867d02e202e43734171864e05c200fc01f045502e609b8533045220b425d829d0b2e146c05c413f85e20bd2084c5a10ee103f62d0848f0211021e11f82390de6000c36886dd02ee1bc42d08087018a1dc40c186de810f021c37286f302ee1bc411c86dd047e1b4401f80d3000604fc07e4087810e05dc3784087824e08e436e823f0da2000c37987b30dd6021c47e41a7832a108a0b6c16d0dad043e0dd810e833b0a4c36b4195896e1b5a0c8c8630dad063e0dd883a831b06dc36b4187836a1b5a0c2c4b50dad060e12786d682d305a436b417b84b61b5a059c1dd016501e603c863a82731b9437382f7027214f409b833a801f05fc11481550d0e185c31185ff0f9a003c0164043808607aa0bbc25d0dad04c60f2887881b3010c3a6860306fe03642af80f50bd217b4312870300d6086c09881b282eb13c40e484e8806b114426082dd05b60ee41de85d507f21b2c4588034818702b41a280c282c3040c362410185f21bea053c1610dad007e0bf84530202007c1f980a7091e052c20987cf0b52078c261864509d613b42d382de82e305fc33e87e70de619f411484bb02fe1f9c46086190a5e05c411588f103fe09a436f856d0b3105c605686e682df07e442b40c783ca031a0b6c2f9096e0c520b2c2410d89020e1fd81790105056e21386d682af0e1c2ba414f892600a20a6c55503fe173c177831f06f215ea0a1c343061504fe0bf822d010d013e00486ea802f049c027400f801e005c0d0405789d613a402b81e8819b1c0413c40c18182033209ec21d00cd04ae0bf87570e2e1f9a094c3490022222208ec17f0055021e0bf848f08a6153c2d082970d5619f434083790d1e1af404340dd807e03f2068c1f90f7d033606880dd0199015602a812907c103de07b86de822b059408a405580aa0f82088c09f0845023612986de80ab01541ee4037893600da044c5a706920e1c0408155091e023404488e28203055c35c403782b200da015c0150fbd007e015801e81af04b42bf40b9826e04ac19b40878982066c27483b305b2053a039c0d701b21c12027c2f9027a1bea022c03f0f65002600486e500770d6c00540098db6011425a86d7000600ec00486c5048608f408186d10dba11440bf883b029a2182004c6db00121da43738045096a1b5c01d84b309460b0405d804f0da2091422485390c2a1ecc329835d007d013e11d86dd03120f4c09f804e80131b6c01d8045094612d424286c90222096436f81f9042a0024368823b04861b74362804f8c1a05cc01786e70c520f4c20a83b3007e04740ad40098db607e410a86130c0e16ec30a86530bba1b5c001883b029a013c0de81b100121b7411e85390d8a1da43d9803f0dce0d042f582f10ee621342e488348013064c00186db04460914081845102fe002201dc0450966128c1608365096a1b5c242800300f2021404380810d921b1412c8243047a1b7c36886dd0f5620ec0a6860d0c26186430381bd037e06bc0d885b10e0a00ec135881102050116001810100e61b440b686e50afe011416a84510172014404286c50d9208f413086dd0dae1ff40bf86130b76002205cc16d008a1b9403986d1017218543298467020215fc1bc854b0a2614dc21086e705060e2a022c10102da15fc1bc86e500e61b441a0804502221b2404280b90c2a194c18682f1028502e622480290cc101161a081010afe0de4372876906c6011437386c504b20bc404080b90dbd05b6080800b0a9205b2039c10108d208ec12186dd0d8a01cc005816d8afe0c64384407382021b94040857f06f2062430a86530ee601ca080c5650ac60b040b68519020105b62b1856509660b020b3c36d06dd058e1b983750a4505460a88002811b123c04640ed81da000a01ac4510069057e1e683b082bb0f341d7415b87d61ba20a7c3e90dd105061f786e8827f0e64374413d872e1ba209cc34b0dd104de1e086e8826b0e84374413385c61ba2096c3a30dd104ae1a886e8824f0d5c37440cd819a035405441218e42211c11440db8006169429c853701b61b9a08dc48f08a6055401b41178ba223140438232822b11ac3d6402583fe0092084c3910b860922083c29d0861040e1b180fc82030a34432402d82fe07dc00a822b1022042432b88ed038e014c01640cf813e033c21240ff8856075a07ec6cd0dd903ee215852c81db243c37640eb8856242a074c81f0dd9039e41386ec81c31ea437640df830e1bb206ec1850dd9035615186ec81a3101437640cf88aa1bb2066c5410dd9031629a86ec8183118437640b788560642059c42b09a502a622286ec814310ac26b409f87fa1bb204ec42b0549026e392870f115d02561c082f2811b1acc33c822e8113194c3e8407d870e1d9a03bc1f9042501ae0fc824a80d30e243b0406788ce2092032c49308a61b140a681bb00ca20fc33d861700ce141c01986f10b4e1b3a033c49308a6019441f867b029a1b1430b803300d101962498453029a142c034806700c901a637885a7040d019e0b983f30dda0fdc28483f10926114c0f286c5002a054403386130b7619041ea814f02ea1174415844509760a8c27584ed0dce0f6c1eb806080cf1b140a6803280cb1834393406186620cbc054879c80b702a40c64011815a02040fb80150c96))) (q (q (ReplayFast.packedGroup 6 0x1b4400086db000608f436e80dd03ee055422987b702fe23fc090878f010a1384403401b80221b4400086db02aa000c22980150176020400d8485091e1244378814f00661b7c0fc82170c1a185433e81510ca600d401f80dd07e6091411280530e62011c2bf83950dcd014e33e8059010605c2023c1370e62069c0d482310976041c19c403580221b4400086db02aa020400d8003091e1bc40a786df03f2085c30a866b0ca600cc2498453069205ac07780d303c2103c02380350626137426f805311fd011e00086db01ce1b9c01ac16f11fd006e00086db00221b4404081550006114c00a801b0de200cc42288f9083206640a580dd01ce142c2848287050a0d2437382170c1a185430981730bba194c32080610bd61dcc1e883bb079e05d2019c67b0c2e00ca00dc0110da2000c00086db0102055400d8287050a00d4373821b068a02040aa8453002a183430a861302e6194c3868095108a23e40f9805b059500d600d82830176000400882450a721b6c3688003011200fc040815508a600d442288f910a603541f8850b056a02a410b802711e900d600080110da21b6c0aa80810145006e00080110da2000c22986db02aa020405188968023004423980010db6090c11d86f90d8a1b7443986e6802300fc239801b0dd6000436d824304761b1436e808103ee00d402380110006152c42a86c701fa00a4378404780021b6c0018159042e184c38688af01b900d601f803507e6037201ac6df00021b6c0fb854b10aa1b1c2ad826f027d004600086db007e08ec36e81f704861b14040847300361bac00a802f0dce0bc41a280110f620a0c06e83f3013a0ad401380c30bb218640b985c10f8618a42a680b104d20ecc46081a68037000436d801b02b61bc200dc075006a000c02384c100021b6c12186c50102006c23480150b42153c40c879b06f20e4424284970852108c0ce85190a3a082c146823b05821b74072870b0e860dda03ac0010db6090c36286b50c2e06241834047808e2304022404780121bc4121846906121b1400086db02520c1a004c0010011006e00d804700062304089814700021b6c040812500121bc2023c1130006000436d815b0de2125c0a382430d8a189c38186af01d6011201ac0010db6000c0ad86f101da090c3628035028e189c38186af01d6037201ac09f022a031423480870222033c169803501aa0d4c07080c101d2037c006847d05fe0b040d58183066d00d614180010db6090c36280810dce1d540088306800308fc3688003003e011c2d586f1006a125c07581650d6619ac08f86a902e6189430c80f70692000411c80e70dba242437381ad015602b417888310665011e01a800102ca08e407386dd008e1b9a01ac0dd0003000411f86d1003e000c3b4802584720572000c1a302ca000c37380010b4e1bc42d58239008e1b72000c6e705e203ec0b281a30692007c00180350de2125c1c380eb00021aa435786b10d6603dc0b9864f0cd615543ba8075061601fc012808d014a0ed405e8592804b1b9c178849701d61abc3278775070e0d2418585550d6619ac354817301f60a8416180bd0ff603c43d788510da210bc01240f188a210b43688025804a08dc36e408d84061f540d884bd08f500d601a88c103460c1404387310b5602341d981a901660af415f847d01e215fa046c1650346196c42040358346000c2d2801f047e1b4401a86f1011a1dc442041a38056000c228801f010e045c0d984c1007e059411c86dd02fe1c6437584670f661d940a885f90d1e067c0d18147004e1d8c39b82b6836700fc00f8003118208fc3d982390da2057637587b70db902ce0d480b3034d03c6078815c82bf03c40af4097812e1b22045c08b0d9106be1d486c881f303e436440e581ca1b22071c0e30d9102862c080a08357160426a41a98b2e1bca0d3c59b0de506862cc86f2831f09f43794183878a1bca0bdc56b0de505de2b686f2805b055401641718a120cf203cc08500f101ae2ae806a818f114406340fd8a9e03f2008c345002102961a180a48263114c09840838a4e020a06dc0a7034d01a606d88c080a70d2403440438ae20c02015c23f0da1004e0bf80150aaa01dc30686130e06186433e85bb0d5e0a2c36a802b033e06841368053008609ac00984e309c215da009c62b002a10cc21c850907f60a7c19480130b6104de09b86f2824b125c092888a82b7083c00441578e421a7c352414d873a1b2209cc29502b5045e0c786ee81330264364410d85ee0d3445940eb870e22e201cc60d0d5203aa01ac1e50b4a153c24b8157006a00e202bc10d00ad00d622884c10a4e1aa4358867d0c8200d4277402380461b22082c6df02aa01da075c1fb020a0e3c24481170c7902961da85c4810f136c001400f889e003a035c1f9002a18942e0847900d5007e00f80870006059405286e481a70a1c03f87b48173119c3d640a582ee05ec37886c90b4e000200fc1770de2021c00185a703061b7c2aa821f027a1bac2ef86b10c821abc33a86b50bfe1aa430c823f0da2059411c86dd03fe23f4075817f003d021e043818302ee1b7c05c8581024e21542258533047e08e4182800302ca1bc436e86d103fe029447e80eb02fe08ac30d80d30e3619cc1f9848f110a0532052c0a5015a04e205cc1830dbe05ec0bb80870dca059437886c90aaa) (ReplayFast.packedGroup 6 0x3fc155824d01f20502008c6d100060014378800f02361b6a007c02b003e000c00b8025002e0004372813d00120262005c00106b61b92002c0010dca0d6c00b80010dca002c00280130db6003c3754005802e004c36d80010dca000c093812d00161bac22683f3000a145428885390fba0c8406b86dd050601c42428048800b000437280130db6005c093800b0dd6001400886d0802f000447e86e480270004372803b0dd6007c00980010dca000c04388fd04721b7400b86e7005e00ac0878117052e1fb432b401780021b9411c86dd11fa0fcc0b280ad00021b9411c86dd11fa004c00182530dbe07fc3ed802a8027005c36e80130da2230400086e511fa0d6c3d982390dd6001436d401780261b4400086e50006021c00b86db003e045c00c86eb09261bd447e4019802e1b6c1208013000201743724017841e013c00986d100021b9400288fc8027000437288c100230d6c475400f800a1b44001800f06aa026a007c0050da2090c36280290dbe01a447540058006003c002823d0dba07dc09084dd0f1d001600086e50d8a00141ad8010800b05541f98003089a001401988ae800b0004372812d024e004c002857f0a361d6a008c6c5001e05541f98003089a01942d28731002600142bf80510021004e00086e507360be43ad4011801e000c2d2873100021b940aa801507e611342bf802906f200f438486df020a048c23a81f90c1a1854309875d0f1e19f42de85bb0922139426e843301ea00640bc8072801f05541f980030022003c37f8673020a053c47c40118022211433d861711fe03cc04786de8023000c24988fe801f17ec30d81550006113400086e5001e12ec26088c10e6206a40d082690232204436e823d0f06063c36286df020a012c03d81f901a21854026878f0b7a121424884e101ae15fc0cf81a502460de40bc8712801f1a442fd867f02aa00541f98003089a0004372843104520a7436e823d0d8a003c27787e305b2009c1ad82b1050600cc20b400f8cfe08a436e823d0d8a000c1f98015089a10cc0078491090e12140be869102621aec27381e7032e00440a7801507e61b7c08281f90ab6062c30685c1033609cc1b38040802301ec33385db00021b9439880d70afe00a409183790dbe02fc1f1810b01b1003e00186910262211433d861700520412004c0010dca0d6c005829108ce002400780b50ebe001c192832306d60b5c0af400f80021b941ad85130f65002623380010dca0a441ad801700120abc04e88fb021a04d400382c107fe1092004c0010dca005c233829106b604cc16083ff0ebe001c44887b28003003c37580130a26011400786eb0536000436d800f0dd6004c289800300121bc401a863900121bc400086db0006003c37580130a2600d400880630d89004600d864f0cd2192c33e86190686002437883870006003c37580130a2600d41f880110da200b422880010db6005405d823d0dba05fc08e8181086e02bc1968054803700b4193809d06860bc400486f1070e000c00786eb0026144c01a84670802147c28e83f100021b6c00a835d11121f4c01f86c500e20a0c1b1823d056a1b7401880c903ee003403780e30d321b7a009c00300221b440168451001e1bac00086db010e004c08b80090de2031c06588c10dba00d411e801b0d89002600780090dd5004e00786eb00021b6c0ad80230dbe003c375805308ce00b400886d10002000c378804706ca010c28b80350f121b740bf85550db607e4228801500720cfc30c86250cfa204436a826d00b6003402f801302a6052446285af00b1016e30c881104da005436a867d0c4a05fc2aa81f9025e04ec21184850aee1ad430b80770e1607ec0a98079118a01662a1824b00d60f92021c6f100461b7c01680110da2000c02186dd00b20424460405980221b4402186dd008e0afc01186df0de2003c375802d0006021c0b380350ee205ec059404380461b7c378855500021b6c0fc800f0dd6119c0018539006a010c0a38423090a15dc35a8617047a20a436240438de2008c02186de808f008c00086f10dbe003c375846700060044368802d08a20654023842300be051c00980438a72000436d80770006003c37580350e061abc03e804480271b6c0fc80130db9008e00786eb08ce00b400886d100021b6c0438023010a018410680290de20e4402d8043032a0164210856f031a0a0c291848305de01b4188824d0c9609a40ee8619014220443c2406180021b6c0118085001e1bac0298467005a00440018047001a15c434b8187014e05142128423050612140c286f10722016c291816305de093418881d50c9e02dc357888b0f05016e00086db0006230429c854f0b42024c36e4059832a18fc160405382d202e2023c19501b604e4006403f85e2050a016c00f0dd6000436d80c502b61bc4001802d006b169c022402d82061b1400786eb00021b6c062815b0de2006e0318044801f006c3628103005a004436880010db6000c00786f1091e03ac33b8756801f006c36280110da2000436d800f0cf6185c3908020801f000436d801b0d8a00443688003108a053c36f823d0dba05fc00783b702ae12ec13488c10e620682016c01b0d8a004436880010db6000c22980350de200fc3ab86710cf6186430b85ff047a1b6c36e81f7012200b201fc01b02c100d600d86c50022)) (q (ReplayFast.packedGroup 4 0x44375800105221b92001c0110dd60004372800d0522002400380110dd6002c00286f100021b94001832506460de41d38012801b0044375800700021b9403386b50c2e003400786db002a1b1436886a902a2004437580010dca051c10981f50d3a0bdc04e801c802b004437580070016000400c86e4801b090c11e80030da2114400786db010e1b7400f80110dd60ffc15f8001002a1b92004c0010dca0014378800300221bac233840c800f001c00886eb001600043728009029a0402003c0010dca001c00886eb001a0ffc45d401f822e032a006c0010dca004437582c10512003400dc01100121baa006c0010dca001c00886eb00160b240458097035e00344408401013a182400e4019916a11a42a54015832a02d2009c2fb032205b2008c00b002211cc42a8003089a003c36d80050de20004372801108e6103401b823b0dba064c24783f30a9e004c26086a90d6219f435b86410302066c02b88328027001437880010dca000c239840d0f35004600180050de2123c226800f0db6005436888450ce219d435b86af0d2600442d0854f02561304066401180060014378848f001e1b6c36888450cf6185c0aa844d0016000437280871182004420685a70e421e3c03b821b0dba00840fa87d90dbe01c43c186c506f205dc0d0807b064a) (ReplayFast.packedGroup 1 0x5c00580010dca00443758007000a000c28d88b2800b001c00580010dca0014192832305f20b0400d81ae800b)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1982893 : (runProg 6 (evenMask 217) (s1982893,get4 s1982893 0) p1982893).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  intro h32 h58 h60 h92 h94 h96 h100 h122 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u28 := (R u92 Z1394 92)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3909 u32 32) u96 96)
  have u67 := (R (R Z3910 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u39 := (R (R Z4068 u32 32) u96 96)
  have u103 := (R (R Z4069 u32 32) u96 96)
  have u124 := (R (R (R Z4076 u32 32) u60 60) u96 96)
  have good : Claims4 f s1982893 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z1250 57),(R u121 Z2523 121),Z3521⟩,⟨Z456,(R Z1600 u96 96),(R u101 Z2742 101),Z3787⟩,⟨Z700,(R u121 Z2109 121),(R u57 Z2922 57),Z700⟩,⟨Z935,Z2335,Z3211,Z935⟩⟩,⟨⟨(R u65 Z69 65),(R u92 Z1328 92),(R Z2588 u122 122),Z3578⟩,⟨Z490,(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),Z2781,Z3854⟩,⟨Z765,(R Z2166 u122 122),(R u121 Z2944 121),Z765⟩,⟨(R Z994 u28 28),Z2366,Z3266,(R Z994 u28 28)⟩⟩,⟨⟨(R Z270 u5 5),(R u124 (R u92 Z1436 92) 124),Z2642,Z3668⟩,⟨(R Z569 u28 28),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2811,Z3885⟩,⟨(R u65 Z853 65),Z2223,(R u121 Z3039 121),(R u65 Z853 65)⟩,⟨(R u94 Z1107 94),Z2414,Z3351,(R u94 Z1107 94)⟩⟩,⟨⟨(R u1 Z398 1),(R u94 Z1546 94),(R u100 Z2683 100),Z3746⟩,⟨Z629,(R (R Z2034 u36 36) u39 39),Z2863,Z4059⟩,⟨Z897,(R u124 (R u100 Z2266 100) 124),(R u121 Z3132 121),Z897⟩,⟨Z1183,Z2458,Z3443,Z1183⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u121 Z1277 121),(R Z2537 u97 97),Z3545⟩,⟨Z470,(R (R Z1734 u33 33) u36 36),Z2755,Z3806⟩,⟨(R u7 Z722 7),Z2135,(R u57 Z2926 57),(R u7 Z722 7)⟩,⟨Z958,Z2342,Z3231,Z958⟩⟩,⟨⟨Z155,(R Z1364 u28 28),(R Z2593 u122 122),Z3613⟩,⟨Z497,(R u100 Z1855 100),Z2790,Z3873⟩,⟨(R Z779 u32 32),Z2179,(R u57 Z3011 57),(R Z779 u32 32)⟩,⟨(R u92 Z1013 92),Z2373,Z3317,(R u92 Z1013 92)⟩⟩,⟨⟨(R u71 Z330 71),(R Z1470 u30 30),Z2646,Z3696⟩,⟨(R u92 Z580 92),(R u37 Z1910 37),Z2834,(R (R Z3965 u32 32) u96 96)⟩,⟨Z866,Z2236,(R u124 (R u92 Z3098 92) 124),Z866⟩,⟨(R u7 Z1139 7),(R Z2430 u103 103),Z3380,(R u7 Z1139 7)⟩⟩,⟨⟨(R u65 Z422 65),Z1553,(R u124 Z2688 124),Z3760⟩,⟨Z637,(R u100 Z2054 100),Z2880,(R (R Z4072 u32 32) u96 96)⟩,⟨Z909,(R u101 Z2304 101),(R u121 Z3142 121),Z909⟩,⟨(R Z1203 u32 32),(R Z2482 u128 128),Z3451,(R Z1203 u32 32)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1309 u28 28) u30 30),Z2560,Z3566⟩,⟨Z481,(R u100 Z1752 100),Z2765,Z3827⟩,⟨(R u71 Z740 71),(R Z2142 u58 58),(R u121 Z2935 121),(R u71 Z740 71)⟩,⟨(R Z968 u67 67),Z2348,Z3235,(R Z968 u67 67)⟩⟩,⟨⟨(R u100 Z182 100),(R u92 Z1373 92),Z2615,Z3641⟩,⟨(R Z519 u3 3),(R u100 Z1866 100),Z2794,Z3877⟩,⟨(R u1 Z817 1),Z2193,(R u57 Z3015 57),(R u1 Z817 1)⟩,⟨Z1032,Z2379,Z3322,Z1032⟩⟩,⟨⟨(R u7 Z339 7),(R u94 Z1532 94),Z2654,Z3712⟩,⟨(R u92 Z589 92),(R u101 Z1932 101),Z2850,(R (R Z3984 u32 32) u96 96)⟩,⟨Z877,(R u124 Z2255 124),(R u57 Z3110 57),Z877⟩,⟨(R u7 Z1149 7),Z2438,Z3386,(R u7 Z1149 7)⟩⟩,⟨⟨Z440,Z1568,(R u100 Z2692 100),Z3775⟩,⟨Z652,(R u57 Z2067 57),Z2885,(R (R Z4077 u32 32) u96 96)⟩,⟨Z915,(R u101 Z2317 101),(R u121 Z3150 121),Z915⟩,⟨Z1224,Z2488,Z3458,Z1224⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1313 u30 30) u58 58),(R Z2567 u58 58),Z3572⟩,⟨Z485,Z1758,Z2770,Z3833⟩,⟨(R u71 Z751 71),Z2154,(R u121 Z2939 121),(R u71 Z751 71)⟩,⟨Z977,Z2358,(R Z3259 u128 128),Z977⟩⟩,⟨⟨Z261,(R u124 (R u92 Z1424 92) 124),Z2619,Z3661⟩,⟨(R Z541 u67 67),(R u100 Z1870 100),Z2799,Z3881⟩,⟨(R u65 Z843 65),Z2218,(R u124 (R u121 Z3029 121) 124),(R u65 Z843 65)⟩,⟨(R Z1072 u69 69),Z2388,Z3333,(R Z1072 u69 69)⟩⟩,⟨⟨(R u71 Z365 71),(R u94 Z1536 94),(R u124 Z2678 124),Z3718⟩,⟨Z609,Z2011,(R Z2858 u103 103),Z4011⟩,⟨Z882,(R u124 Z2261 124),(R u57 Z3117 57),Z882⟩,⟨(R u71 Z1172 71),Z2451,Z3432,(R u71 Z1172 71)⟩⟩,⟨⟨Z450,(R Z1574 u32 32),(R u37 Z2719 37),Z3782⟩,⟨(R u94 Z681 94),(R u121 Z2096 121),(R Z2911 u128 128),Z4151⟩,⟨Z921,Z2329,(R (R Z3181 u30 30) u58 58),Z921⟩,⟨(R u57 Z1242 57),(R u57 Z2499 57),Z3508,(R u57 Z1242 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z1253 57),(R u121 Z2525 121),Z3524⟩,⟨Z457,Z1712,Z2748,Z3789⟩,⟨(R u7 Z713 7),(R Z2112 u97 97),(R u57 Z2923 57),(R u7 Z713 7)⟩,⟨(R Z940 u3 3),Z2339,Z3225,(R Z940 u3 3)⟩⟩,⟨⟨(R u65 Z70 65),Z1341,(R Z2589 u122 122),Z3579⟩,⟨Z492,(R u100 Z1799 100),Z2784,Z3861⟩,⟨Z771,(R Z2167 u122 122),(R (R u121 Z2945 121) u122 122),Z771⟩,⟨(R Z995 u28 28),Z2367,Z3267,(R Z995 u28 28)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u124 (R u92 Z1440 92) 124),Z2643,Z3670⟩,⟨(R Z570 u28 28),(R u37 Z1906 37),Z2813,Z3886⟩,⟨(R u65 Z856 65),Z2224,(R u121 Z3040 121),(R u65 Z856 65)⟩,⟨(R u94 Z1113 94),Z2418,Z3353,(R u94 Z1113 94)⟩⟩,⟨⟨(R u65 Z415 65),(R (R u94 Z1547 94) u96 96),(R u124 Z2684 124),Z3756⟩,⟨Z631,(R u100 Z2048 100),Z2868,Z4060⟩,⟨Z903,(R u124 (R u100 Z2269 100) 124),(R u121 Z3136 121),Z903⟩,⟨Z1189,Z2459,Z3445,Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 Z1279 121),Z2541,Z3550⟩,⟨Z473,(R (R Z1735 u33 33) u36 36),Z2758,Z3820⟩,⟨(R u7 Z723 7),(R Z2138 u58 58),(R u57 Z2927 57),(R u7 Z723 7)⟩,⟨Z961,Z2343,Z3232,Z961⟩⟩,⟨⟨Z158,(R Z1365 u28 28),Z2594,Z3620⟩,⟨Z499,(R u100 Z1856 100),Z2791,Z3874⟩,⟨Z791,Z2185,(R u57 Z3012 57),Z791⟩,⟨Z1019,Z2374,Z3318,Z1019⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R Z1472 u30 30),Z2647,Z3707⟩,⟨(R u92 Z584 92),(R u37 Z1911 37),Z2837,Z3974⟩,⟨Z868,Z2250,(R (R u124 (R Z3099 u122 122) 124) u128 128),Z868⟩,⟨(R u7 Z1141 7),(R Z2432 u103 103),Z3382,(R u7 Z1141 7)⟩⟩,⟨⟨(R u65 Z424 65),Z1564,(R u100 Z2689 100),Z3762⟩,⟨Z638,(R u100 Z2056 100),Z2881,(R (R Z4073 u32 32) u96 96)⟩,⟨Z911,(R u101 Z2307 101),(R u121 Z3143 121),Z911⟩,⟨(R Z1206 u32 32),(R Z2484 u128 128),Z3452,(R Z1206 u32 32)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z2562 u58 58),Z3568⟩,⟨Z482,(R u100 Z1753 100),Z2766,Z3828⟩,⟨(R u71 Z742 71),(R Z2143 u58 58),(R u121 Z2936 121),(R u71 Z742 71)⟩,⟨Z970,Z2349,Z3236,Z970⟩⟩,⟨⟨(R u100 Z183 100),(R u92 Z1375 92),Z2616,Z3644⟩,⟨Z520,(R u100 Z1867 100),Z2796,Z3878⟩,⟨(R u1 Z823 1),Z2194,(R u124 (R u121 Z3026 121) 124),(R u1 Z823 1)⟩,⟨(R Z1046 u5 5),Z2382,Z3324,(R Z1046 u5 5)⟩⟩,⟨⟨(R u7 Z340 7),(R u94 Z1533 94),Z2660,Z3713⟩,⟨Z594,(R u101 Z1937 101),(R Z2855 u103 103),Z3993⟩,⟨Z878,(R u124 (R u100 Z2257 100) 124),(R u57 Z3111 57),Z878⟩,⟨(R u71 Z1165 71),Z2439,Z3388,(R u71 Z1165 71)⟩⟩,⟨⟨Z443,Z1569,(R u124 (R u100 Z2693 100) 124),Z3776⟩,⟨Z674,(R u57 Z2070 57),(R Z2906 u128 128),(R (R Z4078 u32 32) u96 96)⟩,⟨Z916,(R u101 Z2320 101),Z3158,Z916⟩,⟨(R Z1229 u96 96),(R u57 Z2490 57),Z3469,(R Z1229 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2579,Z3574⟩,⟨Z486,(R Z1763 u97 97),Z2771,Z3835⟩,⟨Z754,Z2156,(R u121 Z2940 121),Z754⟩,⟨Z989,Z2361,(R Z3260 u128 128),Z989⟩⟩,⟨⟨Z263,(R u124 (R u92 Z1429 92) 124),Z2620,Z3663⟩,⟨Z546,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2806,Z3882⟩,⟨(R u65 Z845 65),Z2219,(R u121 Z3036 121),(R u65 Z845 65)⟩,⟨Z1076,Z2389,Z3335,Z1076⟩⟩,⟨⟨(R u71 Z366 71),(R u94 Z1543 94),(R u100 Z2679 100),Z3719⟩,⟨(R Z621 u5 5),Z2025,Z2859,(R (R Z4019 u32 32) u96 96)⟩,⟨Z884,(R u124 (R u100 Z2263 100) 124),(R u57 Z3118 57),Z884⟩,⟨(R u71 Z1174 71),Z2452,Z3433,(R u71 Z1174 71)⟩⟩,⟨⟨Z452,Z1592,Z2722,Z3783⟩,⟨(R u94 Z684 94),(R u121 Z2100 121),(R u57 Z2919 57),(R u94 Z684 94)⟩,⟨Z922,Z2330,(R (R Z3183 u30 30) u58 58),Z922⟩,⟨(R u57 Z1244 57),(R u57 Z2503 57),Z3509,(R u57 Z1244 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u121 Z1274 121),(R u121 Z2529 121),Z3530⟩,⟨Z459,Z1729,Z2753,Z3791⟩,⟨(R u7 Z716 7),Z2117,(R u57 Z2924 57),(R u7 Z716 7)⟩,⟨Z947,Z2340,Z3226,Z947⟩⟩,⟨⟨(R u65 Z71 65),(R Z1362 u28 28),(R Z2591 u122 122),Z3589⟩,⟨Z493,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2786,Z3866⟩,⟨Z773,(R Z2169 u122 122),Z2999,Z773⟩,⟨(R Z996 u28 28),Z2368,Z3272,(R Z996 u28 28)⟩⟩,⟨⟨(R u71 Z320 71),(R (R u92 Z1441 92) u96 96),Z2644,Z3689⟩,⟨(R Z571 u28 28),(R u37 Z1907 37),Z2815,(R (R Z3945 u32 32) u96 96)⟩,⟨Z859,Z2227,(R u124 (R u92 Z3087 92) 124),Z859⟩,⟨(R u94 Z1120 94),Z2420,Z3372,(R u94 Z1120 94)⟩⟩,⟨⟨(R u65 Z418 65),(R (R u94 Z1549 94) u96 96),(R u100 Z2685 100),Z3758⟩,⟨Z632,(R u100 Z2049 100),Z2874,(R (R Z4070 u32 32) u96 96)⟩,⟨Z906,Z2276,(R u121 Z3137 121),Z906⟩,⟨Z1195,Z2460,Z3446,Z1195⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u121 Z1280 121),Z2544,Z3563⟩,⟨Z477,(R u100 Z1750 100),Z2762,Z3823⟩,⟨(R u7 Z725 7),(R Z2140 u58 58),(R u57 Z2928 57),(R u7 Z725 7)⟩,⟨(R Z964 u67 67),Z2345,Z3233,(R Z964 u67 67)⟩⟩,⟨⟨(R (R Z163 u3 3) u36 36),(R Z1366 u28 28),Z2597,Z3632⟩,⟨Z503,(R u100 Z1857 100),Z2792,Z3875⟩,⟨(R Z805 u96 96),Z2188,(R u57 Z3013 57),(R Z805 u96 96)⟩,⟨Z1025,Z2375,Z3319,Z1025⟩⟩,⟨⟨Z334,Z1499,Z2648,Z3708⟩,⟨(R u92 Z586 92),(R u37 Z1912 37),Z2841,Z3978⟩,⟨Z875,(R u100 Z2251 100),Z3105,Z875⟩,⟨(R u7 Z1145 7),Z2435,Z3384,(R u7 Z1145 7)⟩⟩,⟨⟨(R u65 Z431 65),Z1565,(R u124 (R u100 Z2690 100) 124),Z3763⟩,⟨(R Z647 u69 69),(R Z2061 u103 103),Z2882,(R (R Z4074 u32 32) u96 96)⟩,⟨Z912,(R u101 Z2313 101),(R u121 Z3144 121),Z912⟩,⟨Z1212,(R Z2486 u128 128),Z3454,Z1212⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z2563 u58 58),Z3569⟩,⟨Z483,(R u100 Z1754 100),Z2767,Z3829⟩,⟨(R u71 Z746 71),Z2148,(R u121 Z2937 121),(R u71 Z746 71)⟩,⟨Z973,Z2353,Z3237,Z973⟩⟩,⟨⟨(R u100 Z186 100),Z1393,Z2617,Z3645⟩,⟨Z523,(R u100 Z1868 100),Z2797,Z3879⟩,⟨Z833,Z2201,(R u124 (R u121 Z3027 121) 124),Z833⟩,⟨Z1054,Z2383,Z3327,Z1054⟩⟩,⟨⟨(R u7 Z343 7),(R u94 Z1534 94),(R u124 Z2675 124),Z3715⟩,⟨Z602,(R u101 Z1938 101),(R Z2856 u103 103),Z4001⟩,⟨Z879,(R u124 Z2259 124),(R u57 Z3112 57),Z879⟩,⟨(R u71 Z1169 71),Z2440,Z3390,(R u71 Z1169 71)⟩⟩,⟨⟨Z444,Z1571,Z2700,Z3778⟩,⟨(R Z675 u30 30),(R u57 Z2074 57),(R Z2907 u128 128),Z4142⟩,⟨Z917,(R u101 Z2322 101),(R Z3179 u58 58),Z917⟩,⟨Z1235,(R u57 Z2493 57),Z3483,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u94 (R u92 Z1325 92) 94),Z2580,Z3575⟩,⟨Z487,Z1765,Z2773,Z3839⟩,⟨Z758,Z2161,(R u121 Z2942 121),Z758⟩,⟨(R Z991 u28 28),Z2362,(R Z3261 u128 128),(R Z991 u28 28)⟩⟩,⟨⟨Z264,(R u124 (R u92 Z1430 92) 124),Z2633,Z3665⟩,⟨Z547,(R u101 Z1892 101),Z2807,Z3883⟩,⟨(R u65 Z847 65),Z2220,(R u121 Z3037 121),(R u65 Z847 65)⟩,⟨(R Z1098 u30 30),Z2392,Z3337,(R Z1098 u30 30)⟩⟩,⟨⟨(R u71 Z367 71),(R u94 Z1544 94),(R u124 (R u100 Z2681 100) 124),Z3722⟩,⟨(R Z625 u5 5),Z2031,Z2861,(R (R Z4035 u32 32) u96 96)⟩,⟨Z891,(R u100 Z2264 100),(R u57 Z3123 57),Z891⟩,⟨(R u71 Z1175 71),Z2456,Z3437,(R u71 Z1175 71)⟩⟩,⟨⟨Z453,Z1597,(R u101 Z2729 101),Z3784⟩,⟨(R u94 Z690 94),(R u121 Z2102 121),(R u57 Z2920 57),(R u94 Z690 94)⟩,⟨Z924,Z2332,(R (R Z3184 u30 30) u58 58),Z924⟩,⟨(R u57 Z1245 57),(R u121 Z2516 121),Z3512,(R u57 Z1245 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z1276 121),(R u121 Z2532 121),Z3531⟩,⟨Z460,Z1732,Z2754,Z3792⟩,⟨(R u7 Z720 7),Z2126,(R u57 Z2925 57),(R u7 Z720 7)⟩,⟨Z950,Z2341,Z3227,Z950⟩⟩,⟨⟨Z141,(R Z1363 u28 28),(R Z2592 u122 122),Z3610⟩,⟨Z496,(R u100 Z1849 100),Z2788,Z3868⟩,⟨Z776,Z2170,(R u57 Z3010 57),Z776⟩,⟨(R u92 Z1011 92),Z2372,Z3278,(R u92 Z1011 92)⟩⟩,⟨⟨(R u71 Z321 71),(R Z1469 u30 30),Z2645,Z3690⟩,⟨(R Z572 u28 28),(R u37 Z1909 37),(R Z2829 u39 39),Z3960⟩,⟨Z864,Z2230,(R u124 (R u92 Z3088 92) 124),Z864⟩,⟨(R u7 Z1137 7),Z2424,Z3375,(R u7 Z1137 7)⟩⟩,⟨⟨(R u65 Z421 65),(R (R u94 Z1552 94) u96 96),(R u124 (R u100 Z2687 100) 124),Z3759⟩,⟨Z635,Z2052,Z2875,(R (R Z4071 u32 32) u96 96)⟩,⟨Z908,(R u37 Z2287 37),(R u121 Z3138 121),Z908⟩,⟨Z1201,Z2461,Z3449,Z1201⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1288,Z2547,Z3564⟩,⟨Z479,(R u100 Z1751 100),Z2764,Z3826⟩,⟨(R u71 Z736 71),(R Z2141 u58 58),(R (R u57 Z2929 57) u58 58),(R u71 Z736 71)⟩,⟨(R Z966 u67 67),Z2346,Z3234,(R Z966 u67 67)⟩⟩,⟨⟨(R (R Z164 u3 3) u36 36),(R u92 Z1372 92),Z2606,Z3635⟩,⟨Z512,(R u100 Z1865 100),Z2793,Z3876⟩,⟨Z811,Z2191,(R u57 Z3014 57),Z811⟩,⟨Z1028,Z2377,Z3321,Z1028⟩⟩,⟨⟨(R u7 Z338 7),(R u94 Z1531 94),Z2651,Z3710⟩,⟨(R u92 Z588 92),(R u37 Z1913 37),Z2843,Z3980⟩,⟨Z876,(R u124 Z2252 124),(R u57 Z3106 57),Z876⟩,⟨(R u7 Z1146 7),Z2437,Z3385,(R u7 Z1146 7)⟩⟩,⟨⟨Z436,Z1566,(R u124 Z2691 124),Z3764⟩,⟨(R Z651 u69 69),Z2064,Z2884,(R (R Z4075 u32 32) u96 96)⟩,⟨Z914,(R u101 Z2316 101),(R u121 Z3149 121),Z914⟩,⟨Z1221,(R Z2487 u128 128),Z3456,Z1221⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1312 u28 28) u58 58),(R Z2565 u58 58),Z3570⟩,⟨Z484,Z1755,Z2768,Z3830⟩,⟨(R u71 Z749 71),Z2150,(R u121 Z2938 121),(R u71 Z749 71)⟩,⟨Z976,Z2356,(R Z3258 u128 128),Z976⟩⟩,⟨⟨(R Z188 u67 67),(R u92 Z1422 92),Z2618,Z3651⟩,⟨Z531,(R u100 Z1869 100),Z2798,Z3880⟩,⟨(R u65 Z840 65),Z2217,(R u124 (R u121 Z3028 121) 124),(R u65 Z840 65)⟩,⟨Z1058,Z2385,Z3328,Z1058⟩⟩,⟨⟨(R u7 Z344 7),(R u94 Z1535 94),(R u100 Z2676 100),Z3716⟩,⟨Z605,(R u101 Z1939 101),(R Z2857 u103 103),(R (R Z4002 u32 32) u96 96)⟩,⟨Z880,(R u100 Z2260 100),(R u57 Z3116 57),Z880⟩,⟨(R u71 Z1171 71),Z2443,Z3425,(R u71 Z1171 71)⟩⟩,⟨⟨Z446,Z1572,(R u37 Z2716 37),Z3780⟩,⟨(R Z678 u30 30),(R u121 Z2093 121),(R Z2910 u128 128),Z4145⟩,⟨Z919,Z2325,(R (R Z3180 u30 30) u58 58),Z919⟩,⟨(R u57 Z1239 57),(R u57 Z2497 57),Z3501,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u94 (R u92 Z1326 92) 94),Z2586,Z3577⟩,⟨Z489,(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),Z2780,Z3841⟩,⟨Z759,(R Z2164 u122 122),(R u121 Z2943 121),Z759⟩,⟨(R Z992 u28 28),Z2365,(R Z3262 u128 128),(R Z992 u28 28)⟩⟩,⟨⟨(R Z269 u5 5),(R u124 (R u92 Z1435 92) 124),Z2641,Z3666⟩,⟨(R Z567 u28 28),(R u101 Z1901 101),Z2808,Z3884⟩,⟨(R u65 Z849 65),Z2221,(R u121 Z3038 121),(R u65 Z849 65)⟩,⟨(R Z1102 u30 30),Z2411,Z3339,(R Z1102 u30 30)⟩⟩,⟨⟨Z387,(R u94 Z1545 94),(R u124 Z2682 124),Z3724⟩,⟨Z628,(R (R Z2033 u36 36) u39 39),Z2862,(R (R Z4050 u32 32) u96 96)⟩,⟨Z894,(R u124 Z2265 124),(R u57 Z3124 57),Z894⟩,⟨Z1182,Z2457,Z3439,Z1182⟩⟩,⟨⟨Z455,Z1598,(R u101 Z2732 101),Z3786⟩,⟨(R u94 Z697 94),(R u121 Z2106 121),(R u57 Z2921 57),(R u94 Z697 94)⟩,⟨Z926,Z2333,(R (R Z3205 u122 122) u128 128),Z926⟩,⟨(R u57 Z1248 57),(R u121 Z2519 121),Z3515,(R u57 Z1248 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1982893 ok1982893)
