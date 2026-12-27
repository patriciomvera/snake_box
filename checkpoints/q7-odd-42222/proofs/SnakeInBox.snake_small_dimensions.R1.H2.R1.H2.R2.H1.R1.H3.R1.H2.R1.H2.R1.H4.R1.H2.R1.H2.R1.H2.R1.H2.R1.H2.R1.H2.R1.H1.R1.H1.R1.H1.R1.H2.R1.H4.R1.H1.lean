import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 12080701492) (lf 286725) (lf 286725)) (lf 2617548835) (lf 1564735) (lf 136904835899593)) (node (node (lf 112711552868493) (lf 109962437656616) (lf 112711552868493) (lf 112711552868493)) (lf 8486322024707362447494) (lf 125908377215173) (lf 2072789)) (node (node (lf 117108525670547) (lf 109964048269376) (lf 117108525670547) (lf 117108525670547)) (lf 11745452199) (lf 6510223377) (lf 3408153)) (node (node (lf 981871590655615122) (lf 17047486560) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015642742935) (lf 139103053766813) (lf 3293515))) (node (node (node (lf 1409359877) (lf 15033491552) (lf 1409359877) (lf 1409359877)) (lf 29140078370853) (lf 140200686117039) (lf 59930565189677)) (node (node (lf 1140957193) (lf 123156845821996) (lf 1140957193) (lf 1140957193)) (lf 6789194545579406164104) (lf 5436416069) (lf 8255135803)) (node (node (lf 47832446984211) (lf 14362894422) (lf 47832446984211) (lf 47832446984211)) (lf 35737416605713) (lf 46734814781461) (lf 3211559)) (node (lf 8117414157133615890572) (lf 106115288703145) (lf 123709890896033) (lf 3490145))) (node (node (node (lf 188423) (lf 10201096216) (lf 188423) (lf 188423)) (lf 125905692565667) (lf 1441187619047604256) (lf 7449960551)) (node (node (lf 14027202705) (lf 125356405981236) (lf 14027202705) (lf 14027202705)) (lf 102815948431523) (lf 1794243) (lf 3227907)) (node (node (lf 1677910037) (lf 126457259802696) (lf 1677910037) (lf 1677910037)) (lf 797232803100295312) (lf 5839167513) (lf 3178801)) (node (lf 1318945) (lf 11585104751532957909034) (lf 13134568226422339960868) (lf 3342703))) (node (node (node (lf 92919001325701) (lf 109961632350236) (lf 92919001325701) (lf 92919001325701)) (lf 56628540137507) (lf 811075) (lf 1007735)) (node (node (lf 29139004465171) (lf 17047142454) (lf 29139004465171) (lf 29139004465171)) (lf 8707709976289488486540) (lf 15906480325) (lf 3227913)) (node (node (lf 828750302635262088) (lf 123159530176596) (lf 828750302635262088) (lf 828750302635262088)) (lf 169328347856916) (lf 68725718605909) (lf 3350935)) (node (lf 106113677910173) (lf 103916399599773) (lf 7047274597) (lf 3219847)))) (node (node (node (node (lf 1106053) (lf 12483354682) (lf 1106053) (lf 1106053)) (lf 6644129827) (lf 35738356211759) (lf 1117020816129425608)) (node (node (lf 918828892453707908) (lf 123156577386536) (lf 918828892453707908) (lf 918828892453707908)) (lf 57727112241189) (lf 8412670170696942895236) (lf 1745077)) (node (node (lf 99516071190661) (lf 117660629778496) (lf 99516071190661) (lf 99516071190661)) (lf 16040452263) (lf 123709085556881) (lf 3375389)) (node (node (lf 18143888236557) (lf 17047519332) (lf 18143888236557) (lf 18143888236557)) (lf 101167352037526) (lf 139103322218701) (lf 3244369))) (node (node (node (lf 2483200005) (lf 2031751) (lf 2483200005) (lf 2483200005)) (lf 55528894308389) (lf 140200551866551) (lf 7315693613)) (node (node (lf 5435957257) (lf 138550008840236) (lf 5435957257) (lf 5435957257)) (lf 8560118009301034123400) (lf 114912455614661) (lf 208915598884956)) (node (node (lf 100615582834835) (lf 15302418532) (lf 100615582834835) (lf 100615582834835)) (lf 4362477609) (lf 12544200348022960848916) (lf 3375401)) (node (lf 4228128799) (lf 136901614280873) (lf 15101198496) (lf 3424613))) (node (node (node (lf 1237127) (lf 116558433779736) (lf 1237127) (lf 1237127)) (lf 99517145063557) (lf 106115691421873) (lf 140203773452463)) (node (node (lf 1812111379) (lf 17047126068) (lf 1812111379) (lf 1812111379)) (lf 1417261) (lf 6241787981) (lf 3293443)) (node (node (lf 10330320810210796666888) (lf 14227767375) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 3691421747) (lf 6510256201) (lf 3473717)) (node (lf 35736342749209) (lf 105015911211163) (lf 108203214782563847118798886) (lf 3457393))) (node (node (node (lf 110511187435657) (lf 123155772080156) (lf 110511187435657) (lf 110511187435657)) (lf 88859811120685952352403462) (lf 46734412161093) (lf 1007715)) (node (node (lf 46731190542357) (lf 12482895930) (lf 46731190542357) (lf 46731190542357)) (lf 4228259887) (lf 663631) (lf 3244301)) (node (node (lf 50031738724379) (lf 138552693194836) (lf 50031738724379) (lf 50031738724379)) (lf 12416622757) (lf 53332555767837) (lf 3473729)) (node (lf 123708011454623) (lf 106115557138589) (lf 7047274537) (lf 3441021)))) (node (node (node (node (lf 1204359) (lf 13422362631) (lf 1204359) (lf 1204359)) (lf 11476983971) (lf 11732412989545260630046) (lf 7315742763)) (node (node (lf 1302673) (lf 138549740404776) (lf 1302673) (lf 1302673)) (lf 10920940888539839889416) (lf 98530627489893313900199942) (lf 7986667575)) (node (node (lf 117108525670533) (lf 16644571200) (lf 117108525670533) (lf 117108525670533)) (lf 35737416622125) (lf 1008921229322190992) (lf 3178785)) (node (node (lf 10478164982626875768844) (lf 16913465468) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 101717107974313) (lf 139103053652125) (lf 3490133))) (node (node (node (lf 10000343173) (lf 2080903) (lf 10000343173) (lf 10000343173)) (lf 55528357404677) (lf 140200551833759) (lf 68726792429645)) (node (node (lf 9731940489) (lf 105565196386356) (lf 9731940489) (lf 9731940489)) (lf 32438613270563) (lf 8560226109437932765320) (lf 2089198)) (node (node (lf 118209782161559) (lf 16912449603) (lf 118209782161559) (lf 118209782161559)) (lf 97318524526761) (lf 103367511432038389123694614) (lf 3522857)) (node (lf 6375858207) (lf 136902151184537) (lf 6778806307) (lf 3408231))) (node (node (node (lf 22541666164741) (lf 126454038577176) (lf 22541666164741) (lf 22541666164741)) (lf 8412526040113757855906) (lf 869299194305118384) (lf 7449976913)) (node (node (lf 10134659219) (lf 109963377180726) (lf 10134659219) (lf 10134659219)) (lf 11068532859376786292748) (lf 7315628109) (lf 3449251)) (node (node (lf 88520954929289) (lf 15301640271) (lf 88520954929289) (lf 88520954929289)) (lf 3959873587) (lf 1794139) (lf 3408183)) (node (lf 35736342732817) (lf 103366643761306) (lf 131407277777063) (lf 3424627))) (node (node (node (lf 24740957921293) (lf 17046929436) (lf 24740957921293) (lf 24740957921293)) (lf 127005338443943) (lf 55530236715013) (lf 811059)) (node (node (lf 46731190509573) (lf 123157785346106) (lf 46731190509573) (lf 46731190509573)) (lf 7449468971) (lf 1712335) (lf 3260687)) (node (node (lf 87421711769747) (lf 126458199326806) (lf 87421711769747) (lf 87421711769747)) (lf 65425170161703) (lf 68725718556749) (lf 3227973)) (node (lf 106113677893777) (lf 139101174472861) (lf 57731139051561) (lf 3383707)))) (node (node (node (node (lf 1597603) (lf 14228185172) (lf 1597603) (lf 1597603)) (lf 55528088969251) (lf 140200686117051) (lf 1941613)) (node (node (lf 1433759) (lf 105564659515436) (lf 1433759) (lf 1433759)) (lf 128104447402149) (lf 8486430125394151096454) (lf 8389615723)) (node (node (lf 30238247673875) (lf 13423370312) (lf 30238247673875) (lf 30238247673875)) (lf 4362477615) (lf 6107619411) (lf 3359011)) (node (lf 6936696433977169445004) (lf 136902151184567) (lf 6510321745) (lf 3539287))) (node (node (node (lf 13221666949) (lf 98966247473176) (lf 13221666949) (lf 13221666949)) (lf 95119098552483) (lf 35738356162593) (lf 130307497500845)) (node (node (lf 11879456905) (lf 12080242740) (lf 11879456905) (lf 11879456905)) (lf 58827831861283) (lf 630851) (lf 17114710206)) (node (node (lf 7895918115861830975622) (lf 116561655005256) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 97318390276241) (lf 14430027926) (lf 3326251)) (node (lf 10671579287) (lf 9150449853405433594008) (lf 13134568226422340206660) (lf 3211631))) (node (node (node (lf 79791760533807327459983364) (lf 92369446043676) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 30239321546787) (lf 869298094524989600) (lf 13577299093589848621104)) (node (node (lf 1220629) (lf 125356540198966) (lf 1220629) (lf 1220629)) (lf 130304007577765) (lf 14027432133) (lf 3547567)) (node (node (lf 6789122479188201341064) (lf 16913129596) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3959840787) (lf 14765744282) (lf 3391803)) (node (lf 53330676293649) (lf 106115557187741) (lf 130857454854310) (lf 3252619))) (node (node (node (lf 9887797112474236461060) (lf 102265856147496) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 127005875298467) (lf 97926681079912863791333380) (lf 2040037)) (node (node (lf 86321931657363) (lf 138550948364346) (lf 86321931657363) (lf 86321931657363)) (lf 11879702699) (lf 53331750395977) (lf 3358995)) (node (node (lf 102815008776339) (lf 125359358771296) (lf 102815008776339) (lf 102815008776339)) (lf 11437512780695877238806) (lf 123709890978005) (lf 3162443)) (node (lf 123705863905425) (lf 9298023808194401697964) (lf 128108608659625) (lf 11274616839))))) (node (node (node (node (node (lf 548869) (lf 12214255623) (lf 548869) (lf 548869)) (lf 2885984291) (lf 35738356244535) (lf 136904835899561)) (node (node (lf 95118293049477) (lf 11274936360) (lf 95118293049477) (lf 95118293049477)) (lf 8486322024707295297670) (lf 117111478853765) (lf 2072757)) (node (node (lf 86321931657349) (lf 12885549120) (lf 86321931657349) (lf 86321931657349)) (lf 12819226795) (lf 101553310987325458780586000) (lf 3195163)) (node (node (lf 981886983952629915) (lf 126459138850916) (lf 981886983952629915) (lf 981886983952629915)) (lf 855785096552431766) (lf 123709890928845) (lf 3342667))) (node (node (node (lf 1409392645) (lf 15301640199) (lf 1409392645) (lf 1409392645)) (lf 24741763391493) (lf 140200686117023) (lf 68726792478765)) (node (node (lf 2214731789) (lf 125355869110316) (lf 2214731789) (lf 2214731789)) (lf 8560118009301034123428) (lf 57729796874309) (lf 2072701)) (node (node (lf 47832447049751) (lf 15033172035) (lf 47832447049751) (lf 47832447049751)) (lf 4362477613) (lf 6241820741) (lf 3227943)) (node (lf 1302559) (lf 106115288703129) (lf 15101296848) (lf 3514795))) (node (node (node (lf 319495) (lf 13087473688) (lf 319495) (lf 319495)) (lf 99517413531813) (lf 1441187619047604256) (lf 7449960495)) (node (node (lf 7674638256168252833928) (lf 126455917625396) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 95669055742114) (lf 119860593524930) (lf 3252619)) (node (node (lf 2214797333) (lf 16644636744) (lf 2214797333) (lf 2214797333)) (lf 864788446912544912) (lf 6510272585) (lf 3375413)) (node (lf 18144022470681) (lf 11585104751532957909018) (lf 1062977070777794724) (lf 3375473))) (node (node (node (lf 110511187370117) (lf 13892812828) (lf 110511187370117) (lf 110511187370117)) (lf 56628540203047) (lf 1614019) (lf 974947)) (node (node (lf 46731190509587) (lf 105565599039546) (lf 46731190509587) (lf 46731190509587)) (lf 8707709974640019669132) (lf 15906611405) (lf 3293449)) (node (node (lf 1269787) (lf 125358553464916) (lf 1269787) (lf 1269787)) (lf 1387137825643986964) (lf 51133398294557) (lf 3375425)) (node (lf 123705863954589) (lf 139100906021037) (lf 57731273498697) (lf 3375485)))) (node (node (node (node (lf 1204357) (lf 12885426183) (lf 1204357) (lf 1204357)) (lf 87650737709102135901454371) (lf 35738356211743) (lf 1117020816129425576)) (node (node (lf 385041) (lf 125355600674856) (lf 385041) (lf 385041)) (lf 57727649128487) (lf 8412670172895966150788) (lf 1135043460841767092)) (node (node (lf 117108257235077) (lf 123158187999296) (lf 117108257235077) (lf 117108257235077)) (lf 16040583343) (lf 123709085524113) (lf 3440925)) (node (node (lf 15944730714125) (lf 16644882534) (lf 15944730714125) (lf 15944730714125)) (lf 855785096552431766) (lf 123709890863261) (lf 3375445))) (node (node (node (lf 4630683653) (lf 16912449543) (lf 4630683653) (lf 4630683653)) (lf 55528088969221) (lf 140200551866543) (lf 8389501005)) (node (node (lf 3288604689) (lf 17047060524) (lf 3288604689) (lf 3288604689)) (lf 8560118009301034107016) (lf 128107132035271) (lf 1711436586065690716)) (node (node (lf 118207768879251) (lf 15435874371) (lf 118207768879251) (lf 118207768879251)) (lf 3288670225) (lf 121510330671253) (lf 3408169)) (node (lf 2080595991) (lf 136901614280857) (lf 123709823778976) (lf 3457381))) (node (node (node (lf 1368199) (lf 117657945423896) (lf 1368199) (lf 1368199)) (lf 125905424130181) (lf 106115691421857) (lf 139654017630414)) (node (node (lf 5570207763) (lf 102266795671606) (lf 5570207763) (lf 5570207763)) (lf 26941055131685) (lf 6241755205) (lf 3326211)) (node (node (lf 88520954929301) (lf 14228774996) (lf 88520954929301) (lf 88520954929301)) (lf 3959857203) (lf 6510256153) (lf 3506485)) (node (lf 53330676293663) (lf 104466222637226) (lf 108202919607636519910162470) (lf 3482023))) (node (node (node (lf 110512261177481) (lf 125354795368476) (lf 110512261177481) (lf 110512261177481)) (lf 100616656707747) (lf 55530505183301) (lf 1007699)) (node (node (lf 29138736029701) (lf 13893058618) (lf 29138736029701) (lf 29138736029701)) (lf 7449485359) (lf 647239) (lf 3162383)) (node (node (lf 32437673615379) (lf 17047388244) (lf 32437673615379) (lf 32437673615379)) (lf 846777897163456660) (lf 68725987057741) (lf 3522881)) (node (lf 88521223381137) (lf 139101174472885) (lf 57731273269289) (lf 3473789)))) (node (node (node (node (lf 1335431) (lf 13422878792) (lf 1335431) (lf 1335431)) (lf 93469629776035) (lf 106115691405495) (lf 7449960547)) (node (node (lf 1433745) (lf 17047027752) (lf 1433745) (lf 1433745)) (lf 10920940892388331929608) (lf 98531217785703672605851654) (lf 1684411688424226870)) (node (node (lf 7822230218758660702340) (lf 138551351017536) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 3288719405) (lf 5839167571) (lf 3211553)) (node (node (lf 88521223397525) (lf 2081016) (lf 88521223397525) (lf 88521223397525)) (lf 101717107974297) (lf 9298167940976811344076) (lf 3539285))) (node (node (node (lf 11074084997) (lf 85772107743256) (lf 11074084997) (lf 11074084997)) (lf 55528894275589) (lf 7084410014100092207262) (lf 68726792429613)) (node (node (lf 11879456909) (lf 12080144436) (lf 11879456909) (lf 11879456909)) (lf 58827831877675) (lf 1044945627757707400) (lf 17114710206)) (node (node (lf 118209782145171) (lf 16913031292) (lf 118209782145171) (lf 118209782145171)) (lf 106114751783085) (lf 1761478) (lf 3195179)) (node (lf 10805829787) (lf 136901614182553) (lf 7181492323) (lf 3457383))) (node (node (node (lf 22541666230281) (lf 16644243480) (lf 22541666230281) (lf 22541666230281)) (lf 8412526040113556504708) (lf 869299194305118368) (lf 7449944145)) (node (node (lf 10403094675) (lf 116560447045686) (lf 10403094675) (lf 10403094675)) (lf 11068532857727317475340) (lf 6241755149) (lf 3482023)) (node (node (lf 101715094462601) (lf 2031695) (lf 101715094462601) (lf 101715094462601)) (lf 3691405347) (lf 6241869851) (lf 3424567)) (node (lf 53330676293661) (lf 104466155389082) (lf 128108608413863) (lf 3473779))) (node (node (node (lf 42334217707533) (lf 94569274638376) (lf 42334217707533) (lf 42334217707533)) (lf 127005875314855) (lf 55531042086981) (lf 679987)) (node (node (lf 46732801187861) (lf 125356808634426) (lf 46732801187861) (lf 46732801187861)) (lf 4228243495) (lf 1695943) (lf 3293455)) (node (node (lf 102815008792731) (lf 16644751446) (lf 102815008792731) (lf 102815008792731)) (lf 11437260579116744491030) (lf 51132995575837) (lf 3211591)) (node (lf 123705863938193) (lf 103915996946589) (lf 7047028777) (lf 10200743943)))) (node (node (node (node (lf 873787397950718084) (lf 14362001415) (lf 873787397950718084) (lf 873787397950718084)) (lf 29140078338083) (lf 106115691372719) (lf 7315742821)) (node (node (lf 1695903) (lf 109962706092076) (lf 1695903) (lf 1695903)) (lf 97318121824393) (lf 8486466157489704943750) (lf 8389615707)) (node (node (lf 30238650343447) (lf 14227767363) (lf 30238650343447) (lf 30238650343447)) (lf 35737416605737) (lf 5839151123) (lf 3178789)) (node (lf 8117288054694580748428) (lf 101717107875993) (lf 6510321697) (lf 3211615))) (node (node (node (lf 13221798021) (lf 100065759117336) (lf 13221798021) (lf 13221798021)) (lf 99517145063587) (lf 1441187619047604256) (lf 139104127393965)) (node (node (lf 14026940553) (lf 116560312827956) (lf 14026940553) (lf 14026940553)) (lf 10994736874783114616866) (lf 12175328519692063703106) (lf 3162371)) (node (node (lf 7896026205551422750854) (lf 117661166649416) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106114751766673) (lf 14430027926) (lf 3440941)) (node (lf 12819095707) (lf 9150418326558640242840) (lf 13134568226422340206628) (lf 3244399))) (node (node (node (lf 84122371432581) (lf 98966515908636) (lf 84122371432581) (lf 84122371432581)) (lf 56627600613411) (lf 565315) (lf 1657385143260282928)) (node (node (lf 15944596496403) (lf 126456051843126) (lf 15944596496403) (lf 15944596496403)) (lf 6936768500368374268044) (lf 14832771277) (lf 3383707)) (node (node (lf 828750302635278484) (lf 2080847) (lf 828750302635278484) (lf 828750302635278484)) (lf 1482805) (lf 1810525) (lf 3440955)) (node (lf 87046200935750735069642768) (lf 139101174472891) (lf 127558852591782) (lf 3342711))) (node (node (node (lf 9887797121270329483268) (lf 105564391079976) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 127005875364007) (lf 117111747322053) (lf 2040021)) (node (node (lf 99516071190675) (lf 17047175226) (lf 99516071190675) (lf 99516071190675)) (lf 11879702695) (lf 6510223437) (lf 3178773)) (node (node (lf 120409073901723) (lf 126458870415456) (lf 120409073901723) (lf 120409073901723)) (lf 11437512784544503480342) (lf 139103322218715) (lf 3195211)) (node (lf 123708011454617) (lf 9298023808194401697948) (lf 136904835915977) (lf 11275395112))))) (node (node (node (node (node (lf 548899) (lf 12214919222) (lf 548899) (lf 548899)) (lf 3422855203) (lf 35738356244527) (lf 128108474212521)) (node (node (lf 112711552835717) (lf 116559507521576) (lf 112711552835717) (lf 112711552835717)) (lf 1384489) (lf 125907571875973) (lf 1876181)) (node (node (lf 99516339658901) (lf 13893107776) (lf 99516339658901) (lf 99516339658901)) (lf 16040452267) (lf 123709085556937) (lf 3277083)) (node (node (lf 981886983952621714) (lf 16644866148) (lf 981886983952621714) (lf 981886983952621714)) (lf 104465954168998) (lf 139103322218709) (lf 3457357))) (node (node (node (lf 2483134469) (lf 15301927012) (lf 2483134469) (lf 2483134469)) (lf 55528357437477) (lf 105015911309487) (lf 8389501029)) (node (node (lf 2214731785) (lf 126455380754476) (lf 2214731785) (lf 2214731785)) (lf 8560081976655523119240) (lf 4899512329) (lf 1711436586065690716)) (node (node (lf 84023517438318590189256710) (lf 15033983072) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3288702993) (lf 6241820693) (lf 3309863)) (node (lf 2214846491) (lf 136902151184565) (lf 123709823778976) (lf 3375461))) (node (node (node (lf 581639) (lf 109961363914776) (lf 581639) (lf 581639)) (lf 95119098552453) (lf 175926222913568) (lf 7449927727)) (node (node (lf 1204243) (lf 16644472884) (lf 1204243) (lf 1204243)) (lf 102266259734699) (lf 1679437) (lf 3260675)) (node (node (lf 1677893641) (lf 138551887888456) (lf 1677893641) (lf 1677893641)) (lf 864788446912512144) (lf 6510272537) (lf 3391797)) (node (lf 35736342749213) (lf 11585104751532957843482) (lf 1892455) (lf 3408241))) (node (node (node (lf 110512261111941) (lf 116558702215196) (lf 110512261111941) (lf 110512261111941)) (lf 88858040197222780681601030) (lf 1630403) (lf 974931)) (node (node (lf 46732801122323) (lf 12482797626) (lf 46732801122323) (lf 46732801122323)) (lf 8707709976289488437388) (lf 14832738445) (lf 3178765)) (node (node (lf 32437673631771) (lf 126458065109076) (lf 32437673631771) (lf 32437673631771)) (lf 1387137825643986964) (lf 68725718605853) (lf 3408193)) (node (lf 106113677910169) (lf 139100906021021) (lf 57731273498665) (lf 3391869)))) (node (node (node (node (lf 1335429) (lf 12886007872) (lf 1335429) (lf 1335429)) (lf 11208532131) (lf 34638576148527) (lf 1049465172316979368)) (node (node (lf 9961593105864873607174) (lf 126455112319016) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 10920688686960707141640) (lf 1630279) (lf 7986798679)) (node (node (lf 117110136316053) (lf 125357211287616) (lf 117110136316053) (lf 117110136316053)) (lf 8781505959783715651750) (lf 1008921229322191048) (lf 3490077)) (node (node (lf 51129237069845) (lf 138553901154406) (lf 51129237069845) (lf 51129237069845)) (lf 104465886920854) (lf 139103322218653) (lf 3424597))) (node (node (node (lf 4630814725) (lf 16912539772) (lf 4630814725) (lf 4630814725)) (lf 29140078338053) (lf 140200551866527) (lf 8389500973)) (node (node (lf 5436088337) (lf 100067638165556) (lf 5436088337) (lf 5436088337)) (lf 1400875) (lf 128106595147913) (lf 208915598770268)) (node (node (lf 100615985504407) (lf 2031683) (lf 100615985504407) (lf 100615985504407)) (lf 4362477585) (lf 120960574849172) (lf 3424553)) (node (lf 4228112411) (lf 106115288604825) (lf 6913040483) (lf 3539301))) (node (node (node (lf 1630343) (lf 123155503644696) (lf 1630343) (lf 1630343)) (lf 99517413499013) (lf 106115691389089) (lf 131407076245678)) (node (node (lf 1812127763) (lf 105565330604086) (lf 1812127763) (lf 1812127763)) (lf 11068262641749675245580) (lf 7315497029) (lf 3350935)) (node (node (lf 84122774184073) (lf 14362001487) (lf 84122774184073) (lf 84122774184073)) (lf 3557187619) (lf 5704851481) (lf 3522869)) (node (lf 35736342732825) (lf 104466222637210) (lf 108203214755541699262988326) (lf 3539313))) (node (node (node (lf 110512261243017) (lf 16644276252) (lf 110512261243017) (lf 110512261243017)) (lf 127004935774371) (lf 55531042054213) (lf 1007667)) (node (node (lf 46732801155093) (lf 116560715481146) (lf 46732801155093) (lf 46732801155093)) (lf 3154468903) (lf 778319) (lf 3211535)) (node (node (lf 10404368998033204142098) (lf 123159664394326) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1499191) (lf 53332555702301) (lf 3547567)) (node (lf 106113677893785) (lf 106115557073053) (lf 7047258185) (lf 3506557)))) (node (node (node (node (lf 1335443) (lf 1695879) (lf 1335443) (lf 1335443)) (lf 1351717) (lf 106115691405487) (lf 8255299691)) (node (node (lf 1302663) (lf 98967589650476) (lf 1302663) (lf 1302663)) (lf 10920940892388331913224) (lf 127008023060679) (lf 16712016057)) (node (node (lf 7822230220957683957892) (lf 17047224384) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 35737416622121) (lf 6107603027) (lf 3244321)) (node (node (lf 121506572230805) (lf 17047715964) (lf 121506572230805) (lf 121506572230805)) (lf 106115288719529) (lf 12913153249393756454942) (lf 3359063))) (node (node (node (lf 13221568645) (lf 92369177608216) (lf 13221568645) (lf 13221568645)) (lf 88253503491431971867082756) (lf 9371810785588483047582) (lf 59930162339885)) (node (node (lf 14026940557) (lf 13087703092) (lf 14026940557) (lf 14026940557)) (lf 32438747488291) (lf 1044949476249747592) (lf 2089150)) (node (node (lf 118209782210711) (lf 2080835) (lf 118209782210711) (lf 118209782210711)) (lf 106114751783081) (lf 1761430) (lf 3244331)) (node (lf 10805829783) (lf 7084382990303170461848) (lf 1876069) (lf 3539303))) (node (node (node (lf 40134926016521) (lf 138548666662936) (lf 40134926016521) (lf 40134926016521)) (lf 8412526040113757855876) (lf 869299194305052832) (lf 1657385143260479568)) (node (node (lf 10403111059) (lf 117659958689846) (lf 10403111059) (lf 10403111059)) (lf 11068532859376786243596) (lf 7315496973) (lf 3490053)) (node (node (lf 88520954912905) (lf 2031823) (lf 88520954912905) (lf 88520954912905)) (lf 3691405331) (lf 6376087579) (lf 3522871)) (node (lf 35736342700049) (lf 106115557187765) (lf 131407143297191) (lf 3539315))) (node (node (node (lf 24740957888517) (lf 98967321215016) (lf 24740957888517) (lf 24740957888517)) (lf 100617059360931) (lf 55531042021381) (lf 13651140118577370775602)) (node (node (lf 46732801122309) (lf 126456320278586) (lf 46732801122309) (lf 46732801122309)) (lf 7449468967) (lf 1958095) (lf 3326223)) (node (node (lf 102814874558611) (lf 138552827412566) (lf 102814874558611) (lf 102814874558611)) (lf 11437512784544503578662) (lf 68725718556701) (lf 3227975)) (node (lf 123708011454621) (lf 139100905971885) (lf 136904835916005) (lf 10201653272)))) (node (node (node (node (lf 1089541) (lf 14362402902) (lf 1089541) (lf 1089541)) (lf 55528357404707) (lf 106115691372703) (lf 8389501035)) (node (node (lf 927837191354318982) (lf 116559775957036) (lf 927837191354318982) (lf 927837191354318982)) (lf 128104984289417) (lf 1646665) (lf 8389615675)) (node (node (lf 47832447000599) (lf 14228676692) (lf 47832447000599) (lf 47832447000599)) (lf 26941055115281) (lf 1744981) (lf 3227941)) (node (lf 8117414157133615939732) (lf 136901614297257) (lf 6510223393) (lf 3277151))) (node (node (node (lf 7231862348606289805445) (lf 102264782405656) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125905424130211) (lf 175926223028272) (lf 138554371768524)) (node (node (lf 11879587985) (lf 117659824472116) (lf 11879587985) (lf 11879587985)) (lf 10994736881380318601250) (lf 1679555) (lf 3187075)) (node (node (lf 1253401) (lf 123158724870216) (lf 1253401) (lf 1253401)) (lf 106114751733905) (lf 6510272597) (lf 3457325)) (node (lf 12819095703) (lf 1531963) (lf 13134550210374361710628) (lf 3285391))) (node (node (node (lf 92918464454789) (lf 105563585773596) (lf 92918464454789) (lf 92918464454789)) (lf 30239724216359) (lf 581699) (lf 1657385142991847472)) (node (node (lf 29138736029715) (lf 16644489270) (lf 29138736029715) (lf 29138736029715)) (lf 8707709976289488486564) (lf 15906513101) (lf 3178761)) (node (node (lf 828746454143238280) (lf 2080975) (lf 828746454143238280) (lf 828746454143238280)) (lf 29140480991253) (lf 68725987057755) (lf 3277119)) (node (lf 87046201075363972919787536) (lf 103916399665325) (lf 130857387475110) (lf 3449251))) (node (node (node (lf 95117487743109) (lf 11274838056) (lf 95117487743109) (lf 95117487743109)) (lf 6715398561535624495238) (lf 125907840344261) (lf 2039989)) (node (node (lf 117108257235091) (lf 12885450816) (lf 117108257235091) (lf 117108257235091)) (lf 12819243183) (lf 6510223433) (lf 3227927)) (node (node (lf 120409073868947) (lf 16644833376) (lf 120409073868947) (lf 120409073868947)) (lf 93696104730988573316399126) (lf 123709890977949) (lf 3244363)) (node (lf 123708011454609) (lf 9298010295745849426076) (lf 136904835915945) (lf 11543085063))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12482723847) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 2886000675) (lf 35738356244511) (lf 136904835670185)) (node (node (lf 112711552966797) (lf 117659019165736) (lf 112711552966797) (lf 112711552966797)) (lf 26940786663461) (lf 8412670172896167502018) (lf 1876149)) (node (node (lf 117108525703317) (lf 116561118134336) (lf 117108525703317) (lf 117108525703317)) (lf 12819226791) (lf 114912724066449) (lf 3326235)) (node (node (lf 1286173) (lf 138553766936676) (lf 1286173) (lf 1286173)) (lf 104465954168982) (lf 123709890928797) (lf 3178833))) (node (node (node (lf 4630618117) (lf 2031623) (lf 4630618117) (lf 4630618117)) (lf 29139809902597) (lf 105015911309471) (lf 7315693645)) (node (node (lf 3288473609) (lf 16644407340) (lf 3288473609) (lf 3288473609)) (lf 8560118005452542083208) (lf 5436416009) (lf 208915598884972)) (node (node (lf 87421443301523) (lf 15301640259) (lf 87421443301523) (lf 87421443301523)) (lf 35737416572945) (lf 51132995510293) (lf 3326247)) (node (lf 2214846487) (lf 101716973658265) (lf 15101296800) (lf 3391845))) (node (node (node (lf 1122439) (lf 10201194520) (lf 1122439) (lf 1122439)) (lf 125905692598437) (lf 106115691421881) (lf 13503516619794991923246)) (node (node (lf 1543675923) (lf 138550545711156) (lf 1543675923) (lf 1543675923)) (lf 102266259726498) (lf 5436448837) (lf 3285391)) (node (node (lf 2214797321) (lf 17047289928) (lf 2214797321) (lf 2214797321)) (lf 864788446778294416) (lf 5839069209) (lf 3424565)) (node (lf 53328528793629) (lf 11585104749883086422042) (lf 108203214782563847118798918) (lf 3441009))) (node (node (node (lf 92919001391241) (lf 117658213859356) (lf 92919001391241) (lf 92919001391241)) (lf 88859811084653856798556166) (lf 1613893) (lf 974899)) (node (node (lf 29139004497941) (lf 109963645616186) (lf 29139004497941) (lf 29139004497941)) (lf 3288719399) (lf 8707854109071898083468) (lf 3195149)) (node (node (lf 32437539397651) (lf 16644735060) (lf 32437539397651) (lf 32437539397651)) (lf 169328347742228) (lf 68725987057749) (lf 3440961)) (node (lf 123705863954585) (lf 106115557138605) (lf 7047274569) (lf 3416479)))) (node (node (node (node (lf 1597573) (lf 1597575) (lf 1597573) (lf 1597573)) (lf 11476967587) (lf 34638576148511) (lf 1117020815994978472)) (node (node (lf 1187975) (lf 16644374568) (lf 1187975) (lf 1187975)) (lf 10920940892388331929636) (lf 56630687899719) (lf 7986798647)) (node (node (lf 99516339626117) (lf 126456722931776) (lf 99516339626117) (lf 99516339626117)) (lf 1450033) (lf 941365585509941392) (lf 3522845)) (node (node (lf 10478164982626875818004) (lf 17047535718) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 106115288719541) (lf 121510330736797) (lf 3473749))) (node (node (node (lf 78582687194285503361908741) (lf 2080775) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 55528894341157) (lf 140200551833775) (lf 7315497005)) (node (node (lf 82209907429036952849055752) (lf 102266661453876) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 32438747504683) (lf 936859236700815496) (lf 139104060407996)) (node (node (lf 118208171548823) (lf 2031811) (lf 118208171548823) (lf 118208171548823)) (lf 91880723694654925561987088) (lf 1761367) (lf 3457321)) (node (lf 4228112407) (lf 136902151184553) (lf 7181475939) (lf 3359079))) (node (node (node (lf 1122313) (lf 125354526933016) (lf 1122313) (lf 1122313)) (lf 125905692565637) (lf 7121298999747529801888) (lf 139654017433774)) (node (node (lf 82814444134824463330082835) (lf 13087719478) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11068532859376786292772) (lf 5167947789) (lf 3416479)) (node (node (lf 101715094462613) (lf 15033172047) (lf 101715094462613) (lf 101715094462613)) (lf 3557187603) (lf 6510157849) (lf 3359031)) (node (lf 53328528777241) (lf 855787295844155546) (lf 131407277777095) (lf 3359091))) (node (node (node (lf 1155085) (lf 138548935098396) (lf 1155085) (lf 1155085)) (lf 100617059377319) (lf 46734143692805) (lf 811091)) (node (node (lf 29139004465157) (lf 117660227125306) (lf 29139004465157) (lf 29139004465157)) (lf 4228243499) (lf 909391) (lf 3244303)) (node (node (lf 10404369013426501156891) (lf 125358687682646) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 34638307581975) (lf 68725987057693) (lf 3178821)) (node (lf 123705863938201) (lf 139101174472877) (lf 7047258153) (lf 3539325)))) (node (node (node (node (lf 1597587) (lf 14227767303) (lf 1597587) (lf 1597587)) (lf 29139809902627) (lf 106115691405471) (lf 7449960491)) (node (node (lf 1433735) (lf 100067101294636) (lf 1433735) (lf 1433735)) (lf 92919941079177) (lf 7896134315035445444742) (lf 16712007864)) (node (node (lf 1237015) (lf 13422362691) (lf 1237015) (lf 1237015)) (lf 3288719401) (lf 5704933395) (lf 3277089)) (node (lf 121508719730837) (lf 106115288719513) (lf 1843297) (lf 3408215))) (node (node (node (lf 11074183301) (lf 94568200896536) (lf 11074183301) (lf 11074183301)) (lf 88255274378863047984037892) (lf 1581121) (lf 68726792233005)) (node (node (lf 10805715081) (lf 109963242962996) (lf 10805715081) (lf 10805715081)) (lf 58827831894059) (lf 1044949476249731208) (lf 17114710206)) (node (node (lf 6715326495144419672198) (lf 2080963) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106114751766697) (lf 14430027926) (lf 3309867)) (node (lf 12819112095) (lf 9150449853405433594024) (lf 59930162274341) (lf 3162479))) (node (node (node (lf 40134926082057) (lf 17046896664) (lf 40134926082057) (lf 40134926082057)) (lf 1368103) (lf 869299194036617376) (lf 1657385143260479536)) (node (node (lf 84672462880915) (lf 123157516910646) (lf 84672462880915) (lf 84672462880915)) (lf 103915460059277) (lf 100344827939109294114897932) (lf 3514795)) (node (node (lf 101715094446217) (lf 16912449615) (lf 101715094446217) (lf 101715094446217)) (lf 3959840803) (lf 14832853147) (lf 3359035)) (node (lf 53330676293657) (lf 106115557187757) (lf 130857454854342) (lf 3228023))) (node (node (node (lf 42334217805837) (lf 100066832859176) (lf 42334217805837) (lf 42334217805837)) (lf 127005338427555) (lf 97926090784102505085681668) (lf 2072825)) (node (node (lf 83418980732527781374738436) (lf 16644522042) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7449600047) (lf 1712209) (lf 3457297)) (node (node (lf 120409073885339) (lf 17047404630) (lf 120409073885339) (lf 120409073885339)) (lf 11437512784544503578646) (lf 68725718491165) (lf 3342663)) (node (lf 106113677861009) (lf 139100905906333) (lf 128108608659657) (lf 10470088732)))) (node (node (node (node (lf 872488965) (lf 15033171975) (lf 872488965) (lf 872488965)) (lf 55528894275619) (lf 140200686117047) (lf 68726792478821)) (node (node (lf 1187857) (lf 117659287601196) (lf 1187857) (lf 1187857)) (lf 128105521160329) (lf 40136939708425) (lf 8255266875)) (node (node (lf 30238650327059) (lf 14362001475) (lf 30238650327059) (lf 30238650327059)) (lf 3288703017) (lf 51132995624981) (lf 3309861)) (node (lf 8117414157133615939724) (lf 136901614297241) (lf 12986944728738600452128) (lf 3318163))) (node (node (node (lf 73735) (lf 105563317338136) (lf 73735) (lf 73735)) (lf 99517413499043) (lf 175926223028256) (lf 1957999)) (node (node (lf 14027071633) (lf 123157382692916) (lf 14027071633) (lf 14027071633)) (lf 102816082665643) (lf 1794253) (lf 3195139)) (node (node (lf 18143619768341) (lf 125357748158536) (lf 18143619768341) (lf 18143619768341)) (lf 864788446912544936) (lf 5839167561) (lf 3522861)) (node (lf 855771900802187414) (lf 11584834533905444192282) (lf 13134568224772871192612) (lf 3309935))) (node (node (node (lf 110510650499205) (lf 13087506460) (lf 110510650499205) (lf 110510650499205)) (lf 56628540153895) (lf 680003) (lf 1657384043480219696)) (node (node (lf 46730922074131) (lf 138550679928886) (lf 46730922074131) (lf 46730922074131)) (lf 8707655931444491223180) (lf 14832738501) (lf 3211529)) (node (node (lf 828750302635278472) (lf 117661971955796) (lf 828750302635278472) (lf 828750302635278472)) (lf 169328347856932) (lf 53332555816989) (lf 3326271)) (node (lf 88521357631641) (lf 103916399665309) (lf 1908841) (lf 3187075))) (node (node (node (lf 95118293082253) (lf 13087604776) (lf 95118293082253) (lf 95118293082253)) (lf 8486285992611741450374) (lf 112713432342661) (lf 2072805)) (node (node (lf 99516339626131) (lf 13087801408) (lf 99516339626131) (lf 99516339626131)) (lf 16040468655) (lf 5436416017) (lf 3277079)) (node (node (lf 837756402579759250) (lf 138553498501216) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015777091735) (lf 121510733455517) (lf 3260747)) (node (lf 1335331) (lf 9298023808193998979228) (lf 128108608430249) (lf 12080021511))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17224cbc3230879 0x6a131c2630c8a 0x2724ccc23b0492 0x1d020f1c1f303c6) (w 0x1d120f9c6eb0fbe 0x1a7435347418fce 0x267636887469337 0x12ec36087d90ef9)) (q (w 0x24c219499f800e 0x1b643b544338122 0x26861a483608ed7 0x1eaa4d1c34b06bd) (w 0x269e3a489a58f96 0x1b0c36049a98b76 0x1b0e37486c1800e 0x6440c7807b02ce))) (q (q (w 0x1afc3f086ec9357 0x5944d6c007011a 0x6440c7807502ce 0x26c63ee8766935f) (w 0x1d8c3a7c7f10e9d 0x26d63f887ae9367 0x16ec2e489b78f4a 0x1a3c2d6822504be)) (q (w 0x26ee3f387e49373 0x26fe21f89bd8eca 0xb94170820f058d 0x270602780c2841f) (w 0x16a24e1c34b06c1 0x1b5c3c849c583f2 0x27264ce87e8938f 0xd2c4e5c6ab06c2)))) (q (q (q (w 0x273e114835e939b 0x27460f481fd0139 0xd7a4e9c22f06bd 0x1b3437a49d58442) (w 0x1fc17246cd811a 0x275e2ad86a48deb 0x2724ecc7cf0ce9 0x15d435449db83f2)) (q (w 0x277e3f887e293bb 0x1f3e33a86a90f9e 0x1c024f0c41f0d69 0x1d32380c7450fce) (w 0x1f743a949e38db2 0x27960e684448ea7 0x279e0dc80d5026d 0x1d524f4c5f90bb1))) (q (q (w 0x4a41c347558db2 0x27b64dd87c493d7 0x1e824f7c7650889 0x26f422247a18f46) (w 0x27ce20086b493e3 0x12ec37687e10ef5 0x1fc43e149f5811a 0x27e63a7872893ef)) (q (w 0xeae1d583a7111d 0x27ee1d183a710f5 0x1ea24fec1fb02bd 0x204c4cc47a98fba) (w 0x252c04e49999232 0xeb448849ff9032 0xe9c4624a018766 0x247400d4a038766))))) (q (q (q (q (w 0x1cce3f08732923b 0x1d92502c0fd02b9 0x1d9421d4a078e82 0x1cea504c7a70d9e) (w 0x1c0a505c7470fba 0x12542ed47038fc2 0x283e2ba86aa941b 0x642508c5750d59)) (q (w 0x13642454a138ade 0x1ad226cc4b50966 0x26244798a158832 0x28663f387a6942f) (w 0xcd404e4a1b8f8a 0x1cf63e5873c943b 0x1b643874a1f8fd6 0x13c427984b48db3))) (q (q (w 0x288636987488e1f 0xbf4511c1b70139 0x9bc20d838a944b 0x1eac3e5878e944f) (w 0x105e20b809c8f1f 0x16f2514c34906e9 0x28b61b18a2b934e 0x28be23184650965)) (q (w 0x16b45164a318036 0x28ce20f86b2945b 0x1eac369874906c9 0x28de1a48362946b) (w 0x12d4259847b0a21 0x28ee3e587ea9473 0x287e16a8a1f0d4d 0x28f63c687dd0e15)))) (q (q (q (w 0x1aa251cca3909b1 0x1aa251fc5290cd6 0x290e2ba8a418d3a 0x10ea522c4950a6d) (w 0x1b3c4f74a478806 0x12d423e85108d9f 0x1d124f7c70f0966 0x1d161b386cf8d9e)) (q (w 0xa9a524c6b51301 0x10c41c34a4b84e6 0x1b4c3a48366949b 0x8f41534a4f8f56) (w 0x294e181809c94a3 0xb7252ac4010799 0xecc34b4a578582 0x296e303869694b3))) (q (q (w 0x1eba52ec26f0139 0x83415547af93ee 0x108c04e49f78552 0x29862298a5f8842) (w 0x1102531c5050b55 0x184415e4a658802 0x1ab2533c2cd05aa 0xecc52d4a698c66)) (q (w 0x9bc212838294d7 0x29be21583ca94db 0x2642538c429070d 0xcc404e4a738d06) (w 0xf440db8a5294eb 0xf2a0d9c1b3079a 0x1142529c2bf082a 0x105420b4a77866a)))))) (q (q (q (q (q (w 0x29e616083d0882f 0x1b6e36d87570785 0xa8253dc17307a1 0x10b404e4a7d8472) (w 0xd2c1b24a7f8856 0x79c0db8a489503 0x1c3636b870c836f 0xf32524c4250795)) (q (w 0x100c1e14a8387ba 0x1dec25d4a8586a2 0x2a1e50d865e8ef7 0x2922544c17501ad) (w 0x109c1e64a49857e 0x2926524809d02e6 0xf2a545c66d0d51 0xcdc53e4a8d8582))) (q (q (w 0x1fa43c88a3e951f 0x1d1c3a586d10dae 0x1e363ee878c8daf 0x100c35489bd0881) (w 0xbfc15447918d3a 0x8a44c24a3f8612 0x269c1af4a91918a 0x19b454ac5bd1527)) (q (w 0xc141e54a978cd2 0x1fa254cc64f0616 0x27243534a9b8fba 0x2a7e1a58365153b) (w 0x2a8624d85ff092d 0xcb4551c5010cbd 0x2a9e2d685ba954b 0x12ea554c1311489)))) (q (q (q (w 0x27235ec6bd0ef2 0x14ca3bcc0bd05fe 0x4c429a4aab892a 0x2abe13985da955b) (w 0x1d5a558c6d706c1 0x70421f49df93be 0x2ad6096809c9567 0x1bea55bc12f0a69)) (q (w 0x1c07b86bb0fbe 0x1bc43de875c81ef 0x115a37dc08d0822 0x2ae60fb833d075a) (w 0x2aee06985570301 0x946128800d04a9 0xd9a12ac7f10f29 0x27c4353479581da))) (q (q (w 0x17ac1484abd83ae 0x97c1474abf84be 0x19a43534ac18bca 0x1f94562c5bb1587) (w 0x10c1bc47a78f4e 0x26f421e47e58082 0x2b1e34e84030d4e 0x8a445285fd10e5)) (q (w 0x16e42e085ad045e 0x18b456348a58bbe 0x97c1ba4ac98646 0x17dc2ed4acb8d1e) (w 0x4c41c44acd892a 0x79e0f389da959f 0x16ea4edc34b13a9 0x1eac568c6ab0cd2))))) (q (q (q (q (w 0x1d2436886d30fd2 0x84416346d18e8e 0x10341ba42c78602 0x1b1c3bf4ad384ba) (w 0x88c14a46c78976 0x1dfe13583848447 0xe1a0a8c1510541 0x111256ac1310736)) (q (w 0x17b42e04ad78646 0x4c429b4ad988da 0x2b762d685b895b7 0x170456fca190e55) (w 0x1df63be84ba95c3 0x1cb24d8c9b10e59 0x26c414a472d8fba 0x2b8e13983849363))) (q (q (w 0x1baa17cc2f90589 0x2b9604687870fbe 0xb8a369c6d30e5d 0x1d4c5654ae7810e) (w 0x1bb40464ae98ece 0x2bae31286a68ddb 0x1a943d5ca3b0f55 0x2bb63d585b89477)) (q (w 0x7cc0464aef8d4e 0xccc04e41f3865e 0x123c2e6432f8676 0x2bce0f8841695e3) (w 0x2bd608e869106ed 0x1a9c57bc9ed0cbd 0x1cbe510872e95f3 0x28da510c46d15b9)))) (q (q (q (w 0x4644d64add8452 0xd241af4afb8236 0x2bfe03684b295fb 0x1eac2dd4b018c0e) (w 0x19b433886ab1607 0xe1c1838a22960b 0x161c2964a238712 0x2c261a48378960f)) (q (w 0x1e9a585c6771325 0x2b7c2dd47a78fce 0x2b7e2d685e51582 0xed634b867d0769) (w 0x2622586c2570719 0x17bc14a4b0f8cf2 0x152c4b54b118452 0x26cc21f4b138cf6))) (q (q (w 0xd843808148962b 0x1c063c184ba8293 0x23223c1c3a106d5 0xcdc2284b178cfa) (w 0x263c34788e09633 0x289e1ca8a269637 0xd8a370c7d90dc1 0x1b41544b1d8cda)) (q (w 0x241c33d8910963f 0x159c3564b218a7a 0x1dc63ec87709647 0x2c963ef86bb000d) (w 0x672590cb211215 0xb041094b2782ea 0x8e416082da9653 0x2cb608b85349657))))))) (q (q (q (q (q (q (w 0x1aa2597c4290d69 0x14ea3a3c7471536 0xd8229dc049009a 0x1fa435447478e8e) (w 0x9c432485d89537 0x2cce27e865e9663 0x30a59ac62d0d59 0x297c35a4b3780ce)) (q (w 0x2cee06c83609673 0x16a259ec13102bd 0x10c404e4b3f8a16 0xcf450e4b41885e) (w 0x2d0e1a489d4943b 0x2d1611782211115 0x2d1e58286d106bd 0x2d2620e841b0139))) (q (q (w 0x4525a5c1bd0139 0x4b452e4b4d806e 0x14d252ec387070a 0x1d344d04b4f8256) (w 0x1cbc147474d8eda 0xeb422c4b5186c6 0x122e231848a96a7 0xf325aac07f0331)) (q (w 0xd245654b578aae 0x2d6e271859296b3 0x1bc25aec2291145 0x257420b46f18f7a) (w 0x20542614b5f8832 0x3cc3a3480f901e 0x1bac3ef87108e8f 0x18fc35c4711811a)))) (q (q (q (w 0x2d8620c86b6902b 0x213a524c3e11491 0x5825b1c8350452 0x25745a44b6580da) (w 0xe0a5b3c41f1062 0x2741c1c0490096 0x138c27282e096d3 0x4d609a838689cb)) (q (w 0x2720dfc12d037d 0xafc1e54b6b8616 0x27663f889d896db 0x2725b7c1750799) (w 0x1f7c38d4b718672 0x1aee00382370d76 0x16ea5b9c133070d 0x2f45124b758ce2))) (q (q (w 0x1d5e3f88756944b 0xa825bbc1570185 0x1afc0034b7980ba 0xd3411386c08d7f) (w 0x15d43a34b7b869e 0x1bc6378808c8e8f 0x175a57fc49515fd 0x107c22b4b7d892a)) (q (w 0x2e062d685c896ff 0x2aea4f3c04913cd 0x119424c4195832a 0x125e23284968933) (w 0x193a24dc4650935 0x13d4325464f89ea 0x122623184888c97 0xa0a243c463090d))))) (q (q (q (q (w 0x12c13e42838096 0x193627a864c84fb 0xa0213fc04b04fd 0x12409b42818096) (w 0x4ee024813a826f 0x143209cc0490271 0x13c4288450d89e2 0x13c6278850e8a23)) (q (w 0x1ae2287c4f50ef1 0x10409247798852 0x140e2748502824b 0x124a248c0450921) (w 0xfc02c4493808a 0x11de22d847680b3 0x191a276c4ed0b29 0x116c23c459589de))) (q (q (w 0x99e021826688f3 0x9a2132c04304c9 0xec44fe42698086 0x27f62328aa08c8f) (w 0x26e2131c68f04c5 0x28bc26c49b98bca 0x26e04d81b289b3 0x2bea0d9c4f51531)) (q (w 0xe6c52e4a998082 0x28be5178a3894bb 0x1a365c6cb000d 0x1b2400346c58d8a) (w 0xbe36a802e800f 0x232364c6ef0119 0x1bcc04646d58dd6 0x2be37b80ae811b)))) (q (q (q (w 0x82a067c6f9019d 0x1e0425d420b8e32 0x135e3c284d68977 0x19d2375c7d10ce9) (w 0x1f4c33a46ef8faa 0x1bce3ed86928ceb 0x33a349c7d70d25 0x1fc410540cf8fe2)) (q (w 0x1bde3e587b28417 0x2ba37cc7cb0f91 0x1f2c26b40af8f96 0xbe3d1802e89af) (w 0x1baa38cc7e70eb1 0x1db439f46eb8fba 0x1cc63b687308e7f 0x1b523acc7df0f6d))) (q (q (w 0x1f8437346d58fbe 0x1afe3f086be8dcf 0x1dd23b6c7e10ef5 0x1f6437e47758fb2) (w 0x1c763ec871c8dfb 0x1a4a391c7d90e45 0x1ef436246938fb2 0x1b8e3cf86e28d8b)) (q (w 0x232003c79f000d 0x1e7c25d408d8f3e 0x1c1e3b087068977 0x1ce2393c7610e4d) (w 0x1d843af47398ec2 0x1b2e3b086ca8ebf 0x6a231c4630035 0x119400d44bd897a)))))) (q (q (q (q (q (w 0x1306260801a88cb 0x6a3b0c9190035 0x24dc00d477b90fe 0x1e16494801a8f03) (w 0x6a3cfc85f0035 0x22d400d47a39242 0x1ede47f801a8f67 0x6a3dec8cf0035)) (q (w 0x210c00d47c9925e 0x1f46499801a8f97 0x130a00dc9250035 0x3c2614017802e) (w 0x6600c84c2801f 0x124a248c45d0921 0x13ac248445d88ba 0x1176275845c8923))) (q (q (w 0x125a249c4f30931 0x13cc24d449789e6 0x119602684648933 0x1d8224dc4f313f9) (w 0x1fec3bd44c39026 0x13ce418878089d7 0x1e7a3b0c8250f09 0x20743d1477b8fee)) (q (w 0x1e1640c891c8f03 0x1eda3cfc8010f65 0x20143de47a3901a 0x1ede41487c88f67) (w 0x1f423dec7f50f95 0x208400d47c9905a 0x26e04a809a8037 0x2d5a3e5c69d153d)))) (q (q (q (w 0x27bc51747d187c2 0x1df431882368fa7 0x8de59286c10e36 0xb0400780170f09) (w 0x5f4260471b9296 0x1f561a4837682fb 0x15942bb86990ef9 0xf3a3ebc6ad0d4e)) (q (w 0x1f6620b809d02e6 0x1f6e093817901ad 0x27623eec6251115 0x16bc4ec47df8b62) (w 0xccc19d87d88fc3 0x17406147e787ae 0x1fde21483ca8fe3 0xf3e0b98427079d))) (q (q (w 0x109e1a6834f0d81 0xd8440cc7410ea1 0x27240ec3490faa 0x1f6c0ac8a6d00ce) (w 0xa823edc0fd0252 0x109404e80670672 0x9ac1c48385025a 0xf8437a48218472)) (q (w 0xc6430e89f48deb 0xf8403f82da9087 0x6e406a813a90bf 0x220c43e89ac90ff) (w 0xd060488340916b 0x233e4a186771289 0x23fe33b867d118d 0x197a48cc3230cbd))))) (q (q (q (q (w 0x5c3db491d863e 0x27cc57a49218032 0x6400b877a924b 0x24a624a84ae8ef7) (w 0xaea497c31b0879 0x2b62499c0070e6e 0xca421e49378c52 0x27be07683609297)) (q (w 0x3fe08780ff0f6d 0x1e8a087c6831189 0x27f600c8017001e 0x1c618e807105a9) (w 0x33a517c6b51155 0xa4208cc5170232 0x17cc14a4a3980a2 0x18643574a6d80ae))) (q (q (w 0x2a8640c8362953f 0x2982490c00f1241 0x2612530c4590676 0x17ec2ec4abb8cfe) (w 0x2d5e27b865e95f7 0xdca5c1c679130d 0x176c29b8257022e 0x25a25c2c5fb092a)) (q (w 0x15044ba4b878a96 0x2e2e2fd86969713 0x16f25c6c63f0cad 0xbfc3264b8f88da) (w 0x2e4620f86b308ae 0x2e4e07280f5133d 0x195a5cac4670b79 0xc243264b979436)))) (q (q (q (w 0x8942dd4b998ba2 0x2e764d285ba9737 0x2e7e2d685e50b75 0x1d225d0c2210e89) (w 0x1b3c4e146f78dee 0x2e8e39782948d9f 0x2d725c6cb8d0d65 0x3c3bd4b5d8442)) (q (w 0x241648289fc8ef7 0x27f62fd85ad11e9 0x1164229841d065d 0x20525d3c399174b) (w 0x10f432b8ba98802 0x2eb6503835e9757 0x2ebe04c80910689 0x2ec614782570bb1))) (q (q (w 0x186e30d85af0b75 0x23745d9c9e11325 0x2ede3918268976b 0x27ba5dcc5f31665) (w 0x81c1e34bbb8696 0x2e961f78ba4840f 0x223a5dec24d06d5 0x2f064488bbf8cee)) (q (w 0x186c2e084730ed9 0x117c23089d89787 0xc54202843c978b 0xd5c3ef8478978f) (w 0x1c0435e86cb0ede 0x13a4277865c88f3 0x1bb4321877c8fbf 0x10fa321c6bf0d82)))))))) (q (q (q (q (q (q (q (w 0x10045864bc983a6 0x86610c85ba961b 0x1aca5e5c4270ef9 0x95c2e44bcd8802) (w 0xc7618e8294979f 0x6400780170f91 0x2b94281495992b2 0x2b9632b865f05ea)) (q (w 0xe3c5e8c41f070d 0x2f0c313876c97a7 0x103c1bb4bc38c36 0x2f5e134829297ab) (w 0x2f6614a82010525 0xa525edc0830079 0x17325eec0510456 0x7543644bdf8922))) (q (q (w 0x146028822297c3 0x27d2111c6410b8d 0x2f8e4a889271046 0x1a9210cc5b10431) (w 0xf0a5f2c5710c56 0x75422241ab8356 0x1afa5f4c32717cf 0x2fb63768beb842e)) (q (w 0x15c40e482f713e9 0x111421e86990d36 0x2fbe5f486a70d5a 0x1bb25f8c2790bb1) (w 0x95c1c24bf38e66 0x2f525fbc28f17eb 0x2b4a5eac3510236 0x16bc2dc4ad386a2)))) (q (q (q (w 0x2fee0d283c297f3 0xa3a5fec9bb1481 0x10fa5ffc2f505d6 0x2e6a5fdc40717f6) (w 0x2fbc32b4c018b5e 0x12544b64bef8652 0x10343644c03927a 0x17ec4614c05881e)) (q (w 0x70c0c74c07916e 0x184c4ec41c382ca 0x279619489e48c27 0x2be2530c3e714c1) (w 0x1c02604c62d063e 0xf0c308816d0e0e 0x1c1e1e180cd0782 0x175c13ec30904f9))) (q (q (w 0x18cc5cd45d78bb6 0x302e4e48a409737 0x303635389c906bd 0x1952607c6250452) (w 0x1a9a608c6a713da 0x18cc609c9a50fd6 0x18fc2e34c159736 0x1d943f48bee982f)) (q (w 0x1d243a0899d0df2 0x2fbe31282290f2a 0x1ab260cc9ed0cad 0xd5435f4c1b93e2) (w 0x18a456f435386a6 0x267a60ec225063e 0xe2260fc5190a36 0x18846004c218726))))) (q (q (q (q (w 0xe1c13d8ab49803 0x2ad61cb8b49070a 0x4da611c5790b4d 0x269c3ca4c25836a) (w 0x1ec37386ec984f 0x6b60c78191035a 0x12ba5f6c22717d9 0x2e5c2dc4c2988ce)) (q (w 0x30ae10882c2972f 0x30aa616c23306c5 0x1dcc2484c2b8602 0x144c28b85cd0d7e) (w 0xc243594c2f8cca 0x30ce37c87689863 0x57c0ae81eb0229 0x6bc37f8124986b))) (q (q (w 0x1b161bc83750d8a 0x102c37fc1cb087d 0x30e637587e8986f 0x1ac24d8c9b10889) (w 0x29b260bc9b5182e 0x137c2e14c3b8652 0x30fe6198656987b 0x239a620c9d90e85)) (q (w 0x177c56c85bb13fa 0x310e076881c93fb 0x1ad4358830b0c99 0x311e18f8a6c988b) (w 0x1162624c9e111f5 0x31360f88c4b867a 0x1ad435884210c99 0x18362e2860c989f)))) (q (q (q (w 0x19323d7c7af0b8d 0x314635886b5085e 0x195a4e7c349139d 0x281c1b04c538c52) (w 0x31560e980f3088a 0x315e27e85f30cb9 0x2e7a2cfc1d30b3d 0xbbc37d4b9f8452)) (q (w 0x584068813a98b3 0x3176372807898b7 0x88414a4c5f8daa 0x14a42db86aa98c3) (w 0x278c3c587e306ca 0xe32377c6ef13b2 0x7dc0af478b84f2 0x312447144ad895a))) (q (q (w 0x19ec59188ec9893 0x1acc0e08a6498c7 0x23ec356855b0b56 0x195c32f863f09ee) (w 0x29963b387e90f8e 0x8a4632c67d115d 0x177c53287a90b76 0x16e2532c5ad0652)) (q (w 0x57a633c4af08ce 0x1a92634c1170382 0x17b457c4c6b8cda 0xec1534c6d8c4a) (w 0xdc1534035806a 0x2dec1b040318062 0x1a643534b7b86ce 0xc6442189f518df)))))) (q (q (q (q (q (w 0x31be30e8c6e98e3 0x31ce2f486450cb9 0x31d62f78229051d 0x8a42e08a971825) (w 0x181c29f88e6952f 0x31e606c816098ef 0x12ba5e7c63f179d 0x14cc4774c7b817e)) (q (w 0x181c63ec49318ee 0x318a63fc6971012 0x27f447887a90fd2 0x31fc43c822914ca) (w 0x1a5c33b88f90c4a 0x23d4624867911e6 0x18942368a9693fb 0x17f42fd887911ce))) (q (q (w 0x177c33c88f313fa 0x27f633b88f90d2e 0x23ca532c6250b75 0x17bc5f74c498cf2) (w 0x20f433c88f317df 0xe641cf887911c6 0x239447489fd073a 0x201e33b88f9100e)) (q (w 0x2a9a471caf70d59 0xd7a472c6250452 0x1d0450c88e996ea 0x18941148b110e56) (w 0x109c06e836093fb 0x2a9e37686c90d7e 0x109a57bc5870b4d 0x318e1b3835f01d6)))) (q (q (q (w 0x201c63fc67b11d9 0x320618f88e2900f 0x107c51985d10709 0x201e4038c649467) (w 0x320e19381d90889 0x2b643d689e3139d 0x19f445786250452 0x19e4479867b11da)) (q (w 0x201c465867711f2 0x321e31285c0990b 0x30dc20481d913e9 0xa3a644c43d088a) (w 0x1dac6444c8b8652 0x1f342ae856b0d32 0x323632f88e315f2 0xa1e1ba828706bd))) (q (q (w 0x1a9c268855d0ef9 0x1a6c3544c8f8d52 0x1a5a649c55d1923 0x15ac6384c958bfa) (w 0x1a5c2fe8c7c992f 0x19ec476849d1012 0x20f464288790766 0x31f453588e698fb)) (q (w 0x15743564c7d907a 0x32661148ade990b 0x303c3a486691739 0x23cc2f78229139e) (w 0x19f445783490cf2 0x201c465867711f2 0x23e25cecc7d10f2 0x31245ce86770c4a))))) (q (q (q (q (w 0x1d54143843c973b 0xa1e1a4876b13c6 0x10f263ec66d0d4d 0x18fc35b8c9b8802) (w 0x327e06d86c0993b 0x23925cbc625172d 0x3b46248add134e 0x232c5ce867711f2)) (q (w 0x17a46328c7f100e 0x153455588e69893 0x2e74477867b11da 0x23b2473cc4911ea) (w 0x2e74473867b0a82 0x97412c89ac91cf 0x15742b5876c91db 0x1e6e3cd84ec91eb))) (q (q (w 0x210a4d6c3af0d2d 0x312619688438c56 0x2e7663f85411739 0x21e2632c1f508b1) (w 0x31fa650c8e7135a 0x124c29988ef18ee 0x202465085fd0c0e 0x2daa473c8e710f2)) (q (w 0x1ac429a8433037a 0x2e7447788fb0d6a 0x201c475880911ce 0x201e0eb84448867) (w 0x1aa4356869b1085 0x1a6431186a69013 0x20242ae8c969087 0x86c55348098816)))) (q (q (q (w 0x1d8c404843e91cf 0x23ae3a8874f1376 0x2df2492c3491249 0x27213ecacd04fa) (w 0x17025b5c1f103c2 0x87c3604b7d8452 0xd7c33885bc973b 0x31fe070836098ef)) (q (w 0x87c11984270d7e 0xbac17385c8992f 0x328620486c885cf 0x572651c7230d91) (w 0x57a652c161036a 0x1112653c39b025a 0x32ae0e88ca9865a 0x23da525c39b1495))) (q (q (w 0x108435948f78866 0x1dbc23b4cad8c92 0x1594648476f964a 0x32461178b46964b) (w 0xe2a502c1291409 0x2d2404e8caf825a 0x32c61d6833d066a 0x1a9a659c66f0b71)) (q (w 0x1ac230fc6990c3e 0x34c2ac4cb589ea 0xc0c183821281a7 0xc1e431877a8607) (w 0x1d044dd8c6b06bd 0x8f423285da8ef7 0xbf45b848638496 0x3cc073884896e3))))))) (q (q (q (q (q (q (w 0xa8c05c82a698d7 0x2c865908908996f 0x222465cc53d110d 0x159c3544cbb910a) (w 0x32fe2e98492997b 0x1b22660c2790711 0x4e215bc77d056e 0x1ac15541398372)) (q (w 0x181c03682aa8373 0x19ec33e88ba9987 0x16b42f085c8998b 0x331e1f9836a8b93) (w 0x16ea664c9bb1485 0x1894665c5ad0bc2 0x113c1868b6a999b 0x241c191889c999f))) (q (q (w 0x334e270848a99a3 0x33563f487a90b7d 0xaaa66bc6071359 0x1a9266cc0650496) (w 0x18942b3865713da 0x35606a813899b7 0x12c209cc2730711 0xaaa66ec065090a)) (q (w 0xce402e8cdf848a 0x18946098ccc99c3 0x9bc217838499c7 0x124025838899cb) (w 0x1ebe3d7865499cf 0x1ac2674cb410d69 0x8bc1b24ceb8b9e 0x8bc51a8cca99db)))) (q (q (q (w 0x19343584a358c52 0x11442108b6a99df 0x6f41c24cf188b2 0x11c44cf4cf38712) (w 0x187c6474cf588d6 0x178c2d68af099ef 0x33e64dd86ac95e3 0x1144229833516d5)) (q (w 0xcf402e82aa99f7 0x2c661f78b1899fb 0x33fe11786291995 0x340613784250709) (w 0x261a24bc04d092d 0x17e42ed4d038c5a 0x9cc2ff8a0c9a0b 0x2de61228b78941b))) (q (q (w 0x1eda683c4130709 0xcf40dc4d098222 0x2b4055865a8373 0x342e56d89728157) (w 0x34362a7854310a6 0x343e2d685e30b75 0x13ca688c625152d 0x344e4ae8019002e)) (q (w 0x345623882330b79 0x244033813b02bd 0x345e4e486ac8277 0x207258acb151451) (w 0x8a454a4d198806 0x1cbc1af4d1b8692 0x3b455083788e5f 0x17a46454aa18692))))) (q (q (q (q (w 0x1c0424882229917 0x84413f42238eee 0x145c36582229a3b 0x3c68942238a2a) (w 0x764364451592ba 0x145e21e8445080a 0x674041817509e5 0x124a689c3e10342)) (q (w 0x13424c4493809a 0x126e026849a8933 0x248265fc04b197d 0x24404d492192aa) (w 0x25561d98cc28137 0x3362661c39d1929 0x181466e4cd98c0a 0x28862f18a2099bb))) (q (q (w 0x4625bcc33916f1 0x17dc13e411986aa 0x31ce18b8c7284fb 0x288a431c5f910c5) (w 0x1fe445a4a2399ce 0x1f661ec87d8916b 0x307a410c39b1041 0x116c3b74c1f88be)) (q (w 0x23962f488e48edf 0x1f6a387c70f0fa5 0x10c47647d38736 0x23b622d8cf48fb7) (w 0x190a59cccb51671 0x19bc61744ef89de 0x2b963ef8ae48c87 0x11e2617c32d18e1)))) (q (q (q (w 0x24c1a3447988b6 0x37c08c433f867e 0x466009882081bf 0x27f21a3c0110fa5) (w 0x117c32147d38bde 0x2086049864c8c87 0x5624fec04315c9 0x1562572c3ad00ce)) (q (w 0x1bdc2e64c7182ee 0x16b4347825f15ba 0x32d63aa87ac8def 0x2ca237bc5e50ded) (w 0x1c440ed4cf58472 0x347e1cb83868e23 0x348611382170d81 0x1ab2691c55d13e9))) (q (q (w 0x349e3188d258ad6 0x11c2d480bb14bd 0xbf405c8b4a9a53 0x2d2e023845908a6) (w 0xb6a695c1770799 0x27243554d2d857e 0x1a5a540c69d1502 0x58c36d4d2f8762)) (q (w 0x18cc1128a1e8db7 0x34ce1a58cec9a63 0x237269ac4190795 0x5dc53c4d378cfa) (w 0x3bc2134a7987c2 0x26ec54583609a73 0x19843534d3b8e82 0x10f450389ce9a7b)))))) (q (q (q (q (q (w 0x39c0e687449a7f 0x9dc42f87d89a83 0x29b26a1c20d0422 0x21ec2f8862515c2) (w 0x20fc4808913121a 0x321c1b388c095c3 0x24fa6a2c7411432 0x1cac61d88b71a22)) (q (w 0x34444274c3b9a8a 0x24fa61dcc3b1072 0x30ec6a2c5ef0be6 0x17b45278c869877) (w 0x30ec43a88811116 0x30ee1f08a8c949f 0x10d26a3c58f0031 0x32d45654d498fce))) (q (q (w 0x17844464acb8692 0x17a44c14cb59116 0x35222f4ccb50bde 0x18e400c4cb585fa) (w 0x352e1948ade9a93 0x626a6c63b0031 0x21c00c4d4f94f2 0x29e41f08b2b1aa3)) (q (w 0x354653c8d509aa7 0x234448083291a7d 0x2bd26aac8b7127e 0x34fc4854d578692) (w 0x25e444488bf11ae 0x356e6a381a09ab3 0x29e41f08d47033d 0x35142f6888a9a8f)))) (q (q (q (w 0x357e19488889abb 0x237c4c38adf1319 0x1dec3b24d619122 0x2b7c4614d63887a) (w 0x358c46088ad10ea 0xca443a4d619ac2 0xd2458288d89ac7 0x1ab43f789e306be)) (q (w 0x359419488909acb 0x35862f48d611ac6 0x1d9450c88e51311 0x35241714d679296) (w 0x17ec24c4d498482 0x23926b4c4b7095e 0x22c448688cd1596 0x197c619843c91cb))) (q (q (w 0x243a565c8e50652 0x161c2d24d6b91ca 0x23246b3898e9adb 0x224c2008995122a) (w 0x35842cc8d589adf 0x17a44728acb0652 0x78c447898b1322 0x10046b7842b0852)) (q (w 0xb6c30c821515e6 0x1a245128d5305c2 0xb046a88d490cf6 0x16661f0801314f2) (w 0xf84472cd351325 0x2bce6b388c89597 0x352c46e4d53922a 0x2614488898b111e))))) (q (q (q (q (w 0x2b2e56589930852 0x352e4c286251321 0x29e41608d511a92 0x19ec565867b07c2) (w 0x1a0453c82c11a92 0x223a565cd5107c2 0x352433d8acb1522 0x35441f08a790582)) (q (w 0x2dc45954acb8d12 0x16646a381bb1596 0x35441f080130d02 0x2cac19c8a748b33) (w 0x16645464a758026 0x19ec447459987c2 0x2dc61368cf49597 0x261446e8d3f1221))) (q (q (w 0xb6c18787e7118a 0xb046a4820d04f2 0x1a241f0801314f2 0x2dc46a88acb0cf6) (w 0x33d661d84010b32 0x1a046b0c67b1321 0x11ec5278ae09adf 0x65400c84e708ce)) (q (w 0x84c10a80d9020e 0x1d9223dcd5b0376 0x1e9e2f7894b0f4e 0x274060847b1add) (w 0x289417e8d470376 0x352418787e705b2 0x1a241f0801314f2 0x30ec5b88d510d02)))) (q (q (q (w 0xb042cc8cf50426 0x3642ad81a088f7 0x1e9c4728910949f 0xb8430c8401130a) (w 0x30ec67a8213042a 0x2dc4565847b0cf6 0xb046a88d490b32 0x265223dc3e114f2)) (q (w 0x11ec4c845999a6a 0x270223dc67b0d02 0x85432f829509ee 0x239617082db0c32) (w 0x270614782570425 0x27e656089f916b1 0x2b3a67ac0ed10a5 0x164400c4d47873e))) (q (q (w 0x356e1f086af14f2 0x20fc6b8c54d1201 0x35d632785dc9ae7 0x642c5854912fd) (w 0x29e423d8969128a 0xbfc3274d779ab6 0x35dc27380189af3 0x29e46a4847b0912)) (q (w 0xf846a882c1001a 0xd1417e8a8c9aef 0xb843f38d770182 0xb0417182390026) (w 0x25fa6bbc3e11aa2 0x25fa6bdc8550a96 0x1fdc1da89c50a7a 0xd144ba80c11af2))))))))) (q (q (q (q (q (q (q (q (w 0x17642ed82ff092a 0x1f9c1068d770bf6 0x4c23d896905c2 0xb8c11c8d5b1322) (w 0xed61f08d510582 0xf2c46f840113f1 0x27164c689950fee 0x261c4638891076a)) (q (w 0x8fc11c830f1ab6 0x352417182e1042a 0xf8453c82c11aa2 0x27e62008a8c876b) (w 0x95c13c8a2911bd 0x16ec4c686630426 0x1cac3a78a19173e 0x27e44e082290e52))) (q (q (w 0x23fc2f782c10452 0x1ca6187898707c2 0x29d24e0c4e3033d 0xb64394889114f6) (w 0xed46a689910c32 0x29e41608d511a92 0x1be4472472987c2 0x237c56e87490da6)) (q (w 0x17bc4ca87f714fe 0x231c4898329130e 0x68406c83cb1122 0x29e41da8d4d1a92) (w 0xb6c11f8b2b0026 0xf841608d510e52 0x29ee272801891cb 0xb0453c872911ca)))) (q (q (q (w 0x282456c48e587c2 0x261c2ec85fb128a 0x100444889130652 0x152c42a4a098382) (w 0x78c0f58d7a9ab7 0x28240d9864914fe 0x11ec4c889690c32 0x83410a8b2b1a92)) (q (w 0x35346a8872905b6 0xf2c0098a79076a 0x27141f082c111ca 0x35244c389130652) (w 0x231c10a8b2b1122 0x354439482db047e 0xed46a682c107c2 0xe64683472994f2))) (q (q (w 0x35342cc872891cb 0xf8453c82c1076a 0x166611f88c8876b 0x139c56c855b1475) (w 0x22ec3128489116e 0x35642c58a628913 0x17ec2ec863f19b6 0x122620088bb0912)) (q (w 0xdd432b825d0b29 0x1ea43dc874f0f8e 0x1a642dd876d0f4a 0x19b433086690d36) (w 0x29fc26280c10912 0xf2c00c8401144a 0x22cc45c88ad0b32 0x29e46a48239042a))))) (q (q (q (q (w 0xc3c2e2847b001a 0x35441f082e10fce 0x189411f82c10026 0x2b72244c5ef076a) (w 0x240c47e88cd1726 0x1e9c4f189071016 0xf2c2dd84010f5a 0x1894334869b0d32)) (q (w 0x275c0d047298bde 0x278c3f48add01b2 0x202e31287ad0f52 0x139c494858b1641) (w 0x321c56c84671202 0x233405c80c11016 0xbf43d38345120e 0x8e41e58401144a))) (q (q (w 0x131439485ef0c4a 0x4c6a882e10fce 0xb0423d83b5042a 0x353c24481ff07c2) (w 0x24042368ae08913 0x27e43d344c5920e 0x125c6a384c509cf 0x35e45f885dd0bf6)) (q (w 0x189418782390d46 0x1fdc10a8d4905c2 0xb843f384890582 0x29e41608d51076a) (w 0x122623d83e10026 0x13162fd81b30bb1 0x202e2738d73120d 0xe1424b84251ae9)))) (q (q (q (w 0x1314405839f1a8e 0xb041f087f711ca 0x139c48a44258c32 0x152448548b387c2) (w 0x169c6aa87a7120e 0x202c200821503d6 0x22cc1e58a7f14f6 0x122416c84250c32)) (q (w 0x4c53c82c11a92 0xed410a823f07c2 0x2c82405cd5108f6 0x78c2d548b38f4e) (w 0xed4200830b1166 0x29e400c84e5042a 0x2a3416083e10026 0x176c24a801909ba))) (q (q (w 0x186440585fb0bb2 0xf8453c848905b2 0x2dac20a8a8c9017 0x164a20ac3e10026) (w 0x2ddc20b48b389ca 0x137422ac45508b2 0x68408982e11a9e 0x29e41da86a31166)) (q (w 0x35443f382db047e 0x3400a82c107c2 0x105620a801308f6 0x1762459c54d11a1) (w 0x34d463281b30d2a 0x4c3f384151a86 0x34d44c982c107c2 0xe1220ac2c107c2)))))) (q (q (q (q (q (w 0x23f613c878b029e 0x1a2a494c1b30bb9 0x1a8c23d8d49098a 0x8fc6a887f7076a) (w 0x29e416082790426 0x153449f44c587c2 0x224c212884f138b 0x9e4109821505c2)) (q (w 0x2dc41f082c10fee 0x241c2738962884b 0x1fdc4944425884a 0x24a616083e104f2) (w 0x2dc46a384251125 0x9e410982150fee 0xb041f082e10c32 0x183c0d98bf0884b))) (q (q (w 0x13144948497084a 0x11ec53c8d511a92 0x1fdc20a8b71076a 0x2fc20d9c2c107c2) (w 0x1fdc5b8860f1af2 0x6cc53c8d511a92 0x2622212c3e10582 0x1fdc5b888930912)) (q (w 0xb6453c8d511a92 0xb040d982790426 0x1a2a212c42507c2 0x8fc0d982d90912) (w 0x35446a482790426 0x11ec1f08a790582 0x2f8a16cc3b50d46 0xb644c444c58ac2)))) (q (q (q (w 0x29e46a88d490fee 0x2bea16cc3e10582 0x109416c888f1af2 0xb043fb82790366) (w 0xdd20d9cb7107c2 0x1d943a789bb1a7a 0xc3c12b843d0ec6 0x27d216cc2db0426)) (q (w 0x1a6c2b887d5034e 0x1ab46378d3d0632 0x1fa421e843f0d4e 0x1d0c4ce874f0ece) (w 0x27c16c821506be 0x224c1e5840114fe 0x220c16080130fba 0xd245b887f910fa))) (q (q (w 0xed4442887b10ee 0x29e41608d511a92 0x2dc40d9847b07c2 0x10544054425882a) (w 0x17ec25b480b841a 0x30450c8ad91202 0x31d41a2872b0172 0x84c669825705f6)) (q (w 0x244440582db05c6 0x189423d890716e2 0x10544868425076a 0x29e41608d511a92) (w 0x2442494c3e1001a 0x24a418782db1016 0xb046a88d49121a 0x109420a83e114f2))))) (q (q (q (q (w 0x11cc3948c0e9253 0x259c2f78d110692 0x1222394c98511ba 0xb041f082e3041a) (w 0x1fa456244899aa2 0x275e3a4899d134a 0x273c1b3852711a5 0x17bc6b28a9713ae)) (q (w 0x109439484890c32 0x11ec1da84150366 0xb0453c8d511a92 0x252a293c1ff07c2) (w 0xd7c4ce876713f2 0x24a429388d90692 0x29e41608d511a92 0x149e21281b307c2))) (q (q (w 0x18641a489f905b1 0x8a4171890d11b2 0x35242128527042a 0xf8453c82c11aa2) (w 0xb660d98415076a 0x2304212c67d1309 0x29e41608d511a92 0x2a32293c2d907c2)) (q (w 0x10540498091086a 0xd120d9c3e10366 0xd1616d821305f6 0xb041f081b30b32) (w 0xb6420a8b711aa2 0x166669b88ac8367 0xdee1bd866706e5 0x17bc1158475190d)))) (q (q (q (w 0x8fc40588c48e53 0x6542d5480b85b2 0x6842718018832b 0x152445f4929832a) (w 0x1ac2504c8bb1252 0x22dc60384b10baa 0x3466985c51412 0x30405c80bd1a92)) (q (w 0x10b423d82d90cfa 0x202c16d821307a2 0x29fc6a8852714f2 0x6cc16083e10796) (w 0x152c42941b38026 0x2d6c0d081051017 0x24a44b386a312fa 0x2ebc05e80c107a2))) (q (q (w 0x8fc16d82e3068a 0xf8453c82c11aa2 0xed420a8b7108f6 0x354c3d38982868b) (w 0x8a44614415886e 0x298e57989299306 0xc0c14087f71125 0xd7a53dc2c10426)) (q (w 0x1eb44f18ce30cda 0x85411f8ccd10ea 0x29ee445888d14f6 0x22c254bc67d111d) (w 0xb6c3f3890d0452 0x2b7a570c3e1042a 0x230446188ad0c4a 0xd9c5278a8a9187))))))) (q (q (q (q (q (q (w 0x1d943a089bb06be 0x10045128d6b1296 0x260a527c30f1186 0x2b7e6b384150c4a) (w 0x35241da8a4f1519 0x4c53c82c11aa2 0x27e46b54a4f87c2 0xd243978c8a95e7)) (q (w 0x23644c18afb84be 0x2bcc19488c309ce 0xed452782e10c32 0x29e41608d511a92) (w 0x26cc5ac44e787c2 0x23641e584011296 0x167432f48c39182 0x26d43b587c30886))) (q (q (w 0x12bc24685cd0f6a 0x6546ac8a09116e 0x289453f81a10172 0x17a41e583d10802) (w 0xa1416d8baf0652 0x13742718cd30c32 0x16b46a7821505c6 0x22b4347825f08f6)) (q (w 0x24a457088c30452 0xb046a88d4909ce 0xf84009800d14f2 0x24a446182291192) (w 0x35446a484e715c2 0xf840098a790582 0xbf46778cb4832b 0x8fc16d8baf0796)))) (q (q (q (w 0x4c1608d51032a 0x29ea0cac28507c2 0x281c4d042fd9656 0x6541f08a7a89cf) (w 0x29e41608d49076a 0x1f0e61d83e11aa2 0x29d417181731381 0xbf451287c30472)) (q (w 0x35446a481951876 0xf840098a790582 0x44a0cacd4f076a 0x2dac06181a102ae) (w 0x54667830d0fb2 0x1374272847b001a 0x8fc1068d4f05c2 0x354400987e705b6))) (q (q (w 0x44a0abc2c107c2 0x105c0f881a108aa 0x137411f864b02ae 0x34d417082db09ca) (w 0x354400a81950fce 0xf84009800d0582 0x243a089cd4f08f6 0x104c0ab41959aa6)) (q (w 0x224c20a819482af 0x224c5318ae0832b 0x189456f88c0841b 0x8344498195122a) (w 0x8360e08442832b 0x65416dc67d1325 0x29e46a4864b02ae 0x29d43fb83b50026))))) (q (q (q (q (w 0x35441608113079e 0x3b4427411387c2 0x27e4089415792c6 0x1a2c1a2811387c2) (w 0x354423d8d490d46 0xed41f08a790582 0xb862938112832b 0x44c17081b30911)) (q (w 0x19f443a41b3832a 0x2dc416c81950366 0x159c60d41138226 0x6ce2148994832b) (w 0xf64626841719f5 0x33fc1178a9285b3 0x257217ec34905c3 0x2a1a186c4f50d62))) (q (q (w 0x2e7a1a2c5ed09fa 0x268a1dac2291526 0xe7415143cf934e 0xc6c11082ce8827) (w 0xc4419086ec882b 0x31c1bc44178eda 0x11ee114829088ab 0x1b32244c2430f05)) (q (w 0x1b8436444dd83b2 0x4a41c444f580b2 0x192e65182688a4f 0x1a9a345cd3906cd) (w 0x15dc35647838c5a 0x1ab23ecc62b0f87 0x18ac69247e78c56 0x230e5fa85c88fef)))) (q (q (q (w 0xf0c21e85531891 0x1c7c11a490f8d52 0x764654471f800e 0x2576201843c9253) (w 0x27065108a1b0ca9 0x259a4fcc39d0d2d 0x19ec4b44a098a96 0x250c5668984949f)) (q (w 0x303a531c98b12e6 0x111253ac6610cce 0x29ee3338a79975a 0x1cbe333872f0529) (w 0x2a1e2c4857b1241 0x257a56fc5ef0b75 0x31c2570c93b0a9a 0x26a41b14af38afa))) (q (q (w 0x199c11485ef0c4a 0x17ec4404b218cc6 0x15344404b6b8bfa 0x3041544b77910a) (w 0x87c11b4b938176 0x11fc28384b6975b 0x1a444ba405f80be 0x3b4590450791be)) (q (w 0x29961148a649643 0x6640d085570309 0x26a64d4835e830b 0x78a5d7c4930a65) (w 0xc3404e41e3861a 0x29261868a48813b 0x79a4e8c30d13a1 0xc3451141e7861a)))))) (q (q (q (q (q (w 0x2da61868b689447 0x297a52ec30d14b9 0xc3453f4a5f861a 0x2d061868b4094ff) (w 0x2d22512c30d1449 0xc3400c4b49861a 0x46618681188033 0xd1a197c30d065d)) (q (w 0xc3400b4347861a 0x3e186800e802f 0x2ad25d2c30d1749 0xc345304ab5861a) (w 0x2e9e1868ba694c3 0x32c25f1c30d19d1 0xc346784bf1861a 0x28761868a1c97eb))) (q (q (w 0x2d2a61dc30d1a51 0xc340894b4b861a 0xb6618682d88227 0x21ca186ca751311) (w 0x26325aecb4516ba 0x1a3446a4c4d8d1a 0x3136626897498cb 0x236e46d869112e1)) (q (w 0x260a4b8c68f18c9 0x221a632c96f0d1a 0x25ba638c88d0d1a 0x24ea651c8d90d22) (w 0x1972654c8d10d22 0x267437c8767193a 0x29d46324c9d8e92 0x1a3449d4cb198e2)))) (q (q (q (w 0x235a667c941196b 0x236a669c90b0732 0x1a3c46c48db92e2 0x1a3c43b49719306) (w 0x1ac44108b409307 0x33a60268cdb8d6a 0x2592678c54d199d 0x237a67dc8d30d1e)) (q (w 0x258a4c6c98d0d1e 0x341e3308667181e 0x257a5dbcbb70dd1 0x235a694c9650d1a) (w 0x1b2269ac97b0d1e 0x1a3c4a04d398d26 0x35606a83cc9283 0x350e4c7868d12ed))) (q (q (w 0x35264bc8a2112f5 0x34a26a6c54d12c1 0x29d449f4cf199e2 0x353e2fd894516d6) (w 0xc364ca830d1125 0x224a6a8c54d12d5 0x24e26a9c9470c0e 0x355649f89451642)) (q (w 0x244c4838b211219 0x35662a689689643 0x35964af869111a5 0x25a25f1c50b17c5) (w 0x19ec33b89750a82 0x35ae2a0896e9acf 0x19ec33c8a7512c6 0x35d60f185a69ae7))))) (q (q (q (q (w 0x27ba6b3cd731acd 0x221444887dd153a 0x19dc33086671ace 0x21ea6b3c67b0cf2) (w 0x14f44b74b219642 0x35e63308aea9aef 0x35ee4f7899d0fd2 0xe742838ca31aca)) (q (w 0x19ec33c86770cce 0x359c2fe86971ace 0x19e433b8b209afb 0x35444a34b218cf6) (w 0x35fe6ac89449aa3 0x2ddc6aa854d1a0d 0x19ec6be8aab1afe 0x14ca5bbc6770cf2))) (q (q (w 0x35ec4b54d0799d6 0x19dc33389951312 0x35fa6aac67b0cf2 0x24e26c0c67b0cee) (w 0x360e33d89610a9e 0x353633d8d4d1279 0x360e6a6854b1b05 0x13dc3b58ab30b51)) (q (w 0x35e42f68c110fde 0x19844b189390c4a 0x72418c84c49567 0x10f45f286a918de) (w 0x1fa43308d79087e 0x2acc4f7899d0ece 0x360433d86790cce 0x13146b88906898b)))) (q (q (q (w 0x6f431f809d013e 0x100402685350d62 0x2cc46c186b50a66 0x2ddc2fe8aab1aaa) (w 0x3252262c67b1afa 0x13165bb84c5075e 0xe12559cce90965 0x119c55986951936)) (q (w 0x1d9c58885bd009e 0x267412b86d3134a 0xca41b18b510e92 0x26344b4822901da) (w 0x198c3338891130e 0x19e42f4867b0cee 0x35cc6384695898a 0x27234ac695098a))) (q (q (w 0x1ac40de830b1042 0x1ad4299804d0a6a 0x2c846aa84c50d2a 0x2ace6588c4c8d2b) (w 0x19dc5598695175d 0x263234ac4c50cf2 0x181c262867713f2 0x35ec4b849f98d2a)) (q (w 0x199c34b839d19f6 0x181c262867b0cf2 0x33c234ac9f90d2a 0x124c33d89f98a66) (w 0x1ac234ac4c50d2a 0x14ec35a8a5f1042 0x1a546aa84c51ace 0x22364c1888c9643)))))))) (q (q (q (q (q (q (q (w 0x1a5634a8cd71641 0x19ec34a849313f1 0x1a564c984c5898a 0x199c3428c0f1309) (w 0x264426289838cc2 0x130a4fcc681098a 0x31bc3be4b218032 0x303c4bc4b779a42)) (q (w 0x15ac2ae8c2e98e3 0x27e44474cb18d52 0x16044904ce9898a 0x164643685818b22) (w 0x1314678ca0912f9 0x51c21d4ce999d2 0x1d2436983291622 0x199c1b1899d0ece))) (q (q (w 0x259c07686b50802 0x19fc4c28a910d02 0x2444447869506b6 0x1a144b34363898a) (w 0x25ca6b3c4c51aab 0x1a144c24d718a66 0x13144c189669ae7 0x13141b18991111e)) (q (w 0x13dc63986929af7 0x27d43be85a50812 0x6a42ad85610382 0x31bc5f486a9088a) (w 0x19841948be51296 0x1314413892d12a6 0x1fa43b387490df2 0x150433389ef133a)))) (q (q (q (w 0x24441b189911af6 0xd8e67484c5111e 0x2fa635a84011295 0x2642674c9d706bd) (w 0x27e44b349839306 0x13144be854b098a 0x29963318a6493f3 0x5c00780190035)) (q (w 0x1a3c20f88dc9af7 0x26426bec98b0d6a 0x278446e4d818cfe 0x36162628d838d22) (w 0x250c3478aab1315 0x259c20f854d11ba 0x36144b986810d6a 0xd8c34a84c51322))) (q (q (w 0x361e55589429b0b 0x362e4b98d898a9a 0x237434786911316 0x13146b386b5083e) (w 0x1a526b3c3630d2a 0x27442d34d8d8d6a 0x363421084c51052 0xd8e1b189f90d2a)) (q (w 0x26743f48d4b0d55 0x19843338a9106be 0x156c35184c506b6 0x223c6c28d6706c6) (w 0x1a044c84363898a 0x15144b949f9898a 0x153c4a14545898a 0x15146c2caab1acf))))) (q (q (q (q (w 0x352a6c6c4c512fa 0x26743f486a70d0a 0x1a8c330866706c2 0x20542e54d8f898a) (w 0x10fc13284910802 0x26d43b587250eee 0x1fbc00386cb0632 0x35e410f8abd0fc6)) (q (w 0x26146a585e119c6 0x198c330849d0d0a 0x209c4968363050a 0x151429786a303ae) (w 0x3746b384c50d1e 0x25f44fc8d8f01d6 0x36344c586951222 0x9bc04e4007898a))) (q (q (w 0x151631f877884cb 0x13144fccd8312e5 0x359e0038695157b 0xdca6c1c4c51b09) (w 0x360c4be4d85979a 0x262a6b3cd67098a 0x35f26c1c9730d1a 0x1a540038d67098a)) (q (w 0x18ee31d8920800f 0x1e262800719e1 0x251a678c4930a6d 0x4046844d678a9a) (w 0x1a042a089669a13 0x250a6c6c4c512e6 0x28344b38d8f8a9a 0xd8c2628d8d0d02)))) (q (q (q (w 0x12a40f18d6c9b1b 0x21b45578b071662 0x17fc41480d901ce 0x1fa46bc8d728953) (w 0x199c2548361133a 0x12a61b18007098a 0x12a44a1854712e5 0x1b2a557c4c51322)) (q (w 0xd7c68a80dd043e 0x1fa44f187a906c2 0x199c2f68d790fde 0x1bcc34289850cc6) (w 0x12a44a18aaf0a5e 0x209c496836d0b8a 0x1a4a254c4c51322 0x31bc2b0877d0a82))) (q (q (w 0x26743f48be50d52 0x2644254896713de 0x19843338953125a 0x36341b685c5098a) (w 0x126c2ec44a98d2a 0x1d3c6c245dd8bba 0x35e434ac6670fc6 0x264412b8685130a)) (q (w 0x25cc29a81170d02 0x12a446e86911326 0x72455346f3898a 0x10fc10f832d0632) (w 0xdc457e8d15087a 0x1a543b589e30f52 0x17b46bc87ef0fd2 0x198c37989e9130a)))))) (q (q (q (q (q (w 0x209c496895306c6 0x45c34089911222 0x14cc24a89430a6a 0x237434889731326) (w 0xa8a34ac4c50952 0x2bf432b8215061e 0x1fbc3f589e30df2 0x26146a585ed1af2)) (q (w 0x18fc2ea85cf0d0a 0x264424a89430d2a 0x1a444b986810a66 0x4f41dc836311ba) (w 0xd8e26284a906b6 0x131446e86911b15 0x13141dcc4a912ce 0x31444c9436386c6))) (q (q (w 0xd8c4c5868f11ba 0x7a409b4363898a 0x156c29685a701a2 0x1fa42dc86ab08ce) (w 0x19843a4899d134a 0x2bda254c5350cc6 0x17b4254469583ea 0xd844c289911a96)) (q (w 0x278434a886d01ce 0x14cc24a89430d0a 0x4f43338abd0d02 0xd8c00384c51326) (w 0x264c6be84c50772 0x1eda003c363098a 0x394690436396e6 0x11b42f88a948773)))) (q (q (q (w 0x25a44c389450452 0x30d2254c6630cce 0x131600a800d00d2 0x2a5234ac00710ad) (w 0x25ac4a3822908da 0x198c33388931312 0x17b45768d788de7 0x174c56d49e988da)) (q (w 0x19e418645d39a8e 0x32fc56d430d8cee 0x17c45c74aaf9a8e 0x2c341464abd8cc6) (w 0xc344c94b07887a 0x2cc66618d42961b 0x2dce2fe86070925 0x1a5409885390d2e))) (q (q (w 0x2bb234ac39d1662 0x18944f44aed88da 0x4e61cd813893d3 0x1a5658686951325) (w 0x215c18683b31929 0x1a544c98b1b000e 0x1b7417986d4861b 0x1d9c02c8c751296)) (q (w 0x29d442746958da6 0x1b56003883510aa 0x1a9a36ec32918ad 0x29d44a24b0d9832) (w 0x2242598c881127e 0x7ac0b044a98952 0x3066034809c971f 0x2725c7c069171d))))) (q (q (q (q (w 0xe141c3827b025a 0x1a5a61acce71682 0x19dc36a8c51873e 0x16e02d8160992b) (w 0x35b64af85431271 0x35b429e85491275 0x199c2548cbb18e2 0x19e464a4c718cc2)) (q (w 0x198c3338a94992b 0x31c265dc46d152b 0x17ec2fa86770cf6 0x32ec4834c71992a) (w 0x2faa64ac2290cf6 0xd841af802901ca 0x272467b4beb8cce 0x21544278b6306be))) (q (q (w 0x199c4238841109a 0x19dc62880070cc2 0x31c429786930cf2 0x1b52349c36d0b8a) (w 0x17d42fd8677155e 0x21422facc710d26 0x252a349c84b0d1a 0x1dac37c86dd1752)) (q (w 0x2a6a36ec7ef0fd6 0x19e45594a9b8ace 0x2a6c4244aaf8cee 0x2d8c1af867b133a) (w 0x1984333884d10aa 0x131413f4a9b800e 0x339c1c3842f1682 0x19ec098839f1a8e)))) (q (q (q (w 0x19e454d8adb0926 0x17d4557835b0cee 0x19e436a427f861a 0x156c2d544c58cee) (w 0x32743f484f70d52 0x16a22fac661133a 0xd8406c81610176 0x7e433383290bea)) (q (w 0x1f745768d788beb 0x353c2fa888b110a 0x2e2c33d86630952 0x30d434b85df0cf2) (w 0x9fc33b84c5073e 0x14fc480427f861a 0xe7c33d8b8b120e 0x1c13f883f1212))) (q (q (w 0x2ab4262427f955e 0x9ac528427f84fe 0x339c5a08a5c8953 0x18942368aee8beb) (w 0x31342ef8d29199e 0x1a5c33d8a6b18ca 0x330c34986790cee 0xe7400386630cc2)) (q (w 0x2745a081348d27 0x1ac19c82aa8dab 0x2a6e5b9853294a3 0x2ace1ce8aaf8d2e) (w 0x27213fc27f0d26 0x95c09685d90c92 0x672349c28d160e 0x23f4109819b05ae))))))) (q (q (q (q (q (q (w 0xf1c231816304f2 0x170c15d80c5090a 0x1a4c10a82171a42 0x22c04f80a50822) (w 0x1c5c3ae873703b6 0x229c36384bb0efa 0x1864316855b0ac2 0x31bc35484010352)) (q (w 0x252c22286a717ca 0x1d5c36987670fd2 0xdb43a18749133a 0x20a4413892d12a6) (w 0x1d1c436897d03de 0x1c42986610cce 0x205432d419b8652 0x16944a584f70802))) (q (q (w 0x24843f7857d0ed6 0x198430c86390d4e 0xca4003885303de 0x76c40a80aa85af) (w 0x252c22284010352 0x198435387ef0ed6 0x16963898329000e 0x18743be85511241)) (q (w 0x170c23e85a50c56 0x21b4496895305ae 0x15843be42d792fa 0x26ec5f28c6f0d52) (w 0x229c69082d70f8a 0x2fac4ea80e5042a 0x254c0cd836106be 0x199c3a38827125a)))) (q (q (q (w 0x76434a419b8cc2 0x267423a846d0396 0x2a5453d872f0e92 0x1dac5f442d786be) (w 0x26442b386a90fde 0x198434289670cfe 0x66e2fb819a88fb 0x250a2d2cb2f11ed)) (q (w 0x26440cd86938a7e 0x11f434289670cfe 0x66e4b98d83111e 0x17bc34082d712cd) (w 0x209c4a986670652 0xd6c5488985000e 0x2f8a16bc88f0336 0x33ac25b447d9052))) (q (q (w 0x13c4a1847d095e 0x2a54397846708da 0x1a044b383290bde 0x26146c182d712fa) (w 0xd6c447819b1522 0x11f62c1892085af 0x261416b8a751321 0x2444447830d0336)) (q (w 0x159c6aa419b84fe 0x214c556819a85af 0x17720cdc00704fe 0x1ea43e386550c7e) (w 0x160e6c186630b76 0x2de419c8a7d0f6d 0x1c4e32485dc8d2b 0x160a2fac39b0be9))))) (q (q (q (q (w 0x34144c285ed0c52 0x360c4a1849709fa 0x205629e89668b07 0x259a53ec9730d02) (w 0x4e46c14a958a92 0x17e4117898495db 0x19c34a8cb7114e 0x9cc1cd81290bea)) (q (w 0x9cc1cd8389042a 0x119c66a86a68bf3 0x218c25b862d130a 0x19842ff8a4b1726) (w 0x19c34a88a70cc6 0x229c2c1839b04e6 0x26442fa80670d2a 0xe6c5768a7d0252))) (q (q (w 0x214c6c185f904e6 0x161408a4583800e 0x17fc2d380310b1a 0x1a0449b89668b0b) (w 0x250c24b8d05130a 0xd943a489a50b0a 0xd6c333816101b2 0x1a5445381f90bf2)) (q (w 0x17d403382730252 0x214c1cd8d8315da 0x16162c1897d000e 0x1fbc4f18c7906c9) (w 0x1a54453862d0d4e 0x4a42fa806703f2 0x25f42c2899115da 0x360c13985f90b06)))) (q (q (q (w 0x214c1cd86610cce 0x4c409c4583800e 0x19145e186ec8273 0x63c2e5816902ca) (w 0x26142b485df091a 0x33644b382ab095e 0x254c08580370072 0x3640368827125a)) (q (w 0xad415c89f48b0b 0x133c01382b70d82 0x5a40b285290322 0x259c1e183c10ad2) (w 0xd8c06280fd0802 0x271c4d285850f6e 0x1d243ab89b50e1a 0x199c1b287430e96))) (q (q (w 0x254c33286630cc2 0x9ac12b8827125a 0x27c0e0815d01b2 0x7ac43680bd017e) (w 0xe6c098806d02be 0x14a215ac00710a6 0x199433185b90f1e 0x59436082b68573)) (q (w 0xf0c1e0816702d2 0x2f3415bc6610cce 0x1d5c4da85cb0c7e 0xae423989ab0e12) (w 0x14a215cc5690cc6 0x189c2db89ab147a 0x12bc2b4848d0572 0x1994085803912ce)))))) (q (q (q (q (q (w 0x214c413892d12a6 0x8bc11980d9000e 0x1d5c3844585843e 0xae431389ab056e) (w 0x259c56d8569091a 0x1edc1b180fd0802 0x8cc117821f0b0a 0xaac2ef8605130a)) (q (w 0x7ac43682b5042a 0x254c04f80bf017a 0x29c447b8827125a 0x9ac12b81391316) (w 0x57c0e0815d01b2 0xe6c2c1813100da 0x4e4678800710a6 0x214c2c185f50262))) (q (q (w 0x7e44be4139800e 0x17d4033815f0272 0x214c2c181310736 0x3e43db4139800e) (w 0x7ac0ac82b58206 0x4c409c83888573 0x214c0cd839b0b06 0x4e6186800704fe)) (q (w 0x221a0cdc5f11975 0x328213fc8770d22 0x29d465143639a42 0x9fc33b85070cf2) (w 0x340a984d88b07 0x1a5c33d85d70a6e 0x160c33c84950bf6 0x32f20a9c139098a)))) (q (q (q (w 0x29d44c645858cc2 0x223433c89710cee 0x348a0a9c13902a6 0x1aa463784090c56) (w 0x1d9c3f4843d0d4e 0x29ec4ce81cb03b2 0x16de330866706be 0x10f45ff83711a71)) (q (w 0x1d9c1478c570fbe 0x1540e586d30df2 0x29ec3a4899d007e 0xca4333835f0e5e) (w 0x5c00c87608b97 0x1b742c245d7801e 0x261c33c867b12c6 0x171429785cb0452))) (q (q (w 0x160c33c8b311a8a 0xc3409c81530cee 0xdc41798d388b0b 0x29ec3ef843d0352) (w 0x26743b387490df2 0x1b4c147866706be 0x1cbc3a4803f00aa 0x160c297866706be)) (q (w 0x4e45988d450652 0x1d1c435405582a6 0x169c33d81ef12c6 0x1d944dd86a90ab6) (w 0x25e44c389f31296 0x19e42c280550452 0x171426286610cce 0x32c202ac30d0cee))))) (q (q (q (q (w 0x26743b387e9186e 0x1984333835f0b6e 0x131633d888486e3 0x1fa43d485b908da) (w 0x357444587dd1af2 0x15444888810cf2 0x1560a986770cc6 0x19e46a28c951219)) (q (w 0x54c02a887b1202 0x54e4a088d080ab 0x15618680551889 0x160e41d86911095) (w 0x160a2c2c1eb0139 0x2aac2fe800714b2 0x102418c843c8b6f 0x4bc033809c8b97))) (q (q (w 0x265a2fcc15b02c2 0x5c3de464593e6 0x19ec4f488488dbb 0x213c422867710aa) (w 0x29642db80070cc6 0x1542fe81390cf2 0x20ec34788508b6f 0x1c245358bae8e13)) (q (w 0x1c02a85b711b6 0x18e449040558272 0x92c11e87b68b6f 0x18e62a489428497) (w 0x2f6a397c533092a 0x10041b9478f8206 0x1a3c397898a8fbf 0x4e446e869112e6)))) (q (q (q (w 0x214602a868112ce 0x49410089f306e5 0xa407286fd0d7e 0x30dc1b086ed0d92) (w 0x1dac4f189290b96 0x259c3f187ef0e9e 0x199c16b86850d52 0x1a44003830d0cc2)) (q (w 0x264409c88dd06e2 0x209c4a9892d10a2 0x1f7a092c0551222 0x1c8c35980c704ce) (w 0x1bb4364863f0d7e 0x172c61b83611822 0x278c2f684fd1252 0x1fbc4a1874f0ed6))) (q (w 0x8cc10f8aab0fc6 0x26146a58a911af2 0x19843338371024a 0x24b44a9830d06b6) (w 0x25cc347898b104e 0x264409c88dd0d22 0x49602a891110a2 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,7986389017),(7,14631403653),(11,14631403667),(12,14631403683),(13,1008895386771816544),(23,129659803073003585993244677),(24,8560118005452541960325),(26,8560176560494236450949),(40,89464347790447414392070149),(42,136902083534901),(44,9740205143287027277828),(45,6789122479188067098757),(47,1044947826981871749),(56,90673421170501635002310673),(70,14942214005766452543494),(77,103366643687583),(78,95668115996806),(85,1657385143259897873),(87,128451320029296518781566984),(103,124824616366432827151122451),(105,120960977117331),(106,7896062250843532099735),(111,15237393441090730926099),(123,1703885825068828578298268649308164),(127,1116992224263118997),(135,16980574260),(137,102815948365981),(140,6899906537418279641241),(146,105561103015989),(154,968378385838825631),(155,819742003801809042),(156,105565398163509),(157,529893954117221069737363128465),(164,16020111928430140967780360),(168,455615133428830169469295992983),(169,1035937877672779848),(171,8412670144302153113621),(190,8080516166485946712196),(194,465521675725584822268471689356),(202,37782916796572980434305056),(205,35969269758684211334946852),(213,94905178124557991190716439),(214,25942680003083386629978382538154258800297690316804),(217,1135012122008674428),(219,88521357598816),(220,70125113998062017867710609),(223,7010586994713040208025),(225,85837127659277656353087508),(241,1013405584475791494),(243,1013405584475758726),(249,1582186420220897410657437207363590),(259,94905178111042243768115226),(261,124825206662251983023669283),(262,1441240395807178800),(263,71333560170801135491588236),(268,13134568226422339739683),(273,2194621922103783093433431190290740097091464054401415561220),(283,11419197076555677939049360733958707010131013451780),(293,1117018613012013202),(296,1026919682631073957),(298,3383639),(305,13208337187768711438383),(306,6752269531134546804870),(307,10847144907794660253730),(308,10847144912193109418018),(318,69823915659915026832359586),(319,963870387090677800),(320,1035927981531660455),(321,1035927981531652258),(323,130870573697653067947089961),(346,1116981778567078037),(347,3501378983537476785389349335626431174881099780),(348,614073876050703118438101033096),(355,12483649703),(364,7121285486748617646214),(365,2080949),(368,463926290513543213),(371,108203214755541699262816303),(380,102266461061291),(382,463926290647785517),(385,105015105847459),(387,119860458913820),(390,17046626357),(398,89464347776934416151093256),(407,869292046472691846),(415,105564995944616),(416,797232803100295327),(418,13171461712920223227952),(419,64382199801014222205427859),(425,14499438109751106387972),(433,869818908088816824021142967411176926896848902),(445,1396149973036613654),(449,104465954168967),(469,101716973527080),(474,3984960646211776692265),(476,982950083301467680192250159110),(487,196266785415204),(521,75264192384516367532212388),(522,90673421260580225223573545),(523,17614096554156082120668578286408024070),(530,15302303844),(531,14647012061241271173124),(537,16711630906),(554,93696104699460626340290579),(558,179227241021511),(561,887298196832829572),(562,109412279795844),(571,11953868503918762827780),(572,309054435489316316998789229652241035658715513474826244),(573,89464348029142592689324040),(574,1117016417478852821),(579,1026937276964864197),(580,7121289988699246108820),(581,1026937276964839556),(584,179226167279687),(585,15436677319),(587,14362935495),(588,15436792007),(589,128107467563177),(596,70126146975197199200444552),(598,576940814172096280448843563153),(605,14942340130748496445506),(606,923326993851793540),(608,986377388634980484),(609,900808995714924616),(610,136900472635432),(619,128452353245149422426816524),(620,70126110207819738898301060),(622,1012664271464551554390421651462),(626,8154384221869138354346),(627,176475307679764),(629,756693807639068712),(630,1576312652513886238),(631,18444864046566870888793636277804122116),(632,114912656949392),(633,139648849559684),(634,1582206226354241226135316910358532),(641,12396644407632368042000),(643,1135024766056366199),(646,123159329734856),(647,1076457628526428294),(648,123159329734800),(650,17047437516),(651,8032626513990533241755717719015430),(659,828762947891437715),(669,1761415),(674,140200283398255),(704,139104865722525),(705,963870386016935960),(706,6420192104062886551686),(712,139104865722396),(714,1648378493627318318),(716,12214255668),(719,106389051217826614904102941),(722,17114259514),(731,1117023015085490349),(740,13208400242012121243686),(741,175926222970927),(745,9187528014428556943513),(747,125358956970084),(750,1071983719269867686),(756,126459139391593),(762,1148518521636069520),(764,532369833900643925107808567430),(774,1049464070926041191),(777,124826092412250233525387314),(781,1603340298196131876),(783,208915598762085),(796,136352864411733),(797,1139547061073166509),(801,59485062437015105915108400262820184068),(802,175938973737005),(803,9187491964736656031880),(805,2068998914540794743476858210353158),(806,16040902830),(807,17047609518),(826,15643388478538002350130),(837,983017480915911201266231123974),(841,136352864329813),(842,614073876456585538401796759688),(861,2028404381750012634529708617285636),(862,14352044320389790793794),(863,14499438098204019703812),(864,14647012050793696116740),(865,9924645567924050903044),(866,3456776133339972999802994985281808532812906500),(867,14794766178158820032578),(868,14610172612439680614406),(869,15089733908562725355524),(870,15089787958356128956422),(871,2398342471100536193044),(872,93394131737694472273362980),(873,3481897),(874,77076953929147253422948486),(875,11400650838089163898900),(876,3547421),(877,15237708729900702588978),(878,8043699239531991564312),(880,3252489),(881,3318025),(883,3219725),(885,15532708014095745040434),(886,14462598659850004201478),(887,170161456580979378439659007933887854034964),(888,14794640053176776130566),(889,628942456551011513057000882229),(890,71333523232275341860118673),(891,31133566412661804620914708),(892,3481969),(893,193137688850243785514731831302),(895,1441205211435089951),(896,15053020595190753755202),(897,3219739),(899,28683330126454147512456834814838538996538088325143),(900,1035927980054863896),(902,3514653),(903,70125962584325900429492356),(904,1947304454500553425822304321011718),(905,9408879926765283516582),(908,3416379),(909,65894279507321682803384404),(910,3252517),(911,1338767792904755849467804898082820),(913,3252519),(915,3350823),(916,13134644785965663854597),(918,3449129),(919,1117019715610091605),(920,3547433),(921,3219755),(924,3350827),(926,3481901),(927,3547437),(928,3416373),(930,2398315446753187594260),(931,4612235504314728464413),(934,238047958835220),(935,3383607),(937,3449143),(938,3547447),(939,3383611),(940,3187055),(943,3350847),(944,1026909785281298532),(949,3547457),(950,14499618272979467206722),(951,207996898847158477818741964804),(952,3252549),(954,3252551),(956,140203705983159),(957,15385147566806989709348),(958,14610298737421724516418),(959,855785096552456355),(960,963859390498111574),(961,208915598884909),(962,954852191243370580),(965,1040435979809480854),(966,3449173),(967,59243748473242993885773957),(968,37782326356633139330547744),(970,1387155418031357977),(973,1765463836863447070),(975,810737003167514676),(976,3514721),(977,864780198695960640),(979,37782916814576383626125348),(980,3449189),(981,3121509),(983,292187098716354298092433571910),(985,819744202422255670),(987,136350314676356),(990,729666712316706840),(993,1711436585125912605),(996,1134996176338190460),(997,4612172439626294001684),(999,37783433399989785114329138),(1000,8154447273364171366557),(1001,4612140911130032021512),(1002,11437512784544503603222),(1003,119697676230353639839383581),(1004,208915598516253),(1005,1582191373794258791636246970105860),(1006,1026913082406707240),(1008,124826092412248034099478578),(1010,1396180759362289671),(1011,208915598639181),(1016,62870636635070970534658181),(1019,208915598680141),(1027,1441205211434975257),(1028,517249968874847473924858459855352206852102),(1029,136349643186261),(1031,14631403655),(1034,136353669718103),(1036,2548021),(1038,4353710854812477866004),(1040,16040902801),(1057,208915598762029),(1071,56523776100114064710279313),(1087,117659959255191),(1094,1035927981128605736),(1106,881488572200419183259267137589),(1113,900819986736922649),(1114,415961757322706005379592093700),(1121,886422498893990014449064140901),(1127,13422788680),(1133,126458199982199),(1137,4612172464367923232816),(1138,1121502422638190758),(1139,3434420939639401343435736071774076892465905668),(1140,107605761626497342771732516),(1141,423332035604668458008967032172087485792262),(1142,2150185509078721673959301611405318),(1146,118781573940590636859768898),(1147,1523770),(1150,8523251546599267180693),(1151,16711122996),(1154,119860459208768),(1159,284378992093234247449779208708134702832377378155773958),(1164,13577290084189959888941),(1166,13577290084189959725097),(1168,16644784332),(1170,11438129791437348708377),(1172,175928370536465),(1175,1441187619047579689),(1177,2150098839976533167854894152990724),(1179,13134536690777708666916),(1189,175926223028265),(1194,9187383869000824160409),(1196,138553096503420),(1198,1441187618846335024),(1208,1035953270835568740),(1217,9298276022963176644649),(1222,1135033562149388407),(1227,175926223028269),(1228,7379512873936181411912),(1229,208915598770235),(1230,3449141),(1231,2150158270771006118228631549427716),(1232,169328482099220),(1233,169328750534692),(1234,3481957),(1235,2924853),(1236,32644834507279761295163428),(1237,25942680000359466078481550488527759928556655788036),(1238,136904768495785),(1239,25942680003081725013854013281011702741382419578886),(1240,31434469602905265302405128),(1241,2629943),(1242,3383655),(1243,2941285),(1244,33249445000048514215288873),(1245,3416445),(1246,3121473),(1247,209461327675424),(1248,272379453477299949089772404809),(1249,169328750534676),(1250,1026930672914833433),(1251,3514709),(1252,3121461),(1253,37783433354950487688232980),(1254,37783433354950488090910740),(1255,1387164214258737193),(1256,1013416030708703366),(1257,1387164214124494893),(1258,1387137825644060713),(1259,11400650846886532259876),(1260,15237560108916392214578),(1261,1387141124380270633),(1262,1711436586065502237),(1263,3121467),(1264,17114341559),(1265,3547445),(1266,1441187617638162457),(1267,100065961246871),(1269,855785096552325267),(1270,3121521),(1271,1387155418031472665),(1272,209461327560736),(1273,2089023),(1274,2150158270771006118235229424582662),(1275,8560118009301034098824),(1276,1148554258784198775),(1277,833265447134036008),(1278,61146678563863869729240144123164606480),(1279,954858789118541908),(1280,101716168220736),(1281,101716168220724),(1282,7859141738347287961736),(1283,2629941),(1284,136353669718041),(1285,2531629),(1286,1040449724912951465),(1287,14020088513050138288157),(1288,1711436585125978141),(1289,85838345315523856779345932),(1290,17114341563),(1291,125357278396474),(1292,3416421),(1293,3023205),(1294,869292046204256390),(1295,37783433354926297895436300),(1296,13134568225872584286281),(1297,828762947555868816),(1298,105015240040582),(1299,869295345141883030),(1300,11437512784544503603238),(1301,11400556267445663858724),(1302,257522661737762750684671016980),(1303,12752093228),(1304,70125113858429536483459204),(1305,9408888943311595176119),(1306,3800484171886946000916),(1307,1387138925356941332),(1308,89464347758918368374235141),(1309,1607853794636169308),(1311,8818588603513530818696),(1312,208915598639163),(1313,1711436583582261277),(1314,127008023060630),(1315,11806208973589176516640),(1316,6899906537417474179206),(1318,1148519072331456662),(1319,138555176222804),(1320,70125113957523573907423377),(1321,869298094726308013),(1322,103366643630143),(1323,71333560175304735051776163),(1324,136904768299161),(1325,136902688047273),(1326,7010586999660439797894),(1327,1148524020670529670),(1328,77076142272406910624071814),(1329,9150332714179885711432),(1330,107599010167705960976916521),(1331,6085460710890110692861538700902412),(1332,1711436584656273453),(1333,136902687924377),(1334,10920801280799883427865),(1335,1148521271623278762),(1336,1148520721666203798),(1337,16644481148),(1338,563015381141594153),(1339,7121298999747529793705),(1340,2398315447853504561184),(1343,1148522920890466438),(1344,37782916774040687840886804),(1345,855786745685713050),(1346,11585104753182225391642),(1347,139104865755357),(1348,842259452048605331),(1349,208915598639155),(1350,855787295844180131),(1351,58337459977440638203617416),(1352,1117018063993380901),(1353,196266382737444),(1354,136353669718089),(1355,12148080680),(1356,1582191373794443236556237485244420),(1357,136904835784873),(1358,169882936098924),(1359,139102986403949),(1360,292179540974397115527594188822),(1361,13577290084191100600337),(1362,13577290084191100739601),(1363,419240837358325359305714266051415610802180),(1364,1040449724912951449),(1365,15503909065),(1366,14429905049),(1367,136903627571369),(1368,37782326446710079546081300),(1369,136903627563177),(1370,8523265057397478129798),(1371,14429708441),(1372,869299193029795985),(1373,16980574308),(1374,107598788725701835930017828),(1375,89464311009554755215458312),(1376,89464311135655545251635236),(1377,208915598770275),(1378,114861087508179586827198500),(1379,4612172442925231693872),(1380,562985691509088301),(1381,14295564328),(1382,1040457422434017446),(1383,968375087236694169),(1384,940942028867007175288410570788),(1385,11437512782895236112425),(1386,968378385771602073),(1387,175926222888992),(1388,13134568224771998818340),(1389,118210789040281),(1390,11363649243207575085076),(1391,13134568224772870971428),(1392,963886881912307737),(1393,1040435979876753577),(1394,58336906516562834594365585),(1395,71334187369105191335133341),(1396,11843273600171703156777),(1397,208915598884965),(1399,37783433354957087979618372),(1400,108203214751036999385817126),(1401,123709756498077),(1402,11437373172956055093273),(1403,123709353623709),(1404,4612235516962534981680),(1405,3800322043400073584676),(1406,169328482099236),(1407,70126220901794979903774873),(1408,9187383881097264046233),(1409,14056905430107817787428),(1410,37782916828106975730884644),(1412,11437512780696078565398),(1413,2081021),(1414,4612235518062315241520),(1415,17047691364),(1416,10920927384338698674184),(1417,139654687629337),(1418,35665710034614559919357984),(1419,17047691316),(1420,9334921800491069710505),(1421,139653413257335),(1422,1387176308752285716),(1423,70125113957525223174881433),(1424,8043699260422309838920),(1425,1711436585126076501),(1426,208915598630941),(1427,66497856896837421186056339),(1428,842268249215500451),(1429,56826413396899792099238028),(1430,1761303),(1431,17114292407),(1433,13577290084191100805168),(1434,208915598639149),(1435,62870636635070971071570060),(1436,140200685731974),(1437,169334790332466),(1438,7932928714642595979400),(1439,123708548317329),(1440,1148522920622030982),(1441,1387138925357015081),(1442,1026913077574344741),(1443,37782916828106975730901028),(1444,869299743725060230),(1445,7121289990347640987785),(1446,7822230225905956069522),(1447,14429659283),(1448,257507548283359593711190442004),(1449,7121289985950198530201),(1450,56825896815999337094086801),(1451,1657439569086054448),(1452,11437445230550093045801),(1453,9298226489421435977940),(1454,1026915284315185189),(1455,869299743993495686),(1456,140203706032315),(1457,8412471985915394564120),(1458,7416419872882147139732),(1459,106115691372688),(1460,7010591510958057963664),(1461,1121524415822626856),(1462,855787295844196525),(1463,855787295844049043),(1464,1040434329870999715),(1465,136904835653801),(1466,13134568226422339821604),(1467,517249968732870609721648164368748143329286),(1468,6789181034780523896965),(1469,119997251088368065889599494),(1470,107598382910851808959569961),(1471,9408708773487305949344),(1472,108203214782563847118823462),(1473,138555176222820),(1474,767598088512570927582359773234),(1475,1135023662652203033),(1476,1135024762163732505),(1478,13577952160616062713904),(1479,7416419866284607570065),(1480,9408875411621388148896),(1481,8560230603689764896913),(1482,13134969046789176180772),(1483,37782990615083270971883568),(1484,16040927399),(1485,107599010100150317097525289),(1486,982954919004746136508650536964),(1487,13134568225872584024105),(1488,19647000139807061178581012),(1489,11400556238304780255240),(1490,76471679362600695548346502),(1491,75262753561000464883122310),(1493,111232982469230343773233200),(1494,93546062451159088094922321490890741462446933677228036),(1496,732932442903541832069157298212),(1497,16644579511),(1498,16644579382),(1499,9924807708507631837218),(1500,13577290080341199290409),(1501,1387155418434150425),(1502,6936804533563640938629),(1503,16979918888),(1504,11275305000),(1505,7971868418978875625020946746196004),(1506,1860053724232704050),(1507,1441187618846269481),(1508,1441205211435089949),(1509,2150158270771006118239079124484100),(1511,108207679151342560238952546),(1512,1148524020201087126),(1513,1148524020133961878),(1514,11437512782895235981337),(1515,49187399129987718660769329979488223240),(1516,10920940892388331905032),(1518,89464348029139843910148101),(1519,7261909810680061145035885890830374),(1520,980472087565787576298069237766),(1523,1441187618107891729),(1526,12961311729172319095035640455412973574),(1527,20771236167982662500094916836267859974),(1528,58337423101966889293914246),(1529,11031504262140027600902),(1530,77076142290422958602297478),(1531,732917934022602852660830085156),(1532,13134568228071808999492),(1533,96725650673923516201844767),(1534,229256563753019),(1536,13134563722822712401961),(1537,8523404677778193956936),(1538,119686534117683002794442758),(1539,9187527986383426224180),(1540,4612235514761900826665),(1541,169882935853115),(1542,4612235516959112183844),(1543,4612235513110821486633),(1544,4612235518062315241552),(1545,196271215165548),(1546,37783433336941040000933929),(1547,124830999246169991707115590),(1548,7416374830838089588870),(1549,4612172457769041264672),(1550,463926290647719977),(1551,262469585527588075253608267780),(1552,824258248752439446),(1553,123709756711072),(1554,819743653069250706),(1555,1607831799772512281),(1556,936859236700323909),(1557,11544125607),(1558,11363649242107861958661),(1559,63140865323836744350787136037151031302),(1560,140200484659367),(1561,3023169),(1563,1441205211435032607),(1564,14056968488198980911154),(1565,9408852893623720870025),(1566,8707908163813372436644),(1567,1445715960774066224),(1568,11400637341584805478450),(1569,35666447904377508301316118),(1570,2089190),(1571,10920801279150615986201),(1572,2535571098588731946571302363709446),(1573,7121289990348245041297),(1575,17114644673),(1577,13577299091390623776813),(1578,29319587364910404303454237),(1579,13577299087540454031401),(1580,193137688850243783865464389638),(1581,529893954117180536241205207176),(1582,14315015690164528848900),(1583,1582216129874555527191914881269764),(1584,89464347812967062064930824),(1585,119997251088368065554096134),(1587,7221052862712165347956814435360866),(1588,828746453202771991),(1589,954846687443263509),(1590,4612235513112633614384),(1591,25502392427),(1593,1657381293090267177),(1594,10920927384338698674214),(1595,107605761608481292780216356),(1597,7416482938120404344968),(1598,208915598770227),(1599,1387137825643929619),(1600,37782916828102027123204137),(1601,1441205211434917905),(1602,1711436585126076507),(1603,13134644787616005259300),(1604,435579043897361967706576557386363226685446),(1605,10920936398134553395236),(1606,170159130148023111424760974616437864136710),(1607,980563363679120083354257047618),(1608,37782916828106975730901037),(1609,208915598680155),(1611,8053089726611606117099180201844742),(1612,32644797613767974376046633),(1613,175934678769712),(1615,982944339723124794798035222532),(1617,1026938374999433316),(1618,828749752879448200),(1619,6752269527286323290248),(1620,963880283634851912),(1621,175926222757905),(1622,140203236270255),(1623,7010591510957521100953),(1625,13134568226422340083780),(1626,963880279406862408),(1627,8560118005452542083217),(1628,963862685744275496),(1631,128106528039079),(1632,1040432681274597526),(1633,136904701305001),(1634,16710795316),(1635,6789217065776431997076),(1636,1878069769794969629),(1637,1603340847884836900),(1638,1603350193733672996),(1640,954868685662224433),(1641,9187487456735156240438),(1643,136902688121001),(1644,8449514110450958409861),(1645,140203169079430),(1646,8449545644995675234437),(1647,70124486732196270763475077),(1648,8560118007651766509701),(1649,563017030543646756),(1650,1148519072331587753),(1651,12349530247),(1652,37782916828106973113630756),(1654,11363649242107862163476),(1655,17114644654),(1657,101167352037535),(1658,1116976276176281621),(1659,980563363679120080605477978178),(1660,229256563884124),(1661,1035944474742546516),(1662,70124818809616195195641989),(1663,1603338098971156525),(1664,842274297670394025),(1665,1135032457738616877),(1667,140203370799319),(1668,1117009816449163413),(1669,1117001571521208406),(1670,1117001571520749641),(1671,13134568225872584187940),(1672,4612154448318535475241),(1673,628940037776913479627451900052),(1674,107598235323386771469148165),(1675,169882935984220),(1676,35665710021103761037115412),(1677,31435797993673398440861737),(1678,1035923583283822759),(1679,869299193969320086),(1680,119988322805682997972582406),(1682,1711436585126076493),(1683,1711436584656314445),(1685,986392784616775837),(1686,56826413396900891879309452),(1687,136904768495769),(1688,37783433323401100503883788),(1689,11363649245406598373396),(1690,1035951071812313184),(1691,12215296054),(1693,1878069770264682516),(1694,208915598860396),(1695,30527775301252385926938665),(1696,2398315446753187569689),(1697,139653413519479),(1698,125357748199465),(1700,881482829618542760213879627849),(1701,138555109965933),(1702,1121519465940123673),(1704,139652205445145),(1705,1144051210186719272),(1706,16644874324),(1707,11437373172956055117849),(1708,1135023662652006425),(1709,1134990677303369813),(1711,1008898681950707761),(1712,16913178748),(1713,810740296265924657),(1714,963886880704618580),(1715,139651399196697),(1716,9187442433390313767048),(1717,1026938369496227865),(1719,1745020),(1720,16644620374),(1721,16644743268),(1722,1013430874115645574),(1723,1026938369496326229),(1724,208915598860389),(1725,123159933714528),(1727,1135023667752697881),(1728,16644874364),(1731,136354945753160),(1732,1117019715609993241),(1735,136352864313369)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19240f38a870b4d 0xc3216bc8290d62 0x1d1c4b343718d62 0x24842be8c2310da) (w 0x79c2d485a709b6 0x198433383710c92 0x25f416b89911052 0x2374347898b024a)) (q (w 0xc3400388530272 0xec442b405580aa 0x189451d8a64824b 0xdc629f896a8273) (w 0x1a5c2ef867b0de5 0x17f42fd8007024a 0x1c09286790d2e 0xe64519869686e7))) (q (q (w 0xdcc4f085828de7 0x66c4224583800e 0x213c33d8aab1092 0xebc5b188350b06) (w 0x20ea0cdc0070cf2 0x1eb44f18a33139e 0x20d45b18845157a 0x212434b85fd0bf6)) (q (w 0x1c427819b0cf6 0x34bc0cdc67906e6 0x19dc6bc85068b07 0x359455e87a90fd2) (w 0x8a42fd8ca90cf6 0x328c2c185fd04fe 0x9fe33c83730de6 0x1a5a283c5491289)))) (q (q (q (w 0x66c1d8827f1a0e 0x12b4249419b86e6 0x339c68f8adb1692 0x350c58d81310d2e) (w 0x2784092c12510ae 0x9fe003819b0e12 0x198453581391119 0x15240a941398bbe)) (q (w 0x34d44c685670272 0x19e44f0897119f6 0x49433d86770d2e 0x9fc1d880070336) (w 0x7ec5c8413980aa 0x12ac24941538762 0x54c46d85330b52 0x9fc09c8d2f03f6))) (q (q (w 0x154003819b024a 0x7dc0f2809c824b 0x54e23482b68273 0x10dc5008983111d) (w 0x494429805512ce 0x1984604419b800e 0xade26f859284ff 0x17e21b9cb030d4d)) (q (w 0x14d2234c829195a 0x229c1368a8f029a 0x42c07e8ced0f6e 0x1fbc4f1846901b2) (w 0x199c53a888f0d4e 0x1c42989850cc2 0xc32234c12500aa 0xb52256c05513c2))))) (q (q (q (q (w 0xc3226fc62f00ee 0x199c54945838d6a 0x10dc500888f1522 0xd6c00388530cfe) (w 0x361a317c055024a 0x259c31786f3957a 0x1a444b989850d02 0x223c54884ad11ba)) (q (w 0x214c33f84371402 0xd6c0928055000e 0x1bf634089668c5f 0x214c0af80690c71) (w 0x1bca384c007024a 0x1a444b98749134a 0x1bf43338a9106be 0x261425688dd06b6))) (q (q (w 0x18e2379c1250cfe 0x45401b8cfd0bfe 0x28742fc845907e2 0x1c2409586f3111e) (w 0x25f42c1842314be 0x1bf428e897305ae 0x12b446e86910c5e 0xc344148cad0272)) (q (w 0x154092800710a6 0x66e0cd82d786b6 0x1a44186c53512e5 0x214c02a839711ba) (w 0x612256c125000e 0x9fc43688a700fe 0x198433384fd0e8e 0x10dc500888f0be6)))) (q (q (q (w 0x494003885300aa 0x964237815284ff 0x1d5c4e3837b0a52 0x270c3a1874b0e9e) (w 0x24b44a9866501e6 0x10dc500888f104e 0x1c429839711ba 0x6120a9c12500aa)) (q (w 0x54c2d4886d016a 0x9fc4be85a70ab6 0x12b408b812b029e 0xb5c4c88aab1286) (w 0xe5c46e869112e6 0x10040cd800710a6 0x106447b84470846 0x264c2c18a5f013e))) (q (q (w 0x2d6092882900aa 0x264a0a9c12d1499 0x66e092805513f2 0x57c61d854912f9) (w 0x160c5558943016a 0x214c4c9819b00aa 0x66a13fc125000e 0x272a237c1250e5e)) (q (w 0xe42e785c30c32 0x4541fe8533049e 0x58435880d9032e 0x25f42d38c3b0ab6) (w 0x259c13f812b08de 0x198433384590d0a 0x2d4003885306b6 0x264c2c184190336)))))) (q (q (q (q (q (w 0x49416b899100aa 0x18b406c87ca84ff 0x229c44781610442 0x9fc1978a1d0172) (w 0x108c05a800710a6 0x106447b882914be 0x264402a89930b06 0x6e213fc12505ae)) (q (w 0x3641b285ff042a 0x15242fc89e31286 0x1a9c4b3888f0fde 0x1984333846914ea) (w 0x1c429819b016a 0x108413f89850c4a 0x264c2c1882914be 0x49416b899100aa))) (q (q (w 0x454018888e8373 0x15f454885d50b9e 0x248454085331846 0x584358850901b2) (w 0x169c61d85a90ab6 0x23dc0dc897d169e 0x18942c1841914be 0x214c414805506b6)) (q (w 0x264c16b8991000e 0x9fc4c2819b016a 0x32b409c4031824a 0x20a402a89930062) (w 0x1e003812510a6 0x1c4c5868f1769 0x25da003c055024a 0x159c5204031955a)))) (q (q (q (w 0x2d6021864a80ab 0x49600780190db9 0x66e20f8ab90be9 0x12c20dcc21f0d7d) (w 0x14d213fc0330076 0x6ac38341338266 0x8ec12487b68357 0x11a618d8ba085af)) (q (w 0x11be07c81030f09 0x12b607c81030f01 0x12c607d81090f6d 0xd7a237c10708dd) (w 0x160e69085098d16 0x17560e281d10d91 0x1e120b7c16f019d 0x31c07b462f848a))) (q (q (w 0x10145f982ba818f 0x27641e183c70b5e 0xc6c222464b8eae 0x5d45aa809c8cc3) (w 0x11c60c46678022 0x1b7605287108d17 0x3472379c1df0331 0xc061e583850602)) (q (w 0x9961c182650715 0x5622c2c1df0b09 0x6a383c06703d6 0xa82384c10301f2) (w 0xce404e472f84de 0x1f7e11c82a10662 0xf2193c3270d91 0x8a44d148518906))))) (q (q (q (q (w 0x1dbe266876e90c7 0x5740ad80b71445 0x17945cd488d8262 0xd3c63f48db8b5a) (w 0x5cc37945838b06 0x250615682128de7 0x25c633686691351 0x4a40af80bf1445)) (q (w 0x12d425984851462 0x1b41cd86050952 0x260e08587b68953 0x5724c6c04702b9) (w 0x26a607d815d8252 0x1e3e242824f0f1d 0xd9a4e5cbc717d9 0x19dc4ca49e9845e))) (q (q (w 0x260429e803093f3 0x354c34b403192d6 0x28f633d89929467 0x23d437640318062) (w 0x1b8423a805891eb 0xf42ab82b69497 0xade04181a10332 0x1eda2abc4750b79)) (q (w 0x2b43884a658226 0x134626885c0815b 0x257253ac12b1511 0x10c1bd495d8652) (w 0x72c26e437b8082 0x29ee07989a089bb 0x1e3a53ac0f914e9 0x8ac2ab478f80c6)))) (q (q (q (w 0x136401d84b28aaf 0x110e190844294fb 0x3cc543c4e7087d 0x295e11f8a569513) (w 0x2ef255ec25f1701 0x6ec0c04aed8212 0xd7a0ddc3cb07a2 0x34b2581c4270436)) (q (w 0x8e43d94b078662 0xd1449b47b3848a 0xd1611786290646 0x246258dc0f51859) (w 0x24662f6862909fa 0x14223a3c3490e8d 0x142637686c9192e 0x160c1934b31838a))) (q (q (w 0xc9e3b589e3088a 0x2bf25a4c25f1915 0x18cc68b4a2b9456 0x105c6444b5593a6) (w 0x159c35688430c6e 0x31246444417986e 0xd8c1434b8b986e 0x13ca1b1cc371906)) (q (w 0x1e3e0898a750f1e 0x1e3c43880f31561 0xd244c48b8b099a 0x1a6452088fb0d5a) (w 0x1aa434d84171156 0x20bc49a895b0ace 0x24542b386ad0c4a 0x296220bc98111c2))))))) (q (q (q (q (q (q (w 0x3941b188931aa6 0x1fbc4f18afd1342 0x256c49a882f082e 0x245458589951326) (w 0x14f44bb803111c2 0x25ac4c08549128e 0x2d544e78bac86c7 0x1a6434d86791312)) (q (w 0x1aa435680f501ca 0x1d044dd8d3b15fa 0x20bc1a483630eca 0xc4470895b126a) (w 0x25ac4c085671326 0x331a018cb0b132a 0xc458b4363820a 0xc64c9867b1326))) (q (q (w 0xd7a20bc4cb09a1 0x9cc20944cd884e 0x1dc423b44138bfa 0xd842b08bca89a3) (w 0x249a3c7c7411a76 0x2ac6230845b0b7e 0x24aa58bc01f18bd 0x24ae48f8917148a)) (q (w 0x23da5c5c2ad059d 0x7543764b9186a2 0x8fc4f587b69737 0x6025d0c8a7049a) (w 0xf2c09682110982 0x4241c38385079a 0x27ac1c1836b020a 0x300410c82bc8303)))) (q (q (q (w 0xe0e16b888e8423 0xd8a4f5c5610d51 0x7442214ba98486 0x18946098c868887) (w 0x8fc3db4bad88da 0xc8c629424d849a 0x2ef60338160975f 0x14a25e5c12f02bd)) (q (w 0x17b45d64bcd9966 0x26f64de89dc975b 0x1e3e4dd8c6f0f1d 0x27762be858b002d) (w 0x2bf25edc5ef1a21 0x6721dcc9a10772 0x67a5f1c17513ba 0x11842dc4be583c6))) (q (q (w 0x2f645eb4be988b6 0x252c503879497af 0x2f860e48be097b3 0x2c825f5c3c90331) (w 0x2cc2590c017001e 0x10f421f832d0632 0x27ba598c76b13c6 0x7245cd4bf38692)) (q (w 0xecc1d488389737 0x15c431886a48753 0x302604187b697ff 0xfc36e4c138342) (w 0x2dc4258836a8dbb 0x2dc612183a707ba 0x2725d4c3a71751 0xd4c1bb4c198662))))) (q (q (q (q (w 0x30b60e8844486a7 0x30d6072834f06c1 0xa8261dc66f0a51 0xf9c2444c4d80ce) (w 0x28a60038a288913 0x2b923eac0070fa9 0xf7452b4ae583ee 0x26a61c989a894af)) (q (w 0x2cfa578c68d15e1 0x1c6214b3f83f2 0x2a860038aa09887 0x1f7a628c0071a31) (w 0x179455e47df8026 0x6061c98180957b 0x2f8a5b8c67d16e1 0x1c40e4be387c2))) (q (q (w 0x31960898d12903b 0x2c5a333c3e10ccd 0x13a40564b178142 0xa1e0038286815b) (w 0x2702274c0071629 0x1c37745e78bce 0x88e33282228ddf 0x2af2332c5ff15fd)) (q (w 0xfc58b49c18d1e 0x1e9e11487a6957b 0x2f32111c5130445 0x304a313c4730c4e) (w 0x19b41bb4aff856a 0x2c5e056865e962b 0x2f364ba813110a9 0x229c1ee8ba10301)))) (q (q (q (w 0x1c9c3e041818726 0x40408887bc8e4f 0x304e50385829743 0x2d6202dc10b00b5) (w 0x2bf2638c9cf1032 0x229a503c997140e 0xec2314c798226 0x260e07e89828077)) (q (w 0x1d0a23ec57908f9 0x4440d04579978a 0x7340738a8698ff 0x322e073881c950f) (w 0x217a2d9c5b30b8d 0x2f925f5c07f17d6 0x188c3804be5810e 0x2f8c60446238c6e))) (q (q (w 0x302608983e10342 0x156264ac55d0c45 0x8bc6a04c9793ce 0x34246044c9d8646) (w 0x2e565ca84b29813 0x281a650c26b0f6d 0x16414a4a07845e 0x4400487bc9953)) (q (w 0x32ce07983669963 0xd9a581cb030d81 0x2c0c65dc0f5045a 0xd2c62089c2997b) (w 0x27ae34d89ea9883 0x10923f3c5710fcd 0x1f9c6174cc78d0e 0x18c43564ccf93d6)))))) (q (q (q (q (q (w 0x27ac30f89f50ae2 0x28be5418a2e8c63 0xb6a31bc6370d59 0x128c2814a838d6a) (w 0x22c17b865b0cae 0xb3c01280788947 0x1004541402585a2 0x15c62b886369507)) (q (w 0x2f9a31bc67d0f6d 0x1f9c5f3c9f5185e 0x16dc4534cd598de 0x1a6c34c8be68b6f) (w 0x33ae4f5899e97cf 0x33563b387e919a9 0x153449d4cf193d6 0x335267dc39d14b6))) (q (q (w 0x1fa44f5882712a6 0x1054505879499ab 0x75462c4cfd8442 0x3b42348cfd0392) (w 0x1f9c3c74c598c5a 0x1e3e3b282271376 0x33f619484450e8a 0x2674678c7e919e1)) (q (w 0x10242058bf31a0b 0x24d44ad882f11c2 0x341e4f98a831192 0x119c2e689b70b71) (w 0x1ac25a84b7091a 0x18942f085ad0a16 0x26244c78b6904ae 0x28343038135070a)))) (q (q (q (w 0x23ec1ce8d010cf2 0x145402f84f2826b 0xf845248d2b16de 0x73430088710226) (w 0x316467e89891156 0xdb409a889317de 0x25dc2a689471a0e 0x24d4418895b105e)) (q (w 0x152c4c080ed000e 0x2a0c46488fb1326 0x17e2a089f30802 0x10142038d051775) (w 0x256c464893500be 0x17e54189f3105e 0x25fa09ac569031d 0xa3a455c86f0b16))) (q (q (w 0x1932506c5ef044a 0x100c46f4305860a 0x23c420188d69493 0x1d0c3a789249507) (w 0x2da633c8978924b 0x17c62ccb0b1329 0x724667405f93e6 0x1a9a67ec43f087a)) (q (w 0xb1410949bf937e 0x34162148384858b 0x2fcc2e5899d19a9 0x341e462892d11ba) (w 0x34464628bf311b9 0x267408d87671a0d 0x231446e8d111886 0x172c6784d0780be))))) (q (q (q (q (w 0x46c4ce876719e3 0x2992688cc4317e6 0x81436088f7003a 0x318c61a89ef1776) (w 0x229c66a8be1133a 0x10f44cb81c90632 0x24b44a9805f087e 0x2eec2d24205904e)) (q (w 0x4cc10287650e82 0x4ce436854112e6 0x232a102c69d1881 0x3142465c3490696) (w 0x8bc56c4a65822e 0x228449e897915b3 0x26f64de843e9883 0x2de51280b70551))) (q (q (w 0x26444de869d0b49 0xf024dec1cd00be 0x189460d4c638406 0xddc3368aea99ab) (w 0x1d8c3b2874f1376 0xd4c23a85b89a27 0x1f8c3f4874f0f52 0x172c0e48b9b199e)) (q (w 0x45c689843f087a 0x178434785ad0a6a 0x26146a588dd1316 0x17c4138953125a) (w 0x362433e86870d06 0x19f434189910cfa 0x1dac3f48cfc86a7 0x333e02f87ad0f52)))) (q (q (q (w 0xdac11a81ff01fd 0x2f841c883f30e3a 0xc64447886d114e 0x10f44a581cd0646) (w 0x1ab43f7876b087e 0x16e410a84750a46 0x17c2d685e11996 0x352c4c2835306b6)) (q (w 0x24b466786870d06 0x3fe33e882712a6 0x19f407f8d891315 0x3fe341867d1322) (w 0x231468389bd0265 0x22da099c6a301fe 0x207445942358a9a 0x1a5c1bf823501da))) (q (q (w 0x2744108aab0b9e 0x13435881170616 0x1ad42998535037a 0x4ce07f805f0266) (w 0x854450860714a1 0x35246668cff127a 0x23120dec62512f6 0x19dc46f423591fe)) (q (w 0x2cb4621435391ba 0x26421bfc23506a6 0x19dc55d43919706 0x336a1c8c3910e3b) (w 0x363a410c5350092 0x20845558d7f0cee 0x3fc02f851d06fe 0x15044b940ff8266)))))))) (q (q (q (q (q (q (q (w 0xdfe07f867d0267 0x3fc410c5411179 0x23fc539437f86fe 0x3fc0994235846a) (w 0x253448f8d1091ff 0x150402f88d51036 0x221a4bdc37f01fe 0x247c4b78bef19f6)) (q (w 0x150433c881b129a 0xdfc07f88ff12f6 0x23fc33b8b8886ff 0x25d207fc0ff06fe) (w 0x1a1c4c2437f8d06 0x25362e2864c91ff 0x24d44ad882f19e1 0x17c621811b01fe))) (q (q (w 0x25ee5f9899d0ece 0x17c4a5878f17b1 0x3fc49a895b105e 0x1534519405f81da) (w 0x17c4708893073a 0x19f44ca88c912f6 0x17e07f89930cee 0x17602e82450079)) (q (w 0x2dbc00b842b17c9 0x2b4207fc17513ba 0x2faa3c7ca191376 0x25ee04e81e30672) (w 0x2e724dec01709e5 0x47418649dd8466 0x26cc3ea430d822e 0x2ba519c43f1367)))) (q (q (q (w 0x2a9c4cf84c900e6 0x8b434d814501ba 0x31bc204840b0436 0x28cc57e86a71342) (w 0x26ec34486ad118a 0x11143b287690e82 0x264418683230c5a 0x24b44b388a711ba)) (q (w 0x1ce02f882712a6 0x1d044e9867912c5 0x33441a484450eca 0x17c21b889d1176) (w 0x2ebc6818656815f 0x27cc51941458646 0x19ec05744c9823a 0x294633d88d2815f))) (q (q (w 0x1cc02f867d015e 0x2be4d9899680e7 0x26ce57e822d154d 0x1a2446289f3015d) (w 0x229c02f830d12ce 0x2d544b14a7391ba 0xd242d3855b0cf2 0x19ec0e0805f1176)) (q (w 0x2bf410d89b2954f 0xb5410182bc9577 0x1a9c5f384d305a2 0x134e421862d0d5a) (w 0x18cc568c22f1a1d 0x1d9c3f484d29707 0x2aec3a4899d0e7a 0x102421c86ed0e66))))) (q (q (q (q (w 0x253c49181d50392 0x4fc2734439903e 0x22fc21c80af132e 0x2be33e83bd154e) (w 0x2bc44e8af71141 0x17c528805f0382 0x293a057c05f149e 0x22721dec05f1592)) (q (w 0x17c1de84398cf6 0x17c05788f714a2 0x259a039c07314e6 0xef602f80af8d12) (w 0xc8440489c91575 0x306a273c40b0812 0x1a6c311899f0ad6 0x37436086cb191e))) (q (q (w 0x2684421821b045a 0x1d943a089bb15fa 0x2aea2b5c1d7100e 0x10fc08d87650e82) (w 0xc4447584e706ee 0x1c1a4856b0642 0x23744c883bd118a 0x209c4a9892d114e)) (q (w 0x1e0a273c07303ae 0xc444d947838d3a 0x15ac08d821b0642 0x246c45d87d515fa) (w 0x1d943a0805f1292 0x10fc3b1874f06f6 0xc864f9867b03ae 0x19f4190805f149d)))) (q (q (q (w 0x1aea039c07309ce 0x17c21c42018402 0x2942039c07309ce 0x374581432180be) (w 0x1cc19040dd86c2 0x17c37e407389ce 0xdee1178afc8643 0x1cc33b832100e5)) (q (w 0x101407588e680e7 0x265c4e189a303aa 0x1dac4f18bfb088a 0x1a9c3f187ef0eae) (w 0x1a741a5862d0646 0x254c4138b2f11ee 0x26441de88c5125a 0x109c06e44e7914e))) (q (q (w 0x139e273807281bb 0x139a2b5cc231241 0x139e02f89670d02 0x3314117897119c5) (w 0x258c66189650bc2 0x1cc273867900be 0x35ea039c05f12d2 0x246235dc58f0afe)) (q (w 0x19ec03948e79866 0x18a44c3407389ce 0x139c03986790c5a 0x1cc02f84c480e7) (w 0x10e4273407389ce 0x33fa039c07300be 0x1ca1e7c22f079e 0x1a9a039c4e70cee)))))) (q (q (q (q (q (w 0x1d3c4dd8d3d162a 0x139e21f87630eca 0x2b5a475c1790f6d 0x22424d9c99d0ece) (w 0x27244e14a738cee 0x3743eb4aa79482 0x1d9411687411376 0xc8c31684451a82)) (q (w 0x254c4138689118a 0x229c02f8967125a 0x2644039886d039a 0x327445d40dd8642) (w 0x37433c867d12c6 0x1cc02f8865113a 0x21b2039c0dd0cf6 0x28cc54381c115ee))) (q (q (w 0x17c4b3830d13e6 0x27cc54c8a3281bb 0x8cc10f8319065a 0x17b427e8ce9191a) (w 0xd244968953104e 0x30641514a8783ae 0x2cb451942a3996e 0x39c4d04a9983ae)) (q (w 0x25f44f98a9895af 0x23741de88c501ba 0x161c0898c0881bb 0x2c566a58ac69533) (w 0x2e7641481e31531 0x250c032c06510a1 0x352c5ce897d150e 0x9145838685130a)))) (q (q (q (w 0x2dbc68487b70106 0x223c03983e10226 0x23dc4c8805f12ce 0x30ba543c4010806) (w 0x11145928c490f86 0x26844ce87670fd2 0x102c543886d01ce 0x24b44a988271466)) (q (w 0x243c35347c39322 0x1a7438c89bb0ec6 0x355c47b87510e9e 0x21b44be8a871532) (w 0x7040e681c903ae 0x254c41380730f86 0x47402f8967125a 0xef446289910692))) (q (q (w 0xc8446e80dd12e6 0x154c075823681bb 0x1a9c10186110192 0xf0c4e189a31482) (w 0x1d5c3a089bb0782 0x1a7421f87630eca 0x82415d40eb8696 0x14642a98205078e)) (q (w 0x31bc35387371892 0xcb43ab87e9011a 0x2a9c3678743133a 0xd2c34e80071386) (w 0x1692104c405080e 0x254c41382c901d6 0x26441de88c5125a 0x8de03980dd13e6))))) (q (q (q (q (w 0x75c4368af712f9 0x259c11b81c1039a 0x17c4b3868100be 0xc863128962846f) (w 0x20721dec05f1989 0xef446989f3165a 0x26822d2c23700be 0x234c2d2895f124a)) (q (w 0x169611b805f077a 0x17c11b8ab31109 0x23dc10480ea8c23 0x205c4a482c9165e) (w 0x8dc03983bd1236 0x82602f861112be 0x10a453883e101a9 0x1afc0b6820681ab))) (q (q (w 0x345417a86ed0e06 0x26d44d28af10b8e 0x1d2428d85190eae 0xd2c4e182050e86) (w 0x219406a88f70d3a 0x8240e681c903aa 0x258c2f1848f0b5a 0x296c33c89651272)) (q (w 0x205c4a4813d1986 0x1cc1de80071236 0x257c11b8885073a 0x25a42d2805f0c22) (w 0x3fc317416d80be 0x2bcc215842d12f6 0x44c29986b5009a 0x138438d40ff87c2)))) (q (q (q (w 0xce437a805d10be 0x27cc0a08a328393 0x9140e44141877a 0x50446941c98106) (w 0x75c4b0414180be 0x31ac43280ff0282 0x17c09e80d9077a 0x1d442ad8bfc81ff)) (q (w 0x4fc4b083770b4e 0x100c07581c103ae 0x1c1a480ff11ee 0x8dc03982c9077a) (w 0x221448d88171292 0x17c469816d12d2 0x17c264895e81ff 0x9144bd413f877a))) (q (q (w 0x10ac21687850012 0x75c4b086b517c6 0x44c1f0813f0382 0x100c075413f80be) (w 0x219409f88f70286 0x234c07f83bd18d6 0x8dc03982c9027a 0x221448d88171292)) (q (w 0x5b406c805f12d2 0x2dbc0e4878481ff 0xf846738d2b0daa 0x10a468080d50226) (w 0xb240a180ea81ab 0x23dc48d88171292 0x10041ce886501aa 0x19f445d8c6b0d6a))))))) (q (q (q (q (q (q (w 0x4f40398237110a 0x5b407f805f01b2 0x8dc33d805f12d2 0x35634e88f680e7) (w 0x1ca075c9f31039 0x134a07fc2370cee 0x7543998abb1416 0x265c2228b9b0816)) (q (w 0x10f209fcac90b96 0x25e20a0c4090622 0x8a414a41438d0a 0x7261c7838482db) (w 0x7360fc81390061 0x1c4a0eac69d19c5 0x1244c641d784e2 0x8263198ac4840f))) (q (q (w 0x283211bc26b0fbd 0x275c58e4311863e 0x215a1dec62519c6 0x214a264c96b00be) (w 0x74c22244d381fe 0x146e1a589d28a33 0x10f421f81c5185d 0x19042d945a5964a)) (q (w 0xcb418c87108b67 0x18be12b89408c23 0x1aca367c113106d 0x311236ac3cb060a) (w 0x1dc43c446f58b8a 0xcac18b89f48e07 0x1c6e3d588da8e27 0x1bdc55f849f0b79)))) (q (q (q (w 0x1b4c2f882290b5a 0x127e56e8749134a 0x27620a4c1c10291 0x18fc32c45f18d3a) (w 0x1f7e110828e8f87 0x20761cf813114e1 0x33a44b8867106e5 0x217e51e896a86e7)) (q (w 0x1702487c05f01fe 0x246e31a82d5099e 0x169a492c9a716f9 0x108441489d108fa) (w 0x1e9c44749418cf6 0x24444628d4b130a 0x18943d349499322 0x100433d89488f4f))) (q (q (w 0x184421f49499282 0x1d5c3b58b3117f6 0x2b1c57587e30fde 0x29fa4b2c3490d3a) (w 0x134c4b288f7167e 0x23746a5898500e6 0x20a4496882712a6 0x19ec4c88911118a)) (q (w 0xa144a084010b2e 0x14b24a0c6811292 0x250433c848108fa 0xba45f649418d6a) (w 0xa4c09181210656 0x1b4c1bc8b590522 0x26843a187490e9e 0x97c24084af009e))))) (q (q (q (q (w 0x24b406c888f0c16 0xd240038953104e 0x12642ef898b11ba 0x52422b44818a5e) (w 0xc34039891114be 0xa7c14e806b10a6 0xd24414804f00da 0x1ae14288c511ba)) (q (w 0x119c2dc874d0f59 0x26142d6806b095e 0x36424086051a96 0x177c4c588c511ba) (w 0x15aa035c52f0932 0x1a1430541498a0a 0x8cc26887d6853f 0x16b42dc886d0996))) (q (q (w 0x261408386ad13ae 0xa1430284d31a96 0x26744d287e9053e 0x147448889a10e92) (w 0x24b44c880d9093a 0x177c4c588c512a6 0x20a4035850b1672 0x344612406b91ba)) (q (w 0x14d425585a90296 0x1ae03589731ae2 0x231446e830d01d5 0x12dc29585a281d7) (w 0x5540758852853f 0x3ae14f85a901b2 0x1a044a0806b0292 0x5fc21586b48293)))) (q (q (q (w 0x24842ac80d30326 0x1d9c4f240d38132 0x21b44d080dd133a 0x27440f188531222) (w 0x5242d080d303ce 0x36403580eb0a0a 0x1a0446e88291282 0x30bc616406b918a)) (q (w 0x31bc59287d913ea 0x34c20585a481a7 0x16aa06ec5cb0fb2 0x297c28581fd08fa) (w 0x1fa406e89110d6a 0x3644d0899d0ece 0x254c413892d1052 0x32b46ba40dd91ba))) (q (q (w 0x4fc63c40eb8b0e 0xca447b87670fd2 0x26842698c51133a 0x214c18680eb1222) (w 0x3744368d09020e 0x209c4a988dd00d6 0x26444628829125a 0x1ae4a080d90d02)) (q (w 0x1aa06ec22906e5 0x26dc687406b8cf6 0x18cc51d40eb95e2 0x11440fb8b5e827f) (w 0x4fc46d414988b2 0x107c0948d1e827f 0x5fe2b78b3482ab 0xb520c9c12b0a6d)))))) (q (q (q (q (q (w 0x88418f83651416 0x15c44f5877c83c7 0x17fc15341e79086 0x30d4675429f80da) (w 0x18942f685b8854f 0x2864112820888fb 0x325435344819376 0x1b465244ab8d52)) (q (w 0x20c63f44d18766 0xf0c4ef86a68a57 0x4a438385f48a6f 0x31342fa456b8736) (w 0x263a2b8c39b04d6 0x107450e45a1988a 0x82a383c45908a6 0x1d362d882590562))) (q (q (w 0x30a06fc16701bd 0xc7c02840338066 0x2506316891c80a3 0x5224a4cc831395) (w 0x18b4640497b875a 0x114c19d8b5e9317 0xeb4155498d88b2 0x2c0c0f3498f80da)) (q (w 0x272e1948518936f 0x101c20288f51481 0x8bc3148b74880b 0x289c09c48f593a6) (w 0x27460368131167a 0x23d24efc5830ef9 0x1d044ef48f59432 0x1d945928c6f0fb2)))) (q (q (q (w 0xa1e143894b0fde 0x18cc3688b0513a9 0x1c9e393859493bf 0x2d7a4dbcc35136d) (w 0xf6c0a48453067a 0x107c41849e5875a 0x20a41cf83889417 0xe26402804b0092)) (q (w 0x32c402f867b13fd 0x23c04b80950712 0xe321c4c8290026 0x201402580491416) (w 0x20a21c4c389101a 0x1444257438d8cee 0x162440745118916 0x346c40048058af6))) (q (q (w 0x19e4414480f8712 0x283633d88289417 0x4400486f509e5 0x1ac42794a338026) (w 0x193400980090022 0x20942368bda8c9b 0x2400887850cf2 0x19ec40988290026)) (q (w 0x20a4400838d105a 0x19321c6c8290cfa 0x134023870f0bf6 0x20a40048097011e) (w 0x16842d6880e8c9b 0x35a42f785fb08ce 0x1414035882509b2 0x193429d867d0cf2))))) (q (q (q (q (w 0x2400884f3071a 0xdb402680470026 0x4521c6c8290712 0x19f40af820703de) (w 0x12402f87f50766 0x243c28829008e 0x204a103c0130022 0x191c66b8cb10a9a)) (q (w 0x11c0248207101a 0x4400487851052 0x17f42ed42078026 0x33bc414804d0096) (w 0xe343fd80971062 0xe3650588248097 0x124a103ca0d040d 0x171430444938b8a))) (q (q (w 0x182e2e2860a8c13 0x168224cc5c50931 0x17642d045db8bb6 0xa0e2e282828bb3) (w 0x1682140c5c50501 0x17ec2d045f78bee 0x17fe2ff85a08bf7 0x16822fec5fd0b41)) (q (w 0x9cc2d045cf8b9e 0x192632485a084e7 0x16822e8c5d10b41 0x9e42d04495892a) (w 0x9b613685a084f3 0x1682138c2710b41 0x9dc2d0427b84f6 0x193652285a084ef)))) (q (q (q (w 0x1682387cacd0b41 0x2ec42d047f5970a 0x200660185a08ff7 0x1682406cab50b41) (w 0x1e2c2d0427d84fa 0x203e2e28c4e8f17 0x1682409ccc30b41 0x17142f448259552)) (q (w 0x20b647e85a08bd3 0x1682418cb6b0b41 0x19942d045dd8bba 0x174e2e985a08ccb) (w 0x168247ecaab0b41 0x17141804a0b9982 0x104e20985a08603 0x168251dcae30b41))) (q (q (w 0x17140de4a4596e2 0xa7e14f85a0837b 0x168236ac5c50da9 0x171418241d783ae) (w 0x70466a87c8860b 0x168c2d4855b100a 0x1274025808f09e2 0x4400487a30652)) (q (w 0x13621c6c38d0026 0x19e451985fb0cf6 0x134023838d0986 0x4c00884eb1052) (w 0x97c2fd438d8012 0x8a44ff84d91542 0x1e7c0358761023a 0x14ec33e86790f02))))))))) (q (q (q (q (q (q (q (q (w 0x25c04a808f009a 0x1ef4275838906da 0x124023838d0c8e 0x4c00880091052) (w 0x24009801109e6 0x14cc2a3878080d7 0x1ef403584c3009a 0x124023838d0c8e)) (q (w 0x4c00880091052 0x152400d4049840e 0x4c00480110092 0x23c04b809513fe) (w 0x130c33c851080d7 0x4c004801100d6 0x12c047804d008e 0x2650680491052))) (q (q (w 0x17c3c2867b0f6d 0x4e004809c8023 0x143a023c00916bd 0x2452e40498012) (w 0x1360048a5e8097 0x2d02035c00914fd 0x24512408f8012 0x25e00484bc812b)) (q (w 0x130204ec0091461 0x2423142078012 0xcbe004832e8713 0x2e920bec00902f9) (w 0x24406438d8012 0x12f60048a6088c7 0x2fc2260c009174d 0x245fa44f18012)))) (q (q (q (w 0x14460048a1c8a1f 0x17e216cc00905b1 0x2409c453b8012 0x12a600484a88273) (w 0x2da151c0090545 0x240a440b78012 0xee004803a8293 0x7322c2c0090b09)) (q (w 0x244bd41cd8012 0x1716004898c8b43 0x27922fcc00913a1 0x2438346478012) (w 0xb0408981ba8013 0x79419741bb802a 0x1b32383c5c50292 0x1ddc173847b00a6))) (q (q (w 0x1d2424889b50da6 0x2d4408e811b0e86 0x3b45508a370dee 0x97c2d68349000e) (w 0xba405384f48237 0x2d640d78ac108f6 0x97c1a4800706f2 0x6d405e8012814f)) (q (w 0x146a08ec45305f6 0x9c400941b593c6 0x1784400853285cf 0x25b431285b908fa) (w 0x277c29185c085f7 0x1a5c1d788890bde 0x310402f85fb1216 0x8bc16486250b6a))))) (q (q (q (q (w 0x175223dc84d19fe 0xc9e4f183270b06 0x1f640698c130ef9 0xc9c3f78c6f164a) (w 0xa1e143840b0812 0x46a193c67712fd 0x4b4009411b8bde 0xe6c139829e8923)) (q (w 0x160e1cd8a3a89eb 0x1b7a2eac31f0fbd 0x1e1602c80790dce 0x115a3cfc475014d) (w 0xf6c2d047a396ce 0x1f7e033815e8b43 0x2602193c32712f9 0x2b6a400c8d7165e))) (q (q (w 0x4e40af48058926 0x2c405d8b36901b 0x106c5b389f70272 0xeb4135877f09e2) (w 0x2ee02f89608163 0x24da0c9c4950325 0xa1407f4829844a 0x1c7a4bdc981126f)) (q (w 0x1b441b242038406 0x26dc342896092ff 0xc9c4a78923103e 0x8b44e989791376) (w 0x22843a8874106be 0x19e44be498d8692 0x25f44e98b68936f 0x25b43fa8d4c93a3)))) (q (q (q (w 0x21324efc3491aae 0x25824efc9df1a5e 0x24f423689e58cf6 0x25f44ef85fb114a) (w 0xc9c44488db0c66 0xd244e88749134a 0x22844c689b712f2 0x26362fe8696914b)) (q (w 0x332c4be890b075e 0x25e4319822f114a 0x2694193890b136e 0x22841a489d10e92) (w 0x27444ce8767132e 0x2c7a452c3491142 0x147c35549d1875a 0xb64478869d0cea))) (q (q (w 0x33b44b080f310d2 0x26944f187e90cf6 0x16b466687ad0f52 0x242c1a48007131a) (w 0x25e411783270c5a 0x19d61d988a10cf2 0xb5422280a30c61 0x1cf43b387e912c2)) (q (w 0x274c3a4899d0cf6 0x102433c8979045e 0x207c33a83230816 0x22941a4894f1246) (w 0x18c619388a10c5a 0x8844bc85ef1589 0x19e419388a10c5a 0x1d244ce89a50fd2)))))) (q (q (q (q (q (w 0x228431888891686 0x11ec4f2463192fa 0x25e44e98749134a 0x2284318897d0cf2) (w 0x115a23dc349064e 0x334a318c3ad03da 0x2ee34b867b0176 0xc9c31685df06e5)) (q (w 0x21345b480bb045e 0x2ee23d88a112fa 0xe7c1b985df0d2d 0x18b405d847b11ae) (w 0x2da4450822f064e 0x2d9c1c340bb92fa 0xaaa23dc39315ca 0x19f44be467580ce))) (q (q (w 0x2ee05d88bf1143 0x2ef20a4c3d50291 0xd442f848a583ee 0xa7e136829e8be3) (w 0x140a4efc689117d 0x131e26384770e06 0x1fa4381caeb064d 0x22fc4bc89a3133a)) (q (w 0x2ec10a8243048e 0x279619388f10d3a 0xd841af80e113b9 0xb1e16382de93ff) (w 0x6f216fc0670be9 0x1c0c20987e90f52 0x17d44b089790672 0x1a7405d867b0cf2)))) (q (q (q (w 0xecc4f2832711e2 0x260433e88bf109a 0x2592209c97b12fa 0x69430847038c4a) (w 0x1a745638537137e 0x207c3818b68834b 0xc9c4bd894f1246 0x23c44be867d117e)) (q (w 0x104e2098a8311ae 0xe6c381c12914e1 0xadc583858492cb 0x2da215bc0610106) (w 0x26fe4be83270c4a 0x2db24f2c53f12c1 0x13445c7801300d6 0xada506c3e10766))) (q (q (w 0x25b453a801b048a 0x1c24506893d13ca 0xc9c351811307c2 0x213401884130176) (w 0x22fc003843712f6 0x25e215bc97d1142 0x341413985f5037a 0x1ea453d88d70cf2)) (q (w 0x28443f787e913c6 0xecc4df82b710d2 0xc9c209896112fa 0x10dc4bd884d0062) (w 0x19ec45088bf000e 0x10a436a403192fa 0xebc2878980837b 0x2ec1f6833712fa))))) (q (q (q (q (w 0x14aa15bc0311216 0x2602209c01b0d76 0x25f41d784510832 0x242c05d83d7066e) (w 0x335c485450f8062 0x270a295c97d0062 0x11b429f82fb134e 0x17f44b085ad01e6)) (q (w 0x14ac49e86970cf6 0xebc33c88bf12f2 0x143c478897d0cfa 0xc448582b710d2) (w 0x19bc23e4031864e 0x289a15bc46d0a52 0x54609c826f02a2 0x4a17dc0670f45))) (q (q (w 0x1142287c3390662 0x2c144bf452b96ce 0x17ac2368a2a8d77 0x28aa2f5c5ad0452) (w 0x16b42f585e50f3e 0x1b4c3a1874f0452 0x2da22f5c9cf0e92 0x1a740188889181e)) (q (w 0xc9c45088bf0696 0x28544c0479f92fa 0x24f63cf87a391e2 0x2da24bdc3a315d9) (w 0x357c444873118ea 0x95c33e88bf0062 0x17c426839f070a 0x10a44b0893d1216)))) (q (q (q (w 0x26044be879f11e2 0x140c639845c92ff 0x13b404585310a7e 0x13b628981a90822) (w 0xc444487a716d1 0xc9c4be867d117e 0x1332281c93d1216 0x13365bd8d2101ea)) (q (w 0x11143b28741186a 0x1e743c3850309da 0x1b1c35e87750ebe 0x1f9c637877d0e02) (w 0x1e643e687ef13d6 0x29c44b6811712fe 0x207c46b839f103a 0x23c4444894f1246))) (q (q (w 0xc46af89810f3e 0x1c4b0805f109a 0xc9c4be867d117e 0x2dda276c93d1216) (w 0x30d457e89eb0fce 0x2b9a281c7411376 0x1f446bd82bf16b6 0x93c37981a10026)) (q (w 0x27c00d89790106 0x1b743888b6f1622 0x172c200840b0382 0x1d94395894b088a) (w 0x44c1f087090a06 0x22fc276828710d2 0x357c426897d0cfa 0x23c449e890b00be))))))) (q (q (q (q (q (q (w 0x248c40f89610f3e 0x2ec19386a3129e 0x104a00dc0311112 0x70408983e116de) (w 0x252c22288f10802 0x357c00d80bb12ba 0x2224193828710d2 0x253c491881f0062)) (q (w 0x273c4db89788177 0x222405d87650e82 0x200400d89df0062 0xa1e1cf81608177) (w 0x1a741a58c0f0285 0x228445f801b0287 0x2ec47880311112 0x50c44440bb864e))) (q (q (w 0x1e8c00d83270062 0x372018c0bb1216 0x277a05dc6250bde 0x1c1a00dc01b0062) (w 0x2ec4c4403187ae 0x23e443188908287 0x1bd44ad4327930e 0x13b633c89508827)) (q (w 0x256a209c4131319 0xebc423890300e6 0xa1435184130766 0x104c33b89568827) (w 0x104c05d88828827 0x104e33b895709da 0x30f2276c4950bb5 0x7d400d46f389c6)))) (q (q (q (w 0x16362c6801a83eb 0x6a0f7c1ef0035 0x141400d45878b0e 0x16262c4801a8a0b) (w 0x6a2c5c58b0035 0x7ec00d450b8a16 0x15ee2bd801a83f7 0x6a2bec57d0035)) (q (w 0x7f400d41e983d2 0x7e60fc801a83fb 0x6a2d5c5ab0035 0x169c00d45a38b46) (w 0x6e2d4801a8b4f 0x164a286c5970a19 0x24c0e645938b2e 0x261ca8008839b))) (q (q (w 0x22921cac3970bf1 0xe645bf4597875a 0x17e63148ad88b53 0x8120a8c3ad02a1) (w 0x8743a64205800e 0x1c1e34e8c0e8deb 0x128a29bc69d0a6d 0x19f445c42e985d2)) (q (w 0x1c26185894c8947 0x168e2d380bf0b45 0x128a3a6c1170a61 0x6a209c9530826) (w 0x1d7e28584a383fa 0x226235bc94d0d6d 0xcba3c3c83700be 0x10762298459083a))))) (q (q (q (q (w 0xd023ccc50b095d 0x33d44b343418132 0x1e7e20989ae8f3b 0x1f5a37dc4130df5) (w 0x104c62447a38826 0x1b2620986c88f4f 0x2323bec4130ef9 0x104c376408d8826)) (q (w 0x1bc620986f08ddb 0x1c02366c4130d99 0x104c3b647018826 0x1b1e20986c68edb) (w 0x12ea35ec4130d79 0x104c5e144bb8826 0x11e620984788f9b 0x30123e8c41313e9))) (q (q (w 0x104c0d647d78826 0x20062098c1e835b 0x20220d5c4130355 0x104c64448098826) (w 0x211e2098c5e903f 0x32323edc4130fb5 0x104c617484d8826 0x220e20988ec90d3)) (q (w 0x145a444c41319ed 0x104c0f945178826 0x88e209822283e7 0x192a388c4130e21) (w 0x104c26e464b8826 0x22662098abc89bb 0x1b72284c4130a11 0x104c59846dd8826)))) (q (q (q (w 0x2296209899e9143 0x1692311c4130c45 0x104c06945a58826 0x1c4e209871281a7) (w 0x18420f3c41303cd 0x104c15346118826 0x2d620980b4854f 0x101245cc4131291)) (q (w 0x104c25544058826 0x46e209811a8957 0x692053c413014d 0x104c2f541a58826) (w 0x104e20985028bd7 0x140e23b87710ef9 0x36e0b380db031d 0x171422881fd008d))) (q (q (w 0x2b0c2df45c587ae 0x1d244ce89a50fd2 0x10b435c48bf95fa 0x1a744e646b98a1e) (w 0x23b64d38b8291af 0x30fa478c06b0d69 0xca44a586250bde 0x242e33e89669207)) (q (w 0x18f2491c3a30061 0x2534358463d897e 0x100c574894a927b 0x101c37f494986a2) (w 0x1bfe04786b4880f 0x253e0b381691149 0x1144229809b0a21 0x19d4009409b8742)))))) (q (q (q (q (q (w 0x25460f781608ceb 0x2502311c6231a49 0x24e427e817f13da 0x1de45e788e492a7) (w 0xc54204843c8ef3 0x239661b8c830d92 0x255e08180f909e5 0xd9a4adcc351979)) (q (w 0x11ea015c02d0056 0x288a23dc0fb0252 0x73659e8131039a 0x30a24a8c10512a1) (w 0x1944633495d8a16 0x1c584465189ee 0x25b6117837292c3 0x28e24bccd131295))) (q (q (w 0x1b444e7422b8456 0x11d461d85568da3 0x165432c40f181e2 0x25b6319896c92fb) (w 0x24541d885ad1319 0x26062fd8d2e92ff 0x2e8219ac3350271 0x1b3e41e88330d9e)) (q (w 0x20f612b811712c1 0x199a4cfc26d09d9 0x1ac215842d03d6 0x199e1f080f916de) (w 0x26be0fc850b0035 0x256e4dd895b03cd 0x26de0fc81b70025 0xe6c150815105f5)))) (q (q (q (w 0x193e32785dc85f7 0x250c4b9853f12cd 0x118c049864e937f 0xe6c5678583083e) (w 0x54422b464f84e6 0x27360338b670736 0xa6e4e6829b09e1 0x1ab2278c98312cd)) (q (w 0x329c28849cd8ade 0x66e0cd899293bf 0x277e1cd89df08ad 0x4a0a8c33502a1) (w 0x279609683811572 0xbec2888449195d 0xbee0a880090736 0xbee17d826f13c9))) (q (q (w 0x57a224c06d02bd 0xa6c1cd815105f6 0x3f4085878082a3 0x19c5b3838a8537) (w 0x57c0a8839b052e 0xe6c14bca270272 0x1edc11e860885f7 0x4540cb85a6847b)) (q (w 0x8f433d80090cfa 0xbec094849d0c9e 0xe041548151006e 0xbec096851113be) (w 0x2cda004c39b02c2 0x452044c50d0112 0xbec094850d8cf6 0x2224f2c151006e))))) (q (q (q (q (w 0x2794121823b012e 0x54401b8129093a 0x22617d812d0a22 0x224083837112ed) (w 0xbec09685110b52 0x26004839b02c2 0x243db823d13ed 0x1444094849d0c9e)) (q (w 0x58401b82fb025a 0x277a004c1510736 0x12a004c00916ce 0x8f6033808996ce) (w 0x8f400481f70111 0x2409882968013 0x4e40ac40098736 0x29f2044c39b144e))) (q (q (w 0x181c33d86790932 0x544327806d072a 0x54423d899882b3 0xa5e0cd81590012) (w 0x18c4228877907f9 0x1e944a389b5083e 0x16b41cd85e119fe 0xa5c45b889b0c9e)) (q (w 0x19dc0cd81590012 0x914044812d0a22 0x2465a8151006e 0x226327819b02b2) (w 0x5640048155128d 0x107c6a941518336 0x544261877f0162 0x241cd82850112)))) (q (q (q (w 0x24fa044c19b02b2 0x56400480890cf2 0x289c40640098336 0x8f41cd80090262) (w 0x2260fd81608013 0x28d2058c9e112d5 0x227c07981518696 0x22f4477886712de)) (q (w 0x5660308cde82ab 0x84a0cdc3310e5d 0x16140b0423d85f2 0xbe633c8972852f) (w 0xbee66c80c119b9 0x582198c4ad0ad5 0x1a5c4b9437183f2 0x15240fc43958736))) (q (q (w 0xcc44bb447b82be 0x25cc33d895e8663 0xe6c3c0812908f6 0x179a256c0671276) (w 0x25d427b863f0c4a 0xe0433b87f10d66 0x257c2a4847b03f2 0x91403e803d0536)) (q (w 0x8dc19c84ad16f2 0x17f44b789770736 0x25cc24d8b011276 0x55214dc0670122) (w 0x19ec1ff895f037a 0xffe0c3867d0cee 0x288445e868912bd 0x31f4676447b95a2)))))))) (q (q (q (q (q (q (q (w 0x58445e897501b2 0x1f1c48c89510cee 0x1eb43d489e30fd2 0xffc43381eb08f6) (w 0x19c14d889f0c52 0x25dc00489090736 0x24ec2fe82f912de 0xe544b9849b1602)) (q (w 0x246450d8cfe8537 0x25dc14d85f488f7 0x17603e805c8537 0x33cc5bc82370f01) (w 0xe6c29382df0bea 0x42402e44ad92ee 0x15ae33b897280bb 0x16b4312869d15dd))) (q (q (w 0x15ac4ba45858bc2 0x25bc47785850b53 0x9cc14d846705f2 0x26d42a285c88bcf) (w 0x1c31285b90f4a 0xf741f188bd12ea 0xa6c23385e7037a 0x9cc2f085ad04ae)) (q (w 0xbe44b7889f12ee 0xa5e14b8866837b 0x2de4287808f195d 0xec1c481bd0542) (w 0xa6c4bb839b05be 0x20416341bd913e 0x281424542c789c2 0x15ac1fd448b8016)))) (q (q (q (w 0x204163820f0486 0x19c19c848b09c2 0x149c19885f519ca 0xe6c44f81bd0e06) (w 0xa6c17c89770012 0x3f607e80d6837b 0x257c2c2837f02a9 0x122c25f818301fa)) (q (w 0x17d452688ef00ce 0xe6c09487030662 0x119c17c896f12ee 0x9cc0de82c90536) (w 0x1a0c1e788bc81fb 0x2f7a0aac58512ea 0x16a40f38d3d0eea 0x1e943d489b50fd2))) (q (q (w 0x257c2f086290b72 0x119c48f849d0906 0x9cc2d68257037a 0x3f41c482f912de) (w 0xffc14b41838536 0x60c1ca82c90c12 0x6f417c80090736 0x25dc16f827304de)) (q (w 0xa6c07e83890072 0x58404a838481fb 0xe416f803b0542 0x25dc07e85270712) (w 0x25ca01dc29b0736 0x119c0aa40959026 0x341447784ad113e 0x25dc14d803b04d6))))) (q (q (q (q (w 0xbe44b780950736 0x25616384868077 0x57a07ecad50075 0x20120aac06703f2) (w 0x9cc0aa8a230892 0xec098839b159e 0xee556803a8307 0x6f61df866d0789)) (q (w 0x79e33886690785 0x83e0b481650fa1 0x1e6a14bc53d0075 0x19ec462429b8eda) (w 0xcc6285860885f3 0x231452d853f116d 0xec17c88bb0736 0x1f419880c285f3))) (q (q (w 0xe0435b433199c2 0x24c261894716f2 0x4a41cd8091046e 0x142c30384b486ff) (w 0xc8431f87ae872b 0x19dc27b89690d66 0x1f44b583810186 0x11bc286810b16f2)) (q (w 0x1c2d685e30a7e 0x24411b833905f2 0xe541bf848f0252 0x5540b0852f0932) (w 0x258a1dfc03b0736 0xdfc1df867b0a7e 0x12641cd8155072a 0xcc21bfc03b0a5e)))) (q (q (q (w 0xdfc3db83318672 0x5540948091046e 0x17f4490437f8736 0x2de41548097040e) (w 0x8dc19c837f04e6 0xe6c0aa81290122 0x260c349896686ff 0x91c15586050c06)) (q (w 0xce401d816106fe 0x91e1cd8091046e 0x66c12285f509e5 0x4a40968013046e) (w 0x1bfc4c9437f8736 0x91c1bf815e872b 0x149c27942478736 0x8dc1bf8265011e))) (q (q (w 0x4c0cd824504de 0x91c0fc81b70736 0xe4c0a982da836f 0x9962e786b0848f) (w 0x5413586950be9 0xcc402d881486ff 0x12641cd806105f6 0xec297824509ea)) (q (w 0x6da17dc9930bea 0x125c03081b79a1a 0xcc64a1803b0a5e 0x1741ee86890129) (w 0xce41988aed0d0e 0x264c1cd85f50d2a 0xbec3db824500c2 0xb7c1bf405d8f6e)))))) (q (q (q (q (q (w 0x17d204ac9930736 0xe6c02e81290fbe 0xb1a02ec0951326 0x12d4254848b0532) (w 0x126419c8067095e 0x14bc1cd852704e6 0x17d402e80bf0076 0xb1e447899312ca)) (q (w 0x17d40fc8d0d1285 0x149c139849900ba 0xec297839b1326 0x9ca163c88f058e) (w 0x91415081590c12 0x17d216fc39b00c2 0x16d44c982df0672 0x261434381b685bf))) (q (q (w 0x14bc4a1849705be 0xea0dbc0610076 0x1f400942df902a 0x260c2418ca5007a) (w 0x66c0db89b705be 0xb1c3db8061048a 0x223c1cd809500ba 0x120c63d805a80bb)) (q (w 0x1841cd8815012b 0xec29784f50932 0x5820cdc9930bea 0x7e43cc80398072) (w 0x13d424c819b0bea 0x264c01d852f0736 0x156c2d3419b80c2 0x24c49e8992836f)))) (q (q (q (w 0xe6c02d8966848b 0x9cc15080bd0a7e 0x250c030839b048a 0xe54447803b0336) (w 0x1edc278815c80b7 0x17d4033839b04d6 0xb143db40bd9326 0x339405e85271a0a)) (q (w 0x341205ec9930736 0x264c1cd87031942 0x15c4135823c82bb 0x5520cdc15d1326) (w 0x66c3db81290a7a 0x264c2fa839b0076 0x174447805b017a 0x2f634089be80b7))) (q (q (w 0x26420cdc69d1619 0x250c2f6819b017a 0x18a448888f70646 0x2d9205ec8a7130a) (w 0x11020cdc681169a 0x1be43b3865b0b3a 0x2d9211ec749133a 0x8f41b2824581b2)) (q (w 0xc8c0cd85810b56 0x18a447b834b042a 0x2e4c20088a7130a 0x1dfc05e85ff016e) (w 0xbe42ee863f0736 0xec29785f50496 0x24488899304d6 0x62c0c2886c8337))))) (q (q (q (q (w 0x1f2c29b8a1f01b2 0x66c4c883f90d3a 0x17fc15480b70166 0x14bc2ee863f017a) (w 0x24410a83230076 0xbe41a585f500ce 0x92c4c2862911ee 0x1dfc200826b114e)) (q (w 0x2448889930736 0x1dac1068160817b 0x332c0a887ad01b2 0xe6c3bf8401017a) (w 0x19c47b82150646 0x244417c89930bea 0x92c4c286290012 0x2544b340bd914e))) (q (q (w 0x54423d80f31286 0x7ac43681f90932 0x11044738942812b 0x160c05b84010bfe) (w 0x7040fc809504e6 0xc8c01d852f0736 0x24444c985f500ce 0x1edc01b81610012)) (q (w 0x92c17c8985017a 0x23dc02d839b0706 0x17d4033805d114e 0x94a01bc88f1326) (w 0x5400585b51352 0x26ec0bf8d808017 0xc8c0e984410eca 0x2c4c2815510da)))) (q (q (q (w 0x4a41c382b90802 0x17d40338037002a 0x244402d89930736 0x174453888f0012) (w 0x250c5ab827e8017 0x18a43d480eb0f8e 0x261424c85e119fe 0x95c139829905f2)) (q (w 0x34140ae83830496 0x16c10a800b0e06 0xec297839b0646 0x223c00489111326) (w 0x264a005c05d114e 0x214c5d9891101fe 0x7d41fe40378016 0x248202dc45708a2))) (q (q (w 0x227202ec57b0b12 0x29ac44d867b0a7e 0x254299889e812b 0xecc4c68a6b0926) (w 0x2c6c0dc86ec812b 0x30dc4948afd186a 0x1fbc3b589e30b96 0x25445340b78692)) (q (w 0x19f405d8894812b 0x22a404a8873114e 0x19e44514095906e 0x272a04ac8a7012a) (w 0x25205ec99d0ece 0x10e204ac8a70cee 0x229c04a813d0f0e 0x19ec2a6889c81d7))))))) (q (q (q (q (q (w 0x57645380950253 0x23f444e8541113d 0x61604a88a70cf6 0x228c5ae811b0871) (w 0x225c43980950ffa 0xe9444a889b030a 0x229c07583af0732 0x25409488a70cf2)) (q (w 0x309c5cf40eb914e 0x19ec44a889d16ba 0x21cc45186250cfa 0x226c30386010bf6) (w 0x254075869702ba 0x19dc4544095914e 0x267a04ac8a7012a 0xac3b740eb8bfe))) (q (q (w 0x31dc474834d069e 0x2e04139402b86be 0xbcc37d412984ae 0x47608e845082bb) (w 0x11520c2c68b1679 0xa4148418b86aa 0x1a6c3be40298042 0x31bc153419b8d32)) (q (w 0x16b42ca41b98fce 0x14d2106c5b917f2 0x102c284423d992e 0x1dac4508cab0b96) (w 0x102c1bb424b93c6 0x9ae30a861284a7 0x13213fc9af00d5 0x2742026c6b50ebe)))) (q (q (q (w 0xcd4323429984e2 0xae627f865e854f 0x2372162c22f0b81 0x95c4b042c7806e) (w 0x2c605888d285bf 0x1eb217dc3251545 0x76437641b5836a 0x39c4f441d98396)) (q (w 0x116421185108663 0x11cc111433588a6 0x2521a6c5ad08da 0x19dc437434f87de) (w 0x4e42108a7686ab 0x232219ac3ad066a 0x26e404a437f93c2 0x1b545b083d70c7e))) (q (q (w 0x1ca432143838832 0x26d44ec87a90432 0xd4435287e30fd2 0x159c1c188af0d3a) (w 0x331431288c9009a 0x1a3c2ef87ff046a 0x22b4303887504be 0x180446085ad06fe)) (q (w 0xdfe34b8c07116e 0x22dc47e88211989 0xdfe1bf83b11072 0xe0e47b8a151191) (w 0xdfe1bf880f1191 0x1ad21cac3d714a5 0x240c460427f84fe 0x22dc53588750cf2))))) (w 0x17c41c89f3046a 0x2324358863f198a 0x1bfc37f1162 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,974901),(4,106115154387097),(5,136351724019752),(7,14631403653),(8,729663412841750553),(9,11678236816),(11,14631403667),(12,14631403683),(13,13959954528),(18,6085386449600359341903236829511696),(20,10920940888539839766533),(21,7221300421399992395799761864916998),(23,129659803073003585993244677),(24,869297544769151129),(25,62870636617056572025176197),(26,8560176560494236450949),(27,16644497448),(28,7268845915344198500485),(29,100616656592982),(35,106115691405456),(36,131403519107230),(37,855784545856987280),(38,140201223004256),(40,10920940890739064381445),(42,1711436584387780667),(44,9740205143287027277828),(45,5111645122406224552872423433011296),(46,139104865722464),(47,5704785945),(50,64382716246795141705203845),(53,140200551866512),(56,90673421170501635002310673),(57,1148556447806980121),(68,7121271958905895845984),(70,1823983139865886726),(71,140200551833744),(74,1409068),(75,112710814679172),(77,7121298999747731169449),(78,8560194562796574277764),(83,28319894875150207070679122471971175489453024133124),(85,1657385143259897873),(86,237708969987889299084955287558),(87,16644481108),(88,116561185243190),(90,30829600855720030204313616),(91,7727848152198809447760033699241990),(93,68726255165481),(94,1391665615533842461),(99,1703885825068828578299368362262532),(103,124824616366432827151122451),(105,7708107968794144530410048858595334),(106,12483272827),(109,85837127659278206108901395),(110,4612172464368526991401),(111,124824727087445609443172371),(117,968384432145981542),(120,7221379649562506696173298448048133),(123,1703885825068828578298268649308164),(126,855784545856987222),(127,140192094945305),(135,16980574260),(137,102815948365981),(140,6899906537418279641241),(141,17115859179572330054997606062190960646),(142,7121298999747529728151),(146,119860458881048),(148,886420382720331309042683936869),(153,136353803837465),(154,85837312243812533516058644),(155,819742003801809042),(156,106114550341785),(157,529893954117221069737363128465),(159,37783433332437439970910249),(160,1441187618577834029),(161,1144039658066714665),(162,111230473590440228846837805),(164,7121285486749423108249),(168,3800484175185682210836),(169,1148519072331456665),(170,6789163011584847650912),(171,8412670144302153113621),(172,70124486732196270763614341),(174,19042721724458782177755142),(182,89464348029142593159110664),(183,562193327265861663952377045139369488449555),(190,986391133604241540),(191,1711436584387452957),(192,74960411421128766241579052),(193,824251650809790550),(194,532374972204375226847826526361),(197,11437512780695071793171),(201,968384431072108646),(202,37782916796572980434305056),(205,1783494180170465346),(210,170159129985684600992166132798790010339334),(213,427414925790639929054189556803002207272983),(214,3166831054731319257118140343387460288481640452),(217,1135012122008674428),(218,1607840596268326957),(219,10738204765),(220,7708078258233902662065700428890116),(221,981888085410554019),(222,1414164371814563866),(223,7010586994713040208025),(225,85837127659277656353087508),(228,869299193969549478),(230,76774722474243594719920246),(234,563006585048621092),(235,1148535564469084262),(236,14462684238689358585862),(241,32642952709671524061315084),(243,1414184712981143578),(244,106113677910112),(247,88521223381088),(249,158471136067117589551607054342),(250,106113677893728),(252,88520954880096),(253,106113677860960),(254,106113677795424),(256,2028404381750012643538557139468292),(257,1338767792904866543444695304945668),(258,4612127416274806808596),(259,120407396073604),(260,114861087508177387602157604),(261,124825206662251983023669283),(262,906279707250507693527367450670),(263,2150123604822501389363800002658310),(264,59156690237917128825461407159616364585),(268,13134568226422339739683),(273,3991974965117418985082538755479856008296185860),(277,89464348029135995418124293),(282,1015860),(283,55617339989819574940057736),(286,990912328974647448),(290,7416419872882147139605),(291,100617461948569),(293,1072086601833347569394869575686),(294,1116992225001382034),(296,1026919682631073957),(297,93696104744499372198453270),(298,3383639),(305,13208337187768711438383),(306,140203370537062),(307,10847144907794660253730),(308,10847144912193109418018),(309,15237542090670196015154),(310,92919941062758),(312,96218610196582),(313,100616656707686),(315,96218475946086),(316,100616522457190),(317,100617059360870),(318,69218936178212807294337126),(319,1148528418448679008),(320,819750800968704103),(321,819750800901554279),(323,9187302795410364596360),(331,824251650809798741),(332,574464933872088024874136838246),(333,32040076422541273087885342),(335,60755311598652749063069798),(337,70124486718683272657010846),(339,9334921798841332474009),(346,1116981778567078037),(347,881516071277998931781018525716),(348,13577290084189489987601),(354,107598382910851808959569965),(355,16643440680),(363,1116992224732946578),(364,869297544769118365),(365,2080949),(367,1396207697397194774),(368,463926290513543213),(371,761200156850913382),(372,911225422667816618447994347567),(380,824257699197952052),(381,13577290084191100575761),(382,463926290647785517),(384,57430913249740898260287591),(385,105015105847459),(386,16040419431),(387,119860458913820),(390,136343133036567),(392,1333121018059104294),(398,89464347776934416151093256),(400,1026937271662518356),(403,93096586296262576963551285),(407,106114751766686),(408,11363649242107526488089),(410,1148524020469407897),(415,105564995944616),(416,97318323159199),(418,30528955996465791177760813),(419,64382199801014222205427859),(422,487301631484067362342694024927938430943236),(423,139101174472748),(425,12214829110),(426,136899667656732),(433,6789217065776431997081),(440,6789090951241695035488),(441,4612172464368526991396),(445,1387164214258737197),(447,136901277843508),(449,106114952151092),(452,108312768168068),(454,9334921797192467718304),(456,1015908),(458,106115422871725),(468,1121498023382646808),(469,101716973527080),(474,3984960646211776692265),(476,983017481616946025062514106374),(478,37782769249650783809732628),(487,463926290916220973),(514,63140865363456567636623088149843804166),(515,1441205211435065375),(521,1032479774832113866773736267782),(522,90673421260580225223573545),(523,13134550210374026240036),(526,7121289990349184671904),(530,15302303844),(531,14647012061241271173124),(537,16711630906),(545,11806208975237772714001),(548,7416419872882147139734),(558,179227241021511),(561,869295343665283174),(562,109412279795844),(564,2398315445104255696916),(571,11953868503918762827780),(572,37726371519691933227391262780672832271979590500356),(574,13134644785966536532036),(576,15385147564608570368041),(580,869294245496037524),(584,824254399589310608),(585,13423403111),(586,118210990497894),(587,14362935495),(588,14362927207),(589,128107467563177),(591,31133566426172603503026196),(593,114362162487392),(597,123324453689205225219964973),(600,1116992224263086229),(605,1824016129241743426),(606,9408708773487171707040),(608,9187347846801814560928),(609,900808995714924616),(610,136900472635432),(611,29017319088586640263872516),(612,139652205051969),(614,983017481616946023962196983814),(616,9187383865151862284436),(617,1148554254622400552),(619,128452353245149422426816524),(620,70126110207819738898301060),(622,15089873537195483340806),(623,11068393247788337758237),(626,8154384221869138354346),(627,37782916652445147303510038),(628,2398355982999265525792),(629,756693807639068712),(630,1044953324540182630),(631,18444864046566870888793636277804122116),(632,1116981778298609748),(633,139648849559684),(634,7416415369282788204646),(641,262470492258837264976979705860),(642,114912724066400),(643,1135017065582436437),(644,6247232241761881723086555094056966),(645,114912455172192),(647,97318390276254),(648,106114751733918),(650,17047437516),(651,980545228758551464768329465862),(652,1441205211434975261),(653,1387164214527172653),(661,7121289990349184696464),(667,4612172441275964211226),(669,64986551989824697889136788),(683,107598235323386772274356229),(700,1391679362986172466),(701,139103053766752),(702,121510732996704),(705,855784545856987238),(706,563006585048694843),(707,121510330343520),(708,139103053652064),(709,121509793472608),(710,139103053258848),(712,139104865722396),(713,9298154428528259072097),(714,1648378493627318318),(715,869287647083921553),(716,12214255668),(719,106389051217826614904102941),(720,9334921798841265365145),(721,14765138016),(722,7708107968794513469805570184945670),(723,14765260896),(724,14362312790),(725,120960239009888),(729,13208400240362920927302),(731,1117023015085490220),(738,7121285486749087539296),(740,13208400242012121243686),(741,175926222970927),(743,131407277514854),(744,131407277252710),(745,9187528005630316191846),(746,10920940895137379459110),(747,125358956970084),(748,130857454321766),(749,127556637737062),(756,125355600715879),(757,255046176605927825665819869190),(760,124826203092707527279206455),(763,128108474212454),(764,13134536690777708732461),(765,136904835670118),(766,136904835407974),(767,128106594902118),(772,1117020815994978407),(773,1117020815994716263),(774,1049464070926041191),(776,237704134395291305010513772550),(781,1603340298196131876),(783,208915598762085),(785,1010273924621856611163716468781),(787,881516070503235680685217390612),(791,90170892574759),(795,99516675145860),(796,136352864411733),(797,1139547061073166509),(798,138554371768539),(801,59485062437015105915108400262820184068),(802,175938973737005),(804,140203772993638),(805,309054435489309510021877967085213273018297121681571846),(806,118210990096486),(808,7221035530642633479064664073322577),(816,1441187617906696224),(818,7933005282983690838118),(819,9408681745840482754707),(826,574459795310156353695894454425),(837,905319193217540233),(841,136352864329813),(860,9408911437119402385577),(861,309517654655852345187541221396),(862,1751958535203815490),(863,14499438098204019703812),(864,14647012050793696116740),(865,9924645567924050903044),(866,3456776133339972999802994985281808532812906500),(867,1806001730732261442),(868,1783450743219552262),(869,15089733908562725355524),(870,1841997538375368710),(871,64380908375745644525223960),(872,2535568626940742411777438338326564),(873,3481897),(875,11400650838089163898900),(876,3547421),(877,15237708729900702588978),(878,29015916919841163728584713),(880,3252489),(881,3318025),(883,3219725),(885,15532708014095745040434),(886,1765436344710070278),(887,20771662138204466030724841440358580244),(888,1805968741356404742),(889,1044961022464073892),(890,1022569000003632902621381337123),(891,31133566412661804620914708),(892,3481969),(893,19042721724462630468452358),(894,16980574292),(896,1837526928123854914),(899,4612140914428902522921),(900,16040583271),(902,3514653),(903,1031442525658071142),(904,237698391407338813264566026246),(905,262470491963644311155090112518),(908,3416379),(909,14056981990751726837801),(910,2072676),(911,1338767792904755849467804898082820),(913,3252519),(915,1328622920084013102),(916,13134644785965663854597),(918,3449129),(920,3547433),(921,3219755),(924,3350827),(926,3481901),(927,3547437),(928,3416373),(930,2398315446753187594260),(931,4612235504314862706717),(934,103368729025237493637333062),(935,3383607),(937,3449143),(938,3547447),(939,3383611),(940,3187055),(943,110513871790176),(944,1026909785281298532),(949,3547457),(950,1769972933713297474),(952,3252549),(957,15385147566806989709348),(958,1783483732595408962),(960,963859390498111574),(961,208915598368813),(962,188188647669256628425568886788),(965,855784545454309478),(966,3449173),(967,126035128867289459990429732),(968,37782326356633139330547744),(970,1387155418031357977),(972,7416482938119330529376),(974,1117009266021408789),(975,3166831053069703132748883200831401373210902534),(976,3514721),(977,14611532742963090702365),(979,309517956370640773950334025734),(980,3449189),(981,3121509),(983,292187098716354298092433571910),(985,6715394058485618589750),(987,136350314676356),(990,729666712316706840),(993,13577880057941779415088),(996,1134996176338190460),(997,4612172439626294001684),(998,973128469113632278444939690020),(999,37783433399989785114329138),(1000,262470491963644309505084358662),(1001,4612140911130032021512),(1002,1396149973036736534),(1003,14610105065593773359110),(1004,208915598516253),(1005,163424709428498568361369796612),(1006,1026913082406707240),(1008,124826092412248034099478578),(1010,1396180759362289671),(1011,208915598581837),(1018,767598087922212012403045359666),(1019,208915598680141),(1021,732932442902969873816969617444),(1024,32039744327097051387052036),(1027,1441205211434975257),(1028,63140865341164277717481730080164151302),(1029,136349643186261),(1033,136901479964774),(1036,2548021),(1038,9408960992109137420441),(1039,53171270007002193249724695823788670982),(1042,968384433085423718),(1044,13134536690777708666921),(1046,7010586996361904955494),(1048,1121524407165583400),(1054,1396207703839662133),(1057,208915598762029),(1059,188180789725234124029280960516),(1062,20771378191897352468788848663277731846),(1064,64382716224268346938425477),(1071,2080852),(1073,1387164214527172649),(1076,7707625161601091249870353375412230),(1087,117659959255191),(1089,262473817026188621641226010630),(1092,119697676230361337964535874),(1094,968375087236587668),(1100,2804112281281264459785),(1104,1072086601833347573243160272902),(1106,262470491963644302907209203716),(1109,9298154421375527026716),(1113,900819986736922649),(1114,415961757322706005379592093700),(1116,435577547887050109217807182445045920972806),(1119,37782916814578032423903268),(1121,886422498893990014449064140901),(1125,102266795630643),(1127,13422788680),(1131,4612172457768638652436),(1133,13134644787066249257001),(1137,4612172464367923232816),(1138,119695462494940364083109894),(1140,107605761626497342771732516),(1141,9150427322761369313412),(1142,93394131715174822989701165),(1144,17114292368),(1146,15385971723340379234349),(1147,1523770),(1150,14430052454),(1151,16644481124),(1154,119860459208768),(1157,14228562004),(1159,4362403865),(1165,881503981245039526144649830436),(1166,13577290084189959725097),(1168,16644784332),(1169,869297544567824537),(1170,93393504530379916156772393),(1172,175928370536465),(1173,675596024970543171),(1175,1441187619047579689),(1177,2150098839976533167854894152990724),(1179,140199074471961),(1184,13577366645383625023529),(1188,463906499706937385),(1189,175926223028265),(1190,16040444007),(1191,2150123604822501335320604474130436),(1193,4300366049772637504606616582168605),(1194,9187383869000824160409),(1195,1144003376331301013),(1196,138553096503420),(1197,1032535084664186336395477229574),(1198,7416482910081179713605),(1200,1396146124611698710),(1206,563007134804385837),(1208,4538385488073688784932),(1212,309520676859558771239095181334),(1213,7121289988699245977733),(1214,7464832938897479922142870482845742),(1215,76775976785270116394491968),(1216,1121506821087109222),(1217,1117009816449130645),(1221,4612154443371538391081),(1222,136901547073638),(1223,70125113998057619821199513),(1227,175926223028269),(1229,208915598770235),(1230,3449141),(1232,169328482099220),(1233,169328750534692),(1234,3481957),(1235,2924853),(1237,25942680000359466078481550488527759928556655788036),(1238,136904768495785),(1239,110511187435616),(1240,31434469602905265302405128),(1241,169878908936224),(1242,3383655),(1243,95668317397088),(1245,3416445),(1246,1144034165811069060),(1248,13208364209366676987945),(1249,169328750534676),(1250,1026930672914833433),(1251,3514709),(1252,3121461),(1253,1441205211434917917),(1254,1711436585126076445),(1255,1387164214258737193),(1257,1387164214124494893),(1258,1387137825644060713),(1259,11400650846886532259876),(1260,15237560108916392214578),(1261,1387141124380270633),(1262,119989614136321549866778630),(1264,17114341559),(1265,3547445),(1267,100065961246871),(1268,1387164214124453908),(1269,208915598630997),(1271,1387155418031472665),(1272,209461327560736),(1273,2089023),(1275,8560118009301034098824),(1276,17047691388),(1277,833265447134036008),(1278,61146678563863869729240144123164606480),(1279,983017482207241834321506705414),(1280,101716168220736),(1281,101716168220724),(1283,3726535070953660391469),(1284,136353669718041),(1285,828762947690086502),(1287,14020088513050138288157),(1288,1711436585125978141),(1289,85838345315523856779345932),(1290,17114341563),(1291,125357278396474),(1292,3416421),(1295,37783433354926297895436300),(1296,13134568225872584286281),(1300,1396149973036736550),(1302,257522661737762750684671016980),(1303,855786745685557292),(1309,855785096552456294),(1310,2080981),(1311,8818588603513530818696),(1312,208915598639163),(1313,1711436583582261277),(1314,6899897530219024818278),(1315,11806208973589176516640),(1316,9297978736455878959163),(1317,982954919705807997295122317321),(1319,138555176222804),(1320,136901412159542),(1322,103366643630143),(1323,8707705475438841536675),(1324,136904768299161),(1325,136902688047273),(1329,9150332714179885711432),(1330,5571209476675348111380),(1331,6085460710890110692861538700902412),(1332,1711436584656273453),(1333,136902687924377),(1334,10920801280799883427865),(1335,1148521271623278762),(1337,136900472963112),(1340,2398315447853504561184),(1341,1387155418165714973),(1342,70126110207819738898538632),(1344,37782916774040687840886804),(1346,11585104753182225391642),(1348,25692072022793869227982877),(1349,208915598639155),(1350,855787295844180131),(1351,58337459977440638203617416),(1352,1117018063993380901),(1353,196266382737444),(1354,136353669718089),(1355,12148080680),(1357,136904835784873),(1358,169882936098924),(1359,139102986403949),(1362,13577290084191100739601),(1363,563000534916046868),(1367,136903627571369),(1368,1603406818917769252),(1369,136903627563177),(1371,14429708441),(1379,4612172442925231693872),(1380,562985691509088301),(1381,14295564328),(1383,968375087236694169),(1385,11437512782895236112425),(1387,1387138925356883993),(1390,11363649243207575085076),(1391,13134568224772870971428),(1392,963886881912307737),(1397,208915598884965),(1398,6936804533563640979589),(1402,11437373172956055093273),(1404,4612235516962534981680),(1405,3800322043400073584676),(1406,169328482099236),(1407,5030582332148796657468059751227538),(1408,9187383881097264046233),(1409,983017480915911197966488092676),(1410,37782916828106975730884644),(1413,2081021),(1414,4612235518062315241520),(1415,17047691364),(1416,10920927384338698674184),(1417,139654687629337),(1418,623996741612926048861055017008),(1419,500913590795172812358495225103784989622278),(1420,9334921800491069710505),(1421,11363649259700249575429),(1424,119860459274312),(1425,1711436585126076501),(1427,66497856896837421186056339),(1428,842268249215500451),(1429,56826413396899792099238028),(1433,13577290084191100805168),(1434,208915598639149),(1437,169334790332466),(1441,1387138925357015081),(1442,1026913077574344741),(1443,37782916828106975730901028),(1444,10920936398135492943908),(1445,7121289990347640987785),(1447,14429659283),(1449,7121289985950198530201),(1450,4612140932570844381229),(1452,11437445230550093045801),(1456,140203706032315),(1457,8412471985915394564120),(1458,7416419872882147139732),(1459,106115691372688),(1465,136904835653801),(1470,107598382910851808959569961),(1475,1135023662652203033),(1476,1135024762163732505),(1477,11068816619138860818468),(1478,13577952160616062713904),(1480,12482699315),(1482,7221112283834051046207810368716836),(1483,37782990615083270971883568),(1484,16040927399),(1487,13134568225872584024105),(1489,11400556238304780255240),(1492,815246651652546713),(1493,111232982469230343773233200),(1494,4612235513112969158692),(1498,16644579382),(1499,9924807708507631837218),(1500,13577290080341199290409),(1501,1387155418434150425),(1502,6789163015433339699345),(1503,16979918888),(1504,11275305000),(1506,1860053724232704050),(1507,1441187618846269481),(1508,1441205211435089949),(1509,7932928701998145151112),(1510,9297983254902872915992),(1512,1148524020201087126),(1513,1148524020133961878),(1514,11437512782895235981337),(1515,6004321182859828938082193601011720),(1518,89464348029139843910148101),(1524,1603340847951945795),(1529,1387155418165714969),(1531,732917934022602852660830085156),(1533,96725650673923516201844767),(1535,14020088513049668526157),(1536,13134563722822712401961),(1541,169882935853115),(1542,4612235516959112183844),(1544,4612235518062315241552),(1546,37783433336941040000933929),(1547,124830999246169991707115590),(1549,4612172457769041264672),(1550,463926290647719977),(1552,824258248752439446),(1557,11544125607),(1560,140200484659367),(1562,169330495365139),(1563,1441205211435032607),(1564,14056968488198980911154),(1569,3136225745947647483926),(1571,10920801279150615986201),(1573,7121289990348245041297),(1574,55617081717386495296479377),(1576,2398342472200383283220),(1577,13577299091390623776813),(1578,29319587364910404303454237),(1579,13577299087540454031401),(1580,2080892),(1581,529893954117180536241205207176),(1582,14315015690164528848900),(1584,89464347812967062064930824),(1585,94905178124557991190765603),(1586,76774906955189633609343124),(1588,828746453202771991),(1589,954846687443263509),(1590,4612235513112633614384),(1591,25502392427),(1592,3800484176835083935785),(1595,107605761608481292780216356),(1601,1441205211434917905),(1602,1711436585126076507),(1603,13134644787616005259300),(1605,2287643992258494275606),(1608,37782916828106975730901037),(1609,208915598680155),(1612,32644797613767974376046633),(1613,175934678769712),(1615,982944339723124794798035222532),(1617,1026938374999433316),(1618,828749752879448200),(1620,49186790657690541945617042262533996548),(1621,175926222757905),(1625,1387155418031357981),(1628,963862685744275496),(1629,1387155418031431685),(1631,128106528039079),(1634,16710795316),(1635,1482852),(1636,1878069769794969629),(1637,1603340847884836900),(1638,1603350193733672996),(1642,4612140932571649671200),(1643,136902688121001),(1648,8560118007651766509701),(1649,563017030543646756),(1657,101167352037535),(1660,229256563884124),(1663,1603338098971156525),(1664,842274297670394025),(1669,1117001571521208406),(1675,169882935984220),(1679,869299193969320086),(1683,1711436584656314445),(1685,986392784616775837),(1688,37783433323401100503883788),(1689,11363649245406598373396),(1691,12215296054),(1695,30527775301252385926938665),(1698,125357748199465),(1701,138555109965933),(1704,139652205445145),(1705,1144051210186719272),(1706,16644874324),(1708,1135023662652006425),(1709,1134990677303369813),(1712,16913178748),(1713,810740296265924657),(1715,139651399196697),(1716,9187442433390313767048),(1717,1026938369496227865),(1719,1745020),(1721,16644743268),(1723,1026938369496326229),(1735,136352864313369)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe21d2c1d31835 0x12d426c84b3017e 0x23e04783848073 0x16aa05fc56f0749) (w 0x197c2ad89b709ee 0x1be421586ad1666 0x1d943b488f71376 0x21d46b1894b158e)) (q (w 0x100409e837f0752 0x15bc2cf43a59192 0x173c1d286968753 0x14cc35a86b10926) (w 0xe96464837f093a 0xe941dfc53f1179 0x331411a85ed0c4a 0x283c42d43a586fe))) (q (q (w 0x14cc45e42d985b2 0x22bc1a889d90a26 0x16b431283b105b2 0x1a741c142d98d1e) (w 0x1e943d487e905b2 0x1274249860d1442 0x14ca16cc8c10c4a 0xdfc29f88bd04ca)) (q (w 0x1a5c16c88c90d2e 0x33141d288b10762 0x23041bf88ad046a 0xdfc2e983be84cb) (w 0x18341cf8697198a 0xe7c34b837f093a 0x252132c26505f2 0x189459942d987ae)))) (q (q (q (w 0x19ec2a688ba85f3 0x99441c437f86fe 0x123c60b426586fe 0x19e4132437f8d1a) (w 0xe0e2b386a484cb 0x23121c6c38d0129 0x1a45b343a584ca 0xe5c68f8bd1039a)) (q (w 0x2ccc58b41cd8262 0x25642c68306877f 0xc1c2c488aa860f 0x25c1038592860f) (w 0xf1607f8834840f 0x17ec326883d0bb5 0x17c4af43d7892a 0x13543c243ef9096))) (q (q (w 0xb3616682cf003e 0x1fa453388430809 0xd9c3a4899d0e7a 0xc0008021003e) (w 0x15e42024003807e 0x1c4d1869d0696 0x12e44238a668043 0x163768733000a)) (q (w 0x12ac34d8623103d 0x8437d800507f7 0xc26e85191086 0x72c01f86ed0e66) (w 0x1bea010c43d088a 0x10f43a48afd1346 0x11140e5803f0442 0x821ffcc830636))))) (q (q (q (q (w 0xd7c010c99d0fd2 0x1ccc0018005084e 0xffc37686c90e7a 0x320c21e85190442) (w 0xfc18d84450396 0x1be462b82cc8007 0x2a2a002c2210e7a 0x1fac3a4835f0b36)) (q (w 0x88417782f7000a 0x201c641843d0a32 0x268a002c31b088a 0xffc001873d0042) (w 0x320c110831b000a 0xa3402186fa8007 0x276c11080031686 0x320c21e873113c6))) (q (q (w 0xc6c3b584450396 0x8642183fa800b 0x102c1b7829b0a61 0x10f463789eb0fce) (w 0x26743b287970fd2 0x328c57e84130a26 0x13b4132848d12de 0x19ec4b1867d0bb6)) (q (w 0x95c021836d1a8a 0x97c14582890bbe 0x17c4274289924e 0x258c2768d76859b) (w 0x177c12f82570cf6 0xa264c282891a8a 0x260442788fd1ad5 0x243433d89631a8a)))) (q (q (q (w 0xe444c2825f0512 0x141400d42898bde 0xfee60589a28037 0xffe3168d1715f9) (w 0x134202c53d1aa9 0x24442f98a631286 0x97c12b82890b6a 0x252026c2890cf2)) (q (w 0x19e414442418482 0x17cc2028a62884f 0xa2412b84270b6a 0x3324436440584be) (w 0x252c2be88f70eca 0x214c4f985a704fe 0x26dc00d427f80be 0x6c13f89208037))) (q (q (w 0x264402f8853136e 0x17cc4a184050cfe 0x177c12b85d90c92 0x109c026828904be) (w 0x6e14484271aaa 0x1eda026c62d1819 0x6c4c9427f9652 0xa262f78b0e8037)) (q (w 0x99200dc4270035 0x15f418344058cfa 0x250c0e68972860f 0x1bc438b81dc839b) (w 0x197c175865483bb 0x28841bf87a485d7 0x6d60da85f886ff 0x214a1bfc5ad06fd)))))) (q (q (q (q (q (w 0xc6436444278cee 0x18a448e44398a2e 0x11be18f8c5288ab 0x1b121fac3f50129) (w 0xa4053447b8316 0x121e48588ba8053 0x1d54398802915b9 0x270411487b513c6)) (q (w 0x89c23d402984be 0x89e1a4835f1342 0x58212fc3a30979 0xd7a068c15f01a2) (w 0x85e1a48227042e 0xf1a113c4031229 0xc404a447b929e 0xa9e15385a08063))) (q (q (w 0x25215fc2bf0129 0x1a743a3448b948a 0x12ae52b80948953 0x52404d833d008d) (w 0xc720a4c3d5074e 0x248c04a431d80a6 0xfe616483f8895b 0x2521f3c3e70129)) (q (w 0xf8404a43f387e6 0xfb61f6809487c3 0x25219dc33b0129 0xce404a42438486) (w 0x93e12780948673 0x25211fc23f0129 0xf7404a42398472 0xf8e1f1809487bb)))) (q (q (q (w 0x2521fec2c907f9 0xb7404a42e585ca 0x946164825085bb 0x252040c0810129) (w 0x21c04a4085810a 0xb8e1718094810f 0xd0a161c2c90585 0xcdc04a43438592)) (q (w 0xfde1fb8094866f 0x252160c2c10129 0xccc04a40838106 0x1f603e80948667) (w 0x25203fc07f0129 0x2cac04a44af951e 0x12d627280948967 0x25208cc1190129))) (q (q (w 0x130404a432f865e 0x12f61648c2a8973 0x25225fcb190129 0xb2419f44c199c2) (w 0x13565468094867f 0x25226ccc650129 0x44c04a44898912 0xd8e1b180948227)) (q (w 0x252270c7b30129 0x2bfc04a424d849a 0x13b65d4809489cb 0x252151c2a30129) (w 0x8dc04a44f78c76 0xe561ca8094846f 0x25220ec41d0129 0x6ec04a44ff8a1e))))) (q (q (q (q (w 0x14364bd80948377 0xd02287caed0129 0x171404a43418592 0x149e33380948a33) (w 0x16a2a2c6b90129 0x56404a405b8592 0x9fe13f809482b3 0x243204ac25f0129)) (q (w 0x443de425f859a 0xb261948cd48023 0x21ac2bf858f0bad 0x12ac05982e2859b) (w 0x5c00780108ad7 0x15c62a488808023 0x258a1a6c4750699 0x64008425f84be))) (q (q (w 0x200c07e87f88023 0x8a408d40198fe6 0x3f607686f7008a 0x46e422805f1271) (w 0x25a2014c5e50051 0x268a2bcc85500be 0x3943b589e31172 0x159c02a8aa70fde)) (q (w 0x98412d88768b03 0x98601d88d484b7 0x822c6c2ef0829 0x48c129402189ba) (w 0x5b405286ec8247 0x28a421d801b04ba 0x1d2436987430e9e 0x2964e7899d0ece)))) (q (q (q (w 0x66e4448d270335 0x94e11286330f1d 0x2b7c21dc5ed1101 0x1eac56f44dd8b76) (w 0x13922cdc62515d6 0xad608982b5164e 0x219a272c3370a31 0x1a5c5b9853f0a66)) (q (w 0x296c33d886110ca 0x217449b88708b3f 0x167c1d983af1066 0x168633c886a8b3f) (w 0x167c42c80bb10dd 0x17163a088f48b3f 0x16822eec30b136d 0x1a5a2cfc6a30b3e))) (q (q (w 0x167c20245a18bf6 0xccc228435586aa 0xd3c1c681390836 0x1a7c3f04333872e) (w 0x4240308160871b 0x31bc266877c8213 0x106e61a89eb0fce 0x1b407581930139)) (q (w 0x7ec04a44cd8bfe 0xd561aa886c812b 0x9a22cfc2d90799 0x218c47b4317862e) (w 0x179e0fa83548bc7 0x17d60448b4b02b5 0x137e18f822109bd 0x264a234c1d308d1))))))) (q (q (q (q (q (q (w 0x3cc35d45f98cf2 0x17e40a146018aea 0xb6c4648b0b132a 0xb6c05d88c88287) (w 0xc7c3168bb88c07 0x184e39f8b8a8c0b 0x14562c5857d0a29 0x13220dc9bb0835)) (q (w 0x354230ac34b0d3a 0x23841ce867b14b6 0xd82311c1431126 0x18c6339866b153a) (w 0x13cc030810b050d 0x340408c89b7068e 0x81429f88fb12d6 0x17f46a9896d0b5a))) (q (q (w 0x189431881830bbe 0x23841ce86791312 0xb6c46481431126 0x50c449839d0d2e) (w 0x17841de410b91c2 0x27642d988008233 0x16143f1846b136a 0x1784312899b0d3a)) (q (w 0x1242102c48f0b5a 0x26dc0b0815b00ce 0xa8c1028d52850f 0x854119821f06ba) (w 0x23244498007105e 0x1a74671822f05b6 0x264680826f11f6 0x204c08580d9050e)))) (q (q (q (w 0x215c0c186791312 0x224c470839d0c46 0xb6c46489950286 0x60e2c383548217) (w 0x264c33b810b1325 0x2458988568217 0x42c0a188e11126 0x19ec01b42059326)) (q (w 0x17c14b8856868f 0x81448a8a3d12d6 0x23840a188930216 0x50e61b86c88217) (w 0x1992102c11306a9 0x13921aec4cd090a 0x8bc47d8893075e 0x15d430088d70452))) (q (q (w 0x152c33b89950c4a 0xb6c46480ed1326 0x264c587805f122a 0x8a40db86ba877b) (w 0x224c2fc89890c4a 0x17c48a81f501da 0xb6c46483bd06aa 0xebc52d8d6683eb)) (q (w 0x17c4c9891503ea 0x7d62a5899313f2 0x1fbc3a789e3042d 0x29ac44942178fc6) (w 0x17e44c480bb077b 0x232462c8549128e 0x7d442b899305b6 0x264c30183bc8923))))) (q (q (q (q (w 0x27e44a381f510ae 0x272406943bd9326 0xef458744e594f6 0x145426c43bd9326) (w 0x18b447d811312ae 0x2b421e865f044e 0x7bc21b882f0c22 0x172c3e2885706aa)) (q (w 0x26f2279c10b0eca 0x5842c5857d00c2 0xecc089895709b2 0xc8c113889311f6) (w 0x42c222843f0652 0x89e0f784371326 0x13cc20581a70fa9 0x42c3b28751044e))) (q (q (w 0xd5416d88c910ae 0x229410f8b0e844f 0x1f9c4f58c6f01ea 0x26ec4d0835f186a) (w 0xd2449a882f0e82 0x264c16d88c90216 0x7142058a8886bf 0x1d9411385cb09ca)) (q (w 0x42c49a882f06be 0xb6c464849103ea 0xd7e1f68354844f 0xcdc4f1845914f6) (w 0x17f423e82e10f5a 0x2324085834912fe 0x264c48a83b105b6 0x24944e742e188da)))) (q (q (q (w 0x11b431282e11126 0x7ec34b86791312 0x232411389150762 0x264c248810b05b6) (w 0x27e41de81f510ae 0x1692085c85f1326 0x172c3ec80d30816 0x224a0fac7670fd2)) (q (w 0x89e08589930512 0x26242f6894714d6 0xa2608589930bf2 0xa2426489ad1229) (w 0x42c2ef8227147a 0x41c1aa410b9326 0x89e33b8a4e820f 0xa2619b834f08b1))) (q (q (w 0xb6e03380d10275 0xc2170c1ef06a9 0x12ec39b43bd8762 0x10bc618808e88fb) (w 0x4c13a808e8923 0x9d664c8890811f 0x222a264c5711109 0x42a26cc891199a)) (q (w 0x9d446f44e591e2 0x13ce359810a84eb 0x1ad4085451585fe 0x231c63088908ae3) (w 0x15f42c5800e8b0f 0xc1e0c383068b4b 0x130c2ef837f0bf9 0x13ac1d98b010d2e)))))) (q (q (q (q (q (w 0x1d843c086250176 0xe2423286790a66 0x163421e437f8216 0x1fbc3b2873f000a) (w 0xc8c2b386ad0ef6 0x256a002c2210c5a 0x19e412f43898e82 0x10442ca82fd10a6)) (q (w 0x1efc0ed808b0156 0x12ec2b387170eba 0x1f9c4f58a110d8e 0x147463786ad0f06) (w 0x11140d487c50c5a 0x21041c48765087a 0x1e72208c3230fe6 0x97c15e89c30cf2))) (q (q (w 0xb44117821b0c2e 0x22c05580a305aa 0x11143e2862d0a3a 0x1cfc19183890eca) (w 0x1fcc61a8b030e6a 0x1fbc4f18cbb1082 0x133c17444658822 0xbbc318852905a2)) (q (w 0x76c364857518d6 0x1f14316851d08ca 0x1d9421e84450352 0x1e3439f83230712) (w 0x2c0c3c487150fd2 0x32ec42087f3186a 0x76e20887ef13c6 0xbdc01284fb0cb5)))) (q (q (q (w 0x2fc49486c905de 0x30d458186e903b6 0x1fbc4f1873f1976 0x10f422281a90822) (w 0x1fcc1c487650f8a 0x215431683231082 0x21ec02f8884804b 0xf0c157820e83b7)) (q (w 0x18842dd420f8782 0x11d423c42d18b5e 0x2d4a174c46d08e6 0x26dc29d441183f6) (w 0x11e6136821288cb 0x2bf225dc0d913d1 0x11f2261c22f11da 0xf041e182bb02d2))) (q (q (w 0xad42d287b68577 0xf8408981ef0a4e 0x209c496824b06aa 0xf840f782b48227) (w 0x1e8c4ce89fe83df 0x156c0f7835503ea 0x24b408987ef0d5a 0x16d46a58349104e)) (q (w 0x42c05d84d30d46 0x22843f741139222 0xd24201899b034a 0x1f4405182d4856b) (w 0x1a6c34c84cb0e7a 0x1d24205840914f2 0xc8c5aa804d117e 0x44c1178afd140e))))) (q (q (q (q (w 0x2ec03982b511ee 0x16d4488810b1a96 0xd243518827125a 0xe8c1ea8452809b) (w 0x213c2f7860080e7 0x44e41a86791092 0x176223ec5791225 0x27cc085427b84f6)) (q (w 0x133e324810a8997 0xd52269c57f06a9 0xcc41d24307860e 0xd541f6819c8663) (w 0x2261cb808887db 0x213a29dc50b096d 0x17bc66345798bde 0x207c18a87d08aff))) (q (q (w 0x1a741a586ea862b 0x1a41b8458d800e 0xdc4248801286e3 0xe4c08582470a7a) (w 0x259c349868912ce 0x22344b944918d12 0xd52248c4910726 0x18e44b341a18342)) (q (w 0x42a2d2c491021a 0x6060c084298852 0x26ac32184730a51 0x1ea456780f104ae) (w 0x25cc4da86d90f1a 0x1f8c3f787e9013e 0x74c02a808f0a7a 0x24b4488810b048e)))) (q (q (q (w 0x7fc06c8393104e 0xd5408689670aea 0x169424e818111ee 0x264424881050962) (w 0x2c2f2835b021e 0xcbc0a5844e8b4b 0xe4c0a98bd3083e 0x16940a5c10b07ce)) (q (w 0x14f44b941538922 0x54c50581310b4b 0x12c408689670726 0x59427741318922) (w 0x3c4313835902d2 0x1e343d483c1037a 0x2c343f187e90eae 0xab42f7832915d6))) (q (q (w 0x20b410984011a96 0x2c413892d04f2 0x1a742ba81ff01b2 0x250a0a9c5b51322) (w 0x144c29f852912ba 0x30844b98499029a 0x259c06c8393159e 0x14fc685414d821a)) (q (w 0x14a20b4c9430926 0x614321849912ba 0x95c0b4849d00d2 0x1e343d480f1029a) (w 0x209c3f187e9136a 0x7fc086896701b2 0x7e4049810506aa 0x17941c984b1011e)))))))) (q (q (q (q (q (q (q (w 0x27c0a98a430016 0x24440858247011e 0x4344b385750726 0x414258823f06aa) (w 0x26440c088f70922 0x52c098835b021e 0x1352005c8ff0922 0x100420188f707ba)) (q (w 0xe541408212811f 0x15ac00941318582 0x6ec1e8817b0c7a 0x1a1c160827f04ee) (w 0x1a0c006801507ba 0x23c4a5400d847e 0x52e04a810a802b 0x14f40a6c8fd12e5))) (q (q (w 0x1ea415b89430296 0x352c35587e90f1a 0x1a244b385750d0e 0xd5400688f70d3a) (w 0x331c341899106c6 0x52e11f836b01b2 0x244400a829f111d 0x36415b89430296)) (q (w 0x331c00588dd06d6 0x1ea43c687ef0ed6 0x1a1c6a586ab0fd2 0x1a7434489670aea) (w 0x1a0c4c8800d11ee 0x52e11f836306aa 0xf0444782ad08f1 0xf9c488808f002a)))) (q (q (q (w 0x1fbc3ab876b0296 0x352c2ba86ab0fc6 0xd44344868712ce 0x23dc34e800b11ba) (w 0xd543418991001a 0x13fa006c23f06c6 0x1842ff8159194a 0x23fc1018bac802b)) (q (w 0x59c44780151286 0x1dac54283c11296 0x290c3f187ef0eae 0x12c4413892d06b6) (w 0x100c34e801d001a 0x1f6a00ac00b11ba 0x7140e8828f0e52 0x7d4164872d0f52))) (q (q (w 0x31429383550aea 0xf741b58215049a 0xca42f78ac711ee 0x2c46e8827125a) (w 0xaaa00ec9110216 0x14fc03389430bfe 0x25cc0eb84ff0026 0x58c06b812b024e)) (q (w 0x100c00a85370f6e 0x122c1aa88f706a2 0x7444784ed0486 0x1a1c66389671a96) (w 0x2374488810b0d12 0x1a8c00684b10016 0xf1c2068932802b 0x35a00ec35103ce))))) (q (q (q (q (w 0x740b185550e9a 0x1b2c174877708ba 0x64c39485c112e6 0x250c3ab82550f52) (w 0x16c42d787e30fd2 0x2bac5d686630cde 0x17bc413892d0b36 0x23da00ec69d018a)) (q (w 0x1a244b3801d095a 0x1edc4c28d4b042a 0x1434343836b111e 0x237400a83e70912) (w 0x1a8c00684b10016 0xcdc31e84aa801b 0xa0200ac1310376 0x253421a84ab0a8a))) (q (q (w 0xf440bd863d0606 0x6ec26a80150426 0x88c2f888f70582 0x332c15b85b9005a) (w 0x26d43c687a90c4e 0x16b435687e30fd2 0x331c6a585750bc2 0x7fc343835501b2)) (q (w 0x9343db836306d6 0x343478827125a 0x1a244b3800b11ba 0x5634189910a1e) (w 0x25425680d50705 0x1fa45a4810b1222 0x223c3d687a90e62 0x352c10a8243199a)))) (q (q (q (w 0x3ec343836b198e 0x3400588dd002a 0x1a244b386831322 0x1d5c631871e802b) (w 0x14dc01687e302ce 0x18942c28ce315d6 0xd444a48cc70d3a 0xd5448888f70806)) (q (w 0x541f983e707ba 0xd6c3418991001a 0x2c46e8827125a 0x5658a8990801b) (w 0x1a1c1d583290d06 0x244400588dd11ee 0x1aa00ec00d0746 0x12ac171802d8166))) (q (q (w 0xb72047c2c109aa 0xb61e582e3005a 0x4ac4b9869112f1 0x1f43db80d7022e) (w 0x2444200806b0792 0x5a035c10b005a 0x1f404087b702fa 0x1edc04289208103)) (q (w 0x204009817902f6 0xeac46e806b145e 0xd6c04784b1046a 0xe8c085802d057e) (w 0xd52016c00b001a 0x159c2ad857503de 0x1f145c6810a80d7 0x1d9464d806b19f2)))))) (q (q (q (q (q (w 0x341d1891119f2 0xd6c11a806b061e 0xb417285ef1a96 0x341d5801d0d06) (w 0x341b48687130a 0x561948014803b 0x741ee83f511ee 0x24441d5800b11ba)) (q (w 0x76343800d0746 0xeac005801511b9 0x1a1c00683a31222 0x1dac37c8baa8017) (w 0x17bc35687ef0fd6 0x261448883ab0652 0x1ac00e86190d0e 0x42c4c8800b11ee))) (q (q (w 0xd52005c00d0746 0x1a0c005400d9a56 0x1d9421e400b815e 0x1e200ac31b0902) (w 0x2b1c46e401d8dce 0xa2c167402d9222 0xac41ab82190416 0xd2035c2250b62)) (q (w 0x329401c84cd05ce 0x12c403683a70cca 0x25cc07584950bfe 0x2065b0810a806b) (w 0x42a042ca150215 0x152449f408f866a 0x261433d8a6b12c6 0x18442ae87a6812b)))) (q (q (q (w 0x10fc21e86a91336 0x2ce34e87630fc6 0x2f1206acc390d4d 0x35e003869d0696) (w 0x9941e280bb044d 0x4f44b389370cfa 0x42a075c9630216 0x12842dc40fb8d62)) (q (w 0x1ebc2e387b11432 0x14cc2d6895f091e 0xecc34b8b730bfa 0x258c19080bb110a) (w 0x99400380eb1092 0x3ec31f89670cfa 0x2212093c967044e 0x89c05d812b94d6))) (q (q (w 0x21244b181271272 0x259c33e826501d6 0x17bc0958938824f 0x258c4b381270bda) (w 0x29ba075c0eb1092 0x19e40754127857e 0x4ae1ef835481d7 0x259a098c3e106a9)) (q (w 0x49c08540eb81d6 0x52e2018374824f 0x10402189611005 0xdec33c89268083) (w 0x1d9432241538e82 0x54e085892d02a6 0xe420b3c4cb132d 0x1d041bd81530712))))) (q (q (q (q (w 0xe940b380eb0eca 0x14440f28bca82a7 0x59e0368a01131e 0xe1a0b4c9e10215) (w 0x4761c781c9023a 0x63c0c88075129d 0x3bc07088a482f3 0x349c649831481df)) (q (w 0x606093801282fb 0x61602f868101d5 0x3aa0c8c63f09e5 0x3aa0c9c05f1ac2) (w 0x2ec6b9805f0cf6 0x42c07f805f01d6 0x187c61b817c81ff 0x61407f819282fb))) (q (q (w 0x50e2e5814281ff 0x1fdc6378869103d 0x106a0c9cc3713d6 0x1c10b41bb8e82) (w 0xd6c3f28152837b 0x7d20a9c349000e 0x29ec4ce86d708b6 0x8020ebc57501e6)) (q (w 0x6aa0a5c14b1592 0x266c1bb85530c56 0x100c34e83fb150a 0x1d5c3a78349000e) (w 0x2bf44ce87e90e86 0x28c010871083df 0x265c16a8a790816 0x1cf41a480ff0646)))) (q (q (q (w 0x1d9c2e587e90e92 0x2a12010cafd133a 0x1d5c0a58377019a 0x100c1a480070e9e) (w 0x1d4c1bb40a38d3a 0x10fc5fd81a70eb6 0x1a7405187630166 0xd2407f80070806)) (q (w 0xddc06389a08147 0x1d943a787410712 0x1c10d89970ec6 0x241a059c34901fe) (w 0x19f400540c781d6 0x33640e810a8017 0x42204dc3d50135 0xd5c37a4109874e))) (q (q (w 0x69e2f7846e8297 0xbe20fac5ef08a9 0x153407e41f98bda 0x7fe22d850281fb) (w 0x48a100c39b050d 0xd2c38341238d22 0x82e02f85ea8407 0x145a01cc0690071)) (q (w 0x194c3284213880e 0x86e3378222842f 0x42a053c229014d 0x10640854223883e) (w 0x8fe218810a844f 0x42a121c42f0215 0x108c08542478842 0x9de216810a849b))))))) (q (q (q (q (q (q (w 0xd52085c42b0215 0x5c41aa417582ea 0x5ce0b9835482e3 0xd520bbc17706a9) (w 0x21c1aa427f8b1e 0x4160828354810f 0xd52080c10106a9 0xfa41aa40f981f2)) (q (w 0xa1e1f883548503 0xd52145c3d906a9 0x7b41aa429f87ca 0x7ae0f5835483db) (w 0xd520f8c1f106a9 0x4441aa4197832e 0x40e08183548223 0xd52041c08306a9))) (q (q (w 0x7841aa407f80fe 0x77e0ef835483c3 0xd5216ec57d06a9 0xfdc1aa42e38b16) (w 0x6760ce835485cf 0xd520cfc19f06a9 0x61c08a41998332 0x61e0c383fc822b)) (q (w 0x15c2174c23f0ae1 0x243217cc0fb0e12 0x132c57a43158cf2 0x141423f84b68643) (w 0x1d3c17c83d6866b 0x2fcc2a087431212 0x19f44588a6b107e 0x23341ce8a5a86ab)))) (q (q (q (w 0x7ac009435586aa 0xd6633b891286af 0xa8c27f82710ce9 0x2632151c215045e) (w 0x153441f436385f2 0xd5448083631402 0xc06214830086ab 0xd8e31f840109e5)) (q (w 0x2ec458436998e2 0xd641aa887b0cfa 0x4c41804315862a 0xf6041803c8603) (w 0xc541aac67b018d 0xd6634080c6862b 0x18fc1bbc42909e5 0xddc18283ca8707))) (q (q (w 0x8a436843878852 0x8a45498b7c871f 0xe5618a89108723 0x67a1d3c1770ab1) (w 0x7b422c419f80fe 0x11ac26b43c5875a 0x1de31a856d00ee 0x125a008c0111209)) (q (w 0x91c00943c78a6a 0x1ea447443c9849a 0x1fbc3f489e307b3 0xf664ce83d887bb) (w 0x115a14cc2990271 0xcc17243df8446 0xce03e84e309b6 0xb964c285ed1285))))) (q (q (q (q (w 0x23e209bc1a3026d 0x327c3cf41a39492 0x1da1f0c40d0fae 0x1a24063407789f2) (w 0x4a60c8812887cb 0x4a1f4c22309e5 0x5cc1e643f180fe 0xe121f9c2770262)) (q (w 0x90c1c243f5897a 0xff619e83c887ef 0xf2220cc1fd1895 0xcbc295441b8676) (w 0x107620e81e103e2 0x66208ec2230239 0x20c3b0441f82ea 0x9fc04381a08843))) (q (q (w 0x10ae0fd85f48847 0x23da216c0b902c1 0xf242b8442f810a 0x10d631f83e88863) (w 0x279c326443f8cb2 0xb842d344558ab2 0x11e635087d088df 0x1d9223fc0851219)) (q (w 0xdfa244c94b0826 0x12cc0b080d10206 0x222c1d984ff00ce 0x42c009807f0912) (w 0x249c411840104ee 0xb84098871d130e 0x109446080ff109e 0x122e23f80eb0ae2)))) (q (q (q (w 0xf2c1c283050ba1 0xe7c1bb84290d2e 0x213c33d848b11b2 0x2304098847f01fe) (w 0x14e21bbc985084a 0x1d3c5ac864d078e 0x310c3a1896f022e 0x213c4458bbb0a82)) (q (w 0xcbc22c83b1075e 0x236421288c1049a 0x10041af85e70972 0x169a1e3c57112c6) (w 0x179c1e3847f8306 0x1d5c0d543c791e6 0x314455387430ac2 0x28c31580f51386))) (q (q (w 0xd2c24481ef034a 0x1d92051c0ff0d3a 0xdfa07ac94b0376 0x19c08180f9046e) (w 0x696009839f0402 0x90c0d280f51115 0x100405188d9047e 0x1c744c389271046)) (q (w 0x109446080ff109e 0x28e20180a28357 0x1a5c1c28b9909e5 0x6ac05188d9073e) (w 0x261c493882301d6 0x230407f884f0e3a 0x213c170847f084a 0x23cc1e3890d01fe)))))) (q (q (q (q (q (w 0x261421288c106ee 0x6840ba84208357 0x1d8211bc131033a 0x40611b81010222) (w 0x4461cd8bbd0095 0x11641bbc41b08a5 0xdfe1af81ed0762 0x258c1bf854b109d)) (q (w 0xf1e48689850356 0x12d401982c1040d 0x6640bb81750b26 0x402019c07f0342) (w 0x602080c3c7059a 0x135408081f103c2 0x406486835f044e 0x108c0d084d30bad))) (q (q (w 0x6061e3890d06be 0x156c3a186db033d 0x60406c8aa71386 0xd2c20083c900fe) (w 0x230408088f30d3a 0xd7c38e8987084a 0x10c2080c571121a 0x406486810103e2)) (q (w 0x6061af83990839 0x64c3f789e30771 0x222c209876511ca 0x208c1cf83b311b2) (w 0x213c38e8987124e 0x64e21288c101fe 0x4c44583390065 0x100413b810b01ea)))) (q (q (q (w 0x1c744c389271046 0x3ac21288c10356 0xca0cfc1310202 0x12d2103c131085a) (w 0x5cc2c98013057e 0xf3215fc13102ee 0x145400942c18262 0xb040b98207057e)) (q (w 0x213c38e819f046e 0x64c21288c101fe 0x8140d5810101d6 0x40c07c8760833f) (w 0x3fc4278205033e 0x67e21288c10202 0x2fec03685811115 0x3643ab876b02c2))) (q (q (w 0x2a9c49f87e30fde 0xd2c34e854900aa 0x159c0c9819f11e6 0x261c493882301d6) (w 0x3fc42781ab0e3a 0x19ec21288c10202 0x4c098812681d7 0x3ac0c9c1eb03be)) (q (w 0x230408080ff109e 0x2554445419f884a 0x2fec2228581061e 0x1fbc10a87570ed6) (w 0x1541fd893f0fc6 0x249c41185670a92 0x40407f884f0356 0x23041a580eb0382))))) (q (q (q (q (w 0x67c479869d084a 0x258a02ac71d130e 0x261402a80eb8cf6 0x406098838680ab) (w 0x2d145a1831f1745 0x67e21288c11116 0x165c14e83c900b5 0x13c5a5828b033e)) (q (w 0x1a5c0b0815b0bbe 0x7b402a871d084a 0xffa02dc90d0762 0x16c2b38095168a) (w 0x230438e898700aa 0x258c46c8985084a 0x175431782ce80b7 0x222c5a28251063e))) (q (q (w 0x261c31684251182 0x65c2d340958e3a 0x1a5c2ef8095011e 0x1d840f680550762) (w 0x2614486810301f2 0x26843a4873d0da6 0x23e21288c101b2 0x1fa404785671669)) (q (w 0x16c06c89a1133a 0x236438e898700aa 0x16e4b184251182 0x208c1c4875102a5) (w 0x236438e8987124e 0x16c4b184251182 0x19ec4c2405b80aa 0x2560c1846e811f)))) (q (q (q (w 0xf2a02dc08f00b5 0x235a047c2270516 0x23c479815b836e 0x2d1418f82cf055a) (w 0x3fc48685e71116 0x27bc3a4873d02ae 0x1094460834912c6 0x261c02a862d109e)) (q (w 0xa2c22941578e3a 0x6ae2f38227033f 0x55c1d78a5b1389 0x23044b180ff121a) (w 0x55e4c2884f084a 0x60c103c5e70b4d 0x230407f890d046f 0x55e4278157084a))) (q (q (w 0x152c128c0eb1309 0x236402d884f02ae 0x1f141c1814480b7 0x18540dd85df11e6) (w 0x249c411839f0d2e 0x222c02d871d130e 0x3fc4278055168a 0x9444c284251182)) (q (w 0x177c5fb4157921a 0x276c3a486d30d2e 0xe640d5831f11e6 0x10944608b451116) (w 0x16c0ab822300aa 0x14fc49f4157930a 0x16c0ab803b14d6 0x9464b1825f130a))))))))) (q (q (q (q (q (q (q (q (w 0x41c10082430221 0x94407f884f05c2 0x23040ab8169121a 0x67a088c05b084a) (w 0xe7c002839503da 0x213c47989850852 0x261c2b3854b07f6 0x222c088805b0e3a)) (q (w 0x15421288c1168a 0x213a002c98501d6 0x44402d854b052e 0x164c280eb000a) (w 0x2e42d581970111 0x114c17f80130182 0xf7c11183e90682 0x132c07a405583da))) (q (q (w 0x249c411867b12c6 0x1094460871d130e 0x16e445890d130a 0xef44b184a911e5) (w 0x261c21288c10cf6 0x285a044c0050e3a 0x2b5c4ce87e91486 0x230438e8005130e)) (q (w 0x22442780eb084a 0x3aa044c8d900b6 0x18b44ce87e91422 0x1c744c380891686) (w 0x230446c888b000a 0x173c2994089884a 0xec434b860d01f6 0x3d63af84308173)))) (q (q (q (w 0x16a044c0891309 0x3aa02dc08902d2 0x1094460882303ae 0x16002871d130e) (w 0x24fc557853f12dd 0x19ec1d7896314b6 0x261402d8005121a 0x14fc01d400591b2)) (q (w 0x24fc0b4896304be 0x16c1ce867b14b6 0xe12002c985000a 0xb8c007405b8852) (w 0x169c275800f85ba 0x81429f8887169e 0x1fe444082b510f2 0x1405d862510fa))) (q (q (w 0x1ab2044c2e1027a 0x22fc4ce87e90a46 0x2aa075c62515fa 0xcb4222843d06c6) (w 0x1be409185cb0d92 0x1fbc3f5874f0ed6 0x30d44ee81b90fc6 0x8cc10f86250692)) (q (w 0x394090816e8157 0x31bc36388a50e0a 0x1fa409189eb0fce 0x2ac3a1899d0e9e) (w 0x144c075821f0466 0x9dc00940ab8692 0x3ec2b889af0616 0x21f43fc82b510f2))))) (q (q (q (q (w 0x3ae09e80bb0c4a 0x21da044c0050112 0x22600280890176 0x2ec440853f110d) (w 0x1a5c30685d3000a 0x14843184111873e 0x1c312858501aa 0x55e34e834b0b5a)) (q (w 0x17ec1808433000a 0x2241cf86970222 0x22618a8095018e 0x2560028d450875) (w 0xb8404a81b71921 0x21da088c0050c66 0x1a5c1cf80bb01d6 0x224088896d0bbe))) (q (q (w 0x223a044c005062a 0x22600280890176 0x195c0d482f50db9 0x1f142228311052a) (w 0x120400a87650e56 0xc6c11286330bde 0x2c33e8911111e 0x4f40028089074a)) (q (w 0x49c1f983f08113 0xfcc00940eb8342 0xc1c2d34111824e 0x22604482e102df) (w 0xe920cfc5ef0009 0x214c33e81b98176 0xe5428e805f08fa 0x97e00283e504a3)))) (q (q (q (w 0xe9407f80bb10a9 0x97e1ca800504be 0x109a13bc0ff0749 0x2241ca825f030a) (w 0x97e2138854830b 0x21d214ec68904ed 0x20d407f81db0d12 0x226044818510f6)) (q (w 0x3ec2d385dd0ae1 0x22c054897c830b 0x22e36f87b900b2 0x2a621483f507a5) (w 0x15c43e684010149 0xd2409189590aa2 0xca4020822911be 0x116c6b485050cee))) (q (q (w 0x271c079852908ce 0x1d0c3a785130e96 0xca40b6804f134a 0x8a465987490da6) (w 0x11741b7853083b7 0x48c3b980a50536 0x237c3e6820b0692 0x10428980071262)) (q (w 0x19dc114861b0652 0x1d3c0ed85630ae6 0x14fc4d2874304aa 0x1d243698329051e) (w 0x1f52052c2291966 0x57c08b887f14aa 0x76e1f18127136e 0x23dc6288c69148d)))))) (q (q (q (q (q (w 0x264446e83b703b6 0xca40b6804f014a 0x1d3c467899d0ece 0x3cc2d4853f0e86) (w 0x8a465987490da6 0x1e6400941db874a 0xe1467984670486 0x126402782570b7a)) (q (w 0x17ec0b6828f0b5a 0x8a41cf86970652 0x133c11f80128417 0x8fe07d8571135e) (w 0x16b424c860b1729 0xca40b6804f047e 0x14fc0ed88cf0416 0x1d2436989a50b52))) (q (q (w 0x141148cb3033e 0x76e1ca8089074a 0xe440388a4b0d91 0x18a41a4812304ba) (w 0x1d3c02f88d10247 0xa3c29f873d0e86 0x1b4c18d816d007e 0x82e1148cb30e92)) (q (w 0x82c052812311b9 0x1cf43a1874f00be 0x5b401f828f0a7e 0x32cc3a486d30636) (w 0x1b8c02c40a58452 0x9a423a87250247 0x1c410c8b7d05da 0xdb467f8629082a)))) (q (q (q (w 0xc6c0b6828f014a 0x14fc39e805f03b6 0x1d2436989a50b52 0x141148cb3033e) (w 0x2961ca8089074a 0x2920edc2291965 0x29606380050372 0x612105c1b90009)) (q (w 0x16f433785290ab6 0x1d2c4e380f308da 0x76c3a489a50452 0x16242bd8b20847f) (w 0xe9411f8945030a 0xc2c55b8012847f 0x8fc4d780fb0ae2 0x82c0448005033e))) (q (q (w 0x27f2052c0c7014a 0x1ea4147891b1052 0x1fa439587c50e7e 0x94c0e881c50fde) (w 0x15d42f782c9166a 0x2c319831b044a 0x31c1ca8089000a 0x1740c240fb814a)) (q (w 0x29433e8991030b 0xc2427940a581f6 0x17c213825081f7 0xe5400280c7014a) (w 0xb410882ce814b 0x1fa41c9873f0f52 0x34c0b087370fde 0x714179804f011a))))) (q (q (q (q (w 0x111418882950382 0x12043b2872b1956 0x24b44138225002a 0xe9433e810d0016) (w 0x17bc19480bb0c4a 0x2941ca8089000a 0x13e07080ce805b 0xb6052802d1add)) (q (w 0x1a240dc827704bd 0xe540528005005a 0x10a41c188c2805b 0x8cc10d858d10f2) (w 0x180431385ad043e 0xe7c34b85df1062 0x1e343d48877056e 0x1fbc3f489b50496))) (q (q (w 0x1f742ba8a110fc6 0x1400387f910fa 0x99407980ff106a 0x21ec0448a730cfa) (w 0xb44478355005a 0x4144fd836a805b 0x29613783f68113 0x13fc1418c4d0025)) (q (w 0x8141f985fd024e 0x23dc34b82150262 0x206c15a83b306e6 0xe9446a8973123e) (w 0x2372069c6250016 0x17c405540e1809a 0x1f8c40888d1122e 0x189400386ad0a7e)))) (q (q (q (w 0x17f42d681b70a26 0x3841d98a6b0d2e 0x2c1d2805f01a6 0x14fc46740d385c2) (w 0x25d44c88a6b024f 0x3844c840d381a6 0x29ec51088d081c3 0x1fbc3f489e30f52)) (q (w 0x6e62ba86250d5a 0x6e44ba853f1289 0x29642ef85fd01a6 0x2c1d280e114d6) (w 0x446098811081a7 0xa841c089b50251 0x8540d28a110fc6 0x1c40986250232))) (q (q (w 0x29642ef800b04ca 0x19c27f820101b2 0x294174801302aa 0x49c14280370736) (w 0xec142803714d6 0x2aa069c0c701a6 0x18941d282b503ae 0x210412f88530cfa)) (q (w 0x31c02f883b0fe6 0x14fc08d40ab87de 0xa1401b839d14b6 0x31c06983ef0156) (w 0x264402683a48157 0x2962026c00b11ba 0xec02680d39536 0xb41ca80ab0a5e))))))) (q (q (q (q (q (q (w 0xb8c092404d800a 0x23dc27285a305ba 0x210441d82b503ae 0x17c12f86250fe6) (w 0x19f455983a5018e 0x2ac063805f10a6 0x1341ca8005005a 0x235429f88d0809b)) (q (w 0x29ac52c85fd05fa 0x2d9434940ab81c2 0x49633e82e1020a 0x49e0368c5b0891) (w 0x16b42e4821711c5 0x95c13685df0936 0x2641a182a10556 0x49c258813b05ae))) (q (q (w 0x1a443198b6501a2 0x1b433e897311ba 0x1be40c881448133 0x49e0028a690fd6) (w 0x49c2ef8a3f09e5 0x7044db84410802 0x1dac3d4806d0132 0x1fbc3f48943136a)) (q (w 0x15d4534853f0fc6 0x280c33e8973024a 0xb419180ab074a 0x101204cc395000a) (w 0x1404c89910156 0x4644674099805a 0x8bc100853f01b2 0x29ac2028813014a)))) (q (q (q (w 0x2641cd803b006e 0x2660168285000a 0x2965868669172d 0x42423283030f6d) (w 0xb5c17081050157 0x70406c80aa8213 0x1e343d48441056e 0x2cd43f787e90ed6)) (q (w 0xc8c16b81090aea 0x64405240ab8802 0x34c19185ed0156 0x2962368633169e) (w 0x2ae170810516c9 0x110422181c513f9 0x13cc24684010b9a 0x514239863f042e))) (q (q (w 0x1dac3d486f90b72 0x1fbc3f487eb136a 0x178459a88e30fc6 0x142d686330646) (w 0x1b434780ab0aea 0x280c0528943006a 0x23744c880e1074a 0xec0698395000a)) (q (w 0x13404c802d0a5e 0x10144294035818e 0x13401a802500be 0xd61ca80c700be) (w 0x17c21386770309 0xd601a8395018e 0x384026c6890749 0xa14002867b006e))))) (q (q (q (q (w 0x214a016c035005a 0x19f416340998cf6 0xd4340802c814b 0xd60db8b46805b) (w 0x26440028d4b0bde 0x179c1bf888f1522 0xd2055c3a5005a 0x2d8c42a85ef0c4a)) (q (w 0x141d280ab106a 0x214a01ac02d0bce 0x1072005c67d0016 0xd7c1bf88dd072e) (w 0xd600580348157 0x17bc069c1b7071d 0x426076815a81c3 0x25408480d31109))) (q (q (w 0x1431280f5000a 0x179c04288f7074a 0x23f45c44109805a 0x3f46ac8125928a) (w 0xe94084889112d2 0x242a084c035000a 0x42433e80351b1e 0x363a084c02d01ea)) (q (w 0x259a093c8b30302 0x2352094c8d30302 0xed409dc8fd0a82 0x21dc04286251196) (w 0x2ed41d281270302 0xb401a81090252 0x60446f4035800a 0x47446e41279322)))) (q (q (q (w 0x42409380350cfa 0xb201ac02d06be 0xe4201ac035046e 0x2124422810988da) (w 0x34a093c349106a 0x6d441840d38c66 0x12943e940d381a6 0x221449c831f0722)) (q (w 0x1a5c47b860d01a6 0x25409383b10356 0xe941a4802d0bce 0x2212069c0050c66) (w 0x273c69986ab0a3e 0x1ea44ec89e30fd2 0x16ec34e87a50f5a 0x6ac2d685e911ee))) (q (q (w 0x1c01683b11302 0x18cc1d28349045e 0x30040454127800a 0x11d43e389a50f9a) (w 0xf643a485610fa6 0xe3c18f8c1d0722 0x21044248b430af2 0x34c24e8127106a)) (q (w 0xd24002822f0c66 0x6d44a240d3874a 0x30740d5898111ee 0x22444b4825f0762) (w 0xd4016800501a6 0x31740f140d3874a 0x11d444086bd063a 0x1b4c076854d0ac2)))))) (q (q (q (q (q (w 0x324420b82d1058a 0x274c3a489a50c66 0x311c49c4127845e 0x1b4c04a8127110a) (w 0x274c3a489a51562 0x49e0028633045e 0x17bc64885230589 0x274c3a489a50c66)) (q (w 0xc8444341298692 0x1d3c09484d911fa 0x274c3a489a50e86 0x1401a822f0692) (w 0x1fec26387c28253 0x1442fd82c5063a 0x22141da85ef063e 0x1be4093849d0252))) (q (q (w 0x274c3a486d3134a 0x1401a822f0c66 0x5bc1d280d30692 0x422069c02d0bce) (w 0x42600289431a8a 0x26444b3863301ea 0xe941a480d3111e 0x34e01a802d000a)) (q (w 0xa0408283a30855 0x214c07a8d8e8253 0x242c33e8129028b 0x23da069c02d01a6) (w 0x1b8402c81b5011e 0x7c15680790dd2 0x1cec16a82cf0142 0x1f4c1ec897117fe)))) (q (q (q (w 0xc7c319822f07ba 0x34cc29286aa803f 0x1eb43d489e30fd2 0x16634e86331052) (w 0x237c02ac39700a9 0x234a047c02d04be 0x4a6016884900aa 0xb441a805510ed)) (q (w 0x1542f7801e80ab 0xb4002808f0252 0x7e1d280d3006a 0x8bc093867109b9) (w 0x4ea02ac0050c66 0x1542fd86970732 0x1e543a489a511b6 0x17ea02ac005045e))) (q (q (w 0x6ac34b88f7079e 0x15446f89450732 0xd401680050a9a 0x1561d2801f01a6) (w 0x23dc49c83cf0b41 0xe643e981ab00ae 0x1544b488d3063e 0x34c01a802d000a)) (q (w 0x20c202ac01f074a 0x6ac47b869702a2 0x21dc076854d0732 0x1400f8055110a) (w 0xe940698035005a 0x1402c8942803f 0xb41cb81ab11ee 0xb44b3888f01ea))))) (q (q (q (q (w 0x16607a894280ab 0x259c46e80550289 0xb41d2801f1322 0x166200fc0d3006a) (w 0x7c1ad8281023a 0x179c23f802d01a6 0x484067401f805a 0x11c4441895f129e)) (q (w 0x23dc49c80b901de 0x44c4c0866f0aca 0x86420b8601010a 0x2d1c1c88be90c36) (w 0x17bc3128ccd15be 0x26941148349005a 0x1d0c3a780410e92 0xe941b68005139e))) (q (q (w 0x1c4c02987d2806b 0x1db45698bd50dda 0x105c042856511ee 0x18945a38be90c36) (w 0x269411480070bde 0x1d0c3a780410e92 0x1401a836d139e 0x10ba01ac3a5005a)) (q (w 0x1f742ba80f311ae 0xe940168035110a 0x17bc3128600806b 0xe9405880538452) (w 0x1540b4887680ab 0xd60168005006a 0x251405c853f12e9 0x155c0534055805a)))) (q (q (q (w 0x15424e89810b5a 0x67c415802d10aa 0x269436987430e9e 0x7c0798add0e92) (w 0x49202ac0051122 0x1402a80fd0a9a 0x5a446f40559122 0xb401a896900aa)) (q (w 0xd633e83a5003e 0x223c00280530749 0x1ce113807280ab 0x77436080e30f3d) (w 0x52c20787d7081a 0x9e42588370811f 0x23c46e81c908c6 0x11b410789430802))) (q (q (w 0x3c416885c108e6 0x1cfc3c687a900e2 0x1fbc3f487570db2 0x1a74355813f0fc6) (w 0x15fc582807311ee 0x89431981fb0746 0x10dc002800b10a6 0x15d4413892d005a)) (q (w 0x1ea415b805880e7 0x15d435587e90f1a 0x352c34e896701d2 0xb4002808511ee) (w 0x26444b3805500e6 0xd600f8035111e 0x48416f40558cf6 0x183c24b88830bb6)))))))) (q (q (q (q (q (q (w 0x25cc41380051286 0x214c0fd80e080b3 0x1ce4478005005a 0x26446a5800b074a) (w 0x1540168bb500aa 0x1c4c0628136811f 0x16453688830a6a 0x4f4413892d1286)) (q (w 0x14447822906da 0x14645ea88f680b3 0x7fc5ee830f0e26 0x15942bb8059093a) (w 0x321c30d838f0432 0x24b428e802d0bde 0xeec1148007104e 0x1d3c09e836d06b6))) (q (q (w 0x1d244d286d30e86 0x141a483b515ae 0xd400f8d4b111e 0x13402a808f1322) (w 0xc5c1484059806a 0x2f7202bc05714da 0x15c0ff822b062e 0x86430d876d0e42)) (q (w 0x1d2436989a516fa 0x2d1c1b385650aee 0x24b41d28a9101ce 0x15e44780050bde) (w 0x15a058c3e70239 0x26940028057973e 0xe9407383670e92 0xb446e80b11522)))) (q (q (q (w 0x23c02c8d4b111e 0x264401a851d003e 0x18cc039405980aa 0xb45da804d000a) (w 0x16402a8991006a 0xde400d80dc809b 0x1c1a487430e9e 0x223c31983a50662)) (q (w 0x89c5c88af48037 0xf541e540738802 0xc34344801a811f 0x269402b401b800a) (w 0x14741d283310e92 0x6c0028633111e 0xd44c88059009a 0xd43448055003e))) (q (q (w 0x137c159820e8037 0x25c43ad873b0782 0x7e314822507b2 0x58c0c6855b07d9) (w 0x270c1e186ab01b2 0x1a743a087191376 0x212429f8844806b 0xb6c429867b19ae)) (q (w 0xeb416d404d83fa 0x212c1d7804c80ab 0x1360fe805510a6 0x25cc33d8cd715c1) (w 0x1d4457a88d280ab 0xe9446580350a82 0x100433d867d0c4a 0x89c47b83c903fa))))) (q (q (q (q (w 0x8bc40c8afc806b 0x1504469848700e6 0x2abc02640578cf6 0x2b8202cc3af0792) (w 0x335c33d835f00ae 0xebc1e48419155e 0xd402a405780b2 0xd602c83af155e)) (q (w 0x15c01a867d030d 0x89c1d783c90832 0x12ba01ac1690ae2 0x4342998187197e) (w 0xadc278896713ee 0x1aac3f4878d0f52 0x3646a5855b032e 0x1a7412384650b46))) (q (q (w 0x19c1d6822711ee 0x250c12685110822 0x6c01a83c9135e 0x214c0268005005a) (w 0xa140028035006e 0x13601683c90036 0x168a02ac54d12cd 0x3d44a180550306)) (q (w 0x15e1868c8a80ab 0xb1c1d083a500aa 0x15c1d24059850a 0x8c40a3802e80af) (w 0x1bb40c484730d7e 0xacc157879f041e 0xf041e181c30562 0x1fb43ab80df0db2)))) (q (q (q (w 0x15d435587e30fde 0x18cc1a8869d01d2 0x15402b83e7015e 0x209c49680590832) (w 0x23dc1428035058e 0x89c1e4804d013e 0x6c002802d0802 0x7a4024402f8ae2)) (q (w 0x25a201ac45308a2 0x335c4a2867b0a7e 0x26441d78aaf12ea 0x6e016801b005e) (w 0x26bc084805d153d 0x23744b383a506a2 0xf2433b83a3111e 0x89c47b84470d02))) (q (q (w 0xeea017c02d0036 0x6c01786830cee 0xbe01681690ae2 0xf242d183af00b9) (w 0x6c016802f0ae2 0x12633b801a805f 0xe940cf88cb003d 0x23dc447892d104e)) (q (w 0x128c016404d800a 0x7f401784590182 0x13ca02ac02d0792 0xb402a8035806a) (w 0x1240264055805e 0xf6c143834f07d6 0x88c200801b00aa 0x15c401683c9013e)))))) (q (q (q (w 0x10641e480348093 0x19dc02e85a6806b 0x112c2b8401b8036 0xbc02480350036) (w 0x34fc46f401b805a 0x32e4016c0bb0652 0x96c45a402f800a 0x172c4948b1b186a)) (q (w 0x278c1ba87f5186e 0x1f8c3f7874f0ed6 0x1f7443b8b230692 0x1401684c91122) (w 0x132c132802f000e 0xb606383150036 0x1d9c3f48c8302f9 0x24b441389cf133a))) (q (q (w 0xe544c8888f11ba 0xe94002801b005a 0xbcc44c82d4805b 0x13ec18882950e7e) (w 0x262c39587ef0396 0x5453482c9017e 0x18a42f785670902 0x56194800b044a)) (w 0xe5433e80c71322 0x6c016867d111e 0x2d800a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,792319407653467446512659537929),(2,1867876),(3,974901),(4,106115154387097),(5,12147064856),(6,986392784616775708),(7,121504961134620),(8,119860459208856),(9,11678236816),(10,448172076879849815461983494168),(11,14631403667),(12,7010150087267081977863),(13,1867872),(14,14499483130901624365060),(15,1159776235367217083213023656203668380343992326),(16,20771378097804237154147269260521734150),(18,623979813847366200863259729944),(20,2231320102577810059113947012988934),(21,7221300421399992395799761864916998),(22,76170739305887935896027160),(24,869297544768987180),(25,343039854211750319701560014862951997866012),(27,16644497448),(28,574473094822459301058103681169),(29,100616656592982),(30,59243416359780526860894236),(32,170436516552711),(35,106115691405456),(37,855784545856987280),(39,1022563257384606274704002695187),(40,10920940890739064381445),(41,4612140928722553610269),(45,102816686727334),(47,5704785945),(50,64382716246795141705203845),(53,8377516670289532498559053301358627),(56,90673421170501635002310673),(59,128452095013248739093880861),(62,79724056453164),(63,79724055724060),(64,15973490875),(65,77524495597596),(66,1581243),(67,112709404557340),(68,56826191981916709892456476),(69,533623898010600328759268636039325555957764),(70,1823983139865886726),(71,869299194237984938),(74,125357748715625),(75,112710814679172),(76,14295433240),(77,869299194237984937),(78,8560194562796574277764),(81,170157800757738334887011842763388350595078),(82,12147146792),(83,3457018417376734261557510067379293882184417284),(84,842274297670221869),(85,869278844346269724),(86,237708969987889299084955287558),(87,16644481108),(89,170152150909944602714554302090080684130308),(90,30829600855720030204313616),(91,7727848152198809447760033699241990),(93,68726255165481),(94,1391665615533842461),(95,4612172460517820334109),(99,14228652116),(102,1121514517266096281),(104,828750302635253896),(106,37783433399995283075121202),(107,1860055370077528117),(109,85837127659278206108901395),(117,66497856896837420581224476),(120,7221379649562506696173298448048133),(123,1703885825068828578298268649308164),(124,84122639949852),(125,12752117927),(127,4362510361),(128,842273742544797724),(129,84122639835164),(130,99516071190556),(131,117108257234972),(133,12819325103),(135,16980574260),(136,102814001233948),(138,7822230217109191819293),(140,4612149944717901332500),(141,954873082366459969),(142,106115490046133),(145,14942186972073120833540),(149,103916399665180),(152,103916398542876),(153,136353803837465),(154,85837312243812533516058644),(156,106114550341785),(160,1441187618577834029),(161,119695462494940364082905094),(164,869297544567791769),(166,136352931561558),(168,3800484175185682210836),(169,11437936124558743871533),(171,4612149944720049004597),(172,70124486732194070666453036),(174,19042721724458782177755142),(179,574469165407681139150396006464),(180,1581239),(182,89464348029142593159110664),(184,87421577486364),(185,102815008776220),(186,102814740275228),(187,120409073868828),(188,3166850113202586542088909032765238270226497542),(191,1711436584387452957),(197,11437512780695071793171),(200,1556591),(201,842261651272335388),(202,37782916796572980434305056),(204,6936696432327499284508),(205,14611532742962621194306),(206,8117414157133414563868),(208,8117414157133011845148),(209,9297996782744185086015),(211,1657385142790234153),(214,3166831054731319257118140343387460288481640452),(217,1135012122008674428),(218,3726625148993790189613),(221,126035128763685774618337286),(222,7727811004627348921133997612007430),(223,7010586994713040208025),(230,74960522083562313086582856),(234,563006585048621092),(235,37782068102213908239196166),(236,14462684238689358585862),(237,11363649259700249501725),(239,88521357598748),(240,106113677910044),(243,1414184712981143578),(245,88520954880028),(246,106113677860892),(247,309504959495711182306547105820),(248,106113677795356),(249,158471136067117589551607054342),(250,1657380193578623017),(252,13577366643735498661936),(253,106113677860960),(255,32039855012065095822385156),(257,563005482718371881),(258,102815276302364),(259,120959231852572),(260,114861087508177387602157604),(261,125356406186025),(262,906279707250507693527367450670),(265,119695462494940364351602694),(268,13134568226422339739683),(269,487301631484027747656715742045594020003844),(273,12953575607),(275,12953575611),(282,1015860),(284,92919806844972),(286,990912328974647448),(288,125905155678252),(290,7416419872882147139605),(293,1072086601833347569394869575686),(294,12953575583),(295,125905155432492),(297,126035128849273411609141289),(304,963863239258193974),(305,13208337187768711438383),(306,16711581748),(307,10847144907794660253730),(308,10847144912193109418018),(309,15237542090670196015154),(312,96218610196582),(313,100616656707686),(314,5111617881073980528044867295027248),(317,1071984266945355878),(318,69218936178212807294337126),(319,121510330736668),(320,106115557138460),(323,139101174472732),(324,9334921797191528087596),(325,106115557187612),(331,824251650809798741),(332,574464933872088021575065084006),(334,14294720537),(335,139100906020892),(337,4705974641064590297249124884848677),(339,1139516821147558041),(348,13577290084189489987601),(349,3501383071578177821898116451357112008846884893),(352,855786743872716828),(353,95668988559405),(354,107598382910851808959569965),(355,16643440680),(363,1116992224732946578),(364,106115557187628),(366,121510732496924),(368,88520954478620),(369,121509792972828),(370,136354744303721),(371,139100904849436),(373,1657384043480219695),(380,103),(381,13577290084191100575761),(386,16040419431),(392,1333121018059104294),(398,89464347776934416151158801),(403,93096586296262576963551285),(407,106114751643692),(408,11364005052866367823897),(409,1139516820878991404),(410,8560212598634889388128),(411,106114751733804),(413,106114751537196),(415,105564995911725),(418,30528955996465791177760813),(419,14295687208),(422,59485062437019941692223391714836234246),(425,12214829110),(426,16711680084),(427,783714856452956188),(428,16980115540),(430,8449577170191120539750),(431,106115556016156),(436,4095641110654168244265),(441,4612172464368526991396),(443,7121289990348781912108),(445,1387164214258737197),(447,1121502420355350556),(451,103366643867751),(452,126035128763685774618370054),(454,124825944788752548711850034),(456,32644834507263268620746793),(458,1572928),(466,1474612),(467,120960977428508),(468,106390084249006641032732701),(469,101716973527080),(479,500913590795115867116688097611139629907974),(482,7121289985950198472732),(484,12953575568),(487,463926290916220973),(491,93700938467066896045236277),(492,15532644956004581548068),(494,14056905430107817418788),(496,212522434451436936734087828373704863760043704976457732),(505,102815007866908),(508,9298023808194401697837),(509,563000534916046884),(510,106115691323561),(511,4612100379833232891940),(515,1441205211435065375),(527,56826413324828452689379356),(532,12819325111),(535,1581114),(538,12953509999),(540,980545228758551464767121391622),(543,111228296671976448376569904),(554,66499000721093322410754150),(561,869295343665283174),(564,29318849441099861742297108),(571,11953868503918762827780),(572,2494998847509509771397143298441222),(573,3501383071578177821897209424914972315098333188),(574,1135023667216056444),(576,15385147564608570368041),(580,2535511670212811697264519910072326),(586,118210990497894),(588,14362927207),(591,31133566426172603503026196),(605,1387190605624811565),(607,9334921800491069677612),(608,8560118005451132543020),(609,37782732347140044107456557),(610,136900472635432),(612,954873083440406568),(613,63),(614,7933005268139209949286),(615,16040452198),(616,9187383865151862284436),(617,121510733455388),(618,855787295844098092),(623,11068393250537116868637),(624,6715376041886810030124),(627,37782916652445147303510038),(628,2398355982999265525792),(633,1949886),(634,7416415369282788204646),(635,1139547061073166380),(639,97318121750572),(643,1135017065582436437),(644,6247232241761881723086555094056966),(645,114912455172192),(648,106114751733918),(653,1387164214527172653),(667,4612172441275964211226),(669,8560194581488204841056),(696,190),(705,855784545856987238),(707,6004217218868554824317546430570504),(712,139104865722396),(713,9298154428528259072097),(714,1648378493627318318),(717,4612235513113841311780),(719,869299194237763628),(722,136353803935829),(723,14765260896),(731,1117023015085490220),(738,1878058225996570669),(746,10920940895137379459110),(753,1387210946589925417),(760,124826203092707527279206455),(763,128108474212454),(767,128106594902118),(768,309517654655852341339250524189),(770,13577366641534864564265),(772,1117020815994978407),(777,15975650542745601548324),(778,562982392571469860),(781,1603340298196131876),(783,208915598762085),(787,881516070503235680685217390612),(795,99516675145860),(796,136352864411733),(805,309054435489309510021877967085213273018297121681571846),(806,118210990096486),(816,1441187617906696224),(837,905319193217540233),(863,14499438098204019703812),(865,9924645567924050903044),(870,1841997538375368710),(871,64380908375745644525223960),(873,3481897),(875,11400650838089163898900),(876,3547421),(878,29015916919841163728584713),(880,3252489),(886,1765436344710070278),(887,20771662138204466030724841440358580244),(889,1044961022464073892),(891,31133566412661804620914708),(892,3481969),(893,19042721724462630468452358),(894,16980574292),(896,1837526928123854914),(902,3514653),(903,1031442525658071142),(904,237698391407338813264566026246),(909,14056981990751726837801),(913,3252519),(915,1328622920084013102),(916,13134644785965663854597),(924,3350827),(926,3481901),(927,3547437),(928,3416373),(930,2398315446753187594260),(935,3383607),(939,3383611),(940,3187055),(949,3547457),(950,1769972933713297474),(952,3252549),(961,208915598368813),(965,855784545454309478),(966,3449173),(968,37782326356633139330547744),(976,3514721),(980,3449189),(987,136350314676356),(990,729666712316706840),(996,1134996176338190460),(997,4612172439626294001684),(998,973128469113632278444939690020),(999,37783433399989785114329138),(1002,1396149973036736534),(1006,1026913082406707240),(1010,1396180759362289671),(1019,208915598680141),(1028,63140865341164277717481730080164151302),(1029,136349643186261),(1033,136901479964774),(1042,968384433085423718),(1048,1121524407165583400),(1062,20771378191897352468788848663277731846),(1064,64382716224268346938425477),(1073,1387164214527172649),(1076,7707625161601091249870353375412230),(1100,2804112281281264459785),(1106,262470491963644302907209203716),(1114,415961757322706005379592093700),(1125,102266795630643),(1131,4612172457768638652436),(1133,13134644787066249257001),(1137,4612172464367923232816),(1141,9150427322761369313412),(1147,1523770),(1157,14228562004),(1159,4362403865),(1165,881503981245039526144649830436),(1168,16644784332),(1172,175928370536465),(1173,675596024970543171),(1175,1441187619047579689),(1184,13577366645383625023529),(1189,175926223028265),(1191,2150123604822501335320604474130436),(1193,4300366049772637504606616582168605),(1194,9187383869000824160409),(1206,563007134804385837),(1208,4538385488073688784932),(1216,1121506821087109222),(1217,1117009816449130645),(1222,136901547073638),(1223,70125113998057619821199513),(1229,208915598770235),(1230,3449141),(1232,169328482099220),(1233,169328750534692),(1234,3481957),(1235,2924853),(1237,25942680000359466078481550488527759928556655788036),(1240,31434469602905265302405128),(1241,169878908936224),(1242,3383655),(1243,95668317397088),(1251,3514709),(1253,1441205211434917917),(1254,1711436585126076445),(1255,1387164214258737193),(1258,1387137825644060713),(1259,11400650846886532259876),(1262,119989614136321549866778630),(1265,3547445),(1272,209461327560736),(1275,8560118009301034098824),(1283,3726535070953660391469),(1284,136353669718041),(1289,85838345315523856779345932),(1292,3416421),(1295,37783433354926297895436300),(1300,1396149973036736550),(1302,257522661737762750684671016980),(1309,855785096552456294),(1312,208915598639163),(1319,138555176222804),(1320,136901412159542),(1325,136902688047273),(1330,5571209476675348111380),(1333,136902687924377),(1341,1387155418165714973),(1342,70126110207819738898538632),(1344,37782916774040687840886804),(1348,25692072022793869227982877),(1349,208915598639155),(1354,136353669718089),(1355,12148080680),(1362,13577290084191100739601),(1363,563000534916046868),(1368,1603406818917769252),(1381,14295564328),(1387,1387138925356883993),(1390,11363649243207575085076),(1391,13134568224772870971428),(1404,4612235516962534981680),(1405,3800322043400073584676),(1406,169328482099236),(1416,10920927384338698674184),(1421,11363649259700249575429),(1425,1711436585126076501),(1437,169334790332466),(1450,4612140932570844381229),(1458,7416419872882147139732),(1475,1135023662652203033),(1499,9924807708507631837218),(1503,16979918888),(1504,11275305000),(1506,1860053724232704050),(1507,1441187618846269481),(1508,1441205211435089949),(1510,9297983254902872915992),(1514,11437512782895235981337),(1515,6004321182859828938082193601011720),(1524,1603340847951945795),(1533,96725650673923516201844767),(1536,13134563722822712401961),(1544,4612235518062315241552),(1546,37783433336941040000933929),(1550,463926290647719977),(1562,169330495365139),(1563,1441205211435032607),(1569,3136225745947647483926),(1578,29319587364910404303454237),(1590,4612235513112633614384),(1592,3800484176835083935785),(1595,107605761608481292780216356),(1601,1441205211434917905),(1602,1711436585126076507),(1608,37782916828106975730901037),(1618,828749752879448200),(1620,49186790657690541945617042262533996548),(1621,175926222757905),(1625,1387155418031357981),(1628,963862685744275496),(1637,1603340847884836900),(1638,1603350193733672996),(1649,563017030543646756),(1663,1603338098971156525),(1683,1711436584656314445),(1688,37783433323401100503883788),(1691,12215296054),(1695,30527775301252385926938665),(1709,1134990677303369813),(1712,16913178748),(1719,1745020),(1735,136352864313369)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478455 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2644066853d12e9 0xe2c29e8bcc805f 0xa3c4a582570802 0x1d244ce86d30ece) (w 0x17bc194802f064e 0x2ec23e8991073e 0x31c00d80050452 0x2642017c02d072a)) (q (w 0xbc1d280150cfa 0xe54063801b000a 0xbe0668cb8802b 0x277445a83190425) (w 0x268c2038b1b043e 0x24a43fc887d0696 0xbc43c4035986a 0x1fbc3b589e3006a))) (q (q (w 0x19f413287dd0d5a 0x6c4488567000a 0x31c00a8835006e 0x69a00ac02d072a) (w 0x1a2c061402d8c7e 0x1a24105402f8026 0x12940154035802a 0xae3a08a1918ee)) (q (w 0xd600a80351add 0x3dc06580c90c95 0x278c5fd892906c2 0x1f8c3f787570ed6) (w 0x1c1a5869d1336 0x136119821f0093 0xd4565405586e6 0xa740634015802a)))) (q (q (q (w 0x5600a839500be 0x197201ac19301d5 0x1b343e085950b3a 0x1d9c30d8c83088a) (w 0x102420589a50df2 0x273c69f8749133a 0xe94114882711ba 0x15e33b83290bde)) (q (w 0x1a8c02b8afb06a5 0x218a02bc3a50452 0x76437d87cd134e 0x111432b82f70396) (w 0x1d9c3e389291296 0x186427b83d90aa2 0xca42f783a50452 0x1aba02cc827125a))) (q (q (w 0x3202ec2e70b22 0x16402e400d8852 0xdb4002801b0cee 0xe5400a800500ae) (w 0x2f40ed40578036 0x6c00283a500ae 0x15e00a8683072a 0x26c43b2803f0055)) (q (w 0x74c2f783291396 0x15c1ac402b8452 0x1714395403f802a 0x13ec17b889902da) (w 0x7d40d382d50396 0x1f1c39d892f088a 0x17bc31483d90ece 0x6c1d282250636))))) (q (q (q (q (w 0x15e1ca8005007e 0xe9401580f308d1 0xfc02b801b000a 0xae00a8683072a) (w 0x560158bbf0029 0xa14163895511a1 0xac1f984fe8057 0x85402089dd0286)) (q (w 0x10a40808582807f 0x130404b403f807e 0xf34088801102ea 0x20ec214800d073a) (w 0x46c4ee86070286 0x30d401f87f310a6 0x1f8c3a7854906e6 0x2fa43f789e30ed6))) (q (q (w 0x1be455287e90f52 0xe940638b230fd6 0x4c410286250016 0x10a40808a3a8023) (w 0x101c4ee843880af 0x204427a87f280b3 0x55c10a80590082 0x1d3c2a48373186a)) (q (w 0x1fbc4f1876b0fc6 0x2a943f487a917d2 0x189459187eb0df2 0x9c4268835680bb) (w 0x138466580f901a2 0x1b401582a9042a 0xa1416388d10c0e 0x4bc29e826080e7)))) (q (q (q (w 0x1cc27f81df02be 0x1ea42a488d100da 0xa5c3128b230fd2 0x4402e88f680e7) (w 0x46063800b074a 0x30d4200801913b9 0x1ec3748a7b1792 0x14f43138a130466)) (q (w 0x440e980f30c02 0x1ea437c8be9154a 0x1dac4f186d90f1a 0x2c8c3f787e90fd6) (w 0x189414280c70ace 0x21a2008c00b074a 0x1fa461b8c850fee 0x663d687a90ed6))) (q (q (w 0x27740ec811f09cd 0x187c404876d10d2 0x189464287f70336 0xa9202ec32d0632) (w 0x99c3db860900c2 0x27740c580c504ae 0x278c0a189a10e46 0x1f8c3f7874f0ed6)) (q (w 0xc3c18c832d00ba 0x8540038285109a 0x143128373043e 0x209c49684fd093a) (w 0x81433d8285058e 0x19ec41340618036 0x266c3f180d70092 0x8cc28e806111ee)))))) (q (q (q (q (q (w 0x6c3128373043e 0x186002800b074a 0xd609881070069 0x3143db808310a1) (w 0x1d3c3b58929007e 0x156c35687e30fde 0x24b44a1806d006a 0x85400a82050cf6)) (q (w 0xe5400d862506e6 0x12201fc107000a 0x1f8c3a780d70082 0x147401f88f71336) (w 0x18941b9821f0466 0x44030800b074a 0x541ca80050036 0x540088285068e))) (q (q (w 0xfe00283950036 0x11ac06a869b0ed9 0x99c106826b0b5a 0x27740c587bf0196) (w 0x1954376808d0e46 0x1be461b814306c2 0x1fac3a7876b13c6 0x17400c87e30fde)) (q (w 0xd244268319065a 0x18941b9821f000e 0xe7402b401989fa 0x14b424187bc8093) (w 0x187c452855b018a 0x189464286ad0fee 0x19202bc7f31082 0x277406287bd0106)))) (q (q (q (w 0x1fbc3b589290286 0x20ec00c884500ae 0x23dc36782050092 0x21043f9885300aa) (w 0x4428e8285007e 0x87c1198215002a 0xe5400d862506e6 0x66002800b074a)) (q (w 0xec0d880410a11 0xc6427e85430752 0x1f8c3a780bf065a 0x2f243f687a113c6) (w 0x15bc35687ef0ed6 0x104125403f8c4a 0xa1401f83470056 0x2fc1878373042a))) (q (q (w 0x2fa43f787e30e9e 0x15bc35687e90f52 0xe9400c80990c4a 0x541ca80110016) (w 0x245a008c0050036 0xa8c4ee80d909a2 0x2bf43f281431342 0x1f8c3a780070692)) (q (w 0x278c61a876b1252 0xecc3128b230fde 0x50a00cc3b300e6 0x24b44138afd13ba) (w 0x24a461a8019058e 0x2c8c3f7876b13c6 0x248200cc625050a 0xd601a827f09a6))))) (q (q (q (q (w 0xd447b804d03dd 0x19ec163892d104e 0x18941428019018e 0xaa00cc00b074a) (w 0x29ec659803b042a 0x209c12540358a7a 0x31c33d82c7125a 0xc3c3f789e3006a)) (q (w 0x642b780bf0d5a 0x2c1d28625050a 0x177c1ca80150036 0x1400885e10bda) (w 0x189405b8b228033 0x23dc02c83fa806b 0x20ec1ce827300b6 0x278c4948c35006a))) (q (q (w 0x159c59187ef0ed6 0x214c3f988410c4a 0x178400c885306aa 0x1400583a50022) (w 0x461ca80150036 0x3e40c980330221 0x6610281310f92 0x68c06881c109d1)) (q (w 0xaa400c809d04ae 0x1b41b6815913ee 0x57c53288f68033 0x13440ef83f301b2) (w 0xecc036801909fe 0x251430380199322 0x264413288550a92 0x11d451640338016)))) (q (q (q (w 0x5640d68215099a 0x189c303870d12aa 0x25d41878319065a 0x1e4c3d689450e96) (w 0x29ec29e8c551512 0x15a4125854901e6 0x20ac1a4803303a6 0x99442a83b31262)) (q (w 0x237a019c00b1322 0x6c00a8855052e 0xf5a01ac0c70022 0x14f43a189750e9e) (w 0x17844a2801914f6 0xd401985df0bda 0x5442a801b018e 0x444c88265000a))) (q (q (w 0x264433d83950016 0xa1448740118022 0x461ca8011002a 0x152429e814d1285) (w 0x40c07c87b68033 0x31c00c801a8067 0x4434080110cee 0x19dc163401185f2)) (q (w 0x264433d81528033 0x26940208ab10042 0xdec3a187490e9e 0x8bc1ca862906da) (w 0x7ac0b04035800a 0x3640d9804b00da 0x6543a288df128a 0xee14282c70766))))))) (q (q (q (q (q (q (w 0x1fbc0b089e30975 0x237c4688b2300da 0xfe1d983450c52 0xfc21483871475) (w 0xc8c314803b0382 0xb1c1d98345045e 0x204c46f4049850a 0x12447b83cf0c2a)) (q (w 0x9414282c7045e 0x31c002839501fe 0x6c00883a5006a 0x181c01c4049802a) (w 0x178424c896d128a 0x3342148a3b0096 0x18a401d81c1007e 0x141a2822f0646))) (q (q (w 0x3fc06380250766 0xe9401a82c7072a 0xfe400a82850036 0xb1c33d80110092) (w 0x5414283a5006a 0x184c1e840258022 0x18dc59181750fde 0xdac10a835b046a)) (q (w 0x7040378198806b 0x14dc3c88a1f02c6 0x19f44c885670d3a 0xd447b840306a2) (w 0xdac10a82490476 0x31c19186290036 0xa141d58105000a 0x441ca8025002a)))) (q (q (q (w 0x250c0e08b64806b 0x26442b385490f22 0xd409588f70cfa 0x5414283ab020a) (w 0xe5400883230036 0x214a01ac0c7004a 0x17c01a80398cfa 0x1a240128395018e)) (q (w 0xa1401280a5004a 0x42c1614025802a 0x8ec0ba83cd07a2 0xeac082836b05ae) (w 0x95c1be4035850a 0xb3c15683ca8077 0x1d2447b873d053e 0x281c1bd84010806))) (q (q (w 0x18a41d2822f004a 0xe540088323000a 0x5414280250032 0xd6c33e810e8033) (w 0x2bf200cc0250032 0xa1433b82c71366 0x961d2822f03a6 0x8bc0e980f30e89)) (q (w 0x6c00c8323074a 0x358201fc011000a 0x31c1918629017e 0x6c0028025007e) (w 0x5600c8011002a 0x27c44e640258d06 0x640e9867d1322 0x143148025002a))))) (q (q (q (q (w 0xe5400883230036 0x114c1fe83c48023 0x560f683ad050e 0x6611782450231) (w 0x22447b821503a9 0x641d28281006a 0x7b453584371322 0x6600a8285075a)) (q (w 0x2642012c10716c9 0xd940bf80f30dfa 0x1eb43d489e30fd2 0x641178cff0692) (w 0xd60048a6b11ba 0x89c047830509e5 0x259c1a685f111ee 0x332c2dc821d0d12))) (q (q (w 0x1f8c3f489b50f52 0xe94087899102fe 0x24b4413868f006a 0x29ac00485ad11ba) (w 0x18a400d80110032 0xea00cc0050bc2 0x10046384035822e 0xa1c229403b874a)) (q (w 0xee01d8bbe807f 0xfc1d88c1d111d 0x237201dc1ed0076 0xee01d803f8cee) (w 0x224433d8b231109 0x2c8c5284049911e 0xc7c60e827511ba 0x1fa4314803b0092)))) (q (q (q (w 0x5a41d28cff0f52 0x64008801b000a 0x5a401f82748077 0x5fc5e0831f183a) (w 0x18a467f87a90fd2 0x6c002803b074a 0x1a0c01dc0190022 0x23dc31f8080807f)) (q (w 0x1fa43e3899b034e 0xfc4c88ccd0f52 0x19f400c888f044a 0x1431480110076) (w 0x5426189908033 0x4400a8bbe8077 0x18a45918506807f 0x12e67f87a90fd2))) (q (q (w 0x1364a181f91321 0x115a01dc03b1285 0x266c18788f7044e 0x19ec49c896903f2) (w 0x1fa4314804b0076 0x7b467f87a90f8e 0x1524469403b875a 0x12e16388d10cf6)) (q (w 0xfc02480090076 0x18a400c80110036 0x1467f87a90fd2 0x3cc33b86fc8077) (w 0x1415388f702a2 0x2efc00883a50076 0x26442a48a4e807f 0xec0bf803f128a)))))) (q (q (q (q (q (w 0x1467f87a90fd2 0xee1d280190036 0x1ea446e87c7087d 0x33fc18f8c1d09fa) (w 0x6c33b89430c52 0x17941d280190022 0x24e201fc0050076 0x9d2024c9451646)) (q (w 0x13f40fc8659086a 0x1f1c026867b0092 0x33fc18f87a90fd2 0xa142f2803f0c52) (w 0x6c00283a50076 0x1a0c01dc0190022 0x12633e8942807f 0xa0422983fd08b1))) (q (q (w 0x8d202ac3a303da 0x209c23d405786b6 0x190422f875700ee 0x19ec10e82310596) (w 0x30443e787e30fd6 0x15bc4858ce315f2 0x15c2a4869d02fe 0x52447b835100aa)) (q (w 0x1a3c2f086290b5a 0x24025804909fa 0x6c00880190076 0x12601d8a97000a) (w 0x236c3d487c70c09 0x12433e89431322 0x6c00c803b007e 0x2bf41634019800a)))) (q (q (q (w 0xf3c47b403b874a 0x1400883a5010a 0xf22024c683007f 0x12e228845903e2) (w 0x89c04d40558502 0x784229405991ee 0x15419e85110792 0x15654b82810742)) (q (w 0x1afc29b81650dd9 0x98c06d82fb07c2 0x1b6437c821d0462 0x1fbc3f58ce3136a) (w 0x15bc34e83510fc6 0x209c4c882c702fe 0x178431485ad125a 0x15401c867d039e))) (q (q (w 0x34da01cca9700b2 0xe4140811d183a 0x4400c803f0092 0x5fa02ac0050036) (w 0xd6c02a82350e36 0x6401f80490072 0x66002801b0022 0xe61d683b1111d)) (q (w 0x17fc24a8a7d02cd 0x14f44a1897300da 0x10dc00d851d0a92 0x1bf401fc0190022) (w 0x1263518bc10cee 0x6c429854b0df9 0xaf2024c6770092 0x9c16a82d30626))))) (q (q (q (q (w 0x1ce42f681ff0002 0x633487010b7e 0x266c693861f190a 0x282428e896d0d4e) (w 0x18cc39e89a50fd2 0x214c4c88749133a 0xeb41d7803b125a 0xe9411780110036)) (q (w 0x79a013c049000a 0x3dc366816b081e 0x11c42ca85b10f82 0x1ea4162861b0b76) (w 0x1fa418983250eae 0x266c6368c110fc6 0x4f4413892d0d3a 0x8bc31989d706ca))) (q (q (w 0x156c0ce40558692 0xc3c28888e302e6 0x23dc113828b089e 0x250c17284fd00aa) (w 0xfc4b38107004a 0x64008801b03da 0x26440028633058e 0x32142a58000804b)) (q (w 0x1a9c1048d270c3e 0x1cf44d287e91336 0xec4298749133a 0x24b44c88633004a) (w 0x141d2822f0036 0x9c4c680270092 0x152c26240018032 0x6c00883b1106a)))) (q (q (q (w 0x19ec4c084c8804b 0x23da01dc0110036 0x444880850c2a 0x141d2822f0022) (w 0xd245aa40018092 0x144414c40558ade 0x1b42ff8b65194a 0x264402a82c680b3)) (q (w 0x12400080050036 0x64013898d074a 0x21dc0b180a8804f 0x2a0456b818f11ee) (w 0x73c07389e30db2 0x5fc41a80250fde 0x224401d86290ade 0x1240008027111e))) (q (q (w 0xe9411780190036 0x740454001800a 0xb540b68c010142 0x11cc23a86d3134a) (w 0xe443a487c70e76 0x8bc28d81b507b2 0x762f7831f0c52 0x23dc405834b027a)) (q (w 0xe9400d86fd010a 0x4400c8001000a 0x80c00040258cee 0xe940128991000a) (w 0x25a2013c011085e 0x761a5813d003a 0x24e403c80e50d85 0x13f428084fb1022)))))))) (q (q (q (q (q (q (q (w 0x2be423085b10046 0x1a743e58c15143e 0x23dc314831f003a 0x19ec4c08085012a) (w 0x64008801b004e 0xa1400283a5045e 0x2eda00ec0250002 0xabc44c807917aa)) (q (w 0x161c1888051063a 0x1ac16a82cf1236 0x1cec3a786d3134a 0x146c1ec87430e92) (w 0xa14117800710aa 0x80c2f7831f0c52 0xe940008025003a 0x4421780050032))) (q (q (w 0x1c4265801e803b 0x17bc1a483d90e76 0xf2a011c629045e 0x96008822707b6) (w 0x196439284fd0245 0xc44588863f04d2 0x1d2420086d309e6 0xac4157801f0046)) (q (w 0x9447b85e30696 0xb541678075055a 0xf643e3873b00e2 0xe9400e822f0036) (w 0xc7c3148827125a 0x400280190bde 0x157c0bc4027827a 0x942a588f703fe)))) (q (q (q (w 0x8641628c01055a 0x269416784df00a2 0x1d24385873b0da6 0x153c073833107b2) (w 0x17bc0138853039e 0x8bc00d8629063e 0xe9400e8001000a 0x3242013c827125a)) (q (w 0x15bc00286330bde 0xe9401389910036 0x1afa013c01d0002 0x9a40d78721009e) (w 0x8c00f894f016a 0xc4456f80430cde 0x1d245e286d3134a 0xac415982af0e86))) (q (q (w 0x9447b85e30696 0xb541678075055a 0x25c439d84df00e2 0x18a418f85ef07b2) (w 0x1411780070032 0x7e1d2801d0002 0x141a011c95312d1 0x260404a802300a6)) (q (w 0x64008801b0cf6 0x2e1a011c285000a 0xf740bf88550cf6 0x8c2f78629045e) (w 0x400e8027003e 0x600d8005074a 0x2a5c33e803f015d 0x152c057401d8002))))) (q (q (q (q (w 0x7433e8853003f 0x200ec0010036 0x1d64372402380ae 0x1ca415780790b2a) (w 0x16bc39f87a9059e 0x166c69887ef0fd2 0x20447b869d0f06 0xbec0d3802d09f6)) (q (w 0x159c12987c51282 0x400c80111216 0xc7c2f78629044a 0x6c0118005003a) (w 0x32a2000c0010d12 0x1dc437084770a96 0xbc403a85950f76 0xb3c16a861b0b82))) (q (q (w 0x13ec39f87a9034e 0x1cac3e284fd0a02 0x120447187ef0fd2 0x8c000856f02fe) (w 0x18a411280190036 0x7418f80050bde 0xdfc00a888e8003 0xcdc1d7804a802b)) (q (w 0x661af88911322 0x1abc27b84550265 0xdc42989670b22 0x8f427b401d8cee) (w 0x151c4b985910d5e 0xdc429801d1286 0x6400a82f90cee 0x56008800106be)))) (q (q (q (w 0x259c1b485490051 0x4f41bf80ab104e 0x4008801b000a 0x7640589668033) (w 0x6c00c80238cee 0x53c32685a48033 0xcbc03f804b0342 0xd7c2b8824d0792)) (q (w 0xdfc2c8837f03da 0x6c1bf89670c72 0x8c00880190002 0x356a00cc3a50036) (w 0x644c8896906fe 0x4008801b002a 0x12fc0fb83c8802b 0x4401c8bbf0512))) (q (q (w 0x3c405340198002 0x1d3c4e386d3134a 0x1d0c3a58749008a 0x179456e849f0dee) (w 0xccc1a9402381e6 0x8a012c0110002 0x19dc4b340278ad2 0x1401280270053)) (q (w 0x9600c813d0036 0x26ac15d81c708f1 0x96412e81171256 0x28a43ea88f7013e) (w 0x3cc20082270792 0x186c2b883490ad2 0x152429e80f10c4e 0x1c344e389a50082)))))) (q (q (q (q (q (w 0x1d2c3a4874f0eae 0x8a41998add0e86 0xd4c2f7856901e6 0x6401280290666) (w 0x5400d8005074a 0x202a00cc0110002 0x64014801b0cee 0x9653585068033)) (q (w 0x26040b4802311bd 0x944488549128a 0x231c09e85691322 0x25a46ad801a8047) (w 0x5400c89690046 0x35bc008801b000a 0x662ff898e802b 0x8e02581ed06ed))) (q (q (w 0x214a00ac0570029 0x9601c8835075e 0x8c02583371069 0x4008802506be) (w 0xa8401a815e8047 0x115c20083c900ce 0x177c2f082a2804f 0x16b410d86ee8053)) (q (w 0xb65358019104e 0x20c44a7821b0719 0xb44a188110d2e 0x79409a80290c4e) (w 0x1c2b780270382 0x1a7410f82330696 0x1f8c06b89b50e9e 0x1ea43c687ef0db2)))) (q (q (q (w 0x15240158b230fd2 0x18943e582150012 0x16e2004c33701e6 0x16b42f086ef069a) (w 0x2444787f90076 0x87c4da80d70f52 0x2c8c3e587e30fd2 0x4434e834b0c4a)) (q (w 0x6c2b780050002 0x23da004c0f3002a 0x4400480298062 0x296c42240098002) (w 0x2441a88530a92 0x2600880250036 0x164015c2391305 0x142f082e50032))) (q (q (w 0x660088001066e 0xcdc5b2802b004d 0x85407d82a0804f 0x17fc14c402b999a) (w 0x7dc09c83c90056 0x259c19b806d004e 0x27c0b281f2804f 0x10dc20083c90786)) (q (w 0xbac32a863f09e6 0x250c02684fd0057 0xb1c4b38019004e 0x1d5c3a786a3104e) (w 0x1be43f487a90fc6 0x1431286ad0fd6 0x44000801b0ade 0x31b200cc0150d3a))))) (q (q (q (q (w 0x24e42f684fd0056 0x6433d8a6b102e 0x1fac37c87e30eae 0x15bc00286250d5a) (w 0x1a7400880010036 0xa4003834b002a 0x223a00cc0010022 0x440128019098a)) (q (w 0x26442440198012 0x8c1d280090032 0x44101842e8013 0xe940048005002a) (w 0x278c59d81988013 0x266c29b87ef02c6 0x113447b88cb00fe 0x100411382230792))) (q (q (w 0x54312857106be 0x660008011000a 0xd7c126832f0095 0x78419784508047) (w 0x641af802308a6 0x167a00cc0010022 0x58c46b88f7044e 0x1ab43f786d9031e)) (q (w 0x39c0e7856f0c4a 0x4400d80050032 0xe9400480150002 0x6000800b000b) (w 0x4002867d003d 0x1a423140018036 0x2619582b8800b 0x67404381771241)))) (q (q (q (w 0x814019800b8342 0x5603f80468023 0x200cc5b50001 0x1a1c000401b8d0a) (w 0x8e33c8000803f 0x2012c67f0001 0x121400040278b86 0xae38780008053)) (q (w 0x2016c27d0001 0x1bcc00040318bee 0xe61208000806b 0x201dc5b70001) (w 0x64051403f849e 0x61ae80008033 0x10642980ff1221 0x2a9c217404382d2))) (q (q (w 0x214c0008942808b 0x14f42a589730a92 0x164a023c01b12ce 0x64432d4035806a) (w 0xb0400a81988093 0x25a00ac35f02ee 0xe401f8087083e 0x2c00a80350b26)) (q (w 0x6c00e400b86be 0x7611083fe802b 0x7b410280330015 0xac12b81bc8017) (w 0x23dc52085a50a5e 0x24b441380310016 0x4f400d89670ace 0x6c4b386391322))))))) (q (q (q (q (q (w 0x250c26a802c8017 0x23dc2a4822705b2 0x3cc29e8aa712e6 0x6c4b385670016) (w 0x5444788dd074a 0xe9400e8991008e 0x259c4c8856711ba 0x7c023888f0036)) (q (w 0x214c00085a48017 0x600d896700be 0x24b441384cb0911 0x264446e801b12ce) (w 0x4005888f1222 0x18e41d2800b1222 0x9400f801b12ce 0x102c05680488003))) (q (q (w 0x2cc0a084450802 0xe2411687650f8a 0xb8c00b400b8042 0x5e1718920802b) (w 0x25cc08b864d1b1d 0x15c420085411886 0x214c46e801b12ce 0xb742d3401d874a)) (q (w 0x8400b82068043 0x5e00e800103f6 0x259c07985750089 0x26441d280170036) (w 0xe9c47b4017803e 0x24b441383a50032 0x244416e899111ba 0x400d8967002e)))) (q (q (q (w 0x209c00f83a503ae 0x5c488899111ba 0xe9200ec01b12ce 0x8600f882703ae) (w 0x2a008c1310021 0xb8c008862d0646 0xe9400c88f71242 0x264446e892d104e)) (q (w 0x17c42982e1003a 0x6c4b380171222 0x2372000c01f0002 0x6c4b380010042) (w 0x944c880171222 0xa401f80268003 0x5e0b480008017 0xf200cc4cf04f5))) (q (q (w 0xa40318103007e 0x402183a4803b 0x259c41285a48043 0x9e010801b0002) (w 0x142c08a807f005d 0x34404980910676 0x1423181fb02c2 0x16000801b072e)) (q (w 0xd843c687e91515 0xba014c6d70a52 0x24419d850b00fa 0x118c0fd80050126) (w 0x3400a40058002 0x81409880110f6e 0x1e2c0b887b6801b 0x27c009812d037e))))) (q (q (q (q (w 0x3447b8bc70e22 0x4f40008037104e 0xc400c801d136e 0x401b8329088a) (w 0x6fc3c588ea802b 0x4a00ec001025a 0x2a015c68b0a76 0x6fc00e817b0076)) (q (w 0x23dc01484670056 0x540798575154e 0x252c22284010352 0x26dc19481bb0eca) (w 0x144c00289110032 0x209c013882512e6 0x401b8967125a 0xc44c8801b074a))) (q (q (w 0x73400040058042 0xe9424e80070a7a 0xa32003c01b12ce 0x198400181cb02ba) (w 0x1d94395843d1906 0x244418d83fb0712 0x209c1b68567000e 0x88400d8967125a)) (q (w 0xe1d28001006e 0x1cec336899d13a9 0xbbc03782cf143e 0x27c28586fb005e) (w 0x26dc18d82210026 0x18c19a8920800f 0x1c0df801d02f6 0x10f433084290352)))) (q (q (q (w 0x1854316876511ee 0xc6c19f89b70712 0xc00b89110032 0xc401080050442) (w 0x259c496882706da 0xe940008037050a 0x2a52001c9910036 0x1600189430036)) (q (w 0x1e008800f0019 0x2f5c32e861d0e4d 0x2f1c36e80ad077e 0x209c1b6800711ee) (w 0x17cc00d896700be 0xdc19484450382 0x129c14940078002 0x1bec17b82f30cba))) (q (q (w 0x3cc2ba8cab154e 0x11144a581a9000e 0x6ec3b2872b0f8a 0x244402085f30652) (w 0x209c1b68005002e 0xdc00d8967125a 0x250c4c883a50002 0x6a40ae40058006)) (q (w 0x198449785d50012 0xe243b2872b0f8a 0x244431685f30c2a 0x250c0028221002e) (w 0x209c1b689910006 0xdc00d8967125a 0x7c01283a50002 0x2f90046))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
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
  intro h28 h30 h44 h56 h58 h60 h63 h64 h111 h117 h120 h122 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3904,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u1 Z814 1),Z1553,Z2687⟩,⟨⟨Z289,Z3987,Z289,Z289⟩,Z968,Z1752,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z473,Z4067,Z473,Z473⟩,(R u71 Z1167 71),(R u56 Z2031 56),Z3433⟩,⟨⟨(R Z647 u69 69),(R Z4152 u63 63),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1384,Z2365,Z3668⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3926,(R u1 Z37 1),(R u1 Z37 1)⟩,Z875,Z1588,Z2760⟩,⟨⟨(R u7 Z335 7),Z4010,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1017,(R u44 Z1829 44),(R u57 Z3124 57)⟩,⟨⟨Z509,Z4088,Z509,Z509⟩,Z1196,Z2126,Z3500⟩,⟨Z704,Z1431,Z2476,Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3946,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z897,(R (R Z1630 u30 30) u64 64),(R u56 Z2807 56)⟩,⟨⟨(R u71 Z370 71),Z4028,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1054,(R u101 Z1898 101),Z3321⟩,⟨⟨(R u44 Z550 44),Z4109,(R u44 Z550 44),(R u44 Z550 44)⟩,(R Z1231 u120 120),(R u44 Z2227 44),Z3545⟩,⟨Z758,(R Z1469 u30 30),(R Z2567 u58 58),Z3825⟩⟩,⟨⟨⟨Z181,Z3968,Z181,Z181⟩,Z932,(R u37 (R u1 Z1678 1) 37),(R u57 Z2919 57)⟩,⟨⟨Z446,(R Z4049 u63 63),Z446,Z446⟩,Z1126,(R u101 Z1937 101),Z3353⟩,⟨⟨(R Z598 u108 108),Z4133,(R Z598 u108 108),(R Z598 u108 108)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2335,Z3613⟩,⟨Z787,Z1534,(R u56 Z2648 56),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3908,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u1 Z830 1),Z1558,(R Z2694 u120 120)⟩,⟨⟨(R Z298 u69 69),Z3992,(R Z298 u69 69),(R Z298 u69 69)⟩,Z974,Z1762,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z480,Z4071,Z480,Z480⟩,(R u71 Z1174 71),Z2052,Z3451⟩,⟨⟨Z654,(R Z4157 u63 63),Z654,Z654⟩,(R (R Z1391 u89 89) u123 123),Z2369,Z3691⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3934 u60 60),(R u1 Z43 1),(R u1 Z43 1)⟩,Z879,Z1592,(R u56 Z2766 56)⟩,⟨⟨(R u7 Z341 7),Z4015,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1021,Z1845,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z522,Z4092,Z522,Z522⟩,(R u56 Z1200 56),(R Z2142 u58 58),Z3508⟩,⟨(R u7 Z713 7),Z1435,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3951,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z904,Z1634,Z2850⟩,⟨⟨(R u1 Z392 1),(R Z4033 u63 63),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1076,(R u37 Z1907 37),Z3325⟩,⟨⟨(R Z567 u28 28),Z4114,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u57 Z1239 57),(R u44 Z2234 44),Z3568⟩,⟨Z764,Z1487,Z2616,Z3829⟩⟩,⟨⟨⟨Z185,Z3973,Z185,Z185⟩,Z943,Z1723,(R u57 Z2923 57)⟩,⟨⟨Z453,Z4054,Z453,Z453⟩,(R u7 Z1137 7),(R u37 (R u7 Z1962 7) 37),Z3375⟩,⟨⟨Z609,Z4138,Z609,Z609⟩,(R u122 Z1329 122),Z2342,Z3617⟩,⟨Z794,Z1538,(R u56 Z2654 56),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3915,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u65 Z849 65),(R Z1579 u63 63),(R u37 Z2710 37)⟩,⟨⟨(R u71 Z320 71),Z3997,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z994 u28 28),Z1787,(R u57 Z3015 57)⟩,⟨⟨Z484,(R Z4076 u60 60),Z484,Z484⟩,Z1184,(R Z2061 u120 120),Z3469⟩,⟨⟨(R Z678 u30 30),(R Z4165 u60 60),(R Z678 u30 30),(R Z678 u30 30)⟩,Z1422,Z2375,Z3713⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3938 u63 63),(R u65 Z63 65),(R u65 Z63 65)⟩,Z883,Z1598,Z2770⟩,⟨⟨(R u71 Z361 71),Z4019,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1028,Z1867,(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨Z529,Z4099,Z529,Z529⟩,Z1209,Z2196,Z3515⟩,⟨(R u7 Z725 7),Z1439,(R u57 Z2497 57),Z3786⟩⟩,⟨⟨⟨Z155,Z3955,Z155,Z155⟩,Z912,(R Z1654 u128 128),(R u56 Z2862 56)⟩,⟨⟨(R u65 Z415 65),Z4038,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1100 u30 30),(R u37 Z1913 37),Z3333⟩,⟨⟨Z577,Z4120,Z577,Z577⟩,(R u57 Z1248 57),Z2276,Z3574⟩,⟨Z772,(R (R Z1498 u89 89) u125 125),Z2627,Z3837⟩⟩,⟨⟨⟨Z261,(R Z3979 u63 63),Z261,Z261⟩,Z950,Z1728,(R u57 Z2927 57)⟩,⟨⟨Z458,Z4058,Z458,Z458⟩,(R u7 Z1145 7),(R u101 (R u71 Z1988 71) 101),Z3386⟩,⟨⟨Z626,Z4142,Z626,Z626⟩,Z1359,Z2346,Z3635⟩,⟨Z798,Z1542,Z2663,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3922,(R u65 Z33 65),(R u65 Z33 65)⟩,Z868,Z1583,Z2753⟩,⟨⟨(R u71 Z330 71),Z4002,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1000,Z1814,(R u57 Z3110 57)⟩,⟨⟨Z496,Z4080,Z496,Z496⟩,(R u56 Z1191 56),(R u57 Z2076 57),Z3477⟩,⟨Z699,Z1427,(R u44 Z2446 44),Z3724⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3942,(R u65 Z70 65),(R u65 Z70 65)⟩,Z891,Z1614,Z2798⟩,⟨⟨(R u71 Z366 71),Z4023,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1041,(R u37 Z1874 37),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨Z541,Z4105,Z541,Z541⟩,Z1220,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3525⟩,⟨(R u71 Z742 71),Z1443,(R Z2562 u58 58),Z3820⟩⟩,⟨⟨⟨Z163,Z3960,Z163,Z163⟩,Z919,(R Z1658 u128 128),(R u56 Z2882 56)⟩,⟨⟨Z440,Z4044,Z440,Z440⟩,Z1115,(R u101 Z1932 101),Z3339⟩,⟨⟨Z593,Z4129,Z593,Z593⟩,(R u57 Z1254 57),(R (R (R Z2325 u105 105) u111 111) u125 125),Z3591⟩,⟨Z778,Z1529,(R (R Z2642 u113 113) u123 123),Z3854⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3983,(R Z269 u5 5),(R Z269 u5 5)⟩,Z958,Z1735,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z467,Z4063,Z467,Z467⟩,(R u71 Z1158 71),Z2022,Z3401⟩,⟨⟨Z637,Z4147,Z637,Z637⟩,(R Z1365 u28 28),Z2356,Z3661⟩,⟨Z802,Z1548,Z2677,Z3899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3905,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u1 Z817 1),Z1554,Z2688⟩,⟨⟨Z290,Z3988,Z290,Z290⟩,Z969,Z1753,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z477,Z4068,Z477,Z477⟩,(R u71 Z1169 71),Z2033,Z3443⟩,⟨⟨(R Z649 u69 69),Z4153,(R Z649 u69 69),(R Z649 u69 69)⟩,(R Z1388 u89 89),Z2366,Z3670⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3927,(R u1 Z40 1),(R u1 Z40 1)⟩,Z876,Z1589,Z2762⟩,⟨⟨(R u7 Z336 7),Z4011,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1018,Z1830,Z3158⟩,⟨⟨Z512,Z4089,Z512,Z512⟩,(R u56 Z1197 56),(R u44 Z2128 44),Z3501⟩,⟨Z705,Z1432,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3947,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z901,(R (R Z1631 u28 28) u64 64),(R u56 Z2810 56)⟩,⟨⟨Z386,Z4029,Z386,Z386⟩,(R (R Z1072 u69 69) u117 117),(R (R u101 (R Z1904 u69 69) 101) u117 117),Z3322⟩,⟨⟨(R u44 Z559 44),(R Z4111 u60 60),(R u44 Z559 44),(R u44 Z559 44)⟩,(R Z1232 u120 120),(R u44 Z2228 44),Z3563⟩,⟨Z759,(R Z1470 u30 30),(R Z2590 u113 113),Z3826⟩⟩,⟨⟨⟨Z182,Z3970,Z182,Z182⟩,Z935,(R u101 (R u65 Z1692 65) 101),(R u57 Z2920 57)⟩,⟨⟨Z447,Z4050,Z447,Z447⟩,Z1127,(R u101 Z1939 101),Z3357⟩,⟨⟨Z599,Z4134,Z599,Z599⟩,(R (R Z1312 u28 28) u58 58),Z2336,Z3614⟩,⟨Z788,Z1535,Z2650,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3909,(R u65 Z21 65),(R u65 Z21 65)⟩,Z833,Z1559,(R Z2695 u120 120)⟩,⟨⟨(R u7 Z305 7),Z3993,(R u7 Z305 7),(R u7 Z305 7)⟩,Z977,Z1763,(R u122 Z2998 122)⟩,⟨⟨Z481,Z4072,Z481,Z481⟩,(R u71 Z1175 71),Z2055,Z3454⟩,⟨⟨Z657,(R Z4159 u60 60),Z657,Z657⟩,(R Z1392 u123 123),Z2370,Z3707⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3935,(R u1 Z44 1),(R u1 Z44 1)⟩,Z880,Z1594,(R u56 Z2767 56)⟩,⟨⟨(R u7 Z342 7),(R Z4016 u63 63),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1022,Z1850,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z523,Z4093,Z523,Z523⟩,(R u56 Z1201 56),Z2161,Z3509⟩,⟨(R u7 Z716 7),Z1436,(R (R Z2487 u108 108) u128 128),Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3952,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z906,Z1635,(R (R Z2853 u117 117) u120 120)⟩,⟨⟨(R u1 Z396 1),Z4034,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1077,(R u37 Z1910 37),Z3327⟩,⟨⟨Z573,Z4115,Z573,Z573⟩,(R u57 Z1242 57),(R u44 Z2236 44),Z3569⟩,⟨Z768,(R (R Z1495 u89 89) u125 125),Z2617,Z3830⟩⟩,⟨⟨⟨Z186,Z3974,Z186,Z186⟩,Z945,Z1724,(R u57 Z2924 57)⟩,⟨⟨Z454,Z4055,Z454,Z454⟩,(R u7 Z1139 7),(R u37 (R u7 Z1971 7) 37),Z3382⟩,⟨⟨Z611,(R Z4139 u63 63),Z611,Z611⟩,(R Z1335 u89 89),Z2343,Z3619⟩,⟨Z795,Z1539,Z2657,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3916,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z859 u89 89) u113 113),Z1580,(R u37 Z2712 37)⟩,⟨⟨(R u71 Z321 71),(R Z3998 u63 63),(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z995 u28 28),Z1788,(R (R Z3024 u60 60) u63 63)⟩,⟨⟨Z490,Z4077,Z490,Z490⟩,(R u56 Z1186 56),(R u57 Z2067 57),Z3470⟩,⟨⟨Z679,(R (R Z4166 u60 60) u63 63),Z679,Z679⟩,Z1423,Z2376,Z3715⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3939,(R u65 Z64 65),(R u65 Z64 65)⟩,Z884,Z1600,Z2771⟩,⟨⟨(R u71 Z363 71),Z4020,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1032,(R Z1868 u108 108),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z535,Z4100,Z535,Z535⟩,Z1210,(R (R (R (R Z2217 u105 105) u108 108) u111 111) u123 123),Z3519⟩,⟨(R u71 Z733 71),Z1440,(R u57 Z2499 57),Z3789⟩⟩,⟨⟨⟨Z158,(R Z3957 u60 60),Z158,Z158⟩,Z915,(R Z1655 u128 128),(R u56 Z2865 56)⟩,⟨⟨(R u65 Z418 65),Z4041,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1101 u30 30),(R u37 Z1914 37),Z3335⟩,⟨⟨Z580,(R Z4126 u60 60),Z580,Z580⟩,(R u57 Z1250 57),(R u37 Z2285 37),Z3575⟩,⟨Z774,(R (R Z1499 u89 89) u125 125),Z2630,Z3839⟩⟩,⟨⟨⟨Z263,Z3980,Z263,Z263⟩,Z952,Z1729,(R u57 Z2928 57)⟩,⟨⟨Z459,Z4059,Z459,Z459⟩,(R u7 Z1146 7),(R u101 (R u71 Z1997 71) 101),Z3388⟩,⟨⟨Z628,(R Z4144 u60 60),Z628,Z628⟩,(R Z1362 u28 28),Z2347,Z3644⟩,⟨Z799,Z1543,(R u56 Z2666 56),Z3895⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3923,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z869,Z1584,(R u56 Z2754 56)⟩,⟨⟨(R u71 Z331 71),Z4005,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1002,Z1817,(R u57 Z3111 57)⟩,⟨⟨Z499,Z4085,Z499,Z499⟩,Z1193,(R u57 Z2080 57),Z3488⟩,⟨Z700,Z1428,(R u44 Z2448 44),Z3752⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3943,(R u65 Z71 65),(R u65 Z71 65)⟩,Z892,(R (R Z1627 u28 28) u30 30),Z2799⟩,⟨⟨(R u71 Z367 71),Z4025,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1046 u5 5),(R u37 (R Z1888 u5 5) 37),Z3317⟩,⟨⟨Z545,Z4106,Z545,Z545⟩,Z1222,(R (R (R Z2222 u105 105) u111 111) u123 123),Z3530⟩,⟨(R u71 Z745 71),Z1444,(R Z2563 u58 58),Z3821⟩⟩,⟨⟨⟨Z178,Z3962,Z178,Z178⟩,Z921,(R u37 (R u1 Z1666 1) 37),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z441,Z4045,Z441,Z441⟩,Z1123,(R u101 Z1933 101),Z3341⟩,⟨⟨(R Z595 u108 108),(R Z4130 u63 63),(R Z595 u108 108),(R Z595 u108 108)⟩,Z1288,Z2329,Z3593⟩,⟨Z780,Z1530,(R (R Z2644 u113 113) u123 123),Z3857⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3984,(R Z270 u5 5),(R Z270 u5 5)⟩,Z961,Z1749,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z469,(R Z4064 u63 63),Z469,Z469⟩,(R u71 Z1161 71),(R u56 Z2025 56),Z3412⟩,⟨⟨Z641,Z4148,Z641,Z641⟩,(R Z1366 u28 28),Z2358,Z3663⟩,⟨Z803,Z1549,Z2681,Z3900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3906,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u1 Z819 1),Z1555,Z2689⟩,⟨⟨Z292,Z3990,Z292,Z292⟩,Z970,Z1754,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z478,Z4069,Z478,Z478⟩,(R u71 Z1171 71),Z2048,Z3446⟩,⟨⟨(R Z651 u69 69),(R Z4155 u60 60),(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R Z1389 u89 89) u123 123),Z2367,Z3675⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3928,(R u1 Z41 1),(R u1 Z41 1)⟩,Z877,Z1590,(R u56 Z2764 56)⟩,⟨⟨(R u7 Z339 7),Z4012,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1019,(R u44 Z1833 44),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z515,Z4090,Z515,Z515⟩,(R u56 Z1198 56),(R u44 Z2130 44),Z3505⟩,⟨(R u7 Z707 7),Z1433,(R (R Z2483 u108 108) u111 111),Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3948,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z902,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u56 Z2813 56)⟩,⟨⟨Z387,(R Z4031 u60 60),Z387,Z387⟩,(R (R Z1073 u69 69) u117 117),Z1905,Z3323⟩,⟨⟨(R u44 Z561 44),Z4112,(R u44 Z561 44),(R u44 Z561 44)⟩,(R Z1233 u120 120),(R u44 Z2230 44),Z3564⟩,⟨Z761,(R Z1471 u30 30),Z2594,Z3827⟩⟩,⟨⟨⟨Z183,Z3971,Z183,Z183⟩,Z938,(R u101 (R u65 Z1698 65) 101),(R u57 Z2921 57)⟩,⟨⟨Z450,Z4051,Z450,Z450⟩,Z1128,(R u101 Z1940 101),Z3372⟩,⟨⟨Z602,Z4135,Z602,Z602⟩,(R (R Z1313 u30 30) u58 58),Z2339,Z3615⟩,⟨Z790,Z1536,Z2651,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3910,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z840 65),Z1564,(R Z2696 u120 120)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3994,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z991 u28 28),Z1765,(R u57 Z3013 57)⟩,⟨⟨Z482,Z4073,Z482,Z482⟩,Z1177,(R Z2058 u120 120),Z3456⟩,⟨⟨Z659,Z4160,Z659,Z659⟩,(R (R Z1393 u89 89) u123 123),Z2371,Z3710⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3936,(R u1 Z45 1),(R u1 Z45 1)⟩,Z881,Z1595,(R u56 Z2768 56)⟩,⟨⟨(R u7 Z343 7),Z4017,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1023,Z1854,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z525,(R Z4097 u60 60),Z525,Z525⟩,(R u56 Z1202 56),(R (R Z2165 u105 105) u108 108),Z3510⟩,⟨(R u7 Z719 7),Z1437,(R u57 Z2490 57),Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3953,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z907,Z1638,(R (R Z2855 u117 117) u120 120)⟩,⟨⟨(R u1 Z398 1),Z4035,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1097 u30 30),(R u37 Z1911 37),Z3328⟩,⟨⟨Z574,Z4116,Z574,Z574⟩,(R u57 Z1244 57),(R u44 Z2238 44),Z3570⟩,⟨Z770,(R (R Z1496 u89 89) u125 125),Z2618,Z3832⟩⟩,⟨⟨⟨Z187,(R Z3977 u60 60),Z187,Z187⟩,Z947,Z1726,(R u57 Z2925 57)⟩,⟨⟨Z456,Z4056,Z456,Z456⟩,(R u7 Z1141 7),(R u37 (R u7 Z1973 7) 37),Z3384⟩,⟨⟨(R Z621 u5 5),Z4140,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1341,Z2344,Z3620⟩,⟨Z796,Z1540,(R u56 Z2659 56),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3920,(R u65 Z31 65),(R u65 Z31 65)⟩,Z864,Z1581,(R u37 Z2714 37)⟩,⟨⟨(R u71 Z327 71),Z3999,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z996 u28 28),Z1799,(R u122 Z3093 122)⟩,⟨⟨Z491,(R Z4078 u63 63),Z491,Z491⟩,Z1187,(R u57 Z2070 57),Z3471⟩,⟨⟨Z685,(R Z4167 u63 63),Z685,Z685⟩,Z1425,(R Z2406 u63 63),Z3716⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3940,(R u65 Z65 65),(R u65 Z65 65)⟩,Z885,Z1604,Z2772⟩,⟨⟨(R u71 Z364 71),Z4021,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1034,(R Z1869 u108 108),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨Z538,(R Z4101 u63 63),Z538,Z538⟩,Z1213,(R (R (R (R Z2219 u105 105) u108 108) u111 111) u123 123),Z3521⟩,⟨(R u71 Z736 71),Z1441,Z2541,Z3792⟩⟩,⟨⟨⟨Z160,Z3958,Z160,Z160⟩,Z916,(R Z1656 u128 128),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R u65 Z424 65),Z4042,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1102 u30 30),(R u37 Z1915 37),Z3336⟩,⟨⟨Z583,(R Z4127 u60 60),Z583,Z583⟩,(R u57 Z1251 57),(R u37 Z2291 37),Z3579⟩,⟨Z775,Z1527,Z2639,Z3841⟩⟩,⟨⟨⟨Z264,Z3981,Z264,Z264⟩,Z954,Z1732,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z460,Z4060,Z460,Z460⟩,(R u7 Z1148 7),(R u101 (R u71 Z2000 71) 101),Z3390⟩,⟨⟨Z631,Z4145,Z631,Z631⟩,(R Z1363 u28 28),Z2348,Z3645⟩,⟨Z800,Z1544,Z2675,Z3896⟩⟩⟩,⟨⟨⟨⟨Z35,Z3924,Z35,Z35⟩,Z871,Z1585,(R u56 Z2755 56)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4008,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1015,Z1818,(R u57 Z3112 57)⟩,⟨⟨Z503,Z4086,Z503,Z503⟩,Z1194,Z2117,Z3491⟩,⟨Z701,Z1429,(R u44 Z2453 44),Z3754⟩⟩,⟨⟨⟨Z87,Z3944,Z87,Z87⟩,Z894,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z2800 u117 117) u120 120)⟩,⟨⟨(R u71 Z368 71),Z4026,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1049 u5 5),(R u101 Z1890 101),Z3318⟩,⟨⟨Z546,Z4107,Z546,Z546⟩,Z1225,(R u44 Z2224 44),Z3531⟩,⟨(R u71 Z748 71),Z1447,(R Z2565 u58 58),Z3823⟩⟩,⟨⟨⟨Z179,Z3965,Z179,Z179⟩,Z922,(R u37 (R u1 Z1672 1) 37),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z443,(R Z4047 u60 60),Z443,Z443⟩,Z1124,(R u101 Z1934 101),Z3351⟩,⟨⟨(R Z596 u108 108),(R Z4131 u63 63),(R Z596 u108 108),(R Z596 u108 108)⟩,Z1296,Z2332,Z3610⟩,⟨Z783,Z1531,(R (R Z2646 u113 113) u123 123),Z3861⟩⟩,⟨⟨⟨Z285,Z3985,Z285,Z285⟩,Z964,Z1750,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z470,Z4065,Z470,Z470⟩,(R u71 Z1163 71),(R u56 Z2028 56),Z3425⟩,⟨⟨Z644,(R Z4150 u60 60),Z644,Z644⟩,Z1367,Z2359,Z3665⟩,⟨Z804,Z1551,Z2682,Z3901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3907,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u1 Z823 1),Z1556,Z2693⟩,⟨⟨Z293,Z3991,Z293,Z293⟩,Z971,Z1759,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z479,Z4070,Z479,Z479⟩,(R u71 Z1172 71),Z2050,Z3449⟩,⟨⟨Z652,Z4156,Z652,Z652⟩,(R (R Z1390 u89 89) u123 123),Z2368,Z3689⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3933 u60 60),(R u1 Z42 1),(R u1 Z42 1)⟩,Z878,Z1591,(R u56 Z2765 56)⟩,⟨⟨(R u7 Z340 7),(R Z4014 u60 60),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1020,(R u44 Z1836 44),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z520,Z4091,Z520,Z520⟩,Z1199,Z2135,Z3506⟩,⟨(R u7 Z710 7),Z1434,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3949,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z903,Z1633,(R Z2832 u63 63)⟩,⟨⟨(R u1 Z389 1),Z4032,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1075 u69 69) u117 117),(R u37 Z1906 37),Z3324⟩,⟨⟨(R u44 Z564 44),(R Z4113 u63 63),(R u44 Z564 44),(R u44 Z564 44)⟩,(R Z1234 u120 120),(R u44 Z2232 44),Z3566⟩,⟨Z762,(R Z1472 u30 30),Z2615,Z3828⟩⟩,⟨⟨⟨Z184,Z3972,Z184,Z184⟩,Z940,Z1712,(R u57 Z2922 57)⟩,⟨⟨Z452,Z4053,Z452,Z452⟩,(R u7 Z1135 7),Z1957,Z3373⟩,⟨⟨Z605,(R Z4137 u60 60),Z605,Z605⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2341,Z3616⟩,⟨Z791,Z1537,(R u56 Z2653 56),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3914,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u65 Z843 65),Z1565,(R Z2699 u120 120)⟩,⟨⟨(R u71 Z319 71),(R Z3996 u60 60),(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z992 u28 28),Z1773,(R u57 Z3014 57)⟩,⟨⟨Z483,Z4074,Z483,Z483⟩,Z1182,(R Z2060 u120 120),Z3458⟩,⟨⟨(R Z675 u30 30),(R Z4161 u63 63),(R Z675 u30 30),(R Z675 u30 30)⟩,Z1421,Z2373,Z3712⟩⟩,⟨⟨⟨Z61,(R Z3937 u63 63),Z61,Z61⟩,Z882,Z1597,(R u56 Z2769 56)⟩,⟨⟨Z360,Z4018,Z360,Z360⟩,Z1025,(R Z1866 u108 108),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z526,(R Z4098 u60 60),Z526,Z526⟩,Z1203,Z2170,Z3512⟩,⟨(R u7 Z722 7),Z1438,(R u57 Z2493 57),Z3784⟩⟩,⟨⟨⟨Z141,Z3954,Z141,Z141⟩,Z909,Z1653,(R (R Z2856 u117 117) u120 120)⟩,⟨⟨Z410,Z4037,Z410,Z410⟩,(R Z1098 u30 30),(R u37 Z1912 37),Z3331⟩,⟨⟨Z575,Z4118,Z575,Z575⟩,(R u57 Z1245 57),(R u44 Z2241 44),Z3572⟩,⟨Z771,(R Z1497 u125 125),Z2626,Z3833⟩⟩,⟨⟨⟨Z247,Z3978,Z247,Z247⟩,Z948,Z1727,(R u57 Z2926 57)⟩,⟨⟨Z457,Z4057,Z457,Z457⟩,(R u7 Z1143 7),(R u37 (R u7 Z1974 7) 37),Z3385⟩,⟨⟨(R Z623 u5 5),Z4141,(R Z623 u5 5),(R Z623 u5 5)⟩,Z1358,Z2345,Z3632⟩,⟨Z797,Z1541,(R u56 Z2660 56),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3921,(R u65 Z32 65),(R u65 Z32 65)⟩,Z866,Z1582,(R u37 Z2716 37)⟩,⟨⟨(R u71 Z328 71),Z4000,(R u71 Z328 71),(R u71 Z328 71)⟩,Z999,Z1813,(R (R (R Z3103 u108 108) u123 123) u128 128)⟩,⟨⟨Z493,Z4079,Z493,Z493⟩,(R u56 Z1189 56),(R u57 Z2074 57),Z3472⟩,⟨Z697,Z1426,Z2435,Z3718⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3941,(R u65 Z69 65),(R u65 Z69 65)⟩,Z887,Z1606,Z2773⟩,⟨⟨(R u71 Z365 71),Z4022,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1038,(R Z1870 u108 108),(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨⟨Z540,(R Z4102 u63 63),Z540,Z540⟩,Z1219,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3524⟩,⟨(R u71 Z739 71),Z1442,Z2560,Z3818⟩⟩,⟨⟨⟨Z161,(R Z3959 u63 63),Z161,Z161⟩,Z917,(R Z1657 u128 128),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4043,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1110,Z1931,Z3337⟩,⟨⟨Z586,Z4128,Z586,Z586⟩,(R u57 Z1253 57),(R u101 Z2311 101),Z3589⟩,⟨Z777,Z1528,(R (R Z2641 u113 113) u123 123),Z3853⟩⟩,⟨⟨⟨Z267,Z3982,Z267,Z267⟩,Z956,Z1734,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z462,(R Z4062 u60 60),Z462,Z462⟩,(R u7 Z1149 7),Z2011,Z3395⟩,⟨⟨Z635,(R Z4146 u63 63),Z635,Z635⟩,(R Z1364 u28 28),Z2349,Z3651⟩,⟨Z801,Z1546,Z2676,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3925,(R u1 Z36 1),(R u1 Z36 1)⟩,Z873,Z1586,Z2758⟩,⟨⟨Z334,Z4009,Z334,Z334⟩,Z1016,Z1822,(R u57 Z3123 57)⟩,⟨⟨Z505,Z4087,Z505,Z505⟩,(R u56 Z1195 56),Z2124,Z3495⟩,⟨Z702,Z1430,(R Z2459 u64 64),Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3945,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z895,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2806⟩,⟨⟨(R u71 Z369 71),Z4027,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1051,(R u101 Z1891 101),Z3319⟩,⟨⟨Z547,Z4108,Z547,Z547⟩,(R Z1230 u120 120),(R u44 Z2225 44),Z3534⟩,⟨(R Z754 u111 111),(R Z1468 u30 30),(R Z2566 u58 58),Z3824⟩⟩,⟨⟨⟨Z180,Z3967,Z180,Z180⟩,Z926,(R u37 (R u1 Z1677 1) 37),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z444,Z4048,Z444,Z444⟩,Z1125,(R u101 Z1936 101),Z3352⟩,⟨⟨(R Z597 u108 108),Z4132,(R Z597 u108 108),(R Z597 u108 108)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2333,Z3612⟩,⟨Z785,Z1532,Z2647,Z3866⟩⟩,⟨⟨⟨Z287,Z3986,Z287,Z287⟩,Z966,Z1751,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z472,Z4066,Z472,Z472⟩,(R u71 Z1165 71),(R u56 Z2030 56),Z3427⟩,⟨⟨(R Z646 u69 69),Z4151,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1373,Z2362,Z3666⟩,⟨Z811,Z1552,Z2683,Z3903⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
