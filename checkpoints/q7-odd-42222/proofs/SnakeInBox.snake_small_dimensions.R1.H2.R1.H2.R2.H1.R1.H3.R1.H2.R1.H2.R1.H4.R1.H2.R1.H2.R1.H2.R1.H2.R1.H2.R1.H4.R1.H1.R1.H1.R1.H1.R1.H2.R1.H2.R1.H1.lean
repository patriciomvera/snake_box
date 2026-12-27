import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2442044 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 12214255623) (lf 286725) (lf 286725)) (lf 123705863954589) (lf 11584834533905444192282) (lf 1892455)) (node (node (lf 95118293082253) (lf 11274936360) (lf 95118293082253) (lf 95118293082253)) (lf 125905692565637) (lf 70922862583841) (lf 7986798679)) (node (node (lf 86321931657363) (lf 117660629778496) (lf 86321931657363) (lf 86321931657363)) (lf 130304812884133) (lf 663631) (lf 3490067)) (node (lf 32437673631771) (lf 12282388643) (lf 136903762026697) (lf 3211591))) (node (node (node (lf 4630814725) (lf 2031623) (lf 4630814725) (lf 4630814725)) (lf 8265006124671624741008) (lf 103916399599773) (lf 6912811049)) (node (node (lf 1140957193) (lf 116559775957036) (lf 1140957193) (lf 1140957193)) (lf 127005338427555) (lf 680003) (lf 1711438235534573676)) (node (node (lf 6641530511650192507012) (lf 116561655005256) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11879702699) (lf 14430134419) (lf 3277089)) (node (lf 15944730714125) (lf 846777897163571348) (lf 51132995575837) (lf 3539285))) (node (node (node (lf 1122439) (lf 116558433779736) (lf 1122439) (lf 1122439)) (lf 8338730055520019054755) (lf 9298010295745849426076) (lf 8389500973)) (node (node (lf 14027071633) (lf 15033860148) (lf 14027071633) (lf 14027071633)) (lf 97318121824393) (lf 56630687899719) (lf 3162371)) (node (node (lf 118207768879251) (lf 15034122324) (lf 118207768879251) (lf 118207768879251)) (lf 26941055115281) (lf 990909030104334484) (lf 3457325)) (node (lf 8117414157133615890572) (lf 105015642841255) (lf 15101321431) (lf 3457381))) (node (node (node (lf 110512261111941) (lf 10469629980) (lf 110512261111941) (lf 110512261111941)) (lf 88255274378863047984037892) (lf 106115691372703) (lf 13577380159482921353264)) (node (node (lf 1220629) (lf 16644489270) (lf 1220629) (lf 1220629)) (lf 102815948431523) (lf 114912455598217) (lf 3178761)) (node (node (lf 10330320810210796666888) (lf 126459138850916) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 797232803100295312) (lf 48934106603593) (lf 3211583)) (node (lf 12819095707) (lf 136901614297241) (lf 1859683) (lf 3375485)))) (node (node (node (node (lf 1335429) (lf 1105987) (lf 1335429) (lf 1335429)) (lf 88521223381137) (lf 105015911211163) (lf 131407143526567)) (node (node (lf 139271) (lf 125355600674856) (lf 139271) (lf 139271)) (lf 30239321546787) (lf 11806492703664705503264) (lf 2040024)) (node (node (lf 117108525670547) (lf 16644571200) (lf 117108525670547) (lf 117108525670547)) (lf 8707655931444491223180) (lf 1712209) (lf 3424537)) (node (lf 1270046982769172498) (lf 1482805) (lf 123709622395033) (lf 3244363))) (node (node (node (lf 13221568645) (lf 2080775) (lf 13221568645) (lf 13221568645)) (lf 3422855203) (lf 106115557138589) (lf 598057)) (node (node (lf 2214731785) (lf 126455380754476) (lf 2214731785) (lf 2214731785)) (lf 8486285992611741450374) (lf 55531042054213) (lf 139104127525053)) (node (node (lf 7822230220957885309060) (lf 126457259802696) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11745452199) (lf 51133264076821) (lf 3178789)) (node (lf 51129505521677) (lf 1499191) (lf 15101305045) (lf 3539287))) (node (node (node (lf 1122313) (lf 126454038577176) (lf 1122313) (lf 1122313)) (lf 29140078338083) (lf 35738356244511) (lf 139104127590573)) (node (node (lf 1812111379) (lf 138550545711156) (lf 1812111379) (lf 1812111379)) (lf 828755251310133384) (lf 126457260597382) (lf 3252619)) (node (node (lf 118209782145171) (lf 17047388244) (lf 118209782145171) (lf 118209782145171)) (lf 35737416572945) (lf 103367511432038939215151174) (lf 3424565)) (node (lf 4228128799) (lf 828762948696850582) (lf 123710025162911) (lf 3309935))) (node (node (node (lf 110512261243017) (lf 125354795368476) (lf 110512261243017) (lf 110512261243017)) (lf 125905424130211) (lf 105015911309487) (lf 974899)) (node (node (lf 29139004465171) (lf 109963645616186) (lf 29139004465171) (lf 29139004465171)) (lf 102266125508770) (lf 972891882211819656) (lf 3244301)) (node (node (lf 10330573015638421438472) (lf 16644882534) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 3691421747) (lf 123709622509781) (lf 3326271)) (node (lf 8191210140627843104918) (lf 101716973658265) (lf 15369789603) (lf 3473789)))) (node (node (node (node (lf 89070240841860) (lf 14228185172) (lf 89070240841860) (lf 89070240841860)) (lf 123705863938193) (lf 846779546229620890) (lf 130857387704486)) (node (node (lf 1187975) (lf 17047027752) (lf 1187975) (lf 1187975)) (lf 56628540203047) (lf 106115691421857) (lf 16711876792)) (node (node (lf 117108525703317) (lf 14227767363) (lf 117108525703317) (lf 117108525703317)) (lf 1433647) (lf 14027391120) (lf 3244315)) (node (lf 102814874558611) (lf 1387137825643986964) (lf 1810643) (lf 3178833))) (node (node (node (lf 13221666949) (lf 94568200896536) (lf 13221666949) (lf 13221666949)) (lf 11208532131) (lf 139101174472861) (lf 109412288176133265261609002)) (node (node (lf 82209907429036952849055752) (lf 100067638165556) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 26940786663461) (lf 125908377215173) (lf 139104060407996)) (node (node (lf 47830433718291) (lf 14227767375) (lf 47830433718291) (lf 47830433718291)) (lf 16040452263) (lf 12544200348022960848916) (lf 3457321)) (node (lf 88521223397517) (lf 11437260579116744491030) (lf 14832803997) (lf 3211615))) (node (node (node (lf 22541666230281) (lf 92369446043676) (lf 22541666230281) (lf 22541666230281)) (lf 24741763391493) (lf 34638576148511) (lf 1957999)) (node (node (lf 10403094675) (lf 12214362166) (lf 10403094675) (lf 10403094675)) (lf 32438747504683) (lf 40136939708425) (lf 3350935)) (node (node (lf 7896026205551489900678) (lf 16644751446) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 97318524526761) (lf 122610110881991) (lf 3359031)) (node (lf 4228112407) (lf 101717107974313) (lf 140202699579551) (lf 3359091))) (node (node (node (lf 24740957921293) (lf 17046929436) (lf 24740957921293) (lf 24740957921293)) (lf 99517413531813) (lf 140200551866527) (lf 811091)) (node (node (lf 46731190542357) (lf 15033909306) (lf 46731190542357) (lf 46731190542357)) (lf 11068532859376786292772) (lf 6241787981) (lf 3244303)) (node (node (lf 101715631349909) (lf 2081016) (lf 101715631349909) (lf 101715631349909)) (lf 3959873587) (lf 136904298930391) (lf 3440961)) (node (lf 35736342749209) (lf 136902151184553) (lf 6778560549) (lf 10200743943)))) (node (node (node (node (lf 2483101701) (lf 1835143) (lf 2483101701) (lf 2483101701)) (lf 123708011454617) (lf 139101174472891) (lf 6913040457)) (node (node (lf 1433735) (lf 105564659515436) (lf 1433735) (lf 1433735)) (lf 100617059377319) (lf 869299194036617376) (lf 8255266875)) (node (node (lf 99516339626117) (lf 15435874371) (lf 99516339626117) (lf 99516339626117)) (lf 3154468903) (lf 14430150867) (lf 3440925)) (node (lf 12550627475) (lf 99517816152213) (lf 1728667) (lf 3391829))) (node (node (node (lf 73735) (lf 105563317338136) (lf 73735) (lf 73735)) (lf 11476983971) (lf 139100905906333) (lf 68726792478765)) (node (node (lf 10805715081) (lf 109963242962996) (lf 10805715081) (lf 10805715081)) (lf 2751766537) (lf 116561655931012) (lf 17114579134)) (node (node (lf 47832446984211) (lf 2031695) (lf 47832446984211) (lf 47832446984211)) (lf 35737416622121) (lf 121510330671253) (lf 3326251)) (node (lf 8117288054694580748428) (lf 11437512784544503480342) (lf 139103322218653) (lf 3342687))) (node (node (node (lf 79791760605864921497911300) (lf 102265050841116) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 29140078338053) (lf 106115691405487) (lf 17047609518)) (node (node (lf 12013723795) (lf 117659958689846) (lf 12013723795) (lf 12013723795)) (lf 10994736874783114616866) (lf 114912455614661) (lf 3490053)) (node (node (lf 48929945346069) (lf 15436873830) (lf 48929945346069) (lf 48929945346069)) (lf 97318390276241) (lf 972895731106496662) (lf 3522871)) (node (lf 10805829783) (lf 106115288719513) (lf 1013431976714764448) (lf 3252619))) (node (node (node (lf 9887797112474236461060) (lf 102265856147496) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 125906229469349) (lf 9371810785588751483038) (lf 1859795)) (node (node (lf 29139004465157) (lf 17047175226) (lf 29139004465157) (lf 29139004465157)) (lf 130304007577771) (lf 5167947789) (lf 3457297)) (node (lf 7969822186296669536392) (lf 12550840499) (lf 136903762043033) (lf 3547567)) (node (lf 35736342700049) (lf 9150449853405433594008) (lf 129757741858980) (lf 11275395112))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12214919222) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 106113677910169) (lf 11585104751532957909034) (lf 7986864231)) (node (node (lf 95118293049477) (lf 116559507521576) (lf 95118293049477) (lf 95118293049477)) (lf 125906229436549) (lf 1441187619047604256) (lf 7986798647)) (node (node (lf 99516071190675) (lf 15033958464) (lf 99516071190675) (lf 99516071190675)) (lf 130304812884109) (lf 647239) (lf 3227927)) (node (lf 32437539397651) (lf 12282388627) (lf 119311307448473) (lf 3227975))) (node (node (node (lf 78582687194285503361908741) (lf 2031751) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1335331) (lf 139100906021037) (lf 827465)) (node (node (lf 2214731789) (lf 117659287601196) (lf 2214731789) (lf 2214731789)) (lf 127005875298467) (lf 811075) (lf 1711438235534573660)) (node (node (lf 7822122132367603810436) (lf 117661166649416) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11879702695) (lf 1728659) (lf 3326241)) (node (lf 51129237069845) (lf 828761849185206420) (lf 68725718556701) (lf 3359063))) (node (node (node (lf 1237127) (lf 117657945423896) (lf 1237127) (lf 1237127)) (lf 1351717) (lf 1564735) (lf 68726792429645)) (node (node (lf 14027202705) (lf 125356405981236) (lf 14027202705) (lf 14027202705)) (lf 6789194545579406164104) (lf 98531217785703672605851654) (lf 3187075)) (node (node (lf 100615985504407) (lf 125358553464916) (lf 100615985504407) (lf 100615985504407)) (lf 3288703017) (lf 990910679573102740) (lf 3522861)) (node (lf 1302559) (lf 105015642742935) (lf 17114603743) (lf 3359083))) (node (node (node (lf 92919001391241) (lf 116558702215196) (lf 92919001391241) (lf 92919001391241)) (lf 88255274414891845003001860) (lf 140200686117047) (lf 1007735)) (node (node (lf 15944596496403) (lf 138550679928886) (lf 15944596496403) (lf 15944596496403)) (lf 102816082649251) (lf 972891882211819716) (lf 3227913)) (node (node (lf 10330573015638421454868) (lf 16644866148) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 864788446912544912) (lf 48934106603545) (lf 3244351)) (node (lf 12819095703) (lf 106115288703145) (lf 7181459491) (lf 3391869)))) (node (node (node (node (lf 1204359) (lf 13422362631) (lf 1204359) (lf 1204359)) (lf 106113677893785) (lf 855787295844221098) (lf 127008828350631)) (node (node (lf 253969) (lf 126455112319016) (lf 253969) (lf 253969)) (lf 30239724216359) (lf 1441222253865205792) (lf 2039992)) (node (node (lf 117110136283283) (lf 138551351017536) (lf 117110136283283) (lf 117110136283283)) (lf 8707709976289488486540) (lf 5436416017) (lf 3490073)) (node (lf 87421711769747) (lf 1387137825643986964) (lf 136904298930329) (lf 3260747))) (node (node (node (lf 10000375941) (lf 2080903) (lf 10000375941) (lf 10000375941)) (lf 2886000675) (lf 139101174472885) (lf 7315742763)) (node (node (lf 3288473609) (lf 16644407340) (lf 3288473609) (lf 3288473609)) (lf 8486322024707362447494) (lf 46734143692805) (lf 16980476124)) (node (node (lf 1237015) (lf 16644636744) (lf 1237015) (lf 1237015)) (lf 12819226795) (lf 12544200349672429731908) (lf 3227941)) (node (lf 51129237020685) (lf 34638307680295) (lf 16980386013) (lf 3244381))) (node (node (node (lf 22541666164741) (lf 16644243480) (lf 22541666164741) (lf 22541666164741)) (lf 55528357404707) (lf 35738356211759) (lf 16913375460)) (node (node (lf 1812127763) (lf 17047126068) (lf 1812127763) (lf 1812127763)) (lf 828759099802173576) (lf 126458200121478) (lf 3285391)) (node (node (lf 118209782210711) (lf 15034138710) (lf 118209782210711) (lf 118209782210711)) (lf 4362477609) (lf 103366625961301253300994070) (lf 3473717)) (node (lf 2080595991) (lf 855785096552431766) (lf 140202833862815) (lf 3408241))) (node (node (node (lf 6198790635083801870468) (lf 126454307012636) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 99517413499043) (lf 105015911309471) (lf 1007715)) (node (node (lf 46731190509587) (lf 12482895930) (lf 46731190509587) (lf 46731190509587)) (lf 102266259726498) (lf 972891882211803272) (lf 3326221)) (node (node (lf 88520954929301) (lf 138553901154406) (lf 88520954929301) (lf 88520954929301)) (lf 3959857203) (lf 119311441764553) (lf 3350935)) (node (lf 1318945) (lf 136901614280873) (lf 15504007331) (lf 3506557)))) (node (node (node (node (lf 1089541) (lf 14362001415) (lf 1089541) (lf 1089541)) (lf 123708011454621) (lf 855786745484361882) (lf 127008761233574)) (node (node (lf 1302673) (lf 98967589650476) (lf 1302673) (lf 1302673)) (lf 88859811084653856798556166) (lf 869299194305118384) (lf 16711876792)) (node (node (lf 99516071190661) (lf 14362001475) (lf 99516071190661) (lf 99516071190661)) (lf 3288719403) (lf 1728595) (lf 3277083)) (node (lf 10537361555) (lf 1387137825643986964) (lf 1810587) (lf 3211601))) (node (node (node (lf 13221798021) (lf 98966247473176) (lf 13221798021) (lf 13221798021)) (lf 11476967587) (lf 103915996946589) (lf 1941613)) (node (node (lf 10805715085) (lf 102266661453876) (lf 10805715085) (lf 10805715085)) (lf 22542605918217) (lf 117111478853765) (lf 140203773386943)) (node (node (lf 30238650343447) (lf 14362001487) (lf 30238650343447) (lf 30238650343447)) (lf 16040583343) (lf 12544200349672429617172) (lf 3195179)) (node (lf 103914654638229) (lf 11437512784544503578662) (lf 16980353181) (lf 3277151))) (node (node (node (lf 40133852274697) (lf 94568469331996) (lf 40133852274697) (lf 40133852274697)) (lf 55528357437477) (lf 11732417495893935505438) (lf 13503516619794991923246)) (node (node (lf 12013707411) (lf 109963377180726) (lf 12013707411) (lf 12013707411)) (lf 32438613270563) (lf 5436416071) (lf 3391749)) (node (node (lf 7896026205551422750854) (lf 138552827412566) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106114751783085) (lf 122610110881943) (lf 3408183)) (node (lf 6375596055) (lf 101717107974297) (lf 123709890961617) (lf 3506547))) (node (node (node (lf 42334217707533) (lf 94569274638376) (lf 42334217707533) (lf 42334217707533)) (lf 95119098552453) (lf 140200551833775) (lf 811059)) (node (node (lf 29138736029701) (lf 125356808634426) (lf 29138736029701) (lf 29138736029701)) (lf 11068532859376786292748) (lf 5436448781) (lf 3260687)) (node (node (lf 6789122479188201341064) (lf 17047715964) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3691405347) (lf 123709622509721) (lf 3473729)) (node (lf 18143888220177) (lf 136902151184537) (lf 13134568224772871192612) (lf 10201653272)))) (node (node (node (node (lf 4630585349) (lf 15301640199) (lf 4630585349) (lf 4630585349)) (lf 123708011454609) (lf 103916399665325) (lf 6913040425)) (node (node (lf 1433759) (lf 11543273516) (lf 1433759) (lf 1433759)) (lf 127005338443943) (lf 869298094524989600) (lf 2072701)) (node (node (lf 117108525670533) (lf 2031683) (lf 117108525670533) (lf 117108525670533)) (lf 4228243499) (lf 1745107) (lf 3522845)) (node (lf 837756402579759250) (lf 103916265447573) (lf 122060556353690) (lf 3424597))) (node (node (node (lf 188423) (lf 10201096216) (lf 188423) (lf 188423)) (lf 12013854883) (lf 7084401006900703232156) (lf 8389501029)) (node (node (lf 11879456905) (lf 12080242740) (lf 11879456905) (lf 11879456905)) (lf 10920688686960707141640) (lf 125357748953220) (lf 140203706269886)) (node (node (lf 47832447049751) (lf 16912449615) (lf 47832447049751) (lf 47832447049751)) (lf 3288719401) (lf 990910679573217476) (lf 3375405)) (node (lf 8117414157133615939732) (lf 93696104730988573316399126) (lf 139103053717661) (lf 3514795))) (node (node (node (lf 92918464454789) (lf 105563585773596) (lf 92918464454789) (lf 92918464454789)) (lf 55528894341157) (lf 106115691405471) (lf 1056877)) (node (node (lf 14161207443) (lf 15033876534) (lf 14161207443) (lf 14161207443)) (lf 10994736881380318601250) (lf 119310502125765) (lf 3514795)) (node (node (lf 18143619768329) (lf 2031840) (lf 18143619768329) (lf 18143619768329)) (lf 106114751766673) (lf 999917878962077846) (lf 3359035)) (node (lf 12819112095) (lf 136902151184567) (lf 1013431976714698912) (lf 3449251))) (node (node (node (lf 9887797121270329483268) (lf 105564391079976) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 125905424130181) (lf 1581121) (lf 1859763)) (node (node (lf 46731190509573) (lf 109964048269376) (lf 46731190509573) (lf 46731190509573)) (lf 130303739125925) (lf 7315628109) (lf 3490065)) (node (lf 7969822190145161576584) (lf 12148170915) (lf 123709622493385) (lf 3178821)) (node (lf 10625473221738958618640) (lf 9150418326558640242840) (lf 125909249589412) (lf 11543085063))))) (node (node (node (node (node (lf 1106053) (lf 12482723847) (lf 1106053) (lf 1106053)) (lf 123705863954585) (lf 11585104751532957909018) (lf 7449927719)) (node (node (lf 85771571798148) (lf 117659019165736) (lf 85771571798148) (lf 85771571798148)) (lf 8412526040113556504708) (lf 1441222253865320496) (lf 7986667575)) (node (node (lf 117108257235091) (lf 125357211287616) (lf 117108257235091) (lf 117108257235091)) (lf 6936768500368374268044) (lf 778319) (lf 3375385)) (node (lf 1270031589472165906) (lf 12550824099) (lf 136903762026649) (lf 3162443))) (node (node (node (lf 10000343173) (lf 16912449543) (lf 10000343173) (lf 10000343173)) (lf 2617548835) (lf 139100906021021) (lf 827433)) (node (node (lf 3288473613) (lf 15033794604) (lf 3288473613) (lf 3288473613)) (lf 127005875364007) (lf 1613893) (lf 1711436586065690716)) (node (node (lf 7822230220957885309074) (lf 15034024008) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12819243183) (lf 1744981) (lf 3359011)) (node (lf 51129237069837) (lf 846776247694688404) (lf 68725718491165) (lf 3408215))) (node (node (node (lf 1368199) (lf 15033630744) (lf 1368199) (lf 1368199)) (lf 24741763391523) (lf 35738356244535) (lf 68726792429613)) (node (node (lf 7674638256168252833928) (lf 126455917625396) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 828759099802173604) (lf 127008023060679) (lf 3195139)) (node (node (lf 118209782161559) (lf 16644735060) (lf 118209782161559) (lf 118209782161559)) (lf 35737416605713) (lf 1761367) (lf 3375413)) (node (lf 2214846491) (lf 855785096552530086) (lf 15101321375) (lf 3244399))) (node (node (node (lf 110511187435657) (lf 117658213859356) (lf 110511187435657) (lf 110511187435657)) (lf 95119098552483) (lf 140200686117039) (lf 974947)) (node (node (lf 29138736029715) (lf 17047142454) (lf 29138736029715) (lf 29138736029715)) (lf 95669055742114) (lf 7969930299079227113608) (lf 3178765)) (node (node (lf 10330573011789929414664) (lf 138553766936676) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 864788446778294416) (lf 48934106505241) (lf 3277119)) (node (lf 14966579351) (lf 106115288703129) (lf 106993846205060452603936802) (lf 3416479)))) (node (node (node (node (lf 1335431) (lf 13422878792) (lf 1335431) (lf 1335431)) (lf 123705863938201) (lf 855787295844221082) (lf 131407143297191)) (node (node (lf 385041) (lf 16644374568) (lf 385041) (lf 385041)) (lf 56628540153895) (lf 106115691421881) (lf 16711876792)) (node (node (lf 86321931657349) (lf 17047224384) (lf 86321931657349) (lf 86321931657349)) (lf 8707709974640019669132) (lf 12396576851988690042896) (lf 3522841)) (node (lf 102815008792731) (lf 169328347856932) (lf 136903761928345) (lf 3293515))) (node (node (node (lf 13221601413) (lf 85772107743256) (lf 13221601413) (lf 13221601413)) (lf 6644129827) (lf 106115557073053) (lf 7449960491)) (node (node (lf 3288604689) (lf 138550008840236) (lf 3288604689) (lf 3288604689)) (lf 8486322024707295297670) (lf 55531042086981) (lf 16980476092)) (node (node (lf 17044108140563) (lf 138551887888456) (lf 17044108140563) (lf 17044108140563)) (lf 16040452267) (lf 12544200349672429731860) (lf 3309863)) (node (lf 10478164982626875818004) (lf 34638307581975) (lf 15101304989) (lf 3277149))) (node (node (node (lf 40133852209157) (lf 138548666662936) (lf 40133852209157) (lf 40133852209157)) (lf 55528894275619) (lf 35738356211743) (lf 15906668716)) (node (node (lf 82814444134824463330082835) (lf 102266795671606) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 828759099802157192) (lf 1646665) (lf 3293443)) (node (node (lf 6715326495144419672198) (lf 125358687682646) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3288670225) (lf 103367511432038939215151126) (lf 3506485)) (node (lf 4228112411) (lf 855784546461073558) (lf 17114587351) (lf 3457393))) (node (node (node (lf 7379382255801213173892) (lf 16644276252) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 125905692565667) (lf 140200551866551) (lf 1007699)) (node (node (lf 46732801122323) (lf 116560715481146) (lf 46732801122323) (lf 46732801122323)) (lf 1417261) (lf 876621) (lf 3162383)) (node (node (lf 101715094462613) (lf 17047535718) (lf 101715094462613) (lf 101715094462613)) (lf 3557187619) (lf 136903762043093) (lf 3375425)) (node (lf 18144022470681) (lf 136901614280857) (lf 1876069) (lf 3539325)))) (node (node (node (node (lf 872488965) (lf 14362402902) (lf 872488965) (lf 872488965)) (lf 106113677861009) (lf 106115557187765) (lf 1071983720075411622)) (node (node (lf 1433745) (lf 100067101294636) (lf 1433745) (lf 1433745)) (lf 100616656707747) (lf 869299194305118368) (lf 8389615723)) (node (node (lf 117108257235077) (lf 1835075) (lf 117108257235077) (lf 117108257235077)) (lf 3288719399) (lf 5839167571) (lf 3326235)) (node (lf 12550643867) (lf 169328347742228) (lf 1827027) (lf 3244369))) (node (node (node (lf 7231862348606289805445) (lf 100065759117336) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12013838499) (lf 139100905971885) (lf 8389501035)) (node (node (lf 11879456909) (lf 105565196386356) (lf 11879456909) (lf 11879456909)) (lf 26940786663433) (lf 125907571875973) (lf 17114710238)) (node (node (lf 47830836387863) (lf 1835087) (lf 47830836387863) (lf 47830836387863)) (lf 1450033) (lf 119311307530437) (lf 3244331)) (node (lf 121508719730837) (lf 11437512784544503578646) (lf 139103322218709) (lf 3293535))) (node (node (node (lf 40134926016521) (lf 98966515908636) (lf 40134926016521) (lf 40134926016521)) (lf 29139809902597) (lf 11732412989545260630046) (lf 140203773452463)) (node (node (lf 14161191059) (lf 12214460470) (lf 14161191059) (lf 14161191059)) (lf 58827831877675) (lf 4899528713) (lf 3449251)) (node (node (lf 1253401) (lf 17047404630) (lf 1253401) (lf 1253401)) (lf 106114751783081) (lf 999917878962176198) (lf 3424567)) (node (lf 6375858207) (lf 136901614297269) (lf 1013431976714764496) (lf 3539315))) (node (node (node (lf 24740957888517) (lf 98967321215016) (lf 24740957888517) (lf 24740957888517)) (lf 125905692598437) (lf 140200551833759) (lf 679987)) (node (node (lf 46730922074117) (lf 16644522042) (lf 46730922074117) (lf 46730922074117)) (lf 11068532859376786243596) (lf 6241755205) (lf 3293455)) (node (lf 7969714099905612644488) (lf 3691405331) (lf 136903762043081) (lf 3506497)) (node (lf 35736342732825) (lf 136901614182553) (lf 130307497681093) (lf 10469212167)))) (node (node (node (node (lf 2483134469) (lf 15301927012) (lf 2483134469) (lf 2483134469)) (lf 7084274890716363292816) (lf 103916399665309) (lf 843849)) (node (node (lf 95668115996806) (lf 109962706092076) (lf 95668115996806) (lf 95668115996806)) (lf 127005875314855) (lf 565315) (lf 68727732019293)) (node (node (lf 117110136348821) (lf 2080835) (lf 117110136348821) (lf 117110136348821)) (lf 4228243495) (lf 14295916691) (lf 3178785)) (node (lf 1286173) (lf 101716973625493) (lf 1810525) (lf 3473749))) (node (node (node (lf 319495) (lf 109961363914776) (lf 319495) (lf 319495)) (lf 15235080355) (lf 9298023808194401697964) (lf 7315693613)) (node (node (lf 14026940553) (lf 116560312827956) (lf 14026940553) (lf 14026940553)) (lf 101716168335525) (lf 125358554259588) (lf 140203706269886)) (node (node (lf 84023517546408279781031942) (lf 2080847) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 4362477615) (lf 990910679573217428) (lf 3391789)) (node (lf 8117414157133615939724) (lf 105015777091751) (lf 1826911) (lf 3342691))) (node (node (node (lf 92919001325701) (lf 10469531676) (lf 92919001325701) (lf 92919001325701)) (lf 55528357404677) (lf 140200686117051) (lf 893009)) (node (node (lf 12013756563) (lf 125356540198966) (lf 12013756563) (lf 12013756563)) (lf 96218878664867) (lf 119311039013063) (lf 3547567)) (node (node (lf 48929945329673) (lf 16913268860) (lf 48929945329673) (lf 48929945329673)) (lf 106114751733905) (lf 999917328870719638) (lf 3391803)) (node (lf 14966595743) (lf 101717107875993) (lf 1013431976446263456) (lf 3187075))) (node (node (node (lf 9887797121271134789636) (lf 11274838056) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 99517413499013) (lf 35738356162593) (lf 1728691)) (node (node (lf 46732801187861) (lf 12885549120) (lf 46732801187861) (lf 46732801187861)) (lf 130304812884139) (lf 6241755149) (lf 3358995)) (node (lf 7969822190145161560200) (lf 12148170899) (lf 136904298930389) (lf 3227973)) (node (lf 10625612834976808796176) (lf 1531963) (lf 1062975421309026468) (lf 11543830572))))) (node (node (node (node (node (lf 1204357) (lf 12886007872) (lf 1204357) (lf 1204357)) (lf 123708011454623) (lf 105016045559963) (lf 131407143526599)) (node (node (lf 94568470126724) (lf 15033761832) (lf 94568470126724) (lf 94568470126724)) (lf 1368103) (lf 1441222253865320480) (lf 1684411688424226870)) (node (node (lf 99516339626131) (lf 126456722931776) (lf 99516339626131) (lf 99516339626131)) (lf 8707709976289488486564) (lf 909391) (lf 3408153)) (node (lf 1270046982769180699) (lf 12550824083) (lf 136904298930377) (lf 3195211))) (node (node (node (lf 11074084997) (lf 16912539772) (lf 11074084997) (lf 11074084997)) (lf 2885984291) (lf 106115557138605) (lf 6778593321)) (node (node (lf 5435957261) (lf 125355869110316) (lf 5435957261) (lf 5435957261)) (lf 6715398561535624495238) (lf 46734412161093) (lf 1711438235534458972)) (node (node (lf 7822230220957683957892) (lf 125357748158536) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16040468655) (lf 51133264076869) (lf 3391779)) (node (lf 18143888187405) (lf 846777897163456660) (lf 1567320846287601692) (lf 3490135))) (node (node (node (lf 1630343) (lf 125354526933016) (lf 1630343) (lf 1630343)) (lf 29139809902627) (lf 35738356244527) (lf 68726792233005)) (node (node (lf 1204243) (lf 16644472884) (lf 1204243) (lf 1204243)) (lf 792726454291169416) (lf 117661167575174) (lf 3227907)) (node (node (lf 100615985488019) (lf 138552693194836) (lf 100615985488019) (lf 100615985488019)) (lf 4362477613) (lf 48934106587159) (lf 3391797)) (node (lf 2214846487) (lf 855785096552530070) (lf 140202833862871) (lf 3285391))) (node (node (node (lf 110512261177481) (lf 15033663516) (lf 110512261177481) (lf 110512261177481)) (lf 99517145063587) (lf 140200686117023) (lf 974931)) (node (node (lf 46730922074131) (lf 105565599039546) (lf 46730922074131) (lf 46730922074131)) (lf 102266259734699) (lf 972888033719779464) (lf 3195149)) (node (node (lf 10330573015638421454856) (lf 17047519332) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 1466419) (lf 48933972287513) (lf 3309887)) (node (lf 14966841503) (lf 136902151184565) (lf 15504023779) (lf 3441021)))) (node (node (node (node (lf 1335443) (lf 14227767303) (lf 1335443) (lf 1335443)) (lf 106113677893777) (lf 855787295844155546) (lf 130857387704518)) (node (node (lf 9961593105864873607174) (lf 138549740404776) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 56628540137507) (lf 106115691421873) (lf 16711876792)) (node (node (lf 99516339658901) (lf 13422362691) (lf 99516339658901) (lf 99516339658901)) (lf 8707709976289488437388) (lf 123709085524113) (lf 3195163)) (node (lf 10671595675) (lf 169328347856916) (lf 1827037) (lf 3342667))) (node (node (node (lf 11074183301) (lf 92369177608216) (lf 11074183301) (lf 11074183301)) (lf 87650737709102135901454371) (lf 139101174472877) (lf 7181459499)) (node (node (lf 5436088337) (lf 17047060524) (lf 5436088337) (lf 5436088337)) (lf 1384489) (lf 97926681079912863791333380) (lf 16980345020)) (node (node (lf 30238247673875) (lf 17047289928) (lf 30238247673875) (lf 30238247673875)) (lf 12819226791) (lf 12544182333624451366932) (lf 3424553)) (node (lf 10478164982626875768844) (lf 65424633159703) (lf 16980353237) (lf 3162463))) (node (node (node (lf 40134925950981) (lf 17046896664) (lf 40134925950981) (lf 40134925950981)) (lf 29140078370853) (lf 34638576148527) (lf 16913375404)) (node (node (lf 10134659219) (lf 105565330604086) (lf 10134659219) (lf 10134659219)) (lf 1400875) (lf 4899528773) (lf 3326211)) (node (node (lf 7895918115861830975622) (lf 126458199326806) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 4362477585) (lf 103367511405016791359471638) (lf 3522869)) (node (lf 6375596059) (lf 106115288719541) (lf 17114587295) (lf 3482023))) (node (node (node (lf 1155085) (lf 138548935098396) (lf 1155085) (lf 1155085)) (lf 125906229436579) (lf 140200551866543) (lf 1007667)) (node (node (lf 29139004497941) (lf 117660227125306) (lf 29139004497941) (lf 29139004497941)) (lf 11068262641749675245580) (lf 1486246156383649858) (lf 3211535)) (node (node (lf 88520954929289) (lf 16913465468) (lf 88520954929289) (lf 88520954929289)) (lf 3557187603) (lf 123709622509769) (lf 3408193)) (node (lf 35736342749213) (lf 106115288604825) (lf 6778806341) (lf 3383707)))) (node (node (node (node (lf 1409359877) (lf 1835015) (lf 1409359877) (lf 1409359877)) (lf 123705863905425) (lf 106115557187757) (lf 843877)) (node (node (lf 1302663) (lf 102266124582956) (lf 1302663) (lf 1302663)) (lf 127004935774371) (lf 869299194305052832) (lf 8389615675)) (node (node (lf 117110136316053) (lf 15301640259) (lf 117110136316053) (lf 117110136316053)) (lf 4228259887) (lf 5704933395) (lf 3391773)) (node (lf 12550660251) (lf 103916265447603) (lf 1826971) (lf 3375445))) (node (node (node (lf 1105927) (lf 102264782405656) (lf 1105927) (lf 1105927)) (lf 15235063971) (lf 139100905971869) (lf 68726792478821)) (node (node (lf 14026940557) (lf 12080144436) (lf 14026940557) (lf 14026940557)) (lf 2751782921) (lf 125908377182341) (lf 17114710206)) (node (node (lf 47832447000599) (lf 15301640271) (lf 47832447000599) (lf 47832447000599)) (lf 35737416622125) (lf 121510599237781) (lf 3309867)) (node (lf 6936696433977169445004) (lf 11437512780695877238806) (lf 123709890928797) (lf 3318163))) (node (node (node (lf 40134926082057) (lf 100066027552796) (lf 40134926082057) (lf 40134926082057)) (lf 55528894308389) (lf 106115691405495) (lf 16040902830)) (node (node (lf 10403111059) (lf 116560447045686) (lf 10403111059) (lf 10403111059)) (lf 58827831894059) (lf 5436416069) (lf 3482023)) (node (node (lf 18143619768341) (lf 15302656100) (lf 18143619768341) (lf 18143619768341)) (lf 106114751766697) (lf 999917878962176150) (lf 3506487)) (node (lf 10805829787) (lf 106115288719529) (lf 8302034753247350751392) (lf 3228023))) (node (node (node (lf 42334217805837) (lf 100066832859176) (lf 42334217805837) (lf 42334217805837)) (lf 99517145063557) (lf 7084410014100092207262) (lf 13651140118577370775602)) (node (node (lf 46732801155093) (lf 138550948364346) (lf 46732801155093) (lf 46732801155093)) (lf 97318390292645) (lf 7315497029) (lf 3326223)) (node (lf 7969822190145161576596) (lf 12282405043) (lf 119311441666201) (lf 3522881)) (node (lf 35736342732817) (lf 7084382990303170461848) (lf 129757741859012) (lf 11274616839)))) (node (node (node (node (lf 4630618117) (lf 15436144742) (lf 4630618117) (lf 4630618117)) (lf 8264866511433774596240) (lf 139100906021045) (lf 843817)) (node (node (lf 1187857) (lf 11543371820) (lf 1187857) (lf 1187857)) (lf 100617059360931) (lf 581699) (lf 14020102025499227553884)) (node (node (lf 117110136283269) (lf 13422420040) (lf 117110136283269) (lf 117110136283269)) (lf 7449600047) (lf 1761491) (lf 3244321)) (node (lf 18143888236557) (lf 846777897163571364) (lf 68725718556749) (lf 3490133))) (node (node (node (lf 581639) (lf 10201194520) (lf 581639) (lf 581639)) (lf 12013887651) (lf 9298023808194401632412) (lf 8389501005)) (node (node (lf 11879587985) (lf 117659824472116) (lf 11879587985) (lf 11879587985)) (lf 92919941079177) (lf 1630279) (lf 8658067521)) (node (node (lf 100615582834835) (lf 117661971955796) (lf 100615582834835) (lf 100615582834835)) (lf 35737416605737) (lf 972894631594852500) (lf 3440941)) (node (lf 8117414155484147122316) (lf 105015777091735) (lf 192420910841886) (lf 3424613))) (node (node (node (lf 110511187370117) (lf 109961632350236) (lf 110511187370117) (lf 110511187370117)) (lf 55528894275589) (lf 106115691372719) (lf 1056817)) (node (node (lf 7748434236364146507923) (lf 126456051843126) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 102816082665643) (lf 119310502125705) (lf 3383707)) (node (node (lf 48930482233353) (lf 2080992) (lf 48930482233353) (lf 48930482233353)) (lf 864788446912544936) (lf 1777753) (lf 3440955)) (node (lf 10671579287) (lf 136901614297257) (lf 1013430876934635680) (lf 3219847))) (node (node (node (lf 95117487743109) (lf 109962437656616) (lf 95117487743109) (lf 95117487743109)) (lf 125906229502117) (lf 70922862583857) (lf 15168323762)) (node (node (lf 46732801122309) (lf 116561118134336) (lf 46732801122309) (lf 46732801122309)) (lf 130304812916909) (lf 7315496973) (lf 3424531)) (node (lf 1269787) (lf 12550856883) (lf 123709622493337) (lf 3342661)) (node (lf 106113677910173) (lf 34638576050203) (lf 129757741613220) (lf 12080021511))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14ea4bac3470909 0x9dc00849778962 0x80404e497984ce 0x1f943a3497b8422) (w 0x25fe3a883b492fb 0x1d224c0c6970d41 0x16d435549838daa 0x1b1c3ec8788930b)) (q (w 0x11da4c3c00309de 0x1e624c4c093012a 0x11b421d498b8fca 0x1b743bb498d88c6) (w 0x263e1b4838e8eef 0x1d2c3e0c7cf0f81 0x1b1e36486c69323 0x1f7c37746c98006))) (q (q (w 0x264e001808f0d8a 0x1d44cac1830302 0x1dc24cbc1af035a 0x1fbc3a849998fb6) (w 0x1a2a4cec76d1337 0x148c33f499f87d6 0x268e1ea868a9343 0xf844d2c5850d19)) (q (w 0x1f8e3f287e2934f 0x26ae24389a98ede 0x15c429685151245 0xdac1c749ad8abe) (w 0x26c636d879e935f 0xe3c4d9c9830fcd 0x26de1b589b58d4a 0x2724dcc2570719)))) (q (q (q (w 0xe324ddc2070436 0x93c1c649bd84b6 0x80c10a809c937f 0x23c36886f69383) (w 0x1bde040830e8da3 0x1b824e1c11d0749 0x23c02c86ed0fba 0x1f463e886768dc3)) (q (w 0x1a8a4e2c2170139 0x12e42fd49c78b46 0x14f24e5c5e91393 0x1d324e6c1050a3a) (w 0x1fbc3f049cf9362 0x274e3f2870693a3 0x27560b287478e8e 0x1d3a4ebc5190aa9))) (q (q (w 0x146c33f474f8dba 0x1d563ed875493b3 0x276e085811f0021 0x277613782830021) (w 0x277e0ef80d70299 0x19fa4f0c5e70c21 0xddc1e349e38a3a 0x279e0bf840493cb)) (q (w 0xf1a3acc6dd0eb1 0x42c00849e9827e 0xdf408583a093d7 0x27be3b7848a93db) (w 0x122a4f8c3ed1349 0x16d429e49f39352 0x27de2dd86ae93eb 0x14f24fcc5af0d5d))))) (q (q (q (q (w 0x26741da49fb8b6e 0x19e429a85fa93fb 0xf240f1814e93ff 0x193c2fe4a01878a) (w 0x1bbc3ef87869407 0x1c12502c08f09de 0x58c3a8c7510fde 0x28262b6868c940f)) (q (w 0x17ea505c5e90cfd 0xfac3494a0d8bd2 0x28461ea868c941f 0x1abc480842b117d) (w 0x28562e386b49427 0x256a50bc5c30d69 0x15dc4a84a198432 0xfa44464a1b8b1a))) (q (q (w 0x10ac3574a1d87da 0x1efe3ed87be943f 0x2422510c8110139 0x2512511c3f507de) (w 0x256a512c58d0b06 0xfa44634a278b12 0x16343494a2987ea 0x28b613888a69457)) (q (w 0x1dba399c7df0e65 0x120c1c58a2f92fa 0x28ce32486ac9463 0xe8251ac7db0e7d) (w 0x28e61be8a378206 0x1cf251aca350e91 0x1f7c387473d8fca 0x28ee26286128e1f)))) (q (q (q (w 0x155a51ec5a30d49 0x168c3534a3f8b8e 0x290e28a852e9483 0x14f225ec4bd09cd) (w 0xdec1cf4a458a36 0x292622e840c948f 0x1042525c267073d 0xd5404e4a4d859e)) (q (w 0xbd439e87ca949f 0x1d063e7874094a3 0x1b7438d4a538fd2 0x295614c82ca8e37) (w 0x295e14a83810791 0xc9452cc1db0139 0x296e3dd87ea864b 0x297614c845f0795))) (q (q (w 0xc1222dc45b0139 0x1d341ca4085810a 0x297e297879f0db6 0xe42530c4630d6d) (w 0x12c42fd4a6386d2 0x299e2c0869294cb 0x294e17a8a530d41 0x27e2534c5870d25)) (q (w 0x19b43514a6b885e 0x1a5c3514a6d8a62 0x29c62d186bf14df 0x1562539c51d0a7d) (w 0x11142414a75898a 0x29e621189f894ef 0x1ae253dc6bf12dd 0x161c4224a7d83ba)))))) (q (q (q (q (q (w 0x2a0621a839e94ff 0xe52541c475078d 0x2a1e2458a85945e 0x2a0238bc7e50e2d) (w 0x19242fc4a8984d6 0x9ac1d24a8b84fe 0x2a3e2f385f6951b 0x122a548c42f0d5d)) (q (w 0x9a41644a93945e 0x2a5e195809c952b 0x2a661c383850021 0xc1a54dc5c30bb1) (w 0x16043444a9d85c2 0x2a864e7852e953f 0xf1a551c2990139 0x8c41664aa588ae))) (q (q (w 0x119c04e4aa78596 0x2aae24a8aa988ca 0x1aba556c20d1205 0x10dc3574aaf8862) (w 0x1aba559c5b91563 0xfd45154ab58b72 0x2ae623683c6956f 0x2a5a55dc4250d5d)) (q (w 0x2a5e206841103b6 0x104222dc45908b5 0x171c2ec4abd85c2 0x2b0613282c2957f) (w 0x1ae2561c18d0139 0x11c404e4ac58b8e 0xdac1c94ac788de 0x76c35c895e9593)))) (q (q (q (w 0x2ab2565c20503ba 0x11a42054aad8416 0x2b3e20d840c959b 0x2b461b884450809) (w 0x17e23c3c78709dd 0x12c42fb4ad38bd2 0x103416f8ac295ab 0xfcc3464ac38816)) (q (w 0x2b3616f8acc95af 0x11ae0c6846b0819 0x272566cacd013a 0x19bc3514ad98ba2) (w 0x2b76170840a95b7 0x1b6c3f3879f14d9 0x1b563a4874d0daa 0x1f9c36dc7db0f35))) (q (q (w 0xcc419382ca8f37 0x231c12b896294db 0xe3c33a852e95bf 0x1532570c0f70ace) (w 0x19e43094ae38a2a 0x66a572c4c514ea 0x1f6c3f34ae783c2 0x2bae4d986a095d3)) (q (w 0xe32576c36b0726 0x51453a4aef86d6 0x1b0c3c284ee95e3 0x2fc193809c8d87) (w 0x1e1623186b8864f 0x14ea579c1150a7d 0x27443ad4af58a36 0x2bde0a1809c93a3))))) (q (q (q (q (w 0x170457cc51f0aa9 0x9ec25b85fa95f7 0x2bfe2f38a6495fb 0x1502580ca1f10b5) (w 0x272581c5af0a36 0xb220eec1dd017e 0x1f1c3b24b0584f6 0x23c22a8b078de6)) (q (w 0x10541bc839e9613 0xfbc24c4b0b87ca 0x1e8a586c21506ba 0x3dc1ca47a38fde) (w 0x2c4633586a0961f 0x2c4e01d803d076d 0x2c5635089a90909 0x1afc58bc697088a))) (q (q (w 0x2c6e1a386411633 0x2c76341828d0765 0xf2258fc5e71475 0x8144e24b21828a) (w 0x17ec01484b8840b 0x271657e827b0592 0x1a22591c36b137d 0x26643844b258af2)) (q (w 0x2c9e25a85fa9333 0x1c2a594c5ab0d55 0x8e41754b2b8f76 0x1b2c3c54b2d8652) (w 0xa541e246cb89de 0x5be0b782c28f17 0x1a32597c0f70a5d 0x2cce1f08b318b16)))) (q (q (q (w 0x2cd62b3805702d1 0xf1a59bc5790d19 0xd1c2454b39828a 0x2cf62548a429677) (w 0x1e6259fc1450ab1 0x7d4243479993a6 0x1e263c484ee93a7 0xe925a0c1490791)) (q (w 0x1f6c3974b4384fe 0x2d161f3868a8e5f 0xb9a5a3c29d0789 0x1b5c39843218642) (w 0x1dc43aa8b1c8daf 0x1a1409b897e8e63 0x4741d046df8dbe 0x2d261fa89a492ff))) (q (q (w 0x23a5a5c74702d1 0x1b7438646ef8dde 0x1c263ed87088dbb 0x1c2a386c63b0d41) (w 0x109c1cf470b94b6 0xd6c1a9809c94b7 0x4dc34283b4969b 0x280614a8a00969f)) (q (w 0x14b25a8c5710d19 0x2d4e352879b8f36 0x298a5aac6750a59 0x4bc4c94a6384ae) (w 0xda41c64b578266 0x2d6e336852c96b3 0x2d3a5aec4c515f5 0x11141b88483133a))))))) (q (q (q (q (q (q (w 0x2d8603484e696bf 0x2d8e1d1867d0a7d 0x29625b2c52101bd 0x29661e483c7065e) (w 0xe3a5b3c5af0b35 0x122a5b4c1690e8e 0x27925b5c1671332 0xa1c1e649e587aa)) (q (w 0xde420d83a496db 0x1e3e3c784ee96df 0xe9a5b8c0ef16d1 0x273c2964b7387c6) (w 0xe9a5bbc38f16eb 0xf5c52e4b7987d6 0x2dee2f5867e94bb 0x592371c7d90dc5))) (q (q (w 0x1f643be4b7d826e 0x1f7436080028efb 0x2e0603382ca96ff 0x9025c1c1910375) (w 0xb841824b8585c2 0x2ba43514b8784ca 0x2dda3a4c38f0e92 0x2c12574c6690cce)) (q (w 0x163c35c4b0580c2 0x2e2632a86108b1f 0x14542a74b8b8536 0x1a8c336852a971b) (w 0x2e4603180c4971f 0x11d623984750139 0x26fa527c35d149d 0x93c4444b9386d2)))) (q (q (q (w 0x117c04e4b9584b6 0x144c298445f88c2 0x2e660178126972f 0x2a8a5cdc13f02e5) (w 0x2e761e383c50286 0x17fa5cfc5150a59 0x5042ab4ba18c66 0x1eec3a6838e9747)) (q (w 0xfbc24d479f8f3e 0x105c22e8496974b 0x2ea604081b6974f 0x2a625d5c5930819) (w 0x164c5d581b70106 0x2eb61b48b1c9757 0x23a379c7c70de5 0xcec1a68453160e))) (q (q (w 0xd5c1fd84948677 0x114e262855a869b 0x1c723e3c0fd0e91 0x1c7604786ed0fba) (w 0x2b32583c23b0cfd 0x5f2566c42106fe 0x20ac22f4baf80d2 0x5142ad4bb188c6)) (q (w 0x2ed63cd86a29767 0xf3235ec5c70d79 0xe3a5dbc043008a 0x52c1e34b5596aa) (w 0xc36387109773 0x148c06f46c7830a 0x1b3c3b587bc8e23 0x1f422f2c0030bca))))) (q (q (q (q (w 0x64420647bd8fde 0x2eee0ca840e8fa3 0x98436087dd0e51 0x5241e346c18006) (w 0x2efe0ca840c977b 0xc925e0c5e90481 0x1fbc3ad4325817e 0x2f0e20287450eb7)) (q (w 0xc125e2c05b0585 0x1b140014bc785d6 0xdb412a86c88d8b 0x168c3e34bc986de) (w 0x1bce379808e8f8f 0x15325b0c4c516c1 0x183a5e5c515026e 0x143c04e4bcd898a))) (q (q (w 0x277e02189de979f 0xab25e8c32d05c9 0x11415342ad808a 0xaa602282a8854f) (w 0x542155c0450555 0x10c0a641518086 0x54e0218152829b 0x1b20a7c043029d)) (q (w 0x104035406d8082 0x2a261bd8a8880d7 0x143209ec03b0279 0xfc26145018a02) (w 0x16601c80588987 0x194a286c5050b7d 0x127425745078a0e 0xa4e01e8292895f)))) (q (q (q (w 0x2d9a2dfc57515c9 0x158c5e546538a36 0x1b8601c86e095cb 0x2d5a4d6c5871359) (w 0xf745ce4b578076 0xcee1a5833a96cf 0xa367c6cf0005 0x1b4c01140038d9a)) (q (w 0x8e36c80228d9b 0x23a369c6f1011d 0x1bd404746d98dda 0x1bb637d80b0811f) (w 0x332058c6f90161 0x1bfc06646f18e02 0x33637e80cc8deb 0x8ba37cc727045d))) (q (q (w 0x1e34277422f8e4a 0x18c63e1863089df 0x19da37dc7d50ced 0x1f5c34346778fa6) (w 0x3363f780cc8d0f 0x18c2117c7ef045d 0x1f3c3e646318fde 0x2c63e780b08dfb)) (q (w 0x8a37fc7bb0f4d 0x1eec37640238f76 0x1bc63dd86f08ddb 0x1b32380c7e50eb9) (w 0x1f9437c46cd8fca 0x1bd63ed86f48df3 0x1eba392c7790e85 0x1f7436c47278fba)))))) (q (q (q (q (q (w 0x1b9e3ef86e68db3 0x1e1a362c7df0d89 0x1f643c147438fbe 0x1c0e3ec87028ebb) (w 0x1a1a395c7d90e55 0x1edc3da46878fb2 0xe3db80028ef3 0x13ba047c7b7011d)) (q (w 0x1dac37544ef8f6e 0x1c563b587148dd7 0x1ce2391c76b0e45 0x1dac3b447398ed6) (w 0x1b3e3b586ce8ed3 0x130e281849f0985 0x423b5c0470021 0x1ff40084783901a))) (q (q (w 0x1e363fc80108f0f 0x423d3c82b0021 0x207c00847af903a 0x1ede40a80108f6b) (w 0x423ddc8110021 0x208c00847c39006 0x1f3e3f980108f9b 0x423e9c8270021)) (q (w 0x1a1457247d59032 0x1f6634b8aec8faf 0x9823edc4211755 0x1b2439487890c86) (w 0x664008426196fe 0x1ca61b483b28333 0x15023eec3690769 0x1a543c447df8cfa)))) (q (q (q (w 0x1f9635386a10b4a 0x116c04e818d081d 0x1fce31d88888fdf 0x105c1a9835b0fdd) (w 0xdfc236840a8fdf 0xdb41b786c88ffb 0xdfc2368412901b 0x2b964be87529023)) (q (w 0x2bb61b487dd071e 0x2dfe28d85c30b35 0x28125cec6d10f71 0x264a5d5c33d0c6a) (w 0x2f2e48a8935102e 0x2f4e21080810609 0x2f560ef80d702a5 0xb441d986630805))) (q (q (w 0x25025ebc3710516 0xcfc5af893f0ae2 0x199437c4bd983ea 0xa2412282d30766) (w 0x23a45eb837116ae 0x144487891f113a 0x58c0b4804b00ae 0x1dc44cd875b0e12)) (q (w 0x1996243876d0ede 0x122c37cc99902d1 0x225c474833f00ae 0x7d4332c665088a) (w 0x16843c74bdb81e2 0x100c33686990a5a 0xdc43678b5705a2 0x27222d0c12f01e2))))) (q (q (q (q (w 0x171c4b84bdd8bce 0x25444ad85d917bf 0x22aa5f0c5630d12 0xf9c4864be38d12) (w 0x2f9e50f88b897cb 0x22ca5f4c3e70d19 0x2fae47388f7143e 0x231a5f6c4ab0a65)) (q (w 0x1a24484896f143e 0x2fc61448b5697df 0x219a5f9ca1f119d 0x266c5a788650ae2) (w 0xdc422284850eda 0xcfc2af8bdb10b2 0x58c09b894a97eb 0x7d424587710e12))) (q (q (w 0x15d4433833f01e2 0x2fd62af8bf50b0e 0x2d7c4a8856f12b5 0x23d443681f517b6) (w 0x2fde2af833f17ea 0x2fe64818a1f1181 0x2fe25f3c05717cd 0x1ae2509ca130ae2)) (q (w 0x1f5c5fdc4430b7a 0x266c3d18bfd969e 0x594486870517ff 0x4dc1b888fb00ae) (w 0x1f5c5fd88ca9803 0x266c3d1842b169e 0xdc40b287050d5e 0x284c6008be7026e)))) (q (q (q (w 0xd82509c0f10abe 0x25ac2ed86550186 0xa342de86bb0932 0x2d3c1db87d70886) (w 0x25cc382899b0f46 0x254c342813702ca 0x15c1f3895d0ae2 0x284c496890b1192)) (q (w 0x25ae1b880f10abe 0x2fe2509cb0110a9 0x2fac509896b0b0e 0x25ac2c3895c9427) (w 0x25ae5098beb10de 0x1bb2509c28b17e1 0x15602a80710a16 0x12ac02782510d99))) (q (q (w 0x152027c0fb00ea 0x13c36486d303ee 0xecc09d81390512 0x15c44218685076a) (w 0x1fc441d883d108a 0x2f5c3ba876f107e 0x12143b6899b0eb6 0x29fc2228371067e)) (q (w 0x234c2c388da809f 0x1dc4384816900ae 0x157c19f81f50916 0x161c452405581e2) (w 0x142e429855f17b6 0x2d3c4428571110d 0x11144e9876d1336 0x1aba366c82f06e2)))))))) (q (q (q (q (q (q (q (w 0x1dd645986ed886a 0x22fa53fc6ed1065 0x1212580c8b90aea 0xfdc3464bdb867e) (w 0x2fc633c855497cf 0x1a245fa8bd910c5 0x2284285868897b3 0x13c344450b97b2)) (q (w 0x142c4188841105a 0x20dc5fb8688809f 0x13e027889711da 0x10dc285c3f70d15) (w 0x13c23d83a90d5e 0x1abc21a8be6809f 0x2f66027847b0752 0x1c245a78b351601))) (q (q (w 0x274c3b687711336 0x22f442a80f103ea 0x13c5ec86af086a 0xb62580c44506e2) (w 0x29fa001c0030e6e 0x13c3ba804f1602 0xdf408383a08eeb 0x1aba580c7d514ff)) (q (w 0x13c3ba8bd98872 0xdec135839e809f 0x171c3eb89528eeb 0x25cc4ae85d90b7a) (w 0x2f9e42687570dfe 0x25742ec85c712e5 0x21345f38b4f12a6 0x14425f3c44506e2)))) (q (q (q (w 0x3842ed81c10102 0x1f5c02b81650b7a 0x161c4a9892d026e 0x2cac37f895d0ae2) (w 0x10cc42689470eae 0x15c44ae4bf58abe 0x2d3c5fdc95317f3 0xdc44268be717ea)) (q (w 0x1a225f3c947088a 0x254c4968bf58aea 0x266c3848b4f166a 0x3c44e9876d0ee2) (w 0x251c5f3886f03ea 0x2f9e2228371109a 0x2d3c4a98bf90d11 0xdc45ed876d1336))) (q (q (w 0x2f9c456884d088a 0x13e02788f71192 0x1dbc456c34b0909 0x3f41c78be792fa) (w 0xda44208bd9105a 0x11145f34bf9888a 0x300e07b838e9803 0x300c43180ef071d)) (q (w 0xda45fc8bd91802 0x1dbc4be89be97b3 0x22825fcc83117b6 0x2fe46008c03137e) (w 0x2f661b4844517b2 0x121c245844d0675 0x21644be81f50ede 0xda435784391806))))) (q (q (q (q (w 0x23ba402c8eb100a 0x1ae456285bd0fae 0x1214478844311f2 0x1d144be87a30ede) (w 0x201444b8c03067e 0xda45ec88ed106e 0x2f665f389ae900b 0x213447b80f7088a)) (q (w 0x13e0278805128e 0x201608c81070f99 0x19245f3c62512c5 0x25bc46384350d62) (w 0x2f7c2ad46b1809e 0x58c262812b12b6 0x7d40788be10cca 0x25a45588bf710da))) (q (q (w 0x1c245a78b1d12a2 0x2f6c3b687711336 0x25bc46386b11156 0x11141b8884b128a) (w 0x2f62332c04f11ea 0x23d4222866501ee 0x13e02789451096 0x161c332c6291079)) (q (w 0x22d2358c8450d12 0x2fba376c6ed1522 0x1abc21b8bd992d6 0x2f6e37688ff116a) (w 0x22f4357843117b1 0x1bb63768bdb143e 0x2f661c483a90a15 0xe2c55780ef10c5)))) (q (q (q (w 0x15c455f4aaf92fa 0x22bc45188a517b7 0x2f6c4324bdf969e 0x1a225f0c86710e2) (w 0x60c59a8bcb135a 0x6960cf81a50302 0x15c448989330b41 0x4cc5e586890abe)) (q (w 0x198c5768b13025e 0x1c403a81a5080a 0xbd417882d317c2 0x2cac07b86330686) (w 0x1d2c3a0874d1362 0x1d6c5eb824f169e 0xdc460187451336 0xd0403882f4834b))) (q (q (w 0x266c0d28bde8683 0x10bc1b88c030e8a 0x69635586af0862 0x1f7433189950809) (w 0x1c403a82d316ae 0x1d143ad82f505e2 0x3bc1c5874b0e82 0x2f5c1a185a186e2)) (q (w 0xe2c3a987450eb6 0x218c12780ef155e 0x203c48889311142 0x10bc2188633034a) (w 0xdc45ec86af0d56 0x24045628902834b 0x243435c85bd0fae 0x228c56288a4932b)))))) (q (q (q (q (q (w 0x1ae42de87d7135b 0x1f5c5f04aaf915e 0x2f6643886b90b7a 0x2f7e28b812f0199) (w 0x244c49988131325 0x58a5f0c6890ae2 0x145409b852d0352 0x2f2c5f08bef8ac6)) (q (w 0x2f64038807517be 0xbd417883ff05a6 0x114422183710686 0xffe3d18633089e) (w 0xedc0b282b505e9 0x1a142b1813717de 0x2abc12783fe856b 0x1d044ca842f0862))) (q (q (w 0x1d2c3d18b2b1362 0x3dc60187450e9a 0x1aac357844306e2 0x1dc16a878e87ff) (w 0x113c36882f505e2 0x1d041a0834308a2 0x218c077838b0e96 0x2a444508431049e)) (q (w 0x203c488893111fe 0x1abc355863307fe 0x13c35886ed034a 0xd6c55541a586e2) (w 0x18cc355438b8936 0x1d6c5eb85a107ff 0x93c59187451336 0x10ac21888c710da)))) (q (q (q (w 0x208448d83430d5e 0x2a44455884b1272 0x13dc3c745a19212 0x1b4419a82ef0c56) (w 0xad4597816303e6 0x158c28a813717de 0x26c43a08ac512a2 0x1d2c4ad899b1656)) (q (w 0x2c8c24c87450e9a 0xfec43680f7049e 0x1abc2158431118e 0x113c4b88a911156) (w 0x24e42d0844308a2 0x246c4a2884b1042 0xea41b881a51212 0x2f6c47841a5809e))) (q (q (w 0x2d3c47788f903e7 0x3dc1c887451336 0x2a4444b824f06d2 0x1f5c0f988ee856b) (w 0x110c47c86b90b7a 0xe443a287a3056a 0x225c1b480f7049e 0x23b441b8a9117d6)) (q (w 0x13c0d288e711ea 0xe7c11b867e834b 0x41c3e9837b0b32 0x25ac0e081bd0232) (w 0x1254554835b016a 0x25cc34688270936 0x7ce48588c907ce 0x7cc213842912d5))))) (q (q (q (q (w 0x242c46483e70d1a 0x1b4c3ae84c283e7 0xa3402b8051056b 0x153c0b28451089e) (w 0x1e8c5958b4f076e 0xdc43a2874d1336 0x300c177c1370d0a 0x2f6c4a985630a2a)) (q (w 0x7cc07b897312ba 0x213447b896f06e2 0x6944a388251276 0x15c4422404f809e) (w 0x176a0f9c68d034b 0x69434445a18a12 0x1bb63128846834b 0x19623e9c3db0d15))) (q (q (w 0x196630786130662 0x20961ea8377073d 0xaa2413c5e70bf1 0x36c33f490b865e) (w 0x25ae3d187049277 0x225442b80550d11 0x22c43578435086e 0x26560fa886680ab)) (q (w 0x53a548c5710d11 0xf240f18aaf819e 0x170c35c4b23878a 0x161c31488b897af) (w 0x268c4608bd98d12 0x23c202ac6b100aa 0x2fcc4584be18b0e 0x2fbe02a89a317d7)))) (q (q (q (w 0x2fac5f787d31169 0x2a1a02ac04f00aa 0x225e44b8beb849e 0x1aaa5f7ca93135d) (w 0x2fbc44b8bf38c92 0x2fde3148924912f 0x2fe65fa86890ae2 0x2cbc00f84f900f1)) (q (w 0x93c17a86e71803 0x247c44e86ef0a2a 0x3016314880b1246 0x30142b385631245) (w 0x301e2c38688980b 0x158c6004c099296 0x1bbc12782f50dce 0x161c40b8935114a))) (q (q (w 0x301460485150d12 0x18cc3248bf9180b 0x1dbc24284470d56 0x1d2c4be89b10e82) (w 0xd2c07b89af0e9a 0x161c31488e897f3 0x2fe4604c8f10d12 0x225c0f881f903ea)) (q (w 0x2a1a44bc34b01ee 0x2fe65f788f304ae 0x255a605c62510d1 0x1a242b88c0d8c4a) (w 0x18cc6058439180a 0x121422386af0d56 0x25f44d887410ede 0x3dc4d7874d0e96))))))) (q (q (q (q (q (q (w 0x188c4744c058696 0x23c447986890b0e 0x7c40fc81f5180a 0xd2c07b889717f2) (w 0xec01c8164912f 0x240c2b8890097f3 0x303e2c38902980b 0x1a243138c1191f6)) (q (w 0x2fcc357842f120a 0x23ec3e988d297e7 0x22643e988949827 0x303e6078688982b) (w 0x4b43784c139826 0x1b2436885170306 0xb4416a87890f1e 0x4b607b836b05a6))) (q (q (w 0xd0403b8075119a 0x234440088d510ae 0x18a460984310fa6 0x1d2c3a082f505e2) (w 0x18cc3578b0f0e9a 0x1aac60a8343049e 0x1ac6358889717e6 0x126c24a84611699)) (q (w 0x1b9244bc3db0de3 0xbc403c82d50d86 0x1d40964bf385ea 0xd0417a82f100ee) (w 0x2c3c3a587410e9a 0x1ac402a4077849e 0x161c4a04055809e 0x1a243148921025b)))) (q (q (q (w 0x1ac631289428683 0xd02609ca2f0719 0x1bc062405580aa 0x198415c850905ea) (w 0x11cc23a865106be 0x1244b886b90d6a 0x16544a8856302d2 0x208c2f3867f0a3e)) (q (w 0x1bf43b7873d1156 0x122c3b887090ee6 0x25a215cc9090696 0x1aac31982b90c3e) (w 0x2f9c48481f501e2 0x10ac21a843710da 0x251447083770d5e 0x18cc03b42b99096))) (q (q (w 0x1aac49c88211236 0x10c4455886d0686 0x212c4a286af085e 0xffc17a4341918e) (w 0x25442b185151802 0x1bbc1278ac50dce 0x110c22388ab12e2 0x1abc43684850872)) (q (w 0x26c43a0876f12b6 0x25f40f881f903ea 0x26bc5f7874d0e96 0x20841a089090696) (w 0x251446380f71272 0x15447a82b91096 0x15d4349404f809e 0xae61b58c0280ab))))) (q (q (q (q (w 0x301c1a0c6291259 0x13e027896f12ba 0x221a1ffc42f0de1 0x1bc634485098b0e) (w 0x1adc32884d70cc1 0x21cc1a384850886 0x224435586330c92 0x145429784a91112)) (q (w 0x1a2443f8571110a 0x1bc443f8567110e 0x1d2c37e874d1362 0x21ec4d7897d0ede) (w 0x220c41780f70fa6 0x1bc44d188748de3 0x9f41d346f190f2 0x22145ed8886982b))) (q (q (w 0x1d144cd87a317fa 0x21d407b8891071e 0xdc4417887b143e 0x21e444186f110ee) (w 0x142e23d850a982f 0x2d3c4428abf110d 0x1b344e9876d1336 0x1abc285843710a2)) (q (w 0xdc460b84451122 0x223c44686f110ee 0x13e0278879105e 0x1212285c71d03f9) (w 0x121a19cc339088e 0x14ba366c1f10892 0x169a378c4a1093a 0x14ba60bc6cb0f5a)))) (q (q (q (w 0x1d0c60cc52d09ea 0xddc1e783a09837 0xec01c8166983b 0x308660c8c16983f) (w 0x308e02881f902d1 0xe7a5b6c44316d9 0x1e22612c377079e 0x170c2ed4c27901a)) (q (w 0x30ae56289329853 0x17f2616c56f157d 0x118c1e34c2f894a 0x114622883b49863) (w 0xbc4179825100f1 0x30d60fc86d29867 0x284e1d98a130769 0x19fa61bc7a30a9d))) (q (q (w 0x206c5024c398a3e 0x281261dc937122e 0x1fee44f87fb1136 0x227e5fc86f11409) (w 0x1ef261ecb131001 0x127429545e58bca 0x18fc34f4c3f8942 0x4643ea469f8b3e)) (q (w 0x1012620c867020e 0x10cc45241cb8396 0x7e42454c4390ce 0x2812623c349188b) (w 0x2812624c817122a 0x2c72625c829123a 0x9fc52d4c4d86e2 0x313e02b84ae94b7)))))) (q (q (q (q (q (w 0x31463fa885d1409 0x11461b8813308a1 0x271a629c1c50809 0x41c3dd4c558d2e) (w 0x314c2434c578232 0x145c2974c538892 0x1bde1ad86f698b3 0x316e43581070f69)) (q (w 0x317649284c51295 0x1aea624c9351891 0x1b6c2954c5f8886 0x15bc5ae4c618fce) (w 0x191c31c878e98c7 0x148c1be867e98cb 0xf6c231849498cf 0x31ae1ad849a98d3))) (q (q (w 0x7b60c081ed0359 0x1f325cfc563173d 0xe8a636c37d06f6 0xe92637c3d506ee) (w 0x290a638c433020e 0x4643e14a438ac6 0x46462d4c7390ae 0x29fc3c34c5b90d6)) (q (w 0xa0c3c34c7590a6 0xe9c1be837b04fe 0x10b44334c778742 0x8c44e44c79914a) (w 0x183c32a82a70012 0x1d5a4e4c5e70c26 0x161c5084c7b8dfe 0xe2e213838a98fb)))) (q (q (q (w 0x31fe07881f51669 0x61438ac7150f1d 0x320620184050c56 0x592641c4050196) (w 0xa9a642c52f0f32 0x184c3078c878662 0xae44d98a6e9913 0x1a844d9838c9917)) (q (w 0x323e31d8257191b 0x1a9a648c3e70715 0x19e429f4c9393e6 0x1b1264ac4b10bf6) (w 0x264a64bc37306ea 0xf2264cc1350262 0x2bda64dc37707a6 0x2bde1e283c7054a))) (q (q (w 0x2a6a64ec3d908be 0x172c5e74a9b8b52 0x12ea5e7c5d90bbe 0x327e29d853d0062) (w 0x1bba650c1d90299 0x6bc0e6807b0dce 0x2a841c8407b835a 0x2a961bf8aa49543)) (q (w 0x328e4be898b15c1 0x106c1cf4ca58ede 0x532653c27106f2 0x8e41724ca983c6) (w 0x2d3c63d87d69957 0x1f461c387d098f7 0x2a8256ec38515b9 0x2cba550c0190036))))) (q (q (q (q (w 0x25f44c583910042 0x3cc55081690e0e 0x32ae1948caa995b 0x2a1c24580190df1) (w 0xcc435b46f981e6 0xfac6534331865e 0x32be4d486a0994f 0x3c42d1879b18a9)) (q (w 0x32c625b80108f37 0x184a659c67d0a79 0xdec6584cb58bce 0x32c61d18b6306fa) (w 0x2cc265bc5ab0d5d 0xf445004cb987da 0x2a444774cbb86f6 0x32fe28d8976997b))) (q (q (w 0x33062a6896b02c5 0x17ea661c57d0d19 0x16bc3554cc5805e 0x331e01884b88b5f) (w 0x14b43ccc79902c5 0x3dc5764cc983ea 0x1ad419986569997 0x170c667c6b9199b)) (q (w 0x334e2be868899a3 0x1bfc3a64cd591da 0x15244c587a499af 0x336e28a852d19b3) (w 0x33761db875102c9 0x126a66fc5b30d5d 0x1c0944ce186ba 0x11cc32b4125824a)))) (q (q (q (w 0x26e61b489b88253 0x1dfa671c58d0d11 0x12e2367c4af0d9e 0xc6c5844ce58066) (w 0x2bca674c13519cf 0x9d441344b38966 0x33b628a854899d7 0x54a675c64919d5)) (q (w 0x1e2677c17d019e 0x17da678c6d90dca 0x9c45404ce599ca 0x281e50387dc9503) (w 0x118c0ff8b4d0925 0xe92634c3db18d2 0x20c5e34cf38486 0xcc1644bc784e6))) (q (q (w 0xbc1644cf58052 0x26640b34cf7804a 0x2f241c74cf9890e 0x1a543504bc9872a) (w 0xcf45d58a0519f7 0x33ee31a8cfa99fb 0x17dc12184a514bd 0x23c252fc5e7104e)) (q (w 0x19b45ba4cff958a 0x3dc56d86a31806 0x1d3c36d8b5496eb 0x3dc5ba87ed0fce) (w 0x34061ef868a96eb 0x21e25f0cbe10d11 0x2f844748d010c52 0x2034072838e91d3))))))))) (q (q (q (q (q (q (q (q (w 0x2f8637786d30d8a 0x2032681c5b70bb1 0x34161ca838d01e6 0x3bc0fa8b4b0729) (w 0x341e2b686889697 0x1a82684c58b11e1 0x34243444d0b8d7e 0xac41c64d09906e)) (q (w 0xfd434542b18766 0x343e0f58c929a1b 0x121256bc58d15ad 0x1ddc3a787590562) (w 0x19bc35042b186d2 0x39c07a86c49a23 0x4dc2608b8c9a27 0x19d42a74d158d06))) (q (q (w 0x5340f186b89a2f 0x171c2aa855b0a42 0x36606c867e9a33 0x264a68dc2b302c9) (w 0x2d3a4c9c28b0512 0x1b743ac81670392 0x1ec42864167826e 0x1a2a68fc7431a3b)) (q (w 0xfc43484d2187e2 0x34962af86889a47 0x2eae1a7863f1755 0x349e604899f10f1) (w 0xda407b89d51805 0x21e24eac563026e 0x22ca43ccc091a42 0x334c47689d51a4e)))) (q (q (q (w 0x23c468488e9119a 0x1b82476c8f1197a 0x58c59781f909a2 0x1e8c59589b1171a) (w 0x112c22687450e9a 0x3dc6658c031542 0x145469388b306d2 0x23bc34281370ac6)) (q (w 0x23a446688eb1522 0x33544768c091a12 0x18e435048e991e2 0x15b429e46398d2a) (w 0x9245f048eb8a32 0x23a443c88e691db 0x2f32473c8f510f3 0x23a62f38b1f190e))) (q (q (w 0x23d610781ff0139 0xe3a550c24d0d91 0x20343628c0981d2 0x141a65ec24d04be) (w 0x7640bc4cd5863e 0x50c0bd4d0982fa 0xd3c2454d2787ba 0x1ada695c1f71a53)) (q (w 0xe32696c65508ca 0x34be12d86451a22 0x274698c1430795 0xfbc1ae835508be) (w 0x1a5431b86a09a67 0x34de21989c29a6b 0x166a68dcd1b076d 0x28da69cc52301a2))))) (q (q (q (q (w 0x291a51bc37d07ca 0xcbc1204a4784de 0xde45674d3b8656 0x137e26f84c6959f) (w 0x9ec134876b0c25 0xe0c5a04d3d8bce 0x3f407788409683 0xb1405d82c89a7f)) (q (w 0x350e1c0876a9a83 0x5ea6a2c5a3173d 0x27d2012c177004a 0xb5c36949f58ad2) (w 0x77c0a742d78f12 0x61434c840483bf 0x351e3798713140a 0x25046a4c5631295))) (q (q (w 0x10cc1d34d4b908a 0x353e3f18c549a9b 0x354602080450595 0x22824f5c9eb0a79) (w 0x228a6a9c8ff068e 0x20426aac901068e 0x16743574d5797a2 0x356e13b8b789ab3)) (q (w 0x35761bc841f0819 0x357e3d7810710d1 0x17ec07084a51485 0x358e2d18bb49ac3) (w 0x185c4ab4d6581e2 0x348e2c38d229acf 0x292a6adc1191ab5 0x356c3db8a4b86f6)))) (q (q (q (w 0x9ec1664d6994fe 0xb2c033845e9ad7 0x77a6a8cd51078a 0xa741e440d781ae) (w 0x46c33c854083bf 0xe043c54d6d95fa 0x35be13982cc8f17 0x28026b8c35900b6)) (q (w 0x9c1654a018702 0x11cc1e24d73858a 0x41c1d14d758532 0x1141e44d7786fa) (w 0x16c46b64d798086 0x1f8c5c74d6d896e 0x19f41d14b8f9316 0x166a4bcc51d12f2))) (q (q (w 0x96c1c94d7b8b5a 0x35fe22186b89afb 0x360602180450795 0x1ad26c1c6570d6d) (w 0x4a435a4d858cae 0x2d4a6c3c6b90253 0x362628a85a301e2 0x126c249846511e9)) (q (w 0x19de37f86769b17 0x1afc481454f8a9e 0x21a408c8d5e9b1b 0xf240f183c49b1f) (w 0x10840c881be9b23 0x28060078a009b27 0x16e1ae805b0599 0xdfc14c84690789)))))) (q (q (q (q (q (w 0x350403682c888d3 0x117c5dc809c9b2b 0x131e02384c688bf 0x117a5dcc5e70cb1) (w 0xa746a8445f8cf6 0x28ee14e8a3b0cf6 0x184c1ae835508bd 0x117e14e84c51476)) (q (w 0x22aa51dc2731789 0x46c3e64bc584b6 0x365e14e8cb49aa3 0xf146ccc3830f99) (w 0x2b43304d9b960a 0x14644a840ad815e 0x1ee428640af928a 0x54c0bd4d9d8da2))) (q (q (w 0x1a9a6cfc09300c6 0x11145764da19366 0x1ae05e806a9b47 0xab616683230559) (w 0x1bea664c5a31991 0x132237dcb4f0eb2 0x11c26544c9808e 0x137e02384de8997)) (q (w 0x2dfa62bc11d18ad 0x10b437b4b7f8b52 0x31c61be8c708def 0x2f7a51dc3591475) (w 0x158468a4bdf86ea 0x28060068a009a2b 0x2712578c57715e1 0x35e452c49c5960a)))) (q (q (q (w 0x2c164308c5094b3 0x32ea625c93d1895 0x10b46344c51801e 0x2f1e0048bc698d3) (w 0x117a4e5c0091395 0xec64c445f87ae 0x264e01e89929933 0xd9265dc34f19f9)) (q (w 0x27d21afc35f012a 0x39c5ef43658a32 0x2f7e0068c5093eb 0x32ea628c0f11991) (w 0x18c0b94cbb8d7e 0x6542cd4cc987de 0x36960ca81be99fb 0xe142f582651709))) (q (q (w 0x1d463a883b49b4f 0x7ea6d4c421177d 0x15cc2ec471d8e3a 0xf641e34dab8b8e) (w 0x95412386c89b5b 0x171c2908ba2848f 0x177405e8aa89747 0xc126d7c0410b8e)) (q (w 0x26cc3524db185be 0x96c564c6971592 0x9bc1d24db38c8a 0x36de19583049b6b) (w 0x30a26dcc4b70fbd 0x11642074c298b5a 0x36ee22e840a88b3 0x125455480c31851))))) (q (q (q (q (w 0x239440182131b16 0x3dc2964c2991b6 0x65454c8abc9b7b 0x3e44064abd8842) (w 0x1f8c56d838e81f3 0x192421d4dbf92fa 0x1a826e0c6af0d56 0x16342634dc38cc6)) (q (w 0x7d454345798af2 0x18a44934dc581de 0x185c4454dc78c4a 0x187c4b04dc99112) (w 0x2af24b0cdc90c4a 0x2d3a55ec00d0012 0x188c4444dc986d2 0xd2c4434dcb9b8e))) (q (q (w 0x258c31d896e9b9b 0x369e14b8da69b9f 0x212a6e8c5eb0481 0x1afc4864dd381ee) (w 0x375e3a381629bab 0xec26ecc62711a5 0x266c1dcc3b90cd2 0x377619182aa9bb7)) (q (w 0x58a6efca2f131d 0xfac5254de183a2 0x161c2b884c69bc7 0x379e32686ac9bcb) (w 0xbc26f4c3e7073d 0x2d7a6f5c33f049e 0xd145024ded83ea 0x37be095855c868b)))) (q (q (q (w 0xc3a5b9c27116e5 0xa341dc4df18056 0x37d613f8b6e9be7 0xe826fbc41f0741) (w 0xf226fcc37707a6 0xf4c1d14dfb827e 0x8e41534dfd86ee 0xa0c28e8010854f)) (q (w 0x91c3c44dff84de 0x37e60878df89c03 0x1a8207cc0f90729 0x264c1db4e038c82) (w 0xe11380029c0b 0x18fc703c5a50d4d 0x382e11283b69c13 0x1212706c63f0d4d))) (q (q (w 0x13042a44e0f9756 0x384e09b8cca9c23 0x1a3a6fcc4371bf1 0x12a4597468f87be) (w 0x385e1bf83c89c2b 0x251443685bb12dd 0x253432488a29c33 0x24ac58f89629c37)) (q (w 0x122a58fc96912a2 0x2fec4b74c139826 0x387625a801097f7 0x252c70fcbf51249) (w 0x2dc60fa8b709c43 0x25444b48c631255 0x248c313894c9c47 0x389e31389249c4b))))))) (q (q (q (q (q (q (w 0x16b4714c51f19f9 0x38b659581649c57 0xb2a717c56b12ed 0x36f2718c0bd0186) (w 0x2492719c6670ace 0x2a4c6014e358ace 0x27146ca4e37868e 0x14f271cc5e71a7a)) (q (w 0x27da29dc53b0062 0x179c33f4e3b884a 0x3bc4fd886c9c7b 0x34f416249fb81c2) (w 0x16ac2d98866858b 0x39062368bbe9c7f 0x390e471868512a5 0x391642b868510c9))) (q (q (w 0x391e43b862511b9 0x702724c5cd0d71 0x228a725c1b70b26 0x259a726c8950d0a) (w 0x14647174e4f8c4a 0x33ec44f4e518b6e 0x189c5dc89669ca7 0x1a246f28587125e)) (q (w 0x1a0454889549cab 0x22444af8e5512da 0x395e548895e9cab 0x3966472868512aa) (w 0x24ba72ace5507be 0x257c6038e5b8c52 0x397e1c387d49cbb 0x221a4fbc43913ed)))) (q (q (q (w 0x1a242be858117ee 0x398e2218bd69cc3 0x39964a5868511b5 0x2362733c56d0afa) (w 0x399c3444e698d02 0x1a144a74e6787be 0x1a0c7344e6b91be 0x327e28d8c9e9cd3)) (q (w 0x1a044a54e6d8b6a 0x1a044424e6f92b2 0x1a144a64e719116 0x1a144914e7391ba) (w 0x399c7304e7591a6 0x24a434089229cc3 0x23ec1ed8e749ccf 0xf6c34288769cef))) (q (q (w 0x236a73cc87b110a 0x39ca73dc90307b6 0x241a73ec90507b6 0x39aa483c9010d02) (w 0x241c1ed8e7f9cd2 0x39f63138e7c920f 0x171c56283bf0ab5 0x2dc63348b70877f)) (q (w 0x3a062e381291589 0x3852741ce2712ad 0xc645024e158ace 0x4b6730812c9d0b) (w 0x4b4743c6291241 0xef45eb412d9cc2 0x3a2e6f28e898c26 0x33a2096c12d0d11))))) (q (q (q (q (w 0x7d4518816300ee 0x12bc3bf86eb1802 0x1d0417882f5003e 0x2cbc3788bf90e96) (w 0x308c33389b11832 0x19a4601874d1656 0x1924452477f81ee 0x24d4710877f12ba)) (q (w 0x300631985ed0696 0x33a62af84cd0b0e 0x1924491877f1139 0x3004496891f0ae2) (w 0x17b42af834b0c52 0x17ec1218ce90c66 0x26c459784a50bee 0x157c3348c030e9a))) (q (q (w 0x30423bfc5e70cce 0xf6c1d4877f0c52 0x18cc35f8dc28eff 0x19a460189830fce) (w 0x161c3148e769803 0x1dfc60089030ae2 0x26c459784a50bee 0x19a40968c030e9a)) (q (w 0xf6c344855f0cce 0x3a2c443412d8bce 0x1a2472a812d0bce 0x15d42c38e6e825b) (w 0x15c43148e668eff 0x1a24096877f17ee 0x300654888868eff 0x4b6096877f1ce2)))) (q (q (q (w 0x198c33486bf191d 0x30342c38dc68eff 0x323e0968c118d12 0x26c470a850910fd) (w 0x220c4448c030e9a 0x39843338669191e 0x2502096c12d0d12 0x2a4474145099522)) (q (w 0x1a14284893e991f 0x4b4674ce6111ae 0xd0c49a80769c43 0x10647268e4511ce) (w 0x390c35786490862 0x4b41fb85750b0e 0x2ddc2ce81550712 0x3dc3788b2b17f2))) (q (q (w 0x2cbc25285f70c66 0x19a4601874d1362 0x1a243338e210abe 0x123435c46f18bce) (w 0x15442a28bfb0d5e 0x395437889c9098e 0xe2409683f71cc2 0x3dc5bb859d02aa)) (q (w 0x199c710855f0cd2 0x161c73246f18d12 0x197c15d45758aea 0x249402b8165075e) (w 0x15d44e48de511b6 0x18cc12186f11b86 0x2cbc25285f70bf6 0x2cac4d886d70fce)))))) (q (q (q (q (q (w 0x300c3a6874b1306 0x19a42f38e2101ee 0x157c7308e550cce 0x236a1d7c12d0d12) (w 0x241c54889590d06 0x4b41fb847b075e 0x39d21d7c1550712 0x1a242ba8c8f1cfa)) (q (w 0xe2409683f708f6 0x39e21d7c3af02aa 0xfdc23d83af1802 0x4b60aa8389025a) (w 0xebe09683df19d1 0x19fc2fbc0dd0b35 0x15d62ba86888de3 0x179c65a82bd0bf5))) (q (q (w 0x39a470a8e6b1ce6 0x241e33384c71cea 0x32d429085510de1 0x179c2fd82bd1a7a) (w 0x1a0c70a895912ae 0x241c54888db124a 0x2ddc597859d094a 0x3dc33386890abe)) (q (w 0xebc601874d1362 0x4b41ef85750cd2 0xebe21c8cde825b 0x15464a085b910c5) (w 0x3852096c12d0d15 0x11b45eb4575939e 0x241e23a8bd68de3 0x300633186bf0e19)))) (q (q (q (w 0x1562647c627114d 0x221a674c043008e 0x38864ab8de59c4e 0x256a721c12d12e1) (w 0x18cc6464e45825a 0x179c57f8ad50486 0x1d22726c6630cd2 0x38bc29f859d01c2)) (q (w 0x1a044a880af0ad6 0x19a42588e4d12d2 0x36622b5c5250cc6 0xdfc33f47498702) (w 0x26fc5e188e69b33 0x22ac221817f080e 0x19245eb85c30ca6 0x19a42da89850d5e))) (q (q (w 0x10944734bc38cc6 0x7c0d4886d17e6 0x110c12782f50906 0x19241a58bd71156) (w 0x308c5978c190c66 0x2ba42ce86af0d56 0x3dc48d89390cce 0x1d043a689b11656)) (q (w 0x300c4c187710e96 0x19a40968bc3128a 0x195c3008e22803f 0x171c56286b50666) (w 0x7c2b1856712a2 0x24244468bc3128a 0x2f9c7228e43025a 0x27ea00fc12d111a))))) (q (q (q (q (w 0x25144a880af0ad2 0x171c2b485548353 0x24aa5e1c951015e 0x15ae2b58bf38c52) (w 0x223409689450d7e 0x4b4484801f12de 0x90c02582ba9c47 0x18a42ff831d095e)) (q (w 0x1b0c31986ef0ef6 0x122c6e181c90e86 0x1afc1a588ad19f6 0x1b5c574859f0bda) (w 0x260c3f387710e96 0x129407b8b2b1846 0x300c3a689b1165e 0x24e471186670cd2))) (q (q (w 0x25bc44688211236 0x1dee0968909003e 0x22343bd877f12c5 0x4b4484801f12de) (w 0x1dfc2b589628ef7 0x223409689450d7e 0x4b4484801f12de 0x112c30f86868ad7)) (q (w 0x122c0e48a050f12 0x1a7c4568cfb188e 0x24e433186bf0696 0x1dc409688211236) (w 0x19a460189830fce 0x25bc3bd856b0ac6 0x4b44468909003e 0x33c0d98120803f)))) (q (q (q (w 0x155c29d86af0bb2 0x14642b485b506ca 0xdfc55c41b38b8e 0x15ae55e87cc86cb) (w 0x2f5a3bdc5a316ed 0x4b434288e108c6 0x2ae62628d188eff 0x2b1423289bb1535)) (q (w 0x2544057856919d2 0x1dfe09689450efe 0x26ee2e3851f0b35 0x38cc2af8ab91255) (w 0x5fc4dd859d16ee 0x1d343ad89b1080a 0x26bc4b489510e8a 0x238447386830d0a))) (q (q (w 0x2f5c221846308ba 0x55433386630cd2 0x390c096877f01ee 0x7e00f877f9c8a) (w 0x19fa4ddc3831a85 0x1d244f14ce98a42 0x179c57f8afd1a7a 0x10942064d43853a)) (q (w 0x76405982209c47 0x19fa110c1bb037e 0x38be2f38afd0e92 0x32d2726c5d10aad) (w 0xf3272ac29d1376 0x388a730c46d06fe 0x388e236837f032a 0x19fa4c8c9910be5)))))))) (q (q (q (q (q (q (q (w 0x39962f38afd1caa 0x19042fc82751155 0x35cc4dd4e678c66 0x39a633d829d0c26) (w 0x39ae4a8868112d1 0x39be00580050f69 0x15ec28785c30ba9 0x39c641184750b6a)) (q (w 0x19326a8c1091aa1 0x1241634e758872 0x2dc417f83011cef 0x32d473a886d131a) (w 0x39c449584c70aca 0x16d44c286af17ae 0x391400f829d0712 0x39125b8c12d12a2))) (q (q (w 0xb1a738ce4317ae 0x844192898d0602 0x143c50b86b30bb6 0x208c23a829d00ce) (w 0x258a50bc6af0d56 0x24ac2638e15196a 0x39c450b812d0cce 0x2ba43a6859d1362)) (q (w 0x251407b85631806 0xe24334895116e2 0x3914721801f053a 0x169a50bc12d1212) (w 0x101460c82d70302 0x2ba43ad89b10806 0x27c2b387450e9a 0x1eac07b8c0311ce)))) (q (q (q (w 0x110c23684751256 0x2b146318687128a 0x208c50b85450366 0x19a449c891b1042) (w 0x5541c486670cc6 0x1a6c1d48601025a 0x184a343ce451c86 0x1eae2b784c517e2)) (q (w 0x9ec69e8e5519d1 0x285e14e85e70bf6 0x27ee2bd851b13f5 0x350c574cc0112c5) (w 0x27ec1c789830fce 0x7c722812d0cd2 0x2dc6311896293f7 0x2fc649584c7196a))) (q (q (w 0x7c14e896f13f6 0x146471749fb825a 0xe3c4c187e715d2 0x7c09686690352) (w 0x27ec2a285251c8a 0x342a0d4c12d12de 0x199c3318a5f0c66 0x4b44a8856315d2)) (q (w 0x300c4c187e701ee 0x129450b49fb8cd2 0x159c70a8b2f12c6 0x199c4fd8c631256) (w 0x26c400f8e45025a 0x25143348c030e9a 0x4b4484896f0352 0x285472241a98d0e))))) (q (q (q (q (w 0x2bf406c87cc8d0f 0x25442e385690aae 0xec206cc525015e 0x19a43f0899b18be) (w 0x4b434289510b8e 0x3644b18c011c8a 0x7c14382970c16 0x6cc4b785551212)) (q (w 0x155c095838902aa 0x39144a885c70ad2 0x238434280af12e2 0xec6292812d0352) (w 0x24ac1d889e116e1 0x14940578555098a 0x39142b489710b8e 0x6a4470868512a2))) (q (q (w 0x3c06c43b1825a 0x2bc2aa84c51c72 0x25442b485c70a4a 0xec4306860716e2) (w 0x15a42aa84c51256 0x1a144a880af0b8e 0xfe4722801f11c2 0x6a44b8838902aa)) (q (w 0x37ba06cc525025a 0x171c6bf83b90a3e 0x1a144a886870c1a 0x1d144cd8e45025a) (w 0xec614386691806 0x3854495856f1571 0x25444b881550cce 0x181e09688e10d0a)))) (q (q (q (w 0x147c2cd80dd1871 0x2c7c719859d1c72 0x258c2f383b10f56 0x1d342e389b10c0e) (w 0x25143428c0312a2 0x391400f866911c2 0xe240aa83f90c02 0x36409681a912e2)) (q (w 0x25c47408e6a803f 0x25a434188e11c8a 0x25da00fc12d003e 0x1dfc00f40d98b52) (w 0x1e2c6cd8e38803f 0x4b614e83c50706 0x213a0d4c3e11089 0x213a1d8c01f07c2))) (q (q (w 0x7c1d8868d0b16 0x2db415d43b192be 0xec44b843f9890a 0xc9401782c28763) (w 0x181e02e802502f2 0x39a467b832502e5 0xf7414e83cb0792 0xfd4348460b80ba)) (q (w 0xec472c89708d0f 0x6a60d4868a8763 0x19404e4691803e 0x35e423a8af68eff) (w 0x210c34088488f57 0x27ee1f0868c9093 0x179c34584c71d11 0x189c41e4a17980e)))))) (q (q (q (q (q (w 0x285c423801f180e 0x1a44599801f105e 0x2ccc4244a178762 0x2126348801f142e) (w 0x212250bca2f0905 0x2a52348c6911522 0x11d45b34849852a 0x34043484a5f9af2)) (q (w 0x4fc05483f88d23 0x1c8c3a4801103f6 0x1e3c25a824304da 0x190454788271156) (w 0x1a7c67d81c90c66 0x1f9c456848b0d42 0x1d2c4c186d70ee2 0x212c411891b1272))) (q (q (w 0x198c33487c7003e 0xa8c309426d8696 0x148c26c801107f3 0x170c2d6867f0bae) (w 0x90c2fd84b50e92 0x208c2c4826d071a 0x21b44ad820d0bce 0x212c33186690f8e)) (q (w 0x1d244ec426d803e 0x2bd234fc5e7096e 0x15fc34f86d78b52 0x256c735801f1096) (w 0x176c2878bf28d3f 0x814547c5ab0b86 0x208c5eb847308ea 0x2a564ad801f1096)))) (q (q (q (w 0x1afc314826d1255 0x1a7c4a28a9512de 0x22345f38e6b111a 0x9b634889090762) (w 0x15cc34fc51f0aad 0x5141d8895b0b8e 0x7c348884b04da 0xd6456087cc84db)) (q (w 0x19ec5c44a959476 0xa741ee8a5f013a 0xf2c30387489573 0x2b061ee88230792) (w 0x208c0a18d411571 0x2ba6121829d07ba 0x271451d8bc512c5 0xf2c33d874908ea))) (q (q (w 0xf744118ae90792 0x182c3a449c5853a 0xa741ee88230792 0x16d409343c99cd6) (w 0x2fc45e78cf70b72 0x85c04a838902fa 0x2ae4031829d027e 0xf7473583c90286)) (q (w 0x182e411801f1096 0x182c574c58917e1 0x7c4258e6b053a 0x2ba40be460b92b6) (w 0x1fb43a7839301c2 0x22ac35f86410d42 0x2ae40318217152a 0x25bc1e48143027e))))) (q (q (q (q (w 0xa744e2895b0c16 0x208c33186691cd6 0xf2600f884b07ba 0x2b04305c57312b5) (w 0x60436482d6938b 0x19a420284030306 0x19f472642d78cc6 0x5141ee8a5f013a)) (q (w 0x5ec10b895a9573 0x1f3255ccab900c6 0x5cc560c10d0202 0x182c1e44ae98412) (w 0xa6455c801f1096 0xf241ee81451046 0x5144e2801f1096 0x212c484826d0792))) (q (q (w 0x9b61d8801f0d22 0xfdc34281f31085 0x7ce00f8389106a 0xf2643b86851109) (w 0x16144e486251ce5 0xf2473f858d0af2 0x1ab2348c1f30d12 0x2c9434849c58846)) (q (w 0x7ce1d8826d03e6 0x1a462e38ccd1589 0x210a4e4c3f5166d 0x343455cc8350d0a) (w 0xcf42424af5803e 0x7c0d24af78896 0x9b457a89c915ea 0x111447341f383e6)))) (q (q (q (w 0x2bd62e68e289393 0x2c9613d82690f99 0x36aa5b6c5cd0d69 0x1ad432a82050b56) (w 0x256a5c4c5c71046 0x23843428951142a 0x28560f983b104da 0x2a6c43687c71289)) (q (w 0x19541028dab0b5a 0x198c33486bf142a 0x2e244b789091046 0x25a4342895112b6) (w 0x212c13688e10d06 0x182c0f983b1003e 0x212c470868512a2 0x7ce00f826d03e6))) (q (q (w 0x1f4c1f981a51571 0x1a2a0d2c01f0d16 0x6940f9420587e6 0xa944e08024834b) (w 0x208c1e383cb0e92 0x129c16b426d87b2 0x1f3415183c485af 0x34cc16544a78e92)) (q (w 0x2a3c4ad4a15853a 0x50c04e8a4f111a 0x5cc0188cc4951f 0x1d2414e83610176) (w 0x2a3c2f383c70796 0x118c1ec83ff0932 0x34b400f884b1046 0xd860d281f30762))))))) (q (q (q (q (q (q (w 0x1a144a88b8912b5 0x212c1d883ff91c2 0xd861b081a5003e 0x2232547c02f0f99) (w 0x50c5278ab98c4a 0xf64231849904da 0x34b44e0836112c6 0x208c00f884b0762)) (q (w 0x24aa136c1a503e6 0x258c1368623144e 0xec469689c106c2 0x7cc411801f1096) (w 0x212c1d883ff034a 0x256a136c1a5003e 0x6944b889451536 0xec62e3895a86c3))) (q (q (w 0x1a141ffce4912a1 0x7c42583d911c2 0x289e0d2897103e6 0x13145e686b315f1) (w 0x1a7c4a84af98bce 0x7cc1ec88e10d0a 0xec40d2801f1096 0xf64470868512a2)) (q (w 0x7c425897103e6 0x12ac16b43b1834a 0x26c41dc85310512 0x1d143a6899b0eb6) (w 0x24e433380fd135e 0x288c44688211236 0x212c1ec88e108f6 0xb5e0d281f3003e)))) (q (q (q (w 0x177443680b71c95 0x2afc2ce82d70b8e 0xec4095816d12b6 0x1a144a88af91256) (w 0x7c42583d911c2 0x239c246844306c2 0x289c554809f08ba 0x69441181f312e2)) (q (w 0x11ec511888d17ce 0x6940f9801f1096 0x238434289510c16 0x7c42581f307b2) (w 0xa74699416d834a 0xd860d2895a85af 0xd821d8c1431505 0x2384231866797ae))) (q (q (w 0x7cc4b889510d0a 0x2f5c4ad469f834a 0x289e55f895a9447 0x199e0d2866712e1) (w 0x1a7c541cdaf12b5 0x6940f989710cce 0x2afc29c86d695f3 0x1a7c57c817d06c2)) (q (w 0x69400f884b12e2 0x2a0c0bd436182da 0x1a7c0f9866702da 0x69400f884b12e2) (w 0x17fc31989b48daf 0x49c22082810062 0x16740be80e1036a 0x5044ad8abf1b5e))))) (q (q (q (q (w 0x19a424d83610dae 0x7c42583890cc6 0x199c22e869f02da 0x9b44b781f312e2) (w 0x167451341b5834a 0x93c32080e11592 0x2ec455888d02fa 0x212c0da8b4d149e)) (q (w 0x119c34f816d003e 0x117447388231552 0x25bc0f989710cce 0x212c30581a504da) (w 0x2ee34f81a5003e 0x22320dace4912e1 0x2b7c306812719ee 0x2b2457d8a9b0b5a))) (q (q (w 0x16740be86b501c2 0x171c5d18abf1b5e 0x199c22e88e712b6 0x212c0f983890c76) (w 0x25c4136896f003e 0x2ec4b1869f02da 0x212c34f860b034a 0x7cc50c81a5003e)) (q (w 0x2ee00f81a51096 0xaa42e88b0d0139 0xf2c1c086b90662 0x118c1ec8145078e) (w 0x25a4341897111c2 0x208c42580bb1cd6 0x7e00f81f3034a 0x2bc205dc4b715e5)))) (q (q (q (w 0x18944a6416d8a3e 0x7ce56c86b8834b 0xfe2136c01f1195 0x2a3c1cf43618bd6) (w 0x320a1fcca4b0742 0x9dc3e641cb8396 0xcfc5f545d184ce 0x18361ee868a8c17)) (q (w 0x199e08181130f99 0x204a07cc0f90719 0x19a601d803f171a 0x3e215ac5030569) (w 0x7dc369469f848e 0x61c06646d783de 0x61e19f848a819b 0x2c0c88ba90139))) (q (q (w 0x106020877e936b 0x1dfe4be898b16a9 0xf2a485c90b1935 0xe8a50ccd811546) (w 0x9dc3dd4a278226 0x4043ea4a8384ce 0xa641614a8f821a 0xd441ac809c9547)) (q (w 0x2cfa132c2650586 0x1b4a4ddc67d1376 0xdbc6044abf8692 0x28c38e469f8d3e) (w 0x360470b84789593 0x10c02280970132 0x26608a87cc812f 0x258c27388491c39)))))) (q (q (q (q (q (w 0x1f8c53741159046 0xa0c137878c88f3 0x2b6632489c49093 0x184c004823117b9) (w 0x321a56fc5e71912 0x183e309860f0462 0x12ea578c3791bed 0x3f44c7402d805a)) (q (w 0x2be613e83a495e7 0x2cfe13782830f99 0x2a725aacddf090d 0x131c56f4a9d84d6) (w 0x10dc21c88929713 0x26861c389a09747 0x30525d4c3ed0d19 0x12d42ff4bc58226))) (q (q (w 0x2f361c2867e8bff 0x31625e7c3511b61 0x31b41d14be781da 0xa4e112829297d7) (w 0x1bbc3698cbd01f1 0xdf408183a281f3 0x30260f780f897e3 0x130a60ac67b0745)) (q (w 0x1a7c55f4c598f02 0x2afe3bb874f0916 0x1e7e076879f17cd 0x12c457f8dff0a7d) (w 0x26f43228da097cf 0x320e0878d4c98bf 0x12744888b2f1075 0x20341c644a18942)))) (q (q (q (w 0x169e60c85a6990f 0x120a0c2c5170309 0x145e19f824f150a 0x2a164be8c27071d) (w 0xd12613c04b02d1 0xf541d043458c72 0xf445404c9b86ee 0x546784a8186ee)) (q (w 0x284e64b8a12997b 0x1e1a662c98b16b5 0xe8413b827106fa 0x33366f183eb16f2) (w 0x2af408381190f19 0x42674c85110e6 0x209404b802f0466 0x2b74639409787aa))) (q (q (w 0x243c2df89189a5b 0x34404b45bf9226 0x30845ad40979936 0x2e344b581649233) (w 0xfac6ad8b009843 0x2af44024b019bc6 0x14840a485569a7b 0x309e07a8c268293)) (q (w 0x350e20d827f073d 0x29fc017826b0021 0x3536219839f0742 0x34f64558d3d10d9) (w 0x21b26bccabd18e5 0xdc44734d9b900a 0x33c11887d49b43 0x279464d83c5005e))))) (q (q (q (q (w 0x1c426d5c3d5104a 0x2b4a110c1910442 0x7e4377471184de 0x9ac4f487cc95a7) (w 0x36be1bb88ab04fa 0x424f4c37713d1 0x44c1e2840b0472 0x27a46c08377074e)) (q (w 0x9f4135878c8473 0x9dc3c3478d90e6 0x99e3c6827104ce 0x22323c3c2791091) (w 0x33c091478d8ba2 0x15847084849805e 0x167c3a149e98a2a 0x37be33383a09b03))) (q (q (w 0x1f326fbc4351512 0x1e0a6ffc27d04d6 0x18c0be4a6994d2 0xab61568cf49c23) (w 0x37a6e5cdcb10fd 0x271a06fc1470316 0x33ec54241479352 0x14c5b5418b8fc6)) (q (w 0x1c2c0b149a983f2 0x328c255818a8e17 0x159c5ba859f01ee 0x31c46398b6e8957) (w 0x20454b4a8590ae 0x6442d68d930376 0x2dbc13e87b51b27 0x1ed655e8e6f18b6)))) (q (q (q (w 0x203262dc00b1b25 0x14043304d938042 0x6442d681ba9c2f 0x9f41358d5e9c3b) (w 0x21a421988251936 0x9f462d87ae9abf 0x229c55e8d8f16de 0x2dba3d7c37910d2)) (q (w 0x30d2453c87319d2 0x1c2c4e34c3583e2 0x6da385c1f501e2 0x1ed445444098812) (w 0x2a5a3dac37910d6 0x6542d681bb0422 0xde455e8a85073a 0xe7644a88030866))) (q (q (w 0x99c2d6852319f9 0x30da435c851114e 0x229e3a285150ac6 0x2e22454c5b91575) (w 0x158459e4a979522 0xd3c19e8c08986f 0x1ddc3a78485090e 0x2f8461a8d289813)) (q (w 0xda46014c5b901a 0x2b4e0f88ad299d3 0x2cf267ec5870d1d 0x159c0fa80f10f32) (w 0x263c4e78b3c8f33 0x19245944b3d8ac2 0x34a604187cc9653 0x16742d04d8f8382)))))))))) (q (q (q (q (w 0x38a61bc8bbe8b43 0x19b448c4e2f883a 0xdb61b68c5a9233 0x845708a43163d) (w 0x300c587836d04be 0x1f9c3bb874f0db6 0x24e4410891b0fda 0x3c40b1436d81ee)) (q (w 0x7dc2454ae183ea 0x316e0bf840c83ef 0x38ce076836f071d 0x22ac46383d31bed) (w 0x391603182c29c87 0x2dca153c329054d 0x7c3944329884e 0x1f7600f87dc8e53))) (q (q (w 0x30a25b9c2151991 0x106c54e4c298852 0x12ce2c184b2953b 0xad2235c37f08d5) (w 0x1a044f4403f807e 0x1a062f385fa856b 0x332a06fc38301bd 0x1afc45649e9803e)) (q (w 0x332e00f8da29993 0x2d826d1c6851c25 0xf7452f4b618aee 0x996006826494bf) (w 0x1e7a6d5c3771b55 0xf4c11c436f86de 0x1e7e2108e1c8473 0x281a576c01f15d9)))) (w 0x143034a07803e 0x26d621089b48c0f 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2150098839976533167856543420432388),(15,974901),(17,129659803073003585993244677),(18,7969822190145161576581),(22,125357748953229),(31,3763460089245669244944),(32,905319193217540233),(39,544757697216952384430357348476),(42,136903627710648),(44,9740205152083120300036),(45,7121271967703062683781),(53,941344691298836612),(54,900803498022609028),(59,1204355949686718512750221779024519554777948166),(61,25942680003083386629978382538154258800297690316804),(66,465518653890705178656339263620),(71,14942214005766452543494),(75,628948802673640691966756085915),(76,9150544416351278243986),(86,13577380159482920968209),(87,136353602519124),(88,128451320029296518781566984),(93,8449581680390569140357),(102,68627115124944209421714900572740681747),(107,117658147291287),(108,8449622214436684710089),(111,7748456757111532191891),(124,51177326554227825285614408649511403526),(138,41210449367518525230849456904019705956),(146,954862087519273109),(148,1148544363716403383),(150,614088083401095932040331993240),(158,10256777044239291965458),(163,11843386224801500274717),(164,999917878961954963),(166,819742003801809042),(167,963857191877664914),(168,963870386419859607),(169,963870386419851410),(179,1072082673599152034199323746312),(182,1040449724912951449),(183,455615133428830169469295992983),(194,10404346509172259651611),(195,11806492703663564595232),(197,69288605738226593967955128176624058372),(204,842262201163104388),(210,125358687567913),(212,136904231542808),(217,77078356066362034874646680),(218,16644759742),(229,427414925790610218493246707676404628291607),(238,1004400035360940166),(239,8523224525002509721750),(246,85837127659277656353087508),(249,9408807855977038741638),(251,11806492703663765823505),(258,16711688345),(272,37222846487516249307791789838516256915),(279,124825206662251983023669283),(284,57430913249740348370223257),(291,119988322805682997972582406),(304,1393944955633994611036657415230009262867529732),(306,55616971036922052972101768),(307,815242252061605928),(310,17047126135),(329,10847144907794660253733),(339,100067035119783),(340,1035923583082487970),(341,1035927981531660455),(342,4665442012832665715650458215841925),(344,1072094764001091355656017322025),(346,12618036868861838139465),(348,1387155418434150425),(354,69823915520289693616095378),(363,69822587350213336656715910),(375,420603628787006256175701531918310716899334),(400,102266461061291),(402,105015240040582),(403,1076457628526428294),(404,869294245496037524),(408,17114194087),(412,11806492703664504168489),(413,23576378033474275484352518),(416,138551887888425),(418,4237315833063451567660310709716121375761219590),(422,41209982844859937989801820802660958360),(431,105564995944616),(432,127006882062499),(434,1148520721666203798),(438,518631536622576488397221906899191837474841),(439,396363501016621075),(453,77076142272406910624071814),(462,4564005206315853164868221259841564),(471,16979959965),(472,9408668240540568117401),(476,1396149973036613654),(479,77077323008161509486829751),(484,963870387090677800),(508,74960337620640572808437906),(511,140204377096278),(516,472949921420389639657796829324),(552,11437512782895235981337),(553,8523395679932774949014),(556,7121289991997915218074),(557,869299743993495686),(559,69823399088026170202333318),(564,842274297670394025),(565,846779546565075101),(570,1148522920622030982),(572,1878071421747036219),(592,12544740816812287483957),(595,74961924067654159196897412),(597,69288605738228709661957962418949922822),(599,11953940561512800755716),(601,959382182840967301),(606,68916741666347340694356100),(609,179227241021511),(611,14362935495),(612,15436677319),(613,15436792007),(623,119311374540937),(631,1824016128436437058),(640,1513254010118275088),(643,1648378493627318318),(644,136903627800660),(645,193137990638882247014594248710),(646,23488880670),(651,19647332203718386087362580),(669,990910679573217413),(679,2474746155116704740840080767598614),(680,1139532215987372060),(693,9150427328808548974724),(698,93393246190384046278090777),(700,136903761911961),(711,17114570942),(720,1013431972687224913),(723,7059120378777627264935291200438292),(727,16980476117),(735,75261757265639162667139139),(744,1116992224732946578),(754,37726371519691933470824745679074433960165406457860),(763,999920077649633427),(767,1062975419631042693),(771,534847829968333896031388483717),(773,38688024543113237846294548),(774,136901479964825),(775,8523413684433464918181),(792,124826092376219787239112746),(796,1711438235534450733),(809,139103120826522),(812,139653480726726),(818,109961363660824),(819,1116992224263086229),(820,12618536781614682906631),(827,12655015938597054988338),(832,127008962543780),(835,136903694557337),(839,136903694672041),(840,140203169423575),(847,119997251088368065889673222),(856,125358553333801),(862,1148548761964437694),(864,2028404381750012634529708617285636),(865,1751958534398509122),(866,14499438098204019703812),(867,163418362162067680691423854596),(868,14647012050793696116740),(869,1806001729926955074),(870,11806492703664504037401),(871,2028429149014349121198275170451460),(872,15089787958356128956422),(873,14610172612439680614406),(874,93394242494713510052266004),(875,119686534126683053747314694),(876,14351918195407746891782),(877,3449173),(878,3547417),(879,15237402452140222726169),(880,193140408490553001469529890820),(881,3252489),(883,3219725),(885,3350797),(886,125354526449688),(887,14462598659850004201478),(888,140202833567927),(889,14794640053176776130566),(890,127242468005662085500534803),(891,8707732492637753811089),(892,316939248823404318968938438661),(893,2474746155116667824822939088732185),(894,3481969),(895,3514711),(896,3416379),(897,3252503),(900,3449113),(901,2596457951152719667378840056045590),(902,1711438235534573669),(903,3219739),(904,129757741490339),(906,1274576973897236546),(907,3416349),(909,3547421),(910,193132549993065123368197554182),(913,3350817),(914,3547437),(915,3187039),(916,1396149973036736550),(917,3252517),(919,3449129),(920,11843273600171703156777),(921,3219755),(924,3350827),(926,3416365),(928,3481901),(929,1769972932907991106),(931,2531609),(932,136351724232836),(935,3547445),(936,10367601628269349584918),(938,3449143),(940,3547447),(941,3383611),(942,3252551),(948,3350847),(949,109412279795844),(954,846777897163530403),(955,3547457),(956,3318111),(957,309511609325692407407106564116),(958,3252549),(959,15384998937023700443156),(961,900808995714924616),(962,140202632290487),(963,1031423831544315944),(964,1783483731790102594),(965,855785096552456355),(966,1116992224464355368),(967,1837526927318548546),(972,250090185208498724753669038102),(973,316950432235930115561029345305),(975,68008977214817165452148883),(977,3383639),(979,139648849559684),(981,77077544224957612397109392),(983,564568666928304772602701119516),(986,569520427085446293702431834140),(987,963859390498111574),(989,954852191243370580),(990,15237560108916392214578),(991,3449189),(992,3481957),(993,819744202422255670),(995,38690238463172448319062045),(998,136350314676356),(999,729666712316706840),(1000,855787295844049043),(1001,16711688375),(1002,123156175143044),(1003,12617996332616766644249),(1004,38690238400107759884599316),(1005,547226928240431270665586376838),(1006,1396149973036736534),(1007,990909029164671124),(1009,3416445),(1010,980563363789814059693632929821),(1015,58337570675921678262050950),(1017,1026913082406707240),(1021,51987721295471544337940496),(1022,1148521271623344298),(1026,1116992224263118997),(1030,14647012061241271173124),(1032,1148520721598988442),(1042,1121499673590669476),(1043,129757876101284),(1060,7822162666963474768021),(1077,557140119961307263085658308636),(1084,16711630906),(1099,75262753561000464883122310),(1103,3791507817615213391808791284992709226062315536),(1107,93393873388691400723472406),(1108,139103321940125),(1110,1441222253865320489),(1139,1523770),(1140,69823915659915026832359586),(1141,1121517267924459668),(1142,3434420939639401343435736071774076892465905668),(1146,869290396399935622),(1155,1148541612319703174),(1157,569510151031485099876788936854),(1164,56494705144215066850977510645978857492),(1181,124256760553619),(1200,15436906664),(1205,2810137),(1210,1441222253865320493),(1211,8449599696438547857609),(1212,64383085249239957564981382),(1213,1013405584475791494),(1214,3416373),(1215,7859159753297432559773),(1216,1711438235534458939),(1217,3449141),(1218,139104060448981),(1219,262466865186185459019685085188),(1220,864796144299327633),(1221,3416405),(1222,77076068507949713904205980),(1223,169328482099220),(1224,11400574281844173340708),(1225,1582191373794258791636246970105860),(1226,1008892082800304153),(1227,25942680003081725013854013281011702741382419578886),(1228,2629913),(1229,3383607),(1230,2629943),(1231,16711590057),(1232,15168135315),(1233,16711606453),(1234,136903493353625),(1235,136903493345433),(1236,316939249118606267343349923857),(1237,1715941831134920736),(1238,1148522370127544364),(1239,169328750534676),(1240,3514709),(1241,3121461),(1242,463042169349179571497212215443),(1243,37783433354950488090910740),(1244,1387164214258737193),(1245,7969961814379738636420),(1246,1387164214124494893),(1247,1387137825644060713),(1248,869290396399902854),(1249,7859159751647963676829),(1250,139104060137645),(1251,14020102025499227365405),(1252,102258943975479),(1253,1031440876323504291),(1254,990910679572750483),(1255,2793781),(1256,3121467),(1257,11806492703664705347609),(1258,3210116305033915211784),(1259,999917878962200774),(1260,15168348338),(1261,959366237305086086),(1262,1031423831544316038),(1263,100065961246871),(1264,130857387729062),(1265,124259109585043),(1266,1121500773102297238),(1267,11585253403306211369010),(1268,3136225745947647483926),(1269,544758907139085341769740632196),(1270,959370087072440467),(1271,1873567818092773408),(1272,136903493329049),(1273,1715941831134806048),(1274,15237393441090730926099),(1275,139102516519069),(1276,16980287676),(1277,136903694672025),(1278,11843341154166113714198),(1279,1031443625975373988),(1280,7896035226495780937880),(1281,9298190461722250543268),(1282,262466865186185465617560240134),(1283,217896187293811511616619069460),(1284,136903627808952),(1285,125908175700131),(1286,125907236061347),(1287,136903694655657),(1288,136903694672053),(1289,4382518401253944540209882745913572929877098500),(1290,571986635609868163637000077446),(1291,1391648023146528800),(1292,57430765657765662059315344),(1293,119310501748822),(1294,101716973527080),(1295,139102986444981),(1296,954858789118541908),(1297,17114792126),(1298,119310501748820),(1299,6789217068525211033733),(1300,101716168220724),(1301,136902688047257),(1302,8412530542063915925548),(1303,2629941),(1304,160950945412883540674370338836),(1305,139103590383789),(1306,2531629),(1307,869298094323474579),(1308,846777897163366547),(1309,6789181034780523896965),(1310,14020088513050138288157),(1311,9408852906269715611798),(1312,14020102025498287841309),(1313,12544177830023884120084),(1314,120960776315028),(1315,1031427681110368419),(1316,9408708775686597656730),(1317,846777897163497635),(1318,846779546229489707),(1319,869292046204256390),(1320,13614183541548704366604),(1321,316950433490412276672071237644),(1322,6789226074625692475528),(1323,828762948092846230),(1324,6789226075724264423568),(1325,8449478081654275063981),(1326,869295345141883030),(1327,9408663734191557648528),(1328,140203706032311),(1329,11363649243207575085076),(1330,1031448573777617060),(1331,136903493492920),(1332,75263934134595237100683336),(1333,139102516682925),(1334,1076461477756739720),(1335,1711438235534327867),(1336,14020088492706287280157),(1337,972894630654935187),(1338,8523368657784919367830),(1339,11806208973589176516640),(1340,139102516633773),(1341,138555109154881),(1342,140200484544671),(1343,846777897163399315),(1344,1139511323186798761),(1345,7822234731705210650708),(1346,463044587496025256028939927580),(1347,38688024543114886778191892),(1348,1139511872942612643),(1349,1139536614974202029),(1350,6936791021115491508372),(1351,1008895387510186133),(1352,16711950551),(1353,1391682657964130336),(1354,614073876456585538401796759688),(1355,616563963479824333971391955112),(1356,102816350781572),(1357,1148541614534860960),(1358,8707705475438841536675),(1359,16711852233),(1360,982954919004746136508650536964),(1361,55617340003333672759754888),(1362,869297544769233046),(1363,828759099802149000),(1364,1148524020670529670),(1365,77076142290422957528449158),(1366,88521223381056),(1367,963857191877664917),(1368,139102986346653),(1369,139103321890973),(1370,139103321948317),(1371,136902687924377),(1372,16644374629),(1373,139102986395805),(1374,102815948365981),(1375,4828285573015055189520772096381924221338755078),(1376,1116981778567078037),(1377,470474041341850411452215722118),(1378,140202833797310),(1379,1148522920890466438),(1380,193132549993065123368197529606),(1381,10805829785),(1382,6899906537417474179206),(1383,855786745685713050),(1384,11585104753182225391642),(1385,118477608307068424572575750),(1386,1062975421309165769),(1387,136902688120985),(1388,139103590375597),(1389,1711438235534327859),(1390,855787295844180131),(1391,69823915646403679268290728),(1392,84628054382822719511273494),(1393,103367511432038939215175702),(1394,2548021),(1395,860289793879400594),(1396,614073876050703118438101033096),(1397,1391682661991268460),(1398,279253417023684628),(1399,169328750534692),(1400,1139513522411446420),(1401,1387155418165714973),(1402,1148538865688469661),(1403,1441222253865263151),(1404,6936791021115491385477),(1405,123709555400902),(1406,1031448573777354885),(1407,1040457422299799716),(1408,9187487458390128795805),(1409,139102516707476),(1410,47152018017013026699575312),(1411,124258908168355),(1412,193137688850243785514731831302),(1413,869297544567750809),(1414,869299193029795985),(1415,1387155418031357977),(1416,1711438235534458979),(1417,1396180759362289671),(1418,38690238463185093508186160),(1419,38690238400111058822291504),(1420,4612172442925231693872),(1421,562985691509088301),(1422,11437445230550093021225),(1423,9150332714179885711432),(1424,7932928714643804045465),(1425,64684320575458385446764693),(1426,1117018613012013202),(1427,1031448572972007557),(1428,139103590686893),(1429,3514649),(1430,12483649703),(1431,102761941677051505598177305),(1432,136904298659993),(1433,136904298651801),(1434,84627943648301887787311124),(1435,136903627571353),(1436,7932955736791659724953),(1437,1441222253865181216),(1438,30528587061584316315639828),(1439,1117018613817319570),(1440,968375087236694163),(1441,8449455562006669402260),(1442,16711688373),(1443,8523251547150365376681),(1444,136903493230745),(1445,26598766346961997491544072),(1446,869292046472691846),(1447,11437373172956055093273),(1448,136904298913976),(1449,309521886043754414385807376404),(1450,38688024583651132856074260),(1451,1582191373794443236556237485244420),(1452,169328482099236),(1453,12544339963460102823956),(1454,1040455223477985481),(1455,26296534919090384597680153),(1456,8523364146487770816665),(1457,65289853454972069885542548),(1458,7932901677101242024083),(1459,57430728741759516167766150),(1460,26598323611591230288461832),(1461,316939248823381792174238777352),(1462,17114710231),(1463,842272647731773588),(1464,16644866121),(1465,7121204404911619604625),(1466,38690238328066110912897049),(1467,27808540860944495759736852),(1468,9187325324954447413396),(1469,127007687327907),(1470,84628054391824420939399176),(1471,140202833780890),(1472,7416419876731041923217),(1473,66497856896837421186056339),(1474,68311208692245968312369315),(1475,56826413396899792099238028),(1476,69823915655417475727016104),(1477,1148544913740521641),(1478,103367511405016791560798230),(1479,126035239624308497970798660),(1480,62870636635070971071570060),(1481,1387138925357015081),(1482,1026913077574344741),(1483,12544736280227109961748),(1484,7822230225905956069522),(1485,55617339931263982684496008),(1486,12949965645805820968966),(1487,12544200349122673451028),(1488,125907236061293),(1489,1139514620110077996),(1490,7121289985950198530201),(1491,9408708775136103604384),(1492,136903694655641),(1493,309517955927918916181304786950),(1494,11437445230550093045801),(1495,65289410679062857581273236),(1496,106115691372688),(1497,8191327264457341984921),(1498,316950433490340241070950596628),(1499,104465887019143),(1500,139653480751302),(1501,855787295844155549),(1502,7932955736791659724947),(1503,855787295844221085),(1504,8449410519962276364451),(1505,77078171598920197260099668),(1506,6936804533563640979589),(1507,465521676315952699018717667461),(1508,119997251088368065889599494),(1509,67701543152012896275398660),(1510,124258908332195),(1511,56826413392396192471875724),(1512,131403183644834),(1513,56523776100114064710279313),(1514,117659959255191),(1515,17114603710),(1516,1121520014353399849),(1517,9408960997608910413984),(1518,8523427202930136350852),(1519,7896030721796641939608),(1520,419240837358325359305714266051415610802180),(1521,14496923692),(1522,1144051206966386752),(1523,571997517122971441599870042246),(1524,136903694753973),(1525,9150413822408183152772),(1526,102762089264516543759417349),(1527,38688024570139234126790676),(1528,828761848245592211),(1529,16644636713),(1530,16711868617),(1531,15034023977),(1532,1261056275853246471),(1533,138553028739158),(1534,846844688030451579284428832793),(1535,124830999106547954676547609),(1536,1711436585864306753),(1537,1387155418031472665),(1538,1121515617112473664),(1539,16711950537),(1540,71947061670375303459125108978225487878),(1541,125354794885148),(1542,15302656041),(1543,136902688112704),(1544,16711974953),(1545,38688024543115987095158816),(1546,1022418282630906004),(1547,37480611536674782240587804),(1548,12544182333624451440660),(1549,7971828805501601764793900708937748),(1550,869298094457921684),(1551,1261056276323049479),(1552,2393542236975084175330592359088136),(1553,84628054292737532555853841),(1554,869298094457921700),(1555,84628054382809525573066757),(1556,7121271974851029213238),(1557,1148541612788990031),(1558,9408852908468738793632),(1559,1062975421308764229),(1560,9408708773487305965718),(1561,49851485795126143728871316108232327184),(1562,119686534126683053747281926),(1563,12544240881519320178708),(1564,15168364722),(1565,68912682878179236649353232),(1566,1396215947962236935),(1567,1531274456747122755),(1568,1008905833206161436),(1569,1008910232526880796),(1570,11806492703663765790737),(1571,11806492703663296028689),(1572,8264618768366909505552),(1573,9371423412789482602512),(1574,11437445230550361497641),(1575,802215371406632653983806726148),(1576,309511609325692414002767011862),(1577,792376530542399082087926087711),(1578,14020102025496744124445),(1579,815240603533221972),(1580,215511124738119),(1581,855787295844220955),(1582,1040454672580264008),(1583,38690238368600704434978861),(1584,14056833363716612964420),(1585,127008694264009),(1586,15053106174029034176557),(1587,15168086163),(1588,77078208348276662251790470),(1589,7121289990348513476753),(1590,136351590015108),(1591,1121496924677243028),(1592,815246651317002387),(1593,55012803243485373355442204),(1594,465521072037501319192173183004),(1595,8449455563656137965612),(1596,1008912432087007260),(1597,28412966877252667945926681),(1598,1121520015763759285),(1599,84627943648315082530856985),(1600,3501383072076678909896677029285106715099103250),(1601,6789217065776431997081),(1602,217903139613466025860607934472),(1603,119997251088368065553940484),(1604,8523413684433464918178),(1605,38690238328064459900624921),(1606,38690238463185092702781476),(1607,1026915277939769385),(1608,77078208348275562740187270),(1609,38690238400125902631862304),(1610,8449581680389965250708),(1611,14499438109751106387972),(1612,1764762774112797123438590556241924),(1613,1121499673590669460),(1614,69822587350213885338714246),(1615,1026941675816788168),(1616,819743653069250706),(1617,15384967403578830790681),(1618,11843192541426596880409),(1619,1121499123700572329),(1620,860287594587676818),(1621,11544125607),(1622,217903139613398485610763853829),(1623,1445725857519714412),(1624,567041827846105093127747567750),(1625,990910679572963476),(1626,127008962560166),(1627,16980385980),(1628,136904298635417),(1629,7707625157974313791026465851293702),(1630,1582216129874555527191914881294342),(1631,1031445275444158665),(1632,2393557092557860895820887300947988),(1633,136904298897592),(1634,15385138550811373772820),(1635,116561655931029),(1636,1441220604597878825),(1637,2398342472200383283220),(1638,9187325324954447282220),(1639,17114644702),(1640,17114644705),(1641,16711950549),(1642,1648378493627318335),(1643,2810165),(1644,103065279977135281921474630),(1645,292182262422707962826025648148),(1646,2393542227302386202213211216969736),(1647,16980082845),(1648,7121289990348245041297),(1649,16711753881),(1650,8707894651364618862757),(1651,193137688850243783865464389638),(1652,1387155418165714969),(1653,1139537714687090857),(1654,103367511432038939215175750),(1655,4381530368342877992108847482986632),(1656,1582216129874555527191914881269764),(1657,846776247694557221),(1658,887310293004501125),(1659,828755251310010501),(1660,316939248823444842569021964296),(1661,208915800236139),(1662,1121520015763759273),(1663,1148536115231670330),(1664,16711606441),(1665,8302034751048125776029),(1666,119997251088368065554096134),(1667,16711868629),(1668,7969822189595405746312),(1669,1711436586065690689),(1670,16711491737),(1671,48663987168981027150897200),(1672,1711438235534458931),(1673,118780098020886115820675078),(1674,103366957998189880329822233),(1675,103367511405016790554009622),(1676,77077323008161509486805144),(1677,421996660355358394052522362193109764456468),(1678,26307452958),(1679,3911137628477079437342),(1680,16711688361),(1681,1121520015763841193),(1682,2039897),(1683,65288746528717261757423752),(1684,9150364272366451835021),(1685,1441222253865050129),(1686,31572978455941825991530367546428932124),(1687,114859316634268655239471149),(1688,7010591510957521100953),(1689,58337423101966889293914246),(1690,1711438235534450789),(1691,7859128224800969097373),(1692,122060555853971),(1693,8338788606713825362083),(1694,9150427333206057779228),(1695,954846687443263509),(1696,828755251310133393),(1697,8449451060056510841005),(1698,102763306745121806009704468),(1699,28682839465138519396635840648196246532548089479174),(1700,1008923970248548377),(1701,1008923978503487577),(1702,6789217068525815046278),(1703,15385161086951250944029),(1704,1117009816449163413),(1705,954868685662224433),(1706,963875884916981809),(1707,77077839386373590229467290),(1708,16980082781),(1709,9187325324954447356037),(1710,1139515171880214682),(1711,75264044810566526902763548),(1712,841868446055898518026717929497),(1713,316950433490322225022971912212),(1714,316950433490322225022971912217),(1715,15302656103),(1716,616558824032273293123983220822),(1717,8449437544858776567941),(1718,1031441423998886021),(1719,6789194547778630516869),(1720,828757450534559877),(1721,828759099802173573),(1722,9408668240540568248489),(1723,828761848245624979),(1724,3793261260767438865856737843789852),(1725,1013431976043192474),(1726,11363649242107862163476),(1727,17114579007),(1728,118781573940588437299642434),(1729,140203169136814),(1730,140203169398958),(1731,140203169398967),(1732,309521886043736399437541646361),(1733,77076142290422958602297478),(1734,123158188269693),(1735,5030582332148796657468059751186578),(1736,828762948696850591),(1737,119988433544700833395154950),(1738,60453080143750191348121732),(1739,1040457421293019305),(1740,124258908332215),(1741,1116992224263053340),(1742,3505232680066530541574),(1743,4381530368342878032642343640907921),(1744,12482699315),(1745,3210116308882340356121),(1746,8117414171977022865548),(1747,1040434329870999715),(1748,855786745484386461),(1749,9187487459490110300341),(1750,7121298996998347890838),(1751,614075690251206388609564483628),(1752,56826413396900891879309452),(1753,37782658519623655907237908),(1754,8449455562006669320340),(1755,57733144655100011179442316),(1756,8449599694786998206597),(1757,9408708775686597656746),(1758,102762089264516544363667481),(1759,15385161086951720656916),(1760,76473007690308537896304796),(1761,1711438235534549100),(1762,38688024543114886778167321),(1763,15302459433),(1764,11437373172956055117849),(1765,125357748715560),(1766,123156577132593),(1767,138555109965933),(1768,8523197496257114570915),(1769,1116976276176281621),(1770,139650862686333),(1771,11400484171913575448596),(1772,900819987810664489),(1773,1860020734655774742),(1774,1035927981732987047),(1775,176475307679764),(1776,84628054283725385901482004),(1777,1121499673456353443),(1778,123158725460069),(1779,139103523274924),(1780,9187347846801680384164),(1781,90673421260580225223573545),(1782,26296534919090384597655577),(1783,74960337620640572808380569),(1784,71333560125763489279156357),(1785,11437445230550092947478),(1786,1031427131153162388),(1787,76473708504447704423047321),(1788,1139511323186667673),(1789,6789226075724599992467),(1790,824258248618221716),(1791,1116992225001382034),(1792,2150128559605231365870299602108422),(1793,1711438235534573613),(1794,3456776132010745004018079223040450416768843780),(1795,14020102025498287775773),(1796,1711438235534204957),(1797,93696104699460626273296406),(1798,1711438235534327885),(1799,53171716289343858257885463841555595270),(1800,65288783422205408773832849),(1802,102762421292397422382063641),(1803,7464758668539899489352216406786064),(1804,1117014211944939548),(1805,9335119972063175688236),(1807,136904231805000),(1808,125359359590568),(1809,1148557005751247005),(1810,1026938376207122473),(1811,123158724911145),(1812,855787295844245661),(1813,1013431976378982557),(1814,15827702745755375796232),(1815,104466155479197),(1816,941353488532947089),(1817,169330495365139),(1818,1008916273667153945),(1819,316938342129039609097441509401),(1820,571997516532545009258778001554),(1821,139102516633757),(1822,127008962658482),(1823,16980353052),(1824,9408686257138436554909),(1825,76473708499942453849522220),(1826,55617081717386495296479377),(1827,125356540756022),(1828,17114521790),(1829,846764701413179532),(1831,17047519273),(1832,8449622213886928822429),(1833,284380818591172326589844006322084448516907558104104976),(1835,17047691479),(1837,17047289897),(1838,17047691305),(1839,1008909132882002052),(1840,1148520721598955670),(1841,17114603583),(1842,8523427203480563409065),(1843,9150616509130761805933),(1844,8523224525002576887977),(1846,9335079445721628975304),(1851,792726454291169289),(1853,1121519464933228598),(1855,126458199982199),(1858,2150128559605231320833203346997254),(1859,116561655005225),(1860,77077544414131887833292983)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2442044,get4 s2442044 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2442044 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x285265ec0a11979 0x7c1584a1587ae 0x1bee34286fa8563 0x32f26a1c3791a85) (w 0xe7442b40398072 0xd1619b8344873b 0x32f64368df9118d 0xed26c7cac11b1d)) (q (w 0xe7446d4df98cde 0x20143c683a6873b 0x292e4468a4b14fe 0x2dba3a8c75115c1) (w 0x384e4558d3d04e2 0x2d1a0efc3d103bd 0xa741e64e1d87a2 0x106c6d782389c9b))) (q (q (w 0x37fa11cc3d31156 0xa0c1d14daf8f3e 0x16c41104e558226 0x39ae517869e9cb3) (w 0x39be4ba8a2f16b1 0x421b0c3610f99 0x38f42644e718066 0x26608280989c7b)) (q (w 0xe9c1cf837b18ad 0x315e2b2894a820b 0x27aa739c41d12fd 0x345c5a7453b8a76) (w 0x42408d87d493d7 0x7d40778b548237 0x345e0778aec96ab 0x4dc4cd87a313d5)))) (q (q (q (w 0x187430f887e93d7 0x222c31489289ceb 0x18844ac488b9cea 0x315c4924929924a) (w 0x270e20e89c298af 0x39e64558da910d9 0x1026040840917a5 0x39ca1fcc9ed07f1)) (q (w 0x2bea4f6c37f07a2 0x2bee2b485191c7a 0x10840e0879f1a51 0x42c3e64bd3957a) (w 0xde44e14d29823e 0x38f64ef859a9387 0x32da739ccab0799 0x378c3dd4cb7883e))) (q (q (w 0xfac21b8d5b14fe 0x3a061f58cc29cfb 0x2bc429bc5370d5d 0x6442e84af1883e) (w 0x3a0e08e89c30376 0xfe61bb83d107f1 0xae25e9cd5117a5 0x32622bac5150aea)) (q (w 0x106c4294c9980a6 0xd3c07c4e8b883a 0x28be51781869d1b 0x26c1978aaf13c9) (w 0xcbe1ea83771646 0x276a235c46b029d 0xddc73c4aaf8bd2 0x2c3c0108a429cf3))))) (q (q (q (q (w 0x2cfc2ff87cc9d1f 0xa543e645ff8e22 0x17ec5578c949d23 0x362557c4b104f2) (w 0x22aa06cc57b0cf2 0xd2c1a3888d1502 0x325633985f28cf3 0x32fe2da857b197d)) (q (w 0x2d5a737c25b1cdd 0xecc1da8291051e 0x23bc20e8864851f 0x2c00287ce8523) (w 0x3a5607e83949d27 0x1b2440682490719 0x3fc12c83949d2f 0x17e274cce97072b))) (q (q (w 0x2efc4284ce599ca 0x364e6c98b0e9d37 0x3a6a706c59f1c19 0x21b274dce8b06f2) (w 0x333441188ab1586 0xaea561ce8b06f2 0x1b2a1d6c3ad19e6 0x1434676849f19f6)) (q (w 0x13dc3654e9d8b3e 0x1a9c5c78c3f0d2a 0x13de3f1898b0d46 0x2d0c4b18d5f11b9) (w 0x370c32e80b0971f 0x13dc2cf8e9d00fa 0x1c0c3738779027a 0x1d8c3b087650ece)))) (q (q (q (w 0xff45b583ad08aa 0x3d40738e8b06f2 0x1e8c3b9834900a2 0x1cbc3b787e30eda) (w 0x2b0c74d8c470ee2 0x1f622180e1013e 0xa344c385bf1235 0xedc4ef82a70512)) (q (w 0x2b3446842a78752 0x1d0c404885d1136 0x383415384550ec2 0x198c34a840d0816) (w 0x56429486a315b6 0x1f8c03e85670ac6 0x311c3b6876f1336 0x22404f8ac31d36))) (q (q (w 0xde41fe844302aa 0x3d407380e11d16 0x33345df886c80fb 0xcea044ce8b06f2) (w 0x2b14489415987fa 0x28146258c49054f 0x1e8c3eb8cfb09ef 0x14340ac848b0eda)) (q (w 0x56622186f30f66 0x1c1456287a30cd1 0x56460f8829102e 0x2d0c48b41598886) (w 0x33ec6008a050ff6 0x2b1440945bf86f2 0x16fc32ec829102e 0x38422181590d0a)))))) (q (q (q (q (q (w 0x2d0c31d8c3a82b3 0x3a2c0ac45bf8ff6 0x110c07080891d36 0xcea0acce0d00fa) (w 0x1ddc36e848b183e 0x3a6c1fe81590fda 0x56622180e10112 0x2c244108c9b1001)) (q (w 0x1a5470685be8ec3 0x3a2c1bc86a30d4e 0x1d9e1a5848a8b7f 0x14a42df87ed0eee) (w 0xff403e876102b2 0x3840448e9b1d16 0xe741d0407d8886 0x56674583791936))) (q (q (w 0x5660ac8e7911c1 0x110c070807d089a 0xe767068cba80fb 0x14a66118999188d) (w 0x378c63a8d5b10a5 0x22469e8ca707d6 0x383444f40899d16 0x262c3f1870919f6)) (q (w 0xd2c245876f0ee2 0x306450245bf8a52 0x2242df8e9a8ec3 0x5822dfc07d0886) (w 0x1dc4384872f075a 0xd2662380510692 0x13da1d6c17f159d 0x1dbc3f18cfb1c1a)))) (q (q (q (w 0xde41a4834b0916 0x22474d807d1d16 0x110c2df85630cba 0x167c32186a68693) (w 0x255a27bcd35140a 0x34f23bcce8b0f5e 0xd262df83491a4a 0x31c44a8d7910ad)) (q (w 0x584095813d13ca 0x14438187710e12 0x2c243b18d3d188e 0x19741a4845502b2) (w 0x1f41fe85bf0ac6 0x4f622180891d36 0x20945428abd10ad 0x1c243b887668693))) (q (q (w 0x18943bc45bf82c6 0xd26745834904fe 0xd24381c9ad115d 0x56469e85bf0ac6) (w 0x3a6c09e844d03a2 0x1f6221807d0112 0x29a209ec3491129 0x36ac067802f0462)) (q (w 0xf544f28825078a 0x38469e8b35027a 0x1c240448e9b02b2 0xc5c225848b0ee2) (w 0x3a2c1bc844300fa 0x1c2c3368c5080fb 0x5427f807a8113 0x1c6c0b481af0156))))) (q (q (q (q (w 0x1a9c5ad87a10dba 0xec2d180f1138e 0x13e403d413d8112 0x6bc29980ab002a) (w 0x1b7438d86db02d2 0x3c409e87ed0fce 0x56044803b0b46 0x262c3f18b5b138d)) (q (w 0x3c400a848b0ede 0x106c5a140158b46 0x383431d87fb1876 0x1a9c2268379069e) (w 0x1f44e386950b46 0x48c1338df080f7 0x22620d8acf01a2 0x48e4558a0f10e5))) (q (q (w 0x1a9c03d86330111 0x674221852502aa 0x157c09183350b46 0x6b203dc07d002a) (w 0x1ec3f6871b075a 0x168c07884430246 0xcec03e80150abe 0x1f400a85630cba)) (q (w 0x1ee226844307fa 0x6b40bf8acf0e05 0x162044c5a30e2e 0x22c0e881610036) (w 0x1e243b286e308aa 0x1b6c298849d0d96 0x38340bf81ad0e32 0xff42218123159e)))) (q (q (q (w 0x1a541a585a301e2 0x159c2af89c70cda 0x1dbc245807b0e0e 0x3c400a85630112) (w 0x2c2200dc44300fa 0x6b40d781cd014a 0x1ec00d87ed0e36 0x1974044876f0916)) (q (w 0x3c422180150ac6 0x561fe807d0b46 0x3c44c58b9f0111 0xc5c245401b8b46) (w 0x1f400d876f002a 0x6e1a380158886 0x19fa02ccb01110d 0x191c353407b8b32))) (q (q (w 0x256c6d588da80fb 0x239404b89708113 0x29656288d8812f 0x2342091cac512a1) (w 0x115209ec91b13ca 0x324a045c08d0116 0x2efa0d7c59f0c8e 0x1af44a841cd883a)) (q (w 0x3841d2423192b6 0xbc401c824302d2 0xde420582cf05e6 0x21c4562886682d3) (w 0x99e1fe841d0522 0x25c2118c6890461 0x8c61188891141e 0x33c405386610ca2))))))) (q (q (q (q (q (q (w 0x112c22681690abe 0x1dcc37e87710e12 0xbcc178801d0cba 0x110c133840b059e) (w 0x122c3b7873d06f2 0x246c5488912814f 0x1da4045807882d3 0x5a43c7808b8dd6)) (q (w 0x741fe80a70112 0x102c16782f305e2 0x1cf41bc844304ce 0x2472053c48b0ede) (w 0x11520b4c915054e 0x1bd461981d1011a 0x1bac3b489f501ce 0x9140b4878f130e))) (q (q (w 0xbcc178801d014e 0x1034205817f059e 0xff4221865d04ce 0x1cf43b8876d06f2) (w 0x1d0a053c48b0ede 0x14345c687b1093e 0x158c22687d7026e 0x1e3c00e808a854f)) (q (w 0xb3c09e82f305e2 0x110c206840b01ae 0x2b8a045c37907fa 0x279409586b90b7a) (w 0x1074438885710da 0x15142b182a70116 0x1a84337866d014e 0x18e40d786411b86)))) (q (q (q (w 0x1dbc3d1873d0fc6 0x55400d848b0eda 0x324a053c0150886 0x168c00a801b0c82) (w 0x135c2804015814e 0x6e046831f0cc2 0x29e046831f1c2d 0x1ae20d7ccab0789)) (q (w 0x74178433b8b2e 0x27d439286c905e6 0x1a9a1a4c7e10fda 0xd261a486391b02) (w 0xedc2af81570a65 0x198428386030462 0x13b42cf84f309f2 0xbcc1788cf1044a))) (q (q (w 0x266c39286db0dfa 0x1f843f687e70fd2 0x4320808f0f92 0x38343a1400186e6) (w 0x88c5e880010c72 0x102c0bf82cf0692 0xde41338169081a 0x2b4c32e864105da)) (q (w 0x7e40f8865d186a 0x19a46ce400183ea 0x7c43f087a30fae 0x158c2a2844b03f2) (w 0x3d467842318d0a 0xb3c44f8b1305e6 0x1b743ac87251316 0x10743d487a50816))))) (q (q (q (q (w 0x1a8458282a70cde 0x190411886391c1a 0x112c00085630d0a 0x7e40f883790886) (w 0x600a81f508fa 0x98c34a85e30c61 0x1e4c05386230d86 0x1ba437286e70e56)) (q (w 0x198400e84f300f2 0x1c9437e82f305e2 0x19043f087ed0fd2 0x1e2131c31b063e) (w 0xa9e17982f1003a 0x3d44c38cf3045d 0x14ba1d6c0e101ce 0x6c05383ad0ace))) (q (q (w 0x1cfc39e86db0f96 0x1e4c37282a70e76 0x1b0c337866b0cda 0x18e470686a10e86) (w 0x2c2418e831b04c6 0xe2432e826702d2 0x110c320837907fa 0x1e2c6ad801084c7)) (q (w 0x1fdc20e87d107aa 0xdc41087f51002 0x14340ab854a806f 0x6c0538a4309a6) (w 0x1b9437387270f26 0x198400e84f300f2 0x1b6c37e82f305e2 0x1f9c3f487a30e4a)))) (q (q (q (w 0x145432087e10fda 0x7618d831f0ac6 0x152433084d3014d 0x1cec39e87a30f96) (w 0x1e443d982a70a1a 0x1e3c36186cb0dd6 0x11aa053c31b063e 0x234409e841d0fa2)) (q (w 0x38346e180a710ba 0xdc584801d0c72 0x98c2a285150ac6 0x110c0aa80010c82) (w 0x7e40f881f507fa 0x2c42000c01508fa 0x1cec3a0822f0fd2 0xdcc122828905e2))) (q (q (w 0x5fc1678c650692 0x99c0b4840d0816 0x1b44377865d06f2 0xb6a01bc65d0da6) (w 0x167c1db82a70512 0x18e435086a70cde 0x1ea43ac87250c82 0x1cdc372850d0fae)) (q (w 0x1bcc04786d90f66 0x1fd2117c685026e 0x8c41178263839a 0xff4221844b006e) (w 0x7e40f881f506f2 0xde000801508fa 0x29409183d5035d 0x10342058089012e)))))) (q (q (q (q (q (w 0xbb41bc844304ce 0x6be1bc8262814b 0x4c45218c4f02c9 0x1ba43be86c901ce) (w 0x14aa03cc56300f2 0x1e4117c59f09f2 0xbc41298251048a 0x1b7439286db05e6)) (q (w 0x158c28a87ed0fce 0x133c12884ae80f3 0x56c52182bb0be2 0x1b6c2a6854902ae) (w 0x1cfc28687a30e5e 0x22c3d8877d0e76 0x1a9c2cf87430f12 0x145403c86391b86))) (q (q (w 0x2c2418d831d0ac6 0x35c09e83fd035e 0x5542a28379081a 0x1e605286410886) (w 0xf1406b8cab0825 0x215c43683d513ca 0x2942a28079083a 0x5541768001006e)) (q (w 0x7d41bc844308f6 0x5423e81f903e2 0x1f4457c80108003 0xde43388191882) (w 0x1e656e8379158a 0x26b403c8bbf10c9 0x21c203cc3791d16 0x3a2c1bc8079177e)))) (q (q (q (w 0x2b1406b89e480f3 0x56404480971a7a 0x3a2c205840d0752 0x2efc429408986f2) (w 0xda045ce8b06f2 0x3a2c0458add1cc6 0x110c00a81f50002 0x4645a1403786f2)) (q (w 0x2b743e887790f4e 0x2474457887109ee 0x112c11880371052 0x3a2c0fc81f106f2) (w 0x540fa800100f2 0x34469640378886 0x22401b8159112a 0x5540008e8b081a))) (q (q (w 0x7d41bc844308f6 0x167c03e4001802a 0x244c4098a04802b 0x31cc5db8010806f) (w 0x46457c40798232 0x2262ca867e80fb 0x336a000c6bf0001 0x3c42d18d630cc6)) (q (w 0x14542b18e2f10c2 0x14142818ac51266 0x435f8935127a 0x366c1d340018886) (w 0x22343c68bdf07a2 0xb4c68987608117 0x8bc153409785aa 0x2b4c373809705e6))))) (q (q (q (q (w 0x1b6c3f6872503f2 0x29634b86a10fce 0x19041a386a113e6 0x2b144a885150ac6) (w 0x208448d86971156 0xe9a08cc19d1272 0x22c13883d1020e 0x22e219819d111a)) (q (w 0x2d0c07085291409 0x1a6c6e7863f0c6a 0x4f649c88211236 0x2e3c2f3827f1ac1) (w 0x187c312896912c6 0x4f435087e70db6 0x2b144a885630116 0x1a5c0aa81190866))) (q (q (w 0x674470837711ce 0x2e7c1ff408b92b6 0x31542d187e70db6 0x239c045886d01e2) (w 0x18a460388d28117 0x2f5c46d411990ee 0x110c0acc445027b 0x1ae42a98a1082b7)) (q (w 0x9dc63741af93ca 0x2edc3c5801100f2 0x1e60ce83d506ee 0x110c0ad89a30115) (w 0x239c2228449088e 0x259a045c6bf0002 0x24bc6bb82790c32 0x387467e807912da)))) (q (q (q (w 0x23941bb897107aa 0x1b4463280a480f3 0x24bc02b89a916d6 0x24f44148a110b0e) (w 0x158c28a879b123a 0x22bc03c8891067e 0x158c3cd88711a9a 0x239c5a889550a2a)) (q (w 0xf544f2812b1056 0x257c472837712e2 0x1124222808b1baa 0x110c23d88e7088e) (w 0x32ec62240018002 0x33ec7068079940a 0x140c67689328117 0x56e2b88d18814b))) (q (q (w 0x1e8c3eb8ce9117d 0x8be3f6874f0fc2 0x8c63a287a30fad 0x375a128ce251109) (w 0x33a42b18253826e 0x24cc01b426381ee 0x33a40fc8a92806f 0x22fc49980371756)) (q (w 0xde35f865d02d2 0x2eac133cad30915 0x22ec3ff88b70e86 0x1ea43bb874f19d2) (w 0x383435080370fae 0x1ae42de822f19f6 0x1e201bc6bf158a 0x1afc67d8b750b3e)))))))) (q (q (q (q (q (q (q (w 0x112c2268036863f 0x1dba01bc0010886 0xd2637c848b0316 0x167c07b81f9069e) (w 0x33021d6c6bf16ea 0xd220e8c1c903a2 0x1afc5ba859f01ee 0x1d3c3398c028693)) (q (w 0x18d43f087ed0c62 0x364c52143ff99f6 0x1f9c3a786db1806 0x237a209c0f70fda) (w 0x1f0c01782b5104e 0x12ac3e881c10f4a 0x234c2108add0102 0x18cc3208c07112a))) (q (q (w 0x104c38686a111ba 0x2744bd83ff0f12 0x74458483110636 0x215c2ce859f075a) (w 0x14542b18d6516ea 0x23642de85cb0ca2 0x3dc56286b90d6e 0x23444008803003e)) (q (w 0xdc45888e111aa 0x1afc47380010886 0x1ddc3a18266806f 0x8bc3d48e0d1976) (w 0x158c09b85bd15c6 0x22dc56288bf0d72 0x99e35f88bb0ffe 0x3dc34a83ad113d)))) (q (q (q (w 0xad60aa85250942 0xad42828ac50149 0x1afc03c42b58cc6 0x5a461580798d2a) (w 0x30f470682b50ac6 0x2cac4d887710fce 0x1d344c1899b0f46 0x11341338ce90e8a)) (q (w 0x1afc00084430896 0x5a634a86630cde 0x1b0c65d87910035 0x38340e8869d056a) (w 0x1f9c2b18a43173e 0x1e8c59589b10dfa 0x1d2c4c188d90b7a 0x2b1435c87450e9a))) (q (q (w 0x234440080f71806 0x110c0b488b111aa 0x198c33786bf0002 0xde01b86950cda) (w 0x31220b4c0011182 0x33ec7068cbb188a 0x205c4c187710fce 0x5a46748935122a)) (q (w 0x236c226844b0d7e 0xde2218159006e 0x26c43f381f11ca5 0x4ac3a6898302c6) (w 0x144c33a855d1806 0x5a65ba859f01ee 0x32ea133c1c91bc1 0x1f9c04542b58fce))))) (q (q (q (q (w 0xae44c1808b8ee2 0x20442cc8d9887ff 0xffe1ff8b0888ab 0x29a235c1d503a1) (w 0x76320801d19f6 0x2fe2053c3ad07fd 0x158c2a2866912d6 0x127c66c84a087ff)) (q (w 0x141405244af803e 0x208449c808a899f 0x204c499808a89a7 0x13b673188c089af) (w 0x28d458744f38002 0x2c2227bc24f1bd6 0x2bd443344ff84ce 0x252c5ba859d0b46))) (q (q (w 0x1afc73184f311ce 0x7c40fc8ce68a03 0x3dc30584f70a07 0x221a294c6bf0c82) (w 0x38340c5452b8d1e 0x2a1c3b782550fc6 0x14be1a586bf0916 0x22942978da91329)) (q (w 0x14042af852b0a52 0xea422188e706fe 0x205c48a893501ee 0x398c01b84f312b6) (w 0x22e35f808a8a03 0x112415c852b9306 0x205c280854b888e 0x398c2798935122a)))) (q (q (q (w 0x103421082e48a03 0x1e2c1b280d71022 0x154e1bf815507be 0x221c2948da91149) (w 0xc442d188670aa6 0xdfc35f80a716ea 0x15141d4844311e2 0x11ac40b8915126a)) (q (w 0x140428a856301ee 0xdc279895b003e 0x1f9c18f40379cc6 0x111c15c89830ee2) (w 0x245440b846b006e 0x13cc00f80f7126a 0x398c28085150ac6 0x11342958ce8806f))) (q (q (w 0x24f441488e50896 0xdc00088cb123a 0xc7e6d488ae8623 0x21c434788910a52) (w 0xdfc6ea8b750b46 0x24f441483110752 0x11ec47c89710ae2 0x4465895f0886)) (q (w 0x36a443844f3806e 0x14a429788af03ea 0xea41bf8cfd1122 0x13cc2b3892f0622) (w 0x247449e882912aa 0x23e44b8895f01ee 0xdc22180011196 0x14340fc8b9c8623)))))) (q (q (q (q (q (w 0x1e8c59587d702c6 0x33a409b87450e9a 0x11ac49e88290896 0x7c07b85150ac6) (w 0x13ce00080371196 0xc5c2b185150039 0xc5c4388349063e 0x2dd4053859f0b46)) (q (w 0x23941bf8dd5075a 0x14542b1846b09e6 0x247449e88290622 0x11ec47c80f7003e) (w 0xdc22180011196 0x24f4465891d0a96 0x600080371052 0x110c5628cb712a5))) (q (q (w 0x110c724401d8002 0x7600e80379296 0x110c00e8cff11dd 0x22fc56288c0803b) (w 0x256a00ec443003a 0x2b1446d40a7835e 0x110c2228ac5014e 0x742218ac51182)) (q (w 0x23644d18950814f 0x7422280a7117e 0x2b840e6886e803b 0x16f43eb87a90dba) (w 0x4dc2b184430d72 0x422288f706f2 0x25ba053c00111c6 0x7405380011346)))) (q (q (q (w 0x2ac200ec0011192 0x8f404440a78b66 0x6be19882a90113 0x236a0e6c4351465) (w 0x165c6ae423d9cc6 0xc440ac88e68623 0x288a0acc4430d72 0x5660ac84431346)) (q (w 0x13b2188c58f0d5d 0xf3200ec01d02b2 0x39ca0acc6b9035e 0xda45fe41af81ae) (w 0x33a43a287a31336 0x45eb895c863f 0x110c51143318886 0xde73180368693))) (q (q (w 0x16f466081370279 0x7c2b184430d72 0xdc00e80f70a2a 0x2f443048454827b) (w 0xf7c044842302b2 0xdfc1b28e610622 0x1b82044c6b90d6e 0x1b3a055c0ab067e)) (q (w 0xbcc17a82d304b6 0x10ec0ce80390156 0x2ae1c4847b05da 0x308c3248d67007d) (w 0x2f5c6808887114a 0x1aac26886330156 0x2945218c190d5e 0x26c43a0859d0a92))))) (q (q (q (q (w 0x32b45b487a31656 0x1d143a6874b16ee 0x239c22382b906d6 0x4ac098813d0112) (w 0x7441ff85451982 0x145425780f7003e 0x110c19886b90b7a 0x7401b85630692)) (q (w 0x8f201fc1550a4a 0x29600e8037063e 0x20440a7800f17a1 0xc4406b81e50846) (w 0x22635c86b70112 0x1674027cd01009d 0x224473836b16ee 0xfc0f58481014a))) (q (q (w 0x3dc000852502aa 0xd242218331003a 0xdc2b185150a8a 0x395c01bc971003b) (w 0x13fa01fc01d12aa 0xc6c3a680511656 0x1dc27b8b0f1696 0x247449e8829049e)) (q (w 0x6b203bc0f7003a 0x2dda052c1f501e2 0x23e407b813d86d6 0x10dc212859d1196) (w 0x744b986ad0d56 0xfc2b185150002 0x38dc0f5804e82b3 0xdac000852502aa)))) (q (q (q (w 0x7447c844511ca 0x2ac1698c98809f 0x58c01c813105e6 0x120423f8b69195a) (w 0x1d045978c19009e 0x1d343a58b2b1362 0x22bc22382b906d6 0x109421c86a911f2)) (q (w 0x9b407b846b19be 0x24f441480a71196 0x14540008973123a 0x18cc01b803f0ac6) (w 0xe600e887102b2 0x2b84383898b173d 0x111447289e50256 0x25cc221841f11f2))) (q (q (w 0xfc2b1801d0002 0x13e01c80f1006e 0x22bc1ef824f1121 0x2c3c09589c5078e) (w 0xdac3a78ae111f2 0x23943d0870706ce 0x98c6de877f16ee 0x1aac2ce804f1196)) (q (w 0x744b984430d5a 0xfc2b185150002 0xe407881f5006e 0x20944248c9a809f) (w 0x23e422288e513ca 0x14940aa895f196e 0x400e89730886 0x2ae01c819d006e))))))) (q (q (q (q (q (q (w 0x23e422289a311c9 0x744b980ab083e 0x292055c0370002 0xdac38d88f918b6) (w 0x36f45bb87a106ce 0x25cc22186af0b3a 0xfc2b185150002 0x2ac465803901e2)) (q (w 0x34044484159803a 0x7460fa860b035b 0x7d4131856300ed 0x74423f81ad007e) (w 0x25cc47c8423115e 0x13c31980370002 0x232c13188e501e2 0xfc01c81f50156))) (q (q (w 0x224203bc159003a 0x15d44978cfd0c4a 0x10ec324895f12ce 0x23940ac807707fa) (w 0x13c05588cb04c6 0x400e897308f6 0x7d40ce8037007e 0x541a240018072)) (q (w 0xde714886c803b 0x22ac69e8daf0749 0x198201cc86d06f2 0x1f8c37e86a70b42) (w 0x1904242876f0ee6 0x1ad43288039068e 0x21b441185c712f6 0x1afc000895b12a2)))) (q (q (q (w 0x38aa01fc46f12de 0x4cc742404f8b8e 0x239c01f803680ef 0x72c0738162806f) (w 0x1a8435184fb1902 0x1dc43ad87e30e12 0x4243876d0ede 0x41c5b2403f8d2e)) (q (w 0xc1c0418dff18da 0x61404b88ab0616 0xb3c18986ef0e1e 0x1d6c36d84050806) (w 0x24e434b87e10fce 0xcd443688211236 0x246c49c8001073a 0xc641dc40ab9042))) (q (q (w 0x18ac2cf8a050396 0x1d6c3f184030d46 0x2c5c3b6876f1336 0x5661b88697090a) (w 0x31b43e682971ba1 0x22341388bc718e2 0x25c45586570696 0xc4c377870f030a)) (q (w 0x1b6c2028403059e 0x1a843f087e70eb6 0x56419a80ab0c66 0xff4000803f03f2) (w 0x246c49c83710d2e 0x21b42e386b51042 0x157c2d685d8807f 0x70c0f081e3007e))))) (q (q (q (q (w 0x1ad4199847712f6 0x208c43689510b8e 0x35ea01fc3fd08f6 0xfc47040978a3e) (w 0x256c01b81230d7e 0x1b341ce403792de 0x43b687e1090a 0x7c400e8038807f)) (q (w 0x1f8c243848503d6 0x43d487a50eee 0x2ae410891b1272 0x12140f883151b39) (w 0x266c3bb83b9090e 0x4dc00087e10fda 0x27c41089391c06 0x12140f8801c82b3))) (q (q (w 0x266c3f1876d090e 0x5643378b4f0ea6 0x11bc563897b0072 0x405587d7177e) (w 0x208448d89391046 0x256c473837910da 0x167c0fc8a04803b 0x121436683130c5e)) (q (w 0x1db420186a3090e 0x1d4c4cd87010fc6 0x1a5c1b88b4f0df6 0x246c41088e1003a) (w 0xdc28a80011272 0xde1bc8da8803b 0x14343d88d131835 0xe60e7862f045a)))) (q (q (q (w 0x764b786bf0039 0x2ae44683d11495 0x176c04080c3061d 0x373c2ce88ab04fe) (w 0x1a8435186330c82 0xd2c242876f0fc6 0x11cc23a869712f6 0xddc720812311ce)) (q (w 0x171c43680ab1046 0x56600e800112a2 0x11b401b81af0819 0x30ba01bc3770ffa) (w 0x3844028a430bd2 0x373c455827f171e 0x1a8438686330c82 0x12143b7898b0fc6))) (q (q (w 0x1a5c43680010696 0x5642a2803711ce 0xddc1d4815512b6 0x1afc00e886d0156) (w 0x26ac350401d92de 0xd1c3208b14806f 0x1a5c21988ab0d7e 0x4436841d11ce)) (q (w 0x35a200ec01d12de 0x72055c88507d6 0x2ac02c81599522 0x2c6c46d40ab803a) (w 0x2c6c45141ad9886 0x239c0d6815911b2 0x2ae055841d0866 0x266c3f18d11169d)))))) (q (q (q (q (q (w 0x1904242876d0ede 0x21aa0d6c6bf068e 0x267c43b81ad0b86 0x1b7c01f41af8002) (w 0x21f444083710d7e 0x239c4cf88770fee 0xfe02c8001035e 0x100c20286690071)) (q (w 0x128c380898b0dfe 0x1bec3a987570a0a 0x4dc1b883b518f6 0xe62b185150a8a) (w 0x1a5c4cf88770792 0x151401f841d11ce 0x268c00e80010156 0x564433403f803a))) (q (q (w 0xe202cc03f10ca 0x329c47380398d2e 0x16434281ad10a6 0x74428800110ae) (w 0x11b41e2403f807e 0x744d1803e80b3 0x1f44237897a807f 0x1f43db81070f3e)) (q (w 0x2ae1bc8815157a 0x19bc1d980770769 0x27c3508dc3054e 0x2efc4518ac70c82) (w 0x21e414883790156 0x1b0c37288151026 0x1de489893319f6 0x25344a78c07152d)))) (q (q (q (w 0x1a5c1b8870d163a 0x1cf43f18e0d00ee 0x12143b6876f1336 0x56446c86bf0696) (w 0xabc00e80010a4a 0xdcc4c34077807e 0x18a470f40ab86ea 0x1dc0d7c94b02b3)) (q (w 0x219a03bc03f003a 0x1dc0e1c8651522 0x3d44c94077803a 0x7460d687b4839f) (w 0x37cc4cd876d1991 0x74609b841d03a2 0x73a01cc6850071 0x133c24f816506ea))) (q (q (w 0x27ac3848b4f0772 0x1db43b8899b0f46 0x33e40f881f91992 0x1a142b185450002) (w 0x15c35f81cf826e 0x27ac5098c5883c7 0x1db402580511336 0x202c35f8cc9039e)) (q (w 0x158c0f1890f123e 0x301c30080010d0a 0x401c887903a2 0xfc157801d0232) (w 0x167456d404b80ee 0x31040088b4f0442 0x2af403e899b0fc6 0x1074452876d0ede))))) (q (q (q (q (w 0x1afc0d68cc906f2 0x55401c881910f2 0x12c46d800108f6 0x12e03b803f003a) (w 0x1d0c3648ad3184d 0xdd41b9828b0f12 0x2d3c1dc8cfb1c1a 0x1dc44cd87e30e12)) (q (w 0x1afc664876d0ede 0x1fd44308857026e 0x1dc2b1804b10ba 0xaa201fc03f0002) (w 0x268c01f404b865e 0xd04447403f803a 0x24b2028c99f180e 0x1444ae4077980e))) (q (q (w 0xa3a00ec03f003a 0x2da44cd8053009a 0x237a01fc3690e8a 0x2382028c8c51b46) (w 0x134a029c8c71b46 0x23846748af71306 0x238203ec8c71236 0x1f208cc8c719d2)) (q (w 0x27a44c181330ee2 0x446388e10232 0x345445f407d8d7e 0x1e8c67488b9118a) (w 0x4663b7897d0eda 0x73e04586bf15ed 0x33e43b684d513d5 0x1afc2b38001090e)))) (q (q (q (w 0x8ba0e8c685026e 0x1b441ce87b90a1a 0x1afc0008af7090a 0x33ec7068d1e83c7) (w 0x1dbc3d187e30fae 0x7440fc81e30eda 0x383405541d18d7e 0x266c3f18b4f19f6)) (q (w 0x33e43b6876f009a 0x4dc0e881f1090e 0x159c35f8a91117e 0x22ec3ff88b71172) (w 0x2bdc26b40ab8002 0x260c3b889130d7e 0x27a46748da30266 0x1b4a055c0010156))) (q (q (w 0x7c419e839d0826 0xeb43b78487090a 0x23642b386bf0956 0x234440088d511a6) (w 0x454880ab1162 0x260c3b881ce8157 0x205c4f48ce90266 0x236c4608915126a)) (q (w 0x301c05541cf8002 0x7403e81cf0157 0x2cbc6c98c0280fb 0x5a461a874f0db6) (w 0xcf43f687e70e0e 0x25441ce85c70956 0x7c424289391042 0x435f848703f2))))))))) (q (q (q (q (q (q (q (q (w 0x104c61a41698ace 0x24e419e839d039f 0x3dc1ff81f10d7e 0x24ac0b481d1803e) (w 0x13240008487090a 0x62a0b4c91b0d7e 0x328c5fc80211272 0x2c3c3b887090ace)) (q (w 0x1dbc6df859f12fa 0x5a449581e381ee 0x5a635f88c71236 0x15aa0f2c21108e9) (w 0x8a436488e70026 0x34147198c030572 0x22ac2698c351306 0x12144ba81f1067a))) (q (q (w 0x246c49c8001090e 0x15ac4d642219042 0x62c236801304b2 0x2c3c15c8e0d11ce) (w 0x8843b7897d0fc6 0x25442e3856f0292 0x208448d893901ee 0x121c0e884848293)) (q (w 0x74648d86bf0002 0x25f44c58e8f0315 0x2dd42cf81d10ede 0x208443681490ac6) (w 0x3dc35f89391236 0x5a60b488c70293 0x223465d829d06d9 0x33242cf81f1067a)))) (q (q (q (w 0x78c5ba8487090a 0x20840a4892b0ace 0x180400089391236 0x5260b488c70d7e) (w 0x5a65a88571077d 0x7466808bd910e9 0x32ea0f1c6231185 0x332444241cf839e)) (q (w 0x8a6664887e8443 0x8b634585e71d11 0xcf4440887d039d 0x2f6c11083ff1992) (w 0x159c5ba859d0b3e 0x121468080f7003e 0x424381f103d6 0x74400082290d7e))) (q (q (w 0x73e0a48c071a02 0x25f415c86f110f1 0x5240e881cf0ede 0x1ae20a4c07d003a) (w 0x38d459741cf8b9e 0x252c33a8d9300aa 0x260c36d84131806 0xf7c1ce808b186a)) (q (w 0x121444381f1067a 0x24540008cc9090e 0x15635f8817126a 0x221c597855f0d1d) (w 0x19d40c582550042 0x1f8c5878c031c1a 0x1543b7897d1316 0x245449a88170d7e))))) (q (q (q (q (w 0x5244ad88c101ee 0x25ba010c01d00fa 0x238c6d189531522 0x223a02ac8c90002) (w 0x1dc4b78d010c52 0x844ae805512de 0x301c42f401d803a 0x267c42886290043)) (q (w 0x74559886d1566 0x1de053801c80ab 0x27aa03ec1db08ed 0x1dc433408b8d0a) (w 0x2624288405580aa 0x29e35c80778bb6 0x31ec5af85bd03d6 0x11ec5488c07117e))) (q (q (w 0x22cc45883710002 0x2ad45d18347118e 0x7442a88a90b72 0x744463414980aa) (w 0x15446080550292 0x171c616807680ab 0x14c4a84077958a 0xda41b588cc80a7)) (q (w 0x62e19984768293 0x171c03b81db0d6a 0x76c2ed4077958a 0x2624199851108ee) (w 0x301c2e18bd70d6a 0x16e4454807700a6 0x7461c4800108f6 0x62a110c62312ad)))) (q (q (q (w 0x17342cd86b9031e 0x62e55d8b6d0a3e 0x62c0c7cda31295 0x744000847b11b6) (w 0x368c0e1418b8b66 0x40c5885710da 0x24620c5c055003a 0x18bc60b41c38d32)) (q (w 0x7460e187bd0806 0x2b145ed804703c9 0x7420f2c5b902d2 0x279c04b41d1899e) (w 0x171c2ec855f0386 0x246c49c85b90d36 0xb54168889e812f 0x158c60c81c30806))) (q (q (w 0x7e404b89510a2a 0xd1c24181eb03e2 0x445589391236 0x169c5bb40978d36) (w 0x1bcc38987ad030a 0x70c201840505a2 0x7c40fc8d2506d6 0x228c6aa81858906)) (q (w 0x11ec40989331226 0x3dc00e869b0002 0x1d344d887450eb6 0x15415c89830ee2) (w 0x306425081d08387 0x70c28a8563173e 0x26c43b8809703ca 0x260c3ad87a31656)))))) (q (q (q (q (q (w 0xae41b587450e9a 0x2ad4454843911ce 0x1a6c000852502aa 0x15407b801f003a) (w 0x3042ea40978316 0x2f6c02381c388ea 0x5a456285c70ae2 0x226236808883a3)) (q (w 0x21a44d88c370041 0x10ec15c86490e9a 0x744432808910b2 0x11ec0aa86af0d56) (w 0x21b42d580f70712 0x62c02a801d012e 0x3dc1a381848043 0x1d344d887450eb6))) (q (q (w 0x1dc440b8935122a 0x25e00082b91306 0x21e404b83af1149 0x7434d8e2312b6) (w 0x219c010818b00aa 0x51c243401d8042 0x120c4cc8c7e8043 0x166c20386ae80ab)) (q (w 0x1da04bc5ab0a3e 0x1c540c441478b56 0x2947068133025e 0x266c38b87e3076a) (w 0x19bc33186950d2e 0x121c010876d0ede 0x246c4b785a30d7e 0x7d400088e11272)))) (q (q (q (w 0x11ec04b8146814b 0x740528ac50b8e 0x107c6ac8b9e812f 0x1c1c473812f9316) (w 0x1a143a88ae106e2 0x14c4a88563026e 0x25c078800111c2 0x361a029c01d014a)) (q (w 0xddc21d40978b86 0x29614e8e4d1cc2 0x2944c6837703bd 0xc9405c82ca814b) (w 0x2e7c2368122828f 0x1dbc34b898b11ce 0x168c35f84870042 0x3c40fa800112de))) (q (q (w 0x25e04b8052830b 0x2da4180829d1ced 0x231c21d888d06d6 0x11ec19a86790696) (w 0x239c07881f5033a 0x12d426d83608313 0x143c59f85fb0baa 0x31fc33f892b0a46)) (q (w 0x294326888d0bce 0x231c0958377086a 0x25f438482b915c2 0x624241876f0ee2) (w 0x1ae4236847511ce 0x11ec35786ab0b86 0x14c0c280971046 0x400e819d03ea))))) (q (q (q (q (w 0x7402981850b56 0x24ac5ae895080a7 0x14c2af85670ac6 0x1932029c95b012e) (w 0x2a046318b411c72 0x223414e85ab0d56 0x84662876e812f 0x8635f85a3090e)) (q (w 0x3c401040a5911e 0x616000801d03ea 0x301c1a580551259 0x44cf80a5030a) (w 0x14c00e80f103ea 0x2ae0558052830b 0x23245488da312a5 0x40c280ab11c6))) (q (q (w 0x4dc3a840ab80a6 0x2bca0c2c00106e2 0x22fc491894f007e 0x3c446c89331226) (w 0x1e64461403f9cfe 0x409b8da31172 0x62e4cf80528313 0x333a0e8c61d11a5)) (q (w 0x7d409b8cc10b7a 0x1520efc51501e2 0x62c44540558696 0x253c30f88848317) (w 0x237c30f887683cb 0x161c50781e503be 0x743488e7f0316 0x694442418b80a6)))) (q (q (q (w 0x1c1c0978878834b 0x4dc3428ae1030a 0x694723812f81e2 0x267c6038a971522) (w 0x14c00e85250316 0xd1c44941858156 0x368c0c484831652 0x7440fa80010232)) (q (w 0x40fa803f00a2 0x2ac00e84c902b6 0x5540298185180e 0x1dc432f8482807f) (w 0x1465aa8af31306 0x7d400088d9117e 0x1c141438dda8233 0x4dc0c48ae1196a))) (q (q (w 0x1294652415b8002 0xaf41a386810906 0x46758cb5112a 0x120c19e8e8c8317) (w 0x4d43d087770e9e 0x62c46e8799186e 0x200446a88b111a6 0x4345815b11a2)) (q (w 0x391a09ac0f103ea 0x46409a8a970312 0x301c01f8a91098e 0x7429280ab030a) (w 0x402a403f80a6 0x268c029405583ea 0x340402940ab807e 0x1544424119807e))))))) (q (q (q (q (q (q (w 0x7426481691246 0xfc08c8c0700a6 0x3c46a2413580a6 0x21d42ba888882b7) (w 0xae461b88c282d3 0x31fc383897d1316 0x24b20b4c0f102d2 0x405280550042)) (q (w 0x3702052c0f103ea 0x61643a813d0b3a 0xd2c0c4ca170571 0x239c0c280551172) (w 0x55460380a50112 0x7d40ce800108f6 0xfc029801d01e2 0x4d428a85450156))) (q (q (w 0x46608c89610232 0x4344802117f5 0x14c00e80f103ea 0x221428b8e1a826b) (w 0x1a242b88ce5117e 0x429285ed0bce 0x2a441284185980e 0x3c40fa8135030a)) (q (w 0xfc68080ab003a 0x4d60298119180e 0xd2c12b836b1461 0x5a443f89271172) (w 0x131c04488e7045a 0x301c09a8545014a 0xfc05581191a02 0x3c40fa800102aa)))) (q (q (q (w 0x14c6928053003a 0x2960c788c0807f 0x2ae4928055110d 0x236c4a5812f12b9) (w 0x29446d41199a92 0x2fd44cf80aa814b 0x4d601f8053003a 0x4460805111b5)) (q (w 0xfc00e813503ea 0x4010811880a3 0x14c00e80f103ea 0x29401f80511a92) (w 0x14601f800100a2 0x746808bf50155 0x296028803f00a6 0x2ae02989a300a1))) (q (q (w 0x44608dcd0311 0x2574680808911ce 0x2946a480210156 0x40aa803f00a2) (w 0x14c00e80f103ea 0xed4337870c803b 0x1db43b7899b0fc6 0xfe30086568043)) (q (w 0x14600e8a9112e1 0x14e00e8e5b1121 0x74052c99f12e1 0x18a46f984c28157) (w 0x158c00081370116 0x24ba045c7811336 0x22c472862918fa 0x1f8c7068cfb0e86))))) (q (q (q (q (w 0x3754664876d0ede 0x247449e800108f6 0x2244028895512e2 0x2392045c01d0156) (w 0x154097892f18fa 0x22c4b98ab310e2 0x158c4b880ab1122 0x15600e805112aa)) (q (w 0x368c4728d0112e1 0x1444aa80551196 0x14a000c01d0002 0x744b88001180e) (w 0x3212000c01d12be 0x4dc503401d8952 0x6fc05981ba80a3 0x25ec1ac840880a7))) (q (q (w 0xcb41824055813a 0x2f1a045c083178e 0x1ada055c0831b6e 0x6da045c0ab0116) (w 0x97c55040ab832a 0x2b1c0c880528233 0x4744e18e2f0ba2 0x256c2db8823083a)) (q (w 0x4dc221812280a7 0x2cac3b88163090e 0x231c4c7874d1306 0x256c000894500a6) (w 0x2bc2b48a3e80a7 0x2514095813712a2 0x4be4ce87dc8247 0x6445264135890e)))) (q (q (q (w 0x270c12185d105e2 0xbca0b4c41d06f2 0x1cd436982db0142 0x33ec225844d0492) (w 0x39409a8b591d2e 0x25f43f18169118e 0x2dac3b780170e7a 0x14c1a386410916)) (q (w 0x246c49c882107fa 0x48c455896f128a 0x5e00088e112b6 0x261c27880730161) (w 0x9640ae80e517c2 0x33ec225844d0492 0x231c09a8b59131e 0x25f43f181690d4e))) (q (q (w 0x122c3b787730e7a 0x48c00b83470c82 0x22ac470896f12b6 0x24e448d888d128a) (w 0x263a00bc0011042 0x25fc541405384a6 0xde41f58a7f020a 0x187466a4073883a)) (q (w 0x13c449f8661035a 0x261c3e28a911242 0x3cc1248e97180e 0x263c5ac8cfb01ca) (w 0x1dcc4be87e30dfa 0x19042458c930ede 0x251c4a088bd1aa6 0x24c440789111142)))))) (q (q (q (q (q (w 0x141a050c00108f6 0x198422583b70c0a 0x1f1427881ad026e 0x23ac36489871296) (w 0x92412c80e101ca 0x1bf45ac898f19f6 0x1dcc4cd897d0fc6 0x122c2ce876d0ede)) (q (w 0x7c1b483471926 0x24d440b88a50c82 0x334c4ae88c1122a 0x334c46d40b18142) (w 0x2c40aec8d7020b 0x221a0b4c00100e6 0x626441818599a6 0x5e000801702d2))) (q (q (w 0x254405785690a79 0x231c4cd811d169e 0x16dc24381350eda 0x256c22283710246) (w 0x2be000894511c2 0x236c0b4cb1b1149 0x2c6c4a3418b92ba 0x334c00088a111ae)) (q (w 0x5c47380af0316 0x251a057ca7b002f 0x62e66980010d7e 0x5c0c586bf12b9) (w 0x10747414017815e 0x121419b8c34815f 0x25d20c5c76d1d2e 0x9645f0412f825e)))) (q (q (q (w 0x193c56a418f96b2 0xd2409741a581b2 0x25142db80af118e 0x22ac000812303d6) (w 0x2384446801712b6 0x2bc58d88e6815f 0x1afc470896f1156 0x25f40c540af92de)) (q (w 0x1d4c4cd80e501e6 0x62e09b8dc915da 0x22f40c58a91127d 0x4498880f1222) (w 0x63a0c5ce6319a6 0xb6a0c7cb590492 0x13f417982f5044e 0x190435386a100f2))) (q (q (w 0x1dc43f380798c72 0x63c3a589830e82 0x112c23e86ef0e66 0x24d448a81f903e2) (w 0x55c6ef41ad902e 0x23040d6812f12ea 0x1cc1fe86bf0316 0x334c45240738002)) (q (w 0x4039812f9142 0x2572039c00102ba 0x1cc0c5c94719a6 0x334c4a340738002) (w 0x22820d6c0011636 0x6b600081ad19a6 0x5740d6816912b9 0x624000807311ce))))) (q (q (q (q (w 0x5e0008017015e 0x3a5a039c2250d81 0x30d2057c38f01ca 0x5fc241840105a2) (w 0x146c2e1859b068e 0x3cc07282490d92 0x24e44108ccb16b2 0x44a281231236)) (q (w 0x1c043b68371088a 0x37243a9899b12fa 0x239c4638951088a 0x11ec71d8ab100ee) (w 0x67434d8e1911c2 0x22ac4ad8001128a 0x39f44414169802e 0x29a0c4cab10b76))) (q (q (w 0x354c5af81eb0b86 0x301c03b88e7127e 0x11ec2a889411576 0x5c0b48001033a) (w 0x6b666988c0814f 0x2f2c36382d10801 0x2d6407980e50492 0x24541b884451996)) (q (w 0x7e44be8701102e 0x37245af875303e2 0x15b44a58347026e 0x6b4222868919a6) (w 0x746669894a837f 0x29c71d81bf11cd 0x5c0b48189033a 0x40b4815d0002)))) (q (q (q (w 0x5e0008169025e 0x1efc053c7e71a15 0x90c2a084a50be6 0x19fc2f085b112c6) (w 0x258c3228001128a 0xe8c4bc869704f2 0xddc1e8811d11ce 0x44a2882313da)) (q (w 0x365c30e896882d3 0x2b140d2892b098e 0x256c000894508da 0x399426489d68313) (w 0x14642b485c71ca2 0x111c07988ec834b 0x25d44d78aef03f2 0x1ddc3a78c530916))) (q (q (w 0x1a843f087ed0eb6 0xdac35f8641068e 0x20840c488e70d2e 0x5a4463891b1272) (w 0x2ba0c4c8ab12de 0x62444640af901a 0xd1c4554189802e 0xbc418d8c34837f)) (q (w 0x1ddc392848b090a 0x19146978d050fda 0x140c24241df84b6 0x1d043b882f10916) (w 0x6fc0ef874b1306 0x246c49c88210752 0x5a4463825b0c8a 0x25bc35f83fd1156)))))))) (q (q (q (q (q (w 0x2bbc4c180a6837f 0x19140df88e70d2e 0x25bc0b488c704b6 0x22340c489631156) (w 0x365c09440a7802e 0x32fc26385c317ae 0x10dc1fc4129834a 0x2514094895a82d3)) (q (w 0x398c24141298002 0x24ac2bd8a9a8313 0xd1c0c481eb0c46 0x239c57789830ee2) (w 0x96c00089451c46 0x231c094896312b6 0x29c000894502d2 0x29e00b888d1156))) (q (q (w 0x249200bc0171a02 0x334c44141298c46 0x5c0b4c8870002 0x330c4524017814e) (w 0x37e435040a79142 0x1dbc4cd87e31b86 0x2aba0c4c4870eda 0x382c17a41a58af6)) (q (w 0x6ac3778c970d8a 0x58c4d4804d01c6 0x1cf43b6899b16d6 0x122c3b887090ede) (w 0x2bec4a8404d83ea 0x694495804d0aca 0x113422288e706f2 0x256c09181890896)))) (q (q (q (w 0x1dbc3f186a71b86 0x208435f83470916 0x251448d89391046 0x22ac0fa88e10002) (w 0x22ac436896f0c82 0x1dc435f8b3a834b 0x231c077898f1306 0x7d44b788e1034a)) (q (w 0x696455801710da 0xb6a0d5cbc31289 0x1c417a82f30496 0x1ce4225844d0da2) (w 0x370c091878f0042 0x1cf43f1895b1a6a 0x122c649876f0b4a 0x435f83471636))) (q (q (w 0x7d448d89391042 0x25bc0d289630c8a 0x5c45588e110da 0x25042b6894a80e3) (w 0x218c6698866834b 0x1afc4cf80a0837f 0x112c226804c8143 0x252c62b81370312)) (q (w 0x245449a88171412 0x370c5338cc3124a 0x122c3b787e30d4e 0x190435f81f5068e) (w 0x1afc05883eb0142 0x2c41f580a703ea 0x57435f81f50002 0x40df818b0002))))) (w 0x26c01700e2 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5704785945),(1,2150098839976533167856543420432388),(10,14020102025496744271917),(11,9408614183043804233753),(13,7464758668539825558256884598046767),(14,2048741273108432201362531124674568),(15,974901),(16,794796195459659303331744374806),(17,129659803073003585993244677),(18,7969822190145161576581),(22,125357748953229),(27,38690238463185093508186144),(28,37782141979266044318375961),(31,16040444007),(32,905319193217540233),(37,41376886852907998277196680800939212949),(38,631425589077569216715839307801),(39,1148541614467539101),(40,217903743338447538825491324948),(41,26599578012717786016718868),(42,2509093841803673842805686148230605094289309830),(44,9408681751889541742758),(45,7121271967703062683781),(53,941344691298836612),(54,900803498022609028),(57,2028404381750012643538557139468292),(59,77077323026175907593666742),(60,19084351094381691249239321684415701412461335519419027001909254),(61,15168061595),(62,7084410014100092207265),(66,465518653890705178656339263620),(68,77078356174447874430918808),(69,5172479970607491906299768809431173),(71,14942214005766452543494),(75,42041865976275978254975761738162700328),(76,1117009816449130645),(82,17047134377),(85,6936818032816577216652),(86,13577380159482920968209),(87,983017480915911197966957854724),(93,8449581680390569140357),(102,68627115124944209421714900572740681747),(107,117658147291287),(108,1031449124338835657),(111,7748456757111532191891),(124,51177326554227825285614408649511403526),(130,136903493337142),(138,41210449367518525230849456904019705956),(140,119989614136321549866778630),(141,1008923425392271509),(145,77078171598849269163040791),(146,954862087519273109),(148,15034024037),(150,614088083401095932040331993240),(151,136900741070892),(154,38688024583651132856074262),(158,27808540860944496162414612),(163,57732997049617275503648902),(164,102266795630643),(166,819742003801809042),(167,963857191877664914),(168,963870386419859607),(169,963870386419851410),(172,136904231804969),(173,12544348967910376710169),(179,1072082673599152034199323746312),(180,1121488670554390553),(182,1040449724912951449),(183,455615133428830169469295992983),(194,136903493222440),(195,11806492703663564595232),(196,316950432973709795521479311382),(199,419240837358330313181934381312629085962246),(204,842262201163104388),(210,1121519467080892500),(212,136904231542808),(213,9408956494007805591636),(214,136903493320756),(215,136904230748201),(217,77078356066362034874646680),(218,16644759742),(223,136899667329052),(225,5172571589052354908117140237459590),(229,427414925790610218493246707676404628291607),(230,139103590326445),(231,17114316959),(232,136903560699990),(238,1004400035360940166),(241,125356405760052),(246,85837127659277656353087508),(249,9408807855977038741638),(251,11806492703663765823505),(258,16711688345),(272,15302656073),(280,11400511223751936237593),(284,74960411421128766241579052),(291,119988322805682997972582406),(296,1026938376207794262),(304,1393944955633994611036657415230009262867529732),(305,3210116305033915269145),(306,55616971036922052972101768),(307,10330573032681254363156),(329,10847144907794660253733),(341,1035927981531660455),(342,4665442012832665715650458215841925),(344,130870942632534542138122281),(346,8518921542120380607984355902734342),(348,1387155418434150425),(354,69823915520289693616095378),(363,69822587350213336656715910),(375,420603628787006256175701531918310716899334),(399,9408231337492388159513),(400,102266461061291),(403,1076457628526428294),(404,869294245496037524),(412,11806492703664504168489),(413,17114316955),(420,17114791999),(422,41209982844859937989801820802660958360),(431,105564995944616),(434,1148520721666203798),(439,396363501016621075),(453,77076142272406910624071814),(458,1387155418031431685),(471,16979959965),(472,9408668240540568117401),(508,9150544430646942933161),(511,4353823461293957480455),(552,11437512782895235981337),(553,8523395679932774949014),(556,7121289991997915218074),(557,869299743993495686),(559,69823399088026170202333318),(564,842274297670394025),(570,1148522920622030982),(572,1878071421747036219),(595,74961924067654159196897412),(601,959382182840967301),(606,68916741666347340694356100),(609,179227241021511),(611,14362935495),(612,15436677319),(613,15436792007),(623,119311374540937),(631,1824016128436437058),(643,1648378493627318318),(644,136903627800660),(645,193137990638882247014594248710),(667,1139530017032077461),(669,66498890031626628634001542),(679,2474746155116704740840080767598614),(700,136903761911961),(711,17114570942),(727,16980476117),(744,1116992224732946578),(754,37726371519691933470824745679074433960165406457860),(763,999920077649633427),(767,9150648035979568783506),(771,534847829968333896031388483717),(774,136901479964825),(775,8523413684433464918181),(796,1711438235534450733),(809,139103120826522),(812,139653480726726),(818,109961363660824),(819,1116992224263086229),(827,12655015938597054988338),(832,127008962543780),(835,136903694557337),(839,136903694672041),(847,119997251088368065889673222),(856,125358553333801),(866,14499438098204019703812),(867,163418362162067680691423854596),(868,14647012050793696116740),(869,1806001729926955074),(872,15089787958356128956422),(873,14610172612439680614406),(874,93394242494713510052266004),(875,119686534126683053747314694),(877,3449173),(878,3547417),(880,193140408490553001469529890820),(886,125354526449688),(887,14462598659850004201478),(891,8707732492637753811089),(894,3481969),(895,3514711),(896,3416379),(900,3449113),(902,1711438235534573669),(904,129757741490339),(909,3547421),(910,193132549993065123368197554182),(913,3350817),(914,3547437),(916,1396149973036736550),(919,3449129),(920,11843273600171703156777),(921,3219755),(928,3481901),(929,1769972932907991106),(931,2531609),(932,136351724232836),(935,3547445),(938,3449143),(940,3547447),(941,3383611),(942,3252551),(949,109412279795844),(954,846777897163530403),(955,3547457),(957,309511609325692407407106564116),(961,900808995714924616),(962,140202632290487),(963,1031423831544315944),(964,1783483731790102594),(965,855785096552456355),(966,1116992224464355368),(967,1837526927318548546),(977,3383639),(979,139648849559684),(981,77077544224957612397109392),(989,954852191243370580),(990,15237560108916392214578),(992,3481957),(995,38690238463172448319062045),(998,136350314676356),(999,729666712316706840),(1000,855787295844049043),(1001,16711688375),(1002,123156175143044),(1003,12617996332616766644249),(1004,38690238400107759884599316),(1005,547226928240431270665586376838),(1006,1396149973036736534),(1007,990909029164671124),(1009,3416445),(1010,980563363789814059693632929821),(1015,58337570675921678262050950),(1017,1026913082406707240),(1043,129757876101284),(1099,75262753561000464883122310),(1107,93393873388691400723472406),(1110,1441222253865320489),(1139,1523770),(1140,69823915659915026832359586),(1146,869290396399935622),(1155,1148541612319703174),(1157,569510151031485099876788936854),(1172,126458871218217),(1181,124256760553619),(1200,15436906664),(1210,1441222253865320493),(1211,8449599696438547857609),(1212,64383085249239957564981382),(1213,1013405584475791494),(1214,3416373),(1216,1711438235534458939),(1217,3449141),(1218,139104060448981),(1219,262466865186185459019685085188),(1220,864796144299327633),(1222,77076068507949713904205980),(1223,169328482099220),(1224,11400574281844173340708),(1226,1008892082800304153),(1227,25942680003081725013854013281011702741382419578886),(1229,3383607),(1230,2629943),(1231,16711590057),(1232,15168135315),(1233,16711606453),(1234,136903493353625),(1235,136903493345433),(1239,169328750534676),(1240,3514709),(1241,3121461),(1242,463042169349179571497212215443),(1243,37783433354950488090910740),(1244,1387164214258737193),(1245,7969961814379738636420),(1246,1387164214124494893),(1247,1387137825644060713),(1248,869290396399902854),(1250,139104060137645),(1251,14020102025499227365405),(1252,102258943975479),(1253,1031440876323504291),(1254,990910679572750483),(1255,2793781),(1256,3121467),(1257,11806492703664705347609),(1258,3210116305033915211784),(1260,15168348338),(1261,959366237305086086),(1262,1031423831544316038),(1264,130857387729062),(1265,124259109585043),(1268,3136225745947647483926),(1271,1873567818092773408),(1272,136903493329049),(1274,15237393441090730926099),(1275,139102516519069),(1276,16980287676),(1277,136903694672025),(1278,11843341154166113714198),(1279,1031443625975373988),(1280,7896035226495780937880),(1281,9298190461722250543268),(1282,262466865186185465617560240134),(1284,136903627808952),(1285,125908175700131),(1286,125907236061347),(1287,136903694655657),(1288,136903694672053),(1290,69822587350208937536323718),(1292,57430765657765662059315344),(1293,119310501748822),(1294,101716973527080),(1295,139102986444981),(1296,954858789118541908),(1297,17114792126),(1298,119310501748820),(1299,6789217068525211033733),(1300,101716168220724),(1301,136902688047257),(1302,8412530542063915925548),(1303,11400664334041954459680),(1306,2531629),(1307,869298094323474579),(1308,846777897163366547),(1309,6789181034780523896965),(1310,14020088513050138288157),(1312,14020102025498287841309),(1313,12544177830023884120084),(1314,120960776315028),(1315,1031427681110368419),(1316,9408708775686597656730),(1319,869292046204256390),(1320,13614183541548704366604),(1321,316950433490412276672071237644),(1322,6789226074625692475528),(1323,828762948092846230),(1324,6789226075724264423568),(1325,8449478081654275063981),(1326,869295345141883030),(1327,9408663734191557648528),(1328,140203706032311),(1329,11363649243207575085076),(1330,1031448573777617060),(1331,136903493492920),(1333,139102516682925),(1334,1076461477756739720),(1335,1711438235534327867),(1336,14020088492706287280157),(1337,972894630654935187),(1338,8523368657784919367830),(1339,11806208973589176516640),(1340,139102516633773),(1342,140200484544671),(1348,1139511872942612643),(1349,1139536614974202029),(1350,6936791021115491508372),(1351,1008895387510186133),(1354,614073876456585538401796759688),(1355,616563963479824333971391955112),(1356,102816350781572),(1357,1148541614534860960),(1358,8707705475438841536675),(1359,16711852233),(1361,55617340003333672759754888),(1362,869297544769233046),(1363,828759099802149000),(1364,1148524020670529670),(1365,77076142290422957528449158),(1366,88521223381056),(1371,136902687924377),(1372,16644374629),(1373,139102986395805),(1374,102815948365981),(1375,4828285573015055189520772096381924221338755078),(1376,1116981778567078037),(1379,1148522920890466438),(1380,193132549993065123368197529606),(1381,10805829785),(1382,6899906537417474179206),(1384,11585104753182225391642),(1385,118477608307068424572575750),(1386,1062975421309165769),(1387,136902688120985),(1388,139103590375597),(1389,1711438235534327859),(1390,855787295844180131),(1391,69823915646403679268290728),(1394,2548021),(1395,860289793879400594),(1396,614073876050703118438101033096),(1397,1391682661991268460),(1398,279253417023684628),(1399,169328750534692),(1400,9335029899526711738549),(1401,1387155418165714973),(1403,1441222253865263151),(1406,1031448573777354885),(1407,1040457422299799716),(1409,139102516707476),(1411,124258908168355),(1412,193137688850243785514731831302),(1413,869297544567750809),(1414,869299193029795985),(1416,1711438235534458979),(1419,38690238400111058822291504),(1420,4612172442925231693872),(1421,562985691509088301),(1422,11437445230550093021225),(1423,9150332714179885711432),(1424,7932928714643804045465),(1425,64684320575458385446764693),(1426,1117018613012013202),(1427,1031448572972007557),(1430,12483649703),(1431,102761941677051505598177305),(1432,136904298659993),(1433,136904298651801),(1435,136903627571353),(1436,7932955736791659724953),(1438,30528587061584316315639828),(1439,1117018613817319570),(1440,968375087236694163),(1441,8449455562006669402260),(1442,16711688373),(1443,8523251547150365376681),(1444,136903493230745),(1446,869292046472691846),(1447,11437373172956055093273),(1448,136904298913976),(1449,309521886043754414385807376404),(1450,38688024583651132856049689),(1451,1582191373794443236556237485244420),(1452,169328482099236),(1453,12544339963460102823956),(1455,26296534919090384597680153),(1456,8523364146487770816665),(1457,65289853454972069885542548),(1459,57430728741759516167766150),(1460,26598323611591230288461832),(1463,842272647731773588),(1464,16644866121),(1465,7121204404911619604625),(1467,27808540860944495759736852),(1468,9187325324954447413396),(1469,127007687327907),(1470,84628054391824420939399176),(1471,140202833780890),(1472,7416419876731041923217),(1473,66497856896837421186056339),(1474,68311208692245968312369315),(1475,56826413396899792099238028),(1476,69823915655417475727016104),(1477,1148544913740521641),(1478,103367511405016791560798230),(1480,62870636635070971071570060),(1481,1387138925357015081),(1482,1026913077574344741),(1483,12544736280227109961748),(1484,7822230225905956069522),(1485,55617339931263982684496008),(1487,12544200349122673451028),(1488,125907236061293),(1490,7121289985950198530201),(1491,9408708775136103604384),(1492,136903694655641),(1493,309517955927918916181304786950),(1494,11437445230550093045801),(1495,65289410679062857581273236),(1496,106115691372688),(1497,8191327264457341984921),(1498,316950433490340241070950596628),(1500,139653480751302),(1501,855787295844155549),(1502,7932955736791659724947),(1504,8449410519962276364451),(1506,6936804533563640979589),(1508,119997251088368065889599494),(1510,124258908332195),(1511,56826413392396192471875724),(1512,131403183644834),(1513,5030594721222071920310876749693085),(1514,117659959255191),(1515,17114603710),(1517,9408960997608910413984),(1518,8523427202930136350852),(1519,7896030721796641939608),(1521,14496923692),(1522,1144051206966386752),(1523,571997517122971441599870042246),(1524,136903694753973),(1525,9150413822408183152772),(1526,102762089264516543759417349),(1527,38688024570139234126790676),(1528,828761848245592211),(1529,16644636713),(1530,16711868617),(1531,15034023977),(1535,124830999106547954676547609),(1538,1121515617112473664),(1539,16711950537),(1540,71947061670375303459125108978225487878),(1541,125354794885148),(1542,15302656041),(1543,136902688112704),(1544,16711974953),(1545,38688024543115987095158816),(1546,1022418282630906004),(1550,869298094457921684),(1552,2393542236975084175330592359088136),(1554,869298094457921700),(1556,7121271974851029213238),(1560,9408708773487305965718),(1564,15168364722),(1574,11437445230550361497641),(1577,792376530542399082087926087711),(1578,14020102025496744124445),(1582,1040454672580264008),(1583,38690238368600704434978861),(1584,14056833363716612964420),(1586,15053106174029034176557),(1587,15168086163),(1588,77078208348276662251790470),(1589,7121289990348513476753),(1590,136351590015108),(1595,8449455563656137965612),(1596,1008912432087007260),(1601,6789217065776431997081),(1603,119997251088368065553940484),(1604,8523413684433464918178),(1605,38690238328064459900624921),(1606,38690238463185092702781476),(1607,1026915277939769385),(1608,77078208348275562740187270),(1609,38690238400125902631862304),(1610,13134568224770857787428),(1614,69822587350213885338714246),(1615,1026941675816788168),(1616,819743653069250706),(1617,15384967403578830790681),(1619,1121499123700572329),(1620,860287594587676818),(1623,1445725857519714412),(1624,567041827846105093127747567750),(1625,990910679572963476),(1626,127008962560166),(1628,136904298635417),(1629,7707625157974313791026465851293702),(1630,9335169494620203024412),(1633,136904298897592),(1635,116561655931029),(1636,1441220604597878825),(1637,2398342472200383283220),(1638,9187325324954447282220),(1639,17114644702),(1640,17114644705),(1641,16711950549),(1643,2810165),(1646,2393542227302386202213211216969736),(1647,16980082845),(1648,7121289990348245041297),(1649,16711753881),(1650,1062975421309157576),(1652,1387155418165714969),(1654,103367511432038939215175750),(1655,4381530368342877992108847482986632),(1658,887310293004501125),(1659,828755251310010501),(1661,208915800236139),(1664,16711606441),(1665,8302034751048125776029),(1667,16711868629),(1668,7969822189595405746312),(1670,16711491737),(1671,48663987168981027150897200),(1674,103366957998189880329822233),(1675,2287643992258494275606),(1677,421996660355358394052522362193109764456468),(1678,26307452958),(1680,16711688361),(1681,1121520015763841193),(1683,65288746528717261757423752),(1684,1117009817724272789),(1685,1441222253865050129),(1688,7010591510957521100953),(1689,58337423101966889293914246),(1691,7859128224800969097373),(1692,122060555853971),(1693,8338788606713825362083),(1695,954846687443263509),(1696,828755251310133393),(1697,1031427131354554541),(1699,28682839465138519396635840648196246532548089479174),(1701,1008923978503487577),(1703,15385161086951250944029),(1704,1117009816449163413),(1707,77077839386373590229467290),(1717,8449437544858776567941),(1718,1031441423998886021),(1719,6789194547778630516869),(1720,828757450534559877),(1721,828759099802173573),(1722,9408668240540568248489),(1726,11363649242107862163476),(1727,17114579007),(1729,140203169136814),(1730,140203169398958),(1732,309521886043736399437541646361),(1733,77076142290422958602297478),(1734,123158188269693),(1735,5030582332148796657468059751227538),(1736,828762948696850591),(1738,60453080143750191348121732),(1739,1040457421293019305),(1743,4381530368342878032642343640907921),(1744,12482699315),(1745,3210116308882340356121),(1746,8117414171977022865548),(1747,1040434329870999715),(1750,7121298996998347890838),(1752,56826413396900891879309452),(1753,37782658519623655907237908),(1754,8449455562006669320340),(1756,8449599694786998206597),(1757,9408708775686597656746),(1762,38688024543114886778167321),(1763,15302459433),(1764,11437373172956055117849),(1765,125357748715560),(1766,123156577132593),(1767,138555109965933),(1769,1116976276176281621),(1772,900819987810664489),(1774,1035927981732987047),(1778,123158725460069),(1779,139103523274924),(1780,9187347846801680384164),(1781,90673421260580225223573545),(1782,26296534919090384597655577),(1783,74960337620640572808380569),(1786,1031427131153162388),(1787,76473708504447704423047321),(1789,6789226075724599992467),(1790,824258248618221716),(1791,1116992225001382034),(1792,2150128559605231365870299602108422),(1794,3456776132010745004018079223040450416768843780),(1795,14020102025498287775773),(1796,1711438235534204957),(1798,1711438235534270541),(1799,53171716289343858257885463841555595270),(1800,65288783422205408773832849),(1801,9150427333207399956508),(1802,102762421292397422382063641),(1804,1117014211944939548),(1808,125359359590568),(1811,123158724911145),(1814,15827702745755375796232),(1816,941353488532947089),(1817,169330495365139),(1818,1008916273667153945),(1822,8191345276105998401687),(1823,16980353052),(1825,76473708499942453849522220),(1826,55617081717386495296479377),(1828,17114521790),(1829,846764701413179532),(1831,17047519273),(1834,8449437547608159756421),(1836,37222704510649023746098822207757254803),(1838,17047691305),(1839,1008909132882002052),(1843,9150616509130761805933),(1844,8523224525002576887977),(1845,119997730703713982338015238),(1846,9335079445721628975304),(1847,38689352762739087250989101),(1848,887299847174111366),(1850,13423149159),(1853,1121519464933228598),(1856,1121520016569049257),(1859,116561655005225),(1864,9150409312211687325828),(1865,89070643503128),(1866,1387155418031357981),(1867,983017480915911197966488092676),(1868,983017481616946023962465419270)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2442044 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x239c03b8ded12a1 0x25142da88e108f6 0x101c5eb40718002 0x1c42da86af16fe) (w 0x256c1a38001128a 0x13400b88ab10da 0x1de5af88e680e3 0x2861f58af10d19)) (q (w 0x1c400b8001037d 0x46838508814f 0x352c60389208163 0x22f407780530aca) (w 0x55446b893f133e 0x57605881f50002 0x41a380770349 0x28434688db114a))) (q (q (w 0x14a03bc3eb1d02 0x157c2be88c101de 0x74434480a183ea 0x57403b81050162) (w 0x13403880a703ea 0x1340b4888c809b 0x52c060821c809b 0x171c2ea85570bb2)) (q (w 0x1a9c2ce895b0ad2 0x1904245876f0fc6 0x11ec0aa83470d7e 0x146443681f51156) (w 0x1c64b78001128a 0x1de53789b3135d 0x35d42e380971b09 0x256c1bb888d07a2)))) (q (q (q (w 0x5c026807102aa 0x29e0d9895a812f 0x44a28155012e 0x1c600b804d00e2) (w 0xd9435b80d71aad 0xf445ef843f08da 0x2bc3f2409787f2 0x1dbc12c897d0fc6)) (q (w 0xd1c320848b1b8a 0x55404b88c70d7e 0x24e4410804d08f6 0x44a2888d1236) (w 0x5c43681f51156 0x12ea04bc96f00e2 0x14ec2a080af8af6 0x9e413b895b0b6a))) (q (q (w 0x2f7c4ed89790746 0x208c0aa837707a2 0x2f5a058c001128a 0x256c2da86af131a) (w 0x25c00089450162 0x13400b888d00e2 0x1c66808882802f 0x25e000804d002e)) (q (w 0x61400b8d010099 0x31b200bc017012e 0x384c2198d370116 0x13613882ed10da) (w 0x21b469b8d6d18d9 0x2992045c271128a 0x399c0c4409781b2 0x35fc04b84c90bce))))) (q (q (q (q (w 0x251409181ab0b8e 0x7d44ad85450002 0x25e00082710116 0x1344738335162d) (w 0x622058c2ed1c26 0x409185c71afe 0x373c05881f512b6 0x44a286bf012e)) (q (w 0x21b204bc96f11c2 0x4d45aa81eb1a06 0x15a42e38d7f0d7e 0x2c600089450246) (w 0x256a06bc0ef131d 0x5c04b88c70162 0x25e4b788e1111a 0x2c62db8abd17a5))) (q (q (w 0x179c57e8c6d13b1 0x2dbc6d389da81b3 0x27240c4410584e2 0x25a406c8dcf020a) (w 0x238409b88230c3a 0x44a2896f0d7e 0xcd46e78b1681b3 0x384c026808b11ce)) (q (w 0x25144b786bf05da 0x254406c892a809b 0x4470804d03ea 0x2dbc56e89da8117) (w 0x110c22288e70836 0x6242588ba081b3 0x364243802112c6 0x208c02681f50116)))) (q (q (q (w 0x23844a881370d0a 0x25144b782710d7e 0x25ec05840218002 0x9cc5e7895b1046) (w 0x2af43e887cd0106 0x251444680170842 0x110c22288e70002 0x2eac7038cba809b)) (q (w 0x260c3b887e70916 0x13443680ef131e 0x24e44108135089a 0x22e4b786bf1236) (w 0x1db406cce0f0d41 0x1d4c4cd86970fc6 0x1340588dc911ce 0x7d40f8886d12b6))) (q (q (w 0x208400b808b03d6 0x44a2891b1272 0x231c4b786bf026e 0x5c04b89510042) (w 0x29a010c8e1111a 0x25144fc843502aa 0x4dc576404d8002 0x22c02689508117)) (q (w 0x231c47380ef088a 0x21b44fc84350846 0x5c470802113ee 0x121a010c001128a) (w 0x58438487710d7e 0x4ac22182650092 0xa5452b878b1b22 0x47c08581f50f9a)))))) (q (q (q (q (q (w 0x10cc1d1886d01c2 0xfe41bb83d104e2 0x982026c001128a 0x89c31580c901e6) (w 0x10144d78aef0d42 0x1d6c4be87e30806 0x1a5c243876d0ede 0x11b4511408b86d6)) (q (w 0x2084176808b11ce 0x134463891b1272 0x841a4896f0d7e 0x36204bc017111a) (w 0x26bc4c187710fce 0x1f8406c40a78d2e 0x32634b875b0eda 0x5fc0dc8081120d))) (q (q (w 0x29c07080c9080a 0x2c4473869706d6 0x7c4436895b0b6e 0xd2404b81eb03ea) (w 0x25bc02688c70d7e 0x24e44118821002e 0x44a2888d1236 0x2bc58140218042)) (q (w 0x2b9c00380d10a7a 0x146c2e18bd70ca6 0x27dc2da89850c92 0x844ad89f90846) (w 0x860008945002e 0x2fbc4c185a50569 0x1364d7844900ee 0x43468b510349)))) (q (q (q (w 0x267c45e40778a8a 0x428440978002 0x2f5c4a040af8042 0x1d144cd8dc90886) (w 0x235c057893f131e 0x840008883012e 0x840008070812f 0x1da04bc09700e3)) (q (w 0x1de00088bd07d6 0x34fc431804f1281 0x13e000815500ee 0x2f6c3a9859d08f1) (w 0x7ac0ab8941076a 0x13c47384450116 0x1dc00f83690d7e 0x24c4010801705da))) (q (q (w 0x251c4418911101e 0x13e00088d7012e 0x218c5a7899d13a5 0x10cc1b386bf088a) (w 0x329c66683a311ce 0x445e83eb04e2 0x163c6d2407785da 0x110c3e887bb0106)) (q (w 0x2882057c421157a 0x11bc23880550122 0x25045ac824317ae 0x2bc6e4875312fa) (w 0x1dc2108001127e 0x1560008947127e 0x24622286bf0115 0x89c04881f10d8d))))) (q (q (q (q (w 0x1c045ac8403080a 0x11146e4875312fa 0x218c02a88e70d2e 0x34fc07980e506d2) (w 0x235c027893f00ee 0x8400b82ed02aa 0x220c488880f1262 0x25c0708001128e)) (q (w 0x1561c18bbc809f 0x2302027c071009d 0x840278cd3133e 0x1de1ef8a0880e3) (w 0x132048cd6d0021 0x13a026c08b01de 0x396204bc0211a0e 0x2af408d87d5070e))) (q (q (w 0x1a2401040af8842 0x20c2d88da48163 0x108423d8155015e 0x2c42be811b0afa) (w 0x13c0108017157a 0x13c6698020815f 0x219c05081a481a3 0x2862be83890002)) (q (w 0x2bc058857d11b6 0x2be038804f0042 0x24cc48986bf014d 0xec09b813312a6) (w 0x22a053c4451996 0xec09b89331226 0xa01dc445026a 0x1db41c68cfb15ee)))) (q (q (q (w 0x266c201897d0fc6 0x205c3ee80c90ea6 0x3940ab8915126a 0xec05381f101e6) (w 0x11144ae86970d7e 0x239c0a480d111b6 0x5c1768097015e 0x2d1c6c1400380e2)) (q (w 0xf7c1bf846d08d2 0x13201dc0210006 0x219c48a8935102e 0x1dc001404d932a) (w 0xc2203bc021009e 0x15041ac80810bea 0xa6433f85b1013a 0x27fc1c180df165a))) (q (q (w 0x35b434980911b2a 0x8841ef8a6704ea 0x2064492804d0236 0x299c00b82ed02aa) (w 0xf7c66186bf11ce 0x19ec309404d8042 0x132045c29d168e 0x841ef81551402)) (q (w 0x330c01d807712ba 0x13c038800307be 0x61401040038042 0x235a001c003009e) (w 0x15c449f80531a02 0x218c69f855f03ea 0x250400088bd02aa 0x41d78689133e))))))) (q (q (q (q (q (q (w 0x1a3429b8b788077 0x6b41f58271086a 0x1924736404d8076 0x13e2be8985180e) (w 0x13c46d80a10d11 0xc026803b13ee 0x8468080170042 0x157c02888848077)) (q (w 0xfdc3468a09088a 0x220c23d815510ee 0x2a6a026c8750002 0x15f42e18bd70386) (w 0x13444387f90b6a 0x108c43a88e701de 0x21440fa89f9086a 0xc01d888313ee))) (q (q (w 0x8600080170042 0x1ccc0c78a3500f1 0x122c569844d03f2 0xee58d8af712ea) (w 0x1361bb83cf0789 0x1daa027c1d9029d 0x14657f826f0506 0x3132029c2e70481)) (q (w 0xa41564071888a 0xac0a98b728053 0x168c0fe4077800e 0x27545bb81c90152) (w 0xda407b82631b46 0x99203cc5150ac6 0x189443d4091852a 0x2862b684c6812f)))) (q (q (q (w 0xba4172832b0819 0x2be60788fa814f 0x1a22058c9050c46 0x442740c98b0a) (w 0x12c59140d19292 0x212a025c3d506ee 0xb7c22c40d98042 0x26f206fc42111ea)) (q (w 0x7bc65d40e586d6 0x3ce35f8485090e 0x4161a7833d0e39 0x1a243e9857d152d) (w 0x1f8c56d83b28237 0x48e3b6876f1336 0x104209accb91205 0xdec54640a7814e))) (q (q (w 0x53e66b8d148297 0x38120a9c0f517d9 0x19fa0abc37108a2 0x5762f386890a6a) (w 0x345a0b0c2b30525 0x2ae44b14169826e 0x62658b88e6830b 0x5ae0b580cf1941)) (q (w 0x38245028cbb03ed 0x30542fe418b99f6 0x36b20c7c4b70506 0x15620d2c463027e) (w 0x16a0a0c5210282 0x1cb40b0405b84f6 0x2a4370808f0982 0x99c18e8d1b0032))))) (q (q (q (q (w 0x2e341c8816502c6 0x1d3c36e8dc9076e 0x1e5c3d0899b0f46 0x4dc07b8369003e) (w 0x18e400a87888033 0x23e03482c8802b 0x1a820b0ce33130d 0x297a0b1c40513a2)) (q (w 0xf741c082951c8a 0x4fc48583c68357 0x6b61e98377001e 0x6ce4b68cd112b1) (w 0x293a0dfc1031735 0x70e24d849508c2 0x36ea0c1c18313e9 0x44c1d241d186f2))) (q (q (w 0xb7c0d8830a83bf 0x35aa06fc8f501be 0x2aa40f941b180ba 0x7be20c86ae83cb) (w 0x126c24a835b08b5 0x7ce2228cc883e3 0x2f420fac69f0f11 0x165c207840d047e)) (q (w 0x25d20fbc6b70d72 0x25f40fa41f98d7e 0x1fb43b78cfb1c12 0x7d635f82b11992) (w 0x20620fec6271039 0xf2a110c82319a6 0x440383db08c6 0x340218b331d26)))) (q (q (q (w 0x1eec4018823008a 0x1400587a70442 0x1400587d5001a 0x107c3574043801a) (w 0x8861a68496808b 0x8961b480fd16ed 0x89e1bc84151491 0xabc3108adf103d)) (q (w 0x133402183a9008e 0x208c1f887f903fa 0x143dd8001100e 0x1322021c00d0016) (w 0x180426540478c02 0x8a62f381b283fb 0x6ca116c6130365 0x18540d9422f8c22))) (q (q (w 0x8fe30082aa847b 0x6ca125c29d0365 0x19540d942538bd6 0x95e26281b284ab) (w 0x6ca12cc2a30365 0xa6c0d94261852e 0x99e15281b284cb 0x6ca136c2a10365)) (q (w 0x2bfc0d9427794ea 0xa465bd81b2851f 0x6ca149cb8b0365 0x31740d94297904e) (w 0xa7664e81b28537 0x6ca150cc890365 0x19640d942a391d2 0xa9e3008cce854b)))))) (q (q (q (q (q (w 0x6ca154cbdd0365 0x117c0d942ab996a 0xac63008960855b 0x6ca159c2c50365) (w 0x18046ee42b588a6 0xba650a81b2858b 0x6ca180cb610365 0x39a40d94307894e)) (q (w 0x4b609681b28613 0x6ca185c9e10365 0x1eac0d9416d82da 0xb5e16b81b28623) (w 0x6ca189cadf0365 0x2e240d943159772 0xc9630781b2863b 0x6ca195c6810365))) (q (q (w 0x365c0d9432d97ce 0xcc65a381b2865f 0x6ca19ac6011251 0x1804014408b8116) (w 0x14602881b28053 0x6ca025c6010095 0x46c0d9415d82ba 0x6b630081ac8237)) (q (w 0x208a0d9c60119a1 0x10c34543378d12 0x1f3c2be85870f06 0x2c00283370b16) (w 0x343ea8823001a 0x2d4a002c00b000a 0x1a92005c66f0cea 0x260c4d887e716b6)))) (q (q (q (w 0x3f400583930e9a 0x14008400d8b46 0x10e19d840e8023 0x2b3204ec0050139) (w 0x145554337800a 0x77600281dc867b 0x1f6a193c005064d 0x145b34341800a)) (q (w 0xd260028aa8868b 0x11d21a6c005158d 0x143f74361800a 0xdce0028a9886db) (w 0x6621bac0051699 0x146584199800a 0xa76002829c870f 0xe2a1c8c0051921))) (q (q (w 0x1444b438b800a 0xeb600288f4873b 0x34ca1d7c00518d1 0x146c543b9800a) (w 0xf260028a4e877f 0xba2156c0050559 0x144e042e9800a 0xb5e00282d6879b)) (q (w 0xcb21e8c00512f1 0x1429d432d800a 0x51e002814687f3 0x27721fec0051ce1) (w 0x1406f4401800a 0x79600281e481bf 0x70a0f8c00503e1 0xde46f44005800a))))) (q (q (q (q (w 0x101e1ae8b908387 0xc8c0ec80bf0139 0xbc09040bf892a 0x4c609881648243) (w 0x221a0b2c2650139 0x1a7c36b43238c4a 0x1e22204c74f157e 0x33ec704818b1cd6)) (q (w 0x113422584090fda 0x16ba0facd8d03ea 0x2a7c49244098c92 0x5c209c629081f) (w 0x10640fb40179206 0x104c44341f788ba 0x8b220ccd210827 0x106400b4437877a))) (q (q (w 0x5e4af80c9108a 0x84713840912ad 0x5c54f8a6b1206 0x25744af80c9108a) (w 0xc7c3e988da802f 0x211448189411296 0x221a064c01712be 0x3484481415982b2)) (q (w 0x10265fa8e20863f 0x814064831f02b1 0x272c15040c99206 0x16341f083f5064a) (w 0x8a4344868b0af2 0x343430f88868833 0x250400088450832 0x188c6718924888f)))) (q (q (q (w 0x4a2224c001108a 0x11244ab41298b1a 0x5c4a080c9088e 0x2cdc28a894a802f) (w 0x326346855f027a 0x23a09ec1430139 0x397a047c3dd0496 0xd2435c4385870a)) (q (w 0x11265d88498888f 0x256a229c03f14c1 0x6642064017802e 0x2ec41a24199870a) (w 0xd240e7809c870b 0xf4c1bb8e5488ab 0x116e114867e88b3 0x77a0a0c2570281))) (q (q (w 0xbb46f341df84fa 0x23045a2895a88bf 0x4a45d44469802e 0x442280171182) (w 0x25044ad84691206 0xabc010412992ae 0x221c313840e88d7 0x27c4422895f08d6)) (q (w 0x11a448180171182 0x4a64ab812912b6 0x1064443858d0669 0xfb468689a51752) (w 0x4a44ad80171182 0x11ac2098940802f 0x257c00b88450002 0x5e4ad84691206)))))))) (q (q (q (q (q (q (q (w 0x146028810b0659 0x1a242c08335110d 0xcd6235895e8253 0x19fa094c99f0251) (w 0xc9415089ff06f6 0x131c11483d507d6 0x4a4345856d0b02 0x16046f241298d12)) (q (w 0x240a207c12912ae 0x94c4ec4413968a 0x103e4cf840e88d3 0x255c2078a0f0645) (w 0x420941298252 0x2f42094c1291282 0x124c35b823305ee 0xf9c0e1845d03a2))) (q (q (w 0x7460ee86b88387 0x21140eec3ed0d15 0x18a444341298252 0xdec1fe853e8467) (w 0x16141d083a70cfa 0xc8e1f68a39022e 0x221c1fecd2112b5 0x22943a9897d137e)) (q (w 0x7e4481440f86d2 0x1db44528017081e 0x3434422440f9336 0x104e18f895b066a) (w 0x11d64ad89bf110e 0x21146e486290535 0x8a4116868b07e6 0xa1c1fe8887163a)))) (q (q (q (w 0xa6e1b4872912b6 0xff66e484091295 0x256c1fe82051089 0x256a14dc40f0536) (w 0x7e4481829b063e 0x5c23a89830ee2 0xc5214dc369114a 0xc561fa86930af2)) (q (w 0x61a1fec2051205 0x1afc22681f51592 0xbd418d83fd08f6 0x260c3a0877105e2) (w 0x93c5c983430e96 0x245440b8d0d110e 0x2294320829b126a 0xff64ad8155002e))) (q (q (w 0x221c18fc335063d 0x142a19ac845049e 0x1f5c13181d50146 0x157c4a58941001a) (w 0x205c3448bf5153e 0x364228017126a 0xc6c00686bf0075 0x18a417882f5124a)) (q (w 0x1f9c18f88870686 0x260c3d187410ee2 0xcd41c687450e96 0xda449a8915102e) (w 0x256c42280170c82 0x3614d88a507fa 0x8ca01dc0fd0ef5 0x3446d89251a02))))) (q (q (q (q (w 0x1f4c48141d592b6 0x7542c089410002 0x344ad884511b6 0x754344895a83ab) (w 0xa6e1f0868a83ab 0x256c0ea800d11b6 0x756094895a801b 0x37ea006c00d1182)) (q (w 0x3a408c431f8706 0x297a074c38f071a 0x714082433580c6 0x1a5c58b8163006e) (w 0x71609f8364806f 0x29721b2c41312b5 0x5be1e6829902de 0x2721c6c0630891))) (q (q (w 0x124a1acc35906a2 0x1e40d743fd9762 0x256c39183af11b6 0x260c3f38cfb0f1e) (w 0x322c15c89030b3e 0x3449a89150002 0x1f1c4338365110e 0x754460836b0d2e)) (q (w 0xcf203cc0171282 0x240c5568c7907e6 0x6be433800d05da 0x1db43ad81cb162d) (w 0xdac34b81f3088a 0x31e41f98c6a867b 0xbb44818aad035e 0x27f20d7c867001a)))) (q (q (q (w 0x7c0f98445067a 0x28ac5fb41f386d6 0x7cc19ec8db07c2 0xd944438935122a) (w 0x1f1c03c8845035e 0x754460836b0d2e 0xcf20f9c0171282 0x6bc0f9863f162e)) (q (w 0xd9444389410f8e 0x1a5c0ea88c106d6 0x373403c8845002e 0x1e4422895b035e) (w 0x1a5c4a083650f8e 0x754460836b002e 0x168c07e80c880f3 0x23044a083f3035e))) (q (q (w 0x256c35f8d8d03aa 0x28f2064c01700f2 0x1f9c03c86970cb6 0x32442282b91306) (w 0x25040ea88c1002e 0x352c28a82ee835f 0x221c49a88171296 0x211407b82b906ca)) (q (w 0x75446089410192 0x6bc43383af11b6 0x1e44ad8d8d001a 0xd940ac4079802e) (w 0x1e64af807912b6 0x1e447882fb1775 0xbdc1b640c9801a 0x105c06f80aa82b3)))))) (q (q (q (q (q (w 0x3401781590106 0x2b743e887d50192 0x257c006841708ba 0x36c2055c07911e2) (w 0x105c0ff83ad06ea 0x105c1b683048193 0x32417c8ba681bf 0x1f5404180ab01be)) (q (w 0x105c22e8add0fa2 0x1e4478800d12be 0x1d145ff894a82b3 0x255c7108a6317ea) (w 0xc42fe884512b6 0x19ec1b380e1151e 0x89c52481b71182 0xcdc04e88db031a))) (q (q (w 0x37c16f81590dee 0x1f5404180ab0192 0x25041b288870fa2 0x3420b845d15ba) (w 0x2ae03c88f112be 0xfcc1b48d4b0075 0x2ac433847b1cf6 0x25044a58515002e)) (q (w 0x257c0f881e512b6 0x1e4478800d082e 0x257c0cb82268193 0x341ba807911e2) (w 0x23040e880c881bf 0x257c22e835b01be 0x1e4478800d05be 0x15c0058b688193)))) (q (q (q (w 0x192c25a89251c6a 0x1a6c01a830f0c66 0x168c20b8365110e 0x324006807911e2) (w 0x219c4a080fd002e 0xa0460640df8156 0x87c05c80b301be 0xf34422812514fa)) (q (w 0xd944438ba703d6 0x3416f895f08ba 0x2304064807911e2 0xcec11340ab8156) (w 0x23c44af845d0156 0x3420b804300f2 0x1e4478895f08ba 0x105c22e8add0332))) (q (q (w 0x1e4478895f001a 0x240c00081a88087 0x2ae4ad89410086 0x2f2412380ff190d) (w 0x2ae05588da8167 0x2d647068cfb1c01 0x2e64be87e31c66 0x1f5404183410381)) (q (w 0x122c22181eb0fa2 0x2a3c05c876f115a 0x7d44338abd0842 0x256c09488c10156) (w 0x36340008dcd108a 0x1e447880431206 0x24d448a88171282 0xd94443800d002e))))) (q (q (q (q (w 0x24941b28232801b 0x36006895b153e 0x5e26e84d90a7d 0x10e54f80a10d11) (w 0x1e600681b31279 0x32041cb310019 0x162c00640a19a46 0x23f4010893c8157)) (q (w 0xfd441f82af07e2 0x2ac34440c98d16 0x496661800c81bf 0x32094c5870019) (w 0x46c0064159980e 0x56448f8627126e 0x1e6064888100f2 0x24c4064ccd30019))) (q (q (w 0x20fc03c88fd0002 0x8b203cc93901be 0x16ac006411b84ae 0x6a62bd800c8333) (w 0x320d7c2130019 0x15c400641b38afa 0x7462da800c836f 0x320eac57f0019)) (q (w 0x84400641e58b72 0x7ce106800c83e3 0x320fac5b70019 0x170c006420d8b8e) (w 0x84e2e2800c8423 0x3210fc5c90019 0x174c00642278a1e 0x91e2c4800c8467)))) (q (q (q (w 0x32177c56f0019 0x15a400642f78ae6 0x86610c800c85f3 0x3217dc5a90019) (w 0x1704006430f8b5a 0x81e103800c866f 0x32100c2010019 0x85c006421b8436)) (q (w 0xcee2ef800c842f 0x3219ec5d50019 0x176c00643418bb2 0xdb62eb800c86cb) (w 0x12006c5dd0019 0x854203400587ae 0x5062bb8140842b 0x58a0b7c3ef02dd))) (q (q (w 0xc5c00d41638d2e 0x2e635f80b88037 0x287a0c5c6bf0315 0x66435743178332) (w 0x8361068bb2875b 0xf9c1d7c1b70d19 0x101e199803e87c3 0xcf61a080c10679)) (q (w 0x9e4141811700d5 0xa3c19684e709c6 0x1460d480510962 0x87404e82e31b75) (w 0x4741cd81d70336 0x166c007837b022e 0xd041fc853d067a 0x1a32035c51b05f6))))))) (q (q (q (q (q (q (w 0x9e45f841d78252 0x89c10d800c843b 0xe6e103809c85c7 0x2262204c2791459) (w 0xdd2207c8310002 0x104e24a849b08c2 0x309220bc22709c9 0x4fc18344498856)) (q (w 0x131a23bcdad08eb 0x11e6197824b1682 0x265a23ecdd31289 0x1e4584447f80f2) (w 0x120e03c8b568903 0x1b4a24fc0790fc9 0x1e43c444a180f2 0x129e03c86ee8947))) (q (q (w 0x1d0a255c0790da1 0x1e436544af80f2 0x132603c84ee898b 0x142a265c0791409) (w 0x1e40e544cf80f2 0x134603c8d468397 0x1b5a269c0790e39 0x1e407c44d580f2)) (q (w 0x135e03c8c0881f3 0x319226cc079130d 0x1e407944db80f2 0x62e03c818a81e7) (w 0x520abc07902ad 0x1e4082401580f2 0x6603c8018820b 0xda0b0c07902c1)))) (q (q (q (w 0x1e405c403780f2 0x2e60db868880f3 0x137628a85610a59 0x275422780a9099d) (w 0x266c2288b4f04c6 0x7c1b5838f0e8a 0x98e30f887a8153 0x19fa227c1dd1289)) (q (w 0xbec4bb445186ee 0x6dc26344cf8a36 0x2c442f944e38252 0x1d2c4c187c10fce) (w 0x1a5c4db44e596b2 0x81c10d809c89db 0x13c6312888289df 0x1ab2279c4350759))) (q (q (w 0x2d1447f44f7886a 0xdd41a4849289f7 0x332227ec2070436 0x13fe1b884450e62) (w 0x14064cf861f1105 0xeb2281c27f052d 0x1ac44414505883e 0x2104284c94908d6)) (q (w 0x113e4a284fb089e 0xec21dfc429077d 0x268c4a243b186ee 0x1406280894489f7) (w 0x1a2427181290625 0x13ec4cf85010a17 0x1aaa227c44f128a 0x7c404e44fb8332))))) (q (q (q (q (w 0xe041c187a683e3 0x14367198e988a03 0xe1210ec3e90439 0x7541c343858a02) (w 0x24346908970870f 0x191435345018002 0x15040d484ba8a1f 0x1c007810b07f2)) (q (w 0x22c4614885687f3 0x9ee13d8b268977 0x6f228bc2610021 0xf32015c1bb0056) (w 0x91c5d7452186aa 0x7540e889cc8a53 0x14b636484d48a57 0x46a297c1db0139))) (q (q (w 0x26d208dc25304c2 0xd3423784710412 0x82621081010fa2 0xcea29ac2470a21) (w 0x89c0064537844e 0xccc03e453b842e 0x1ad435c8361069a 0x14fe10b809c80fb)) (q (w 0x522a5c2ed0875 0x4200ac7e30a1a 0x2b2c04e450d8a3a 0x6a42674551842e) (w 0x154e176864c899f 0xe322acc3370aad 0xe361ee82c302de 0xa722b4cb711255)))) (q (q (q (w 0xf7417480630612 0x5bc24c42d785ae 0xba60318bb107ba 0xb0617482c10771) (w 0x259a174c35d0709 0xba401885fb0c2e 0x50c0b9867b05ae 0xf2410182c107ba)) (q (w 0x80c0e783c88407 0x2512101c3c908c2 0xf0424c40998132 0xb0410182c302de) (w 0x349c1e4420387ba 0x5ba174c3dd0932 0x2c3404e416f8a42 0x34c2184c1430786))) (q (q (w 0xf741c683c9091e 0xc221aec16f000a 0x5ea184c35d0532 0xb321aec069048e) (w 0x1410183c7091e 0xf740b783090582 0x18c5d883ca800b 0x5be00283dd057e)) (q (w 0x2ac3a48c3112e1 0xf740b78173005e 0x5ec0028a5d079a 0xf7452e83cd02de) (w 0xba41e182ca82df 0xf740b781430792 0x1a3c3a483448407 0x1401380631762)))))) (q (q (q (q (q (w 0x9c10c8202804f 0x18644b140278156 0x5bc09f8027164a 0xba2002c00505ae) (w 0x25c42318219048e 0x16002892b00d2 0x12013c46312e1 0x85c0b940058c1a)) (q (w 0x80e02e8d6e82df 0x2f02160c3511545 0x7540bc42d78642 0x83617b820c82f3) (w 0x2542174c24709cd 0x85c0bd43098c1a 0x76c14c853e8643 0x85c50c41db8c0e))) (q (q (w 0x26ec2ab8025043e 0xf7459c867d05ee 0x921a8c309028a 0xd440a283dd03b6) (w 0xc82012c30905ee 0x11c5d941db80c6 0x296404e835d03ce 0x2c8414c824b03b6)) (q (w 0xf7417b80251376 0x961a88309028a 0x34720a2c1810995 0x340446341e7895e) (w 0x2446b880108613 0xf740ed813f0126 0xd4630e892a8643 0x2a521c2c2470156)))) (q (q (q (w 0xf741c2824b063e 0x4f2190c3210156 0xd8433d83cb0526 0xe1612583dd14be) (w 0xb04139829b0f99 0x4fc0a1809d0122 0x73c50c409187ba 0x5ec055897106c2)) (q (w 0x2461ee83210122 0x2b2c04e835914a9 0x2461ee8091042e 0xf4c1d881dd12e1) (w 0x8f6263823c839f 0xe0414a8a9514bd 0x1740484273801e 0xcd413942c18f9a))) (q (q (w 0x9ce4b883dd0702 0xe0c52f80630121 0x24613989710582 0x2232139c21714bd) (w 0x185c08a40918122 0x15140fe805d048e 0x45600383dd004a 0x23a018c03102f9)) (q (w 0x22341a8808f822a 0x4541978b70822b 0x151404784c71256 0x5e2047c88d004a) (w 0xa543e68099027e 0x1d2452f806307ba 0x14a08ac94512e2 0x454164405384a6))))) (q (q (q (q (w 0x1d2452f806307ba 0x3a4402c411592e2 0x1d244b883dd038a 0xf745f887cc82f3) (w 0xa5416b81aa8583 0x258c0bc874912e2 0x157c0ed41ab8c2e 0x1afc34b85a3176a)) (q (w 0xeb44b742c98a2a 0x10ec07e82c98592 0x4fc1848ae910da 0x940d587cd0582) (w 0x1d2452f806307ba 0x5e4473811512e2 0x1f3208ac0051212 0x454125831f00a6))) (q (q (w 0x23c3a48d7502f2 0x244446897107ba 0x23e311892a80a7 0x10ec4fc8b990a51) (w 0x4542d98364822b 0x1acc2b481471c62 0x2c9411783dd0f16 0x144b8829514be)) (q (w 0x392c4364115846e 0x58c52980e10342 0x10f435f86970fb2 0x51c05a811512de) (w 0x18c12183470596 0x239c184836b14be 0x22ac59289630c7a 0xf743c58443052a)))) (q (q (q (w 0x456002890912e2 0x4520a3c21702f9 0x45659289630c2e 0x15a20b1c27312e1) (w 0xbc0b181a18a52 0x1e3459281150f9a 0x2234048805307ba 0xa14333816e822b)) (q (w 0x3c09f80070bda 0x251407082c8800f 0x85c0ed81d502e6 0x1c4b182790876) (w 0x3c09f8ae910da 0x9452f8063022a 0x239c029897107ba 0x24444680051212))) (q (q (w 0x85c294808e800f 0x258c3a4802f07ba 0xe12017c383164a 0x2c944b1802f0c2e) (w 0x22344b880070706 0xba4495400780a6 0xcc4b181fd0c32 0x5e4592824b057e)) (q (w 0x1c1bf81c500b2 0x942a283dd00a6 0x25c2003c88d12e2 0x9c1e2402f8042) (w 0xf5c1258a3b0e92 0x12640da804e8067 0x2ec419883cb0706 0xf5c12583570066))))))))) (q (q (q (q (q (q (q (q (w 0x2ec45928d408067 0xf5c125812d08f2 0x223400384cd16e2 0x2ec41e48b80809f) (w 0x13aa029c3d708c2 0xe4a00bc0170352 0x5c23e8945114e 0x7c25f884b04b6)) (q (w 0x5c0968962802f 0x4ac0308cf719ea 0x231c1b3867d0e92 0x13419883cb0116) (w 0x92c156895100a6 0x5e01988ab07ae 0x1c00b804f1255 0xbc4844017911a))) (q (q (w 0x5e003884b002e 0x2424003802f1095 0xd542298970805f 0x5e00b888d005e) (w 0xce2b186451b11 0xf12027c21b0931 0x35cc3a4405387ae 0x223401783d7002e)) (q (w 0x164013805280b3 0x1262013c88d005e 0x25c4231804f0736 0xbc013829907ae) (w 0x20c200bc88d002e 0x4ba013c8ab01be 0x22ac0138155081e 0x1a240d9831c804f)))) (q (q (q (w 0xabc2a284cd0c42 0x228c44e8c8f005f 0x21cc5f181b70252 0x22ac01383f107b6) (w 0x9c34588aa804f 0x13e17d853c804f 0xddc4ec405387a2 0x18610886b880b3)) (q (w 0x382434f8cfb0945 0x23e10887848117 0xa5a048c0bf0925 0x1a5425140bf8812) (w 0x383467d8160822b 0x4be17d8340825b 0x155a09fc4010749 0xbe40b0c3371c7a))) (q (q (w 0x8a450141638a36 0x5e62f48bcc82df 0x34ac57b844d01f1 0x3e63a7877709ae) (w 0xd320d5c44d0769 0xbe429e41b58a76 0xbe42ac41db8a32 0x5c47042178a32)) (q (w 0x7c610081f0846f 0x9a100c64909f5 0x10420b424b885e 0xa16171844684e7) (w 0xc20dac1b50d71 0x13a425e84e70182 0x3061b083c48063 0x48a14ac9c5004d))))) (q (q (q (q (w 0x48e57b844b0516 0x66414cc5530d55 0xcf41b086b8855b 0x22f415fc21105f6) (w 0x40aa868d07ee 0x22f40d988b508d6 0x78a160c8b50002 0x6cc2718d210626)) (q (w 0xb041d481291172 0x1884690887483c7 0x4a445c82c103c6 0x78c04788b083c7) (w 0x20ca0f1c6890582 0x78e46581e301be 0x8441742c1918e 0x9d613a80268593))) (q (q (w 0xb2e4218001127d 0x211a16bc2530021 0x30444b142e98002 0x2e344a243098c4a) (w 0x1bfc142855f0352 0x239c1b883b50eae 0x4dc34286b308ba 0x18a458f892b0d72)) (q (w 0x8bc11684bf0bda 0xa3418482870452 0x27c22a43138422 0x1ea436481670942) (w 0x30845c680f501ce 0xeac26789450ac6 0xa2c01e81370626 0x8b425f82b70512)))) (q (q (q (w 0x246c114822f04aa 0x2c7c342892b1212 0xc242f6828d0c52 0x844142403d850e) (w 0x2cfc1d340e7848e 0xf4073884a81eb 0xf648486291256 0xf4073c4e30d11)) (q (w 0xa1c1848229045a 0x140c013403d851a 0x8a4073822c82cf 0xa1614682870612) (w 0xd02144c28318d9 0x44258551048e 0x133c1088199128a 0x1dbc6a7886c8517))) (q (q (w 0x6d4664830f11ce 0x91c1088d7f0682 0x212c2a880011096 0xa2c4b786bf0002) (w 0x8bc12a86291256 0xc2414682870452 0x251201ec285007a 0x18a4495803d099e)) (q (w 0x323201ec309050a 0xb5c5c241b58c82 0xf44b842858f9a 0x393a15bc0c90517) (w 0xa341d482af0a16 0xf615b828b007a 0xaaa145c2ed0c9d 0x11bc01f8729050e)))))) (q (q (q (q (q (w 0x84435c86b51afe 0x2bcc3a2899b09c6 0x78c68088350d12 0x3924044428d933e) (w 0xa34044c3f708da 0x11642081ef008a 0x16442c98179014d 0x29e56c841f06f2)) (q (w 0x11ec34580450112 0x7be05c88428113 0x340441a82250a2a 0x1674344855f0112) (w 0x1a2c02280a703c6 0x7dc41c40459082 0x1164168ad9008a 0x2c9a044ca89004d))) (q (q (w 0x9fc01340a78506 0x896311883c83ef 0xa0e344827f8252 0x20ba0e9c1d303cd) (w 0xf6c1f8850b0c3e 0xa0c42386890366 0x11421d42838d16 0xbb4141884f075a)) (q (w 0x188c42340458712 0x116292819d008a 0x8b428883bd1311 0x7c4345822906ca) (w 0x1ae435a8333007e 0x2aec31188470422 0x131c022882d03ca 0xa0c42784cd0a8a)))) (q (q (q (w 0xf54285403f83de 0x18a441740458d16 0xfe01f8833133e 0xfe01f81591079) (w 0x21020f2c5530b5d 0x9a01fc03f0192 0xeb201fc03f0402 0x211a0f7c0270846)) (q (w 0x9a01fc03f04fe 0xccc297420189e6 0x1ae435a8341067a 0x213c01f81990422) (w 0xd0419e807c807f 0xfe01f884a80fb 0x152213fc435004d 0xdec6da42838cee))) (q (q (w 0xade01f884c851b 0x2d8a045c7e30115 0xb5e1f281170802 0x5f2189c44f1179) (w 0x9a0bdc17b019e 0xb7c0134305860a 0xc76288800c85bf 0xd92015c1950055)) (q (w 0xbdc1a043218a6a 0xcc654e8026865f 0x9da19ac26709dd 0x734013427785de) (w 0xd462138026839b 0x9a1aac433004d 0x10b401343618842 0xd6e1ad802686cf))))) (q (q (q (q (w 0x9a138c271004d 0x9f401342818502 0x9ae135802684fb 0x9a1bfc41b004d) (w 0xbb422043818c92 0xe16176843e8707 0xb9a186c30d004d 0xbb417242e785da)) (q (w 0xd8e176836285cb 0x9a1abc357004d 0xb84013438d8872 0xbfe17f802685c3) (w 0x9a17ec2fd004d 0xbb404343038606 0xd4e1a98026810f 0x9a16ec2dd004d))) (q (q (w 0x204013407f80fe 0x21604280268103 0x9a1c9cb6f004d 0xdd4013439b970e) (w 0xeae545802686eb 0x9a1d8ca5b004d 0xe2c01343918722 0xe761ce80268717)) (q (w 0x9a1afc2ed06bd 0x2d0c01343b995ba 0xf0e6fa80268783 0x9a194c329004d) (w 0x27dc01343c5957a 0xf366fb80268797 0x9a1e8cc83004d 0x37fc01344099a86)))) (q (q (q (w 0x105e6c78026881f 0x9a0a5c14b004d 0x1dd401342218442 0x104e20980268837) (w 0x9a1acc359004d 0x77c013441f978a 0x108653c802683bf 0x9a104c209004d)) (q (w 0xbb40b7442389fa 0x80e101802682df 0x9a142c285004d 0x9fc4fc402789ee) (w 0x2f9406480d085db 0x2ac068442787da 0x1e9a216c1250d1a 0xe841d3837d04fa))) (q (q (w 0x744b343a18836 0x1454472802f026e 0xcd4591401d80ae 0x741bb839d0096) (w 0x106c42783a101c2 0x25242af80ab12aa 0x49434683e106a2 0x2944868891125e)) (q (w 0x109c0eb8427085a 0xd442118390803b 0x2412025c01d07ce 0x188428540a585d2) (w 0x20f41ea83eb105e 0x292174c68b07da 0x4a441e82e90c46 0x1a2c1f6804b0d12))))))) (q (q (q (q (q (q (w 0x1146e342e98a4a 0xfac43d852502b2 0xcd602580010d16 0x21ec19a8621015d) (w 0xfac02582e90002 0x9f4286404b8d16 0x6cc108806a815f 0x1a2c00e804b089e)) (q (w 0xcc405a830c803b 0x52c05783a48097 0x2be3ef854100d7 0xe7a052c0a51285) (w 0x24820a5c37906fe 0x6aa13ec83d0002 0x3dc054413b8276 0x1f0464a8d7c8153))) (q (q (w 0x19143d0879d0e9e 0x26446be41ab84b6 0x6ac70a86750ce2 0x191425480f704b6) (w 0x53e0a78ce88357 0x33a2174c4ab09b5 0x3dc2d18533139e 0xdf408583c0866b)) (q (w 0x8c61188ce886fb 0x105a071c0e30261 0x4c61e28ac11706 0x21c42358d0d1059) (w 0x21421c8cd2110b6 0x5721d0c3910c3e 0xc94116832b0476 0x142c11480430542)))) (q (q (q (w 0x214460583a10722 0x6cc15f415d8722 0x216c000886310e2 0x576416815d07b6) (w 0x57211dc3330aa1 0x6fa0aec68b01be 0x35420041bf87a6 0x8a42248c1d08a2)) (q (w 0x33ec05984a281ab 0x42059ce331c1a 0xa5a1c8c11b0282 0xf1613c83a18516) (w 0xb5a1eac37b1415 0x12c42c1811714e6 0x5760ae886c85af 0x25f40454417835e))) (q (q (w 0xa7c16e8bc08117 0x2ce3f180b285bb 0x106e1b586970369 0xd92213c3db03ad) (w 0x5a0dec1bd0b2e 0x2bac1c7442d9a02 0x4f2217c6750cda 0x15440be817700c6)) (q (w 0x7d60fa815c827b 0x572219c24b0759 0x1134079443586ce 0x1f9c57b8e090316) (w 0x135424540f38ee2 0x25c472e88908317 0x10ee54f89708873 0x259c11480430549))))) (q (q (q (q (w 0x10ec497861d0c46 0xc5442742a592e2 0x252421c89710a02 0x2adc21c4315854a) (w 0xc544b38623125e 0x284486443b92e2 0x188c497843b01a2 0x213a068c31512ce)) (q (w 0x18744978501156e 0xa944a4843912e2 0x25c421c82a501a2 0x446088815c81a3) (w 0x92e1ab824b0935 0xa96031817b1b3d 0x57218ac1f302b9 0x132439b443999be))) (q (q (w 0x10f63c383a28877 0x30604e829f0181 0xa7e00081dd105d 0x10fe446842b10f6) (w 0x20ba14fc29f1119 0x1f9c36d815b0106 0x22142d186970d4a 0x10541f0815d11ce)) (q (w 0xa7c43d83e70852 0x7421f888f0c82 0x604174415b911a 0x100c20286a505a2) (w 0x60634b875f0fce 0x5ce0bb84df02e5 0x220a0bbc37b0521 0x22341f3815b024a)))) (q (q (q (w 0x22341f682c88523 0x494148887b01a2 0x56e0ad8883111a 0x18cc32086ad111d) (w 0xba60d98be88523 0x34417482c910f5 0x342174c15b0646 0xc8e1f3887b0592)) (q (w 0x3845a9859d0379 0xd2405a80c31c96 0x5741df81af092a 0x221441785151b12) (w 0xa4434b83e10156 0x157c1748883003a 0x3440e188e717d2 0xc5c447415b82b6))) (q (q (w 0xa7c43d415b82b6 0x56e174888302b6 0x56e0ad83ed0645 0x27ba08ec11d02b9) (w 0x25944a1834b00f2 0x6be46e881b122e 0x3420deca2f137d 0x84406841c380c2)) (q (w 0xa7e35c80d08523 0x158c28a800b16ed 0x28c528400b81ee 0xba60e484d3015a) (w 0x6f4245866f195d 0x564be8014837b 0x1874425815904f9 0x7ec04680ad0a0e)))))) (q (q (q (q (q (w 0x131426487210f92 0x149467d8e0d1482 0x122c0e487cb0c82 0x20ec00a876f090a) (w 0x9f61a386bf0fe2 0x2c6c23e8d011069 0x92431682db135e 0x2b405182f505e6)) (q (w 0x1f2c3208525011a 0xd1c00a876f0916 0x3a5c39a87250d7e 0xe5441d87f11c66) (w 0x23613e87ed0e9e 0x14c417984f90035 0x168c69f831b085e 0x149404681fb0942))) (q (q (w 0x122c0e487cb0c82 0x1afc00a876f090a 0x1f9c36d8725068e 0x38cc74b87950e3e) (w 0x1d3c1ca883b0fe2 0x20bc426827d0fda 0xc6c32882e88037 0x110c74a8deb0d6e)) (q (w 0x1fb4242874f0e4a 0x6f400a827d0ede 0xd1c320801b049e 0x20ec3f880d10d7e) (w 0xb440a2401b909a 0x2e92046c403080a 0x76c0a841458432 0x9020a8c1d902d6)))) (q (q (q (w 0x190c352416b84c2 0xcdc19741bd8b3e 0xbec108807c83b3 0x100c21d82d880fb) (w 0x7cc187813083b7 0x246c07c815d06c2 0x7cc09840f99042 0x260c074413186c2)) (q (w 0x4c40ae80f3093e 0x3e43f686a70b3a 0x1afc1b488211236 0x36434d85ed1b9e) (w 0x36648480d10c4a 0x260401b84d70fd9 0xbd2074c369088a 0x13d43a084cb0146))) (q (q (w 0x11342258c130d2a 0x317c0da84e50e96 0x96c5ac8e6f068e 0xc07488e701b2) (w 0x34435f8dcf0c4a 0x208448d85ed1212 0x8ba001c3690d36 0xc3c0ae40d984ce)) (q (w 0x34c1cc812081f3 0xa72069c2351aa2 0x9bc53241218e92 0xd9c0dd41b58bd2) (w 0x2f043e641f382ba 0x105451b8b3e83f7 0x2cfc0fd422f9616 0x291c6f741fb98da))))) (q (q (q (q (w 0xb5416985e48493 0x1a141b8851500ea 0x23844a882f505e2 0x31c0d281410486) (w 0x246c33387cd0746 0x31b41f283b11042 0x8bc4738229014e 0x1d64b182d7128a)) (q (w 0x1c9403a828b0e21 0x168c35287e10fda 0x25141a186410d2e 0x8bc16b83b111ce) (w 0x31b434d80d107ca 0x18944b18229014e 0xf5436d8b9680eb 0x3842d186a70fce))) (q (q (w 0xe8c4a28633094a 0x9bc0da87110bf6 0x5cc2d18d0e834b 0xc9428e80db128a) (w 0x19041c281c50cfe 0x1f341d1814103ee 0xabc12481a50cce 0x31b40ce869b01a2)) (q (w 0x18944b18229014e 0x1d4484834b0d7e 0x7ac49d81748283 0x19040248c93048e) (w 0xd2c12181f70576 0x91417a40498b46 0x69c1e187250d92 0x239c3f684d501f6)))) (q (q (q (w 0x2c5c3538c930a62 0xa5c2fd8633094a 0x48c39786db0092 0x8a42d1851501e6) (w 0x1a14063803d0696 0x2514512832c807b 0x1f341518951007a 0x208448d82af0cce)) (q (w 0x258c11480a718da 0x1d448486bf0c4a 0xf60a083d311c2 0x2bdc07580fb0a59) (w 0x1b6c3bb85130a62 0x324c07987ed07aa 0x18cc25285a30d4e 0x6d438885fb128a))) (q (q (w 0x238401e822304de 0x1afc1a5814107a6 0x258c11480751212 0xf6410891b0c4a) (w 0x1264b181f71bf9 0xabc6fe81ad081d 0x1940a34075800e 0x3ae0e0815c818f)) (q (w 0x17b46e38247018d 0x34418880070092 0x12603a83d306ee 0x8e403ac46d01a1) (w 0x1e3128006818f 0x11c26e820d12a1 0xbf40b340fb9256 0x40c089825903f6)))))))) (q (q (q (q (q (q (q (w 0x258c0248667148e 0x9ca091c3d3000e 0x14c407d855f094a 0x25440fe8515176a) (w 0x271c3f386db1872 0x25142d180e10d7e 0x1a5c087815d022e 0x390c4b780c711ce)) (q (w 0x9ac16e85e90712 0x24240e780d10182 0x199c00389630762 0x48c1bb83d30092) (w 0x239c1bf83b8800f 0x272024c443088a 0x10440cb864b0096 0x1024170828504da))) (q (q (w 0xdec004800f06fe 0x3322004c26b0112 0xb3c0b5400f8092 0x1ddc0078403111a) (w 0x271c3f087ed0eb6 0x24244a280490d7e 0xe7c1d18351022e 0x2447383710d2e)) (q (w 0x94c4b783d102ba 0x23841bd808904d6 0x91c6844009800e 0x3e02e820306b2) (w 0x258c05f82ff0361 0x3c49580498c46 0x1fb43bb8cc9111a 0x1afc004866718aa)))) (q (q (q (w 0x3e00388e1088a 0x258a024c0491119 0x1dbc3f1870d070e 0x12cc49580491992) (w 0x1a5c222800f128a 0x5743e6867d11ce 0x2fc41d383a30296 0x199c00388e107a2)) (q (w 0x622007c6bf0012 0x28e46e7834b06fe 0x9c420781f7111a 0x1a6c00388e1001e) (w 0xe2a007c9090d7e 0x1261a889710846 0xd441948c770309 0x260048667001e))) (q (q (w 0x9fc1e6841f18d9 0x31b4207839e801f 0x2422025ca39083e 0x2542024c6bf0092) (w 0x14cc29885471872 0x283433340898bd2 0x185c4b1888d04e2 0x239c00388e109fe)) (q (w 0x12c1a8890906fe 0x2fe007896f0012 0x17f402e83030069 0x9c41d1867b18da) (w 0x13fc30b8963111a 0xdfc473800711c2 0x2402583511212 0xd605f800f12de))))) (q (q (q (q (w 0x17608b84b717d5 0xd41bd802918d9 0x2427f888d04e2 0x1c47083511212) (w 0x25bc025837f11ce 0x2241dd4029801e 0x1f340fd80e1050e 0x1a0c0148a27087a)) (q (w 0x25142d184a5043a 0x185c4b1803500ba 0x2427f888d04e2 0x1b6c4cd835502ba) (w 0x1d6c20182cf0fce 0xd4448484450fc2 0x1c47083710d2e 0x25bc025837f11ce))) (q (q (w 0x1744a28c55001e 0x9c430b8963006a 0x242447384ff111a 0xd541a8837f02ba) (w 0x25bc00480490096 0x2600388e1001e 0xee40fd8d3b047d 0x199c08185e905c2)) (q (w 0xde41bf839303be 0x7dc00483e9000e 0x8fc04a8084801f 0xa60fb81fb058a) (w 0x100c34b81cd12dd 0x44c0818029059e 0x11141b883e9021e 0x239c03887530e02)))) (q (q (q (w 0xf944848a1d001e 0xa6004800711c2 0x19ec1d584ff12dd 0x3c47380290782) (w 0x23841f28909143a 0x25ba014c009000e 0xd5413f815d14e2 0x1c43a987e30052)) (q (w 0x1c470800f11ce 0x241f28909143a 0x1042014c167001f 0xe4c03d866705c2) (w 0x2c5c473837906fe 0x18cc1c0896f0d7e 0x3c114834b0052 0x242450e800711c2))) (q (q (w 0x3e0fb800907ca 0xa64b78dcf1631 0x2874013c34b004e 0x1c47088e7001e) (w 0xd600483e51212 0xcc418680b50699 0x572024c2e10772 0x199c1c9404b8262)) (q (w 0xd606880350092 0x25bc30d803d1b8d 0x3c4b18a1d052a 0xd4207820902ba) (w 0xa201ac00901a2 0x9c47340298696 0x287400388e1006a 0x3c00483e51212)))))) (q (q (q (q (q (w 0x9fc01488e6804f 0x1c470802706fe 0x241f28909143a 0x3c3254007801e) (w 0x13a003c201000e 0x45c004c51b03aa 0x1e0038945001f 0x9e29e8cb300d5)) (q (w 0xa64848b1711c1 0xc41c8816519e9 0xfa450d83011a12 0x46c12b866700d2) (w 0x414242403192a2 0xd635f876d090e 0x18944908ab71105 0x21044a189450c46))) (q (q (w 0x338c743403d8a12 0x82024cd0d1106 0x12442080d10c3e 0x142c1de8060809f) (w 0x8a4116868b08d6 0x34401e804f01ce 0x57201ec0491082 0xd840ae4049883a)) (q (w 0x17601e8944809f 0x34a030c4450765 0x1ae11a85250132 0x342038c4cf17e5) (w 0x2441e3407b811e 0x1361e78377009a 0x21602e8001007d 0x6cc09282bf07ed)))) (q (q (q (w 0xe04068847b12c6 0x8415783890c4a 0x2262d7803f01a2 0x1f2047c3cb02b9) (w 0x17423d80d10366 0x1c44b1407d8002 0x402e862500fa 0x19fa010c0d10042)) (q (w 0x343473a40718a1a 0xfc064841919c6 0x25f4059407d8042 0xa0c0e9854e8123) (w 0xa5c2fc84c10bc2 0xdc319863f0c6a 0x1fc400f8697088a 0x56441e86bf1076))) (q (q (w 0x145401d801b04ea 0x1f442680b91086 0x20d41b481b3007a 0x84344855f1a02) (w 0x2ce10882a68133 0xa4c15481f10055 0x20dc1b080b30452 0xec0ae830f0132)) (q (w 0xf400d851504ea 0x210c2af81b306d2 0x340405c8689106a 0x3440ac807d109a) (w 0x1994164402b8042 0x8406881590056 0x1274079402b81be 0x1afc57989830daa))))) (q (q (q (q (w 0x1ca01dc5a301fa 0x72a01ec0611636 0x1a5c4c083b50c7e 0xda435f801f088a) (w 0x1f9c3a2875b1336 0x134a030cb591306 0xbd4609844d0146 0xda4010834703f2)) (q (w 0x1dc457b874b0e82 0x1ce35f8b591306 0xf41da80cb15a1 0xda400f899b0eb6) (w 0xed201ec697088a 0x314c0e3875f0eaa 0xf43b68035090e 0x8400f84450d2e))) (q (q (w 0x8f201ac3690d7e 0x23fa01ec22900a2 0x2dc288407d80ba 0x1e00e80068133) (w 0x54a051c3eb0645 0x47c0c740b38ace 0x2de123853a816b 0xfe2053c229014d)) (q (w 0x19f409f40bf8a3a 0x1164cf80448183 0x4f2063c42b01a9 0x1a1409d40cb87ba) (w 0x1de002807681a7 0x362200cc5630031 0xea401740d58ac6 0x2a600080a8805f)))) (q (q (q (w 0x342073c6bf01e5 0x117406840f388c6 0x40e12a80d081f7 0x342082c47301a1) (w 0x119c068411388ca 0x48e23880d08237 0x342098c46f01a1 0x1adc068413b8d76)) (q (w 0x34635a80d0827b 0x57209fc19102b9 0x6340ae41418326 0x52e0ca815c828f) (w 0x572087c10f02b9 0x4240ae4107820e 0x406080815c8213 0x5720a9c42902b9))) (q (q (w 0x10940ae41658862 0x5ae105815c82cf 0x5720b9c20f02b9 0x2040ae410d821a) (w 0x6260ff815c8103 0x5720c6c38d02b9 0x6ec0ae418f86aa 0x5760dc815c8323)) (q (w 0x21a0c9c19d0335 0x6740934087833a 0x6560ce8382824f 0x24120cdc19d0a95) (w 0x32a20cec8fb0c32 0xa7c508855501b6 0x36e19b81b70ab6 0x240401789a3119d))))))) (q (q (q (q (q (w 0x11c47d813501b6 0x101c14f402f833a 0x267c43d404781a2 0x112017c159005e) (w 0xbe058802f0a4a 0x144c48081b702c1 0x14cc5978a430b3a 0x5544c7874d1362)) (q (w 0x159c01788b501ee 0xcac25288cf11f6 0x131a06dc68b07be 0x36c15e82ab0172) (w 0x343441c40db8d16 0x301206dc15901b6 0x340434488cf029e 0x20e401788b501b6))) (q (q (w 0xbe0ac88fb1a1a 0x36e22185bd053d 0xeba09ac2270189 0xbc058414f87be) (w 0x103204bc097005f 0x19fc02780b18b32 0x131c21b829e82c3 0x56405c850b0522)) (q (w 0x8a401785250d16 0x19fa04bc097120a 0xbc13140b18162 0x194409e402f812e) (w 0xbc064807c812f 0x2e62b28b7c805f 0x67608881f50a85 0x11a0d2c2fb1489)))) (q (q (q (w 0xbc48440478522 0x6b61298b06834f 0x155a0dac0f3053d 0x2720dcc4c70b22) (w 0x126a089c11b0226 0x44a0ddc41702a6 0xcdc06841c180c6 0x71e29c8cc6838b)) (q (w 0x9a016c02d01d5 0x9e08e818f03ea 0x6720b3c1670d5d 0xb7c205418f805a) (w 0x74e0798498839b 0x55a0efc1b30349 0x38e36e875901c6 0x10320abc4430385))) (q (q (w 0x7320a3c04f028e 0x48c0a341cd8262 0x25e2218096828f 0x1020f8c1dd12c5) (w 0xf4c18f81bf04ce 0x11ec06480a4837f 0x24120f8c96303e2 0x33820f8c1f1168a)) (q (w 0xd4c27741f78436 0x44a0fcc493092a 0x7fe24d81fd86b6 0x6240b9837507f9) (w 0x3cc02642018826 0x2bc0d4802c809b 0x9e08e802703ea 0xdd4016c213053d))))) (q (q (q (w 0x40c09e40af892e 0x7c60f889628353 0x10ca00cc019173d 0xa7a101c4fb0aa6) (w 0xa441a0420981f6 0xa7a106c2470417 0x44c24b420f8226 0x66410c81d88423)) (q (w 0x18a40ac892683b3 0x3dc00c41599112 0x6360c684388033 0x2414881710681) (w 0x258c055808303a2 0x80c4828021108e 0x7ac0cc820a8013 0x1dc40f788f314ee))) (q (w 0x2402e8af31306 0x2ac44488dd0696 0x844238d0d0536 0x24140c681f11186) (w 0x4c9630406 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5704785945),(1,9150449820414647918645),(2,106115154387097),(3,12147957804),(4,139103522553900),(5,37782916774056083151298585),(6,122060287901856),(7,14295670937),(8,10872832132),(10,1032480683002303678082615451654),(11,16644497448),(12,27808503967441504933453830),(13,76167934828761751721713688),(14,16711589932),(15,974901),(16,532505),(17,129659803073003585993244677),(18,100616656592982),(19,68916630877785509712986140),(20,614076294640081490859656699952),(21,136904566120501),(22,1556639),(23,16711680064),(24,5030602146444013244481701373853782),(25,309521885785477477703784570905),(26,1393932698822381789674710373147069850455162884),(27,174245343241615820743776593765341340041222),(28,37782141979266044318375961),(29,37782068102213908239196166),(30,71939535839743625263366246),(31,16979787800),(32,905319193217540233),(33,16711852231),(34,1121522215525195878),(35,103),(36,103916399665180),(37,9150575955292564324380),(38,106115490046133),(39,103916398542876),(40,1031441426146566246),(41,7969952807730374058132),(42,968378385838825619),(44,124259109626037),(45,8449478081653469487237),(46,14227767361),(48,309504959495711182306547105820),(53,1117009817590079637),(54,900803498022609028),(56,1017930625720795268),(57,2535568615152018394434138439647238),(58,12819325111),(59,529896673720650313291829190789),(60,8458074315424676841647544096595974),(61,1581239),(62,14228652116),(63,79724056453164),(64,79724055724060),(65,16711614617),(66,139102449238081),(67,77524428496925),(68,9335011851584909254700),(69,1032480683002218102542064394246),(70,3501383071578177821898116451357111458084290566),(71,139102515462172),(72,1032480683002303678082615418886),(75,909375),(76,14027391117),(78,11678236816),(80,136902688121001),(81,1121498024188772392),(82,1026937276159164516),(83,1031434827734229094),(84,215427258686286506518579978246),(85,16711884953),(86,13577380159482920968209),(87,869299194304921644),(88,1017917982008369330),(89,12544200348022356516869),(90,8707894644215914078341),(91,122059280818321),(92,84628017435285878737109000),(93,8449581680390569140357),(95,1026941675615199379),(96,8449559148646590742674),(99,9335083931726855446630),(100,2040021),(101,7969817694243189366932),(102,68627115124944209421714900572740681747),(104,1949918),(105,11437373174605322534943),(106,37783433354947741056475161),(107,1387138925356883993),(108,1071980968410472550),(109,778303),(111,2039961),(113,324019846545638386729469533240335502350885429773926404),(114,1387164214527172653),(115,126941823042827803957633030),(116,174245343241704953635752339705796732583942),(117,8117414157133011845148),(121,12953575607),(122,74961850271670664969748626),(124,1810460),(125,12953575611),(128,84122639949852),(129,16040452198),(130,12819292335),(131,99515802738716),(132,117107988783132),(134,84122639835164),(135,99516071190556),(136,117108257234972),(137,12953575568),(138,1783494180170465346),(140,119989614136321549866778630),(141,12953575583),(142,117110136283164),(144,74960522083562314831790182),(145,12819325087),(146,16711852216),(147,7822230217109191819293),(148,16711885001),(150,63144577098891860802585477897967943684),(151,122060287942816),(152,12819325103),(154,7416383839136319111304),(157,15973728446),(158,1949886),(159,102814740275228),(160,10403078172),(162,869298093988061337),(163,842270997523824668),(164,102266795630643),(165,12550627356),(166,819742003801809042),(167,136903627563177),(168,8117526759219196526743),(169,106115557138460),(171,63),(172,136904499855460),(173,136901345738792),(174,8117288053044910587932),(176,8338784108062200659996),(177,990910129817174168),(178,139101174472732),(179,139102986395676),(180,3210012722242485723161),(181,106113677860892),(182,968384433085423718),(183,9298190445227428069421),(185,106113677795356),(187,115460868956262),(188,125908175773859),(189,7969822190145161552008),(192,571695147480755868290649956702293539815430),(193,124824727087445609443172371),(194,16644866216),(195,11806492703663564595232),(196,106113677910044),(197,980545229902249591290873487366),(198,16978903068),(199,37887460544837385395974921558212902940),(200,8117414157133414563868),(201,837756402512576541),(202,9298010295745848385565),(204,2072797),(205,7084401006900702191645),(206,972894630654976028),(208,74961813360159871294709908),(210,14497259668),(211,1572928),(212,12752117862),(213,37782658488106155097038873),(214,115459929432166),(215,41875306781556070081937163126869139488),(216,8449437544858776707205),(217,16711885013),(218,14899749047),(219,16711885015),(220,8191349783005369000086),(221,869295895300407324),(222,14020088513049668526157),(223,497707210827412257289115164774),(224,869299742785609865),(225,190),(226,1949911),(227,121509458256021),(229,52174673558423494105301199908495392791),(230,846779546229661740),(231,100617461948569),(232,16980353237),(233,869295895434625184),(234,14564368537),(235,16711753912),(236,139102650900633),(237,427414925729758034899672418378553712017442),(238,16711590041),(239,16711852180),(241,16711581748),(242,139103523479597),(243,477433792404406302),(246,85837127659277656353087508),(248,15302303844),(249,66498041242677669202853916),(250,14832803868),(251,869298094524932241),(252,869299194305118252),(253,74961850240137769990111364),(254,106115691323436),(255,7121303503347157041196),(256,7121289990349183615004),(258,16711688345),(259,12953329823),(260,14899749051),(261,14765719712),(262,120959769247897),(263,14899749008),(264,869298093987987600),(265,1826975),(266,7674714822310257369228),(267,14430150806),(268,12953329817),(269,12953329809),(271,14967038111),(272,5030515483991691649145728937426988),(274,109961364152344),(275,14027399313),(276,15369789542),(278,124258102853734),(279,9150616490990028365977),(280,3468379745757912539161),(281,14832836817),(283,16643440680),(285,131404458631321),(291,14564270233),(293,9334921797191528087596),(296,1026938376207794262),(299,118210990497894),(304,92919941062758),(306,96218610196582),(314,125905424130092),(315,968389382095683686),(317,1031448572972048517),(320,125905155432492),(324,1117018613817434277),(325,16913375277),(326,1031427680908894356),(327,1031441426146426982),(328,223),(331,129757741351014),(332,139103523536941),(333,16711606425),(334,7121267469050499432550),(335,1818814),(336,8338820134109770432614),(338,534854781291855228594036088977),(341,125907370295398),(342,16980410413),(344,15302197351),(345,69217792367483099657945190),(346,8191327264457543041126),(347,10201563160),(348,1387155418434150425),(352,1474612),(357,963886878691082305),(369,999917878022512785),(370,95668988559405),(371,102266259726381),(374,139102516584492),(375,14564384969),(379,14564384921),(380,14564384981),(381,1810645),(386,6936768498718703976492),(387,74960411407617965010485350),(388,1867817),(389,130857252995174),(393,14227767348),(394,10805780508),(395,16980123829),(398,999917877955133584),(400,8191345279952812712080),(402,8338820134109770457190),(403,131403519107230),(410,309511609325629358112036331545),(411,1827031),(412,11806492703664504168489),(413,120960776274080),(414,122060556402833),(416,122060556402848),(418,7010587004609315938448),(424,106115557138476),(427,106114751733804),(428,97318121750572),(429,106114751537196),(430,7416419872882147139734),(431,105564995911725),(433,864788446912315437),(434,122060556337312),(438,999920078052524192),(439,396363501016621075),(441,12550824068),(442,106114751643692),(446,8449568155845845475372),(448,139104127590444),(461,56826413396897592673140780),(462,9187347846801814454316),(464,1135033011185434669),(470,2072764),(471,16711868600),(472,8449478081654275063852),(480,8449455562006669197356),(482,9298190436981426405421),(484,106114751733918),(490,125908175724707),(511,4353823461293957480455),(512,125906229436562),(523,12953329692),(525,4722929465262216683556),(528,139102516633644),(531,136902688121015),(534,12282306600),(537,16980123692),(538,106115556016156),(556,1031424932129742981),(557,125908175700070),(559,139103523274797),(564,117109935071334),(570,614075690251206373215461998694),(571,5030515483991544079695638906830950),(575,3166831053069703132748883200831401373210902534),(576,19042721724462630468452358),(577,163424709612943488351884935172),(592,1783450743219552262),(595,1765436344710070278),(605,7121271974842505527324),(609,179227241021511),(610,220459195531330),(611,14362935495),(615,15369674953),(616,3501320452976240419227020895364778458119012358),(617,13903864545800483934175238),(620,32039338422143145293692932),(626,316950432973871928406599704612),(630,4612172457768638652436),(631,12953436321),(632,116559507660884),(637,2072812),(642,16980074677),(645,9187509989582472282214),(646,117112149655684),(647,14020102025497818136621),(651,761200156045508710),(661,139102516355219),(667,990910678767501457),(680,11678261401),(692,16644866248),(744,1116992224732946578),(763,999920077649633427),(767,9150648035979568783506),(809,139103120826522),(835,136903694557337),(847,119997251088368065889673222),(866,14499438098204019703812),(874,93394242494713510052266004),(877,3449173),(886,125354526449688),(894,3481969),(896,3416379),(909,3547421),(916,1396149973036736550),(931,2531609),(932,136351724232836),(938,3449143),(941,3383611),(942,3252551),(949,109412279795844),(955,3547457),(977,3383639),(990,15237560108916392214578),(998,136350314676356),(1001,16711688375),(1009,3416445),(1017,1026913082406707240),(1139,1523770),(1214,3416373),(1217,3449141),(1220,864796144299327633),(1229,3383607),(1231,16711590057),(1232,15168135315),(1233,16711606453),(1235,136903493345433),(1239,169328750534676),(1240,3514709),(1244,1387164214258737193),(1246,1387164214124494893),(1247,1387137825644060713),(1253,1031440876323504291),(1260,15168348338),(1265,124259109585043),(1268,3136225745947647483926),(1277,136903694672025),(1300,101716168220724),(1308,846777897163366547),(1310,14020088513050138288157),(1321,316950433490412276672071237644),(1334,1076461477756739720),(1362,869297544769233046),(1363,828759099802149000),(1372,16644374629),(1381,10805829785),(1386,1062975421309165769),(1387,136902688120985),(1389,1711438235534327859),(1394,2548021),(1398,279253417023684628),(1401,1387155418165714973),(1403,1441222253865263151),(1406,1031448573777354885),(1409,139102516707476),(1438,30528587061584316315639828),(1439,1117018613817319570),(1442,16711688373),(1444,136903493230745),(1447,11437373172956055093273),(1452,169328482099236),(1482,1026913077574344741),(1494,11437445230550093045801),(1514,117659959255191),(1529,16644636713),(1530,16711868617),(1550,869298094457921684),(1554,869298094457921700),(1584,14056833363716612964420),(1587,15168086163),(1590,136351590015108),(1615,1026941675816788168),(1617,15384967403578830790681),(1625,990910679572963476),(1630,9335169494620203024412),(1636,1441220604597878825),(1637,2398342472200383283220),(1646,2393542227302386202213211216969736),(1650,1062975421309157576),(1654,103367511432038939215175750),(1655,4381530368342877992108847482986632),(1661,208915800236139),(1664,16711606441),(1670,16711491737),(1671,48663987168981027150897200),(1675,2287643992258494275606),(1680,16711688361),(1684,1117009817724272789),(1692,122060555853971),(1738,60453080143750191348121732),(1743,4381530368342878032642343640907921),(1744,12482699315),(1745,3210116308882340356121),(1753,37782658519623655907237908),(1756,8449599694786998206597),(1763,15302459433),(1764,11437373172956055117849),(1765,125357748715560),(1772,900819987810664489),(1798,1711438235534270541),(1800,65288783422205408773832849),(1804,1117014211944939548),(1814,15827702745755375796232),(1817,169330495365139),(1823,16980353052)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2442044 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x5c61a08acb0325 0xdd2004c2ad0011 0x2ba0f7c4970426 0x241420b80af81f6) (w 0x1e43b74203809e 0x43400840799992 0x18c1cd817d02f6 0x1e444483f506b2)) (q (w 0x48c098809d0102 0x259448b881b0886 0x2ac18a804f0012 0x7c44618021108e) (w 0x876686888880c7 0x27c04e82b10205 0x1e4226844b09a6 0x84c10e82af035e))) (q (q (w 0x174031813d053e 0x259435f89171036 0xea401088470012 0x17610181f11186) (w 0x2372031c11103bd 0x2ac031805d13f6 0x258c1018021108e 0xd040dc855a80bb)) (q (w 0x6dc19b8bad056a 0x1d144a6812b1336 0x222415c80a913d2 0x126c1f983f1108e) (w 0x230c40d811b06ea 0x105c1ce88dd03e2 0x18e4a18443086a 0x2a44a6821f053d)))) (q (q (q (w 0x125c1f98375108e 0x230c40d806303f2 0x105c1ce88dd03e2 0x327a031c943086a) (w 0x44c0d7c1f5044e 0x6cc20b81f50676 0xd040f788f300c6 0x105c03181b303ea)) (q (w 0x72a031c8f3086a 0x26bc66587450eb6 0xdc01a863f01fe 0x1a5c1b5807900c2) (w 0x1dba01ac6bf0042 0xde35f8cc90122 0x211a01ac4450069 0x18c482802101be))) (q (q (w 0x63a02ec96300ba 0x1860fa81d50222 0x18e1ee8e110689 0xfcc24d81fd0929) (w 0x80203cc43502d6 0x241207fc43507b6 0x2e520b5c963040a 0x2ac32080730d0e)) (q (w 0x244b2805d1036 0x23744b181f11186 0x34840ac405d82d6 0x258c4238021120a) (w 0x5661f881248157 0xa6c02ec05d0155 0x258c01088470157 0x109c493416b920a))))) (q (q (q (q (w 0x1740b588890c52 0x2ac4b1416b92c6 0xb41e440a5814a 0x3cc1eb802d8932) (w 0x41403140ab882e 0x4440ea8cb30196 0x840fa8847062a 0x5ac0558905014a)) (q (w 0x2bdc0c5405d80ba 0x22c4c1876f0d3e 0x237435f834b01ce 0x244b289171036) (w 0x222402e81f11186 0x55c01b4063920a 0x245c40d89a71286 0x84423800912ca))) (q (q (w 0x18c4b181f11186 0x222201bc889120a 0xcdc10440639b8e 0x296171820e8117) (w 0x211c00c894d066e 0x168c031812915ae 0x2594461805d1036 0x7c446e80370012)) (q (w 0x1ec4b180c91286 0x2d244a14037806e 0x206c010803b108e 0x244b281f11186) (w 0x20c423406380ba 0x168c1d7894d0032 0x24140ac83f11286 0x244b2881b00c6)))) (q (q (q (w 0xdc02e81f11186 0x6608185508013 0x2646e800912c5 0x258c0048d01006d) (w 0xde10981b48013 0xd0202ec1d30792 0x18946e5406381f2 0x130c67640838012)) (q (w 0x1a9c0f3875d0a4e 0x1f9c0698695022a 0x17bc4cd87a30f7a 0x1d144c18617095a) (w 0xda400f8b5909ca 0x2b2055c5150c76 0xd3c2458485012e 0x1bf40698af70942))) (q (q (w 0x1fb43f4899b0eee 0x38cc08c812d0fc2 0x97c126863b06d2 0x3b409c80cc812f) (w 0x33ec26284d90e26 0x266c3f380d31c1a 0x97c04b87451306 0xda428a80ab049a)) (q (w 0xccc091809c812f 0x2b631288768157 0xd040ba833717a9 0xd0411d829e8197) (w 0xbdc0cc8337038a 0x34e0cc8340819b 0x154404e81990a6d 0x25ba073c2470206)))))) (q (q (q (q (q (w 0x21da076c01d05da 0x37c41741158536 0x2234184887b0042 0x45c02940df8612) (w 0x754295817080a7 0x2ac14f411783a2 0x2382055c337038a 0x3434001c96f0006)) (q (w 0x48e00382c10233 0x13c0a381cd0139 0x4b66868016809f 0x51e0918139855e) (w 0x3a401d8623012d 0x7431d86bf0582 0x1fc441d82b71096 0xb2c03e8001106a))) (q (q (w 0x25c157842c812f 0x940914097828e 0x37c0d380970a8a 0x3e419e41238012) (w 0x3a401d88e70156 0x1fc441d8337106a 0x1afc31d884b036e 0xb0403e8001056e)) (q (w 0x4425801d029e 0x2406f809700fa 0x68204bc123034e 0x2ae0ee8315021e) (w 0x1a41238cef06b9 0x48e1098d0f01d3 0x174404d83630599 0x7740bd80e91b3e)))) (q (q (q (w 0x4ea04dc069048e 0x1544244844314da 0x1a4091809b03d6 0x188c3f6892b0eee) (w 0x77405585a30a1e 0x1afc08c82c11452 0x2432280df068e 0x31843524069834e)) (q (w 0x1a4686896e8137 0x37c157812d01be 0xc430b800880d3 0xc16086231256) (w 0x15140128d0d0012 0x1f404b806901be 0x20cc4cf884a804b 0x406f801b0002))) (q (q (w 0x69c012807d012e 0x39c56580d28037 0x96123829101a2 0x254459e892b008e) (w 0xb0468688e101fa 0xfc09c818d000e 0x401f80cd0002 0x26414883648063)) (q (w 0xc4004406981d6 0x37c00d81a700fa 0x4f410980e68063 0xab4018407d853e) (w 0x28a4029401b8036 0x2d2400b80030582 0x37c157800903aa 0x32400140318036))))) (q (q (q (q (w 0x14e010884a8007 0x212c41a83df0249 0xea400140978042 0x14c05181248007) (w 0xc400182c1055e 0x37c0d3801b0012 0x69c06f8031012e 0x45c32940038036)) (q (w 0x108416080890522 0x79434d808f01da 0xe00d8003034e 0x6e00180790309) (w 0x2400d8625105d 0x74003884a8037 0x220c4be89b88063 0x14e6e48da30ea6))) (q (q (w 0x7c07b83ff0151 0x1e4312888480f3 0x10d405788e709e2 0x241608003082e) (w 0x20c17780a480f3 0x6c0018079066e 0x6c00e81848037 0x105c17780628037)) (q (w 0x376443b4063866e 0x22607f80ac80f3 0x3cc24b803706e9 0x105c04488e1006f) (w 0x24001801b086a 0xdd40d782108037 0x6cc1a0833b0426 0xc20b843503ea)))) (q (q (q (w 0x64427080ca8113 0x444030819d0676 0x7d4001841703aa 0xfec0ff822080c3) (w 0x10d4013808900c2 0x6c01b8003082e 0x6e0018417086a 0x20ba013cad70005)) (q (w 0x9e04180270dda 0x2d3a01bc6231259 0x2fd4442823101b6 0x26f43a2899b0c4a) (w 0x13c4004801b06d2 0xb0401380090106 0x186184888e804f 0x9e00480271571))) (q (q (w 0x70a041c62502b5 0x20c55c408981f6 0x20ba013c009004e 0x9c0048625022a) (w 0xf6c0eb887e8107 0x223c44188770356 0xc00480830612 0x2ae416080270036)) (q (w 0xf9c470401b8012 0xe240a9804d0976 0x6e00180270036 0x105c0fa81b30415) (w 0x2455c80030036 0x221404588e68037 0x814417800b09da 0x220c3f985a301fa))))))) (q (q (q (q (q (q (w 0x18416080030612 0x6140018b450036 0x85c0a883408017 0x324005401b866e) (w 0xbec00d400b830a 0x84c0f4401b85f2 0x4dc10b8950804f 0x36845a7404d8256)) (q (w 0x4ba030c44301f6 0x86410640838522 0x23e16a808c8117 0x5fc0d1859d03e5) (w 0x26bc20286a501c2 0x1a5c4be87010fc6 0x28e1f782a4812f 0x28449f85671245))) (q (q (w 0x10d2052c95102b2 0x248c16084a9066a 0x28400e893f03ee 0x254446c815907e2) (w 0x1d4c5a788d68153 0x10d40a4809701aa 0x7431d81f70582 0x86c221815907e2)) (q (w 0x3ec47386970226 0xe431188d2812f 0x96c5728b588157 0x2ac46b831300c2) (w 0x239c22181590142 0x343411240ab81f6 0x6ac49140ad8142 0x6ec05582c1127e)))) (q (q (q (w 0xebc0508159086a 0x44c0fb811b0792 0x2a2055c0ad07e2 0xfc41d78097014a) (w 0x65204bc0ad0226 0x7dc0558097133e 0xa7c07d83f10226 0x2dc2b44097836a)) (q (w 0x2414880971096 0x29600181130016 0x100c0de831909a1 0x1d4c3ad87e70766) (w 0xdbc3a289830266 0x12a415c89e91946 0x208448d89450ace 0x2a600f83710d2e))) (q (q (w 0x2a417c81f50679 0x18e04f80631256 0x8ac18c863703b5 0x28f40de8db30153) (w 0x1f9c2d183b30806 0x260c4a2899b0eb6 0x345c06b804d0e8a 0xb0400f806301de)) (q (w 0xdc434b891b07c6 0xb02055c2af046e 0x2a2031c1bb00c6 0xecc2018a3d037a) (w 0x25144cd875b0fce 0x35c02687451306 0xb040ca801f1a2e 0x239c1b886971236))))) (q (q (q (q (w 0x9740af80228153 0x67c25686c50a66 0xb4423f808d094e 0x10140f682d305aa) (w 0x1d6c0c1871b0806 0x1b6c3f087ed0fd6 0x3c42d181810d4a 0x8e32283710d2e)) (q (w 0xd44011801b1289 0x2ac0fb80630152 0x5c11b88211236 0x27c47382af012e) (w 0x5fc0c8402382aa 0x2514070840503ea 0x5a46d18aed0e02 0x123403082c10ea6))) (q (q (w 0x44c10d844307c6 0x3ec47383710d2e 0x18e1578237026e 0xb046e48ae501c9) (w 0x23a046c4350376 0x1c040c084030b4a 0x23e34b87530eaa 0x2f405f85d10585)) (q (w 0xeec14382fb06ca 0xd440198945011e 0x18c0fb808d0152 0x8c4a881370d0a) (w 0x86c34b8371014a 0x44c47383c9013e 0x246c22180fb0236 0xa4404b82371042)))) (q (q (q (w 0x2c15780090006 0x81c19340238386 0x34a2019c4950926 0x64c2cd406384c2) (w 0xbec28d81a51a72 0x25bc0508036811b 0xc011800b0012 0x85403b80868017)) (q (w 0x2c24683ac8047 0x223201bc1c30006 0x368c4a2407797e6 0x23e4a882c111c2) (w 0x126c1ad845f0015 0xc089821b006e 0xce019813c812f 0x25e01b8003012e))) (q (q (w 0x4a4128805300f1 0xebc102868d007e 0xdc0058009024a 0x61400180f30886) (w 0x2c04b842b0582 0xca029c1c30006 0x8a019c1f70226 0x1410c80a30466)) (q (w 0x59410c824b0532 0xcc089811b007e 0xc005803700a6 0x2c001803f03b2) (w 0xfc01b8219005a 0x1600180530016 0x66449582ef0681 0x1a2c04783370c46)))))) (q (q (q (q (q (w 0xb401984430856 0x14c02e80050012 0x26001800b006e 0xb04470804d1a2d) (w 0x10ac0ac81650886 0xdc029805d0066 0xc0058009000a 0x14c01b8003005a)) (q (w 0x1424881c2800b 0xc01b80530066 0x27402080c48007 0x43408087cc800b) (w 0x2e28f82768013 0x124c24d81730225 0x44c0c484948047 0x1a6c70c86ae805b))) (q (q (w 0xd6c01683748067 0x2542011c4350046 0x194090402d80c2 0x158428a809a806f) (w 0x2b5c02f8036807f 0x14e2f68002806f 0xa02ec4cf0005 0x18c6ca405f878a)) (q (w 0xf8c636828f0746 0xb044468afd04f2 0x18600181550452 0x1c2031c2fb1b71) (w 0x8a414780a70512 0x105c03440658006 0x474146806503ea 0x1f32032c00302a6)))) (q (q (q (w 0xa341be83c100c6 0x146c0bb40638006 0x17f2031c0631a52 0xe9463684b70516) (w 0x1a600180630452 0x1c659f828913c5 0x1a6001822900d2 0x90403cc10305cd)) (q (w 0x9bc1bd8287007a 0x1a40708d2919ba 0xdc42b2868500c6 0x6c473805712a2) (w 0x13402880891256 0xc47081550452 0x1ea404f80e280c7 0x16f4109854d013a))) (q (q (w 0x143414f81a90026 0xe8c246867f0a26 0x13420a88e70452 0x144495856500ae) (w 0x2d2009c0030d0a 0xc63683970516 0x1a4234801280d3 0x2384114807106a2)) (q (w 0xc0aa801b12a2 0xf403c81fa8027 0x47c0858cdd050e 0x1594342801301c2) (w 0x24ac00d805712a2 0x239c1b8804d00a2 0x1940318351082a 0x55403082c111c2))))) (q (q (q (q (w 0x8448440138006 0xa009c013007b 0x70424c40518742 0x9d41ab83ef059a) (w 0x28e407a40618006 0x3c42540638006 0xa007c2c10026 0x17f400140138962)) (q (w 0x1a625a800280cb 0xa038c2690005 0x2bf400140798bf6 0x23e56a80028113) (w 0xa04bc9cb0005 0x2ec001409b8566 0x28e59f80028143 0xa052c5ff0005))) (q (q (w 0x16c00140a999ca 0x2ae200800280b7 0xa056c2970005 0xaac00140af851e) (w 0x2ee1148002816b 0xa05fc30b0005 0x6c400140c588b2 0x33613d80028197)) (q (w 0xa069c45b0005 0x30400140db82de 0x37e0bc80028183 0xa053c0a70005) (w 0x142c0014045808a 0x38e1d8800281c3 0xa072c3810005 0xa0400140e784ea)))) (q (q (q (w 0x3ae1ea800281d3 0xa063c0c70005 0xac00140ed851a 0xe11780028057) (w 0x16201ac0530069 0x3e00782c10176 0xc92029c0510039 0x7402f80530086)) (q (w 0x3c0f189a30176 0x27413282c6801f 0x6440c4817300da 0x22421a81f50282) (w 0x7608483570176 0x212a021c14102b9 0x145c116403d807a 0xfec2638089003a))) (q (q (w 0x2ec0fa802302c6 0x3740c9401d815e 0xa7c2cd811b00a7 0x276417d829106e6) (w 0x16605d80890a36 0x22343a680571c59 0x7402c80d701de 0x25442b2804d0712)) (q (w 0x2bc495803d0036 0x238400780511096 0x25443a380b8803b 0x15c00d80ef01ae) (w 0x24ac01e888d0046 0x23841c483fb1096 0x7400780e700ba 0xbc01581e28047)))))))) (q (q (q (q (q (q (w 0x131c145808e8057 0xedc14380bb016a 0x1343a2801b1336 0x23844258b5906d2) (w 0x8c0078243003e 0x3e48d869b003a 0xa7c32981e100a5 0x2c0c03580d28037)) (q (w 0x4e00980af0a36 0x6a00ec1650065 0x146c069829106e6 0x4c00e80770112) (w 0x149405d896f007a 0x840d3807b001e 0x1ec01e400f9096 0x3e064800e8027))) (q (q (w 0x4200dc0bb0541 0x146c4d080df0142 0x8613280be803b 0x8e1ec874908ed) (w 0x2ec11681ad0035 0x2b2c04683148037 0x7540418291003a 0x26a007c00f0176)) (q (w 0x8200ec0cb0a2e 0x4c417240218206 0x30409f80b10822 0x19fc087804901da) (w 0x147c00d402f8176 0x3e4045401b84ae 0xbe1bc802e8067 0x2f40be81c701b5)))) (q (q (q (w 0xbdc18e800d0682 0x594357400d866e 0x1c404b40499c7e 0x21c0338134809b) (w 0x17dc0694053819a 0x123402d80110a46 0x1340cc82910d5e 0x46c08983c900a6)) (q (w 0x2ec01084ef0386 0x460248433001e 0x13ea010ce3f02cd 0x64068404d81ca) (w 0x660cc82910682 0xf940a9810f00c5 0x166c2ce80b280a7 0xc64115817f0906))) (q (q (w 0x1ca420184051256 0x266c3ad89b10016 0x1d143a6812b0a3e 0xe415c89e912a2) (w 0x44c473809f0d2e 0xa4414f844301f6 0xda400789451236 0x2e160884b11c2)) (q (w 0x2402140338066 0x30c1f78aa7003a 0xd9414f8113017a 0x2610c829101f2) (w 0x2400ec6291119 0xa4407c83650132 0xcc495800b0432 0xa4405b820e8013))))) (q (q (q (q (w 0x10e4b7800b0067 0x1841e481950289 0x7408d80fb0432 0x240058291053e) (w 0x26021892b12de 0x1fc1a883750609 0x3ac175876b00a2 0xe44a8851f0aba)) (q (w 0x46c08988e7029a 0x28c081844301f6 0xa4463380d1053e 0x25bc00789450176) (w 0x2e00488e11096 0x1944a884a5007d 0xa2c051892b001a 0xf9405d8c670066))) (q (q (w 0x168c00386410432 0x1a5c007894500a6 0x24005800311ce 0x90c056400392de) (w 0x13c320828b00e6 0x239c0a5859b0cfa 0x246c41082c1006a 0xdb4113896f11c2)) (q (w 0x91c148831501f2 0xc48480011096 0x292003c00f128a 0xc463380098516) (w 0xb0401d80068017 0x238441080bb0016 0xc484800112de 0x2a2003c00f128a)))) (q (q (q (w 0x239c025800b8516 0x208405d82c1006a 0x212c4b788e11236 0x251400189090002) (w 0x3607c8007001e 0xd1c017802911cd 0x1afc00680310c82 0x2424000884b12de)) (q (w 0x3600789450006 0x76410803b0581 0x3400e800b0061 0x447080bb000e) (w 0xc484800f128a 0xa44190400392de 0x2144c48019062a 0x12401089090386))) (q (q (w 0x1e001800f1c7e 0xa4400d802d053d 0x2bcc03b87451336 0x2514425803d0022) (w 0x1c00188e1001e 0x94001400b8582 0xecc143822c801b 0x131c57987451336)) (q (w 0x6414f82f70886 0x3c4a280bb0522 0xda400f80070006 0x2c00688e10582) (w 0x14442a88364800f 0xa7c06889890206 0x212c00681990522 0xc5c28289090002)))))) (q (q (q (q (q (w 0x3c4a28003000e 0x362003c07b0007 0x3072005c0bb0206 0x319c055400d819e) (w 0x1e2008c4b900f2 0xa00cc06901d2 0x20400240138026 0x24c1ad8227024e)) (q (w 0x8640be817b012a 0x3c1ec8037053a 0x6e0018749048e 0x9a00ec0bb02c1) (w 0xce4473401f8286 0x5c410801d09a6 0x1f9c56d401d8006 0x1b54298838f0db6))) (q (q (w 0x129400e80fd0b46 0x27404f822709d6 0x110c0e4801f0082 0x2443b78cc90916) (w 0x2c35f85510696 0x19fc2cc801b1212 0x208405d80190e92 0x25bc16080171236)) (q (w 0x254428a824702aa 0x2514001801302da 0x65c00f4019801e 0x19bc4c189be8037) (w 0x1bc1788a530e7e 0x89c24080050636 0xcfc127809d013e 0x1d40e4801b0aa2)))) (q (q (q (w 0x1dbc4738485030e 0x154400a841b0c82 0x2c19f835f0d7e 0x6412780071212) (w 0x246c41083a90026 0xc00b82af128a 0x4e4b7800f0582 0x24ac0018629002d)) (q (w 0x5602680138026 0x4c02480250079 0xeb403a819a8033 0x64003803d00fa) (w 0x2fcc00a80130006 0x28a003c003002e 0x54c6128c1d020e 0x2a9400683068027))) (q (q (w 0xc1e78457082a 0x3544a8400d800e 0xc1c42580550c82 0x239c34b80f30046) (w 0xf3c00980e3001a 0xc1bb800f128a 0x3600380a712de 0x73c2a881bf0011)) (q (w 0x2c000884b0062 0x3c4a2800d1212 0x5c5f98003000e 0x11d41e340098006) (w 0x212c06283d306ee 0x2406389090002 0xc003800f128a 0x27411380048017))))) (q (q (w 0xd7c04380110aa2 0x32f40e7800b020a 0x44258031018a 0xe2400480c71212) (w 0x251400b82af000e 0x600780bb0006 0x3c0158d2101c1 0x400780450002)) (q (w 0x43e9802a8007 0x400189a30006 0x8e 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2599 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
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
  intro h28 h30 h48 h52 h56 h58 h60 h63 h109 h120 h122 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u109 (R u101 Z1891 101) 109)
  have u103 := (R u109 (R u101 Z1895 101) 109)
  have u97 := (R u109 (R u101 Z1898 101) 109)
  have u117 := (R u109 (R u101 Z1901 101) 109)
  have u45 := (R u109 Z2276 109)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2442044 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3905,(R u1 Z6 1),(R u1 Z6 1)⟩,Z788,(R Z1468 u30 30),Z2594⟩,⟨⟨Z287,Z3988,Z287,Z287⟩,Z909,Z1616,(R u57 Z3013 57)⟩,⟨⟨Z467,Z4071,Z467,Z467⟩,Z1120,(R u37 (R u7 Z1962 7) 37),Z3408⟩,⟨Z602,(R u121 Z1276 121),Z2263,Z3644⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3933 u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,Z809,Z1534,(R u52 Z2657 52)⟩,⟨⟨(R u7 Z335 7),Z4008,(R u7 Z335 7),(R u7 Z335 7)⟩,Z956,(R u37 (R u1 Z1677 1) 37),(R (R Z3180 u30 30) u58 58)⟩,⟨⟨Z487,Z4105,Z487,Z487⟩,(R u71 Z1158 71),(R u121 Z2106 121),Z3472⟩,⟨Z657,(R Z1337 u122 122),Z2347,Z3715⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3951,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z859,Z1551,(R u56 Z2768 56)⟩,⟨⟨(R u71 Z369 71),(R Z4027 u48 48),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1002,Z1773,Z3317⟩,⟨⟨Z523,(R Z4133 u48 48),Z523,Z523⟩,Z1194,(R Z2168 u122 122),Z3531⟩,⟨Z704,Z1378,(R u109 Z2409 109),Z3780⟩⟩,⟨⟨⟨Z183,Z3969,Z183,Z183⟩,Z887,Z1585,(R u56 Z2883 56)⟩,⟨⟨Z440,(R Z4047 u60 60),Z440,Z440⟩,Z1054,Z1857,Z3351⟩,⟨⟨(R Z567 u28 28),Z4153,(R Z567 u28 28),(R Z567 u28 28)⟩,(R Z1231 u120 120),Z2225,Z3608⟩,⟨(R u71 Z745 71),Z1430,Z2488,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3913,(R u65 Z22 65),(R u65 Z22 65)⟩,Z795,Z1487,Z2633⟩,⟨⟨(R u7 Z303 7),Z3993,(R u7 Z303 7),(R u7 Z303 7)⟩,Z919,(R Z1630 u30 30),(R (R (R (R Z3099 u116 116) u122 122) u123 123) u128 128)⟩,⟨⟨Z473,(R Z4076 u60 60),Z473,Z473⟩,Z1125,Z2011,Z3434⟩,⟨(R (R Z625 u5 5) u45 45),Z1288,Z2267,Z3665⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3937 u63 63),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u1 Z819 1),Z1538,(R u56 (R u52 Z2666 52) 56)⟩,⟨⟨(R u7 Z339 7),Z4012,(R u7 Z339 7),(R u7 Z339 7)⟩,Z966,Z1726,Z3204⟩,⟨⟨Z492,Z4109,Z492,Z492⟩,(R u71 Z1167 71),Z2130,Z3488⟩,⟨Z667,Z1341,(R u109 Z2356 109),Z3724⟩⟩,⟨⟨⟨Z141,Z3955,Z141,Z141⟩,Z869,Z1556,Z2797⟩,⟨⟨(R u1 Z392 1),Z4032,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1020 u116 116),(R (R Z1814 u97 97) u103 103),Z3322⟩,⟨⟨Z535,(R Z4139 u63 63),Z535,Z535⟩,Z1199,Z2191,Z3566⟩,⟨(R u7 Z713 7),(R Z1391 u123 123),Z2415,Z3824⟩⟩,⟨⟨⟨Z187,Z3974,Z187,Z187⟩,Z894,Z1590,(R u57 Z2922 57)⟩,⟨⟨Z446,Z4053,Z446,Z446⟩,(R (R Z1074 u69 69) u117 117),(R Z1869 u116 116),Z3375⟩,⟨⟨(R Z572 u28 28),(R Z4159 u60 60),(R Z572 u28 28),(R Z572 u28 28)⟩,(R u57 Z1239 57),Z2250,Z3612⟩,⟨Z754,Z1434,(R u121 Z2523 121),Z3877⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3922,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,Z799,(R Z1498 u125 125),(R (R Z2642 u116 116) u123 123)⟩,⟨⟨(R u71 Z319 71),(R Z3998 u63 63),(R u71 Z319 71),(R u71 Z319 71)⟩,Z935,Z1635,(R (R (R Z3103 u116 116) u123 123) u128 128)⟩,⟨⟨Z479,Z4085,Z479,Z479⟩,Z1129,(R (R (R Z2060 u102 102) u103 103) u120 120),Z3445⟩,⟨Z631,(R (R Z1312 u28 28) u58 58),(R u109 (R u101 Z2307 101) 109),Z3689⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3941,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u65 Z840 65),Z1542,Z2722⟩,⟨⟨Z360,Z4017,Z360,Z360⟩,Z971,Z1752,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z497,Z4114,Z497,Z497⟩,(R u71 Z1174 71),(R Z2142 u58 58),Z3512⟩,⟨Z680,(R Z1362 u28 28),(R u109 Z2362 109),Z3752⟩⟩,⟨⟨⟨Z158,Z3960,Z158,Z158⟩,Z876,Z1565,Z2806⟩,⟨⟨(R u65 Z418 65),Z4036,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1025,Z1822,Z3328⟩,⟨⟨Z544,(R Z4144 u60 60),Z544,Z544⟩,Z1209,Z2201,Z3572⟩,⟨(R u7 Z722 7),Z1422,Z2427,Z3833⟩⟩,⟨⟨⟨Z261,(R Z3979 u63 63),Z261,Z261⟩,Z901,Z1595,(R u57 Z2926 57)⟩,⟨⟨Z453,(R Z4058 u48 48),Z453,Z453⟩,(R Z1098 u30 30),(R u37 Z1907 37),Z3385⟩,⟨⟨Z584,(R (R Z4166 u60 60) u63 63),Z584,Z584⟩,(R u57 Z1248 57),Z2255,Z3616⟩,⟨Z764,Z1438,(R u52 Z2557 52),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3926 u48 48),(R u1 Z38 1),(R u1 Z38 1)⟩,Z803,Z1530,(R u52 Z2650 52)⟩,⟨⟨(R u71 Z328 71),Z4002,(R u71 Z328 71),(R u71 Z328 71)⟩,Z948,(R Z1657 u128 128),(R u57 Z3123 57)⟩,⟨⟨Z483,Z4093,Z483,Z483⟩,(R u7 Z1141 7),(R u121 Z2093 121),Z3454⟩,⟨(R u109 Z644 109),Z1322,(R u109 (R u101 Z2320 101) 109),Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3945,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u65 Z849 65),Z1546,Z2762⟩,⟨⟨(R u71 Z365 71),Z4022,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u52 Z986 52),(R (R Z1760 u97 97) u102 102),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z509,(R Z4126 u60 60),Z509,Z509⟩,Z1187,Z2161,Z3525⟩,⟨Z700,(R Z1366 u28 28),Z2371,Z3757⟩⟩,⟨⟨⟨Z164,Z3964,Z164,Z164⟩,Z881,Z1581,(R (R (R Z2856 u103 103) u117 117) u120 120)⟩,⟨⟨(R u65 Z427 65),Z4042,(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1046 u5 5),Z1845,Z3336⟩,⟨⟨Z550,(R Z4148 u48 48),Z550,Z550⟩,Z1220,(R Z2220 u123 123),Z3579⟩,⟨(R u71 Z736 71),Z1426,(R Z2484 u128 128),Z3854⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3983,(R Z269 u5 5),(R Z269 u5 5)⟩,Z905,Z1603,(R u121 Z2942 121)⟩,⟨⟨Z457,(R Z4064 u63 63),Z457,Z457⟩,Z1106,(R u37 Z1912 37),Z3395⟩,⟨Z596,(R u121 Z1268 121),Z2259,Z3620⟩,⟨Z775,Z1443,(R (R Z2589 u116 116) u122 122),Z3900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3906,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z790,(R Z1469 u30 30),(R u52 Z2599 52)⟩,⟨⟨Z290,Z3990,Z290,Z290⟩,Z910,(R (R Z1627 u28 28) u30 30),(R u57 Z3014 57)⟩,⟨⟨Z469,(R Z4072 u48 48),Z469,Z469⟩,Z1122,(R u37 (R u7 Z1971 7) 37),Z3425⟩,⟨Z605,(R u121 Z1277 121),Z2264,Z3645⟩⟩,⟨⟨⟨Z61,(R Z3934 u60 60),Z61,Z61⟩,Z811,Z1535,(R u56 (R u52 Z2659 52) 56)⟩,⟨⟨(R u7 Z336 7),Z4009,(R u7 Z336 7),(R u7 Z336 7)⟩,Z958,(R u37 (R u1 Z1678 1) 37),(R (R Z3181 u30 30) u58 58)⟩,⟨⟨Z488,Z4106,Z488,Z488⟩,(R u71 Z1161 71),(R u121 (R u109 Z2109 109) 121),Z3475⟩,⟨Z659,(R Z1338 u122 122),Z2348,Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3952,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z864,Z1553,Z2770⟩,⟨⟨(R u71 Z370 71),Z4028,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1017,Z1788,Z3318⟩,⟨⟨Z525,Z4134,Z525,Z525⟩,(R u56 Z1195 56),(R Z2169 u122 122),Z3534⟩,⟨Z705,Z1384,(R u109 Z2411 109),Z3801⟩⟩,⟨⟨⟨Z184,Z3971,Z184,Z184⟩,Z888,Z1586,(R u57 Z2919 57)⟩,⟨⟨Z441,Z4048,Z441,Z441⟩,Z1060,(R Z1865 u116 116),Z3353⟩,⟨⟨(R Z569 u28 28),(R Z4155 u60 60),(R Z569 u28 28),(R Z569 u28 28)⟩,(R Z1232 u120 120),Z2227,Z3609⟩,⟨(R u71 Z748 71),Z1431,(R u57 Z2506 57),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3915,(R u65 Z25 65),(R u65 Z25 65)⟩,Z796,(R Z1495 u125 125),Z2636⟩,⟨⟨(R u7 Z304 7),Z3994,(R u7 Z304 7),(R u7 Z304 7)⟩,Z922,(R (R Z1632 u28 28) u30 30),(R (R (R (R Z3100 u116 116) u122 122) u123 123) u128 128)⟩,⟨⟨Z476,Z4077,Z476,Z476⟩,Z1126,(R u56 Z2030 56),Z3437⟩,⟨Z626,(R (R Z1309 u28 28) u30 30),Z2268,Z3666⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3938 u63 63),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u1 Z823 1),Z1539,(R u37 Z2710 37)⟩,⟨⟨(R u7 Z340 7),(R Z4014 u60 60),(R u7 Z340 7),(R u7 Z340 7)⟩,Z968,Z1727,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z493,(R Z4111 u60 60),Z493,Z493⟩,(R u71 Z1169 71),(R Z2138 u58 58),Z3491⟩,⟨Z670,Z1352,(R u109 Z2358 109),Z3745⟩⟩,⟨⟨⟨Z155,(R Z3957 u60 60),Z155,Z155⟩,Z871,Z1558,(R (R (R Z2800 u102 102) u117 117) u120 120)⟩,⟨⟨(R u1 Z398 1),(R Z4033 u63 63),(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1021 u116 116),(R (R Z1817 u97 97) u103 103),Z3324⟩,⟨⟨Z538,(R Z4140 u48 48),Z538,Z538⟩,(R u56 Z1200 56),Z2192,Z3568⟩,⟨(R u7 Z716 7),(R Z1392 u123 123),Z2418,Z3827⟩⟩,⟨⟨⟨Z188,Z3975,Z188,Z188⟩,Z895,Z1591,(R u57 Z2923 57)⟩,⟨⟨Z447,Z4054,Z447,Z447⟩,(R (R Z1075 u69 69) u117 117),(R Z1870 u116 116),Z3380⟩,⟨⟨Z573,Z4160,Z573,Z573⟩,(R u57 Z1242 57),Z2251,Z3613⟩,⟨Z758,Z1435,(R u121 Z2529 121),Z3878⟩⟩⟩,⟨⟨⟨⟨Z35,Z3923,Z35,Z35⟩,Z800,(R Z1499 u125 125),(R (R Z2644 u116 116) u123 123)⟩,⟨⟨(R u71 Z320 71),Z3999,(R u71 Z320 71),(R u71 Z320 71)⟩,Z940,(R Z1654 u128 128),(R (R (R Z3104 u116 116) u122 122) u128 128)⟩,⟨⟨Z480,Z4087,Z480,Z480⟩,(R u7 Z1132 7),Z2064,Z3446⟩,⟨(R u109 Z632 109),(R (R Z1313 u30 30) u58 58),(R u109 (R u101 Z2311 101) 109),Z3690⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3942,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u65 Z843 65),Z1543,Z2753⟩,⟨⟨(R u71 Z362 71),Z4018,(R u71 Z362 71),(R u71 Z362 71)⟩,Z973,Z1753,Z3257⟩,⟨⟨Z499,Z4116,Z499,Z499⟩,(R u71 Z1175 71),(R Z2143 u58 58),Z3519⟩,⟨Z690,(R Z1363 u28 28),(R u109 Z2365 109),Z3754⟩⟩,⟨⟨⟨Z159,Z3961,Z159,Z159⟩,Z877,(R Z1577 u63 63),(R Z2832 u63 63)⟩,⟨⟨(R u65 Z421 65),Z4038,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1028,(R u52 Z1824 52),Z3330⟩,⟨⟨Z545,Z4145,Z545,Z545⟩,Z1210,Z2203,Z3574⟩,⟨(R u7 Z723 7),Z1423,Z2472,Z3840⟩⟩,⟨⟨⟨Z263,Z3980,Z263,Z263⟩,Z902,Z1597,(R u57 Z2927 57)⟩,⟨⟨Z454,Z4059,Z454,Z454⟩,(R Z1100 u30 30),(R u37 Z1909 37),Z3386⟩,⟨⟨Z593,(R Z4167 u63 63),Z593,Z593⟩,(R u57 Z1250 57),Z2256,Z3617⟩,⟨Z769,Z1439,(R Z2566 u58 58),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3927,(R u1 Z39 1),(R u1 Z39 1)⟩,Z804,Z1531,(R u52 Z2651 52)⟩,⟨⟨(R u71 Z330 71),Z4003,(R u71 Z330 71),(R u71 Z330 71)⟩,Z950,(R Z1658 u128 128),Z3158⟩,⟨⟨Z484,(R Z4097 u60 60),Z484,Z484⟩,(R u7 Z1143 7),(R u121 (R u109 Z2096 109) 121),Z3458⟩,⟨(R Z646 u69 69),Z1326,(R (R u109 Z2325 109) u125 125),Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3946,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u65 Z851 65),Z1547,(R u56 Z2764 56)⟩,⟨⟨(R u71 Z366 71),Z4023,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z991 u28 28),(R (R Z1761 u97 97) u102 102),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z512,Z4128,Z512,Z512⟩,(R u56 Z1189 56),(R Z2164 u122 122),Z3527⟩,⟨Z701,Z1367,Z2374,Z3763⟩⟩,⟨⟨⟨Z179,Z3965,Z179,Z179⟩,Z882,Z1582,(R u56 (R u52 Z2870 52) 56)⟩,⟨⟨(R u65 Z428 65),(R Z4043 u48 48),(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1049 u5 5),Z1846,Z3337⟩,⟨⟨Z551,(R (R Z4150 u48 48) u60 60),Z551,Z551⟩,Z1222,(R Z2221 u123 123),Z3589⟩,⟨(R u71 Z739 71),Z1427,(R Z2485 u128 128),Z3861⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3984,(R Z270 u5 5),(R Z270 u5 5)⟩,Z906,Z1606,(R u121 Z2943 121)⟩,⟨⟨Z458,Z4067,Z458,Z458⟩,Z1109,(R u37 Z1913 37),Z3397⟩,⟨Z597,(R u121 Z1270 121),Z2260,Z3632⟩,⟨(R Z780 u48 48),Z1444,(R (R Z2591 u116 116) u122 122),Z3901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3907,(R u65 Z19 65),(R u65 Z19 65)⟩,Z791,(R Z1470 u30 30),(R u52 Z2601 52)⟩,⟨⟨(R (R Z295 u69 69) u102 102),Z3991,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,Z915,(R (R Z1628 u28 28) u30 30),(R u57 Z3015 57)⟩,⟨⟨Z470,Z4073,Z470,Z470⟩,Z1123,(R u37 (R u7 Z1973 7) 37),Z3432⟩,⟨(R (R Z621 u5 5) u45 45),(R u121 Z1279 121),Z2265,Z3661⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3935,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u1 Z814 1),Z1536,(R u56 (R u52 Z2660 52) 56)⟩,⟨⟨(R u7 Z337 7),(R Z4010 u48 48),(R u7 Z337 7),(R u7 Z337 7)⟩,Z961,Z1712,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z489,(R Z4107 u48 48),Z489,Z489⟩,(R u71 Z1163 71),Z2117,Z3477⟩,⟨Z661,(R Z1339 u122 122),Z2349,Z3718⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3953 u48 48),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z865,Z1554,Z2771⟩,⟨⟨Z386,Z4029,Z386,Z386⟩,(R Z1018 u116 116),Z1799,Z3319⟩,⟨⟨Z529,(R Z4137 u60 60),Z529,Z529⟩,Z1196,Z2170,Z3563⟩,⟨(R u7 Z707 7),(R Z1389 u123 123),(R u109 Z2412 109),Z3821⟩⟩,⟨⟨⟨Z185,Z3972,Z185,Z185⟩,Z891,Z1588,(R u57 Z2920 57)⟩,⟨⟨Z443,(R Z4049 u63 63),Z443,Z443⟩,(R (R Z1072 u69 69) u117 117),Z1866,Z3372⟩,⟨⟨(R Z570 u28 28),Z4156,(R Z570 u28 28),(R Z570 u28 28)⟩,(R Z1234 u120 120),Z2232,Z3610⟩,⟨(R u71 Z749 71),Z1432,Z2511,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3916,(R u65 Z26 65),(R u65 Z26 65)⟩,Z797,(R Z1496 u125 125),Z2639⟩,⟨⟨(R u7 Z305 7),(R Z3996 u60 60),(R u7 Z305 7),(R u7 Z305 7)⟩,Z926,Z1633,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨Z477,(R Z4078 u63 63),Z477,Z477⟩,Z1127,(R Z2033 u48 48),Z3439⟩,⟨Z628,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2269,Z3668⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3939,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u1 Z830 1),Z1540,(R u37 Z2716 37)⟩,⟨⟨(R u7 Z342 7),Z4015,(R u7 Z342 7),(R u7 Z342 7)⟩,Z969,Z1729,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z494,Z4112,Z494,Z494⟩,(R u71 Z1171 71),(R Z2140 u58 58),Z3505⟩,⟨(R Z675 u30 30),Z1358,(R u109 Z2359 109),Z3746⟩⟩,⟨⟨⟨Z156,Z3958,Z156,Z156⟩,Z873,Z1559,(R (R (R Z2802 u102 102) u117 117) u120 120)⟩,⟨⟨Z410,Z4034,Z410,Z410⟩,(R Z1022 u116 116),Z1818,Z3325⟩,⟨⟨Z540,Z4141,Z540,Z540⟩,(R u56 Z1201 56),Z2193,Z3569⟩,⟨(R u7 Z719 7),(R Z1393 u123 123),(R u109 Z2420 109),Z3829⟩⟩,⟨⟨⟨Z189,(R Z3977 u60 60),Z189,Z189⟩,Z897,Z1592,(R u57 Z2924 57)⟩,⟨⟨Z450,Z4056,Z450,Z450⟩,Z1076,(R u37 Z1876 37),Z3382⟩,⟨⟨Z575,(R Z4161 u63 63),Z575,Z575⟩,(R u57 Z1244 57),Z2252,Z3614⟩,⟨Z759,Z1436,Z2541,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3924,(R u1 Z36 1),(R u1 Z36 1)⟩,Z801,Z1527,(R Z2646 u123 123)⟩,⟨⟨(R u71 Z321 71),Z4000,(R u71 Z321 71),(R u71 Z321 71)⟩,Z945,(R Z1655 u128 128),(R u57 Z3110 57)⟩,⟨⟨Z481,(R Z4089 u48 48),Z481,Z481⟩,(R u7 Z1135 7),(R u57 Z2067 57),Z3449⟩,⟨(R u109 Z635 109),(R (R (R Z1314 u28 28) u30 30) u58 58),(R u109 (R u101 Z2313 101) 109),Z3691⟩⟩,⟨⟨⟨Z87,Z3943,Z87,Z87⟩,(R u65 Z845 65),Z1544,(R u56 Z2755 56)⟩,⟨⟨(R u71 Z363 71),Z4019,(R u71 Z363 71),(R u71 Z363 71)⟩,Z976,Z1754,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z500,(R Z4118 u48 48),Z500,Z500⟩,Z1182,Z2145,Z3521⟩,⟨Z697,(R Z1364 u28 28),Z2367,Z3755⟩⟩,⟨⟨⟨Z160,Z3962,Z160,Z160⟩,Z878,(R Z1579 u63 63),Z2850⟩,⟨⟨(R u65 Z422 65),Z4039,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1032,(R u52 Z1828 52),Z3333⟩,⟨⟨Z546,(R Z4146 u63 63),Z546,Z546⟩,Z1213,(R Z2217 u123 123),Z3575⟩,⟨(R u7 Z725 7),Z1424,(R Z2482 u128 128),Z3841⟩⟩,⟨⟨⟨Z264,Z3981,Z264,Z264⟩,Z903,Z1598,(R u57 Z2928 57)⟩,⟨⟨Z455,(R Z4062 u60 60),Z455,Z455⟩,(R Z1102 u30 30),(R u37 Z1910 37),Z3388⟩,⟨Z594,(R u57 Z1251 57),Z2257,Z3618⟩,⟨Z770,Z1440,Z2573,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3928,(R u1 Z41 1),(R u1 Z41 1)⟩,Z805,Z1532,(R u56 (R u52 Z2653 52) 56)⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u103 103),Z4005,(R (R u71 (R Z333 u69 69) 71) u103 103),(R (R u71 (R Z333 u69 69) 71) u103 103)⟩,Z952,(R u37 (R u1 Z1666 1) 37),Z3166⟩,⟨⟨Z485,(R Z4101 u63 63),Z485,Z485⟩,(R u7 Z1146 7),(R u121 Z2100 121),Z3469⟩,⟨Z652,Z1328,Z2329,Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3948,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u65 Z853 65),Z1548,(R u56 Z2766 56)⟩,⟨⟨(R u71 Z367 71),Z4025,(R u71 Z367 71),(R u71 Z367 71)⟩,Z998,(R (R Z1763 u97 97) u102 102),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z519,(R Z4130 u63 63),Z519,Z519⟩,(R u56 Z1191 56),(R Z2166 u122 122),Z3528⟩,⟨Z702,Z1372,Z2382,Z3774⟩⟩,⟨⟨⟨Z181,Z3966,Z181,Z181⟩,Z883,Z1583,(R u56 (R u52 Z2871 52) 56)⟩,⟨⟨(R u65 Z430 65),Z4044,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1050,Z1849,Z3339⟩,⟨⟨Z561,(R Z4151 u48 48),Z561,Z561⟩,Z1225,(R Z2222 u123 123),Z3591⟩,⟨(R u71 Z740 71),Z1428,(R Z2486 u128 128),Z3866⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3985,(R Z272 u5 5),(R Z272 u5 5)⟩,Z907,Z1614,(R u121 Z2944 121)⟩,⟨⟨Z459,Z4068,Z459,Z459⟩,Z1111,(R u37 Z1914 37),Z3401⟩,⟨Z598,(R u121 Z1271 121),Z2261,Z3635⟩,⟨(R Z782 u48 48),Z1447,(R Z2592 u122 122),Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3910,(R u65 Z21 65),(R u65 Z21 65)⟩,Z794,Z1476,Z2632⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R Z3992 u48 48),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,Z917,(R (R Z1629 u28 28) u30 30),(R (R Z3024 u60 60) u63 63)⟩,⟨⟨Z472,Z4074,Z472,Z472⟩,Z1124,(R u37 (R u7 Z1974 7) 37),Z3433⟩,⟨(R (R Z623 u5 5) u45 45),(R u121 Z1280 121),Z2266,Z3663⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3936,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u1 Z817 1),Z1537,(R u52 Z2663 52)⟩,⟨⟨(R u7 Z338 7),Z4011,(R u7 Z338 7),(R u7 Z338 7)⟩,Z964,Z1723,(R (R Z3184 u30 30) u58 58)⟩,⟨⟨Z491,Z4108,Z491,Z491⟩,(R u71 Z1165 71),Z2128,Z3479⟩,⟨Z663,(R Z1340 u122 122),(R (R Z2353 u45 45) u48 48),Z3722⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3954,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z866,Z1555,Z2773⟩,⟨⟨Z387,(R Z4031 u60 60),Z387,Z387⟩,(R Z1019 u116 116),(R (R Z1813 u97 97) u103 103),Z3321⟩,⟨⟨Z531,Z4138,Z531,Z531⟩,(R u56 Z1197 56),Z2174,Z3564⟩,⟨(R u7 Z710 7),(R Z1390 u123 123),Z2414,Z3823⟩⟩,⟨⟨⟨Z186,(R Z3973 u48 48),Z186,Z186⟩,Z892,Z1589,(R u57 Z2921 57)⟩,⟨⟨Z444,Z4050,Z444,Z444⟩,(R (R Z1073 u69 69) u117 117),(R Z1868 u116 116),Z3373⟩,⟨⟨(R Z571 u28 28),(R Z4157 u63 63),(R Z571 u28 28),(R Z571 u28 28)⟩,Z1235,Z2238,Z3611⟩,⟨(R u71 Z751 71),Z1433,(R u121 Z2516 121),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3921,(R u65 Z31 65),(R u65 Z31 65)⟩,Z798,(R Z1497 u125 125),(R (R Z2641 u116 116) u123 123)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3997,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z932,Z1634,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨Z478,Z4079,Z478,Z478⟩,Z1128,Z2055,Z3443⟩,⟨(R u109 Z629 109),(R (R (R Z1311 u28 28) u30 30) u58 58),(R u109 (R u101 Z2304 101) 109),Z3670⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3940,(R u65 Z69 65),(R u65 Z69 65)⟩,Z833,Z1541,(R u37 Z2719 37)⟩,⟨⟨(R u7 Z343 7),(R Z4016 u63 63),(R u7 Z343 7),(R u7 Z343 7)⟩,Z970,Z1735,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z496,(R Z4113 u63 63),Z496,Z496⟩,(R u71 Z1172 71),(R Z2141 u58 58),Z3510⟩,⟨(R Z678 u30 30),Z1361,(R u109 Z2361 109),Z3750⟩⟩,⟨⟨⟨Z157,(R Z3959 u63 63),Z157,Z157⟩,Z875,Z1564,(R (R (R Z2803 u102 102) u117 117) u120 120)⟩,⟨⟨(R u65 Z415 65),Z4035,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1023,(R u52 Z1821 52),Z3327⟩,⟨⟨Z541,Z4142,Z541,Z541⟩,(R u56 Z1202 56),Z2194,Z3570⟩,⟨(R u7 Z720 7),Z1421,(R u109 Z2424 109),Z3830⟩⟩,⟨⟨⟨Z247,Z3978,Z247,Z247⟩,Z899,Z1594,(R u57 Z2925 57)⟩,⟨⟨Z452,Z4057,Z452,Z452⟩,(R Z1097 u30 30),(R (R u37 (R Z1888 u5 5) 37) u45 45),Z3384⟩,⟨⟨Z577,(R Z4165 u60 60),Z577,Z577⟩,(R u57 Z1245 57),Z2254,Z3615⟩,⟨Z761,Z1437,(R u52 Z2544 52),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3925 u48 48),(R u1 Z37 1),(R u1 Z37 1)⟩,Z802,Z1528,(R u56 (R u52 Z2648 52) 56)⟩,⟨⟨(R u71 Z327 71),Z4001,(R u71 Z327 71),(R u71 Z327 71)⟩,Z947,(R Z1656 u128 128),(R u57 Z3112 57)⟩,⟨⟨Z482,Z4091,Z482,Z482⟩,(R u7 Z1137 7),(R u57 Z2074 57),Z3452⟩,⟨(R u109 Z641 109),Z1315,(R u109 (R u101 Z2317 101) 109),Z3707⟩⟩,⟨⟨⟨Z88,Z3944,Z88,Z88⟩,(R u65 Z847 65),Z1545,Z2758⟩,⟨⟨(R u71 Z364 71),Z4020,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u52 Z980 52),Z1758,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z503,Z4120,Z503,Z503⟩,Z1184,Z2156,Z3524⟩,⟨Z699,(R Z1365 u28 28),Z2368,Z3756⟩⟩,⟨⟨⟨Z161,Z3963,Z161,Z161⟩,Z879,Z1580,(R (R (R Z2855 u103 103) u117 117) u120 120)⟩,⟨⟨(R u65 Z424 65),Z4041,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1038,(R u52 Z1830 52),Z3335⟩,⟨⟨Z547,(R Z4147 u48 48),Z547,Z547⟩,Z1219,(R Z2219 u123 123),Z3578⟩,⟨(R u71 Z733 71),Z1425,Z2483,Z3853⟩⟩,⟨⟨⟨Z267,Z3982,Z267,Z267⟩,Z904,Z1600,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z456,Z4063,Z456,Z456⟩,Z1103,(R u37 Z1911 37),Z3390⟩,⟨Z595,(R u121 Z1265 121),Z2258,Z3619⟩,⟨Z772,Z1441,(R (R Z2588 u116 116) u122 122),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3930,(R u1 Z42 1),(R u1 Z42 1)⟩,Z806,Z1533,(R u56 (R u52 Z2654 52) 56)⟩,⟨⟨Z334,Z4006,Z334,Z334⟩,Z954,(R u37 (R u1 Z1672 1) 37),(R Z3179 u58 58)⟩,⟨⟨Z486,Z4103,Z486,Z486⟩,(R u7 Z1149 7),(R u121 (R u109 Z2102 109) 121),Z3471⟩,⟨Z654,(R Z1336 u122 122),Z2346,Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3949,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u65 Z854 65),Z1550,(R u56 Z2767 56)⟩,⟨⟨(R u71 Z368 71),Z4026,(R u71 Z368 71),(R u71 Z368 71)⟩,Z999,Z1765,(R u56 Z3279 56)⟩,⟨⟨Z522,Z4132,Z522,Z522⟩,Z1193,(R Z2167 u122 122),Z3530⟩,⟨Z703,Z1373,(R (R (R Z2406 u45 45) u48 48) u63 63),Z3778⟩⟩,⟨⟨⟨Z182,Z3968,Z182,Z182⟩,Z884,Z1584,(R u56 (R u52 Z2877 52) 56)⟩,⟨⟨Z436,Z4045,Z436,Z436⟩,Z1051,Z1853,Z3341⟩,⟨⟨Z564,(R (R Z4152 u48 48) u63 63),Z564,Z564⟩,(R Z1230 u120 120),Z2223,Z3593⟩,⟨(R u71 Z742 71),Z1429,(R Z2487 u128 128),Z3868⟩⟩,⟨⟨⟨Z285,Z3987,Z285,Z285⟩,Z908,Z1615,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z460,Z4070,Z460,Z460⟩,Z1117,(R u37 Z1915 37),Z3405⟩,⟨Z599,(R u121 Z1274 121),Z2262,Z3641⟩,⟨Z787,Z1461,(R (R Z2593 u116 116) u122 122),Z3903⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
