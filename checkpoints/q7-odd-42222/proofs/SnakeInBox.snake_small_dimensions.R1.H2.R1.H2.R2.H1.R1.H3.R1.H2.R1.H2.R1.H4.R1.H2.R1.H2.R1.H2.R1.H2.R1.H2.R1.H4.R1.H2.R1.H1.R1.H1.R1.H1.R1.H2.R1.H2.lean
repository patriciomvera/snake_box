import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2320383 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 12214919222) (lf 155653) (lf 155653)) (lf 1062952877965025420) (lf 62128917192777) (lf 2039929)) (node (node (lf 11879587985) (lf 139648446742556) (lf 11879587985) (lf 11879587985)) (lf 103366442524850) (lf 6241869851) (lf 141304224555201)) (node (node (lf 1286173) (lf 138550679928886) (lf 1286173) (lf 1286173)) (lf 139101174472861) (lf 123709890961617) (lf 3506467)) (node (node (lf 24741763391523) (lf 17046683727) (lf 24741763391523) (lf 24741763391523)) (lf 55531042086981) (lf 68727060930605) (lf 3178845))) (node (node (node (lf 1122439) (lf 15301927012) (lf 1122439) (lf 1122439)) (lf 12819226791) (lf 1794259) (lf 16846119099)) (node (node (lf 46732801155093) (lf 136350717116456) (lf 46732801155093) (lf 46732801155093)) (lf 855785096552530070) (lf 53332555767837) (lf 3293443)) (node (node (lf 2214846487) (lf 12885549120) (lf 2214846487) (lf 2214846487)) (lf 69823350956063) (lf 15839568068) (lf 3457327)) (node (node (lf 30239724216359) (lf 131956697071716) (lf 30239724216359) (lf 30239724216359)) (lf 44535120437257) (lf 139104396091565) (lf 3359079))) (node (node (node (lf 900803498022609030) (lf 102264782405656) (lf 900803498022609030) (lf 900803498022609030)) (lf 62125695639569) (lf 14967054547) (lf 8523735135)) (node (node (lf 30238650343447) (lf 131952938975276) (lf 30238650343447) (lf 30238650343447)) (lf 136902151184565) (lf 139103322218653) (lf 3326221)) (node (node (lf 35736342749209) (lf 15033172035) (lf 35736342749209) (lf 35736342749209)) (lf 140200551833775) (lf 66528037642343) (lf 3440961)) (node (lf 10920940892388331929636) (lf 12175328519692063703106) (lf 140203907735787) (lf 3228023))) (node (node (node (lf 1302663) (lf 94568469331996) (lf 1302663) (lf 1302663)) (lf 7084346957107568115856) (lf 15101272217) (lf 1148555359906676926)) (node (node (lf 119307280507017) (lf 136351522422836) (lf 119307280507017) (lf 119307280507017)) (lf 172627285327898) (lf 140202833862815) (lf 3408153)) (node (node (lf 123705863954585) (lf 123158724870216) (lf 123705863954585) (lf 123705863954585)) (lf 9445602264933595545776) (lf 7449960491) (lf 3539273)) (node (lf 10994736881380318609451) (lf 15906513101) (lf 1153054011731837104) (lf 3473789)))) (node (node (node (node (lf 2483101701) (lf 1597447) (lf 2483101701) (lf 2483101701)) (lf 4228259887) (lf 101553310987325458780586000) (lf 17181909176)) (node (node (lf 1812111379) (lf 102265856147496) (lf 1812111379) (lf 1812111379)) (lf 103366442524820) (lf 16846135515) (lf 141303419248833)) (node (node (lf 10478164982626875817996) (lf 109963645616186) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 139100905906333) (lf 8302034753247350751392) (lf 3326247)) (node (node (lf 55528894275619) (lf 126458065109076) (lf 55528894275619) (lf 55528894275619)) (lf 97926681115943859833552900) (lf 59930162339885) (lf 3318163))) (node (node (node (lf 1122313) (lf 16107233392) (lf 1122313) (lf 1122313)) (lf 26941189365801) (lf 186923151433748) (lf 25502392412)) (node (node (lf 83418980840616371454885892) (lf 100067101294636) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 106115288719541) (lf 68725718556701) (lf 3416479)) (node (node (lf 4228112407) (lf 125357211287616) (lf 4228112407) (lf 4228112407)) (lf 96114251527134608588390430) (lf 15839568068) (lf 3391797)) (node (node (lf 100617059377319) (lf 131956831289446) (lf 100617059377319) (lf 100617059377319)) (lf 12101532530700077023240) (lf 9298240007368016167084) (lf 3244397))) (node (node (node (lf 9887797112474236461060) (lf 109961363914776) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 106114751783085) (lf 14564253847) (lf 1720444884026638398)) (node (node (lf 12282175639) (lf 100067638165556) (lf 12282175639) (lf 12282175639)) (lf 106115288604825) (lf 9298167940976811344076) (lf 3260687)) (node (node (lf 53328528777241) (lf 15435874371) (lf 53328528777241) (lf 53328528777241)) (lf 1581121) (lf 57731273269289) (lf 3547567)) (node (lf 97318121824393) (lf 1794243) (lf 140203773452463) (lf 3408249))) (node (node (node (lf 1140957193) (lf 105563585773596) (lf 1140957193) (lf 1140957193)) (lf 12550856883) (lf 123709622493385) (lf 141304359002305)) (node (node (lf 7969822190145161576596) (lf 105565330604086) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 139101174472891) (lf 1843297) (lf 3522841)) (node (node (lf 123705863938201) (lf 136352864600136) (lf 123705863938201) (lf 123705863938201)) (lf 9445602263833815416992) (lf 16846282987) (lf 3293515)) (node (lf 128654538801323) (lf 15906611405) (lf 1153054011597390000) (lf 3383707)))) (node (node (node (node (lf 2483200005) (lf 13422878792) (lf 2483200005) (lf 2483200005)) (lf 4228243495) (lf 132506252353737) (lf 17114833147)) (node (node (lf 15944596496403) (lf 109962437656616) (lf 15944596496403) (lf 15944596496403)) (lf 4228309015) (lf 1810525) (lf 9482770506746634698944)) (node (node (lf 121508719763613) (lf 126456320278586) (lf 121508719763613) (lf 121508719763613)) (lf 35738356244535) (lf 9445746396616225063072) (lf 3506473)) (node (node (lf 29139809902597) (lf 139652204838996) (lf 29139809902597) (lf 29139809902597)) (lf 1026932878649893058) (lf 139104396091627) (lf 3490145))) (node (node (node (lf 40134926016521) (lf 16912539772) (lf 40134926016521) (lf 40134926016521)) (lf 62126769446959) (lf 121510599237829) (lf 141304224653533)) (node (node (lf 117110136348821) (lf 13087637548) (lf 117110136348821) (lf 117110136348821)) (lf 106115288719529) (lf 123709890977949) (lf 3514795)) (node (node (lf 10671579287) (lf 138551351017536) (lf 10671579287) (lf 10671579287)) (lf 106115691372719) (lf 15973802182) (lf 3522869)) (node (node (lf 1384489) (lf 136355548954736) (lf 1384489) (lf 1384489)) (lf 7969930299079227113608) (lf 1957999) (lf 3309935))) (node (node (node (lf 253969) (lf 123155503644696) (lf 253969) (lf 253969)) (lf 106114751766697) (lf 122060287819926) (lf 140204578824383)) (node (node (lf 18143619751945) (lf 13087703092) (lf 18143619751945) (lf 18143619751945)) (lf 7084382990303170461848) (lf 1826911) (lf 3178773)) (node (node (lf 53328528744465) (lf 16643981379) (lf 53328528744465) (lf 53328528744465)) (lf 175926223028256) (lf 66527500738633) (lf 3342661)) (node (lf 828759099802173576) (lf 5436448837) (lf 62129722695729) (lf 3506553))) (node (node (node (lf 3288604689) (lf 10469629980) (lf 3288604689) (lf 3288604689)) (lf 20669964324) (lf 119311307448473) (lf 141304358904033)) (node (node (lf 32437673631771) (lf 12214460470) (lf 32437673631771) (lf 32437673631771)) (lf 103916399599773) (lf 1585320401457348640) (lf 3490077)) (node (node (lf 106113677861009) (lf 14228774996) (lf 106113677861009) (lf 106113677861009)) (lf 1614019) (lf 68727060930667) (lf 3342673)) (node (lf 59926403964965) (lf 909391) (lf 16778936498) (lf 10470088732)))) (node (node (node (node (lf 73735) (lf 14228185172) (lf 73735) (lf 73735)) (lf 11879702695) (lf 8855378520966094717072) (lf 17114816747)) (node (node (lf 29139004497941) (lf 123156577386536) (lf 29139004497941) (lf 29139004497941)) (lf 101717107859607) (lf 51133398294557) (lf 3195139)) (node (node (lf 8117414157133615939732) (lf 139650460008506) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738356211759) (lf 1603340847951945796) (lf 3391789)) (node (node (lf 88255274414894044026257412) (lf 136354475212896) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 15503794375) (lf 139104396091621) (lf 3424613))) (node (node (node (lf 92919001391241) (lf 92369177608216) (lf 92919001391241) (lf 92919001391241)) (lf 35737416605713) (lf 990910679573217428) (lf 1153060609606779068)) (node (node (lf 116560313417877) (lf 116559775957036) (lf 116560313417877) (lf 116560313417877)) (lf 136901614297257) (lf 139103322218709) (lf 3227913)) (node (node (lf 14966841503) (lf 1597519) (lf 14966841503) (lf 14966841503)) (lf 140200686117023) (lf 130857387475110) (lf 3309887)) (node (node (lf 57727649128485) (lf 139654620758136) (lf 57727649128485) (lf 57727649128485)) (lf 745549) (lf 62129856897071) (lf 3457393))) (node (node (node (lf 9961593105864873607174) (lf 136349643374616) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 106114751733905) (lf 16711885013) (lf 1153061709118554302)) (node (node (lf 1261025489527685128) (lf 123157382692916) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1531963) (lf 15101321435) (lf 3227927)) (node (node (lf 87046201075363972919820304) (lf 17046683715) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 106115691421881) (lf 66528037642281) (lf 3408201)) (node (lf 32438613270563) (lf 5167947789) (lf 13577312605488510795824) (lf 3375485))) (node (node (node (lf 11879456909) (lf 126454307012636) (lf 11879456909) (lf 11879456909)) (lf 169328347742228) (lf 136904298930329) (lf 141304224751841)) (node (node (lf 102815008792731) (lf 125356540198966) (lf 102815008792731) (lf 102815008792731)) (lf 106115557138589) (lf 123710025212121) (lf 3326241)) (node (node (lf 2617548835) (lf 15435874383) (lf 2617548835) (lf 2617548835)) (lf 55530505183301) (lf 68726792478765) (lf 3473749)) (node (lf 11068532859376786292748) (lf 1958095) (lf 1040487) (lf 11543830572))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12483354682) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1433647) (lf 53331750363153) (lf 25233924200)) (node (node (lf 14027071633) (lf 94569274638376) (lf 14027071633) (lf 14027071633)) (lf 846777897163571348) (lf 6376087579) (lf 141303956250849)) (node (node (lf 51129237069837) (lf 139650191573046) (lf 51129237069837) (lf 51129237069837)) (lf 103915996946589) (lf 141302345474265) (lf 3227941)) (node (node (lf 29139809902627) (lf 17047347326) (lf 29139809902627) (lf 29139809902627)) (lf 55531042021381) (lf 62129722466349) (lf 3162463))) (node (node (node (lf 1237127) (lf 15435874311) (lf 1237127) (lf 1237127)) (lf 16040452263) (lf 1744981) (lf 2072701)) (node (node (lf 46732801187861) (lf 138549740404776) (lf 46732801187861) (lf 46732801187861)) (lf 828762948696850582) (lf 68725987057741) (lf 3318163)) (node (node (lf 4228128799) (lf 13893107776) (lf 4228128799) (lf 4228128799)) (lf 34638576148527) (lf 1933541) (lf 3178801)) (node (node (lf 56628003282983) (lf 136354743648356) (lf 56628003282983) (lf 56628003282983)) (lf 57729259970569) (lf 139104127590605) (lf 3359083))) (node (node (node (lf 24740957921293) (lf 105563317338136) (lf 24740957921293) (lf 24740957921293)) (lf 62126769446929) (lf 14564352199) (lf 8523735103)) (node (node (lf 10256632915856606773254) (lf 136350985551916) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 101716973658265) (lf 139103053717709) (lf 3162383)) (node (node (lf 53328528793625) (lf 15033983072) (lf 53328528793625) (lf 53328528793625)) (lf 140200551833759) (lf 62129454243913) (lf 3473729)) (node (lf 10920940888539839889416) (lf 1679555) (lf 140203907735783) (lf 3252619))) (node (node (node (lf 1433735) (lf 98966515908636) (lf 1433735) (lf 1433735)) (lf 8855301943827497320592) (lf 16711885001) (lf 141304359002361)) (node (node (lf 119309428072601) (lf 138550545711156) (lf 119309428072601) (lf 119309428072601)) (lf 9224227824150620029098) (lf 17114587355) (lf 3424537)) (node (node (lf 123708011454623) (lf 125357748158536) (lf 123708011454623) (lf 123708011454623)) (lf 9445602264933595545760) (lf 1630363545496281130) (lf 3162443)) (node (lf 10994736881380184383522) (lf 14832738501) (lf 1085498367919390896) (lf 3506557)))) (node (node (node (node (lf 4630585349) (lf 1105987) (lf 4630585349) (lf 4630585349)) (lf 7449485359) (lf 101553901283135817486237712) (lf 140754200232120)) (node (node (lf 1812127763) (lf 105564391079976) (lf 1812127763) (lf 1812127763)) (lf 1499191) (lf 14832853147) (lf 9482770506747171700960)) (node (node (lf 10478164982626875768844) (lf 13893058618) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 9298023808194401632412) (lf 9445746397716005191840) (lf 3408169)) (node (node (lf 29140078370853) (lf 131955623329876) (lf 29140078370853) (lf 29140078370853)) (lf 125908377215173) (lf 68726792233005) (lf 3342687))) (node (node (node (lf 22541666164741) (lf 16643981319) (lf 22541666164741) (lf 22541666164741)) (lf 35737416622125) (lf 186922681532436) (lf 208915598770268)) (node (node (lf 99516339658901) (lf 102266124582956) (lf 99516339658901) (lf 99516339658901)) (lf 101717107974313) (lf 68725718491165) (lf 3449251)) (node (node (lf 6375596055) (lf 126456722931776) (lf 6375596055) (lf 6375596055)) (lf 96114251522628260181950494) (lf 15839568068) (lf 3424565)) (node (node (lf 127005875314855) (lf 136354877866086) (lf 127005875314855) (lf 127005875314855)) (lf 12101532530700077006856) (lf 8855504637150434525356) (lf 3309933))) (node (node (node (lf 9887797121270329483268) (lf 10201194520) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 106114751783081) (lf 122060287918278) (lf 141304358887647)) (node (node (lf 12282224791) (lf 102266661453876) (lf 12282224791) (lf 12282224791)) (lf 136902151184553) (lf 9298167940976811344028) (lf 3293455)) (node (node (lf 35736342732817) (lf 15436636262) (lf 35736342732817) (lf 35736342732817)) (lf 35738356162593) (lf 66528037642341) (lf 3178821)) (node (lf 828759099802173576) (lf 1925315) (lf 8855513644349823500462) (lf 3424633))) (node (node (node (lf 2214731785) (lf 10469531676) (lf 2214731785) (lf 2214731785)) (lf 102266796671155) (lf 136904298930389) (lf 141304358969585)) (node (node (lf 7969822190145161576584) (lf 12214362166) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103916399665325) (lf 53332689952801) (lf 3195163)) (node (node (lf 106113677893777) (lf 138551887888456) (lf 106113677893777) (lf 106113677893777)) (lf 1597507) (lf 16040943787) (lf 3342667)) (node (lf 128655344124075) (lf 663631) (lf 2056403) (lf 10200743943)))) (node (node (node (node (lf 4630814725) (lf 1105999) (lf 4630814725) (lf 4630814725)) (lf 7449468967) (lf 123709085524113) (lf 16980599019)) (node (node (lf 29138736029715) (lf 11274936360) (lf 29138736029715) (lf 29138736029715)) (lf 3691307031) (lf 53332555817045) (lf 9482761497348356702400)) (node (node (lf 121508719730837) (lf 131953878499386) (lf 121508719730837) (lf 121508719730837)) (lf 35738356244527) (lf 1876069) (lf 3522857)) (node (node (lf 55528894308389) (lf 125359358771296) (lf 55528894308389) (lf 55528894308389)) (lf 1630279) (lf 139104127639781) (lf 3514795))) (node (node (node (lf 40134926082057) (lf 17046683655) (lf 40134926082057) (lf 40134926082057)) (lf 35737416605737) (lf 119311307415701) (lf 141304224653501)) (node (node (lf 98966516727957) (lf 109962706092076) (lf 98966516727957) (lf 98966516727957)) (lf 106115288719513) (lf 139103053766869) (lf 3547567)) (node (node (lf 14966579355) (lf 139650862661696) (lf 14966579355) (lf 14966579355)) (lf 106115691372703) (lf 15973802150) (lf 3359035)) (node (node (lf 22542605918217) (lf 138554572243056) (lf 22542605918217) (lf 22542605918217)) (lf 972888033719779464) (lf 69826572574827) (lf 3342703))) (node (node (node (lf 385041) (lf 125354526933016) (lf 385041) (lf 385041)) (lf 132503030833321) (lf 122059885166742) (lf 140204578693311)) (node (node (lf 10330320810210796666888) (lf 109963242962996) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 9150418326558640242840) (lf 69825498701915) (lf 3227925)) (node (node (lf 53330676293657) (lf 16644595832) (lf 53330676293657) (lf 53330676293657)) (lf 1441187619047604256) (lf 66527500738601) (lf 3211591)) (node (lf 101166882300040) (lf 6241787981) (lf 62129454063665) (lf 3539321))) (node (node (node (lf 5436088337) (lf 116558702215196) (lf 5436088337) (lf 5436088337)) (lf 20669964308) (lf 136903762026649) (lf 141304358904001)) (node (node (lf 32437539397651) (lf 13893025846) (lf 32437539397651) (lf 32437539397651)) (lf 139100906021037) (lf 12986944728738600452128) (lf 3522845)) (node (node (lf 123705863905425) (lf 15033172047) (lf 123705863905425) (lf 123705863905425)) (lf 1630403) (lf 62129722712109) (lf 3375445)) (node (lf 59926672416781) (lf 1712335) (lf 1040505) (lf 11274616839)))) (node (node (node (node (lf 188423) (lf 15033171975) (lf 188423) (lf 188423)) (lf 16040468655) (lf 8855446076609906966672) (lf 17114816731)) (node (node (lf 46731190542357) (lf 125355600674856) (lf 46731190542357) (lf 46731190542357)) (lf 105015642841239) (lf 68725718605853) (lf 3227907)) (node (node (lf 8117414157133615939724) (lf 12885450816) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 35738356211743) (lf 1603340847951945764) (lf 3440941)) (node (node (lf 1368103) (lf 138553498501216) (lf 1368103) (lf 1368103)) (lf 8486430125394151096454) (lf 132507057823949) (lf 3457381))) (node (node (node (lf 110512261177481) (lf 94568200896536) (lf 110512261177481) (lf 110512261177481)) (lf 62126769446957) (lf 972894631594852500) (lf 1139548160517701820)) (node (node (lf 1237015) (lf 123156845821996) (lf 1237015) (lf 1237015)) (lf 136901614297241) (lf 123709890928797) (lf 3326217)) (node (node (lf 8191210140627843104918) (lf 1695939) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911309487) (lf 62129454243941) (lf 3350935)) (node (node (lf 57727112224777) (lf 139654889193596) (lf 57727112224777) (lf 57727112224777)) (lf 876621) (lf 69826572574767) (lf 3482023))) (node (node (node (lf 1187975) (lf 138548666662936) (lf 1187975) (lf 1187975)) (lf 132504104607913) (lf 14564368537) (lf 1153061709118423230)) (node (node (lf 1261025489527668744) (lf 125356405981236) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 34638576050203) (lf 140202833862875) (lf 3277079)) (node (node (lf 106113677910173) (lf 17047249022) (lf 106113677910173) (lf 106113677910173)) (lf 106115691421873) (lf 62129453998121) (lf 3424585)) (node (lf 58827831877675) (lf 7315628109) (lf 13577312605488242360368) (lf 3391869))) (node (node (node (lf 10805715081) (lf 131951865233436) (lf 10805715081) (lf 10805715081)) (lf 101716973740181) (lf 136903761928345) (lf 141304224751809)) (node (node (lf 102265185861787) (lf 126456051843126) (lf 102265185861787) (lf 102265185861787)) (lf 139101174472885) (lf 123710025212113) (lf 3359011)) (node (node (lf 2885984291) (lf 16107044943) (lf 2885984291) (lf 2885984291)) (lf 55531042054213) (lf 68727060930661) (lf 3490133)) (node (lf 11068532859376786243596) (lf 1712209) (lf 1040439) (lf 12080021511))))) (node (node (node (node (node (lf 1589382) (lf 12885426183) (lf 1589382) (lf 1589382)) (lf 3288719403) (lf 62127843385361) (lf 141303956054201)) (node (node (lf 14027202705) (lf 98967321215016) (lf 14027202705) (lf 14027202705)) (lf 101167217918100) (lf 1558297154291458074) (lf 141303956250817)) (node (node (lf 10477894764999764770828) (lf 105565599039546) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 139100905971885) (lf 123709890896033) (lf 3309861)) (node (node (lf 55528088969251) (lf 123159530176596) (lf 55528088969251) (lf 55528088969251)) (lf 97926090784102505085681668) (lf 68726792429645) (lf 3244383))) (node (node (node (lf 1368199) (lf 15436144742) (lf 1368199) (lf 1368199)) (lf 16040583343) (lf 51132995510293) (lf 208915598770268)) (node (node (lf 46732801122309) (lf 139649252048936) (lf 46732801122309) (lf 46732801122309)) (lf 855785096552431766) (lf 68725987057693) (lf 3326211)) (node (node (lf 2080595991) (lf 116561118134336) (lf 2080595991) (lf 2080595991)) (lf 34638576148511) (lf 15839568068) (lf 3309873)) (node (node (lf 56628540153895) (lf 138553766936676) (lf 56628540153895) (lf 56628540153895)) (lf 12101532530700077023300) (lf 139104127590573) (lf 3457387))) (node (node (node (lf 24740957888517) (lf 10201096216) (lf 24740957888517) (lf 24740957888517)) (lf 91882494582086001678942224) (lf 14967054535) (lf 8523604031)) (node (node (lf 100615985504407) (lf 138550008840236) (lf 100615985504407) (lf 100615985504407)) (lf 136901614280873) (lf 121510330736797) (lf 3211535)) (node (node (lf 53330676293663) (lf 15301640259) (lf 53330676293663) (lf 53330676293663)) (lf 7084410014100092207262) (lf 62129454243881) (lf 3506497)) (node (lf 10920940892388331929608) (lf 1794253) (lf 140203907735727) (lf 3309943))) (node (node (node (lf 927837191354318982) (lf 100066027552796) (lf 927837191354318982) (lf 927837191354318982)) (lf 12282405043) (lf 14564270233) (lf 141304359002353)) (node (node (lf 6789122479188201341064) (lf 139650057355316) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 9224227824150620029082) (lf 17114587295) (lf 3473689)) (node (node (lf 88521223381137) (lf 126457259802696) (lf 88521223381137) (lf 88521223381137)) (lf 9445602264933595480224) (lf 16040960235) (lf 3195211)) (node (lf 10994736881380318601250) (lf 15906480325) (lf 9445818464107209818288) (lf 3539325)))) (node (node (node (node (lf 2483134469) (lf 1597575) (lf 2483134469) (lf 2483134469)) (lf 4228243499) (lf 101553901350691461298487312) (lf 16711876792)) (node (node (lf 1234000593027235859) (lf 11274838056) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 34638307581975) (lf 14967070875) (lf 9482770506747171700928)) (node (node (lf 121506572230805) (lf 123157785346106) (lf 121506572230805) (lf 121506572230805)) (lf 9298010295745849426076) (lf 9445746397716005126304) (lf 3424553)) (node (node (lf 24741763391493) (lf 136353669906516) (lf 24741763391493) (lf 24741763391493)) (lf 125908377247941) (lf 110016382146554406048989228) (lf 3408225))) (node (node (node (lf 22541666230281) (lf 16644104312) (lf 22541666230281) (lf 22541666230281)) (lf 35737416622121) (lf 1531274456545656852) (lf 208915598770268)) (node (node (lf 117108525703317) (lf 105564659515436) (lf 117108525703317) (lf 117108525703317)) (lf 101717107974297) (lf 105181121531399715726917660) (lf 3457285)) (node (node (lf 6375858207) (lf 131954281152576) (lf 6375858207) (lf 6375858207)) (lf 106115691405495) (lf 1892455) (lf 3473717)) (node (node (lf 127005875364007) (lf 138553901154406) (lf 127005875364007) (lf 127005875364007)) (lf 119311039013063) (lf 9298240007368015970476) (lf 3211631))) (node (node (node (lf 95118293082253) (lf 13892780056) (lf 95118293082253) (lf 95118293082253)) (lf 132503030849705) (lf 122060287918230) (lf 141304358887615)) (node (node (lf 819742003801809030) (lf 105565196386356) (lf 819742003801809030) (lf 819742003801809030)) (lf 136902151184537) (lf 9298167940976811278492) (lf 3326223)) (node (node (lf 53330676293661) (lf 16107044931) (lf 53330676293661) (lf 53330676293661)) (lf 1441187619047604256) (lf 62129454227529) (lf 3195205)) (node (lf 101166882300070) (lf 1925339) (lf 9372026984762365821102) (lf 3449251))) (node (node (node (lf 3288473609) (lf 13087506460) (lf 3288473609) (lf 3288473609)) (lf 1482805) (lf 123709622493337) (lf 141304358969569)) (node (node (lf 7969822190145161560200) (lf 13087719478) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103916399665309) (lf 53332555735073) (lf 3277083)) (node (node (lf 123705863938193) (lf 139651399532616) (lf 123705863938193) (lf 123705863938193)) (lf 565315) (lf 1941613) (lf 3178833)) (node (lf 1417261) (lf 647239) (lf 2056371) (lf 10201653272)))) (node (node (node (node (lf 78582687194285503361908741) (lf 1695879) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 7449600047) (lf 132506252353681) (lf 16980599003)) (node (node (lf 46730922074131) (lf 13892911144) (lf 46730922074131) (lf 46730922074131)) (lf 101717107957927) (lf 68725987057755) (lf 3162371)) (node (node (lf 121508719730829) (lf 136351925076026) (lf 121508719730829) (lf 121508719730829)) (lf 35738356244511) (lf 59930430971973) (lf 3195179)) (node (node (lf 29140078338053) (lf 126458870415456) (lf 29140078338053) (lf 29140078338053)) (lf 12027628456416746422278) (lf 130307900350637) (lf 3539297))) (node (node (node (lf 79791760533807327459983364) (lf 17046757502) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 26941055115281) (lf 121510330671253) (lf 1153060609606910172)) (node (node (lf 116558702772373) (lf 11543371820) (lf 116558702772373) (lf 116558702772373)) (lf 136902151184567) (lf 121510733455517) (lf 3178761)) (node (node (lf 12819095703) (lf 13422362691) (lf 12819095703) (lf 12819095703)) (lf 140200686117047) (lf 130857387475110) (lf 3440955)) (node (node (lf 57727112241161) (lf 139654083887216) (lf 57727112241161) (lf 57727112241161)) (lf 972891882211819656) (lf 62129856929839) (lf 3408241))) (node (node (node (lf 253959) (lf 126454038577176) (lf 253959) (lf 253959)) (lf 106114751766673) (lf 15101272277) (lf 140203773386943)) (node (node (lf 1261025489527685140) (lf 12080242740) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 9150449853405433495704) (lf 69825498701855) (lf 3162391)) (node (node (lf 53330676293649) (lf 16912449603) (lf 53330676293649) (lf 53330676293649)) (lf 1441187619047604256) (lf 57731139051561) (lf 3227975)) (node (lf 1400875) (lf 6241755205) (lf 13577312605488510992464) (lf 3187075))) (node (node (node (lf 5436219409) (lf 123155772080156) (lf 5436219409) (lf 5436219409)) (lf 169328347742228) (lf 136904298930377) (lf 141304358772929)) (node (node (lf 50031738724379) (lf 116560447045686) (lf 50031738724379) (lf 50031738724379)) (lf 139100906021021) (lf 1585320401457250336) (lf 3178785)) (node (node (lf 123708011454617) (lf 15301640271) (lf 123708011454617) (lf 123708011454617)) (lf 1728707) (lf 68726792478821) (lf 3391829)) (node (lf 11068262641749675245580) (lf 1695943) (lf 991335) (lf 11275395112)))) (node (node (node (node (lf 319495) (lf 15033491552) (lf 319495) (lf 319495)) (lf 11745452199) (lf 1745107) (lf 17114816699)) (node (node (lf 29138736029701) (lf 126455112319016) (lf 29138736029701) (lf 29138736029701)) (lf 105015642742935) (lf 53332555767885) (lf 3252619)) (node (node (lf 8117414157133615890572) (lf 13087801408) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 69823350956087) (lf 1603338648727093284) (lf 3457325)) (node (node (lf 30239321546787) (lf 139653010145376) (lf 30239321546787) (lf 30239321546787)) (lf 1646665) (lf 132507057823917) (lf 3506533))) (node (node (node (lf 110512261243017) (lf 98966247473176) (lf 110512261243017) (lf 110512261243017)) (lf 35737416572945) (lf 990909030104334484) (lf 1153060608667254972)) (node (node (lf 17044108140563) (lf 125355869110316) (lf 17044108140563) (lf 17044108140563)) (lf 106115288703145) (lf 139103322218701) (lf 3178765)) (node (node (lf 1318945) (lf 14227767363) (lf 1318945) (lf 1318945)) (lf 105015911309471) (lf 66527500755045) (lf 3375425)) (node (lf 57727649128457) (lf 876623) (lf 110621361578709332299202606) (lf 3506545))) (node (node (node (lf 1302673) (lf 139648178307096) (lf 1302673) (lf 1302673)) (lf 132503030800529) (lf 15101272265) (lf 9445881521099197104318)) (node (node (lf 88520954929289) (lf 126455917625396) (lf 88520954929289) (lf 88520954929289)) (lf 172627486793770) (lf 17114603743) (lf 3293463)) (node (node (lf 123705863954589) (lf 13422420040) (lf 123705863954589) (lf 123705863954589)) (lf 141300197744817) (lf 66527500509225) (lf 3457353)) (node (lf 58827831861283) (lf 7315496973) (lf 13577312604388730732592) (lf 3416479))) (node (node (node (lf 11879456905) (lf 136349911810076) (lf 11879456905) (lf 11879456905)) (lf 103915996995733) (lf 1794139) (lf 141304224686305)) (node (node (lf 119857371906203) (lf 131953610063926) (lf 119857371906203) (lf 119857371906203)) (lf 106115557073053) (lf 141302345490653) (lf 3391779)) (node (node (lf 2886000675) (lf 16107823216) (lf 2886000675) (lf 2886000675)) (lf 46734143692805) (lf 62129722662957) (lf 3539285)) (node (lf 846773498580123788) (lf 53331750395977) (lf 843831) (lf 12080701492))))) (node (node (node (node (node (lf 872488965) (lf 12886007872) (lf 872488965) (lf 872488965)) (lf 3288719399) (lf 62128917192721) (lf 17181909208)) (node (node (lf 7674638256168252833928) (lf 100066832859176) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 103366241173652) (lf 14967087323) (lf 141303956119745)) (node (node (lf 10478164982626875818004) (lf 13087752250) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 139100905971869) (lf 9445746397716005191888) (lf 3227943)) (node (node (lf 29140078338083) (lf 125358553464916) (lf 29140078338083) (lf 29140078338083)) (lf 97926681079912863791333380) (lf 68726792429613) (lf 3277151))) (node (node (node (lf 1630343) (lf 16107044871) (lf 1630343) (lf 1630343)) (lf 1450033) (lf 186923151433796) (lf 25502392428)) (node (node (lf 83418980732527781374738436) (lf 98967589650476) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 855784546461073558) (lf 68725718556749) (lf 3350935)) (node (node (lf 4228112411) (lf 123158187999296) (lf 4228112411) (lf 4228112411)) (lf 69823216705591) (lf 1876164) (lf 3375413)) (node (node (lf 88859811120685952352403462) (lf 139653278580836) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 12101532526851584983048) (lf 139104127393965) (lf 3178861))) (node (node (node (lf 42334217805837) (lf 13087473688) (lf 42334217805837) (lf 42334217805837)) (lf 91882494649641645491191824) (lf 14967054487) (lf 69826438225983)) (node (node (lf 10671562903) (lf 139649520484396) (lf 10671562903) (lf 10671562903)) (lf 136901614280857) (lf 139103053717661) (lf 3244303)) (node (node (lf 35736342732825) (lf 15302418532) (lf 35736342732825) (lf 35736342732825)) (lf 9371810785588751483038) (lf 66527500754985) (lf 3522881)) (node (lf 10920940892388331913224) (lf 1925325) (lf 140203773485287) (lf 3375481))) (node (node (node (lf 1187857) (lf 102265050841116) (lf 1187857) (lf 1187857)) (lf 12550840499) (lf 16711884953) (lf 141304359002337)) (node (node (lf 7969714099905612644488) (lf 102266795671606) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 9224227823600260169882) (lf 9371954918371161129118) (lf 3490073)) (node (node (lf 106113677893785) (lf 131954818023496) (lf 106113677893785) (lf 106113677893785)) (lf 9445602264933327044768) (lf 15906726059) (lf 3244363)) (node (lf 102816082665643) (lf 13758931085) (lf 1153054011731607728) (lf 3359103)))) (node (node (node (node (lf 4630618117) (lf 13422362631) (lf 4630618117) (lf 4630618117)) (lf 7449468971) (lf 132506252353741) (lf 140754200232120)) (node (node (lf 1220629) (lf 13087604776) (lf 1220629) (lf 1220629)) (lf 4228309031) (lf 9224371956933029675162) (lf 9482770506747171569856)) (node (node (lf 103914654638229) (lf 125356808634426) (lf 103914654638229) (lf 103914654638229)) (lf 1564735) (lf 9445746397715736690848) (lf 3457321)) (node (node (lf 55528357437477) (lf 138552693194836) (lf 55528357437477) (lf 55528357437477)) (lf 954875284611965122) (lf 110016824868412175078228012) (lf 3440993))) (node (node (node (lf 40133852274697) (lf 16912449543) (lf 40133852274697) (lf 40133852274697)) (lf 62125695688745) (lf 117112149942421) (lf 141304224768189)) (node (node (lf 117110136316053) (lf 11543273516) (lf 117110136316053) (lf 117110136316053)) (lf 136901614297269) (lf 139103322218715) (lf 3482023)) (node (node (lf 10805829783) (lf 136352327729216) (lf 10805829783) (lf 10805829783)) (lf 140200686117051) (lf 13208364209916567142438) (lf 3506485)) (node (node (lf 819750800968704134) (lf 139653412798566) (lf 819750800968704134) (lf 819750800968704134)) (lf 972891882211819716) (lf 9298240007367613317292) (lf 3285391))) (node (node (node (lf 139271) (lf 116558433779736) (lf 139271) (lf 139271)) (lf 132504104607919) (lf 118761350283414) (lf 141304358756543)) (node (node (lf 1253401) (lf 12080144436) (lf 1253401) (lf 1253401)) (lf 136901614182553) (lf 9298167940976408625308) (lf 3358995)) (node (node (lf 35736342700049) (lf 16107724912) (lf 35736342700049) (lf 35736342700049)) (lf 175926223028272) (lf 62129454227497) (lf 3227973)) (node (lf 101166412513416) (lf 1053962173398220994) (lf 1974385) (lf 3473785))) (node (node (node (lf 5435957257) (lf 109961632350236) (lf 5435957257) (lf 5435957257)) (lf 169328347742228) (lf 136903762026697) (lf 141304358969537)) (node (node (lf 1269787) (lf 109963377180726) (lf 1269787) (lf 1269787)) (lf 139100906021045) (lf 1585320401457348688) (lf 3391773)) (node (node (lf 123708011454621) (lf 14227767375) (lf 123708011454621) (lf 123708011454621)) (lf 581699) (lf 62129722712165) (lf 3211601)) (node (lf 26941055131661) (lf 778319) (lf 1728691) (lf 10469212167)))) (node (node (node (node (lf 1105927) (lf 14227767303) (lf 1105927) (lf 1105927)) (lf 91277957943850287122169894) (lf 8265082710607389065360) (lf 16980598971)) (node (node (lf 46732801122323) (lf 116559507521576) (lf 46732801122323) (lf 46732801122323)) (lf 105015777091751) (lf 68725718605909) (lf 3187075)) (node (node (lf 6936696433977169445004) (lf 138550948364346) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 69823350956091) (lf 59930162274341) (lf 3309867)) (node (node (lf 55528894341157) (lf 131956428636256) (lf 55528894341157) (lf 55528894341157)) (lf 12027736546106338197510) (lf 139104127639725) (lf 3391845))) (node (node (node (lf 79791760605864921497911300) (lf 85772107743256) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 62125695672361) (lf 990910679573217476) (lf 1153060609606910140)) (node (node (lf 116560313385109) (lf 13892943916) (lf 116560313385109) (lf 116560313385109)) (lf 101717107875993) (lf 139103053766813) (lf 3211529)) (node (node (lf 14966579351) (lf 13423370312) (lf 14966579351) (lf 14966579351)) (lf 140200686117039) (lf 15503769766) (lf 3277119)) (node (node (lf 26940786647049) (lf 138555109113976) (lf 26940786647049) (lf 26940786647049)) (lf 972891882211803272) (lf 69826572574823) (lf 3441009))) (node (node (node (lf 385031) (lf 131951596797976) (lf 385031) (lf 385031)) (lf 132504104607917) (lf 14564368585) (lf 1153061709118554334)) (node (node (lf 1261021641035644936) (lf 116560312827956) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 9150449853405299277976) (lf 12913288357382577569822) (lf 3211543)) (node (node (lf 87046200935750735069642768) (lf 16913031292) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 175926222913568) (lf 66528037642313) (lf 3342663)) (node (lf 32438747504683) (lf 7315497029) (lf 13577312605488510992432) (lf 3219847))) (node (node (node (lf 9731940489) (lf 125354795368476) (lf 9731940489) (lf 9731940489)) (lf 169328347742228) (lf 123709622395033) (lf 141304224751857)) (node (node (lf 10404368998033204142098) (lf 123157516910646) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115557138605) (lf 1585320401323032608) (lf 3211553)) (node (node (lf 123708011454609) (lf 15302516836) (lf 123708011454609) (lf 123708011454609)) (lf 1613893) (lf 59930565189677) (lf 3424597)) (node (lf 11068532859376786292772) (lf 1827023) (lf 991287) (lf 11543085063)))) (node (node (node (node (lf 581639) (lf 15301640199) (lf 581639) (lf 581639)) (lf 16040452267) (lf 14698586323) (lf 16846250171)) (node (node (lf 46730922074117) (lf 131952670539816) (lf 46730922074117) (lf 46730922074117)) (lf 855785096552530086) (lf 68725987057749) (lf 3260675)) (node (node (lf 2214846491) (lf 109964048269376) (lf 2214846491) (lf 2214846491)) (lf 69823350956079) (lf 13134568226422339960868) (lf 3522861)) (node (node (lf 56627600613411) (lf 126459138850916) (lf 56627600613411) (lf 56627600613411)) (lf 57729796874309) (lf 139104396091597) (lf 3539301))) (node (node (node (lf 756688309946753158) (lf 100065759117336) (lf 756688309946753158) (lf 756688309946753158)) (lf 62126769446953) (lf 990910679573102740) (lf 2089087)) (node (node (lf 30238247673875) (lf 126455380754476) (lf 30238247673875) (lf 30238247673875)) (lf 106115288703129) (lf 123709890863261) (lf 3195149)) (node (node (lf 35736342749213) (lf 14228676692) (lf 35736342749213) (lf 35736342749213)) (lf 140200551866551) (lf 57731273498665) (lf 3408193)) (node (lf 10920688686960707141640) (lf 876635) (lf 110621361574202983892762670) (lf 3211639))) (node (node (node (lf 1433745) (lf 92369446043676) (lf 1433745) (lf 1433745)) (lf 132504104607889) (lf 16711950553) (lf 1153061708313116862)) (node (node (lf 101715631349911) (lf 131953475846196) (lf 101715631349911) (lf 101715631349911)) (lf 172627486793754) (lf 15101321375) (lf 3375385)) (node (node (lf 106113677910169) (lf 116561655005256) (lf 106113677910169) (lf 106113677910169)) (lf 7121298999747529801888) (lf 7315742763) (lf 3490121)) (node (lf 10994736874783114616866) (lf 14832771277) (lf 1153054011731837136) (lf 3441021))) (node (node (node (lf 14026940553) (lf 138548935098396) (lf 14026940553) (lf 14026940553)) (lf 103916265447573) (lf 6376104027) (lf 141304224686273)) (node (node (lf 119859250970779) (lf 136351656640566) (lf 119859250970779) (lf 119859250970779)) (lf 139101174472877) (lf 123710025212065) (lf 3424547)) (node (node (lf 1306066984232058915) (lf 16912449615) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 55530236715013) (lf 68727060930637) (lf 3359067)) (node (lf 1062952877965025450) (lf 62128917192781) (lf 1684415537923014710) (lf 12214255623))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26f647c854b11f9 0x26fe2a5853d1351 0x26fc4cf85411341 0x26fe1c584368a83) (w 0x18324e0c37b084d 0x6ac0e849c3858a 0xbf40b78364938b 0x5b40ae8064938f)) (q (w 0x186430d83ce82bb 0x272617b828082db 0x91436187d50e45 0x1f7439449cb80b2) (w 0x1f224e7c7c9139b 0x1a924e8c7db0fba 0x179a352c0030d4e 0x1caa4e9c41504ba))) (q (q (w 0x15b429149d58d56 0x276617d863693af 0x1d9a4edc4b90c69 0xc1e0869b0f86) (w 0x277e047828693bb 0x17602e805f0689 0x1dd202fc5990a45 0x278639f83458fba)) (q (w 0x114a3a3c6b30e8d 0x1eec3cd49e38842 0x146c4f3c72d13cb 0xc34e869a93d3) (w 0x1a643eb86c48d37 0x3c434ec00300b2 0x42c083804501e6 0x27b6157860893d7)))) (q (q (q (w 0x1f2c4f7c7cd0e81 0x124f9c35113e3 0x1e824fac811126e 0xb1430447a18fd2) (w 0x3ee07d848e93ef 0xa12247c03903a5 0x99415689f9815e 0x27f620a850c93f7)) (q (w 0x1f6a4ffc4730c15 0x280e39f8a018fba 0x281e1a88a058c52 0xd42504c7dd0e7d) (w 0x54c5034a0b9406 0x1dee358877a941b 0x9c2507c9d50fbd 0x16742914a118326))) (q (q (w 0x27864f084289427 0x182250ac3770855 0xb2c3044a178582 0x96c24780649433) (w 0x19250dc2c90672 0xd9250ec16302ee 0x65c1384a1f84ae 0x288e0c582709443)) (q (w 0x1a9e02c86a70d99 0xb0c14446cd8eae 0x289617682868eaf 0x1ad2513c0b1050d) (w 0x16401b86c30faa 0x28ae25486289453 0x1b82516c77b0e5d 0x28c63948a2f8fba))))) (q (q (q (q (w 0x1cc2519c41d0895 0x12c41e74a358d66 0x107c2f84a37897e 0x28e60d58536883f) (w 0x33251dc14706ad 0x1f343e541318262 0x28fe30b85f0947b 0xa02520c2650541)) (q (w 0x1fa43f34a4384ca 0x2916239860c8fcf 0xa02523c5ef0509 0x18bc1404a4985de) (w 0x292e50087b48c5f 0x113a526c5650a61 0x1cfc1ab4a4f883a 0x294e3ee878c94a3))) (q (q (w 0x295e2788a558fb6 0x1d143c8c7930f21 0xd5a52dc4f114b3 0x12e421c4a5d9406) (w 0x2986308863694bf 0x10e2531c4c70c71 0xddc21d4a658976 0x29a6235860694cf)) (q (w 0x29ae13282af0509 0x1d92536c3cd0999 0x1641e086c50fae 0x1b563ea86d494df) (w 0x195a538c2af0c15 0x269c26e8a738c22 0xb0c4504a759326 0x11944fa4a77858e)))) (q (q (q (w 0x2644336898c94f3 0x19ec4704a7b930a 0x3aa53ec8cd11c6 0xa2253fc47702ea) (w 0xe2c2904a81815e 0x2a1633389269507 0x2a1e48388030009 0x1923ccc7cd0f31)) (q (w 0x183a4b8c81912e2 0x11ec3074a898cf6 0x2a363fa80049517 0x28243774a8f911e) (w 0x2a462d285229413 0x1c52549c38b0a4d 0x273439f47158fae 0x18da54bc26f152b))) (q (q (w 0xb343074a998b4a 0x13dc52987749537 0x20b44a9800494a7 0x20a44a7800492a7) (w 0x1c663ee8718953b 0x1b5c375c7d70dd5 0x2a86250842c953f 0x12551c3990a6d)) (q (w 0xd5248ec807123a 0x1aac3c74aa593e2 0x128452946ab89ee 0x1a8e35186dc954f) (w 0x149a36ec5a10c6d 0x1ed42ee4aa986e2 0x2aae28f87970d52 0x1ed4556c7dd0f2d)))))) (q (q (q (q (q (w 0x1fe44588004955f 0x2ac612580649163 0x1bca38ec7bb0e39 0x201c00246f38d66) (w 0x2ad6357872c9567 0x6a455bc3310549 0x1e6c3dd87789573 0x9d44f3851c9577)) (q (w 0xdc41b983b2957b 0xcd432c4abf800a 0x1fb442380049583 0x2b163dd87e09587) (w 0x189a554caa90009 0x27c41ab4ac78b0e 0x234646880049593 0xb9a565c399089d))) (q (q (w 0xb0c4fc42e78c3a 0x2b3635787ce93f3 0x1962567c6110c69 0x1aa45284ad18b86) (w 0x294613c87298e52 0xa02569c5a51075 0xe6442a4ad5860a 0xf8c31a4ad78bea)) (q (w 0x94c0e94ad987ca 0x2b762cc852a95b7 0x1bba56fc66b0c0d 0x206400246ef8fba) (w 0x2b8633186069033 0x192571ca2d0855 0x12572c3370672 0x1ff44684ae78fe2)))) (q (q (q (w 0x21b64368ae691a3 0x18e240cc93f1031 0xf3a49fc4c70602 0x2ba63098ae78c2a) (w 0x250e40e89430009 0x184431c416982d2 0x2bb617a863895d7 0x10e2577c5b70bb5)) (q (w 0x2b4578c4c7083a 0x23b6476800495e7 0x196a57ac39911b9 0x2be63338af789ba) (w 0x2bee49485991259 0x10aa49dc93b0009 0xd5c39f86a90eea 0x2bf633186388d53))) (q (q (w 0xb8a358c6b10de1 0x1d941e0433b8676 0x1d963348a608de3 0x10f257fc56d0a41) (w 0x79c19d4b018922 0x3e419e82e483cf 0x79e0f3806501f3 0x1f7c19dc7cd0eed)) (q (w 0x23840c989a2867b 0x2c162ae86029607 0x14744f3c9e704e1 0x2c260508272960f) (w 0x1be1d3806f0749 0x2c2e099848d09cd 0x18e42c8859f15cd 0x1f343ef4ae78c7a))))) (q (q (q (q (w 0x90c20385dc961b 0x2c463eb8698961f 0xf02589c0c91595 0x19258ac6970ec6) (w 0x19258bc0810436 0x2b42127c25f049e 0xe64298425f8c22 0x93612680649633)) (q (w 0x112a58dc31d069d 0x197a26cc4d90842 0x179c127833909c2 0x137432b4b1d8b86) (w 0x18e258fc5c302da 0x1f543684b2185f6 0x29e00180a70d2a 0x1cda368c9d10c4d))) (q (q (w 0x16419586c90f5e 0x55c019840893a3 0x1b0c34b86f50eda 0x7040e3821100b2) (w 0xb241b3407380e6 0x3f234bc17104b2 0x159c1e740fd8916 0x28413c456787d2)) (q (w 0x1d8c3ea86bc9647 0xffc20383c10092 0x1d8e4e78270880f 0x54c592ca5d0c4d) (w 0x2ca63428608964f 0x2b9c31b83e315d1 0x6942a481c295cf 0x14fc0d281c095d3)))) (q (q (q (w 0x1e5e3cb851a9657 0x189c596ca03069d 0x273c1394b2f8622 0x8ec2c08b2e9663) (w 0x2cd620083a89667 0x119c3034b378ab6 0x2cee4f786e29673 0x1b9a292c59d0a49)) (q (w 0x2cf63e886e78f26 0x35a59fc60301aa 0x2cf60198603167a 0x256e4ad88350009) (w 0x180a0f5c21d03d5 0x3740e5421d9662 0x2cc6308895a81bb 0x17325a0c0a10855))) (q (q (w 0x17d44d74b438446 0x2d1e3b18602968b 0x181a5a4c03301b5 0x5245a44b4b88ea) (w 0x2d3e06482a0969b 0x10aa5a8c37b0859 0x118c3034b5386f6 0x2d5e2508b5096ab)) (q (w 0xb3c5acc4670c19 0x2d760a980d496b7 0x147a5afc19b0381 0x18325b0c37b0a9a) (w 0x3242274b6388f6 0x14dc33b8b4296cb 0x184c30886090a62 0x2d9e33d86089687))))))) (q (q (q (q (q (q (w 0x1dd25b4caad0e15 0x1eec3724775945e 0x71c517c0db0e1e 0x2dae0a9823f0066) (w 0xf025b6c14706a1 0x17dc48147678ece 0x147455d842a96df 0x2dce20084f696e3)) (q (w 0xd545bac9ef0eb5 0x2dde20081530756 0xd544f7c9ef0e19 0x26725bdc1c716f3) (w 0x19dc4fb4b7d8cf2 0x2e0604d8b4c96ff 0x1c325c1cac91609 0x27bc0e3470d8f9a))) (q (q (w 0x2e16250842893df 0x2b243014b878136 0xa7a5c4c14d1593 0x27841ab4b8b8356) (w 0x26d44ce823f0942 0x1b0a4f0c6770cf2 0x2e3602c876d0faa 0x19e43034b8f8816)) (q (w 0x1abe357870e9723 0x3fa566cacd0e1d 0x54c4ce41338266 0x2e5605782829727) (w 0x8725cbc2331705 0x8ec5c44b99811e 0x9bc51880da9737 0x1625cec19304df)))) (q (q (q (w 0x1acc37446c58d8a 0x1ba63e980db0d67 0x180a087c10f0165 0x1b8a4e7c275139e) (w 0x15ec31346e38f9a 0x1e6e562879a973f 0x10cc2934ac58c4a 0x2e863cd85188867)) (q (w 0x2e8e12a824900c9 0x189c5d2ca4b0bb9 0x2ea60cd81c4974f 0x2eae343845f0c15) (w 0x18ac5d6c33d0851 0x1c3e55a870e975f 0xa0255ac37715fd 0xdec28c4aff8606))) (q (q (w 0x2ece0cd82a29763 0x2ed606080bf0d39 0xed429c80291751 0x2ede24f84289753) (w 0x146a5dcc2ed0501 0xbe41444bbb8f36 0x2efe3c784f6977b 0x100430186ab0f95)) (q (w 0x2f062f782868d57 0xcf43144bc38876 0x1b44301433d976e 0x2f162a5857b0da3) (w 0x9ca5e3c56d0c75 0x1e5a5e4c0db1462 0x2da428d47978fba 0xd5a595c53f1656))))) (q (q (q (q (w 0x29025b4c0d91676 0x153c0e34a41855e 0xbac1434bcb8326 0x2845e44bcd84ce) (w 0x9cc51880d2979f 0x1dae3b583c081a7 0x18a25e8c0991791 0x107421e4bd3894a)) (q (w 0x28b42144bd5898e 0xa225ebc273145b 0x17f44814bd9858a 0x10842734bdb935e) (w 0x2ae25eec44f08a2 0x170c2984ab98562 0x1ae63e186b897bf 0xa3a7c7c30e9d))) (q (q (w 0x47234ac7d50d2a 0x7420b2c04d02ca 0x15ac0f4403b8076 0x2ec268844c83a3) (w 0x2c36586862883d3 0x2f8e1398be18e56 0x9cc24880a11459 0x200c0324a2d8142)) (q (w 0x2f9e2e1865697cb 0x2a8a5f4c3770a41 0x3241524beb8356 0xc3408980e497db) (w 0xd9c1b182690392 0x194062815f0542 0xcd434b8bed0352 0xf142654bed8592)))) (q (q (q (w 0x17142f044cb899e 0x1f7c31444cf80ca 0x2fc65f08a2297df 0x17725f0cbe104e1) (w 0xf342644bf38802 0x13221e6c3e90b5a 0x26825fac3c30792 0x2f825fbc5870b02)) (q (w 0xf40e74bf98922 0x15042ab81ab12c6 0x1f2430145419342 0x1f6e3ed87dd17f7) (w 0x1f6c2a085f71379 0x2fdc44d862d0592 0x1f2a2a0c19717e2 0x20a400247cb961a))) (q (q (w 0x1f343bb8426937b 0x2fde3168b0d8fbe 0x14ac1bb89bd0b02 0x2fd42488bf90a82) (w 0x188c21181ed079a 0x26f61bb84268a83 0x65c4298bf98a56 0x2f843ef87cd0eee)) (q (w 0x150442b85810c5a 0x7b41e68491145a 0x2fd455986230846 0x2f821e6c6230846) (w 0x1dde4948541832e 0x25dc5f685f711f1 0x9b42a0889b1042 0x19cc2488bf103da)))))) (q (q (q (q (q (w 0x15044294bed8c46 0x1244516877717da 0x121c32e4777879a 0x17142cd84c902da) (w 0x96c03284cf066e 0x59c41c87ed109a 0x2fd4265816b02b6 0x17dc41f44c98ce6)) (q (w 0x166e1b382b1099f 0x96c2cd8335099d 0x179a2cdc6731072 0x286a32ec3f907e6) (w 0x19741648367066e 0x39250dc67304b6 0x286c5f6c0230042 0xb2412d83690226))) (q (q (w 0x166c5468a1b8ce6 0x12445f884cb0992 0x2acc311842317ea 0x188c5fa83cd0eee) (w 0x2f5a1e6ca2d0846 0x17dc47444c98146 0x1940898bec8997 0xcbc19b8339061a)) (q (w 0x166e164836706d2 0x1fb40b68ae50cb5 0x103c27d859b108e 0x9b41f984150a0a) (w 0x1dde12d86710c46 0x1cc4546c0a304e5 0x1f942588749106e 0xfa42e0862b079e)))) (q (q (q (w 0x21342f485e70ada 0x96c3388491108e 0x21a3bbc1ed0eee 0x286c18640878072) (w 0xb241b38369065e 0x132c12d877702ea 0x7b4311826d0ce2 0x23ca3bbc3cd145a)) (q (w 0x21c2cd88f38bee 0xda4197830d022a 0x9b40ba82c906ce 0x8407540878c46) (w 0xfdc27080650046 0x17dc40041158a1e 0xc3430e865a9437 0x155c3ed862c9567))) (q (q (w 0xf3c4a789370b02 0x196a2e3c65f0b8e 0x12c42e385cb0ad2 0xd8c32f8ab3097e) (w 0x1244311826d15ca 0x13e450d88f303da 0x964125811508ee 0x132c0ba82c9010e)) (q (w 0x133c3bb83cd03da 0x31c0324087945a 0x92c01e8a7f0046 0x14141f9859b0832) (w 0xc32063c2c907be 0xda4076832f0226 0x31c12c80390d2e 0x9b428085050592))))) (q (q (q (q (w 0x133c26581ed0c46 0x1ddc1e68a2d010e 0x21c33a84ca810f 0x19d448e4087879a) (w 0xd041a18064818f 0xa7c0d585ca87bf 0x196c1fc85ed0ad2 0x13e408a44198cbe)) (q (w 0x96c125841909f6 0x5d419a869706ce 0x2ac2280c2b7123a 0x13841b3850584b2) (w 0x28741b1456989fe 0xa7c25f81a9061a 0x196c2f6861d02da 0x213419a82b10ad2))) (q (q (w 0x140442388430fda 0x188c1368087018e 0x21e1e68a2d03da 0x214a063c0a3106d) (w 0x18ac2c3830d8a42 0x288c39587cd0fbe 0x196c0b683e307d2 0x213433a833509ba)) (q (w 0x124442388431072 0x140604383cd145a 0x1f407681130171 0x13ec27c821b022a) (w 0xd8c1b3865b0cb2 0xcd4159867502ea 0x2e42f68b4e8173 0x108c13682b3066a)))) (q (q (q (w 0x222c2488bf08173 0x21c1e685010172 0x1d243988a228173 0x160431681138fca) (w 0x86e05c84ca822b 0x132e3fa855d1021 0x13ee448854712c9 0x1574280c5f51139)) (q (w 0xdc41b983ae8ad3 0x13ee2b484fa8b37 0x15a64478a3710bd 0x171e2fa85f711f5) (w 0x2c7a315c5f711dd 0xdcc1fa8b1d081e 0x19d42998bdf004a 0x62c44d472b8b86))) (q (q (w 0x1cac2e34777832e 0x86e1e6821b0172 0x17dc443811511f9 0x124404380b90436) (w 0xccc1988064810f 0x4562f98b448173 0xf3a10dc5f312b5 0x179c2f483e90aca)) (q (w 0xf364a580048663 0x23b22e3cbf50009 0xddc293488f9002 0x21e043821a91db) (w 0x702479c5271251 0x1249bc2750e1e 0x166c19843c98792 0x122424582e48663)))))))) (q (q (q (q (q (q (q (w 0x188c21185c68913 0x166e0c988bc8917 0x2fa24a5c5f316dd 0xe645ef494f8b3a) (w 0x1f6e3ed86289437 0x1ebc3644a2d8ab2 0x28de1cc84508d93 0x21b253fc4910c51)) (q (w 0x1f943a48731151a 0x16c42ed4a8d8c52 0x2ace0508be29563 0x108c31188070b8d) (w 0x1b0c3ea86f48b8f 0x66c29946f580b2 0x2c7e1c98b36963b 0x20d24c1c5f31305))) (q (q (w 0x17dc4474b458be6 0x2fb6197895a96df 0x268256dc03d15b5 0x170c29c4bf18326) (w 0x17cc2fa8835104a 0x1401280271052 0x2fd6311842317ea 0x28b65598a2d1071)) (q (w 0x2ace05085590439 0x28b615882b31459 0x17cc41a83350549 0x122c0118025145a) (w 0x2fd42e38b6f0922 0x20e40c988528917 0x8042b381fc8b8f 0x200c48380b9009a)))) (q (q (q (w 0xcb417e84b11216 0x8064c180b883fb 0xda428180ed0042 0x2e22b3c3350566) (w 0x1342b3884d0fda 0x3bc04780a1022e 0x1ccc39882df04e6 0x1f643f287e90e92)) (q (w 0x5bc24881fd0c52 0x2172026c30f05fa 0x9cc05081178be6 0x18a43f287490e62) (w 0xd7c33a82b303fb 0x5bc248804d138e 0x242c5f2404d85fa 0xcd45a282008acf))) (q (q (w 0x4ec08680e88403 0x13f45a28065018a 0xacc1b186750a06 0x5b457b40e982de) (w 0x28442385f310ba 0x1f943a4873104e6 0x19d40fe413b8c52 0x12fc24880e90276)) (q (w 0x260c33a865e81d3 0x80407483f907ee 0xbf4026824904aa 0x1365b7848b123a) (w 0xa9a074cbad0c51 0xa8209dc023004a 0x134546416d8196 0x13604388b10922))))) (q (q (q (q (w 0x141a043c0f705c1 0x1cca0fec41108ba 0x15644d042018fd2 0x127c5eb42498aa6) (w 0xa281c0a10917 0x187433046998d32 0xc58886d68cc3 0x1b2636480588e63)) (q (w 0x1cce33a84dd0a15 0x211e477855711f9 0x4c2483c9470009 0xfdc58541318046) (w 0x3f608680fc9217 0xe6a086c21f03a1 0xfe42e641d186e6 0xe461b883908737))) (q (q (w 0x6ba1fbc3f709cd 0xfe42e541af804a 0x33601180cc89cf 0x105a20dc3f30835) (w 0x8402043f387e6 0x86010803e8083 0x2c5a01fc371071d 0xcfc330438f87f2)) (q (w 0x30e00d80c287f3 0x1022206c3eb0819 0x7c1ca440987d6 0xe5e00f8396872b) (w 0xda01ac0190069 0xdb41c240378032 0xe261b68388870b 0x16fa20bc3ef09ad)))) (q (q (q (w 0xdb41c344d787e2 0x102e1f5840a870f 0x16f20d3c01d034d 0x22542b445bd87e2) (w 0x16fe15c86088ad3 0x2b9a2e5c0191451 0x155c35545cd86e2 0x79e13481e68cc3)) (q (w 0x2ed2203c3eb080d 0x156c5b546ab8036 0xcc632e8330912b 0x2782039c3eb00e5) (w 0x1a7c001465d8cc6 0xe35080028d3f 0x16200ac6ad0029 0x1b0c02c46a18d8e))) (q (q (w 0x16636580588d5b 0x5fa046c6cf0119 0x1bfc0bf46c38dfa 0x1b2e37d817e8d8f) (w 0x85a0bfc70102fd 0x1da41e042178e42 0x12163bf84848783 0x158a367c7a50ac5)) (q (w 0x1efc2ff45638f46 0x1bf63e085fe8df7 0x2322ffc7c50bfd 0x1fa4365408d8fd2) (w 0x12163f484848d97 0x1d722b1c7e90ac5 0x1eec3dc46ff8f76 0x563dd80148e03)))))) (q (q (q (q (q (w 0x1b3a10bc7bb042d 0x1e4c3af46cf8f76 0x1b0e3ee86c28e43 0x1b1a3adc7cd0eb5) (w 0x1d2438f46c78f9a 0x1c4e3a487128e3f 0x1ab23a4c7d50f05 0x1f5c35f46ad8faa)) (q (w 0x1d363eb874c8d7f 0x1bc234cc7d70d31 0x1f0c3aa46f18fae 0x1b4e3e186d28eab) (w 0x1c0a36cc7c30db1 0x1f0c38347038f86 0x1bf63e186fc8e0f 0xa34fc7af0d3d))) (q (q (w 0x1e2402c40038f12 0xf063c483c080b3 0x1b0235dc73b0d75 0x1cec37c46c18e76) (w 0x1c2639d87088df3 0x121b8c3710009 0xdd400243c38786 0xf2e1e5800486eb)) (q (w 0x121b5c36b0009 0x2024002437386e6 0x1d7649c80048e77 0xf3a002c9570009) (w 0xdbc1ca43cf901a 0xe5e1b78396872b 0xe5a1cac3ed0729 0x205449d439787da)))) (q (q (q (w 0x7461fa81d08ebf 0xdca1b5c80b06d5 0x5c39d4373804e 0xfd6409875c802f) (w 0x241a1e7c815079d 0x20941e6473b9042 0x164188004879b 0x79a3aec55d1679)) (q (w 0x48c03941e785e2 0x1da63af806480e7 0x21da3bfc3710879 0x1a323c1c85f0326) (w 0x1e2628585090822 0xb9e134833f05cd 0x1e4e12b868906c9 0x1e8e118857114dd))) (q (q (w 0x25044b9881b0d39 0x1ebe2f584388f4b 0x1ee64c985531131 0x6fa3ddc1d705b9) (w 0x71a3dfc19d0302 0xb0454447c1831e 0x1f161608b668f87 0x215a3e6c6770c0d)) (q (w 0x1f340a684f70802 0x1e445c888510942 0x8cc188834f0e8a 0x1f5641d88411092) (w 0x6740c081d90d85 0x2424361c7bb0d56 0xb449a895d1166 0x35406d802b0066))))) (q (q (q (q (w 0x1cfc3a082010dc6 0x36a3ebc3510e7a 0x8cc01983571676 0x1f5c18888ab1212) (w 0x1f7604d81470faf 0x1f7442d87d510b1 0x1fa63dd86aa8fab 0xfa3eac7d5151d)) (q (w 0xf96293852307ca 0x156c0e3818f10ee 0x1d0438687cd10f6 0x8cc1888033069e) (w 0x20dc42f886f10fe 0x1f54430886710fa 0xfac1b686aa8fab 0x26c25084f7085a))) (q (q (w 0x20245c887a49013 0x1b1a405c0c1017e 0x202c0ce818103b2 0xd1439e82010f76) (w 0x3543a287910e7e 0x1b8c06d802d0056 0x26c11983570e82 0x1974303480b828e)) (q (w 0x19760a3809b0bf6 0x25544bf86c3122d 0x1cfc39e82010cba 0x36c016802b01aa) (w 0x8cc1ab87410dc6 0x246232ec1470136 0xc4418e891715c2 0x2b2a32ec9530cba)))) (q (q (q (w 0x35445f80bb06ea 0x2db43a086e30bfa 0x51c32e88ab0622 0x17ec42e465d8136) (w 0x203630386c38cc6 0x197632e885b10b2 0x42c2508b911131 0x204a40ac0431027)) (q (w 0x76416e4813808a 0x35440a88130fd2 0x1d0410086ef0dc6 0x26c0a3873d0e7e) (w 0x228c450831116da 0x2224449888d1072 0x220232ec65d1106 0x21fc30386630bf6))) (q (q (w 0x19763ea865d10fa 0x17723eac56d0a35 0xdd422648138476 0x23dc25084f109a2) (w 0x35405d86070cf2 0x1e443a086e30136 0x8cc0a383570e8a 0x2404443883f10ca)) (q (w 0x206432e88a911fe 0xfb436683968cbb 0x247c16088d28d9b 0x23641608926902b) (w 0x6740c081c2904b 0x202419187e8920f 0x10b41b684f707d6 0x1eda3f4c09b0942))))))) (q (q (q (q (q (q (w 0x1772404c5dd0e1a 0x1b8c5df4939846e 0x5245a6893b8802 0x247c493892d0942) (w 0x26c33d86790cee 0x18e42fd8b30928f 0x260e0c7851a92af 0x19ec33185fb1265)) (q (w 0x19bc2fd89ba938f 0x278630389c71262 0x255c33485fb1371 0x24bc4db88e105f6) (w 0x19e449349e193c2 0x1f0c4744a298cf6 0x278446488ff1202 0x124c20b465d8cba))) (q (q (w 0x100c3c284f709ea 0x1efc06086ab0d36 0x36404a809f0bf6 0x117c43a81530fae) (w 0x1b8c38687910f76 0x1cf43a087450402 0x21bc1888033069e 0x219c3f7887110d6)) (q (w 0x1e1623182330fba 0xd1422e8b851331 0x26c3ee834f0e7e 0x1e1448a887d0622) (w 0x209430447858466 0x27ac19187ba8f7f 0x1f5e1cf89070f87 0x42c21684f70086)))) (q (q (q (w 0x1bbc1a286af0f1e 0x1b8437286e30402 0x247c0198b4d0dbe 0x26c402891b1242) (w 0x1f5a412c1490942 0xfbc50b88d30ff6 0x13c427b804306da 0x1abc3c7810b085a)) (q (w 0x1b8c10086ef068a 0x36c36f86e10dca 0x1f5e0a484a10136 0x1f5c01988150c11) (w 0x1efe22f87bf104a 0x42c48380430f85 0x1b9410086ef0d5e 0x5245a686df0dc2))) (q (q (w 0x156c019809b0942 0x1a1c342899b1366 0x20bc4aa897f1262 0x1b7e3df894712d6) (w 0x241448b87c51195 0x218c3e288688f7f 0x1b7e23186de8f87 0x21fa3e1c7bf0f86)) (q (w 0x254c3e187bf0dbe 0x2f9a36fc8190f0a 0x215c2fd885d1662 0x13dc278840109a2) (w 0x1efe42a84a1029a 0x21243df845f10a1 0xd3c2fe87450f22 0x1b0c23183110466))))) (q (q (q (q (w 0x1efc3e288428f7f 0x210441e883710b2 0x197440c86df10b6 0x11d45c288f68dbf) (w 0x1b8c06d803311de 0xd5c39f8741068a 0x1efe04d8233028e 0x21943df87c511d1)) (q (w 0x232447f8901107e 0x1b7e32e88190dbe 0x1efe43084630fb9 0x22a43df87c51159) (w 0x230c46288a71076 0x1b7e32e88190dbe 0x128427b83a10859 0x118c22f88911132))) (q (q (w 0xd14371879101b6 0x2db439f87410e8a 0x20e404d8311028e 0x1efc3e2888a8f7f) (w 0x221c42f88a31142 0x197436f88851112 0xcc59b465d9032 0x1efe2fd899c8dbf)) (q (w 0x198c3e1c09b170a 0x2db439f83450cf2 0x28541d947d78622 0x1f761cc80db0052) (w 0x181c3eb89ad12d6 0xd1437185fd1692 0x51c5b6873f0e82 0x2a1c43683110136)))) (q (q (q (w 0x1f5e40c89531586 0x18443e1847513e9 0x205604d8b490c72 0x2054182846311a5) (w 0x1d041a286e31692 0x26c0a38b6d0e7e 0x1f0a40ac86d0622 0xc445b6873f068a)) (q (w 0x205433c866310da 0x118c4b547c3950e 0xd443a086e31692 0x245c04d81470622) (w 0x2b0c40c87c310fe 0x2e023e1c7d712a6 0x1f5e0a484a11276 0x1fb418887851015))) (q (q (w 0x19743fc88030fe2 0xd3a32ec28b1032 0x8fc1aa47858466 0x1e1445d88c102a6) (w 0x156c2b685dc8fe3 0x26d431d82330802 0x2cc4463899d12da 0x1d0c38083070bf6)) (q (w 0x1142401c3110fe2 0x23c08c81311216 0x26bc0a983990fba 0x200c2fd8991133a) (w 0x1d041a286e30bfa 0xa2c18887f10e7e 0x109427b4131860e 0x156c2008b490756)))))) (q (q (q (q (q (w 0x17ec48c48038066 0x4c42fd88e49017 0x19e433186771016 0x25b2098c80d0c0e) (w 0x26d423181531006 0x200a405c991133a 0x17ec405480d82a6 0x1d14371875b0f22)) (q (w 0x19dc3f8880b8e82 0xc444ab86790cc6 0x205633b86088fe3 0x54c401882591be) (w 0x118c22f88d311b2 0x1d14371875b0f22 0x235c16887850e82 0xa2c3f88307114e))) (q (q (w 0x4c618881310692 0x20f418386c312ad 0x46a098ca870262 0x4c432e40ff81fe) (w 0x264232ec7c30263 0x14344a146c38bf6 0x113401383748f87 0xe645d447f188a2)) (q (w 0x17742d8896d07f6 0x1e442a785d71006 0x1b8c386875b0e02 0x1d043a18745134e) (w 0x18ec1aa856d0b4a 0x26d45988153047e 0x17ec4c8899d135e 0x198c33c83110bfa)))) (q (q (q (w 0xd52483c3090cee 0xc4454e823f1016 0x19e4483894302a6 0xc244ab86770cc6) (w 0x4c432e8a871586 0x19765ba83aa8263 0xcc11f855b16ed 0x114432585309017)) (q (w 0x241e2be8b608c97 0x1822098c1310009 0x54c3df490b8cf2 0x9cc4e6873f06a2) (w 0x198c36183110142 0x2b0c18489570cf2 0x245622f87cc8f7f 0x54c11f887510f6))) (q (q (w 0x1cfc5b68351069e 0x182249dc311139a 0x2c2436189478cc6 0x2b0c3df893b0d87) (w 0xa2c1a4826d05a2 0x1cfc4e68a228f7f 0x230249dc83b0f0a 0x54c11f88bb122a)) (q (w 0x1cfc3c28351069e 0x24ec3618311139a 0x9b416883110f7e 0x1b0e543828b0692) (w 0x1a0c3dfc45f0c0d 0x54c4d9899b122b 0x1cfc1a78351047e 0x2841888273139a))))) (q (q (q (q (w 0x1b0c4c7885b122e 0x1962098c9530262 0xd662e1860906b2 0x1b0e48e87c511a1) (w 0x24ee33d86631265 0x1f724abca231161 0x2e040a488b308c6 0x1cca3eec5fd117e)) (q (w 0x1f7445d89af88be 0x17623eec8c710c2 0x1bc420387ad09ae 0x10ac249849d001e) (w 0x284438886b17ae 0x17f4380872f0ef6 0x7ec39382010f76 0x62c11b81f703b6))) (q (q (w 0x101e584872d0e3a 0x1eb60a487e901a9 0x2842038043008a 0x1dec37387270402) (w 0x7640fd872f0f22 0x1c740c5823703ee 0x2202203cb090e5a 0x10a23f4c875135e)) (q (w 0x1fa416f89af8206 0x15b411b81fb080e 0x1c74397877b0142 0x1c9c100818b0e5a) (w 0xd6443c44079612 0x2e121acc87b1102 0x2c24397877b0142 0x15b44d781fa93c3)))) (q (q (q (w 0xdf42318960935f 0x117c3d2802b002a 0x7644d7823503de 0xb7c16e80f101e6) (w 0x10c0fd40158e3a 0x5430349af846a 0x1eec203835913c2 0x1dec2fe87dd0316)) (q (w 0x1cbc39682010dce 0xbfc0508b090e4e 0x2cc431a86390602 0x271c48e85fb1032) (w 0xa2c1688608802b 0x52425084f0880f 0x196c2688af71176 0x21ba3ddc8c710c2))) (q (q (w 0x17643f4840116aa 0x176644086590b62 0x1e92046c0bf0119 0x1143d6808d0f7e) (w 0xb6c0ec85d90086 0xc3c11b81fb03ee 0x15b41918325064e 0x17f41ac40438402)) (q (w 0x2652046c3011662 0x267432c85c30bfa 0x1b2a16dcb31132e 0x1efc16d432383b2) (w 0x62c021808d13c2 0x101c17f83010f76 0x1dec3c8871d0e02 0x1c9c397872d0dce))))))))) (q (q (q (q (q (q (q (q (w 0xc3c13680a11612 0x24ec59886350c72 0x1b0c00a8819064e 0x71a00ac1311586) (w 0x36a021c0330ab6 0x18f2046c02d02a2 0x544a941318ada 0xdec28e4015950e)) (q (w 0x68436642db8aaa 0x2d240e18b370286 0x1abc04680330ab6 0x1cbc39686e70e42) (w 0xcc57480a104ea 0x28413a872d0d5e 0x5600a8004864b 0xe92193c4630c19))) (q (q (w 0x148429883770726 0x17742ed856d0b62 0x17c2203c6ff0e02 0xabc5a185d986ea) (w 0x18bc2f846c384ca 0x110e30686c30886 0x18be2b685b10bad 0x8dc2be84011555)) (q (w 0x1eb615a86088d87 0x14da3ddcad30a45 0x88c0d747dd96be 0x1fa61cc8aa30a62) (w 0x2ea24e3c3770a39 0x175c2ee85b107f6 0x14dc111839a93c3 0x1fa447749eb8a62)))) (q (q (q (w 0x1e442fc880311f6 0x1d043a286e30eb6 0x240c0a9831706aa 0x8fc331867911ee) (w 0x28561578a429007 0x940d683cb0735 0xe6e1cc8aa30a62 0x236447283171015)) (q (w 0x148c1bb8633142a 0x19e41cd89f50a4e 0x14d2319c6770cc6 0x32c2248347044a) (w 0x7040cd82a3053e 0x18341aa87410e1a 0x9940a983170a9e 0x25844b68963055e))) (q (q (w 0x1f72516c23f11a6 0x153c1aa87410e1a 0x239446d8153062e 0xc9c1cc82af11b2) (w 0x54c4a147dd847e 0x2672546c67906aa 0x1d0c5468317101a 0x1abc37387210f22)) (q (w 0xcc2ad81c70e22 0x1c4611f86630cf2 0x19ec38887dd1459 0x1c4631986630cf2) (w 0x9940c78ad51165 0x1f764698963055e 0x17ac29b8299089d 0x218c04d8aa0945b))))) (q (q (q (q (w 0x145c516863b0612 0x1c3438089e10ada 0x1cfc3a08743068a 0x153c0c78355114e) (w 0x239446d8153062e 0x118c1cc82af11b2 0x8fc3318679064e 0x1b8c40649e18c66)) (q (w 0x1d143c887410eb6 0x63c56a88ba901b 0x23644c982af04ca 0x20344f087dc9557) (w 0x1c44555815306ae 0x18ce11f86790c66 0x198c4b285f912d9 0x1f762fc88dc8e23))) (q (q (w 0x26524f0c66311ca 0x2a34406899d0bf2 0x2a3611f86630cf2 0xc5c4ce87d71101) (w 0x19e450a8307151a 0x1c42546c9e10cc6 0x27841578a8d064e 0xabc30646338c66)) (q (w 0x2b0c31988028e23 0x201c49184428c67 0x110e33d82af04ca 0x1ef2401c3071429) (w 0xfdc22547bd8f22 0x2abc2eb49238196 0x2a362fc892a93c3 0x23a449d8a7d0886)))) (q (q (q (w 0x110e33d80150c66 0x2424319c80d06ad 0x54c157823f064e 0x19ec33c8905121a) (w 0x29f61a28b86920b 0x110c47389051195 0xc9a221c0151586 0x110c54e48cb855e)) (q (w 0x20341aa44438cee 0x21d2406c23f02a6 0x35a482c153028e 0xa8c0478aab8176) (w 0x9940e2819b050a 0x21844c18876955f 0x223c4f688d095a7 0x1c4c3598aae95cf))) (q (q (w 0x110c00a8ae6955f 0x1b841a28b508887 0x2ba64f6888e95cf 0x26c2508ae71701) (w 0x2c2e29f851a95cf 0xd3c1ab83171725 0x2c4613989cd0e7e 0x2bba517ca2f1795)) (q (w 0x2a8c1db891107f6 0x2794380851d06ee 0x9d449b872d0336 0x225448484630a9e) (w 0x54c51780290326 0x1a8244ac0a1047e 0x294249bc31f0642 0x243a517c8ab0316)))))) (q (q (q (q (q (w 0x54c51788951522 0x243448c80a1047e 0x19e4050823f1622 0x100420348958cc6) (w 0xe6c48f89198ab6 0x28be39685f91256 0x28bc5118a911159 0x28a433b86630cf6)) (q (w 0x2bbc4954a2f9276 0xecc1db839907f6 0xcc1bb891f08c6 0x1c045e5851d0052) (w 0x9d439686af13ca 0x28bc49481930a9e 0xede49d867b0142 0x1fc31d85a70835))) (q (q (w 0xe641d98a2d075e 0x19e4231860d151a 0x19ec48f893b0cee 0x21a41bb837b0612) (w 0x1dec4f28b870a3a 0x153c13a872f0e5a 0x28454889290326 0xedc11b88ad1452)) (q (w 0x248c22743b78cf6 0x22541db88e88837 0x2a541a843b78cf6 0xc5c13981530b4f) (w 0x26d4489892d132e 0x19e43318677076e 0x9ca1dbc0a10cf6 0x62c02148958e52)))) (q (q (q (w 0x181c22f88bb12c2 0xf64024492396aa 0x7ec35f8b41001e 0x24ee362818b001f) (w 0x28be407895d1166 0x2cc431a85a51245 0x1abc39f834f062e 0x284139872d139a)) (q (w 0x1c3c0e34923847e 0x54c4918a868e1f 0x8fc1db80a1112a 0x25840198bca9247) (w 0x181c22f84631326 0x284139872d0d5e 0x248c44a8153047e 0x248e11f83b70142))) (q (q (w 0x2a3600d801901ad 0x25ec413893b1181 0x18d42b685990b4a 0xd3c18b83131662) (w 0x27343bd871d0e7e 0x284139872f0e5a 0x5040a78147150e 0x22c249dc0a1112a)) (q (w 0x24ee49d82331522 0x2a4618485a110f5 0x26844cf8ad1134d 0x166a568c5490aaa) (w 0x2b440e3459b8316 0x15b42cd8a2f0066 0x22ec00786c4945f 0x28bc23a881b12e6))))) (q (q (q (q (w 0x15b4548859b0c0e 0xc4c59886390c6a 0x1cfc1a7830f062e 0x27343bd86af0e3a) (w 0x284139872f0e5a 0x5040a78147150e 0x24ec050889502a6 0x168454e400f876e)) (q (w 0x18f4184886c945f 0x2c8a568c147145e 0x1e0c43383170b4e 0x18f431a83091662) (w 0x2e1c4cb4867945e 0x181c2d0896708ea 0xd4418b8b310c6a 0x1b9c3bd873f1692))) (q (q (w 0x284139872f139a 0x24ec5688867150e 0x2b463ea863490cf 0x279416d84631165) (w 0x22f4139872d0c0e 0x3c11988670b36 0x3e1db80a11276 0x219e13983170b4d)) (q (w 0x2d02007c923001d 0xddc584872f0ef6 0x223c15a891c9247 0x1eb4477493b8c12) (w 0x2ec1534aef923e 0xedc007893a9623 0x76c58a86bc801f 0xede0fd81f70092)))) (q (q (q (w 0x54561800f0885 0x561838638801f 0x110e18785b10cb1 0x9c249dc31716d9) (w 0x3c40c4b17952a 0x2c7658e81c0801f 0xbec591c2a90501 0x176c2758648967b)) (q (w 0x1926249842889d7 0x254a5a1c56f0a35 0x1c1c0d3400f801e 0x2d460478284968b) (w 0x18ca5afc8ed0855 0x1eb2319c23f02a6 0x2d445a44b618d0a 0x54c1a887410dc6))) (q (q (w 0x1a0c4dd899b062e 0xc9c4b582650cd6 0x3c0024b51855e 0x2dae180885e801f) (w 0x219a5bbc67b0f59 0x1fc0104b818142 0x2a3a03fc3b3075e 0x1cc4061400f801e)) (q (w 0x1cc651a8b088767 0x10a25c2c5f3001d 0x4ac06a4b9188fe 0x2c244684b938282) (w 0x2ed62d2863a9753 0x2efe47286691199 0x19fe334867f1369 0x19fc49986651259))))))) (q (q (q (q (q (q (w 0x1f2430185590cff 0x2efe5df8273139a 0x2f3c5e5c1bd1129 0xc4c1a74be582a6) (w 0x30c06b4be7845a 0x1b6c1c380010056 0x2a3435686c90e96 0x25cc33e897a8003)) (q (w 0x50418a835097eb 0x2f9c5fa800117fb 0x1cfc21583d517ca 0x15642fb86e70ef6) (w 0x1cbc4e685530aba 0x2fd6139821d17ae 0xb40a786e701b5 0x23441398bf50e5e))) (q (q (w 0x2844684bbf977e 0x2e160078b85177e 0x2c8a5dfc36d0855 0x2e442424b2384ca) (w 0x2cf2242c0f50932 0xf4427b449984ca 0x1bc407b849d1542 0x22c06186d70dd6)) (q (w 0x10aa24ec649177e 0x24821eac42907aa 0x71a36bc9810cd2 0x22b2550c02b0026) (w 0x15cc31d82fb060a 0x15ce2da85d70ada 0x10040e282130bb5 0x1c043e987130066)))) (q (q (q (w 0x13d22dac22f0f9e 0xd5259ec3eb07de 0x7025c8c22d0626 0x176c2ee82130a2e) (w 0x145c2eb4bf5845e 0x8bc10882150382 0x35424e82df17ff 0x16d41c38bf509da)) (q (w 0x1bc458a86c50e96 0x1f1c1008649177e 0x1c043e887910e26 0x1f4c3598a8d0f9e) (w 0x35a24ec5590c06 0x158404585d7036e 0x61434c82dd05be 0x13b65468b430ade))) (q (q (w 0x13b41c380331669 0x1b343a587390652 0x2a3435680590d8a 0xca411785728653) (w 0x8045df8b31093a 0x2ab43e986b30f8e 0x1c043e887210f92 0xca62ac86030f9e)) (q (w 0xe0c1be822f0001 0x1c4c35983291542 0x19fc2ac86030fa6 0x10ac21485f50bee) (w 0x4ec2ec432987aa 0x223c276c265093b 0x1d1c1aa830f0bee 0x156411f86030fa6))))) (q (q (q (q (w 0x105c27a456f9662 0x1b243b687870816 0x1e442b9cb910d5a 0x2cd63e987d10e8e) (w 0x105c205879109e9 0xd543a4876f0e8a 0xe1c189874b0e9a 0x180c2a981bd0002)) (q (w 0x54c5a480db166a 0x1e3c58285728e93 0x1b9c37187450fa2 0x209a3a4c1530e92) (w 0x15ca59ac8330cca 0x1b9c37187450f1e 0x1d24015837d01b6 0xca40a9856f166a))) (q (q (w 0xf5421585f70c92 0xdf651e86028653 0x25ec59e85590f1e 0x260436b866502a6) (w 0x8fc55286028adf 0x50c4f945738ab2 0x1e440ee817e8daf 0x6ec0da84f50d2a)) (q (w 0x2d7406d8b93017a 0xd420bfc14300aa 0x5fc0eec6e70e8a 0x1d3458a876f0816) (w 0x2c142a983870e96 0xc542b986d70c06 0x16944d0417f8286 0xac0ee80da8daf)))) (q (q (q (w 0x50c2b7831502fe 0x49410082de82ff 0x180c59f87c70252 0x50c0bf867f0ab2) (w 0x192421583d50652 0xd5a0bfc56f177e 0x54c06d81dd837a 0x1f4430185590cfe)) (q (w 0x1df43bd87470d66 0x8fc564417f82fe 0x163a2b7c5590653 0x176c039851703e2) (w 0x120426b82e10bae 0x1e9c3d884ad077e 0xc4c35680590f02 0x15bc0a3834f047e))) (q (q (w 0x17d4214842b07aa 0x1d1c3e38201047e 0x2a343e787010e26 0x156430187d30d66) (w 0xc14183886080e7 0xc540a08572877f 0xfac1f885da895b 0x1c0425680730b1f)) (q (w 0x156411f86030f9e 0x199c332899680e7 0x26d433e899c8e93 0x2a14499467d8e92) (w 0x19a4340899c8f03 0xd1403987808d03 0x156430187c90d02 0xd5a0bfc17f0cfa)))))) (q (q (q (q (q (w 0x180c2ac867f047a 0x23437387450fa2 0x53c37447a782a2 0x1a042ac87810c06) (w 0x5fc01687a70cfa 0x5fe5c2800f0be6 0xa1c144826505a9 0x1804436830705ab)) (q (w 0x1a0604d808f0692 0x1ba613282a90505 0xb543c0c66912b5 0xc1c43447a78c02) (w 0x23c3d34a8585f6 0x1a0604d8681150a 0x1e9e00d801901b1 0x13c2552c15306a1))) (q (q (w 0x17cc34044938926 0x5fe0078b8502fe 0x2b0a340c14d06a1 0x23c16a417f82fe) (w 0xb40a780da966b 0x2e160c2851a9687 0x2b220bfc17f150d 0x8fc4564b91920a)) (q (w 0x134432b4b93846e 0x5242508bf589e2 0x13a45c88933150a 0x2cc430187d10f22) (w 0x1ca5c8c30705f6 0xd143e986b31686 0x1ce2ac86030f92 0x24cc49384dd0a19)))) (q (q (q (w 0xfec2d88b9100e6 0x15b45c985dd0bae 0x18e431a82fb060a 0x180c59887cf0e02) (w 0x2cc431c40738ab2 0x30060a98ac89723 0x1cc5d44c03847e 0x156430187d3146a)) (q (w 0x71c0c0869880e7 0x2b240a780d10d8a 0x21c42568be7180b 0xefc5c987ef10d6) (w 0xbec1828307150a 0x1f4c38987470c72 0x27c5d485590c06 0x2cc4039809b012a))) (q (q (w 0x156430187d3146a 0x8cc45840738be6 0x21ec2cc8ad2877f 0x2a162b68307060a) (w 0x2a140a383bf06ad 0x260c4944ad3860a 0x2b4c49688ad0b32 0x1f4c3e48747155a)) (q (w 0x18e418282fb0c06 0x2b4e59886350ada 0x301e43d859910ed 0xd5c53eca7d0e7d) (w 0x166445e4c09828e 0x2bdc4c04c0b9182 0x2c54606c30f12e6 0x7dc08181db05be))))) (q (q (q (q (w 0x6ec1c3874b03f6 0xf5421480db0056 0x1c641a286e3090a 0x1cfc3a0836d0402) (w 0xd5c3548c090e7a 0x15742b68147077e 0x2cc431a85531816 0x2b4c2a98c0715f6)) (q (w 0x18d417d8305060e 0x1432081cb310c72 0x28d45d444858822 0x40c569c6030fa6) (w 0x168436b4ba980e6 0x237c2cc88da8daf 0x1e1460680009813 0x22540a0814f17ce))) (q (q (w 0x1b9c60583bf17ca 0x255c4e6873f0e5e 0xefe59886350dae 0x269c4cf85c314e9) (w 0x11743994a759342 0x26d44b3899717cb 0x21b45c38a750b32 0xf541df8afb0602)) (q (w 0x1cbc2fb877b1682 0x18d436b8c0912ae 0x15742a981031662 0x1cc5c88ba90a8e) (w 0x18e454286348207 0xc5460243bf9662 0x229c5f387850466 0x18e41808309119a)))) (q (q (q (w 0x1fec46788d510c6 0x1d1c3898aad077e 0x2cc430187d30f92 0x27c04a809b0142) (w 0x18d41838c06877f 0x302431a49578c72 0x26c1df855312ae 0x1cc59881030142)) (q (w 0x40e2cc8a9c80e7 0xefe0e180bb1765 0x1ca207c40f0a19 0x166431a40738be6) (w 0x3c0398a868a1b 0xd3a007cac302fe 0x5fe18b8073847e 0x1022007c00f1031))) (q (q (w 0x175c2ee8213171a 0x3e00780048813 0x7124abc08b05c1 0x1a6c53ac1c702f2) (w 0x2bee30082d4950b 0x13744fe83df0cbd 0x7d41ee80489753 0x2ece0c081d903ee)) (q (w 0x301619a82a906c5 0x2d02603c23b1105 0x11742854c0991da 0x3e0078a8e981b) (w 0x25d44a2881f14dd 0x1fdc4578a6e981f 0x2efc5374c11916a 0x1c0c0cc4c13951a)))))))) (q (q (q (q (q (q (q (w 0x71c00e81790d42 0x304c04f80d1038a 0x15fc2b884970b1e 0x2f9c31386290b02) (w 0x1acc1a28a010e02 0x1f3c0a787470e26 0x12b456487d30f92 0x5e611f8603178a)) (q (w 0x23ba256c26d1032 0x17dc4a588f717ca 0xdb61b684268e07 0x2f961f583ef09dd) (w 0x3056253857f0c49 0x19d460bc5f3134d 0x10aa60cc9291326 0x2efc58a874b070e))) (q (q (w 0xbdc4304c1b8056 0x148c60c4c1d85f2 0x189c314856d093e 0x180c3e48a01178a) (w 0x306601983a6978b 0x307e0a180c101b1 0x20625dec2a91779 0x12b600784ad178a)) (q (w 0x26844c98671134d 0xcc20683a8978b 0x1ab400086cd0eda 0x17d416e842b062a) (w 0x65a18a8d0bee 0x250c4ad86711539 0x21d418188ba9843 0x21ec18188c09847)))) (q (q (q (w 0x30862f98c20984b 0x8f4613c14f06ad 0x209c4a68a6e9853 0x20cc4ac8a6e9857) (w 0x18a424f8c20985b 0x308630187c91402 0x189a617c5f31339 0x1a244a14c319402)) (q (w 0x252c5de88809867 0xf043d54c358be6 0x1c9412347ab8b1a 0x308440c424780b2) (w 0x2332256c00f095a 0x1f4c51a8b0902f2 0x30c06c4c218c06 0x30e60c18698986f))) (q (q (w 0x27461c4c3b8d8a 0x9cc13886c50126 0x28d45f38bfd1852 0x8340ef4c3d8e8e) (w 0x1d9c24082e105be 0xf6c001869b0e2e 0x189c049809d0306 0x288c13982710c52)) (q (w 0x1f241008a351402 0x20620efc7c70fa6 0x192240c4ad15a6 0x120456140cb8196) (w 0x12b601983868903 0xd3a240c481150d 0xd4261fc22d063e 0x30fc53781410642))))) (q (q (q (q (w 0x189c55a8b409883 0x303626e8c0c9887 0x1f245008627001d 0x5e448e4c458c06) (w 0x127c4a1417984da 0x61008000988f 0xef42af8575166a 0xef6253849f0c02)) (q (w 0x304a624c5c31751 0xd143e986b307ea 0x29ba625c6030f92 0x312a626c7ef10d6) (w 0x1acc30083bd166a 0x125c0bc87d10e42 0x30a45f38bfd094e 0x1f241a287d30e8e))) (q (q (w 0x21a1dec6030f8e 0x1bb4000c001012a 0x21e364855f0aea 0x80445a87f71822) (w 0x129c24b849f0952 0x1fbc0438c4c966b 0x2cd41de830310e2 0x8046148be717fa)) (q (w 0x1f4c35987470f8e 0x1f4439087c9068a 0x127c25481790c06 0x311448e84a7092e) (w 0x148c6074087801e 0x1d1c6148be717fa 0x306a0bcc6030fa6 0x1a6a1dec0db1692)))) (q (q (q (w 0xef404a809f1766 0x1d9c35381590452 0x8a63b586f90d82 0x48c08fc11f05bd) (w 0x49c16e46f9877a 0x27c34d81d905c2 0x1be63b386f9012a 0x254170808b01ad)) (q (w 0x71c0f8818d0d4a 0x8a4016823514ea 0x246c402876b0df2 0x161c2bc81791242) (w 0x127c24b84a7010e 0x1c7c3e382010952 0xd143e986b30e26 0x31142b686030f92))) (q (q (w 0x186432b4087801e 0x21c31441798b82 0x180c3e48a01001e 0x1fbe2fb88ea810f) (w 0x1fba591cb2316dd 0x26d23f7c86b177a 0x30141b488c704ae 0x303e3818b358552)) (q (w 0x23f447b872b11f5 0x1cae2fb85f51296 0x1d763ae81211691 0x2cd62f98b350e55) (w 0x30464b38aa31351 0xd142f98b53181d 0xe1a5a9c6030f92 0x1bdc3a581590eba)))))) (q (q (q (q (q (w 0x2efc3788b15077a 0x56409080d68ebb 0x1bdc1de875d0056 0x1d762158bbf0de2) (w 0x10aa607c52312e9 0x29d40e381991542 0x1d74382802d0482 0x127c24b8c0f0782)) (q (w 0x1acc389826d0952 0x15c42b683490fa6 0x2efc2bf85810af6 0x18a430187c9068a) (w 0x66630187c91402 0xe5c6028c190e05 0xf0660e85f5186a 0x160404d8c1d1645))) (q (q (w 0x30745a941998332 0x10a43688587093e 0x1c1630187c9068a 0x15602a81590f4d) (w 0x1fbc37887530781 0xc3c16f4159811e 0x25cc08c879301de 0x5644bd8871116a)) (q (w 0x80424f8497084a 0x161c60e85850aea 0x82c0e04159811e 0x564314420b8426) (w 0x1f1c36887d10e42 0x1f245008a2b0e0a 0x307459a41598c06 0x6344ab869a8427)))) (q (q (q (w 0x29d40e380d703e2 0xef43ae8071005a 0x1c4c3e382010ece 0x2efc3e986b3151a) (w 0xfd430187c9068a 0x125c25382130af2 0x28ac3688349093e 0x56430187c91402)) (q (w 0x180c3e48a010c52 0x7c6374872a831b 0x1bdc02a86f90451 0x8d454240558de2) (w 0x1d9c02a804f005a 0x21ac17c81f0809f 0x154607804e80ab 0x125c25382130af2))) (q (q (w 0x1c7c3e38201093e 0xd143e986b30e26 0x2804515856d0692 0x25404786030f92) (w 0x5640c68629013e 0x280404386d10332 0x3c24086030f92 0x1565d98698809f)) (q (w 0xb7445c830f143d 0x2062043c55f0af2 0x47c1a8404f809e 0x4ac278411f862a) (w 0x13c56141598242 0x157c2ba8000809f 0x2ff43628a6f0dd6 0x125c2538c2917ce))))) (q (q (q (q (w 0x233c46a88cd093e 0x28ac31486270ff6 0xd1450087211612 0x8043a386b3146a) (w 0x1f1c3e987c90fa2 0x180a000cc210c06 0x235c4928c3d0fa6 0x440b893d12de)) (q (w 0x6360278ad28003 0x28040ccc5710c4d 0x205c30187c903be 0x21ca0f8c96f127a) (w 0x22e404c808705fa 0x280451182730c4e 0x1f240ef8201146a 0x262c30187c70fa6))) (q (q (w 0x24f44b788d703e2 0x1204000818d102e 0x215a000c04f001e 0x20fc42a85711892) (w 0x17dc2fa876710ba 0x129c34d88510be6 0x2940c1849f092e 0x9c43148627012e)) (q (w 0x1f2451a8a0104e6 0x213441e86030fa6 0x213c42287eb1096 0x3c02780010fda) (w 0x3102000ca870902 0x23c5af404f9852 0xf44205408785aa 0x54c24f84f7084e)))) (q (q (q (w 0x77e3388ba8831b 0x1ab43b6818d0f72 0x30a45f38bfd0b86 0x207c4cf89a711f2) (w 0x25d44d089771042 0x17cc2fb80871252 0x1f8c3a3833b0f22 0x156430087e50fbe)) (q (w 0x21e2a9855d0a8e 0x250a0f8c5231341 0x284c5e242138ce2 0x170c2ef42298be6) (w 0x267c3dc82358822 0x8a45098c1712c6 0x189c24f856d03e2 0x151c2ac80870c52))) (q (q (w 0x32a043c5530aba 0xe6428484510826 0x23f40d684dd08ba 0x259c4d485f71822) (w 0x20a44be86930d1a 0x2652065c6010c46 0x19c40f8c9611436 0x3fc03b80208453)) (q (w 0x1e2426c83b509be 0x25b4208845d0732 0x21b4114868f022a 0x180431184a9093e) (w 0x8cc59340778be6 0x6343d38b8c81ff 0x6366148bfd02a6 0x63448f8a1b1255))))))) (q (q (q (q (q (w 0x151c2ae822917ca 0x1f9435987470ab2 0x1f7c3f187910676 0x2ff434e43bd8c4e) (w 0x24cc4c081d91852 0x8341de88c71066 0x46407782e105be 0x26c04a809f10da)) (q (w 0x1dc1b68baf011e 0x8043a3833b0be6 0x189c3ec87e50fbe 0x32a03bc55d0a8e) (w 0x201435243bd8452 0x8342c6818d03b2 0xb8416f87a90abe 0xe1c07787510e9e))) (q (q (w 0x25404f83d70232 0x2edc213886d011e 0x1e441b68be5170e 0x8043a386b30676) (w 0x1f643f287df0fc6 0x2f1208cc49f0c52 0x1dc08c89d70be6 0x15742a380870196)) (q (w 0x3c00085530ab2 0x76c2de856280ef 0x2ff402c8c2b0f62 0x1f943a38c2917ce) (w 0x25ec41386270fb2 0x125c25389d70be6 0x25404f80548233 0x1b140a386bd0852)))) (q (q (q (w 0x2f9c5fe83570d5a 0x1d1c38f833b1852 0x46431487e50fbe 0x24b446089a10466) (w 0x156413894d12f6 0x22ec45f8c491151 0x258208cc7f9116e 0x197c26e83c18732)) (q (w 0x1212240c5c317be 0x13ec4ca848589ba 0x4643c2830f0902 0x144208cc5470aba) (w 0x26744b6841108ba 0x247c24289268903 0x17cc2fb84810232 0x157431387e50e8e))) (q (q (w 0x105410c82608233 0x170c29985df0bc2 0x98424284fa84c3 0x15b42f9848103e2) (w 0x156402a849f0232 0x1562a9855d0a8e 0xcec214808f15f5 0x1dc02a86290fbe)) (q (w 0x1560078001010e 0x1de08b8ad717bd 0x21e424885510ae 0x15642a3855d00aa) (w 0x23c37440558002 0x4664eb8626822f 0x2eda130c7c91402 0x1f7c19d894b022e))))) (q (q (q (q (w 0x30bc08bc49f0c52 0x156454e86730d12 0x23ec50d88ee890b 0x45e08b8c050bee) (w 0x120226ccc050e05 0x45c26c84818be6 0x151c2ae8a9d090a 0x3c00080550ab2)) (q (w 0x2f9c0c640559032 0xcec3f286b30e8e 0x1f8c3c88be50fbe 0x24ca08bc49f0c52) (w 0x247c495892d1436 0x2e1c43682f9022e 0x17cc31487df0676 0x30344da4117893e))) (q (q (w 0x259c06589970be6 0xdcc5ef40cb822e 0x63460684fa831b 0x15741de848583e2) (w 0xeba1dec5590a8e 0x104422e839906e2 0x17cc08a883512da 0x1804311868f022b)) (q (w 0x32c1de84810196 0x151c2ac8055022e 0x32e00780010aba 0x26c2548bad1455) (w 0x3c06582f910da 0x1dc424405580aa 0x215c2a388550aba 0x15404340778ab2)))) (q (q (q (w 0x42ac85470aba 0x1f7c62140559032 0x9cc39789d50ef6 0x237c4d080878142) (w 0x45e11484848197 0x17cc08b81151339 0x17cc50d88e4822f 0x45c28188d311ba)) (q (w 0x151c2ac855d0196 0x15440c80770aa6 0x65438001001e 0x54c11f8a5d0c51) (w 0x1de24f8a0c80ab 0x152065c66f0c11 0x8fc51d4055893e 0x8a61818a14822f))) (w 0x1d7c6ff0ef1 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,544757697216952384430357291049),(1,14942159955973048942596),(2,2064508),(7,66498742336053757865033852),(10,9445872513898734067869),(11,7),(16,92369178460297),(26,9740205143287027277828),(27,9740205152083120300036),(29,7416419876731041923217),(31,116561924391109),(32,109961364504713),(33,89464679944432381115793433),(38,8154023897059201384501),(39,435582533303392589543607963695420784451590),(42,37783101264013717529763865),(44,14942214005766452543494),(46,864796144299327633),(47,16980517093),(55,12101532526851584983057),(57,1441214007528112169),(59,4612122914324849606681),(63,7969898772232433631384),(67,1031393039849267225),(70,10330613552982870097937),(83,1703885825068828578298268649308164),(92,7600927858112060326022),(97,1252030385236402194),(99,5756068744873541566485),(101,140204444229816),(102,100066162573463),(105,1955499000746660233224),(110,55617081717386495095152791),(116,68725651447828),(124,75564800543959785789448349),(125,619037123143232545580559614108),(126,121506639339669),(127,37782916796561983975792665),(129,139104127590512),(134,16040427691),(135,851279296425296021),(137,209460522229801),(138,1144046811603738696),(139,11806425149668885504025),(140,25503244413),(143,1441324508446679071),(152,1153060607593250925),(153,122610177753243),(157,104465887019143),(172,1585320401322631191),(174,8301962670360853979270),(178,66497856833785376866992273),(180,88521223381088),(182,855785096552530079),(188,1153061708514549982),(191,11806488226453558616105),(198,17114734823),(204,208915598811243),(211,10847144912193109418018),(215,100067236446375),(232,126457260597382),(238,11806389120871866564617),(239,5172611207969499804207835650457734),(243,619032286222306828269533659270),(244,118761349439511),(245,128655344099495),(248,9408924968254215815240),(254,9445818456959444811977),(256,3383611),(261,10920972448372451778596),(265,141304358903904),(267,128452426897000134244384806),(269,2080889),(270,66527433236500),(276,1121496924677316765),(282,77380661380311127124877513),(291,2271823013599736708748040867020806),(292,1080989263015518249),(294,72845381487569829492818054),(295,8892258491165993844870),(303,9445881522748665946302),(304,25301917821),(311,1955517018993661739016),(362,74960485212607560323104916),(365,13134536690777708634148),(371,1148520721598988442),(390,1062957274400325656),(401,15237276342003666550819),(402,18777313044665362520900572755829923846),(403,16711753912),(404,4464621029774571413536),(408,633898146049189266215732322480),(413,3449173),(414,563003285909970964),(418,3416405),(428,42540367084070698059015486180065853468),(437,67),(438,186923151433795),(440,1613958),(441,199),(442,1728646),(446,28253823080),(450,11953868503918762827780),(451,11953940561512800755716),(452,11953940565911115702276),(455,1076457628526428294),(456,125358017413317),(458,21878079559),(459,21878325319),(461,1144046262251233463),(471,2793801),(473,163424406938748711427205283844),(475,27404360062709763976092039114932252269254893764612),(479,6004048859930275222085978252566536),(480,1040454672580345928),(481,1679494),(484,1794182),(485,1925254),(486,1884262),(487,128657491853447),(490,186922681606164),(495,9408767324130752200838),(498,15369666760),(505,1008921229187940496),(506,79),(507,1144037465621479582),(508,1148548761762881719),(515,1052318857307773728195936329776),(516,33615797797733748519987331612018494027432533819398),(517,12396716465226405969936),(518,12396716473473078755344),(519,77380144799411771899748512),(523,1576329145188302878),(524,5192928280498603559502268958359721),(525,76775054668777454590017719),(527,137453652058290),(537,125908645748885),(545,1153061709117513791),(580,8154447273364238590130),(581,563003285439946772),(583,828759099802067089),(585,12986944728738533384224),(588,139101174423733),(590,137451705655474),(598,802215371406632653983806726148),(612,50583239565341),(613,900812293511520361),(615,100065759666200),(619,13503584176538450182190),(627,1080995317913796782),(629,63478101039934802937515626723245686817),(630,137451705655477),(637,1035937876733272169),(640,126455112474664),(641,563003285439946777),(642,7600927850414539522182),(646,9445872513900143747292),(658,132506520682669),(672,563005484932964397),(691,837765198806908986),(692,8634089657919538003996),(695,544997681681211424),(697,4464621008333893345312),(711,1657386792259280944),(717,1026915276597567525),(723,169878909075488),(730,933440945612940497178895654937),(734,13503584177088541540398),(735,140754199961769),(739,8412471985915394564120),(741,193140408490553001469529890820),(742,77380587593334830608720060),(748,16778674310),(767,1819523526744129590),(789,109963377582152),(791,13577880128860883583024),(793,34155733455309678701781017),(804,1531277205727518740),(805,9482774998799779152022),(814,11843278113668143284232),(816,4464621025928092917792),(830,1157564200911765600),(831,1157564200911765568),(832,1441205211435089949),(842,14351864145614343290884),(843,9445602264932320223377),(844,14499438098204019703812),(845,14647012050793696116740),(846,1582191371073917402547305542893572),(847,14794586003383372529668),(848,14610172612439680614406),(849,3318039),(850,15089733908562725355524),(851,15089787958356128956422),(852,3136252773042634358804),(853,1582191373794443236556237485244420),(854,14351918195407746891782),(855,3481897),(856,3514653),(857,3547417),(860,3252489),(861,3350793),(863,3219725),(864,3350797),(865,2292169807269766059423063941128228),(866,14462598659850004201478),(867,1896038535417593891),(868,14794640053176776130566),(869,1860009738398629923),(870,3763455571901072670726),(871,1914090322020622378),(872,68727597793384),(873,3252501),(874,3186967),(875,1139541009463378020),(876,3252503),(878,9445872513900143411373),(879,99136086609449551411879961),(881,3449113),(883,3514649),(884,869298094457921684),(887,3416349),(888,14499618272979467206722),(889,3547421),(890,10662569380665836568582),(893,1765480331215683638),(894,1787998329352536118),(895,3481929),(896,3481969),(899,3252519),(900,3350823),(902,3449129),(903,11400556238304780255240),(904,136903694672053),(905,3547433),(906,3219755),(908,3416365),(910,3481901),(911,3547437),(912,3514697),(916,169878908960800),(920,238049972101145),(921,9408852908468805836960),(925,1867876),(931,3547457),(932,1157565308946219104),(934,3219781),(935,3252549),(938,3252551),(939,846776247090618516),(941,3449161),(943,207),(945,25300475940),(946,1148557009039663292),(947,14610298737421724516418),(948,95668115996806),(949,15053020595190753755202),(954,2793753),(955,1026913077574344741),(957,3514709),(959,990909030103941254),(960,141304224292990),(961,8412471988114417819676),(962,1441187619047579689),(968,3514721),(971,1878060425221546020),(972,3449189),(973,3121509),(976,3383655),(977,1393950400650569263106893410370587686361759750),(978,554626153516774707917492453380),(979,153933775577095),(981,2271899778577775274351287710793772),(982,140754200043703),(983,1130524467246309524),(988,8412724196295184293984),(989,1139536610007023640),(990,3023201),(991,17181909217),(992,89464348029139844178714632),(993,9445732885816805687392),(994,139104932602037),(997,25301065820),(998,139104932995288),(1002,1603411766451937316),(1003,34155733455309677091069977),(1005,68727597760604),(1006,126455917830196),(1011,3383679),(1012,127007083380904),(1016,14899937430),(1025,1139547607204798621),(1028,10957874945921974403120),(1029,279803768023152512159233417241),(1030,279803768465896887926399508505),(1033,111225344855152482161532973),(1034,139104932995256),(1036,1736788),(1042,9335173998771398639668),(1059,8855337975369738035254),(1075,4685765761137155244052),(1078,1277980),(1095,1490998),(1098,292763116058705940),(1112,1409068),(1125,136902688039093),(1128,1474612),(1142,1876037),(1145,107765025243200),(1154,1008892082800304153),(1155,107598567364772951415431204),(1157,139104932864184),(1162,16712081633),(1164,1052318857307773724347175665705),(1166,1572928),(1169,108307600023577),(1179,119688341966159519812812806),(1180,111225344855152482161369129),(1181,11806488200064876650521),(1183,9445872513898264404125),(1185,1835104),(1187,140204713124024),(1191,132506520494149),(1193,2031736),(1197,2080894),(1208,954858789118541908),(1217,13134568226422339772457),(1239,90673421170501635002310673),(1246,186930197921877),(1247,8449599696438547857609),(1248,1531279404817883209),(1249,136903694655657),(1250,8523224525002375504008),(1251,1603389776219381796),(1252,869295895300423853),(1253,2271823009066154195719340926566406),(1254,3416373),(1255,544992733073539092),(1256,2555776747748960717202868393869318),(1257,9445818464106471301265),(1258,3449141),(1259,1876077),(1260,9445872513899807908021),(1261,9445872513899808170197),(1262,2150158270771006118228631549427716),(1263,103366241173525),(1264,13171484235866900856880),(1265,122060489146518),(1266,3481957),(1267,23958298660),(1268,1391671665465532452),(1269,1144046262452805830),(1270,140754199961781),(1271,11843278096073809494024),(1272,3088705),(1273,207262304419872),(1274,1638472),(1275,140754199945385),(1276,959366238378991769),(1277,117110270763161),(1278,77380144799411771899379857),(1279,1153058408100200601),(1280,3416445),(1281,3121473),(1282,21542969436),(1283,563000535318773792),(1284,2629917),(1285,209461327675424),(1287,3121461),(1288,169331569106985),(1289,16175112365),(1290,136901815623861),(1291,140754200043701),(1292,140754200043689),(1293,140203907670217),(1294,8301962680807086891142),(1296,169331569106989),(1297,169328347815977),(1298,842272648067260564),(1299,959370086871089309),(1300,1157564209166024768),(1301,208915598581789),(1302,9261305975276662366391),(1303,139104127131760),(1304,2531609),(1305,122060287942854),(1306,3547445),(1307,1040453574210429078),(1308,127006882062505),(1310,3449209),(1311,139102315307186),(1312,1121500773102297238),(1313,103366442541237),(1314,136903493353625),(1315,116010826244244),(1316,1139513522411446450),(1317,3121521),(1318,130307900367046),(1319,118761551610006),(1320,2398315446753187594260),(1321,1535780805421957152),(1322,3121505),(1323,1715924790651093024),(1324,2892097),(1325,1445708813008863264),(1326,209461327560736),(1327,9335065929974743187604),(1328,1153061709319864508),(1329,9445872513898264363165),(1330,8302007727800892760212),(1331,972894631594459205),(1332,140754200305877),(1333,136901480063124),(1334,9298217482222181122204),(1335,2150158270771006118235229424582662),(1336,1153058408301519029),(1337,1153061709319880926),(1338,10920940892388331905032),(1339,833265447134494760),(1340,14563876936),(1341,9482581286284998475860),(1342,1445708812404367385),(1343,25503178877),(1344,959370087072440473),(1345,129757741752521),(1347,1523770),(1348,1139547609419489464),(1349,1153058407294894233),(1350,153933305774087),(1351,1376296),(1352,9335119958324179501084),(1353,15369674953),(1354,2629941),(1355,176475173322772),(1356,9445872513899338105005),(1357,1153058408301600921),(1358,1966192),(1359,2318615),(1360,89464347885024655834292229),(1361,15503794342),(1362,1441205211435089945),(1363,12581116354168382291997),(1364,1876102),(1365,1261090910469521416),(1366,3416421),(1367,8782738975630664750635042562318344),(1368,13577880060690558484528),(1369,4464621019328405643289),(1370,15368822853),(1371,7121271975400382447766),(1372,869295345141883030),(1373,2924885),(1374,3837377668280903565332),(1375,118760745795718),(1376,9445881521099196866743),(1377,1245208),(1378,196271215050844),(1379,208915598712877),(1380,544992733878943776),(1381,1040450275272892566),(1382,3088681),(1383,1153061709319864540),(1384,881490688558824614152492589092),(1386,1139511872942653613),(1388,1153060609606656197),(1389,8892235968219786322073),(1390,139104396026052),(1391,140204444623064),(1392,140204713124056),(1393,169880251301908),(1394,9408767325230800699526),(1395,30528955996465789566951449),(1396,140754199945270),(1397,1153061709319733436),(1398,9445872513898734117021),(1399,9445854472002500821046),(1400,1139529467276009620),(1401,1139529467276009625),(1402,905332938588864564),(1403,1153061709118447806),(1404,1148557009979449534),(1406,9408979025753261441212),(1407,828761849185280157),(1408,959382182505381981),(1409,9150611980239077974053),(1410,206716306792489),(1411,468429891147571236),(1412,169330495365145),(1413,13134568225872583925796),(1414,209463139803204),(1415,111225344855152483302383633),(1416,855784546461073431),(1417,8523368655035536171161),(1418,14352044320389790793794),(1419,21542379556),(1420,15973802185),(1421,1441221704109449264),(1422,89469292342050336423616548),(1423,99139259521501017833545736),(1424,9445872513898734166197),(1426,563009331411681312),(1427,4612172460517820334105),(1428,136905372475576),(1429,32644797613767974040444964),(1430,209461327675440),(1431,4612172442925231693872),(1432,16980598910),(1433,4612194960923368546349),(1435,99136086609449551411879944),(1436,17181909145),(1437,2629913),(1438,193520556695584),(1439,4464580457792821968916),(1440,1531270607113986073),(1441,10330469437794794242065),(1442,14647174191377277050914),(1443,66527433236516),(1444,10330505466592283009044),(1445,140754200305865),(1446,84628386370159656615223316),(1447,855785096552530073),(1448,349852148927508699013581582423682982420505),(1450,17181909193),(1451,102762421346442267177754644),(1452,16711614617),(1453,16711491737),(1454,10330613566177009647636),(1456,136905372475575),(1457,136902688047257),(1458,972892981521997977),(1459,139104932602040),(1460,2398292919958219440136),(1461,9334921799940239065116),(1462,1441187619047448601),(1463,1491065),(1464,3837377677627759034388),(1465,12987016787981905764384),(1466,2695489),(1467,139104932602039),(1468,1337604827618082848),(1469,257511175503540295367609548808),(1470,9482770507296993689696),(1471,1139547611097112745),(1472,38386531012023421849829401),(1473,4464440864347859001376),(1474,13134568226422339739683),(1475,1531277205324406809),(1476,4464580493529634439197),(1477,8523251547150365376681),(1479,2271830445472209030955562512285702),(1480,1153060607593250942),(1481,864785694038827049),(1482,7859159753297432559769),(1483,4464440864347657674784),(1484,81921737293877),(1485,36574175475930882816450589),(1486,30527332484806378459922440),(1487,208915598811237),(1488,1715930838636208196),(1489,7600927850414807957638),(1490,14056927950305179074608),(1491,4612194984565888647216),(1493,136904298733752),(1495,563009333223923732),(1496,13134568226422340100169),(1498,9335178527112722612397),(1499,1531292599292960788),(1500,842274297536200861),(1501,1715930838636208164),(1502,869295345544437908),(1503,186922681524244),(1504,116011094679700),(1505,7969952814327913685140),(1506,9482653343878499565664),(1507,1139548159443697773),(1508,238708374114566152),(1509,31736701080326920464400393),(1510,102816485318804),(1511,382835107532316680),(1512,238708374383042568),(1513,208915598680093),(1514,1139527816867717268),(1515,50583239565332),(1516,1121499673456353428),(1517,139653413257342),(1518,76775054659764756971503766),(1519,140203907670214),(1520,68725651185700),(1521,68725651185684),(1523,1441187618846269481),(1524,15839567941),(1525,127007083389097),(1526,106115691405438),(1527,28186746972),(1528,8855464037671833509925),(1529,111225344855152483302449200),(1530,871587168318328558143272615968),(1531,563009333223923780),(1532,1531353631046729813),(1533,27918278760),(1535,7464659628803063442917434270801961),(1536,4464580493529634439193),(1537,36574175475930882816417817),(1539,6346436628220253446184),(1540,1531349773092036633),(1541,9335119948974236925996),(1542,9445881507354093625504),(1544,1080955177551052872),(1545,3791507817615253956627998588333557120564887568),(1546,1711436585461522509),(1551,10330613560679854186504),(1553,8264992624863697272860),(1554,8855288435223476666396),(1555,1441187618107891729),(1556,1441187617638129681),(1557,4868055635485055811972414025482256),(1558,5152044032257279188555372718964752),(1560,27985420396),(1561,141303418986592),(1563,693330444336668662314211360776),(1564,973040820109872077192202076164),(1565,106179065685379638026531966610743079518212),(1567,1441221704109383721),(1571,123153691680853)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2320383,get4 s2320383 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2320383 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d2a1dec2650509 0x2eac4ca44818cda 0x22ec17e8874890b 0x137e15a8baa89b3) (w 0x1c42284c6871695 0x8dc5d3454788ea 0x2c3431445638b02 0x51c5a4458d892e)) (q (w 0x11d428846898136 0x35a288c6830822 0x161c4c1468d8eea 0x1f7c19d89c08d1f) (w 0x29aa375c49f0c52 0x1c0e06d86f9811e 0x64c3138a0f04e1 0x1f8431347058af6))) (q (q (w 0x1a3c2c3872b93ca 0x95c17e83648ebb 0x189c52585d68f13 0x1ea652e862c8f27) (w 0x2caa3d8c4dd1465 0x1fbe0c782370afa 0xa8a2f1c3fb0bc5 0x260a3fcc265055a)) (q (w 0xe4421b45778aee 0x3540f484f0909b 0x2af2438c6e70f22 0x1afc36248b78326) (w 0x41c08581270096 0x23365718274824f 0x2c224a5c1911875 0xa024abc73f139a)))) (q (q (q (w 0x182a4b6c26705d6 0x1a0c3034977856a 0x93612e824c92fb 0x26004800b1199) (w 0xd1413a80131681 0x2406d86e1139a 0x1d4c1ca4009813a 0xb144b640138d32)) (q (w 0x233622c8a3284bb 0x1d0a506ca030c4d 0xd4c2ee8a1f8e02 0x292e0a98bce9477) (w 0x2a1618d814506a1 0xd5a569cb310a19 0x293429149ef93de 0x2b5e56c8390949b))) (q (q (w 0x2b8e21c83e30721 0x182a57dc23f0085 0x1ef42ee4b238cc6 0x198c32c47bd89ee) (w 0x16642e685209657 0x2cd630885f08b9b 0x13d25a9c6790f7d 0x1e3c2ed83550c8e)) (q (w 0x1b9437187010e82 0xcc200855b01b6 0x1ef2323c153047e 0x1b962508401029a) (w 0x3523dec46b0c15 0x1dd60a384290eea 0x109a45bc0a1116d 0x181a5afc5191576))))) (q (q (q (q (w 0x9641b44b8d88b2 0x2ea60a9835484b3 0x181a5d5c3450851 0x15f42eb4bad88de) (w 0x2a5654a82729767 0x22560a680a31129 0x2f3e200855b0bb5 0x13d45f2ca5906a9)) (q (w 0x195c32c84d1061e 0x2c2e0c98b0a97fb 0x10da602c0991699 0x305e2488c0f883a) (w 0x306618f823106a9 0xa9460dc4490a6d 0x1ab435e8048983b 0x308623181d08d7b))) (q (q (w 0x2f742f7813902d9 0x13d20b6c451089e 0x4dc0664a5994b2 0x107422788cd17bb) (w 0x1e543a38356985f 0x113c5ee844a986b 0x30f620084f49877 0x1832620c2c716c5)) (q (w 0x29d45a24c438576 0xa82622c937038a 0x2d9422885ef0c9e 0x15345d3464f8192) (w 0x2eac3c64c498af6 0x312e22c860c9757 0xebc1d54c4d856a 0x19341128346875f)))) (q (q (q (w 0x314652a8628989f 0x314e1a88b3b01b1 0xcf252bca570c51 0x16cc537433d893e) (w 0x11bc30645b38b76 0x1e8e3d186268b77 0x31562a285b90bb5 0x315e18f832114dd)) (q (w 0xd3c108814113a1 0x31660e28c2906ae 0x9ca45bc37b116d 0x2e943164c5b946a) (w 0x15ec0c9851a974b 0x1c2c4e6827098bb 0x1d1c3898c5898bf 0x1a64049827298b3))) (q (q (w 0x124421c4c618d8a 0x51c1374c63811e 0x8dc5d2426f8132 0xc640aa8a6e98cb) (w 0x319e1a78357150a 0x189c1ed84950ecd 0x23b42134c698c52 0x31b633589f698d7)) (q (w 0x1c2a637c66b0c11 0x2f045324c719402 0x27c34c4c738162 0x19b43df4c75812a) (w 0x29960588a6498ef 0x6162ba818513b9 0x30ea1fbc48707ed 0x31ee20e8c7988b2)))))) (q (q (q (q (q (w 0x144428784870661 0xed4010807b00fa 0x8623a86830822 0x54c03dc49f09e1) (w 0xed623a897c8663 0x196a288c3990c95 0x11442f580cd026a 0x28ca325c4dd0896)) (q (w 0x107461d4bdd97ba 0x272616089c898fb 0x18a263fc4bb137d 0x1efa631c27318c6) (w 0x1a1c5344c818d0e 0x27404986989907 0x321e33689f6990b 0x29a2644c345176d))) (q (q (w 0x54c1ab4c8b8cda 0x323e2bc8626991b 0x128c3d1876b048a 0x1ab43918629092a) (w 0x1c8e18c831b0d4e 0x324620e84590871 0x172a2d3c5a704e5 0x2fa41d24c938802)) (q (w 0x13743388656992b 0x5ac0ad8064992f 0x56e0c9851e80cb 0x1a820b5c66504bd) (w 0x4b4350425f8e0e 0x82427b84f100ea 0x23c1bb8abc8e0f 0x326621c8abd886e)))) (q (q (q (w 0x147428d83d70709 0x326e1cc87b0870b 0x196264ec9cd04e5 0x18a264fc5c9066e) (w 0x2eec563449b8936 0x129404c8be29777 0x32422d8a4e9943 0x329606282a49947)) (q (w 0x189a653c197168d 0xc0c5134ca98aea 0xf3c13585d89957 0x32be0c58886995b) (w 0x11840664cb19152 0xdcc26e84530896 0x278a659c3cf06ea 0x32d61e483730046))) (q (q (w 0x2f5a4f5ca4d13d5 0x32de2868a4d8922 0x295a65cc3731471 0x2644274cbb894a) (w 0x1f40e74cbd8146 0x155445b4cbf839a 0x261444c8993116f 0x18a2660c3c110a2)) (q (w 0x115452f4cc3893e 0x33160a98b4894bf 0x1b2437680f705bd 0x5ec102869c998f) (w 0x5ee0aa834b05ba 0x22c2102ca01158d 0xc0c144469d8606 0x332e18380b49993))))) (q (q (q (q (w 0x33364938685132d 0x26d2667c6851539 0x9da668c66f0d0a 0x13c2063c301018e) (w 0x14ec28d42779756 0xcdc2e286589757 0x3356514899a99a7 0x24b266bc371086d)) (q (w 0x24b266cc6830d0e 0x336e66889330cd6 0x3376492823b1171 0x337e4d986631369) (w 0xb92670c2ed1429 0xb9630b826705de 0x2eba671ca1511ed 0x250a5d7c09b0952))) (q (q (w 0x99c1424ce58cda 0x33a6331800499cf 0x9de0a684a104ed 0xc362b6857b0619) (w 0xa8c627c135189d 0x33ae0d58533053e 0xa8a676c5810c4d 0xd146044cef8356)) (q (w 0x33ce3358a9c99e3 0x33d60d48341053d 0x98e0e68cbf04c5 0x295627b8a550c59) (w 0xa8a67bc149094a 0x10ea67cc023004a 0x28043144ae395c6 0x12940a68a5499f7)))) (q (q (q (w 0x2ec65628bb094ab 0x2f7c2e184450cad 0x33de2008cf699fb 0x28ee0a984011475) (w 0xa7a67fc3091159 0x73a680c2a3026a 0x32a463440418082 0x100c0aa84f6839f)) (q (w 0x340e0d585328807 0x18b2020ccbf0081 0x99c5434cbf9402 0x341e1158cc69a0b) (w 0x1284529809b16ad 0x15f45d54a538292 0xebc2134b57832e 0x2eae0128aa8875f))) (q (q (w 0x3c19682e906c5 0x160465f400f8c46 0x342e59d80d49a13 0x702533c08f14cd) (w 0x19dc36e4d0d8e26 0x1dd625487748dbb 0x30820e8c02703a1 0x1b5c6054c21804e)) (q (w 0x302e05888188daf 0x22c2666ccd91999 0x7c3664cd9945e 0x1b363398cd2803f) (w 0x2c4a62ac22f18a9 0x25ec6154b1388ca 0x26064c08c2c9857 0x16ca2dac55b0b69))))))) (q (q (q (q (q (q (w 0x156c36143f187e2 0x1b0e2a78bfe8b67 0x1022383cb3d0e0d 0x90c3d144098b1e) (w 0x16a41e385ae8f47 0x16be30e8a868b53 0x16ca52fc41d14bd 0x26c3ba45b3831e)) (q (w 0xd6666883588eeb 0x223a204c01d0811 0x12cc31a4bff84ca 0x12842644c2d9662) (w 0x1df44ef842a8993 0x1f062aa87c099a3 0x55a669c66d13d9 0xacc15046f58dea))) (q (q (w 0x6440c1869a9a1f 0x344e24a8a6e9a23 0x32a431386290b0a 0x106c310841e9a2b) (w 0x30a68bc269083a 0x9e268cc6c90db6 0x1f9451a8a191962 0x161c5d84d1b8c52)) (q (w 0x347645b88f89763 0x362143cd05050d 0x21320a8c151005a 0xf842f0484d883a) (w 0xdec2d943e18bce 0x2e462608b908b67 0x10a68fc5b713c1 0x10e2ac8603159a)))) (q (q (q (w 0x9e2566c0a10851 0x264518cb4d1462 0xf1e1e38a6c9a43 0x226445184a116d5) (w 0x35c64286c494db 0x19ac4d04b6b82a2 0x19c44d84c85934e 0x2172691c9b91332)) (q (w 0x23da692c8510cda 0x249a693c9030cda 0x206a499c9330cda 0x18e2694c8330cda) (w 0x1844695c63707d2 0x51c5284d2d8cc6 0xa642884a518132 0x2d542318aa30736))) (q (q (w 0x14dc0138aa89a5f 0x15ec28f4d319756 0x26842aa89669a67 0x153c2ad89629a6b) (w 0x153444d4d359a6a 0x265a69bc5cf1a6a 0x312269cc899047e 0x8fc4424c498802)) (q (w 0x185c5314d3b91be 0x27c64f880729a7b 0x2fc644f8bf111bd 0x2c2a5a2cb45126d) (w 0x263268fc54f1a3e 0x34fe44b89870aa6 0x2ea26a0c8b711dd 0x64c46e4d438e8e))))) (q (q (q (q (w 0x140c4cb4d45933e 0x262c46f88571a8f 0x261c05088529a93 0x353609480d49a97) (w 0x27826a7c49f0f51 0x14ee2be8b570a76 0x27865ab819713cd 0x2c2a29dc23b0a75)) (q (w 0x21b2585c19313ce 0x283458d411d823a 0x354615582809637 0x29ba6a9c30710d9) (w 0xaac4b64d558472 0x2ef60588bbc92db 0x32326abc49f0f95 0xc3c1a74d598466))) (q (q (w 0xd435c86a09ab7 0x99415682828d73 0x9e60c582789abb 0x2f426afc0ad10d9) (w 0x287c2ed4d618292 0x31a40498d109ac7 0x3e15a800e9acb 0x359e1bd857b17ed)) (q (w 0x30f2621c4791885 0x30d60a9823f186a 0x35726b4c6170c75 0x97c0d34d6b8156) (w 0x15fc255862c84bf 0x8ec2c087928957 0x35be06684529adb 0x35c60aa824306ad)))) (q (q (q (w 0x35aa6b9c18918c1 0xba431b4d6b860e 0x358c1aa4d758cf6 0x35e615c860c9aef) (w 0xd426bdc37b1681 0x60c6304d7d862e 0x30a461f83210322 0x28d43a38aa504e2)) (q (w 0x3606648898e9aff 0x2bc26c1c4c710d9 0x21ac49e895508b2 0x24c61b486b92a2) (w 0x1db42058b490066 0x24dc35684f50db2 0x2cf455283210c8a 0x1b9c3c887410f4e))) (q (q (w 0x17ec138872f13aa 0x8f411f822d02a6 0x13c41e984f48db3 0x1e443a08aa50c8a) (w 0x54c138872f13aa 0x21f426389b687a7 0xf4c36c4c37931a 0x24041cd896a87a7)) (q (w 0xe6c47a46d9935a 0x2c5c1ab4d8592be 0x362632283549b0f 0x1e443a08d8b89e2) (w 0x26226c6c72f13aa 0x11643e64d859b0a 0x54c1e98d869b1f 0x135437680f687a7)))))) (q (q (q (q (q (w 0x1e9c27884830d3e 0x804371879105be 0x1cf43a0874510d6 0xc5c6be808f0126) (w 0x1bb60a985f310ce 0x102c10b83bb03c5 0x318401981b3036e 0x1b6c061815101b2)) (q (w 0x190426a876d0e2e 0x1a54001869f0c8a 0x1e9c59e84f709e2 0x1d144e686e30f22) (w 0x17ec39f87410e86 0x5460c181910316 0x1acc3d383b301b1 0x19140db84f10f2a))) (q (q (w 0x54455283570642 0x17cc047809310d6 0x60c37681530bf6 0x36320a8c3d30322) (w 0x6ce5e48273036e 0x12441e9815302a2 0x18a43228a0a82a3 0x360c6c241e394ae)) (q (w 0x1e4427b84010db2 0x17e431f83570e8a 0x12442e781e30bf6 0x78c0a8823f02a6) (w 0x6ca0a8c1530922 0x6ce1e981530132 0x36c27881b71b11 0xcec3a386b30f1e)))) (q (q (q (w 0x5440508acd0efa 0xf4c0a984910366 0x1d1c3c78d8a82a3 0x54c566877d0676) (w 0x85e4ab8c8c8367 0xf4c10b81b71495 0xece0a98bc8842f 0x22bc3fb8d7f0fc9)) (q (w 0x15b42ce8627116a 0x352a1ddc18b0a46 0x262a376c08f1922 0x33c37683bb1922) (w 0x8fc0db83b3011e 0xf4c0c98151042e 0x26c450989a28777 0x1b5c6c047959186))) (q (q (w 0x1e5437683bb0a46 0x8fc0db83b3011e 0x62c0c985f3019e 0xece10b815107a6) (w 0x1b5c462859d1365 0x1b6404786468777 0x1b662e7863f1b02 0xeec36c85a51161)) (q (w 0x1b660c581930a46 0x2a1c435c269147d 0x1bb420e886712af 0x1b6447c89a5130e) (w 0x54c2fd85f9019e 0x85c0a883d30326 0x19143208d768db3 0x25a461a855b0802))))) (q (q (q (q (w 0x26344d187951526 0x62c0c981530be6 0x85e1d9821707a6 0x273413985230dd9) (w 0x2c9c1ab856d0e7e 0x5441d982170db2 0x54c06783d30326 0x85e3ef811882a3)) (q (w 0x64c37643b393aa 0x345a1e9c27104e6 0x335a36cc88f06e6 0x2b32376c41b090e) (w 0x45a346c0a10d1a 0x71a3cac099152a 0x1e545f8486798be 0x317e0d8826d0f06))) (q (q (w 0x268468bc8b71315 0x17cc4a94d7f847e 0x5445a989429b03 0x1cc6398877c9b0b) (w 0x22dc6c4c5271325 0x1164231898512c2 0x36146c04d8b88be 0x125c0274d85800a)) (q (w 0x364648a8a9c9b1b 0x125c20d841d1309 0xf04027846308fa 0x25044b988f712c2) (w 0x32a42c28d911036 0x1d043ef86270c52 0x64c382827113aa 0x36140a885fb0c7e)))) (q (q (q (w 0x11f66988992809f 0x28b401282950bb1 0x183422f8aa30732 0xb44306429588be) (w 0x66460a8d8c9a63 0x27543a087df0c52 0x27d26c6cd851612 0x9b422f8d31052a)) (q (w 0x11f41a481b1019e 0x21e2027c151009e 0x1c143ca899f18fe 0x117c20e83b51352) (w 0x36341da89a898ff 0x26544b28c7f1312 0x13c4bc89491046 0x13e6c281510bf2))) (q (q (w 0x26246c689151351 0x25e44a48823132a 0x189a63fc1510bf2 0x1d6c1d34d91956a) (w 0x15b41bb86270fbe 0x262c2ad85230a4e 0x1a0c4f58393010e 0xcc6c2863f0c0e)) (q (w 0x268263fcc7f009e 0x25144c38d8d122a 0x117c63f8975103e 0x13c45b881898ff) (w 0x21c4c94c7f98fe 0x54463f8985116e 0x3612043c04f1b0a 0x284c45d4217842e)))))))) (q (q (q (q (q (q (q (w 0x1a4410b89d51446 0x21c0a884590c0e 0xd2431f8d850c46 0x27542488bee842f) (w 0x15541388c9918ff 0x116410b89930326 0x13c6c28151083a 0x107464c4151810e)) (q (w 0x311403942178326 0x26844ba881f047e 0xf4c39686af042e 0x30fc61486290922) (w 0x17e406787410fbe 0x21c0198d850bf6 0x13e027839d1a6a 0xf4c13884bb18bd))) (q (q (w 0x11ac067804f13aa 0x264436404f810e 0x1f9410bca3504e6 0xf4e24884bb0c52) (w 0xecc139808f1921 0x181c341804f07a6 0x21c6c2815108d6 0x21e0a38bd0809f)) (q (w 0x254a0a8c371181d 0x2d02027c5f3009e 0x2a7c06143d397d2 0x260a07bc08b01ee) (w 0x146a54fc57d0a9e 0x19ec5aa4bd18a9e 0x268468b896697d3 0x23d42e68d1c987f)))) (q (q (q (w 0x2fa45bb88fd11de 0x2592622c75f0cf6 0x23da62fc99f116e 0x32c443289151a42) (w 0xbfc18088fd11de 0x6c45f48c4516ee 0x23dc24f8d1a988b 0x22dc47c8a13122a)) (q (w 0x23d4050868511de 0x240447e868516aa 0x1cbc3bd8bb69a2f 0x22dc13a896b12c2) (w 0x35a68dc1930142 0x1cb437386af077e 0xa8a1dfc2750e5e 0x2d846c04c1b9836))) (q (q (w 0x26cc22f8d469a3b 0xad468e898b0c1a 0x17ec6c08c451a2e 0x181c2458ccc988b) (w 0x28449687cd1262 0x24c44918adc8917 0x247c45b89290a06 0x122c22f8463124e)) (q (w 0x13c6228925125a 0x33c43ac448b9b02 0xcc1c98b371247 0x173c1cd891f13d6) (w 0xa541f24c45924a 0x18ea622cc45124e 0x15b456683090922 0x146c4988869115a))))) (q (q (q (q (w 0x249c5db8b87153e 0x1dec4f2860d145a 0x1cb42318399052a 0x153c13a891f0e5e) (w 0x31144948193116e 0x24ac47489250142 0x13c2fd85f90c7e 0x1832516c48b1b02)) (q (w 0x2fa42318901056a 0x333668d89a4988b 0x64c28d83010261 0x3a098c96310de) (w 0x22dc5a488f9027a 0x34d4666867b0262 0x311405081b1019e 0x2edc5c38acd0922))) (q (q (w 0x1cb4373877b13ca 0x173c6c085fb0e5e 0x122c27480a1145a 0x190411784ea801f) (w 0x13bc0ac801f0c8a 0x1e3c0468b49166e 0x1f9c35986ff0e02 0x1dcc3be87790676)) (q (w 0x2842fc8acd0d1a 0x9ca098c4010066 0x264a007c0a1001e 0x36042fd88f909be) (w 0x137c4b044eb945a 0x17ec27588b711de 0x240226fca2d1b02 0x9d2275c99b052a)))) (q (q (q (w 0x64c2a7857b13d2 0x23e414a89928c83 0x137c5f484eb0c82 0x122c6c085fb001e) (w 0x11f2007c0a1145a 0xe9a23ec5130a12 0x275439087df1b22 0x156c66a82730e5e)) (q (w 0x23dc4b087ad0066 0x27ac1c980a1009e 0x11f431f848b0b9e 0x17ec6c08a2d001e) (w 0x11f66c08a2d1902 0xcc59b8c5b0ec1 0x28402785fb15de 0x25aa26fc48b1b02))) (q (q (w 0x137c33d86df0a06 0x173c31f89eb0726 0x11f4491848b145a 0x27aa23ec00f1b02) (w 0x18fc007847d0732 0x3e40c848b0b9e 0x26b4231867b12ed 0x28445b864112ca)) (q (w 0xefc0c588be88fb 0x18e431e85ed0b4a 0x12444d683010cf6 0x1f5c098850310f2) (w 0x12144b280330ab6 0x28423e899f064e 0x3c47d8989056a 0x17e46c0848b145a)))))) (q (q (q (q (q (w 0x19ec303400f8bf6 0x312c15a890108b2 0x11f65008c628263 0x1b7c3b08759146a) (w 0xe4c1cc88fd11de 0x181c47b8c7b0d0a 0x23ec20e84591906 0x17ec0078131019e)) (q (w 0x9429b41318bf2 0x3c6268130890b 0x293c14c8536801f 0x13c007891c8263) (w 0x26fa007c5f312a6 0xe4c527404f88ae 0x122e0b780b28533 0x3242098c3990261))) (q (q (w 0x137e22c841d157a 0x36c0908071048d 0xe6461d407181ae 0x4861798d6881af) (w 0x223a123c2b91895 0x3c54744eb8bf6 0x14262fd888f1af2 0x279417a8bc70a31)) (q (w 0xdec529877910be 0x185c44d8d371af6 0x324a31ec8910802 0x36c27b81590486) (w 0x30645ae81b30012 0x1d1c050800f02a6 0xcec3c7877d0d66 0x1ca458441b3959a)))) (q (q (q (w 0x2ed2394c23b0d1b 0x18f442f861705ea 0x124425088891106 0x54c0d98b810e52) (w 0x222a0d9c00f1126 0x116444b81b316ee 0x6ce007850908c6 0x32dc44d87311af5)) (q (w 0x54c5c088890c2e 0x227c33b8b611116 0x225c44880a10366 0x3c44c845908c6) (w 0x118c02041b38a12 0x1ca63bd8d7a8c7b 0x18f615c81ab0c79 0x6ce06785090366))) (q (q (w 0x1164398c503112d 0x142400788991146 0x33c284863d0366 0x17620d9c50908be) (w 0x2a1c134861719f2 0x2d9c49581531702 0x2624007889d0572 0x142422f899508b2)) (q (w 0xcf44d685f90366 0x117c4c489950142 0x14242fc81b308b2 0x10da007c5fb111e) (w 0x7a461e41b395ae 0x3c4a9450981aa 0xbd469e400f8be6 0x1d661bb8bd48c7b))))) (q (q (q (q (w 0x256a3b0c0a116b9 0x3c4ad47738cc6 0x1f5e1e785d88f5b 0x28432044898912) (w 0x221c47e88f911ea 0x248e30e895a8fcf 0x25de43285fd10f1 0x27a647485fd1255)) (q (w 0x3182516c49f1acd 0x572527c11f17ce 0x1d7c0f3415d8ebe 0x28763af8a1c83cf) (w 0x2b92127c75f049d 0x1d7c1ef4a538ebe 0x2e63af80b887bf 0x77a55ec75f1745))) (q (q (w 0x1d7c12641df8ebe 0x17363af85cc849b 0x5b2032c75f00c9 0x1d7c282416d8ebe) (w 0x1d7e20e804e8a0b 0xbc06c4acd8976 0x32341a882910e46 0x275437387410fbe)) (q (w 0xd4256bc1530e5e 0x341c1a647078e0e 0xa4406080bf150e 0x4ec1ba4ae585ea) (w 0x2d2404784390bde 0x15b42488a8312ce 0xc3c66f86270c52 0x1f7c1ab8351047e)))) (q (q (q (w 0x1cbc4ea86e70e82 0x4ac0614a8382a6 0xcc36d8b69186a 0x26cc4b5869f047e) (w 0x1a7e0a9882f12aa 0x15c439f8a0118d1 0x1b6e11f8b27191a 0x17fa577c9d7164d)) (q (w 0x295a2ffc6010a5a 0x112c2488b6189a2 0x17fc0e8841d1922 0x8fc4a688270006) (w 0x60c549869f15de 0x9c4047809d0126 0x198c0078a8304e6 0xa2c3d6866b0c0a))) (q (q (w 0x64c6c3400382a6 0x17fe4d989a5047e 0x1dbc096840b09e9 0x321465486f11856) (w 0x128c24a897b129a 0xd44314822d047e 0x1d043ef8c2906ae 0x3c39789d50f22)) (q (w 0x198c33581530bfe 0x1a6c36d44f58f5a 0x2fc44ba881f128a 0x27404981930306) (w 0x1a7e136827304e2 0x25346428ca914dd 0x8fc25184950252 0x1e9c59e80d9045a))))))) (q (q (q (q (q (q (w 0x30a41ab83510c52 0x1e443a087df0066 0x1cbc4ea84f50dce 0x54c00185ff0d3e) (w 0xb443358663001e 0x1eb433780cf04da 0x31646148a4e8007 0x1f643f282010e8e)) (q (w 0x2584019855b0232 0x9c404e81831526 0x1c144c983b304e6 0x25cc4cd89971a72) (w 0x3c001881b1282 0xa2c336866b0cc6 0x19bc067826d05a2 0xeaa001ca8f0f5a))) (q (q (w 0xcc200855b11da 0x1f7c549875b123e 0x24c438289290232 0xc4458cdb1266) (w 0x1eb43378663001e 0x263c11f868c8007 0x359413943b39366 0x15c439f89cd1402)) (q (w 0x24f45938c8d1b0e 0x140c11f896f102e 0x9b40a983b31a92 0x187424e43b3819e) (w 0x29bc5f38a8704d2 0x30541878123092e 0x1cc1ab86290332 0x27543a087df1852)))) (q (q (q (w 0x266c4cb8d391612 0x206c4a08973130a 0x1cc445144f58766 0x13d627a88990bff) (w 0x24cc49885031249 0xecc2ff468d801e 0xc27a868c8767 0x198c067826d05a2)) (q (w 0x1eb4336866b0cde 0x13d667487ac8007 0x30f427b847f082d 0x8c42ffc6a70f16) (w 0x1d045428d7106ae 0x100439789d50f22 0x1a9c3c584168d3f 0x30f427b812d08fe))) (q (q (w 0x27d420087a7167a 0x1d1c359879106a2 0x8c43f287e31526 0x3c57781190486) (w 0x259a23fc4f502a6 0x61c12246db9526 0x82402c8c610e4a 0x12441a88a850806)) (q (w 0x1f8c64887470f22 0x464047809d0fca 0x2b5c139827115de 0x253441388fd0db6) (w 0x1eb4335847f12f6 0x54c00182b90362 0x2a143d1424589ea 0x23e44ba881f128a))))) (q (q (q (q (w 0x18a42bd857f092a 0x1d043ef8c8d0c4e 0x1b6e20e8c6288ff 0x1bc6646873f1402) (w 0x1c961cc8bdd0a21 0x1c944a44731933e 0x1cc639881890d32 0x1cc44b189351ae5)) (q (w 0x27413880cf0d8a 0x203a398c2730126 0x33c39888230e4a 0x10043d385fe8e4b) (w 0x54c0078a850e4a 0x17fe11882430bfa 0xfbc27984911921 0x1e443a385ff07d6))) (q (q (w 0x1bc436d87e50fc6 0x2754139808f111e 0x1eb4302847f0dc6 0x13d40a980030572) (w 0x35c4b343eb848a 0x25344bd80cf15ae 0x10742fe89a9104e 0x1c1c64640d791fa)) (q (w 0x1a6c3a387910922 0x6243f287e31922 0x318c047809d0126 0x107406b827304e2) (w 0xfac4a68827190a 0x3c0a984f5048a 0x6c43d6866b0c0a 0x1eb206bc0030572)))) (q (q (q (w 0x19bc48e80d719ca 0x2ec28840d78f5a 0x1a7c373896b0ec2 0x54c58489ad0e5e) (w 0x26cc4cd898f0bfa 0x3c480882f12fe 0x91628188188313 0x181400182b90312)) (q (w 0x19b4331866f0d1a 0xfae06b87ad0cd6 0x189c2bd89d71325 0x11fe58489d50fbe) (w 0x6246a483eb130a 0xc15c80d70d1a 0x19bc302866b0cda 0x1eb4067826d0cc6))) (q (q (w 0x35e218852a8007 0x220a0c4c0031719 0x298a1f5c7770b36 0x181a218c6110612) (w 0x17f44d444f38006 0x29641a845ff91fa 0x2645a4468d82a6 0xd3a34fc96510f2)) (q (w 0x1c043a085db0886 0x11f236dc72d13aa 0x31fc26f447d939a 0x269226fc19304e2) (w 0x64c1f587830862 0x30f4095801e8de3 0x1c843c880d90dbe 0x1cbc120822f0dce)))))) (q (q (q (q (q (w 0x264378827110ce 0x1d92095c0331792 0x12e40d9422f85fe 0x266c11788ba8de3) (w 0xad42fe88ee845f 0x23e2383c91f12ca 0x221a392c99f0bfa 0x124456847318bfa)) (q (w 0x18443968bd713ca 0x25ac0508b090326 0x18e23b2c95f12c6 0x51c24888770612) (w 0x261c3088bc917ae 0x64c1f589a51a96 0x35fc4334777819e 0x1d963b280330eee))) (q (q (w 0x18443bbc3091531 0x23b64c788b910e6 0x24ce2e784e90765 0x8443a584ad0389) (w 0x2efc6098aa1162a 0x264a256c0a11682 0x8242e5497f9a36 0xd446b883570252)) (q (w 0x54c5258b5d0012 0x1d0439786e70142 0x26222e5cb0913aa 0x2402527c8f50bfa) (w 0x179a52cc9ad0bfa 0x2f7c2e18227075a 0x2a0e0c4881894c7 0x2c24397877b1811)))) (q (q (q (w 0x219a568ca831543 0x323256bc18b0466 0x1f545674aef8476 0x264c4cd81930a9e) (w 0x11d469a87648fab 0x173c11f8c8d0faa 0x13cc0c480030f5a 0x6f41db476595a2)) (q (w 0xbd428d88c1150e 0x2b3c31c856d0612 0x25ec5f8887b0c22 0x123eac9a11366) (w 0x89c1a6830f02d6 0x29ca58ac5c30bce 0x2c541d68ccd088a 0x243ea8bdf0b86))) (q (q (w 0x54c5258b870c92 0x1c745eb849104da 0x27543a0872d13ca 0x2d0c3bd83d5177e) (w 0x284584872f0dce 0x2b4400187ad1b16 0x1cbc3bd8b4106ee 0x27944ea87410eca)) (q (w 0x2f5c2488b090e5a 0x117c54180a109e6 0x34d4256400989e6 0xd3c0cc84750282) (w 0x8fc4ba899306ae 0x1cb435785cf0c82 0xf544ea87df0e82 0x1cbc3738b430ef6))))) (q (q (q (q (w 0x2f5c24b849f1612 0x11d461f44ad8142 0x1d96067826d1a92 0xa5e32f82970a65) (w 0x1d945ef845f1981 0x33c004849f095a 0x2f5c56881890f5a 0x2654184f30142)) (q (w 0x153c1db8a631259 0xbd428d88ad150e 0x2b3c31c856d0612 0x23443489310c22) (w 0x249c2648bb70c92 0x64c1c1891f08ea 0x244908929116e 0x27945df8b4107aa))) (q (q (w 0x1244373877b0e3a 0x2c245eb872f0e5a 0xc3d68a830142 0x2656882b509e6) (w 0xc3c2f382270699 0x2f7c2e1816b075a 0x140c2e588a3113e 0x224423a889902a6)) (q (w 0x27543bd87411af6 0x225c44d8b090e5e 0x1eb4004888b1126 0xad427981890006) (w 0xc2445c400995a2 0xcc0438ad710e6 0x18442b6895f0c6e 0x263c29f8b0b16aa)))) (q (q (q (w 0xc3d689871312 0x15b456740878312 0x33344b18b0b075b 0x1eb4662846312ca) (w 0x2845eb84910006 0x21c584872f0dce 0x264c45b8960876f 0x21c1db8463095b)) (q (w 0x2456884f308be 0x118c3df897e810f 0x21c3118a830a06 0x21e56884f30006) (w 0x24a45aa88b70e0d 0x6240018087124a 0x260048ad1056a 0x2d5439787291121))) (q (q (w 0x2444b889b1612 0x260c4800315a2 0x21e4ca85fd11ed 0x684149819d16d5) (w 0xcc2aa8c1f0386 0x1b9c357898512be 0x1cbc39687bf16aa 0x24f44c381931422)) (q (w 0xc47a896f102e 0x67656880090312 0x2194437832506b1 0x18e417f830107d6) (w 0x2e1c5aa8ccd0c22 0xc3d6800f09d2 0x33c136800905a2 0x1dec5eb849115a2))))))))) (q (q (q (q (q (q (q (q (w 0x2c2439786e7151a 0x12b2149c19d0142 0x13cc00184630f7e 0x1c92192c19d15a2) (w 0x14b42fe8b551a82 0x1dec1928bb70526 0x6740508b090e5e 0x676004800315a2)) (q (w 0x127c4518a6d15d5 0x2845eb88990922 0xb440ce88970f7e 0x1eb4067826d0012) (w 0x1a82004c1890006 0xa4409481898dfa 0x35c459e83510462 0x331a0cec153191a))) (q (q (w 0xd34543822b0472 0x30414880bf05ea 0x23bc4ae886f1166 0x22f45728876817f) (w 0x35ec017897511f2 0x2b3c31c8a91017e 0x1dec39382010c22 0x2c244ea87410e5e)) (q (w 0x26946bd896a805f 0x292c293819d005e 0x1e44300876102a6 0xddc32486e7151a) (w 0x2f5c2488b551682 0x1cbc3bd8b870142 0x2a0c58489d50e82 0x3c00482b90f5a)))) (q (q (q (w 0x23ca017c52d0006 0xddc017891f1af6 0x1cbc3bd8b551682 0x241658a831612) (w 0x138c4f1402f8006 0x1c942c985a3195a 0x54c05d80bf1af6 0x1c9c100826d0ec2)) (q (w 0x1b9c54689d50e82 0xbd430880a10c92 0x1dec5c389770612 0x18e44f48b090e5e) (w 0x308452c8611159e 0x12445aa8607005e 0xb2c54180a117ae 0xc00482b90f5a))) (q (q (w 0x25846bd8d888013 0xbe5a083770f7e 0x2a0c584872f0ef6 0x26001800916aa) (w 0xba05fc5fd12c9 0x1dec0048bb716aa 0x2a0c0508b090e5e 0x19b44cd40038006)) (q (w 0x2df44dd40098cc6 0xc62540098012 0x3066388626805f 0x269a0cec45f0c19) (w 0x189c2b6857b07a6 0x1a0c3bd87df136a 0x2c244ce872f13aa 0x3c01789910a06))))) (q (q (q (q (w 0x23c06a429389ea 0xbd623e80bb0dc2 0xc96017824509e9 0x3524192847f14f5) (w 0x1804007826d005e 0xc63780cf09ea 0x264a017c2930cda 0xeb2149c9a70cda)) (q (w 0x50c00f43258922 0x90436f812b0287 0x70c103872f0e42 0x1cb401988670d5e) (w 0x21ea095c19304e2 0x2b3c263812b180a 0x1b9c4f2851b0ada 0x64c138872f0e5a))) (q (q (w 0x94152412b8c46 0x22dc4c742418046 0xbc304434d934a 0xd344b540038006) (w 0x17143b4402f9146 0xf7c32d865909ca 0x8c013844e869b 0xeb6398889c86b3)) (q (w 0xede0c98553139d 0x1f2208ac1151369 0x254a1e9cb0508fa 0x154c5a343eb8006) (w 0x2ca256c19308ff 0x13c21d84c9898e 0x13ce22b841d0716 0x2ab443b8783138d)))) (q (q (q (w 0x2643e48af10876 0x107459f8603011e 0x170c14e853489eb 0x154c12488f902d6) (w 0x14d60a984f48a07 0x1b0452882330095 0x42c28d875107ba 0xac35889e5070a)) (q (w 0x34c397872d005a 0x241443a809904ea 0x64c64c8491098e 0x140c48e85351326) (w 0xe6456580bb09e6 0xe7421180cf04da 0x17dc3d68457083a 0x1cbc139404b87d6))) (q (q (w 0x10ec248808f10e2 0x115c20e838b009e 0x26443c404f82a6 0x154c64c83b7098e) (w 0x2654027899f1a8a 0xfac2fa804b1256 0x2a3c136841d08ae 0x100432e8c8c8097)) (q (w 0x13e019823f0ab6 0x26c4069c6650a19 0x30dc21e8377009e 0x10745e48d61011e) (w 0x54c30886230846 0x13e00189690066 0xe160a9823f1b0d 0x19942188ad71185)))))) (q (q (q (q (q (w 0x9bc43e83851362 0x13c4d18b030aaa 0x24bc4cc89690066 0x259a027c00304da) (w 0x2a721c2c55d0ab2 0x13c02f83851806 0x1d621eec943123a 0xedc28e886f011e)) (q (w 0x259c4b187950326 0x92430187c9155a 0x21ec3ac851c89e7 0x26419489a117e2) (w 0x2ab42798cc5011e 0x180c3e987c90d66 0xca60a9826d0492 0x2c12279c4ad12c5))) (q (q (w 0x5ac18784f313e6 0x13c48e81530652 0xca63d6804b07ba 0x10e69c8043132d) (w 0x19942188ad71175 0xcc13788750086 0x249c4b087b90326 0x13c1ee83291326)) (q (w 0x2ed2021c04b0f5a 0x21f461b88c30612 0xcc2a48d6115ae 0x24bc4cc89691356) (w 0x1a7a027c6230006 0x1f4c28686b3098e 0x54c4d48b050cca 0x259449589951806)))) (q (q (q (w 0x108c02785f509f6 0x10c02587ad0c22 0xca63b18b04809f 0xfac2fa89651a8a) (w 0x12c1368043009e 0x23c5f14043951e 0x17c2025c43b0922 0x7c1d3404f84d2)) (q (w 0xd4406c83770252 0x1d1c3598721087a 0x8b43e987d1011e 0x2e0c582821d047a) (w 0x27d42fa855d0066 0x180a1eec41d02a6 0x32340dcc2710372 0x1f7c3a38a35147a))) (q (q (w 0x14218c6290fca 0xf7654983dd0922 0xe2c22b839900fd 0x13e30e804e8a07) (w 0x247c130c2611609 0xf74498892b0a06 0x1e921eec5f5019e 0x30a45f382710306)) (q (w 0x8043a38a35023e 0x1f1c3e9809d0126 0x24342ae8b05043a 0x1074549804f12c2) (w 0x1eb41ee892711ee 0x13e1f585f70086 0x115c56582f50871 0x142188491083a))))) (q (q (q (q (w 0x6f464642f582a6 0x54c10e8a951792 0x351423f899e87bb 0xbd4281c26d0863) (w 0x64c19442f58bea 0x3182194c9a512d6 0x64c0c18129128a 0x9c43d380d9167a)) (q (w 0x28d4359879106a2 0x1f4411e822d0e8e 0xcc5828b830fa6 0xbd41ee809d09e6) (w 0x64c5a342f582a6 0xbd44c987b907bb 0x247402783eb0086 0xc3c0b54043951e))) (q (q (w 0xbd650d898a809f 0x2845258bcb0439 0x358447644f382a6 0x257c3328033172e) (w 0x13cc4c4898b05ea 0x188c0a985f50ade 0x14d605083b68a3b 0x13cc4c38d3f07b9)) (q (w 0x10c3d680030a3a 0x178c1d4451d87d6 0x22e411387210b3a 0x2c145cb8b830fa2) (w 0xe4c4af855d0066 0x26245ef85c305ea 0x1eb41d9893309e6 0x54c1f585f50086)))) (q (q (q (w 0x14d44c742f58a3a 0x147417a8245134a 0x91654783eb0086 0xbd633f85cd1259) (w 0x265a122c2451239 0x15741d4c55903e2 0x261444c80a1043a 0x10c1f585f5048a)) (q (w 0x2cc21d40438f5a 0x97a1d9cacd048b 0x97e0e2801d0422 0x9c409180d10306) (w 0x1cc564821d1852 0x28d438987010b1e 0x180c3e987cf0e8e 0x17dc2fa823f0ab2))) (q (q (w 0x19c44d940d187d6 0x43c28544f38cce 0x115425c8a5f0c72 0x262a087c61109ba) (w 0x195c08789890b86 0x326a087c4dd0c22 0x9b4087446988d2 0x13cc00285f5019e)) (q (w 0x3441f580430f5a 0x262c23489a8821f 0x28f40dc835688d3 0x1f943ef8747146a) (w 0x143c248813d0c52 0x104426e845d0a0e 0x6e62fa84690ce2 0x259c20e845507a5))))))) (q (q (q (q (q (q (w 0xa7447743d39316 0x1f2432f8533160a 0x11340e8847d0b86 0x17dc20e84551466) (w 0x11a640c84dd0ce2 0xf4a28ec7c91609 0x34408781b908d2 0x3461f580430f5a)) (q (w 0x23f4608829d146d 0x2bdc65b839d1352 0x43e22e84dd0c22 0x6e64d68a1b1365) (w 0xec2087c4f3021e 0x1da41df84130052 0x2dc4011829b06ee 0x2fc41cc8a370686))) (q (q (w 0x26a447e82491342 0x2acc05085f70bea 0x9b416b83eb01a2 0x1eb426e80cf0006) (w 0x141a1d8c04308ba 0x8941d88411149a 0x2843088af70cae 0x11743d684dd01a2)) (q (w 0x17d408781b90086 0x2acc27980a10bee 0x1eb402183eb01a2 0x124436b8634821f) (w 0x18440198bd715ae 0x2841c289b312ce 0x2b4a0dcc51309e6 0x6e400283b1949a)))) (q (q (q (w 0x6e627980a1001e 0x184432b85c318bd 0x13740dc802f187e 0x17d43d684f3021e) (w 0xfac0688ab30846 0x14845e2402f8086 0x7745e4410f89d2 0x43e0878c0c8373)) (q (w 0x132c47785c303bd 0x4f4087838509f6 0x189c1bb856d0372 0x15743bd87df1682) (w 0x874248872f13aa 0x2f8c1db8a951612 0x3440508ab3005e 0x17dc02187ad001e))) (q (q (w 0x3e547891d07d6 0x6ba017c5c3192d 0x19cc2e185331582 0x50c5a440438d9a) (w 0xf5c312408d811a 0x27421e83890922 0x1d4c3a6808d011e 0x1b7c1d5839706ee)) (q (w 0x15742fa84010b6a 0x28043e986b30066 0x2c143e887210f92 0x276334893e811b) (w 0x85c3e940d1800a 0x2b3a087c5590c06 0x35820a1c4c30b46 0x259c43d81b98066))))) (q (q (q (q (w 0x21e20eec00f0086 0x43c0ee89650372 0xfac4a18a930bea 0x3463d6800f01a2) (w 0x21b2087c099076d 0x3c04e84f50292 0x286c56582490176 0x17d41e6841d08ae)) (q (w 0x21bc09588768373 0x258a095c00f0cd2 0x4ac04c83b7169a 0x156430187d30d66) (w 0x5aa095c5f50b9e 0x77643d8865066a 0x9b44b38bf11461 0xcc5ce41df8132))) (q (q (w 0x170c56088f911de 0x77404c814903be 0x21e20eec00f0cd2 0x7744b28d451a42) (w 0x17d413681b90256 0x4ae007809d0bee 0x2a7c28d856d045d 0x9d44cb872d13ca)) (q (w 0xcd404c819302d6 0x23dc43a89930f72 0x3c04e812b132a 0x2761f585f70bea) (w 0x4ae33985c31581 0x1eb4068809d0009 0x23604689f4813b 0x2745498513083a)))) (q (q (q (w 0x10c54e40d187d6 0xf3c1b84043801e 0x10c1e641b9871a 0x1eb41f585f501a2) (w 0x317439d40439286 0x156430187c9155a 0x27604e804307d6 0x924068cbf1168d)) (q (w 0x3420eec26d1436 0x3c136812b1a6a 0x17dc04e81dd111e 0x10c41f580430f5a) (w 0x10c1f585f504da 0x31745568bfa8087 0x1f245568c5c813b 0x1564650860310ee))) (q (q (w 0x344382899281a3 0x2654650887881a3 0x2a8c012837483bf 0x10e0218818842f) (w 0x9cc314808f1601 0x28043e98a350bd6 0x6e4293422f8f92 0x186413ac61b0493)) (q (w 0x8be11786028713 0xe263d683890085 0x10c1c6c6110009 0x115c23e43bf8f5a) (w 0x7742ac86030f92 0x156404e808c87a7 0x15742a98962811b 0x95c1fd85e4813b)))))) (q (q (q (q (q (w 0xddc45e856d0756 0x19cc2e180330c4e 0x26844b1822f1446 0x1f2450087d3146a) (w 0x27430187d10e42 0xf4c04e83dd011a 0x2c42046c5eb001e 0x19401980d9035a)) (q (w 0x286c3c48961027a 0x1a3c4cb88bb0ce6 0x1cb437389e518ba 0x64c09d82710e5e) (w 0x23dc4c987b9066a 0x17dc00783bf011a 0x1eb402185ed07d6 0x17d41c485030712))) (q (q (w 0x77c4d6406587d6 0x2694087887e811b 0x10c30880650712 0x1c2087c3eb0f5a) (w 0x1a3c43381c3040e 0x1b9c35789e50066 0x286c397872d12c2 0x1ee44cb82730326)) (q (w 0x2644b9881b1326 0x43c068886d1942 0xd24032808d0712 0x18441f585f5001e) (w 0x10e40c87ad0086 0x10c05083b70e75 0x2a84021406587d6 0x1c61dd85228087)))) (q (q (q (w 0x2f5a021c04300c9 0xcd444740658952 0x19d42fb8af7011b 0x10c1f587ad071a) (w 0xe6432540d1801e 0xcd419c80cc821f 0x1374226867515ee 0x2aac22941c388aa)) (q (w 0x19d457b41df8066 0x23d420e81c2840f 0x33c10381c3866a 0x81c3d6422f8bee) (w 0x2103c00f0086 0xe264008257943a 0x81c19a832f066e 0x1eb4067822f0846))) (q (q (w 0xfac2fb800f0086 0x1340e18af6840f 0x3441a480cf040e 0x3c02187ad0cea) (w 0x303a0e1c3eb0bee 0x2064103c4550372 0x197c2e48256845f 0xcbe103867509ba)) (q (w 0x7444b286e703bd 0x5bc1398c0d0e5e 0x77e26e867510f2 0x17241c4813b065d) (w 0x8bc050806503be 0x17d406880cf040e 0x17ac2f683eb0bee 0x70c30d86190c3a))))) (q (q (q (q (w 0x1eb433a84dd0cbe 0x912103c00f0086 0x206425d84550372 0x33c1368207009a) (w 0x344021800f0692 0x186c30c85eb07d6 0x17dc04687ad0386 0x23600787ad07d6)) (q (w 0x1154399848b0f5d 0x19d4067826d15ee 0x172409d82568387 0x3032103c99f11f2) (w 0x1f9c61f813b143a 0x197c2fb85c90b86 0x70c57b85ed09ba 0x19d4068808d07d6))) (q (q (w 0x8be021800f0f5a 0x8bc4c4806503bd 0x187410385eb0c82 0x137432f8af70bda) (w 0x17d42fb81c30cea 0x34404687ad07d6 0x196067800f0086 0x2844c48705045d)) (q (w 0x17b430e820700ca 0x70c26e8af70cbe 0x33c1f585f50bee 0x1eb433a808d01a2) (w 0x2632032c00f0086 0x303422a8969116e 0x268c4168a1d0e66 0x1f9a001c6750006)))) (q (q (q (w 0x294c28589fd08aa 0x17dc40084dd143a 0x19419a83370006 0x1eb433a808d01a2) (w 0x28ca001c00f0086 0x262a032c45506e6 0x261c4c485c30e0a 0x19d426e865f00ca)) (q (w 0xd241f5804d0bea 0x23d426e80648143 0x17dc02680a1066a 0x2343d6800307d6) (w 0x3c1a4804301a2 0x31445b94003951e 0x10e2af82e0801f 0x223a046cd830009))) (q (q (w 0x9a415340a19972 0x28400140d1867e 0x17c2001c3eb0bee 0x17d41e640a18c32) (w 0x3de09280f68387 0x102092c12d13a1 0x77e0d582b117d6 0x43a103c38b0765)) (q (w 0xc1e6410f88ba 0x3442001c3eb0bea 0x9cc1388937012e 0x1d0c39680731ae2) (w 0xe6c48c8848845f 0x210c42b823f10a2 0x189c089883a848b 0x148c001856d0b3a)))))))) (q (q (q (q (q (q (w 0x127c5f085c70227 0xaec5614257909e 0x17e442a432f8006 0x7440b6438990ba) (w 0xe2423380c9064e 0x213c122822e82db 0x214442e884310ae 0x20e442588450fd6)) (q (w 0x312c233822f8006 0xcbc001816d0c1a 0xc561416d8cee 0x5960b281e6848b) (w 0x79e5e7864300e5 0xc9c38087411092 0x8fc138872d13aa 0x217442188570b8e))) (q (q (w 0x2d64001883910a2 0x5b60b68677065e 0x95a1c6cb590711 0x20e4428885b1896) (w 0x155458342578006 0xeae0c9839b86f6 0xece4c789a512d6 0x5b43488b5904ad)) (q (w 0x1164117416d865e 0xc1c4816d0c0e 0x1c043a081e6845f 0x171c138872d13aa) (w 0x20e442b823f045e 0x2d54424884310a2 0x79e001816d10ba 0x17c42985c70735)))) (q (q (q (w 0x79c3e68459109e 0xaec41c8b551092 0x5b4304816d0006 0x79e15d81e6845f) (w 0x2f8424f8b8d109d 0x216c0f381130b8e 0xc15d883910a2 0x5b4304822f02da)) (q (w 0x1ca0b6cb530227 0x1f9432181e78e8e 0x148c2b686270f26 0x8fc382855b10a6) (w 0xc15d868310ae 0xa5422f88490c0e 0x2174421838910b6 0x44c00182bb1072))) (q (q (w 0x254c089819d02da 0xc65c83888227 0x8be2338d7882db 0x44e089895302da) (w 0x5b642e85fb107d 0x256a12bc14d1b0d 0x17ec47d429589d6 0xede5ed832f8bf2)) (q (w 0x31aa089c1130529 0x127c31487df0676 0xa564b0895f12d6 0x109a1ddc23f179d) (w 0x1c144b543bf956a 0x228a1e9c89112c6 0x5140bd43b38766 0x8540918d1282f7))))) (q (q (q (q (w 0x1cc6b883570c52 0x1c043a087df0776 0xf5e11f872d13aa 0x9c400880971871) (w 0x156c36d401184e6 0x215a1f5c23f0802 0x213c00883eb19fa 0x1fac428884908b2)) (q (w 0x2ce43038839108a 0xc331861116aa 0x10c669783268827 0x10042ad89d7174d) (w 0x215c11f84311092 0xa5a218c00310a2 0x31bc5ef8607088a 0x216a14bc66b0b86))) (q (q (w 0x10c600188390862 0x10c4222c2bb16b1 0xa2c37d8413052e 0xa5e089863f0a5a) (w 0x171c424839b109d 0xaec22c883910a6 0x198c5aa86090c0e 0x283c0e7439b8006)) (q (w 0x216c42985c704e2 0xc425884510a2 0x1bf414b839b088a 0xa2c089863f0a5a) (w 0xa5c2228842852f 0x134432f42978006 0x104e277830f0b62 0x20ea218c49f17dd)))) (q (q (q (w 0x225451188370eee 0x1844001823f07d6 0x1cbc3bd8bf887d7 0x1734184883b1446) (w 0x20dc2cc80031072 0x2b4c1d88491197a 0x116442783eb10ae 0x20e4428884915c2)) (q (w 0x198c5aa863f0006 0xaec2338b228763 0x12a1cdc39b0762 0x12e20e89bf0716) (w 0xe5410885b90a5d 0x4409187530d8a 0x28d403983571ae2 0x1f643f287a10e8e))) (q (q (w 0x12c427849f0c52 0x1fac422884b073a 0xe562a2823f0006 0xd641d8c3710875) (w 0x1b12234c41d07d7 0x554380848b98aa 0x18a400787e1028a 0x11a4427849f0022)) (q (w 0x15c41eb8273011e 0x21242008ba70afe 0x1fac422884b072a 0xc42a8545047e) (w 0x1c04008848a872b 0x5543f287e1146a 0x10040078629028a 0x118c4278849093e)))))) (q (q (q (q (q (w 0x2114425839508b2 0xe5600188550fd6 0x288c213894f1075 0x1f943ef8a350676) (w 0x1164427849f0c52 0xe5442b866b0c0e 0xc41c885110b6 0x74432743958736)) (q (w 0xaec233860b064e 0x213a1cac39507af 0x9c426f89d50862 0x216c42985c70a7e) (w 0xc41c885110aa 0x122e1b98ca28863 0xe6c1ca84450861 0xe541eb8842872b))) (q (q (w 0x31dc0898003052e 0xc9428c42978226 0x1cb43bd89e5084e 0x30746bc43258e5e) (w 0x340c0d582b90c9a 0x21021cac2b90c12 0x2e942d8817b07f2 0xddc268830d0baa)) (q (w 0x150c007842709de 0x212c19388490802 0x1f6410087eb108a 0x1f8438087df0676) (w 0x127c31487e30f22 0x5ee15c8c4b109e 0x5ea186c3271091 0x9cc13880a5012e)))) (q (q (q (w 0x127c31487e5146a 0x215415c8c4b109e 0x349442b8003072a 0x18fc001884310b6) (w 0x16fc11786630cd6 0x5ee4a98113052e 0x59630e82f102c9 0x8be0cc8c150ecd)) (q (w 0x1ac09186c30d71 0x1abc0018d8700e6 0x27543a0872d0e02 0x8fc4338b0704e2) (w 0x2142f042978a9e 0x170c2cc834d0bbe 0x9344e242f18c22 0xa84329844c869b))) (q (q (w 0x2caa1cac5ed0bd6 0x100c362439b8c22 0x28d43c88a850022 0x18a43f287e30e8e) (w 0x8841cd885b093e 0x20e40d782030b92 0x210c3f588451096 0x1164427845f10a2)) (q (w 0x215430684631092 0x20fc13682d10bfa 0x16c41dd42038006 0x1c04637853310ae) (w 0x216c24f86290fc2 0x213c4248203128e 0x117c22c846310a2 0xb442fe88550c1a))))) (q (q (q (q (w 0x9b441c8843107e 0x276c4a142038006 0xf5e0bd87e88443 0x1a842dc81a30a5d) (w 0x23c447d8d110a8a 0x252a0d1c7ff11d6 0xc64411894912f2 0x4c0d143f98bfa)) (q (w 0x60c1fc87ff11d6 0x9c40a28097014a 0x35c4039835704e6 0x1f943d08747146a) (w 0x293c24f86290fb2 0x17fc52c823f0096 0x12043358663010e 0x2b82009c39d16aa))) (q (q (w 0x68e10180a588ce 0x17fa201c17b0226 0x2964382843195be 0xeb400987250806) (w 0x80c23383d713d2 0x80a009c11302f6 0x15fc68943d79672 0x189c31481990632)) (q (w 0x5543a087df069e 0x9c46c389d5028a 0x324425a81b88807 0x1b14437801112be) (w 0x9cc18c814d011e 0xd3c6b88a8506ae 0x189c3f28747146a 0x149c459856d0b2a)))) (w 0x2574201818b0a46 0x23bc4b5880f126a 0x403847e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,544757697216952384430357291049),(1,434201),(2,2064508),(4,1157562001888608352),(7,4612194978517769330720),(8,118788325354328977265991686),(9,9187383877796849713205),(10,9445872513898734067869),(11,7),(15,459406197741830160),(16,75264524615074624495222936),(23,1148555360108077281),(26,9740205143287027277828),(27,9740205152083120300036),(29,7416419876731041923217),(31,116561924391109),(32,900821091886612632),(33,1414190213559181338),(37,8449581680389964931125),(38,8154023897059201384501),(39,1148557009375518783),(42,37783101264013717529763865),(44,14942214005766452543494),(46,864796144299327633),(47,16980517093),(50,15101313237),(55,12101532526851584983057),(56,1031392491905777708),(57,1441214007528112169),(59,4612122914324849606681),(61,12987070831177568526368),(63,7969898772232433631384),(67,126458871070816),(70,121510330073116),(78,1026930674324283433),(80,140203504844978),(82,140204713123993),(83,1703885825068828578298268649308164),(92,869299743725060230),(95,126457259556919),(96,19932356716),(97,1252030385236402194),(99,6247608613922237243254448404594712),(101,140204444229816),(102,100066162573463),(104,1148520721598955670),(105,9408979025752724644060),(107,1062975420973654229),(110,55617081717386495095152791),(116,68725651447828),(123,405353655156563991),(124,75564800543959785789448349),(125,619037123143232545580559614108),(126,121506639339669),(127,37782916796561983975792665),(129,139104127590512),(134,16040427691),(135,77380661335269081523601560),(137,139650862612533),(138,9371959368637964222536),(139,11806425149668885504025),(140,25503244413),(142,8117414157133011845148),(143,1441324508446679071),(144,1139540462862295213),(146,2555818842243952729146609094492166),(147,25942680003083386629978382538154258800297690316804),(149,9408965510005368823991),(152,8523368656684803629239),(153,122610177753243),(157,104465887019143),(161,9445881522747860492493),(168,120960776315014),(172,1585320401322631191),(173,107598382910851808959569961),(174,1013405584475791494),(178,5172559199072495879951453772742790),(180,88521223381088),(181,1148557009375518910),(182,139650191786008),(188,1153061708514549982),(189,105565398171701),(191,11806488226453558616105),(194,1393944954803470532306562123364968728857985028),(196,2555880746500025300151542755753990),(198,17114734823),(204,208915598811243),(206,16711950520),(209,77078356174435779467345973),(211,10847144912193109418018),(215,100067236446375),(217,5192923331760982463072209833967816),(220,1053968221517553861),(225,1884281),(231,119697676230349792823853122),(232,15436677319),(238,5172586446145513869616312039677993),(239,1040437629076971672),(241,4686035998008135917600),(243,1950120765420978217),(244,118761349439511),(245,128655344099495),(248,9408924968254215815240),(254,9445818456959444811977),(256,3383611),(257,77078208343772512533020725),(258,229256563826733),(259,567044548040010310820243603608),(261,10920972448372451778596),(265,141304358903904),(267,15503876297),(269,2080889),(270,66527433236500),(272,9445872513899808071776),(276,1121496924677316765),(279,980563363679079542160712384578),(282,77380661380311127124877513),(288,104465954168967),(290,1245237),(291,136903493345449),(292,128658230165717),(294,1085464828318040198),(295,1085473624947933318),(299,3578961113415711752221),(300,77378373745326615426236561),(302,1121499123700572329),(303,3300651863796410465551616497600066508334170120),(304,1031393042265350185),(305,72542633555360055442088102),(311,2398315440155648008200),(314,1148555909394112725),(315,3579091735398232334356),(316,1387137825308483604),(323,103366240927802),(329,9482747975546706886752),(330,9298190460623812886600),(331,18777394156972314715066922513144528900),(332,118761551216711),(362,74960485212607560323104916),(365,13134536690777708634148),(370,1139515171880214682),(371,1148520721598988442),(376,633902378470253129174430965894),(378,76473007564205545279586368),(390,1121497472486146072),(401,15237276342003666550819),(402,765124324939799291633819361348),(403,16711753912),(404,76170739251807352877654057),(407,15436529791),(408,106390084249006641368277017),(413,3449173),(414,68725986992148),(418,3416405),(422,596756921190862108112477814918),(428,14497235079),(437,67),(438,186923151433795),(440,1613958),(441,199),(442,1728646),(446,28253823080),(450,1080973869852729385),(451,11953940561512800755716),(452,139653413011480),(454,1144051209986310168),(455,1076457628526428294),(456,125358017413317),(458,9408969999857946648726),(459,21878325319),(461,1148557009912447166),(468,631417124346027359312458350633),(469,454910296507981865),(470,126456052383784),(471,31435465893739874790965256),(472,972894631594459270),(473,76170739305892333002653749),(474,136905372737737),(475,17047535798),(477,111225344864155832655814697),(478,101167352160404),(479,1531349774702968917),(480,1040454672580345928),(481,1679494),(483,1135036313747824796),(484,1794182),(485,1925254),(486,1884262),(487,128657491853447),(489,76170739251831541596749877),(490,186922681606164),(491,77380661416315731599228981),(494,544992736294903849),(495,1148522920622030982),(496,1153054011731583152),(498,15369666760),(501,118761551708308),(504,2576145827663652890332513010057222),(505,1008921229187940496),(506,79),(507,1144037465621504158),(508,38216623391437638340079165083748548624),(513,343046002722841806939866607994890220904489),(515,1052318857307773728195936329776),(516,500914421643819637894367853433639535886352),(517,12396716465226405969936),(518,12396716473473078755344),(519,77380144799411771899748512),(521,871587168317702480279162716223),(523,1576329145188302878),(524,5192928280498603559502268958359721),(525,76775054668777454590017719),(527,137453652058290),(536,9408961000357420777584),(537,125908645748885),(545,1153061709117513791),(546,16711606425),(564,14497259668),(574,15385557452105360318517),(575,544991083806138404),(578,15503769735),(580,619040749957517312626110455986),(581,14295687321),(583,828759099802067089),(585,12986944728738533384224),(588,139101174423733),(589,208915598630941),(590,137451705655474),(597,1711436585461456925),(598,66527231909929),(612,9335047913924751196309),(613,900812293511520361),(615,100065759666200),(619,13503584176538450182190),(620,8265010643660253265948),(627,1080995317913796782),(629,1491071),(630,137451705655477),(640,126455112474664),(642,869292046204256390),(644,58491711424078890621701312627324690452),(646,9445872513900143747292),(648,9482774998799779176598),(654,228706539348009),(658,132506520682669),(669,34156213151735781605679149),(672,563005484932964397),(675,1121520015763759285),(689,4612194982365254492201),(691,837765198806908986),(692,8634089657919538003996),(695,544997681681211424),(697,4464621008333893345312),(699,13134563722822712401961),(710,68725584339012),(711,1657386792259280944),(717,1026915276597567525),(723,292768064196575252),(724,1135039063399366828),(727,17114816570),(729,34155881083312061513310249),(733,136903493492920),(734,13503584177088541540398),(735,140754199961769),(739,8412471985915394564120),(748,16778674310),(789,109963377582152),(791,13577880128860883583024),(793,34155733455309678701781017),(798,1153060607123480733),(803,314470925711887851907893633044),(816,4464621025928092917792),(830,1157564200911765600),(832,1441205211435089949),(836,84627943648315082530856985),(838,3579091732649453535257),(839,13134644787616005070889),(842,14351864145614343290884),(843,9445602264932320223377),(844,14499438098204019703812),(845,14647012050793696116740),(846,103915996815404),(849,3318039),(850,15089733908562725355524),(851,15089787958356128956422),(852,3136252773042634358804),(853,1582191373794443236556237485244420),(854,14351918195407746891782),(855,3481897),(856,3514653),(857,3547417),(861,3350793),(862,1582216129874555527191914881269764),(863,3219725),(864,3350797),(866,14462598659850004201478),(867,1896038535417593891),(868,14794640053176776130566),(869,1860009738398629923),(871,1914090322020622378),(872,68727597793384),(873,3252501),(874,3186967),(876,9371954914522534731830),(878,9335178538109248176301),(879,99136086609449551411879961),(881,3449113),(882,2292179711696774761222180664901661),(884,869298094457921684),(885,563005485268770889),(886,5152286703870708534383358290354310),(887,3416349),(888,5192923331760982485590207970820296),(889,3547421),(890,1947304454500553425822304321011718),(892,136901480062997),(895,3481929),(896,3481969),(897,84633994675830989344940040),(898,563012082606710825),(900,3350823),(902,3449129),(903,11400556238304780255240),(904,136903694672053),(905,3547433),(906,3219755),(908,3416365),(911,3547437),(912,3514697),(913,4237311745022750506392440503135045280143114246),(914,126459139506276),(917,23958888556),(921,9408852908468805836960),(925,1867876),(931,3547457),(932,1157565308946219104),(935,3252549),(938,3252551),(939,846776247090618516),(941,3449161),(942,563007134804320297),(943,125908847075529),(947,14610298737421724516418),(948,95668115996806),(949,15053020595190753755202),(953,141304224751742),(954,4612068860131788660758),(957,3514709),(959,990909030103941254),(960,141304224292990),(961,8412471988114417819676),(962,1441187619047579689),(968,3514721),(971,1878060425221546020),(972,3449189),(973,3121509),(977,517249969199395741771411336494911381028870),(979,153933775577095),(980,4612172457769041264672),(981,2271899778577775274351287710793772),(983,1130524467246309524),(984,1148541614534860998),(988,8412724196295184293984),(989,1139536610007023640),(990,1153058408905744568),(991,17181909217),(992,89464237222574612355031048),(993,9445732885816805687392),(994,139104932602037),(997,25301065820),(998,139104932995288),(1003,1126028564334477490),(1005,68727597760604),(1006,126455917830196),(1012,127007083380904),(1015,4169428086949006385193),(1016,14899937430),(1020,824258248752439446),(1025,1139547607204798621),(1028,10957874945921974403120),(1029,279803768023152512159233417241),(1030,279803768465896887926399508505),(1033,111225344855152482161532973),(1034,139104932995256),(1036,1736788),(1042,9335173998771398639668),(1059,8855337975369738035254),(1062,8412706208291128705224),(1075,3837161484502868197384),(1077,139102315307191),(1078,1277980),(1095,1490998),(1112,1409068),(1115,3726625148993387438105),(1125,136902688039093),(1126,136904097571014),(1128,1474612),(1154,1008892082800304153),(1155,107598567364772951415431204),(1157,139104932864184),(1162,16712081633),(1166,1572928),(1169,16845856894),(1180,111225344855152482161369129),(1181,11806488200064876650521),(1185,1835104),(1187,140204713124024),(1189,12961311729172319095035640455412973574),(1193,2031736),(1195,139102315274298),(1197,2080894),(1206,842273747780346025),(1208,954858789118541908),(1211,126456052285468),(1214,136905372737752),(1216,628911625031406149845175746576),(1217,13134568226422339772457),(1239,90673421170501635002310673),(1246,186930197921877),(1248,1531279404817883209),(1249,136903694655657),(1252,1121502422235496621),(1253,2271823009066154195719340926566406),(1254,3416373),(1256,2555776747748960717202868393869318),(1257,9445818464106471301265),(1258,3449141),(1259,1876077),(1260,9445872513899807908021),(1262,2150158270771006118228631549427716),(1263,103366241173525),(1264,508963389520125997),(1266,3481957),(1267,23958298660),(1268,126456723587136),(1269,1144046262251462854),(1270,140754199961781),(1271,31434469602905265302405128),(1272,1697919186288230441),(1273,207262304419872),(1274,1638472),(1275,140754199945385),(1276,959366238378991769),(1277,117110270763161),(1278,77380144799411771899379857),(1279,1153058408100200601),(1280,3416445),(1281,3121473),(1282,21542969436),(1283,563000535318773792),(1284,2629917),(1285,209461327675424),(1286,21542969452),(1287,3121461),(1288,169331569106985),(1289,16175112365),(1290,136901815623861),(1291,140754200043701),(1292,140754200043689),(1295,3023169),(1296,169331569106989),(1297,169328347815977),(1298,842272648067260564),(1299,959370086871089309),(1300,1157564209166024768),(1301,208915598581789),(1302,4612194980717128228937),(1303,139104127131760),(1305,122060287942854),(1306,3547445),(1308,127006882062505),(1309,2292179711696774707174586888618009),(1310,3449209),(1311,139102315307186),(1312,1121500773102297238),(1313,103366442541237),(1314,136903493353625),(1315,116010826244244),(1316,1139513522411446450),(1319,126458065764436),(1320,2398315446753187569689),(1322,4612172460518827106333),(1323,563003286044246048),(1324,138553901629564),(1325,1445708813008863264),(1326,209461327560736),(1327,139103322153108),(1328,1153061709319864508),(1330,8302007727800892956829),(1331,972894631593811989),(1332,140754200305877),(1333,136901480063124),(1335,2150158270771006118235229424582662),(1336,1153058408301519029),(1338,10920940892388331905032),(1339,833265447134494760),(1340,14563876936),(1341,9482581286284998475860),(1342,1445708812404367385),(1343,25503178877),(1344,959370087072440473),(1346,1441205211435032607),(1347,1523770),(1348,1139547609419489464),(1349,1153058407294894233),(1351,1376296),(1355,176475173322772),(1356,9445872513899338105005),(1357,1153058408301600921),(1358,1966192),(1359,1603343596529229865),(1362,1441205211435089945),(1363,12581116354168382291997),(1364,1876102),(1366,3416421),(1367,8782738975630664750635042562318344),(1368,13577880060690558484528),(1371,7121271975400382447766),(1372,869295345141883030),(1373,2924885),(1374,869292046472691846),(1375,118760745795718),(1377,1245208),(1378,196271215050844),(1379,208915598712877),(1380,544992733878943776),(1386,1139511872942653613),(1388,1153060609606656197),(1389,8892235968219786322073),(1390,139104396026052),(1392,140204713124056),(1393,8412688192243150422164),(1395,30528955996465789566951449),(1396,140754199945270),(1398,9445872513898734117021),(1399,11806425167262682292249),(1400,1139529467276009620),(1401,1139529467276009625),(1402,905332938588864564),(1403,1153061709118447806),(1404,1148557009979449534),(1405,89464679944441726964629529),(1406,9408979025753261441212),(1407,828761849185280157),(1410,206716306792489),(1411,468429891147571236),(1413,486445391383273513),(1414,209463139803204),(1415,111225344855152483302383633),(1417,1040446976133882009),(1419,21542379556),(1420,15973802185),(1421,4686036004053637849136),(1422,89469292342050336423616548),(1423,99139259521501017833545736),(1424,9445872513898734166197),(1426,563009331411681312),(1427,4612172460517820334105),(1428,136905372475576),(1430,209461327675440),(1431,4612172442925231693872),(1432,16980598910),(1433,4612194960923368546349),(1434,140204712804530),(1435,99136086609449551411879944),(1436,17181909145),(1437,2629913),(1439,4464580457792821968916),(1441,10330469437794794242065),(1442,172880391634971897449285331096375063085062),(1443,66527433236516),(1444,10330505466592283009044),(1445,140754200305865),(1447,855785096552530073),(1448,349852148927508699013581582423682982420505),(1449,16980582625),(1450,17181909193),(1451,13134590743870720876589),(1452,16711614617),(1453,16711491737),(1454,10330613566177009647636),(1455,3984965149814021595204),(1456,1004371442890670112),(1457,136902688047257),(1458,972892981521997977),(1460,2398292919958219440136),(1462,1441187619047448601),(1463,1491065),(1465,12987016787981905764384),(1466,2695489),(1468,1337604827618082848),(1469,257511175503540295367609548808),(1471,1139547611097112745),(1472,38386531012023421849829401),(1474,13134568226422339739683),(1475,1531277205324406809),(1476,4464580493529634439197),(1477,8523251547150365376681),(1478,17181909205),(1479,2271830445472209030955562512285702),(1480,9445872500152691040382),(1481,864785694038827049),(1482,7859159753297432559769),(1483,4464440864347657674784),(1484,81921737293877),(1485,36574175475930882816450589),(1487,208915598811237),(1488,1715930838636208196),(1491,4612194984565888647216),(1492,11806353092076257017881),(1493,1876135),(1494,140754200207561),(1495,563009332753702937),(1496,37782769240638638900453421),(1497,111225344864159682825420845),(1498,9335178527112722612397),(1500,842274297536200861),(1501,4612172464368526925860),(1502,959372835784401053),(1503,186922681524244),(1504,116011094679700),(1505,7969952814327913685140),(1510,102816485318804),(1511,111225344864155832655675433),(1512,13134590746619499847716),(1513,208915598680093),(1516,1121499673456353428),(1519,140203907670214),(1520,68725651185700),(1522,1589806406750830624),(1523,1441187618846269481),(1526,106115691405438),(1528,8855464075062946955301),(1529,111225344855152483302449200),(1530,871587168318328558143272615968),(1531,563009333223923780),(1533,27918278760),(1534,5192928283521507985457252730798112),(1535,12148170806),(1536,4464580493529634439193),(1539,6346436628220253446184),(1541,99516339626068),(1543,120960776315076),(1545,3791507817615253956627998588333557120564887568),(1546,1711436585461522509),(1547,118761551593565),(1549,8523373144340304380070),(1553,8264992624863697272860),(1554,8855288435223476666396),(1555,1441187618107891729),(1556,1441187617638129681),(1557,594245072691046850945888796688),(1558,9445872506202085826686),(1559,9187451443338146136216),(1560,27985420396),(1561,141303418986592),(1566,12987016787982039982112),(1567,594280135451020834569070125081),(1568,136902688022681),(1569,136904298651801),(1571,123153691680853),(1572,4612194980717128130608),(1573,16711852216),(1575,9482702919763586662551),(1577,2398355970353002627080),(1579,21103644591356310488466182758950109190),(1584,419240837358325359305714266051415610802180),(1586,309519165960714326864380141609),(1587,435579043897361967706576557386363226685446),(1588,119697676230352541602922562),(1590,1148554810351853737),(1591,140204444623032),(1593,8302007727799416561821),(1594,118780098020886115820675078),(1595,17114800353),(1596,9187437930889996583064),(1597,1121513418492657816),(1598,972894630789431448),(1603,1148554809278111913),(1604,1878069770600488980),(1605,140204444491989),(1606,1441205211434975257),(1607,208915598762029),(1608,136903963353236),(1610,99140625102983877876064326),(1614,27984830484),(1615,9445881521098727104687),(1616,563003283292266521),(1617,117111277412505),(1618,7010591510957521100953),(1619,544992736294903853),(1620,208915598762085),(1621,959366238379024541),(1622,75566497784037700925833396),(1623,6715371477258046119973),(1624,6715389554328785559589),(1625,77077655090088882575163550),(1626,1818843),(1628,15503646889),(1629,563003286043754525),(1631,229256563884124),(1633,208915598680149),(1634,84628386370172851560062996),(1636,828761848849604756),(1637,9335007368334032437397),(1639,141303955857520),(1640,15938833655932746637380),(1641,1148554809278128309),(1643,990910679573217414),(1644,139104126631980),(1646,7822284272946888998961),(1647,9482747982143776850032),(1648,1121499123834855581),(1649,9187487458390128197686),(1650,141304358969440),(1651,102816686710932),(1653,636371002743155701135500001449),(1654,208915598811181),(1655,8523224525002509721750),(1657,141304358969456),(1658,9408668240540568248489),(1659,37783101313559911037378585),(1660,101167352135815),(1661,27985420380),(1663,9334917296339873693740),(1664,828762948696850591),(1665,130857387352233),(1666,12148170810),(1668,1878069771674288173),(1669,1445673074249875476),(1670,15975348768584749072420),(1671,7121298996998347890838),(1672,119988322805682997972582406),(1674,63140865351077167686495637421714178054),(1676,193134968324319695793813585926),(1679,314470926117851349310339678249),(1681,9482743415871583944800),(1683,9482747950257939415094),(1684,1157562001888378887),(1685,1153060609606656188),(1686,1148557009912176828),(1688,75263602129241704745992344),(1689,107599010140684363212816420),(1690,1080989268317118505),(1691,8412616109903590531145),(1692,8855446054062535483441),(1693,8855247895676850700337),(1697,15975317252734615683097),(1702,10330460425648139870228),(1703,37782916796572980434305056),(1704,846777347407757481),(1705,139100905971740),(1706,144294678971646624732516993322805295824902),(1707,207266331238485),(1708,11806353092075116109849),(1709,175934678769712),(1710,846777347407552660),(1711,117108257234972),(1713,11843318662559544508464),(1717,1139511323186667673),(1718,4612194985665400152109),(1719,8191300233512654979224),(1720,1441214009675620369),(1722,9335178538108912672955),(1723,279807698175818435469571915808),(1724,136903694672041),(1726,1441221704109482016),(1728,2031743),(1729,139103053717532),(1731,292763116058738720),(1735,139104932995285)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2320383 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x148c2b68ba70009 0x8fc201855b0802 0x622201c66d1286 0x163c1a7820b051e) (w 0x1c043a081c1179e 0x6401881450d5e 0x219c6c3872d13aa 0x2f4a018c23f04e2)) (q (w 0x1cea0c4c14d14ba 0x18fc018828f8326 0xf4c2e78d350a5a 0x5ec00981a30806) (w 0x1c1414940318226 0x19b420180311336 0x5ec00981a30c7e 0x44c0bd83d70226))) (q (q (w 0x33cc59c4031951e 0x19b44cb41a38406 0xc40d142938cd6 0x1892018c11302f6) (w 0x68e3f08779077e 0x23ba018c0311239 0xf2c0dc40bf817e 0x2b41ac84e30876)) (q (w 0xefe233841d119a 0xfe410a87ff1295 0x9c41b685db0b1e 0x5140aa809700e6) (w 0x1d1c51a833b0e02 0x1f7c3f0800f01d2 0x293c661849f0fca 0x6242008977077e)))) (q (q (q (w 0x156c11f866d010e 0x110a007c7050e4a 0x6e403985db0c32 0x138c21d873f0f6a) (w 0x107446680ad08fa 0x176a1b6c23f08ce 0x1c043c880730826 0x1f943f087e30e8e)) (q (w 0xdb45278cc3093e 0x8fc0c4840112ee 0x3c38287250ab6 0xfec6b180728313) (w 0x195c287830f0b62 0x11442f580df0cb6 0x62404384dd0896 0x8fc2ad800f0c16))) (q (q (w 0x29452c843108ce 0x27a41d681d1017e 0x80c23380130062 0x2d8a007c17b0226) (w 0x2d6c1224013859e 0xc64118834e8063 0x254c018800e810f 0x2b6404283f2801f)) (q (w 0x2b7458c85df0bc2 0xb3415a816c8063 0x101c0db8be0814b 0x68c20086ff166e) (w 0x214442b855b093e 0x213c1c981df1072 0x5b442d884913d6 0x183423383271896))))) (q (q (q (q (w 0x29433d86850d0e 0x183205fc0030cde 0x37e3378003014a 0x213c1938a2d1091) (w 0x3a089c85310a2 0x44c42d40df81be 0x37c233845910ae 0x19ec3428687017e)) (q (w 0xc007866f014a 0xc33780a5071a 0x2aec4e040bf801e 0xc052860881bf) (w 0x2d5422c83e4814b 0x12444e041138c0e 0x1e74063877b0c72 0x213c1bd82db064a))) (q (q (w 0x18440018ae108b2 0x2945aa88490aaa 0xb2c2e3883910a6 0xb6a063c0030226) (w 0x2144427849f01be 0x181c3df884908b2 0x171c41c885316aa 0x31c42d81130596)) (q (w 0x31e05280cb0006 0x31c16680cb0149 0x31e0c982da814b 0x3e00780bf0149) (w 0x2960b8815f0ed1 0x7ea007c00f12a5 0x1da2023c583008e 0xd9c32d807d09ca)))) (q (q (q (w 0x2fe10d800e80fb 0x37e15b81ab0549 0x1574089c49f0fb5 0x6b455b417b801e) (w 0x1b120c4c2b3014a 0x47c5f38d710022 0x8fc2ac8b88823f 0x166401841a3801e)) (q (w 0x68c47e85c30cca 0x23dc3088af310ca 0x3c2fb80bf0916 0x11f428e88ee8063) (w 0x107401889010096 0x91400785f70916 0x12e10b8b128063 0x854014801f166d))) (q (q (w 0x5540398bcf01ce 0x1c04047813d028a 0x87456487470e42 0x180c3e987d10f9e) (w 0x20620d1c23f0ab2 0x122c49240318062 0x3c2fb803111d2 0x29d412f4031848a)) (q (w 0x1c0401480730b1e 0x23c07387470e26 0x5140aa87d30f9e 0x15bc301821d027a) (w 0xbc20d6c23f0ab2 0x6c41c284cb0cca 0x28d4511807083bf 0x12c0ef86030fa6)))))) (q (q (q (q (q (w 0x3c2fb85f5035a 0x2fc31180c90a26 0x157414a42039286 0x330c0384217801e) (w 0x1f2451a8a011446 0x144c10b86030fa6 0x6b410bc00f0846 0x32400785f70bea)) (q (w 0x266a118c04b0406 0x12c118896104c2 0xc4122800f0406 0x14a424889bc8407) (w 0x32c42d28309176a 0x28d41a2886504e2 0x8743e987c90146 0x1fa4477855d0c06))) (q (q (w 0x6c405f85f70c22 0x80c4474231801e 0x1772101c00f0bee 0x97e2b685a51726) (w 0x39c2288029163d 0x13bc047813d09a2 0x18ec24884290cc2 0xd142ae840104be)) (q (w 0x1f443c887210f92 0xbd458287cf0e02 0x17dc47480c90be6 0x21a45118cfe81cf) (w 0x8743e980a3146a 0xa56007855d160a 0x12c48f861101ce 0x91400785f711d2)))) (q (q (q (w 0xc41018927017e 0x39c089893081cf 0x249c025891f0aba 0x17dc018820311d2) (w 0x2062018c245001e 0x261a025c3991946 0x27457980e787ba 0x12442784203801e)) (q (w 0x107422684d10872 0xad40c98986856b 0x23c51a879104e2 0x180c10e87d30fa2) (w 0x274101886d029a 0x250c064800f0096 0xd4402788fc8097 0x27540a6823f0e82))) (q (q (w 0x2bcc138886d04ae 0x23e447a88f70326 0x3c05f85f70096 0x262a025c031048a) (w 0x261c4c7870517be 0x13e05f83991946 0x6c42fa81a307a5 0x10c48741a3801e)) (q (w 0x29c0b287ab0112 0x128c4ba881f128a 0x6440c18491092a 0x189c31481930b36) (w 0x28d450082711446 0x1f1c3e987c90402 0xd64301821d0652 0x274001841d015a))))) (q (q (q (q (w 0x40406481a3001e 0x3c04e80e68087 0x53465d83288113 0x10c226886d09a2) (w 0x2fc0278089083a 0x18a2021c0c9001e 0x27541bb87df182e 0x26140c98271160e)) (q (w 0x10c3dc899b1326 0x23e2021c00f0362 0x12c021804f895a 0xc4122800f0bee) (w 0x6c40ee80be8087 0xa3c138404b801e 0x27430187d3146a 0x17d40d6804b014f))) (q (q (w 0x12e064800f0bee 0xf045ef8297132d 0x64c583837b0706 0x1ee44b9881b1326) (w 0x3c0d880bf0096 0x91400785f7111e 0xc648e80430062 0x223a021c4dd0fe1)) (q (w 0x3c2fb80430192 0xc60188245017e 0x3c021c37d0e81 0x2b65b7800e8097) (w 0x77c58c85c310ad 0x288c3dd40e78ab2 0x39c30187d3146a 0x39e05f800f0006)))) (q (q (q (w 0x8541bb801f0749 0x10041dd81658a52 0x22e44af8d710b4a 0x8440e241a3930a) (w 0x1a6435a86c5006a 0x6b640789350d2a 0x10041dd825f02c9 0x8fc2c78d71035a)) (q (w 0x55c1bb806e82cb 0x1d4c37b8529072e 0x22ec4b080110b4a 0x25c0b289411036) (w 0x1cc09181a30146 0x8742fa80030ade 0x1f4439087130e8e 0x64451187cf0e02))) (q (q (w 0x1f4c51a82710306 0x288c038800f0c06 0x77c30187d3146a 0x3c073845b08ca) (w 0x144c05f86230062 0x116c11888f480e3 0x17dc0018071107e 0x11fa038c031001e)) (q (w 0x6c400188530b8e 0x119405340e7801e 0x1c4018800f01ce 0x26141d5896080e3) (w 0x21444c9845b08ca 0x9844af40a78006 0x27420abc00f131e 0x25ac08f83bb042a))))))) (q (q (q (q (q (q (w 0x330c2c78955105e 0x80451a8a010e02 0x1f4c3e487cf00e6 0x12c0a281550f8e) (w 0x8fc2ac856f0c06 0x85c00785f70be6 0x91422d846502ae 0x1032025c03100e2)) (q (w 0x8bc1cb83a500de 0x1dbc1ed8497084a 0x189c3148d110ea6 0x280439082710022) (w 0x1f243e88097146a 0x1be582821d0fa6 0x206c4cd89610aba 0x55c02589731282))) (q (q (w 0x17d4122845b08ca 0x12e0388031001e 0xecc04e81130111 0x29c073845b08ca) (w 0x3c0d880710096 0xe5c64a404b8062 0x22b43a984010b4a 0xa54511801105ea)) (q (w 0x201448d85f50be6 0x157422d8925124e 0x1f4439087d3146a 0x210c232891f160a) (w 0x3c02580310006 0x4406389288023 0x3c58287c9155a 0x119448f845b124a)))) (q (q (q (w 0x12c01880031086 0x440bd89308023 0x116c2328925123e 0xc0258843124e) (w 0x27c458240118062 0xbc57b8857061e 0x216a025c6110cce 0x21242ae804b00de)) (q (w 0x21143f58843109e 0x118422a845d1096 0xc018801109d2 0x4600780bf0bea) (w 0x1f41c28b9901c9 0x9042f780a51626 0x324159812b1a1e 0x184464f800f066a))) (q (q (w 0xc605f80110cd2 0x9c465882ff1531 0x23bc58287d3146a 0x3c0d885f70fd2) (w 0x2fc30880110cd2 0x17dc1228031009e 0xbf443f4031801e 0xd7c26c8cc3118a)) (q (w 0x288c01481c5044e 0x28d43898a0101ca 0x1f4c3e4808f0146 0x20640078603043a) (w 0x122c0958b13070a 0x6242f685ef0336 0x9040648d0f054a 0x3c05f83350566))))) (q (q (q (q (w 0x2b412280310022 0x2bdc23083948097 0xcd456182b30192 0x2fc02586750006) (w 0x19447a404f8022 0x11840ba8733009a 0xc41f890109ba 0x12c1a4800f0bee)) (q (w 0x13c0188011017e 0x17dc4478cb9151e 0xe00781c3001e 0x2bc2007c67713d9) (w 0x191452b40118162 0xc60a9849f00ee 0x1762025c46712a5 0x2c5c0bf404d8c2e))) (q (q (w 0x1be0a68cba809f 0x18da038c79b0a3d 0xfc56e407d8c2e 0xdec1a28426807f) (w 0x25e1b984528113 0xe42051c5cf19b1 0xf8c01f40a787ce 0x2b61198b88807f)) (q (w 0xd5a05fcb05151d 0x1ac37a40c78466 0x396239881880d7 0x35f2073c3750efd) (w 0xdcc5b2411f962e 0x134c249412b8bde 0x59629f868e82af 0x5ee134841d147d)))) (q (q (q (w 0x1a020c1c2eb1189 0x8fc62441898e8e 0x68e17988a68323 0xa820d6c03d157d) (w 0x4ae15b80c90256 0x238a0eec5b70a75 0x239a0efc86300de 0x28fa101c31d062e)) (q (w 0x99c524421784ce 0x136133804c843b 0x8be11f8be51879 0x281a118c7cd11bd) (w 0xfda120c14d094a 0x744466844f026e 0x4de648843b0716 0x91611f857b1635))) (q (q (w 0x95e18380ab0ead 0x8ec12fcbe516e5 0x95e12b886c84c3 0x204a147c5390799) (w 0xa562a6857d0802 0x2b1a14bc0ab10d9 0x319a152ca21141e 0xace5428c8f1aaa)) (q (w 0x98a055c0ab1991 0xfc56e42638356 0xac06d403f8a1a 0xad62548a068057) (w 0x225a165c875120a 0x323c6aa42f18b7e 0xbd630b8aec85e7 0xa0e13282af0505)))))) (q (q (q (q (q (w 0xc9613282af1491 0xc5c41f8329950e 0x332c521435f863a 0xaac56a436d877a) (w 0x2824083437d84ca 0x1c35e438386ae 0xe3613389de870b 0xf321c8ca15111d)) (q (w 0x342c1aa43958356 0xae04f802a8757 0x346204fc69113d9 0x12841c143ad8036) (w 0x2d521c1c1530136 0xb2c4cd43b38cee 0x1b12165c3050606 0xbac41d43bb829e))) (q (q (w 0x87448043bd9082 0x60a101c31d0406 0x2e140f2418385de 0xbb442f421d8aee) (w 0x1a0c4f643bf9112 0xf4e24b86288783 0xdec2bd872b1a65 0x12a45868a2a87af)) (q (w 0x268443d837b07b7 0x161c0c7807087c7 0x28e41e64071958e 0xfde11d8bb287cf) (w 0x28aa1fcc4bd0c69 0x15341eb44039402 0x101e5018a2a87af 0x17e444e440d822e)))) (q (q (q (w 0x20f415782808827 0xabc468442584d2 0x10c6157819c8853 0x110e291862f0a65) (w 0xf061e08c431079 0x24ea17ac4c105e9 0x11f6344844f9676 0x11fe44785fd0799)) (q (w 0xeea007c00f110d 0x11d46bc43bb8282 0x10616280408903 0x27da245c67913ed) (w 0x32e41e644938d06 0x1ae00c806a895b 0x136611d8b2d19d9 0x2f341338a2510c1))) (q (q (w 0x51c04d80d489bf 0x13960a5835689c7 0x15640e242438486 0x6400e87f3047e) (w 0x13be2ac8a8e803b 0x13c615b8b8b0799 0x34da0d1c2ef0345 0x185c6ba439d873a)) (q (w 0x13d625c894289e7 0x3e211ac6710469 0x6c400040f984d2 0xe1603483848003) (w 0x4c223dc47b1385 0x11c40d6413188ae 0x13ee33b8b50835b 0xe12281c4590db1))))) (q (q (q (q (w 0x8ac17943858032 0x21f46b588e085e7 0x35b41de84248a1b 0x216c41f8859107a) (w 0xc3442c43bd950e 0x21641af883c861b 0x5340ce885086bf 0x28ac3f2874706a6)) (q (w 0x20dc65c8839047e 0xd4e2338710833b 0x97e250814d04bd 0x8fc12f8803106d) (w 0x109665c883884bf 0x33840ce86430779 0x216c31f838905b2 0x20fc2f98859055e))) (q (q (w 0xef6001883d0bf6 0x67426c8aff1075 0x9941c48a87062e 0x2164157885b0c7e) (w 0x20f42fd883f0be6 0x156c41c419d8006 0xe240ce83bd1972 0x20f442c82af061a)) (q (w 0x17cc2fd883f0006 0x97c186419d8c7e 0x674485885106be 0x20f42f98859055e) (w 0x10942fd883f0006 0x17ec31f883f0712 0x17cc4a98353033b 0x232212fc5fb111e)))) (q (q (q (w 0x97c470830d888a 0xc2fd85f3033a 0xd24218809e833b 0x223c6c0863f0b9e) (w 0xc468409f8bf6 0x250a04fc09f04bf 0xc945438317101a 0xabc04f890b033a)) (q (w 0x23c07b83aa86bf 0x21bc183828305be 0xd143c88b8702ae 0x1cf439f87450402) (w 0xd7c4b081531752 0x2a1c18b890b064e 0x8fc04f82af064a 0x17cc4a9828b033a))) (q (q (w 0x17ec5a988fe864b 0x350a1afc325013e 0x2e1c13b877d0c8a 0x9de0ce823f0136) (w 0x2194183839111fd 0xd7c2fd88f704ee 0x9de2f9809f064a 0x2592192c3170651)) (q (w 0xc9c25088bf04c2 0x22744ca887906fa 0x2e1a130c905055e 0x226442f8401154e) (w 0x9841938cb91122 0x242c40182af120a 0x67415785f9064a 0xdb2130c277013e)))))))) (q (q (q (q (q (q (q (w 0x228415580cf0846 0x674130809f04ee 0xaac677409f89d6 0x9861558b8a833b) (w 0xd5a04fc5f3013d 0x9de0a38117180e 0x17ec4648cb911b9 0x27c12f43298bf2)) (q (w 0x5b45ac88fe813f 0xd7e38487b282db 0x3a21a9c35310ad 0x216c428849f0df2) (w 0xd4c1e0871108ce 0x17ec04f863f02da 0xb1c157883e86db 0xdb62fd836d06fb))) (q (q (w 0x17ec1b6830d1079 0x5b440a8352861b 0xaec40a416d86fa 0x5b441e88df1192) (w 0x17ec04f863f061a 0x2914136881912a6 0xe842ee416d9586 0x1c34380851f038e)) (q (w 0x1cfc3a08743155a 0x254a186c57d031e 0xb1c561416d82da 0x5b612f816d12a6) (w 0x10da1a9c9d71635 0x187c31081b98372 0x19e45a5436d8bd6 0xc7e18f8b4486fb)))) (q (q (q (w 0x3062bd80c115f5 0x257c4c78987112e 0x45a1c4ca9d013e 0x8a443983bd941a) (w 0xf0412288f48783 0x262c0c7857b1172 0x235c4c78987112e 0x230411483e28783)) (q (w 0x259c2fd818f11fa 0x268446f889f1366 0xe261c483c1013e 0x23c543844f01b5) (w 0x51c50a8a6b05d6 0x1096114887302da 0xe260b689150711 0x270c46b809f11bd))) (q (q (w 0x2eea1c4c38908be 0x24541c444378b0e 0x8fc4048afa8713 0x2614200839d0af6) (w 0x261c44b898b0782 0x237a1e0c95f131e 0x23f41f188c10452 0x259c2fd8d350eba)) (q (w 0x27c4d0889f1366 0xcc21243c18782 0xf8e0b6895f112e 0xa2207fc58701fd) (w 0x1bac45d44259816 0x1c61bd855500e2 0x1c445980ff12c1 0x127c611828280e3))))) (q (q (q (q (w 0x11162158427011e 0xc8450a8c690595 0xe5c00f85750eaa 0xe9c28c836f07da) (w 0x27943ef822d047a 0x1de419d8aaf0dfe 0x15541ed84450efa 0xabc2fc803306f6)) (q (w 0xc44b0401f83da 0x264a00fc071003e 0x226200fc01f0062 0x7c44d88910dd6) (w 0x7e2fd816d111e 0xbb41198aaf19a1 0x13ec57f8a87118a 0x155457389ed10fe))) (q (q (w 0x994157803306f6 0x228c480896b1336 0x17ec0b6801f134a 0x3fc1f188b8803f) (w 0x261c44b898511ea 0x17ec0b6801f131e 0x55c04a8184803f 0x331401582db0a32)) (q (w 0xff435989e50f1e 0xebc3be87790676 0x155424f81531382 0x221446c803306f6) (w 0x235446d88e311a6 0x7c46b87fb119e 0x7e1c4816d0782 0x306a038c3030849)))) (q (q (q (w 0x99401889950356 0x23da07fc5f9058a 0x17ec07f81578062 0x6ac1328c1a81ff) (w 0x3fc4d68901030b 0x3fe2fd85f9058a 0x3fc4c4818511e9 0xb142fc85fb1386)) (q (w 0x7e00f838902da 0x235c471803111b1 0x7e0b68389003e 0x7a018c517074d) (w 0x161462b401f8006 0x183207fcca90936 0x21320c2c46b0852 0x233420d83c5090e))) (q (q (w 0x189a0d5c459083a 0x8f43708a0101fe 0x51c6298b6901b2 0xb2e2bd83bc81ff) (w 0x21b216dc46b12f9 0x116438843218162 0x3fe0f480fe86df 0x237c16d88d903be)) (q (w 0xdbc3fd88cf11aa 0x107401981010596 0xdbc00f41df88b2 0xc5c2818a8683d3) (w 0x2a21c4c2db0c7e 0xe9c05e86d306fe 0x1d6c68a81cf198a 0x1cfc3a08a010dc6)))))) (q (q (q (q (q (w 0x8f41c48aa518a6 0xe4c0a989ef045a 0x237c16d81ab11b2 0xcc211863f0182) (w 0x1fec145855502da 0x542054c8d5119e 0x10741ac80bd8976 0x1d6c01886268183)) (q (w 0x2a9439f87411402 0xe4c0c888df0712 0x2a406081ab11b2 0x11640ef81e910c6) (w 0xcc00f863f0516 0x23f2018c55502da 0x30616580a98bf6 0x64646f8a6510f5))) (q (q (w 0x9144648a6510c9 0x107448a80c10322 0x3fc03740c188b2 0x23c447587ff11ee) (w 0x2b8a07fc5fb0066 0x3fc2fd88650162 0x1074060860d05a2 0x33c1a4803108b2)) (q (w 0xc60b681b1003e 0x7a4060c5fb11dd 0x2a3a018c03111a6 0xc42fc83cd1972) (w 0x6462fd88c881ff 0x17ec44341ab858a 0x116430681ab039f 0x7e00f803101fe)))) (q (q (q (w 0x2ea2018c0bd10c5 0x3fe11f86df16ea 0x2f63fe846b0179 0x1cea0d5c2c51895) (w 0x8cc4f7401f803e 0x7e00f800483bf 0x1d6c6628a67074d 0xd420f4c0330dc6)) (q (w 0x8b60a38099152e 0x169a00fc003003d 0x303a11ec1470132 0x27c05442cb86ee) (w 0x27c21888de86ff 0xe5e1f2801e8713 0xe5a1d3c4d11199 0xbb46394185830a))) (q (q (w 0x1774202831e875f 0x6043868701038a 0x45c4f787410e86 0x156c1d78865028e) (w 0x23bc47887ff0066 0x160426c823f063a 0xdb42f8431f8a5a 0x2f34293842f086a)) (q (w 0xd4c454436d84ce 0x11ac1b6823f063e 0x160458d431f8152 0x220c44f88870476) (w 0x11ac23f836d063e 0x33c1a48d31122a 0x7c0b6818508d6 0x66c2214185872e))))) (q (q (q (q (w 0x1c3438081c5838a 0xd3c46e87410e86 0x34ec01985f90ab6 0x1c44469888511be) (w 0x11ac00f816d12fa 0x6145438317072e 0xcc2ad81c4863f 0xd4c47741c5847e)) (q (w 0x1d0c3868701038a 0x2a411f834f0e82 0x73c18b832f05b6 0x5b40c28a87063e) (w 0x218a054c397003e 0xc741a88147017a 0x33c5d58040817b 0x5b40548d790322))) (q (q (w 0x1061cb846b003e 0x102032c4fd00c9 0x11ac61740418006 0x61622c83968153) (w 0x92216dc0031109 0x9262f8861f0c42 0x92218fc269083a 0x107430682d104ce)) (q (w 0x9260678349063e 0x10741ac86ed1199 0xb7c24a80f685a3 0x1cf40f182010482) (w 0xcc0a98aa518a6 0xc5c44288d311b2 0xc7e14587110006 0x78a197c5fb11ed)))) (q (q (q (w 0x331404784390922 0x17ec371888711de 0xcbc0a98aa50e82 0x2a1c18b831f083a) (w 0x7c0b681850492 0x29aa00fc041072e 0x2362020cd790866 0xdcc63d41858006)) (q (w 0xb14001819083c7 0xe5c00f82471896 0x1c3438081c4803f 0x120c8c7410e86) (w 0x77a00fc953003e 0x65c21b41df831e 0x3a624b80e88493 0xc7e2c585790ed5))) (q (q (w 0x32aa1a9c0950d49 0xaac5dc436d84ca 0xc94447439784d2 0x51c43143af863a) (w 0xcc33c81df05ea 0x221446d88d90aaa 0x155401981de85eb 0xbd40a9888511b6)) (q (w 0x68c36e88de83bf 0x235c0ef809f114e 0x23220d1c0030c2e 0x131c66b41df90d6) (w 0x264c04c8cc485eb 0x1d040c987830dc6 0xcc482835713de 0xf0633c86f0877b))))))) (q (q (q (q (q (q (w 0xef61ce823f0779 0xf1620e886b110d 0x19dc5f8826f10f5 0xf1401983bd04df) (w 0x185c22c841d0782 0xd6417a43c1971a 0xf040ef42f5883a 0x68c22c82f5083a)) (q (w 0x234a0efc3af063a 0xebc0ef83c18006 0xb14192820283bf 0x16fc47a42038c46) (w 0xae404f8824864b 0xf1600188c911ae 0xf6e11d819714a1 0x312c15c837318f9))) (q (q (w 0x80c1e283e388b2 0x77e18e80cf03be 0x27c46f8677007d 0xfe30b800311ae) (w 0xfc22c817b1a61 0x77c0678349075e 0x5b400f8317150e 0xf140bd81e2807f)) (q (w 0xc74543803f0406 0x7c0b680cf062e 0x21bc0c9822c807f 0x1f020efc8d312c6) (w 0x47a101c23316f2 0x265c5f8811f82a6 0x1c3c508422d91be 0x6e218ec1930aaa)))) (q (q (q (w 0x6e62f586130c2a 0xebe4af809f12cd 0x7a1f6cc3f11bd 0x2c3c1f843fd96a6) (w 0x145c38084d509a6 0x2dec1178d7706f2 0x54c200880b0e86 0x205c49e89851752)) (q (w 0xcc04f823f130e 0x23c3598b48845f 0xdfc1bd828319a2 0x26844cb898b02a6) (w 0xa0e69a83af045e 0x99c141841d042d 0x8bc1f6421785de 0x23621bccd35075e))) (q (q (w 0xe4c1d343bd877a 0x1e441de80ff187a 0x241411f83550e8a 0xe9c13788de874f) (w 0x2e3417a81df0066 0x77e10b837908b2 0x99443d83070505 0x8bc4c5837f08fa)) (q (w 0x338a10bcd35075e 0xc3445d85fb060a 0x8fc48283551326 0x1c0c1c98c7a845f) (w 0x1d04371822f01fe 0x2414067823f06aa 0x8be01984590022 0x1d0405d829903d1))))) (q (q (q (q (w 0x265c43d868118a6 0x241420e8033045e 0x3020f4c4590022 0x34d410b81e906de) (w 0x236418e89928183 0xe9c578808f0c8e 0x7a622c823f0066 0x258c4b08193023d)) (q (w 0x8b41bc81e911a6 0xff40ef8a870182 0x3060b6803f003e 0x2ba208fc0030461) (w 0x30400f86770bf6 0x261445b88d883bf 0x68c1e041e99326 0x85e5c088d08347))) (q (q (w 0x85c117c00311ad 0x7a40a981a3150e 0xff400f816d0782 0x7c0608d8f03be) (w 0x242c15781ce8183 0x17ec00741a385b6 0xe92007c09f113e 0x2dcc1c984910596)) (q (w 0x13443ad87911466 0x2db434687410e8a 0x54c44f839d0802 0x4442f88911132) (w 0x225c22c87cd08b2 0x7c01f81a3001e 0x30416d80c102da 0x30604f8a9c8023)))) (q (q (q (w 0xe4c2db89eb1311 0x100407f81531aee 0x262c4c2823f0ab6 0xfc31f83af0182) (w 0x5b400f801116a6 0x17e008801f00be 0x18e2060c09f023d 0x297c25c827f0372)) (q (w 0x3fe22c86791216 0x1c0447781c511f9 0x1d043a185fb0e1a 0x31ec0e8832f154a) (w 0xfc06780ff06de 0x17c22c87cd02da 0x34c207fc011003e 0x6440bf41a388b2))) (q (q (w 0x2a1c0e889f5023e 0x2d4c0d1817b05a2 0xd2402f845901fe 0x7c0b680cf0c7e) (w 0x3c16d40118022 0x225c1b781ce801f 0xb6c00f8011001e 0x122c00f400f8022)) (q (w 0x32e44d44011801e 0x17e04f837f0bf2 0x153466e857d1475 0x261c4c2898b1172) (w 0x17e1a4825d00be 0x9844fb8c4f0339 0x17e413289a91a06 0x3fe1a4809f06fe)))))) (q (q (q (q (q (w 0x27dc162826519d5 0x5fe6058bd8823f 0x47c0c8c5fb11e9 0x17c07f85f91312) (w 0xd240088b7f075e 0x3c01f801f02da 0x17ec1e2401187ca 0xf8c007801f0022)) (q (w 0x254c0b680cf001e 0x461c4837e801f 0x237c2fc8af50041 0x7e46b8329013e) (w 0x8617682eb10c1 0x4201fc3b511bd 0x7a008c00f076a 0x7e007816d019e))) (q (q (w 0x17e42f83031105 0x5b444281170061 0x2e7c3f287470ffa 0x2f4464403191b6) (w 0x1f943a380310902 0x3c23a816d173e 0x3c01f88e311b6 0xfe2fd81568063)) (q (w 0x18fc63d8399076d 0x232c007409f819e 0x3fe0988326817b 0x17e447d8245133d) (w 0x1fa08bc413153a 0x151c47a407f8716 0x1c443f4411f8bfa 0x3c231811f1312)))) (q (q (q (w 0x1d7a008c26d0022 0x45a032cb5500ca 0xed40088065017a 0x1c440544065801e) (w 0x33c00880650732 0x46007846302da 0x7e0088003003d 0x7c00880030061)) (q (w 0x107423182068063 0x33c008801f0062 0x642008c00f02da 0x118c0088711007e) (w 0x1c440f1816d001e 0x3c231816d019e 0x3a008c00504be 0x64200fc01106fa))) (q (q (w 0x3c00883b306fe 0x2f4060822e8063 0x4400784630062 0x21d426381208063) (w 0x15b40278a51150e 0x77468f81931176 0x34e44ca88d91326 0x255a01fc16d132e)) (q (w 0x28444cf404f862e 0x1cfc4e685f90fba 0x2a1c116823f1752 0x13c05e803f02f6) (w 0x441d98031083a 0xfe0b6801f001e 0x1d7c09b87110991 0x5b4067863f007e))))) (q (q (q (q (w 0x3c237801f0022 0x3fc2098031083a 0x3c04f8031001e 0x97a008c16d0062) (w 0x4400784631386 0x4606781e2801f 0x1762007c00f12a5 0xbbc31d401f8bd6)) (q (w 0xc1c51340318c2e 0xab45a7403f84ca 0x17cc007404f84ca 0x27e1618ada80cb) (w 0x223a054c553151d 0x23c26f40bd92da 0x22a413088be8183 0x30c351873881ff))) (q (q (w 0x47e3388af6822f 0x231c45d88c10c3a 0x34a430e8af68243 0x4c641588331036) (w 0x253449a866b16a9 0x3fa09bc95112b2 0x2a3c13385f5017a 0x30a205ec30f0bee)) (q (w 0x207a07fcb431676 0x209c59f85531426 0x27420abc01b0fee 0x15bc07f81570bee) (w 0x30416c8065017a 0x2a74292873a817b 0x17441bb85150242 0x1d041ab86270856)))) (q (q (q (w 0x1b8c1a28a011912 0x4a406a8b3f0dc2 0x3041878065017a 0x254c12e88b0817b) (w 0x2e142ba81e082af 0x5b60db81bd0d96 0xf4c0cc8c151825 0x1d041a28a010dc6)) (q (w 0x3fc11f83570e7e 0x105c1dc840a82f7 0x2d2419884f70323 0x127c64486e10f1a) (w 0x1cea0d1c0ff00ca 0x18a208ccca90232 0x46608c8a6f094e 0x4de1e98b49026e))) (q (q (w 0x1b841a28bbf0231 0xf4c0ab8a8f026e 0x55c547817b01fe 0x46605e80c100ca) (w 0xb8c509861d1369 0x4de13386c703aa 0x3a607483d514dd 0x4840b681370e75)) (q (w 0x2efc14681b70d56 0xd5c06a80db0056 0x1d1c359833b0f32 0x4643ec87e50fbe) (w 0x1e1c38b876d0346 0xb6436480590d5a 0x2a3c0bd80ff0042 0x19418780bd02ae))))))))) (q (q (q (q (q (q (q (q (w 0x322409841198182 0x2f408c87a70dc2 0x4660608065061e 0x3fc08c801713a1) (w 0x55c54780c105b2 0x2bda060c065017a 0x841c841198cda 0x30418d802192a6)) (q (w 0x148439d40bd817a 0x23c35483770a2a 0x2b24313856d09be 0x841ab873f1402) (w 0x8605e82090632 0x1e9c06d806d0d91 0xcac39b8cfb0dc2 0xd5a05ec4a90136))) (q (q (w 0xf6409340c1880e 0x42c216806d000e 0x1acc379833b01b6 0x26c51587e50fbe) (w 0x3043ba801b0952 0x8241ab40078042 0x84201873f000e 0x21ec08f8874800f)) (q (w 0x253200dc2ed1102 0x864a08959023e 0x23f208fc6710cb1 0x23da090c87b072e) (w 0x48408f8875072e 0x226408f889e8243 0xe5c440411f8242 0x47c090c8a51206)))) (q (q (q (w 0x99c00d82e3021a 0x48208fc49f03da 0xc3c08f41218c3a 0x4de31481278242) (w 0xbb4094838d01a9 0x1acc3d3886d13a2 0x8cc2fb81370fca 0xb64032823b0472)) (q (w 0x48408f4137800e 0x4862c08126823f 0xcac04a811716d1 0x19402880ff005a) (w 0x75436389dc805b 0x267208bc2e30042 0x25408b861d022a 0x2da406a81bb036a))) (q (q (w 0xac01689d10252 0x162c1768121172e 0x330c3d3886d0b02 0x189c31483d3191e) (w 0x1cfc3a08a010dc6 0x4dc1ab85f71592 0x99c16c830f00ca 0x6041a9402d800e)) (q (w 0x1241c381f50d52 0xc7c3b386c10e9e 0x162c64783d30e32 0x1cfc50086270b0e) (w 0x1d04371802b172e 0x1874010411586ae 0x160408f811512b2 0x280431386291986))))) (q (q (q (q (w 0x83418c83570e7e 0xb402b80530412 0xb6003830f00ca 0x14e4a88c6d1119) (w 0xbcc4158c6d0fe5 0x323c4c08c2b00a6 0x14e11982390476 0x15e36785fd0b79)) (q (w 0x250c4a9866d0cb1 0x45e1498af6822b 0x1dac18f81d500ad 0xc3c00d802105c6) (w 0x129c24b849f04ce 0x26e202bc6a70f66 0x22944ce89b50926 0x15a090c61d023f))) (q (q (w 0x127c090830f0262 0x125c25380530fc2 0x8e411d802d00ca 0xc6c00382330412) (w 0x436086811480af 0x48400d82e303da 0x45608f8267061e 0x220443d8c6d10f9)) (q (w 0x49e16c83bf05da 0x102c1d0829101b1 0x1dc420b83b90b1a 0x1ec27b86a70f16) (w 0x1f8c35987910f4e 0x162c31641378fca 0x14e1e9805302af 0x15c02981370229)))) (q (q (q (w 0x8ec01680650636 0x1c11982090472 0x48408682e280af 0x43608f8267024e) (w 0x43208fcce31331 0x49403d410d861e 0x1f8c35987910f4e 0x1940868cc30fca)) (q (w 0x8ec01681ed05b2 0x1c11982090472 0x28544dc405780ae 0x454003407b9206) (w 0x33ea086c065005a 0x1cfc0868115893e 0x3fa086c05706ae 0x8407fca6f13be))) (q (q (w 0x99c18780650036 0x26e2090c31b0632 0x18744ce89b5122a 0xf4c2538120824b) (w 0xc3c098810d191e 0xd5c39f8a01024a 0x194003802d00ae 0x1ea42c580fe8243)) (q (w 0xf4c18c831b0242 0x84098810d191e 0x1cfc50081250036 0x1c016805706ae) (w 0x86133830f00ca 0x2bda07fc11711fd 0x1ec07f8a151a46 0x49400d8021023e)))))) (q (q (q (q (q (w 0x454016830f00ca 0x33b402b83570e7e 0x15c1ab873f1402 0x7cc5d7401b800e) (w 0x26c3f286f30216 0x4a43ba40218952 0x12a4032802100a6 0x1e00382090036)) (q (w 0x17dc3ba81290179 0xb640328209000e 0x1e00d80c10036 0x7e40fb800d0091) (w 0x129c1ec8426801b 0x46440e85d88037 0x248c4ad895304ce 0xc3c003806502a6))) (q (q (w 0x862538156800f 0x98444c8b050751 0xb630185f5132a 0x1a024c2ed10d9) (w 0x127444740078bee 0x1c032892304ce 0x1762003c3f5061e 0x31d4074405384ce)) (q (w 0x3202bc1db03b2 0x1afc02b81f90036 0x1f9438f814f0776 0x297431387df0676) (w 0xc44447401b8c4e 0x196c2238a7080af 0x28146ac407b9482 0x2f64cb88c1093e)))) (q (q (q (w 0x6a060c77510f5 0x250440d88bb0b02 0x2f402a823f12e6 0xc3c27680568037) (w 0x309a074c007150e 0x66460a8a6f0f46 0x1f243a38a0107a6 0x45439f40ff8fa6)) (q (w 0x9841e6410d991a 0x45e2fa811584ca 0xf441cf8075171d 0xfbc3d3842709ee) (w 0x295c359833b0f22 0x4343f287df0fc6 0xb46618153093e 0x18a2086c2650c06))) (q (q (w 0x4343e48a01188e 0x1944ad41198b9e 0x1c02b8a86823f 0x48466989528243) (w 0x254c6368a9c824b 0x54c24f8b60824f 0xd2434989990832 0x1b845ae41298c46)) (q (w 0x29ac04789431912 0x33d409385cf0252 0x17b415582a10176 0x3a41878121024a) (w 0x4a6637889e824f 0x31bc05e82290181 0x290415780bb0252 0x49c090830f12a6))))) (q (q (q (q (w 0x15445040bd824a 0x8a400d40c19332 0x2a3c02a840d10ea 0x49405e85cf0182) (w 0xc541898121024e 0x1e7a00dc007150e 0x14fc0b2818f1a1a 0x3a402b85ae80ab)) (q (w 0x197c2e181c280af 0x180a05ec67109ba 0x28f41ab80d9037a 0x1f943ef87470d66) (w 0xc3c05e801a8183 0x2c6447740d9953a 0x1e4421384f7073e 0x1f7c3f185c30676))) (q (q (w 0x17d4661860311f6 0x23dc0a9849f1aae 0x6c07485af0622 0x3a62d780e88243) (w 0x3a418983150231 0x36400d830f0242 0x355c08688fc8233 0x265c18983150622)) (q (w 0xc3c06c81191226 0x3fa06cc01b000e 0x1c4c00e8893111a 0x4f42b7401d8fa6) (w 0x18a4248801d0002 0x108c06787c91402 0x742778602803b 0x3a41898315022e)))) (q (q (q (w 0xc3c00d80d900ae 0x1e468811f000e 0x1a00dc1231a99 0x187448b40078006) (w 0x1c002401d8c22 0x34ac2e0848880af 0x199417786590c72 0xc3c133800501b3)) (q (w 0x1c00e88d1000e 0x17dc4d840e9950e 0x15ac24440ff91fa 0xe6c696810d8c72) (w 0x99c17180ff19be 0x26cc46f891305de 0x1c00e806501d2 0x36402b40e9861e))) (q (q (w 0x9a4003801d061e 0x5ac2fa88dc81b3 0x1c06c88e311c2 0x1ec46840d9861e) (w 0xc3c54380d90cd6 0x43203dc007003a 0x36617186591a56 0x244c133813b00a5)) (q (w 0x74074807b11be 0x15a029c30f000e 0x1c00e8af70cce 0x2dbc4a9407b861e) (w 0xbbc06c866301d3 0xc3c003801d04ce 0x98427340ff80ae 0x1964451856b043e))))))) (q (q (q (q (q (q (w 0xd244db86930ade 0xb8c50a810d8b9e 0x2904086411784ce 0x3bc06a82e70176) (w 0x1d0404d83830dc6 0xbb4577823b10fe 0x266c0a981170306 0x3be1338007061e)) (q (w 0x4364cc856f1131 0x35444a9856f151d 0xbbc13380d90cc6 0x1c00e80ef061e) (w 0xb5407e8030822f 0x1f3c38085d70ada 0x27442ac8215005a 0x206c4cc889901f2))) (q (q (w 0x54c1a5890512e6 0x198c08b8141029e 0xb9417780d91aa2 0x1941a480cf01de) (w 0x99c003801d061e 0x14c07f828b00f6 0xc8a003c8d1150e 0x70200ec181033e)) (q (w 0x1762016c54f031e 0x994032813b1662 0x2344188830f111e 0x2e42003c057000e) (w 0x198c4a94031860e 0x18dc2b287d680a7 0x198c2df40579a56 0x366188890080f7)))) (q (q (q (w 0x1a077c7b707ed 0x254a003c11f0006 0x12fc20740f98bee 0x3f632b85c10fae) (w 0x211a03bc00700ed 0x17d447d802f021e 0x274c2b4402f8c06 0x12c407e86190ca2)) (q (w 0xd041ef815d13fa 0x33e415587f481ff 0x3fe13280ff021f 0x1f7c4fa8a3d1609) (w 0x143c248845d0c52 0xf7c0ae841513fa 0x4f44f941178682 0x17ac40880fd160a))) (q (q (w 0x32d4228845308ba 0x3f608b8023004e 0x1c05e84dd01fe 0x10c1a7411784ca) (w 0x1402021c23f0ab2 0x1724111829f0556 0x984547411984ca 0x197c132811909ce)) (q (w 0x46657b861909ba 0x18a454e81e70fc9 0x17244d441218922 0x4f42b985f502ba) (w 0x187408c81210002 0x33c09d8af70cbe 0x137413280070846 0x43e132810e8233))))) (q (q (q (q (w 0x994092cd51151d 0x5740908000824f 0xcfc09380431052 0x33c08b81190682) (w 0x2a7208bc0070846 0x19c400381270086 0x7c208bc86d022e 0x250a08ccb050bea)) (q (w 0x3a44a98077022e 0x282c3134117800a 0x22ac26c89128243 0x2f426e80fe824f) (w 0x1dc4a140ff8ce2 0x3fe4a980ff0253 0x4c600384d91539 0x17d467a8263117d))) (q (q (w 0x9941a4805f0556 0xc0c4a980ff0262 0x244411a890880bf 0x259207fc90d024e) (w 0x3f40fe865f0b86 0x17d408c867109ba 0x28f43148491160a 0x46639f8a010e82)) (q (w 0x4644bd894d13b9 0x76407b83ab012a 0xac07f82dd05be 0x1244000813d0f4e) (w 0x2c1431386290ada 0xf4c64780210bea 0x80450086e3147a 0x1e1439e873f0e82)))) (q (q (q (w 0xa2c21180cf0466 0x6003804300ee 0x19c426e80fd0179 0x9940008c23184a) (w 0x10c18182ed00ee 0x21b44a9805f000e 0x31dc08b80e9000a 0x1e7c28f40018252)) (q (w 0x600080048043 0x1d0451e85f7005d 0x17dc00188c88057 0x17e5ef83cc805f) (w 0x21b2000c00104bd 0x19400086670062 0x99415582848063 0x17f40c683cc80ef))) (q (q (w 0x2d544fa4095911e 0x40c4a18a8f0c66 0x19459883070c6e 0x230205ec9f70e76) (w 0x28bc0a980330406 0x250a019c997113e 0x1c0198a8f0c66 0x159458c89a88067)) (q (w 0x28bc4b385ab0bfa 0x2fd2074c51311fa 0x1c043c885d70b62 0x54c64687430e8a) (w 0x2a3c11f854f1286 0x2f44fb803301d2 0x34ac248856d12a6 0x25418380150c6e)))))) (q (q (q (q (q (w 0xce00080651662 0xc401980530001 0x54c52d8aee8067 0x29c44cc89b11186) (w 0x195c2f884d10882 0x1f5c02b85910b2e 0x18dc6958491096e 0xc1c0328b31002a)) (q (w 0xc4019805304ca 0x164454e40318002 0xc1c31b8d2b0fae 0xce00a84b704ca) (w 0x1c01980430249 0x418380651662 0x2a72019cb6f04ca 0x43c2ec40538cca))) (q (q (w 0x99401980530086 0x2cc4003803116de 0x234443680650002 0xad448040018006) (w 0x17dc47e40318bee 0x14e2cf83f88067 0x51c00382b5136d 0xc60a380070062)) (q (w 0x33c4a9802b06a1 0xc45988147000e 0x3ea015c0650002 0xc6257842109ba) (w 0x15e0a380070569 0xc204ac001000a 0xc657c833f0686 0x1f5c2f7829b012d)))) (q (q (q (w 0x137457c81790062 0x2540328b3100a6 0x2a7400081010056 0x30c04581048063) (w 0x1aec01b805100d2 0xe1c3a587510daa 0x180c00585570a96 0x10ac1ea84e301b6)) (q (w 0x1bbc1a286e3147a 0x10c1a8873f0e82 0xac145803112a6 0x404d8147000e) (w 0x266c53e83508017 0xae02b8147000e 0xc60038b6d0001 0x40188a7d1285))) (q (q (w 0x23da005c00b0063 0x144201bc9010cce 0x199c4d6896b08ba 0x9940ce810c80a3) (w 0xac4ca88d90e92 0x2ec1d1803700a2 0x10ac27180db0c06 0x29f41a286e3147a)) (q (w 0x17d42fb873f0e82 0x254c02b800306a2 0x26c0a380070016 0x1ea2000cc770002) (w 0x401840078af6 0x5641d64001823e 0x235c64588d88017 0xc600088188057))))) (q (q (q (q (w 0xae00080030055 0x5fa01bca6911ed 0x1604592405185da 0xd2445c898f19ba) (w 0x322c0c240538002 0x349c01b405380a6 0x322c44c403791ea 0x1ef2034c89700af)) (q (w 0x4117408b8cda 0x9c40ca8c60812b 0x26e22a87b0812f 0x25e1388187012d) (w 0xae00080510055 0x263c4cd800914d1 0x321c53480948013 0xa4c5c640bd8cda))) (q (q (w 0x266c4c288bb1666 0x2a1c01b8001017a 0x1a431f80010056 0x25a015c00112a6) (w 0xc6411c8723141e 0x1a6c63440378636 0x323c0c381950126 0x2734500827104e6)) (q (w 0x225a034cc8d0e7e 0x1441768267144e 0x262a028c311150e 0x24e44b8c6d19da) (w 0x1fd422c841d0761 0x24c04bc0b10356 0x54c1a8873f1402 0x146002800100a2)))) (q (q (q (w 0x402880971171 0x1a601b806880a3 0x25bc40b893d11ae 0x209c01b40938002) (w 0x323446f894d12f6 0x209c034403795de 0x1a646f894d12f6 0xdc0348d090e7d)) (q (w 0xd6433581510922 0x24c22c841d0c0e 0xd6453f8150806f 0x1cfc5008459083a) (w 0xdc04a815306a2 0xac4a98051000a 0x32346b887228057 0x223c01588b0806f))) (q (q (w 0x14630880d28057 0x5600a84c71031 0x164c656826b083d 0x198c0a186110c6a) (w 0x24e3318a6880d3 0x116420e8b550365 0x54263863d00d2 0xc400086110cc6)) (q (w 0x2c9a00ac02b12a6 0x262c015c5810476 0x18fc2df8c6f14f6 0x544a980010572) (w 0x254c1238001131e 0x27b416d4069802a 0x322c44b40978cd6 0xac44c40bd8002)))))))) (q (q (q (q (q (q (w 0x228c04b889f017a 0x22c44a9801500d2 0x1a403d8a8e80d3 0x25200ac01512a6) (w 0x19ac636860708b2 0x21d2034c953153a 0x2c9203dc8731916 0x25e2c081470476)) (q (w 0x25c45c808b1175 0x51c0008053058a 0x18fc000807b0012 0x21fc01588608013) (w 0x2bbc501862c8057 0x148c45e40538b02 0x22cc67b856d0af6 0x445c82c50b76))) (q (q (w 0xda03dc4a500a6 0x32744ea873f0fbe 0x229c04c823d04e6 0x22d445787f700f6) (w 0x14c45484a500a6 0x6ac4c74037894a 0xfa42d6407b8002 0x1d7c1c583c70a56)) (q (w 0x116420e850912d6 0x238c1ed8099134a 0x1d14371879100f6 0x263c4628aef0e82) (w 0x13a40a9802b006e 0x254c03485cf0012 0x27da004c0150002 0x1164570402b8cc6)))) (q (q (q (w 0x142034c095006f 0x1a2028c59901ae 0x2600489530056 0x225c44f866b1719) (w 0x15a015c8a10002 0x1cfc500862d094a 0x225c015858104ee 0x217c44188a10002)) (q (w 0x2ff2015c0150012 0x225a02bc4011562 0xac4518001006e 0xbc4004c0091142) (w 0x14a015c00112a6 0x29ec4c58037894a 0x18fc4c7802b0cd6 0x443988b912a6))) (q (q (w 0x198c192402b802a 0x2444b828b0056 0x33da015c00112a6 0x16fc00440538af6) (w 0x22034ca8f12a6 0x264a9802b048e 0x228c44c8037113d 0x19ac004885f1106)) (q (w 0x254c03486630cda 0x94c0e64009802a 0xae1628070802b 0x464a980110061) (w 0x21b44fa80530e75 0x10454e80051286 0x234415c85bb0056 0x4415c808b18de))))) (q (q (q (q (w 0x254c01880090002 0x11ac4a140098006 0x260048a8e8023 0xae18c822b069d) (w 0xde13282a9053d 0x124408087db0119 0x14e5ef8a9c8083 0x1a639d83730a96)) (q (w 0x1a439d853d0799 0x9d43eb40418082 0x12d413280410142 0x29ac4a94041898a) (w 0x33e2020c0410162 0x9944a985d9055e 0x10620e804080e3 0x2c43bf8265003d))) (q (q (w 0x14c1e6401f8082 0x280431385f50b02 0x22c418787850e7e 0x20c4087813b100e) (w 0xdb4132801f004e 0xfc1578953177a 0x7e0588265050a 0x2b8a020c5870a35)) (q (w 0x2f4a029c4730b76 0x23639f807b9402 0x304005809101b5 0x13dc4418075037a) (w 0x994359879104c2 0x22fc45487e50fc6 0x180c2fa85f717a6 0x23464684a502a6)))) (q (q (q (w 0x1f2c65088a7116a 0x323410484a5061e 0x1ec3e4400b811a 0xb840f7810880f7) (w 0x27443c384170906 0x1acc37987a70d92 0x1f941f7812d0402 0x17dc5e9806f0fb2)) (q (w 0x17cc0a9800b0472 0x2346468209094a 0x1e1c3b681908017 0x272c36486ad160a) (w 0x1e9c27b80750ba6 0xfbc09686b30f22 0x2f4c03787e50fc6 0x12942f981530c06))) (q (q (w 0x7b40468c8d0412 0x2e25287cb0016 0xb2037ca290c6d 0x1e6454f402d846e) (w 0x2644000885c80eb 0x5341ab408d801e 0x1f6174807c8123 0x15a04ac12300d5)) (q (w 0x1604316405782a6 0x2863cd8164812f 0x147a05ec0510c0d 0x3062c481fb07b2) (w 0x22c2061c3cf02a1 0xc3fe40d3860a 0x3a62a58ca681af 0x12ac53787a309c9)))))) (q (q (q (q (w 0x2bf207bc1990936 0xb3430640fb8c22 0x161c56240fd88e6 0x40e0b8836881ff) (w 0x25a07fc0ff02c9 0x12340994105894a 0x436556868e8213 0x71c091821100d5)) (q (w 0x1c4c3a3834f0382 0x18d42b6851e80d7 0x154c0868bfa822f 0x2e00582408233) (w 0xda41b183330a09 0x48e07882de823f 0x10e2092c2c713fd 0x3192093c41d08b6))) (q (q (w 0x15ec31241298b02 0xd7c26b412d893e 0xcb4032891c8263 0x9a40688835054e) (w 0x16c01280230ace 0x346400806300c2 0x7c4a1824110d9 0xd1c00089710136)) (q (w 0x2b0c18782a9123a 0x2ffc3fc82a719f2 0x16c01380250046 0xb64400806300c2) (w 0x34641880d701a2 0x33e2099c7f901ad 0x35c4008bff0552 0x3444a3882c826f)))) (q (q (q (w 0x25c4049895a8277 0x16c03180610002 0x50650f8c8c8127 0x204411f855b00ae) (w 0x184405e8bad1052 0x44b887f50cc6 0x16c03180611586 0x30b426183ce80af)) (q (w 0x20a42d085c10c6a 0xc3c11f88b10cb2 0x1d041a88357018e 0x15c4108a1113aa) (w 0x25c4049894302a6 0xae456187f50002 0x1c43fe813b0576 0x18402d882d0cc6))) (q (q (w 0x184448e880100c6 0x62202bc0d112b6 0xa9c43687d3061e 0xb5c5ff803f0c06) (w 0x34440080250046 0xfe02b8601123a 0xfc3fc83dd0ff9 0x200401280230aa6)) (w 0x2dc1b100ae 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5704785945),(1,53),(2,2064508),(3,37783101282031964330000416),(4,9408974450673028759577),(5,4612231007312975994905),(6,6085386449600359341903236829511696),(7,8523808833),(8,136903762026592),(9,136902687924377),(10,1085468676877263014),(11,7),(13,1261042532360593428),(14,15237474508084322050083),(15,1148535015250239645),(16,15938473325626191806500),(21,1441187618577834029),(22,10920981453922304860198),(23,12215287929),(24,14227611673),(25,131953610137712),(26,9740205143287027277828),(27,869299193969549478),(29,7416419876731041923217),(31,35394590068505881265218030623836086326),(32,13134644787616005070884),(33,544997681681383465),(35,90673605782061409068417053),(36,103916399665180),(37,14563876984),(38,139100771754118),(39,104465887043737),(40,9408979020804116914389),(41,75264044945690459381112980),(42,37782732347126299540922406),(43,864765353946710070),(44,14942214005766452543494),(45,4320628670470691731911911592607785),(46,864796144299327633),(47,140203907399782),(50,1040449),(52,1148544913874296937),(53,589386341418315082868417090421604925800472),(55,76473782584188212280557632),(56,137451235876984),(57,1441214007528112169),(58,1896077572308312105),(59,100617462030484),(61,207266331238429),(62,1153060608667033787),(63,69218973125754597615665304),(67,1441214007528054831),(68,1878056576125411401),(69,1148554809278374072),(70,1144030863786180673),(72,1441205211434975261),(74,237708063920772435063622270985),(75,1711436585461579821),(77,140202833780934),(78,1026930674324283433),(79,8892235966570518880409),(80,14056981990751726837801),(81,139104396091436),(82,869290396399902854),(83,125357748953229),(84,92367097765989),(85,828761848849604761),(86,36573843402994765124673565),(92,869299743725060230),(95,206719461302345),(96,881503981245039526144649830436),(97,8634067138275356352716),(101,140204444229816),(102,100066162573463),(104,16912539702),(105,139100905971756),(107,1474695),(108,9297978736455878959163),(110,55617081717386495095152791),(111,8523251546599669833878),(114,136903761535060),(115,120960574455942),(116,544997684097228845),(119,126941380519149862096740397),(123,517282369375238859581071599976497635631110),(124,2031671),(125,1148557009912299708),(126,136903493427353),(127,4612149944720518651945),(129,77378373745326615895941265),(130,14020088508101597437981),(132,14966800539),(134,15385147564608570368041),(135,100617461751848),(137,563016480854909013),(138,855784546662424678),(139,7221171720673891239137219290103844),(140,563016480653156393),(142,8117414157133011845148),(143,633883637721715641268915404934),(144,563009331411796000),(145,1414164371814473757),(146,1153058408100176025),(147,120960574496916),(148,37783101295542764218720297),(149,972881985398972569),(150,14020088508101866299477),(152,10884146518071693852718),(153,824250001542791303),(155,12953116726),(160,1661881593176129561),(173,107598382910851808959569961),(178,13134644787066249257001),(180,88521223381088),(206,8523220020303370723478),(211,10847144912193109418018),(213,136903493329065),(214,959377232891158662),(215,100067236446375),(245,128655344099495),(256,3383611),(258,229256563826733),(261,10920972448372451778596),(265,141304358903904),(269,2080889),(270,59156690237917128825461407159616364585),(272,9445872513899808071776),(289,1441214007527841809),(292,563007134804385837),(294,1085464828318040198),(295,1085473624947933318),(299,1139510222869700636),(300,77378373745326615426236561),(303,180),(316,1387137825308483604),(323,103366240927802),(327,130855172620390),(330,111225344823623436009480237),(331,99516071190556),(338,68726255165485),(345,34714232175998011382568290275386300969195655241734),(362,74960485212607560323104916),(365,12080971816),(390,794791661212995920788770365481),(399,123315045777652445849600045),(400,117110136283164),(413,3449173),(414,68725986992148),(422,596756921190862108112477814918),(437,67),(440,1613958),(441,199),(442,1728646),(450,23576857594766550171230217),(455,1076457628526428294),(458,100616656707686),(481,1679494),(484,1794182),(485,1925254),(486,1884262),(491,4612194980716322824228),(496,1153054011731583152),(499,108863933456486),(501,118761551708308),(505,1008921229187940496),(506,79),(516,500914421643819637894367853433639535886352),(530,846777897163399252),(564,14497259668),(573,1121506820281933977),(578,15503769735),(583,828759099802067089),(588,139101174423733),(589,208915598630941),(598,12282306662),(613,900812293511520361),(615,100065759666200),(629,1491071),(632,7010587004609315938406),(633,1139547610761666747),(634,139103053717600),(642,869292046204256390),(646,76473708499928707739582492),(672,563005484932964397),(689,4612194982365254492201),(699,13134563722822712401961),(724,1135039063399366828),(727,17114816570),(729,34155881083312061513310249),(733,136903493492920),(748,16778674310),(789,109963377582152),(816,4464621025928092917792),(830,1157564200911765600),(832,1441205211435089949),(843,9445602264932320223377),(846,103915996815404),(851,15089787958356128956422),(854,14351918195407746891782),(855,3481897),(856,3514653),(857,3547417),(863,3219725),(866,14462598659850004201478),(872,68727597793384),(882,2292179711696774761222180664901661),(884,869298094457921684),(896,3481969),(898,563012082606710825),(902,3449129),(905,3547433),(906,3219755),(908,3416365),(911,3547437),(925,1867876),(931,3547457),(942,563007134804320297),(948,95668115996806),(953,141304224751742),(960,141304224292990),(962,1441187619047579689),(971,1878060425221546020),(972,3449189),(980,4612172457769041264672),(983,1130524467246309524),(993,9445732885816805687392),(994,139104932602037),(1003,1126028564334477490),(1005,68727597760604),(1015,4169428086949006385193),(1036,1736788),(1078,1277980),(1095,1490998),(1112,1409068),(1128,1474612),(1155,107598567364772951415431204),(1166,1572928),(1169,16845856894),(1180,111225344855152482161369129),(1185,1835104),(1193,2031736),(1197,2080894),(1217,13134568226422339772457),(1239,90673421170501635002310673),(1249,136903694655657),(1252,1121502422235496621),(1258,3449141),(1260,9445872513899807908021),(1262,2150158270771006118228631549427716),(1264,508963389520125997),(1266,3481957),(1267,23958298660),(1271,31434469602905265302405128),(1274,1638472),(1275,140754199945385),(1276,959366238378991769),(1277,117110270763161),(1280,3416445),(1288,169331569106985),(1291,140754200043701),(1292,140754200043689),(1296,169331569106989),(1302,4612194980717128228937),(1306,3547445),(1310,3449209),(1315,116010826244244),(1322,4612172460518827106333),(1328,1153061709319864508),(1332,140754200305877),(1335,2150158270771006118235229424582662),(1339,833265447134494760),(1340,14563876936),(1343,25503178877),(1344,959370087072440473),(1347,1523770),(1348,1139547609419489464),(1349,1153058407294894233),(1351,1376296),(1357,1153058408301600921),(1358,1966192),(1359,1603343596529229865),(1364,1876102),(1366,3416421),(1372,869295345141883030),(1374,869292046472691846),(1377,1245208),(1379,208915598712877),(1392,140204713124056),(1393,8412688192243150422164),(1410,206716306792489),(1413,486445391383273513),(1420,15973802185),(1422,89469292342050336423616548),(1424,9445872513898734166197),(1428,136905372475576),(1431,4612172442925231693872),(1432,16980598910),(1434,140204712804530),(1436,17181909145),(1443,66527433236516),(1445,140754200305865),(1451,13134590743870720876589),(1452,16711614617),(1455,3984965149814021595204),(1458,972892981521997977),(1463,1491065),(1474,13134568226422339739683),(1476,4464580493529634439197),(1482,7859159753297432559769),(1485,36574175475930882816450589),(1488,1715930838636208196),(1491,4612194984565888647216),(1495,563009332753702937),(1496,37782769240638638900453421),(1504,116011094679700),(1505,7969952814327913685140),(1512,13134590746619499847716),(1513,208915598680093),(1526,106115691405438),(1529,111225344855152483302449200),(1531,563009333223923780),(1535,12148170806),(1536,4464580493529634439193),(1541,99516339626068),(1560,27985420396),(1561,141303418986592),(1568,136902688022681),(1573,16711852216),(1591,140204444623032),(1596,9187437930889996583064),(1617,117111277412505),(1618,7010591510957521100953),(1622,75566497784037700925833396),(1623,6715371477258046119973),(1625,77077655090088882575163550),(1631,229256563884124),(1634,84628386370172851560062996),(1639,141303955857520),(1643,990910679573217414),(1650,141304358969440),(1651,102816686710932),(1654,208915598811181),(1664,828762948696850591),(1666,12148170810),(1681,9482743415871583944800),(1685,1153060609606656188),(1686,1148557009912176828),(1690,1080989268317118505),(1703,37782916796572980434305056),(1705,139100905971740),(1709,175934678769712),(1710,846777347407552660),(1711,117108257234972),(1719,8191300233512654979224),(1720,1441214009675620369),(1728,2031743),(1729,139103053717532)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2320383 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x18640080271945 0x132c03f80511051 0x2084030803f0ab2 0x256c01381b100b6) (w 0x35a01fc0d100ae 0xfe400803f021e 0x206400081330fd9 0x94011803f00a3)) (q (w 0x26a01fc91d1002 0xfc40e895b004e 0x2004012802300a2 0x99406b403f923a) (w 0x94011803f0546 0x4dc48e80651002 0x960b3886c8047 0x22c201fc30110d9))) (q (q (w 0x19a4590405185fa 0x16e5e0843880af 0x8a030c54b0bb5 0x9c24240238bfa) (w 0x9c01183cc804f 0x9e4e488b08047 0xf32031c5c30799 0x14dc1e640938a62)) (q (w 0x31e29983cc817b 0xf32068c5c90799 0x2c641e640d7963a 0x37e06f83cc821f) (w 0xf32099c34d0799 0x1a41e64137833a 0x4ee160825e80d3 0x256a0a1c4010ac5)))) (q (q (q (w 0xb04065414f801e 0x54611b85d68197 0x54e59a827d01f5 0x17640abc5f717fd) (w 0x39c0a9895302b3 0x15c48e80011032 0x8c308837504be 0xd8c19c8cb280af)) (q (w 0x99413d827d02de 0xf241e580b7016a 0x8c4ad86750786 0x2d64ad83730136) (w 0x2b0c000809b1031 0x256c05a891d06e6 0x256c2d785d88137 0x56205ac0230136))) (q (q (w 0x256c011825f0c22 0xf9c22b807e816f 0x17dc2fa888f00d2 0x206406783730c06) (w 0x29fc07340698002 0x1fe01180011032 0x22c40f5827f03fd 0x15b418f82a70542)) (q (w 0xb641888627111e 0x2ec04d80b50d4e 0x824187801b00da 0x36c06a8943044e) (w 0x2c24d835706a2 0x23c605886d028e 0x1d1c3598a0100fe 0xdac1e587d30f92))))) (q (q (q (q (w 0x406783f5002e 0x8c2f9800311a2 0x223c1f380be8017 0x1a42fb85f513ea) (w 0xdcc2f9895b0016 0x1acc66289f48017 0x39c3f2846f011e 0x250c2668bd30186)) (q (w 0xabc00f808b10da 0x188c1e183c90796 0x440c800311a2 0x2c007895b12a6) (w 0x31e44a940178046 0x33c00088190016 0x5c011837306ea 0x188c007895b0012))) (q (q (w 0x1c463c40098016 0x440c80cf06e6 0xdd400480050c22 0x8c300800f12b6) (w 0x2cc22c843a8017 0x256c0058057098e 0xdd41b88601001e 0x20640048005019e)) (q (w 0x2da005c0230002 0x1400589530be6 0x8c3b440098012 0x5e011824e8017) (w 0xf2200dc023071d 0x8c05c401f8046 0x1a601183c280af 0xf2a036c02306e9)))) (q (q (q (w 0x8c1b840718046 0x22e0118abc80ff 0x335a04dc0230499 0x8c28240b38046) (w 0x2de0118132816b 0x132052c0230149 0x8c0d6404d8046 0x2ee0118aa88173)) (q (w 0x16a2011c023023d 0x20400540bf83da 0x2061b18219025e 0xd9a061c0af024d) (w 0x6a406e40d580ae 0x36e16480a51572 0x5a06ec565018d 0x63c48340e782be))) (q (q (w 0x4be2548bb0823f 0x2882099c2c71501 0x99c4fc4147946a 0x35e38980d682a7) (w 0x24720acc47107d5 0x57e561815d8012 0x2ce20e84590165 0x2a2a0b3c14f1239)) (q (w 0x250a0b5c2cd0cde 0x29a44a1416d9696 0x18611f806082e3 0x250a0bcc6791285) (w 0x117c4a1416f82de 0x5fe33a894282f7 0x250a0c0c6871285 0x11e44a141838cce)))))) (q (q (q (q (q (w 0x61e2368942830b 0x250a0c4c4f91285 0x12ec4a1418d8982 0x65625e89428323) (w 0x250a0ccc4dd1285 0x13844a1419d89b6 0x68e27f8942833f 0x250a0d6c4111285)) (q (w 0x11dc4a141b3882a 0x6de22e8942836b 0x250a0dcc4611285 0x5d44a141bb88aa) (w 0x58e0b1894282eb 0x250a0b0c1611285 0x5cc4a1417782ee 0x6f6283894282e7))) (q (q (w 0x250a0e1c50b1285 0x13a41f941c58a1e 0x73e27484cc839b 0x1a420e8c4e90d15) (w 0xac401141d989d2 0x7762a6830c8047 0x17a20efc2c70c11 0x5ec30541ad835a)) (q (w 0x20c0de41e18582 0x3c48e40838386 0x31e1ca80c6837b 0x1620f1c3f50d59) (w 0xfd4362405987ea 0x7a61fa8a6e83cf 0xaca0f5c3f50709 0xfd44ee41ef87ea)))) (q (q (q (w 0x3de1fa80f683e3 0x1aa04ac3f50129 0x614306406b87ea 0x58c0bb800a83e7) (w 0x7e61828a6083eb 0x5615583950029 0x3ce07980f503e1 0x1f4a0f8c54f0eb9)) (q (w 0x2ab428c40d781ae 0xe5468080b683fb 0x161c31641ff84ca 0xf423880ec8407) (w 0x24e1b98092807b 0x18da052c24b0149 0x58400542078aca 0xe406a416182e6))) (q (q (w 0x5ce15b81cb01b6 0x12b20e5c26504bd 0xadc15042098bea 0x2d40e941cb8396) (w 0xadc0e580c501c2 0x15c1ae848e81c3 0x742070c2b701c2 0x38415b85cf0c1a)) (q (w 0x384667895281c3 0x19ec4a940e18412 0x254a070c20901c2 0x38610480e10302) (w 0x824070866f12a5 0x29605280da81c3 0x31414e86970015 0x2d41ad8ca4818b))))) (q (q (q (q (w 0x29401182b702e6 0x384062402381c2 0x352062c0230352 0x38415b80390392) (w 0x12a011c023014a 0x29401180eb0412 0x2a011c2b7018a 0x8c48e40a58072)) (q (w 0x3242fa80de818b 0x354025812a81ab 0x3562fa89528097 0x36e1b9806d16c9) (w 0x37e13285f5026d 0x19542fa8395051d 0x114c02580df11ca 0xc03280c900da))) (q (q (w 0x99409b404b818a 0x119c025895280cb 0x7a2025c37301b6 0xea062c0f501e2) (w 0xac41998057016a 0x15e67286068077 0x6b206dcaad17a1 0xe5401d40df9866)) (q (w 0x20604083608077 0xf605782c30079 0x26dc45189c311c5 0x5140aa81e681c3) (w 0x46008860a81d7 0xa02078c2ff1161 0x5343d440f597fe 0x127c312412b894a)))) (q (q (q (w 0x5562c085d6826f 0x140b9c18d10d9 0x1a400f81ce831b 0x181403f8bc2803f) (w 0x108c18180b1084a 0x4ec304401f803e 0x7e00f88b080d3 0x81a058c0bb0e75)) (q (w 0x15ec52a40bb8c26 0x1d407741ad8802 0x7262be893881df 0x183a0ccc19912b5) (w 0x22c20e5c1850302 0x95445841cf85ee 0x74e0f6830a83a3 0x22c20f3c2511161))) (q (q (w 0x7b42d541e98612 0x81e2cb88b083db 0x22c2045c08b1161 0x27c45840ab8156) (w 0x5600a88b0813f 0x6f20fcc1f91161 0x6f64ad81810c02 0x24740a7c601029d)) (q (w 0x856160891c8413 0xb1c10a81710119 0x1822046c1bd0c02 0x5ec02b808d037a) (w 0x23600f843880af 0x1a0b8c0091585 0x81c3eb4007847e 0x7e407d8d2d0966))))))) (q (q (q (q (q (q (w 0x3ee06986110cc6 0x2ca0bdc12502e1 0x15c07d817b003e 0x11cc069808c803f) (w 0x15c0578133024a 0x256c00f85ef02e2 0x7e48e8601001e 0x9c4ad85fb17fd)) (q (w 0x32c00f4027803e 0x28b44fa401f804e 0x7c0188ac2804f 0xb1c5ac4031923a) (w 0x73c14440318062 0x2062046c0310582 0x23c00f8057067a 0x82200fc005011a))) (q (q (w 0x7e00f867b0cc6 0x7e00f8a170061 0x2d945b7403181f2 0x254c1b9806d08ca) (w 0x2364fa8057803e 0x14f42a580151539 0x57c09d8c6e802b 0x2124000895e811f)) (q (w 0x213c24f8bf68167 0x44c740cb90b6 0x2ce404740f990b6 0x3ee0a7808f8cd6) (w 0x3ee07d8b291239 0x3ea092c9f704bd 0x23c30081670276 0x3ee2c38cbe811f)))) (q (q (q (w 0x18dc598808f1b01 0x254a051c0a301a6 0x614570413b811e 0x59e0458364829f) (w 0x15dc5c28131034d 0x1c4c556802d0416 0x15f40c787d30f92 0x5ee0c081e08263)) (q (w 0x21b20d3c55b17e5 0x62c023416f82de 0x16040d34047846e 0x614544418b846e) (w 0x6460c8886c830b 0x21b20d3c2cf03e5 0x23c54e405180a2 0x23c07e81d8837b))) (q (q (w 0x76630388190c46 0x8240ec81811535 0x19ec00240e581ca 0x2a24072800483b3) (w 0x3c48e82cd08e6 0x39640c895b0c02 0x31044b585b301c1 0x7c136860108ce)) (q (w 0x29e4163860c81c3 0x24740e580e1145a 0x386300800f058e 0x97a0b4c16910d9) (w 0x2c4072895b01c2 0x2ce433d891c8163 0x256c300800f0162 0x5b2058c08f153a))))) (q (q (q (q (w 0x10740ac40e182f2 0x5660de88a081cb 0x23c1b980d500bd 0xbec12f405f8436) (w 0xb7c0eb80c481ab 0x17c4a940c585ba 0x32bc5a3405f811e 0x3e4498416d9192)) (q (w 0x25a42aa89a281f3 0x21b20bccd35011e 0x77404840ab8156 0x1cfc1a740918466) (w 0x23fa0e5c233021a 0x9e20ebc92f165e 0x17b414f41dd8132 0x7e6109895a83c3))) (q (q (w 0x1ed20a7c14f12b5 0x15f414a854d0f2e 0xdc04082a0840f 0x3ca01bc2a904ca) (w 0x206083810b008a 0x2532079c18312b5 0x215a083c951011e 0x256a085c859011e)) (q (w 0x4ec4d84183833a 0x20ac0478826833b 0x48e18a81228413 0x82e4b4808f12cd) (w 0x612109c05f1539 0x17dc4504185859a 0x27604e8178842b 0x2c20bcc01f12a5)))) (q (q (q (w 0x96c06f40b182d6 0x5ae15581fe81bf 0x5420e4c54f0391 0x19bc4ad41518ab2) (w 0x85e332895a83ff 0x256a10cc67312b5 0xcd44ad406380c6 0x346068895a8437)) (q (w 0x256a10fc34312b5 0xcdc4ad42238682 0x8ae19c895a8453 0x256a116cce512b5) (w 0x67c4ad417f82fe 0x8be32f895a833f 0x256a118c65912b5 0x195c4ad42358cb6))) (q (q (w 0x8f617c886c8473 0x21b2088c11110d9 0x1a7443641e983d2 0x46e08d886c8483) (w 0x10fa080c10103a5 0x56a0e9cd5f0322 0x11320adc19313ce 0x91620e81bb0332)) (q (w 0x8d2049c0630125 0x8a400542478436 0x8f41b4400b8456 0x2bc234416f82de) (w 0x17dc4db424b830e 0x93e0cc8238849b 0x263c2a8837b16bd 0x4ea128c96b134a)))))) (q (q (q (q (q (w 0x332129c0630bea 0x8bc09a815f0436 0x66422584530372 0x94c03680cd86e6) (w 0x17ac066413583f2 0x4ec2f98134819b 0x94e4ea8270826b 0x2b8a12ac54b1539)) (q (w 0x5fc1b3425d88b6 0x18c11842618436 0x36606c891684c7 0x216a05fc135017d) (w 0x12c48042698012 0x85c051426b8bee 0x9be03185e68147 0xa7a139c7730c6d))) (q (q (w 0x2745c442238446 0x2a2213ac471030e 0x62633d82390312 0x4263e181090235) (w 0xda08dc17704b1 0xec08a40378436 0xda411580168077 0xafc11e802506c6)) (q (w 0x5c08140258432 0xd940cf808a802f 0x324122408b846a 0x7840cc82468193) (w 0x5fc15881f50352 0x1c1454741038436 0x78609d8a9d0e76 0x71c0e081a103d5)))) (q (q (q (w 0x7ce16381f28343 0x1ae3a3806b06ad 0x2344122c1f312a5 0x154c36841e183c2) (w 0x78454e873b0af6 0x35744434247826a 0x96614b8241042a 0xb6a10ac215110d)) (q (w 0x784123860104b2 0x326064802e848f 0x8cc035879f0081 0x91c0548a8f031e) (w 0x1cec067891d03c2 0x180c10287c88083 0x5cc0f486388153 0x26cc33e8b3103c3))) (q (q (w 0xd5c108809483d3 0x1d040e381c100e6 0x8fc39689d50d5e 0x153c0c980cf1422) (w 0x6340cc81c280e7 0x7a4039891c812b 0x1cec0bc88d10276 0x3cc0f0418d8082)) (q (w 0x63445181939662 0xdec08b418d8082 0x19f41058b3102e6 0x1ac039879f1366) (w 0x1ae119818f019e 0x5cc039cd530c71 0x7cc4db8b3101e6 0x3844d840cf91a2))))) (q (q (q (q (w 0x14079809481c3 0x33c0b4806b036a 0x3844d9406b8e76 0x25639d809d0a9e) (w 0x26cc0a3857d0041 0x15b40ad4021831e 0xddc01080f30442 0x357c0c381d30f5e)) (q (w 0x25403588190322 0x33c39d813b031a 0x2282010c91d0082 0x10401088a3029e) (w 0xfec2d880608043 0x1860cc81c5049e 0x1ae02081930009 0x180412681310c05))) (q (q (w 0x17d439d855301de 0x8402089311366 0x16c4127409580d6 0x154c54e891d01de) (w 0x25459880f30e76 0x25602f806b0042 0x2a7403980e91109 0x2cc4079805f02e6)) (q (w 0x8403580951146 0x860af873b0082 0x10630185f70261 0x348a035c5530fb5) (w 0x25611688d10e0a 0x704060811f0811 0x1c2c3da871f0f32 0x52c09f87e50fbe)))) (q (q (q (w 0x153c003809701f6 0x161c119818f0952 0x1ae254806a812f 0x1cec40c8021048a) (w 0x91412f409d84be 0x8d449180d88183 0x664021830f009e 0x1d0c38080608087)) (q (w 0xc3c112834f02c2 0x10c5988239046a 0x1cec11f81990372 0x247404e80c10426) (w 0x25c4db404384be 0x12030c1f302f2 0x7e454e806100d6 0x2474010804301e6))) (q (q (w 0x2b0c12f873b1032 0x10e48e88190002 0x1e640eb821d03ed 0x1f943ef82ad0e3e) (w 0x16407b80ed0e2e 0x4f409f82110052 0x90c1ab802d038e 0x72c086873f0e16)) (q (w 0x5e44a8882b031e 0x15ec46881f3015e 0x61c2a7823f0e0a 0x4ec30389b08053) (w 0x9140148187012a 0x10c48e80210e76 0xa606480428043 0x27ec5b740598042)))))))) (q (q (q (q (q (q (q (w 0x86021802100b2 0x7cc4db84f50185 0xa4021802104be 0x24740b880430496) (w 0x6a41114021951e 0x10e16180aa8053 0x2a7202cc1a712a5 0x1640104061826a)) (q (w 0x2560de895280d7 0x15441bd8ba10c4d 0x16456140978b0e 0xb0c07a40598002) (w 0x2dbc02c409d81a6 0x12c010891d1032 0x247440c80011586 0x1ac0af40218042))) (q (q (w 0x1ae004885880b3 0x82060c24b0041 0x2b0c06080590192 0x16603180c68043) (w 0x8648e80090041 0x223a060c17904bd 0x1a2063c23d006e 0x1a64a9802102fe)) (q (w 0x24a064c1cf006d 0x76c06240cf8bea 0x1cd438d82dd008e 0x97a023c18f04a6) (w 0x5fc0348b6f0192 0x7c403040698042 0x24a030c0690e76 0x18454740698a7a)))) (q (q (q (w 0x5fc0924061800a 0x316010806112a6 0xd8c1b081630035 0x38615e802e8037) (w 0x86c00580510236 0x840bf8061018a 0x3b612488d080a3 0x3b2079c54b057a)) (q (w 0x2d42a580f302de 0x37c5d889f481db 0x124405f81911032 0x2a7403481b30f86) (w 0x5fc39d805101da 0x5dc030822b018a 0x1460cc80210016 0x17542d880cd0471))) (q (q (w 0xfec31687e10e02 0x20e04181c50922 0x38408d81cf04bd 0x86c062806102fe) (w 0x212205fc0210016 0x6ec40c8baf025e 0x152c04181b9036e 0x2c0bb80c502fe)) (q (w 0x1cec2c381990042 0x2a72028c051017e 0x3140288083819e 0x55461887b480a3) (w 0x2d40cf822f0b62 0x5fc1b3822703ce 0x152c02880610042 0x2d639d857b018a))))) (q (q (q (q (w 0x66411785f501a1 0x5fc07080b503ea 0x14406280610042 0x2a72028c0c50106) (w 0x40c130825b016a 0x18401080510562 0x1a454e4051800a 0x1440c2895280c3)) (q (w 0xb044a940698042 0x1cea041c02104be 0xafc01740b584aa 0x35ba017c0830042) (w 0xbc1b9819900da 0x22a017c0210456 0x2cc4010817f01e2 0x34ac0f6406d80a2))) (q (q (w 0x1a203ec0bb00fa 0x15940f640838bee 0x1b4041816c8117 0x1a402f80b502ea) (w 0x1a601082bf005e 0x5fc0cf81a302cd 0xbc0788639046a 0x144010817f1662)) (q (w 0x1bc2b28cac80db 0x22c4ec406f85a6 0x18e40ca807d00de 0x142037c05f0692) (w 0x1bc03ec02101aa 0x2cc401780690462 0x1b4028802102fe 0x34ac04540698306)))) (q (q (q (w 0xbc034823480db 0x144598802102fe 0x1a60368636805f 0x8401782a904bd) (w 0xbc15e825e805f 0x1a40c4402f8042 0x2cc4010817f0c72 0x1b6017805100be)) (q (w 0x2342037c1730211 0x254441589b1008e 0x11e39d8a871142 0x11c05a85f702d9) (w 0x19c10d830f00be 0x1e403781d100da 0x5dc0178369010a 0x5fc0288bed0016))) (q (q (w 0x68c31c40478042 0x5fc1b1801b045e 0x1c40f6401b9662 0xda469581d100cf) (w 0x2c023817713b2 0x2cc4010817f0036 0x1f4017805100be 0x46c005801a808f)) (q (w 0xbc02380d502fe 0x7ea00dc02100a2 0x71c38f821103d6 0x1f940a283ff005a) (w 0x1c09581290e16 0x127c08681cb0406 0x1e0c7857d0a9e 0x180c3e48a01026d)))))) (q (q (q (q (q (w 0x1c2bd81790043 0x44a003c23f0a9e 0x310407c402f8aa6 0x2a742d9800712d6) (w 0x20640478a8f003e 0x99c02482e2808f 0x75454380499246 0x1c7c1a781f7061e)) (q (w 0x2cbc09587e50e8e 0x8cc0c785870406 0x23fa018c49f0062 0x6c0028031005e) (w 0x11c10a873b1032 0x97c48e873b0036 0x6fc1c081ea8063 0x83414f819b084e))) (q (q (w 0xd3c0fd81f7061e 0x1d1c38f87130676 0x1f943ef82ad028a 0x80c085812b1a9e) (w 0x99424f80070b0e 0x1e0bc818f0466 0x2a742d98c4112d5 0x1c07c89b7011e)) (q (w 0x1cec00188d102f2 0xc448e88190036 0x1a04187804e800f 0x180c3e987470156) (w 0xa7a023c2ad0aa6 0x63c0e0819b1ab6 0x3e415680470466 0x1f4c3a38713005e)))) (q (q (q (w 0x97c2a982650c06 0x206400d873b000e 0x1e5478031123a 0x7dc18781d50091) (w 0x1f943a3871f0f0a 0x161c095818f158e 0x81c477402f8466 0x75c0478c4111fa)) (q (w 0x161c0178a87165e 0xbe0bc8233031e 0x29c08e80e30155 0x2f0402d843d08e2) (w 0x23ba018c241015e 0x28f458285f700ae 0xc424886290fbe 0x23ba023c73b0232))) (q (q (w 0x28f458285f701ca 0x11c25286290fbe 0x2bc00d873b005e 0xbe12f891d000e) (w 0x1c4c18d81a103f5 0x1f940e583ff0e3e 0x2b1c2a78ba70256 0x42c119818f0b0e)) (q (w 0xbc41f84cf02f2 0x97c48e801b0e76 0xbc4fd8006805f 0x2a3c0028ac304be) (w 0x2fcc046400782ba 0xbe11f85530ada 0x18ec24880890119 0x1f3c38080d3005e))))) (q (q (q (q (w 0x2a7448e86030f92 0x97c0bc85530146 0x1cec00d80071662 0xb52017c91d02e2) (w 0x7c6c183210062 0x1984046401f81a6 0x34c31c80318922 0x18c413a805a808f)) (q (w 0x2bc11f814d008e 0xc431d404781a6 0x53459880d3008e 0x7c0bc8ac30036) (w 0x2474017881904be 0x3574019401f800e 0x34c00f8857015e 0x206412f81790146))) (q (q (w 0x43a00fc007005e 0x77c4b488ff0fde 0x2b0c6a982971aba 0x354c598873b00d2) (w 0x36c39f402f8b9e 0x63c1198311069e 0x23fc14b82870afa 0xbc3b988590a1a)) (q (w 0x7c39d88190b66 0x1c12f8d5304da 0x2162017c91d0036 0x360c03987730186) (w 0x1c12f8b31005e 0x1040774007812a 0x35a017c5530bea 0x2a7430185f500c6)))) (q (q (q (w 0x8cc003802f0aa6 0x1cec00f818f123a 0x78c09181e4800f 0xd435b86b50e2a) (w 0x83c2b0804502fa 0x7dc0fd802d0bae 0x1c643868701135e 0x1d043a180190402)) (q (w 0x2444f7873d0e7e 0x5340c7823306ae 0x254a00cc57d0a9e 0x64003402d8c12) (w 0x6c00f873b123a 0x154c0564019812a 0x247400f80070032 0x2a3c0ae801b0e76))) (q (q (w 0x660108818800f 0x7e0d6804311a1 0x17dc02580b911dd 0x152c2bd8019003e) (w 0x1dc267401f8006 0x7c56140218642 0x6c003873b0182 0x27c315401f923a)) (q (w 0x1ec301402f899e 0x154400a802e8063 0x2a7440c825f0226 0x12943164015812a) (w 0xc4021825e805f 0xc010883c8067 0x5404a80310066 0xc03080948007))))))) (q (q (q (q (q (q (w 0x1c00d873b003e 0xe48e8009000a 0x30200acb3104e5 0x27412f401f8bee) (w 0x2441f402182e2 0x1c00f80208067 0x1ed2001c91d0006 0x15341bd829503fa)) (q (w 0x15f423d802712d6 0x6c00389530e76 0x206412f891d0006 0x1240ea800c803f) (w 0xc3c54383810d7e 0xd5c59780cb01d6 0x1c7c0438d71069e 0x1fac09b87e50e8e))) (q (q (w 0x2064000801f10b6 0x8ec39d857d0036 0x612f891d0006 0x14a006c13312a5) (w 0x254c00fc321148e 0x400381b114ee 0x6ac035402184be 0x247400380010042)) (q (w 0x1dc477400184be 0x2402013ca2d0043 0x7c40c802700ee 0x6c39d82970026) (w 0x1c0008953058a 0x648e817104be 0x252009c29704b9 0xc4409040018002)))) (q (q (q (w 0x152c2be8018803f 0x291c0094019800a 0x9e14b82c30027 0x10e45ff81111729) (w 0x9c01ac03d08e2 0xa5c1618a470bee 0x1c07488d10032 0x6c00080030e76)) (q (w 0x8ec6008ac28033 0x6c00c891d0a96 0x6639d80010006 0x17d4031810f13e9) (w 0x4c40c4027812e 0x97c14b82c3004e 0xc0008019153a 0x2e52009c0070e76))) (q (q (w 0x49c00f81111a0a 0x161c009803d027a 0xa5c16180271032 0x6454e891d04be) (w 0x1c39d80030002 0x7c01a8012803f 0xa5c0138819148e 0x6454e825f0586)) (q (w 0x1c39d80030002 0xac0f74013800a 0x1d043ef84a3092a 0x21143f589d50a82) (w 0x2646880091442 0x2401985f500b1 0x206404b80b28013 0x842a880a8803f))))) (q (q (q (q (w 0x43a00fc01f0642 0x7c010c5f500c6 0x4c13480090bee 0x400c8a9d123a) (w 0xc003801b0e76 0x1c12b825e8003 0x87c05b40018002 0x40af400984c6)) (q (w 0x4e2a58b9a8003 0x27da00cc47b12a5 0x97c00389530ee6 0x9e2a686e4803f) (w 0x6612f8019000d 0xae2118d4f01f1 0x20644a982c50b75 0x2542be823b0056))) (q (q (w 0xc003873b0032 0x97c000801b029a 0x54c0804019803e 0x25aa006c819001a) (w 0x8ec2be80270256 0x50414a400d801a 0x4ac11d885b12d6 0x2542be823b001a)) (q (w 0x1c39d801f0032 0x97c00080030036 0x660108a9c801b 0x3200fc58704d5) (w 0x400180130032 0x6600d800d0e76 0x73401c800900b9 0x4e404d826f07c2)))) (q (q (q (w 0x18c1318239009a 0xb0c59882170bea 0x94404b89f48013 0x97c00680190012) (w 0x108c39d80070006 0x86000801b0942 0x1a040178ce701b1 0x1f4c3e487471402)) (q (w 0x2bc4fa85510c06 0x2401088190586 0x412f800d0032 0x8639d801b000e) (w 0x13c4014821f0149 0x9e161826502d6 0x17d4013801f0041 0x97c00180070012))) (q (q (w 0x6400d800d0e76 0x340098a9d02be 0x4001801b0e76 0xfa40334001923a) (w 0x2cc44ec8b210007 0x254a003c0010f02 0x2600085f50162 0x2e11580170015)) (q (w 0x223a006c4a501fd 0x28b447a40138dd2 0x254c477890101fa 0xd840738362802f) (w 0xafc3c080070016 0x1e12f800105f6 0x2a7401185fd002d 0x400480070276)))))) (q (q (q (q (q (w 0x17d4547873b0036 0x40ff81de8017 0x26c40068024802f 0x5943cc87b70316) (w 0x5c2fa8969136e 0x2412f80070016 0x1e39d80010036 0x44a981ff1431)) (q (w 0x65c13888d08013 0x5645ab879f146a 0x26468873b0012 0x2c2a005c9e10339) (w 0xfc00580150ada 0x400488d10e76 0x27945ab819c8017 0x3642c81dd0e5a))) (q (q (w 0x2a1c248801d0101 0x15b42c484f30c6a 0x1ac44f285771306 0x264393872f0e5a) (w 0x41c10481dd0292 0x23c468853f10ae 0x28d40ee8ac2802b 0x3400a8b570f3e)) (q (w 0x1cec3c08b310016 0x234400380010036 0x9244db40078012 0x9244d9400b8a7e) (w 0x14fc00589e1011e 0x1cec4688009000e 0x4ec03340078bea 0x2cc417d8d2b13b2)))) (q (q (q (w 0x17d400080070f02 0x2e0ff89528013 0x2c54782bd0059 0x5650b89b6801b) (w 0xdc44781a500aa 0x3454e8237047a 0x400380090276 0x28408240178e76)) (q (w 0x3454e8017002a 0x400380090276 0x33b200bc73b0036 0x26c40b287990fbe) (w 0x3400b81ff136e 0x1c000873b0276 0x24c003c5f50012 0x1040a84009953a))) (q (q (w 0x154c2c380750f6e 0x5e4fb8952801b 0x2764590805f0005 0x97c00087811662) (w 0x97c00b8a8e8007 0x452005c0010016 0x2dbc00540178436 0x4003825f002e)) (q (w 0x6bc06e400b951e 0x7fc3c089b6802f 0x8c411480168033 0x34ac034803703da) (w 0x459889d905f6 0x2c0d8825f000e 0x6400a80090b9e 0x2a00ac25f0002))))) (q (q (q (q (w 0x2400a873b03e2 0x340018004802b 0x5439d80070012 0x1e0bc80038016) (w 0x1c3c080c916dd 0x97c00280010006 0x2610c8a9c800f 0x2a3a005c0030181)) (q (w 0x55c140400d857a 0x97c0e7800b001a 0x2a006c0010006 0x2406340158bee) (w 0x26000825f002a 0x2804190812d1031 0x4c2a986030f92 0x97c0e780090bee))) (q (q (w 0x1cec00380010006 0x600d800b001a 0x2c00085530061 0x1cec00d8007001a) (w 0x27da001c5f30003 0x1f1448e400783b2 0x254c0028001001e 0x17ec000400584be)) (q (w 0x1cec15288d08013 0x362fc80008017 0x2a3c006803b09d5 0x14007891d0016) (w 0x1439d81f10002 0x1c48e40058426 0x97c5478953001e 0x6044fb40078002)))) (q (q (q (w 0xe5422480bc8017 0x23bc2fc860d00ca 0x247416080050012 0x97c5478953001e) (w 0x28b440c400d8002 0x1cec1098007001a 0x3c48e82c11896 0x2c000825f12a6)) (q (w 0x3c48e825f151e 0x27d2003c9530002 0x1264477400b800a 0x97c004800512d6) (w 0x16000800f123a 0x7243da8aad153d 0x1cec00380050802 0x5ec12f40058426))) (q (q (w 0x3c48e8953000a 0x50c00540058002 0x84c39d80070a9e 0x1c140024009800a) (w 0x3600382130e76 0x4440c83d70015 0x60400688d10582 0x1c0c780050012)) (w 0x4007891d12a6 0x42f9873b0426 0x1fc29380030182 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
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
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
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
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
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
  intro h28 h30 h44 h58 h59 h64 h66 h73 h81 h82 h107 h113 h116 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2320383 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3906,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1128 u82 82),Z2028,Z3052⟩,⟨⟨(R u71 Z368 71),Z3979,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1336 u82 82) u122 122),(R u37 Z2285 37),Z3306⟩,⟨⟨Z652,Z4048,Z652,Z652⟩,Z1542,Z2472,Z3485⟩,⟨⟨Z865,Z4130,Z865,Z865⟩,Z1729,Z2768,Z3742⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3928,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1172 71),(R u121 (R u107 Z2102 107) 121),(R u121 Z3150 121)⟩,⟨⟨Z456,Z3996,Z456,Z456⟩,(R Z1390 u123 123),Z2342,Z3325⟩,⟨⟨(R u7 Z710 7),Z4068,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1563,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3540⟩,⟨⟨Z922,Z4154,Z922,Z922⟩,Z1831,Z2794,Z3784⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3944,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1201,(R u107 Z2197 107),(R u59 Z3228 59)⟩,⟨⟨Z499,Z4013,Z499,Z499⟩,Z1433,Z2371,Z3380⟩,⟨⟨Z764,Z4089,Z764,Z764⟩,Z1597,Z2652,Z3616⟩,⟨(R Z992 u28 28),(R u37 (R Z1888 u5 5) 37),Z2834,Z3853⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3961,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1229,(R u107 Z2256 107),(R Z3263 u123 123)⟩,⟨⟨Z581,Z4031,Z581,Z581⟩,(R (R (R Z1472 u25 25) u30 30) u61 61),Z2418,Z3433⟩,⟨⟨Z791,Z4107,Z791,Z791⟩,Z1654,(R u37 Z2716 37),Z3660⟩,⟨(R Z1047 u5 5),(R u101 Z1934 101),(R Z2907 u116 116),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3912,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u7 Z1137 7),Z2033,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨(R u1 Z392 1),Z3983,(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R Z1340 u82 82) u122 122),(R u101 Z2310 101),Z3310⟩,⟨⟨(R Z676 u30 30),Z4053,(R Z676 u30 30),(R Z676 u30 30)⟩,Z1546,Z2483,Z3506⟩,⟨⟨Z873,Z4135,Z873,Z873⟩,Z1737,Z2772,Z3756⟩⟩,⟨⟨⟨Z141,Z3932,Z141,Z141⟩,Z1183,(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64)⟩,⟨⟨Z465,Z4000,Z465,Z465⟩,Z1421,Z2348,Z3331⟩,⟨⟨(R u7 Z722 7),Z4073,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1578,(R (R (R Z2592 u82 82) u113 113) u122 122),Z3564⟩,⟨⟨Z948,Z4158,Z948,Z948⟩,(R Z1843 u44 44),Z2801,Z3813⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3948,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1210,(R u107 Z2205 107),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u107 Z529 107),Z4017,(R u107 Z529 107),(R u107 Z529 107)⟩,Z1437,Z2376,Z3386⟩,⟨⟨Z771,Z4093,Z771,Z771⟩,Z1606,Z2657,Z3620⟩,⟨Z1002,(R u101 Z1898 101),Z2850,Z3859⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3965,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u121 Z1274 121),Z2260,Z3294⟩,⟨⟨Z595,Z4035,Z595,Z595⟩,Z1530,Z2435,Z3439⟩,⟨⟨Z797,Z4111,Z797,Z797⟩,Z1658,(R u101 Z2740 101),Z3668⟩,⟨(R (R Z1072 u69 69) u81 81),(R u101 Z1939 101),(R Z2911 u116 116),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3916,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u7 Z1146 7),Z2054,(R u121 Z3132 121)⟩,⟨⟨Z441,Z3987,Z441,Z441⟩,(R u59 Z1360 59),Z2329,Z3314⟩,⟨⟨Z694,Z4060,Z694,Z694⟩,Z1554,Z2487,Z3514⟩,⟨⟨Z878,Z4139,Z878,Z878⟩,(R Z1761 u66 66),Z2781,Z3762⟩⟩,⟨⟨⟨Z160,Z3936,Z160,Z160⟩,Z1191,Z2154,Z3198⟩,⟨⟨Z485,Z4004,Z485,Z485⟩,Z1425,Z2359,Z3337⟩,⟨⟨(R u71 Z742 71),Z4077,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1584,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3570⟩,⟨⟨Z970,Z4162,Z970,Z970⟩,Z1866,Z2806,Z3824⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3953,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1219,(R (R u107 Z2221 107) u123 123),Z3252⟩,⟨⟨Z557,Z4021,Z557,Z557⟩,Z1441,Z2382,Z3412⟩,⟨⟨Z776,Z4097,Z776,Z776⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2661,Z3641⟩,⟨(R Z1021 u116 116),(R u37 Z1906 37),Z2872,Z3863⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3969,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z2264,Z3298⟩,⟨⟨Z602,Z4039,Z602,Z602⟩,Z1534,(R (R Z2458 u44 44) u64 64),Z3456⟩,⟨⟨Z801,Z4115,Z801,Z801⟩,(R u101 (R u65 Z1692 65) 101),Z2755,Z3696⟩,⟨Z1083,(R u37 (R u7 Z1974 7) 37),(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3922,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1161 71),Z2060,(R u121 Z3142 121)⟩,⟨⟨Z452,Z3992,Z452,Z452⟩,Z1375,Z2336,Z3319⟩,⟨⟨Z701,Z4064,Z701,Z701⟩,Z1558,(R (R Z2562 u49 49) u58 58),Z3528⟩,⟨⟨Z889,Z4150,Z889,Z889⟩,(R u107 Z1799 107),Z2790,Z3778⟩⟩,⟨⟨⟨Z184,Z3940,Z184,Z184⟩,Z1196,(R Z2166 u122 122),(R Z3207 u122 122)⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z4008,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,Z1429,Z2367,Z3353⟩,⟨⟨(R u71 Z751 71),Z4083,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1589,(R (R Z2645 u116 116) u123 123),Z3611⟩,⟨⟨Z983,Z4166,Z983,Z983⟩,(R u37 Z1875 37),Z2813,Z3829⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3957,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1225,(R u107 Z2252 107),(R Z3259 u123 123)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4027,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1447,(R u107 Z2409 107),Z3425⟩,⟨⟨Z782,Z4101,Z782,Z782⟩,Z1633,Z2665,Z3653⟩,⟨Z1028,(R u37 Z1912 37),(R Z2883 u64 64),Z3873⟩⟩,⟨⟨⟨(R u71 Z363 71),Z3975,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2268,Z3302⟩,⟨⟨Z628,Z4044,Z628,Z628⟩,Z1538,Z2462,Z3475⟩,⟨⟨(R u1 Z814 1),Z4122,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1724,Z2762,Z3712⟩,⟨(R Z1100 u30 30),(R u101 (R u71 Z2000 71) 101),(R u59 (R u57 Z3010 57) 59),Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3908,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1129,Z2029,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 Z369 71),Z3980,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1337 u122 122),(R u37 Z2291 37),Z3307⟩,⟨⟨Z661,Z4049,Z661,Z661⟩,Z1543,Z2473,Z3491⟩,⟨⟨Z866,Z4131,Z866,Z866⟩,Z1732,Z2769,Z3750⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3929,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1174 71),Z2117,Z3158⟩,⟨⟨Z459,Z3997,Z459,Z459⟩,(R Z1391 u123 123),Z2343,Z3326⟩,⟨⟨(R u7 Z713 7),Z4069,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1564,(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3545⟩,⟨⟨Z924,Z4155,Z924,Z924⟩,Z1834,Z2796,Z3801⟩⟩,⟨⟨⟨Z261,Z3945,Z261,Z261⟩,Z1202,(R u107 Z2198 107),(R u59 Z3229 59)⟩,⟨⟨(R Z519 u43 43),Z4014,(R Z519 u43 43),(R Z519 u43 43)⟩,Z1434,Z2372,Z3382⟩,⟨⟨Z765,Z4090,Z765,Z765⟩,Z1598,Z2653,Z3617⟩,⟨(R Z994 u28 28),(R u101 Z1890 101),Z2837,Z3854⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3962,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1232,(R u107 Z2257 107),Z3291⟩,⟨⟨Z591,Z4032,Z591,Z591⟩,Z1495,(R u107 Z2420 107),Z3434⟩,⟨⟨Z794,Z4108,Z794,Z794⟩,Z1655,(R (R Z2722 u49 49) u61 61),Z3661⟩,⟨(R Z1048 u5 5),(R u101 Z1936 101),(R Z2908 u116 116),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3913,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u7 Z1139 7),Z2034,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u1 Z398 1),Z3984,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1341,(R u101 Z2311 101),Z3311⟩,⟨⟨(R Z678 u30 30),Z4055,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1550,Z2484,Z3509⟩,⟨⟨Z875,Z4136,Z875,Z875⟩,Z1752,Z2773,Z3757⟩⟩,⟨⟨⟨Z155,Z3933,Z155,Z155⟩,Z1184,(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R (R Z3183 u30 30) u58 58) u61 61)⟩,⟨⟨Z478,Z4001,Z478,Z478⟩,Z1422,Z2349,Z3333⟩,⟨⟨(R u7 Z723 7),Z4074,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1579,(R (R (R Z2593 u82 82) u116 116) u122 122),Z3566⟩,⟨⟨Z952,Z4159,Z952,Z952⟩,(R Z1844 u44 44),Z2802,Z3816⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3949,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1213,(R (R u107 Z2217 107) u123 123),Z3245⟩,⟨⟨(R u107 Z538 107),Z4018,(R u107 Z538 107),(R u107 Z538 107)⟩,Z1438,Z2378,Z3388⟩,⟨⟨Z772,Z4094,Z772,Z772⟩,Z1614,Z2658,Z3632⟩,⟨(R Z1017 u82 82),(R u101 Z1899 101),Z2855,Z3860⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3966,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1282 u73 73) u81 81),Z2261,Z3295⟩,⟨⟨Z597,Z4036,Z597,Z597⟩,Z1531,Z2444,Z3443⟩,⟨⟨Z798,Z4112,Z798,Z798⟩,Z1659,(R u101 Z2742 101),Z3670⟩,⟨(R (R Z1075 u69 69) u81 81),(R u37 (R u7 Z1962 7) 37),(R u121 Z2940 121),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3919,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u7 Z1148 7),Z2055,(R u121 Z3136 121)⟩,⟨⟨Z443,Z3988,Z443,Z443⟩,(R u59 Z1361 59),Z2330,Z3316⟩,⟨⟨Z697,Z4061,Z697,Z697⟩,Z1555,Z2541,Z3515⟩,⟨⟨Z879,Z4147,Z879,Z879⟩,Z1765,Z2784,Z3763⟩⟩,⟨⟨⟨Z161,Z3937,Z161,Z161⟩,Z1193,Z2158,Z3199⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z4005,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,Z1426,Z2361,Z3339⟩,⟨⟨(R u71 Z746 71),Z4078,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1585,(R (R (R Z2642 u113 113) u116 116) u123 123),Z3589⟩,⟨⟨Z973,Z4163,Z973,Z973⟩,(R Z1868 u116 116),Z2808,Z3825⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3954,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1221,(R (R u107 Z2222 107) u123 123),Z3253⟩,⟨⟨(R Z567 u28 28),Z4022,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1444,Z2385,Z3415⟩,⟨⟨Z777,Z4098,Z777,Z777⟩,(R (R Z1630 u30 30) u64 64),Z2662,Z3644⟩,⟨(R (R Z1022 u82 82) u116 116),(R u37 Z1907 37),Z2878,Z3864⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3971,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),Z2265,Z3299⟩,⟨⟨Z605,Z4040,Z605,Z605⟩,Z1535,(R Z2459 u64 64),Z3458⟩,⟨⟨Z802,Z4118,Z802,Z802⟩,(R u101 (R u65 Z1698 65) 101),Z2757,Z3707⟩,⟨Z1092,(R u101 (R u71 Z1988 71) 101),(R u59 (R u57 Z3000 57) 59),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3925,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1165 71),Z2061,(R u121 Z3143 121)⟩,⟨⟨Z453,Z3993,Z453,Z453⟩,Z1379,Z2339,Z3321⟩,⟨⟨Z702,Z4065,Z702,Z702⟩,Z1559,(R (R Z2563 u49 49) u58 58),Z3530⟩,⟨⟨Z917,Z4151,Z917,Z917⟩,Z1814,Z2791,Z3780⟩⟩,⟨⟨⟨Z186,Z3941,Z186,Z186⟩,Z1197,(R Z2167 u122 122),(R Z3209 u122 122)⟩,⟨⟨Z493,Z4010,Z493,Z493⟩,Z1430,Z2368,Z3359⟩,⟨⟨Z754,Z4084,Z754,Z754⟩,Z1590,Z2648,Z3613⟩,⟨⟨Z986,Z4167,Z986,Z986⟩,(R u37 Z1876 37),Z2815,Z3830⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3958,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1226,(R u107 Z2253 107),(R Z3260 u123 123)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4028,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1461,Z2411,Z3427⟩,⟨⟨Z787,Z4102,Z787,Z787⟩,Z1634,Z2666,Z3654⟩,⟨Z1032,(R u37 Z1913 37),(R Z2884 u64 64),Z3874⟩⟩,⟨⟨⟨(R u71 Z365 71),Z3976,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1317,Z2269,Z3303⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z4045,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,Z1539,Z2463,Z3477⟩,⟨⟨(R u1 Z817 1),Z4124,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1726,Z2764,Z3713⟩,⟨(R Z1102 u30 30),Z2011,(R u59 (R u57 Z3012 57) 59),Z3903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),Z3909,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,(R u7 Z1132 7),Z2030,Z3097⟩,⟨⟨(R u71 Z370 71),Z3981,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1338 u82 82) u122 122),(R (R Z2299 u41 41) u61 61),Z3308⟩,⟨⟨(R Z673 u30 30),Z4050,(R Z673 u30 30),(R Z673 u30 30)⟩,Z1544,Z2476,Z3495⟩,⟨⟨Z868,Z4133,Z868,Z868⟩,Z1734,Z2770,Z3753⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3930,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1175 71),Z2135,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z460,Z3998,Z460,Z460⟩,(R Z1392 u123 123),Z2345,Z3327⟩,⟨⟨(R u7 Z716 7),Z4070,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1565,(R (R (R Z2590 u82 82) u113 113) u116 116),Z3550⟩,⟨⟨Z926,Z4156,Z926,Z926⟩,(R Z1839 u44 44),Z2797,Z3806⟩⟩,⟨⟨⟨Z264,Z3946,Z264,Z264⟩,Z1205,(R u107 Z2201 107),(R u59 Z3230 59)⟩,⟨⟨Z525,Z4015,Z525,Z525⟩,Z1435,Z2373,Z3384⟩,⟨⟨Z768,Z4091,Z768,Z768⟩,Z1600,Z2654,Z3618⟩,⟨(R Z995 u28 28),(R u101 Z1891 101),Z2841,Z3856⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3963,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u121 Z1265 121),(R u107 Z2258 107),Z3292⟩,⟨⟨Z593,Z4033,Z593,Z593⟩,Z1496,(R u107 Z2427 107),Z3436⟩,⟨⟨Z795,Z4109,Z795,Z795⟩,Z1656,(R u101 Z2729 101),Z3663⟩,⟨(R Z1049 u5 5),(R u101 Z1937 101),Z2909,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3914,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u7 Z1143 7),Z2035,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨(R (R Z410 u25 25) u41 41),Z3985,(R (R Z410 u25 25) u41 41),(R (R Z410 u25 25) u41 41)⟩,Z1358,(R u101 Z2317 101),Z3312⟩,⟨⟨Z685,Z4058,Z685,Z685⟩,Z1551,Z2485,Z3510⟩,⟨⟨Z876,Z4137,Z876,Z876⟩,Z1755,Z2776,Z3759⟩⟩,⟨⟨⟨Z158,Z3934,Z158,Z158⟩,Z1187,(R (R Z2143 u44 44) u58 58),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z479,Z4002,Z479,Z479⟩,Z1423,Z2353,Z3334⟩,⟨⟨(R u7 Z725 7),Z4075,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1580,Z2594,Z3568⟩,⟨⟨Z961,Z4160,Z961,Z961⟩,Z1849,Z2803,Z3820⟩⟩,⟨⟨⟨Z287,Z3950,Z287,Z287⟩,Z1215,(R (R u107 Z2219 107) u123 123),Z3246⟩,⟨⟨(R Z540 u73 73),Z4019,(R Z540 u73 73),(R Z540 u73 73)⟩,Z1439,Z2379,Z3390⟩,⟨⟨Z774,Z4095,Z774,Z774⟩,(R (R Z1627 u28 28) u30 30),Z2659,Z3633⟩,⟨(R (R Z1018 u82 82) u116 116),(R u101 Z1901 101),Z2856,Z3861⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3967,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1288,Z2262,Z3296⟩,⟨⟨Z598,Z4037,Z598,Z598⟩,Z1532,Z2450,Z3446⟩,⟨⟨Z799,Z4113,Z799,Z799⟩,(R u37 (R u1 Z1666 1) 37),Z2753,Z3689⟩,⟨Z1076,(R u37 (R u7 Z1971 7) 37),(R u121 Z2941 121),Z3896⟩⟩⟩,⟨⟨⟨⟨Z61,Z3920,Z61,Z61⟩,(R u7 Z1149 7),Z2057,(R u121 Z3137 121)⟩,⟨⟨Z444,Z3989,Z444,Z444⟩,Z1369,Z2332,Z3317⟩,⟨⟨Z698,Z4062,Z698,Z698⟩,Z1556,Z2553,Z3519⟩,⟨⟨Z881,Z4148,Z881,Z881⟩,(R Z1787 u43 43),Z2786,Z3764⟩⟩,⟨⟨⟨Z163,Z3938,Z163,Z163⟩,Z1194,Z2161,(R Z3205 u122 122)⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z4006,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,Z1427,Z2362,Z3351⟩,⟨⟨(R u71 Z748 71),Z4079,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1586,(R (R Z2643 u113 113) u116 116),Z3593⟩,⟨⟨Z980,Z4164,Z980,Z980⟩,(R Z1869 u116 116),Z2810,Z3827⟩⟩,⟨⟨⟨(R u7 Z311 7),Z3955,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1222,(R u107 Z2250 107),Z3257⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4023,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1445,Z2392,Z3422⟩,⟨⟨Z778,Z4099,Z778,Z778⟩,(R (R Z1631 u28 28) u64 64),Z2663,Z3645⟩,⟨Z1023,(R u37 Z1910 37),(R Z2880 u64 64),Z3866⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3973,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2266,Z3300⟩,⟨⟨Z609,Z4041,Z609,Z609⟩,Z1536,(R (R Z2460 u44 44) u64 64),Z3469⟩,⟨⟨Z803,Z4120,Z803,Z803⟩,(R u101 (R u65 Z1703 65) 101),Z2758,Z3708⟩,⟨(R Z1097 u30 30),(R u101 (R u71 Z1997 71) 101),(R u59 (R u57 Z3001 57) 59),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3926,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1167 71),(R u121 (R u107 Z2093 107) 121),(R u121 Z3144 121)⟩,⟨⟨Z454,Z3994,Z454,Z454⟩,Z1384,Z2340,Z3322⟩,⟨⟨Z704,Z4066,Z704,Z704⟩,Z1560,(R (R Z2565 u49 49) u58 58),Z3531⟩,⟨⟨Z919,Z4152,Z919,Z919⟩,Z1818,Z2792,Z3782⟩⟩,⟨⟨⟨Z187,Z3942,Z187,Z187⟩,Z1199,(R Z2168 u122 122),(R Z3210 u122 122)⟩,⟨⟨Z494,Z4011,Z494,Z494⟩,Z1431,Z2369,Z3372⟩,⟨⟨Z758,Z4085,Z758,Z758⟩,Z1591,Z2649,Z3614⟩,⟨Z989,(R u37 Z1880 37),Z2831,Z3831⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3959,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1227,(R u107 Z2254 107),Z3261⟩,⟨⟨Z577,Z4029,Z577,Z577⟩,(R (R (R Z1469 u25 25) u30 30) u61 61),(R u107 Z2414 107),Z3428⟩,⟨⟨Z788,Z4103,Z788,Z788⟩,Z1641,Z2667,Z3656⟩,⟨Z1041,(R u37 Z1915 37),(R Z2885 u64 64),Z3875⟩⟩,⟨⟨⟨(R u71 Z366 71),Z3977,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1320,Z2276,Z3304⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4046,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,Z1540,Z2464,Z3479⟩,⟨⟨(R u1 Z823 1),Z4125,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1727,Z2766,Z3715⟩,⟨(R Z1123 u82 82),Z2022,(R u59 (R u57 Z3014 57) 59),Z3904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3910,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u7 Z1135 7),Z2031,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨Z386,Z3982,Z386,Z386⟩,(R (R Z1339 u82 82) u122 122),(R u101 Z2304 101),Z3309⟩,⟨⟨(R Z675 u30 30),Z4052,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1545,Z2482,Z3501⟩,⟨⟨Z869,Z4134,Z869,Z869⟩,Z1735,Z2771,Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3931,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1182,(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64)⟩,⟨⟨Z462,Z3999,Z462,Z462⟩,(R Z1393 u123 123),Z2346,Z3328⟩,⟨⟨(R u7 Z719 7),Z4072,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1566,(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3563⟩,⟨⟨Z943,Z4157,Z943,Z943⟩,(R Z1842 u44 44),Z2799,Z3810⟩⟩,⟨⟨⟨Z267,Z3947,Z267,Z267⟩,Z1206,(R u107 Z2203 107),Z3231⟩,⟨⟨(R u107 Z526 107),Z4016,(R u107 Z526 107),(R u107 Z526 107)⟩,Z1436,Z2374,Z3385⟩,⟨⟨Z770,Z4092,Z770,Z770⟩,Z1603,Z2656,Z3619⟩,⟨(R Z996 u28 28),(R u101 Z1892 101),Z2843,Z3858⟩⟩,⟨⟨⟨Z334,Z3964,Z334,Z334⟩,(R u121 Z1268 121),(R u107 Z2259 107),Z3293⟩,⟨⟨Z594,Z4034,Z594,Z594⟩,Z1499,Z2432,Z3437⟩,⟨⟨Z796,Z4110,Z796,Z796⟩,Z1657,(R u101 Z2736 101),Z3665⟩,⟨Z1051,(R u101 Z1938 101),(R Z2910 u116 116),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3915,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u7 Z1145 7),Z2051,(R (R Z3104 u116 116) u122 122)⟩,⟨⟨Z440,Z3986,Z440,Z440⟩,(R u59 Z1359 59),Z2325,Z3313⟩,⟨⟨Z690,Z4059,Z690,Z690⟩,Z1553,Z2486,Z3512⟩,⟨⟨Z877,Z4138,Z877,Z877⟩,(R Z1760 u66 66),Z2778,Z3760⟩⟩,⟨⟨⟨Z159,Z3935,Z159,Z159⟩,Z1189,Z2152,Z3188⟩,⟨⟨Z482,Z4003,Z482,Z482⟩,Z1424,Z2358,Z3335⟩,⟨⟨(R u71 Z736 71),Z4076,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1583,(R Z2617 u49 49),Z3569⟩,⟨⟨(R Z964 u81 81),Z4161,(R Z964 u81 81),(R Z964 u81 81)⟩,(R Z1865 u116 116),Z2805,Z3823⟩⟩,⟨⟨⟨(R u7 Z303 7),Z3951,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1217,(R (R u107 Z2220 107) u123 123),Z3247⟩,⟨⟨Z546,Z4020,Z546,Z546⟩,Z1440,Z2381,Z3401⟩,⟨⟨Z775,Z4096,Z775,Z775⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2660,Z3635⟩,⟨(R (R Z1020 u82 82) u116 116),(R u101 (R Z1904 u69 69) 101),Z2859,Z3862⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3968,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R (R Z1309 u25 25) u28 28) u30 30),Z2263,Z3297⟩,⟨⟨Z599,Z4038,Z599,Z599⟩,Z1533,(R (R Z2456 u44 44) u64 64),Z3452⟩,⟨⟨Z800,Z4114,Z800,Z800⟩,(R u37 (R u1 Z1672 1) 37),Z2754,Z3690⟩,⟨Z1079,(R u37 (R u7 Z1973 7) 37),(R u121 Z2944 121),Z3897⟩⟩⟩,⟨⟨⟨⟨Z88,Z3921,Z88,Z88⟩,Z1151,Z2059,(R u121 Z3138 121)⟩,⟨⟨Z450,Z3990,Z450,Z450⟩,Z1372,Z2335,Z3318⟩,⟨⟨Z699,Z4063,Z699,Z699⟩,Z1557,Z2560,Z3524⟩,⟨⟨Z882,Z4149,Z882,Z882⟩,(R Z1791 u43 43),Z2788,Z3776⟩⟩,⟨⟨⟨Z164,Z3939,Z164,Z164⟩,Z1195,(R Z2164 u122 122),(R Z3206 u122 122)⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z4007,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,Z1428,Z2365,Z3352⟩,⟨⟨(R u71 Z749 71),Z4080,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1588,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3610⟩,⟨⟨Z982,Z4165,Z982,Z982⟩,(R Z1870 u116 116),Z2811,Z3828⟩⟩,⟨⟨⟨(R u7 Z312 7),Z3956,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1223,(R u107 Z2251 107),(R Z3258 u123 123)⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4025,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1446,(R Z2408 u43 43),Z3424⟩,⟨⟨Z780,Z4100,Z780,Z780⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2664,Z3651⟩,⟨Z1025,(R u37 Z1911 37),(R Z2881 u64 64),Z3868⟩⟩,⟨⟨⟨(R u71 Z361 71),Z3974,(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R (R Z1313 u25 25) u30 30) u58 58),Z2267,Z3301⟩,⟨⟨(R Z621 u5 5),Z4043,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1537,(R (R Z2461 u44 44) u64 64),Z3470⟩,⟨⟨Z804,Z4121,Z804,Z804⟩,Z1712,Z2760,Z3710⟩,⟨(R Z1098 u30 30),(R u101 (R u71 Z1999 71) 101),(R u59 (R u57 Z3003 57) 59),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3927,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1171 71),(R u121 Z2096 121),(R u121 Z3149 121)⟩,⟨⟨Z455,Z3995,Z455,Z455⟩,(R Z1389 u123 123),Z2341,Z3323⟩,⟨⟨(R u7 Z707 7),Z4067,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1562,(R Z2567 u58 58),Z3534⟩,⟨⟨Z921,Z4153,Z921,Z921⟩,Z1830,Z2793,Z3783⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3943,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1200,(R Z2169 u122 122),Z3211⟩,⟨⟨Z496,Z4012,Z496,Z496⟩,Z1432,Z2370,Z3373⟩,⟨⟨Z761,Z4086,Z761,Z761⟩,Z1592,Z2651,Z3615⟩,⟨(R Z991 u28 28),(R u37 Z1885 37),Z2832,Z3852⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3960,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1228,(R u107 Z2255 107),(R Z3262 u123 123)⟩,⟨⟨Z578,Z4030,Z578,Z578⟩,(R (R (R Z1470 u25 25) u30 30) u61 61),(R u107 Z2415 107),Z3432⟩,⟨⟨Z790,Z4105,Z790,Z790⟩,Z1653,(R u37 Z2710 37),Z3658⟩,⟨(R Z1046 u5 5),(R u101 Z1933 101),(R Z2906 u116 116),Z3876⟩⟩,⟨⟨⟨(R u71 Z367 71),Z3978,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1326,(R u37 Z2278 37),Z3305⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4047,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,Z1541,Z2465,Z3481⟩,⟨⟨(R (R Z833 u25 25) u49 49),Z4128,(R (R Z833 u25 25) u49 49),(R (R Z833 u25 25) u49 49)⟩,Z1728,Z2767,Z3733⟩,⟨(R Z1124 u82 82),Z2025,(R u59 (R Z3024 u43 43) 59),Z3905⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
