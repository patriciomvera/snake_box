import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2313460 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3277149) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 2617548835) (lf 97926090784102505085681668) (lf 8634112179769926238370)) (node (node (lf 647199) (lf 1597575) (lf 647199) (lf 647199)) (lf 96218878664867) (lf 1695943) (lf 139104127393965)) (node (node (lf 99516071190661) (lf 116559775957036) (lf 99516071190661) (lf 99516071190661)) (lf 3959857203) (lf 48934106603593) (lf 8389615707)) (node (node (lf 120409073868947) (lf 1966147) (lf 120409073868947) (lf 120409073868947)) (lf 94905178124558541550600218) (lf 123709890928845) (lf 3490073))) (node (node (node (lf 78582687194285503361908741) (lf 3506535) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 55528894341157) (lf 48933166964805) (lf 1612349146651181094)) (node (node (lf 3288473609) (lf 1966215) (lf 3288473609) (lf 3288473609)) (lf 59926403915789) (lf 8855446076609906966672) (lf 140203773485287)) (node (node (lf 30238650343447) (lf 117659824472116) (lf 30238650343447) (lf 30238650343447)) (lf 6863008549520194945170) (lf 6510288921) (lf 69826438225983)) (node (node (lf 86322065875085) (lf 14227767375) (lf 86322065875085) (lf 86322065875085)) (lf 68723570810909) (lf 1826911) (lf 3375413))) (node (node (node (lf 581639) (lf 3252619) (lf 581639) (lf 581639)) (lf 125906229502117) (lf 12175328519692063703106) (lf 7449960547)) (node (node (lf 12013707411) (lf 117657945423896) (lf 12013707411) (lf 12013707411)) (lf 3154468903) (lf 51132995510293) (lf 1007699)) (node (node (lf 1253401) (lf 125356540198966) (lf 1253401) (lf 1253401)) (lf 31339772698647) (lf 6376104027) (lf 3227907)) (node (node (lf 6375596055) (lf 123159530176596) (lf 6375596055) (lf 6375596055)) (lf 17114325151) (lf 8265145767599913156766) (lf 3244349))) (node (node (node (lf 7379382255801213173892) (lf 3383707) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1368229) (lf 14027432133) (lf 68726792233005)) (node (node (lf 46730922074117) (lf 116558702215196) (lf 46730922074117) (lf 46730922074117)) (lf 11879702701) (lf 9003002018649834291348) (lf 16980549861)) (node (node (lf 7969822190145161576596) (lf 138550948364346) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3825655861) (lf 68725718605853) (lf 3211529)) (node (node (lf 10625756950164884652048) (lf 139653010145376) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 1597507) (lf 123709622460577) (lf 3457357)))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 1597573) (lf 1597573)) (lf 11476967587) (lf 125908377247941) (lf 1603340847750594628)) (node (node (lf 1302673) (lf 1695879) (lf 1302673) (lf 1302673)) (lf 129204227498147) (lf 53331750395977) (lf 9298240007368015970476)) (node (node (lf 117108525670533) (lf 126455380754476) (lf 117108525670533) (lf 117108525670533)) (lf 3691405331) (lf 53332287348761) (lf 8255135803)) (node (node (lf 1286173) (lf 17046683715) (lf 1286173) (lf 1286173)) (lf 104466155454634) (lf 123709890863261) (lf 3522845))) (node (node (node (lf 13221568645) (lf 3178861) (lf 13221568645) (lf 13221568645)) (lf 10773348923200854310916) (lf 12101460473106039095304) (lf 1892581)) (node (node (lf 10805715081) (lf 17046757502) (lf 10805715081) (lf 10805715081)) (lf 90673421238057828838834188) (lf 5704933395) (lf 8855513644349823500462)) (node (node (lf 84023517438318590189256710) (lf 16107601972) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11363464596172608782356) (lf 119311441764505) (lf 140204243271902)) (node (node (lf 121506840682645) (lf 15034081376) (lf 121506840682645) (lf 121506840682645)) (lf 34638576148527) (lf 69825498701855) (lf 3506485))) (node (node (node (lf 1630343) (lf 3449251) (lf 1630343) (lf 1630343)) (lf 56628540137507) (lf 1925325) (lf 15906726115)) (node (node (lf 7748434236364146507923) (lf 16107372568) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879702699) (lf 12544200349672429617172) (lf 679987)) (node (node (lf 84628054252200188107210772) (lf 139650191573046) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 11437260579666835947542) (lf 104576584825608357357961242) (lf 3293443)) (node (node (lf 14966595743) (lf 138552693194836) (lf 14966595743) (lf 14966595743)) (lf 140200551866527) (lf 53332690051105) (lf 3547567))) (node (node (node (lf 9887797121270329483268) (lf 10201653272) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1450149) (lf 14832738501) (lf 139104396091627)) (node (node (lf 46732801187861) (lf 126454307012636) (lf 46732801187861) (lf 46732801187861)) (lf 1450157) (lf 12617996333166656897046) (lf 16443547829)) (node (node (lf 1269787) (lf 1597519) (lf 1269787) (lf 1269787)) (lf 12416639157) (lf 53332555702301) (lf 3211535)) (node (node (lf 88521223381137) (lf 139653278580836) (lf 88521223381137) (lf 88521223381137)) (lf 811075) (lf 1013431976446263456) (lf 3424597)))) (node (node (node (node (lf 1597587) (lf 3424613) (lf 1597587) (lf 1597587)) (lf 12013854883) (lf 1630279) (lf 1603340847750348836)) (node (node (lf 1433735) (lf 14362402902) (lf 1433735) (lf 1433735)) (lf 837765199746654370) (lf 123709085556881) (lf 61030076833839)) (node (node (lf 7822122132367603810436) (lf 100067638165556) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12550840499) (lf 53332287332425) (lf 68726792364093)) (node (node (lf 85837127537679366701088780) (lf 116561655005256) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 33539064504365) (lf 139103053717661) (lf 3522851))) (node (node (node (lf 11074183301) (lf 3285391) (lf 11074183301) (lf 11074183301)) (lf 99517413499043) (lf 14564270277) (lf 16175112393)) (node (node (lf 14027202705) (lf 100065759117336) (lf 14027202705) (lf 14027202705)) (lf 95119232770189) (lf 14430150867) (lf 16175194321)) (node (node (lf 118208171548823) (lf 12214362166) (lf 118208171548823) (lf 118208171548823)) (lf 828761849185206420) (lf 123709622493385) (lf 1040509)) (node (node (lf 990879889489084564) (lf 15436734566) (lf 990879889489084564) (lf 990879889489084564)) (lf 12819325111) (lf 123710025195735) (lf 3424567))) (node (node (node (lf 9739988966106397196292) (lf 3187075) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 11745419427) (lf 1925315) (lf 1071986469458690218)) (node (node (lf 46730922074131) (lf 98966515908636) (lf 46730922074131) (lf 46730922074131)) (lf 11745452199) (lf 134704738771093) (lf 2007251)) (node (node (lf 88520954929301) (lf 12482895930) (lf 88520954929301) (lf 88520954929301)) (lf 7010591510958326464662) (lf 14967070931) (lf 3416479)) (node (node (lf 12819095703) (lf 126458199326806) (lf 12819095703) (lf 12819095703)) (lf 12819308721) (lf 123710025212113) (lf 3408201))) (node (node (node (lf 112711552868493) (lf 11543830572) (lf 112711552868493) (lf 112711552868493)) (lf 1450121) (lf 14832738445) (lf 139104396091621)) (node (node (lf 99516071190675) (lf 98967589650476) (lf 99516071190675) (lf 99516071190675)) (lf 16174686381) (lf 9076798002144061571270) (lf 17114783959)) (node (node (lf 32437673615379) (lf 14362001475) (lf 32437673615379) (lf 32437673615379)) (lf 1515701) (lf 68725718491165) (lf 3326223)) (node (node (lf 123705863938193) (lf 16913399932) (lf 123705863938193) (lf 123705863938193)) (lf 1859779) (lf 6778806307) (lf 3359063)))) (node (node (node (node (lf 4630585349) (lf 3359079) (lf 4630585349) (lf 4630585349)) (lf 29140078338083) (lf 7896134315035445444742) (lf 9003074083391570215076)) (node (node (lf 927837191354318982) (lf 15301927012) (lf 927837191354318982) (lf 927837191354318982)) (lf 1417261) (lf 132505178546321) (lf 140203907735787)) (node (node (lf 7822230220957885309060) (lf 109963242962996) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12282388643) (lf 48933972287513) (lf 16980541660)) (node (node (lf 85837127663781805736230924) (lf 126457259802696) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 68723570860077) (lf 9298167940976811344028) (lf 3227943))) (node (node (node (lf 1105927) (lf 3359091) (lf 1105927) (lf 1105927)) (lf 12148056197) (lf 745551) (lf 131956832239816)) (node (node (lf 1812127763) (lf 109961363914776) (lf 1812127763) (lf 1812127763)) (lf 8707655931444491223180) (lf 14430134419) (lf 16175177905)) (node (node (lf 6715326495144419672198) (lf 13893025846) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1098977826827436180) (lf 977398781112287384) (lf 3162371)) (node (node (lf 4228128799) (lf 16913129596) (lf 4228128799) (lf 4228128799)) (lf 12819292335) (lf 123710025162911) (lf 3359035))) (node (node (node (lf 10268844169) (lf 3441021) (lf 10268844169) (lf 10268844169)) (lf 15503646887) (lf 6241755205) (lf 68726792478765)) (node (node (lf 15944596496389) (lf 13087506460) (lf 15944596496389) (lf 15944596496389)) (lf 16040583343) (lf 8117540287063797563540) (lf 2023603)) (node (node (lf 88520954912905) (lf 123157785346106) (lf 88520954912905) (lf 88520954912905)) (lf 9076653869361651826838) (lf 53332555817045) (lf 3522821)) (node (node (lf 1318945) (lf 125359358771296) (lf 1318945) (lf 1318945)) (lf 12752191648) (lf 123710025113761) (lf 3260747))) (node (node (node (lf 918828891648401540) (lf 12214919222) (lf 918828891648401540) (lf 918828891648401540)) (lf 32438747504683) (lf 647239) (lf 139104396091565)) (node (node (lf 117110136283283) (lf 13087637548) (lf 117110136283283) (lf 117110136283283)) (lf 16174686353) (lf 9076798002144061472918) (lf 16577650871)) (node (node (lf 120407194837147) (lf 15301640259) (lf 120407194837147) (lf 120407194837147)) (lf 1531963) (lf 123709890977949) (lf 3293463)) (node (lf 15100813465) (lf 55531042054213) (lf 15369789603) (lf 3539287))))) (node (node (node (node (node (lf 1106053) (lf 3211615) (lf 1106053) (lf 1106053)) (lf 6644080675) (lf 117111747322053) (lf 1876069)) (node (node (lf 647215) (lf 13422362631) (lf 647215) (lf 647215)) (lf 102816082665643) (lf 1827023) (lf 9298240007368016167116)) (node (node (lf 117108257235077) (lf 117659287601196) (lf 117108257235077) (lf 117108257235077)) (lf 3557187619) (lf 5973401685) (lf 8389615675)) (node (node (lf 837756402579759250) (lf 1966275) (lf 837756402579759250) (lf 837756402579759250)) (lf 94905178115550791936065562) (lf 139103322218709) (lf 3522841))) (node (node (node (lf 9463472261) (lf 3539303) (lf 9463472261) (lf 9463472261)) (lf 55528357404677) (lf 40136939708425) (lf 1612345298024710182)) (node (node (lf 5435957257) (lf 16912449543) (lf 5435957257) (lf 5435957257)) (lf 59927477723149) (lf 1728595) (lf 140203773485231)) (node (node (lf 47832447000599) (lf 123157382692916) (lf 47832447000599) (lf 47832447000599)) (lf 1482805) (lf 5973286937) (lf 14093884496544365527102)) (node (node (lf 121506572230805) (lf 14228774996) (lf 121506572230805) (lf 121506572230805)) (lf 68723570745373) (lf 69825498701915) (lf 3391797))) (node (node (node (lf 1122439) (lf 3375481) (lf 1122439) (lf 1122439)) (lf 125906229436549) (lf 1695949) (lf 8255299691)) (node (node (lf 14161191059) (lf 123155503644696) (lf 14161191059) (lf 14161191059)) (lf 4228243495) (lf 12544200349672429731908) (lf 1007667)) (node (node (lf 18143619768341) (lf 126456051843126) (lf 18143619768341) (lf 18143619768341)) (lf 30239992635415) (lf 6241869851) (lf 3252619)) (node (node (lf 10805829787) (lf 125358553464916) (lf 10805829787) (lf 10805829787)) (lf 105015911309487) (lf 9371954918371161129118) (lf 3309885))) (node (node (node (lf 24740957921293) (lf 3408255) (lf 24740957921293) (lf 24740957921293)) (lf 11879637129) (lf 14832771277) (lf 13429720636300764741676)) (node (node (lf 46732801155093) (lf 117658213859356) (lf 46732801155093) (lf 46732801155093)) (lf 132503030849709) (lf 1761367) (lf 16980549845)) (node (node (lf 7969822186296669536392) (lf 139650460008506) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3825655833) (lf 53332555767885) (lf 3227913)) (node (node (lf 10805829789) (lf 126459138850916) (lf 10805829789) (lf 10805829789)) (lf 565315) (lf 1013431976714764496) (lf 3342675)))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (lf 12013838499) (lf 125908377182341) (lf 1603340847750594596)) (node (node (lf 1433745) (lf 14227767303) (lf 1433745) (lf 1433745)) (lf 129205167038635) (lf 53331750363153) (lf 9298226494919463764140)) (node (node (lf 117110136348821) (lf 16107536428) (lf 117110136348821) (lf 117110136348821)) (lf 3959840803) (lf 5973401673) (lf 2072701)) (node (node (lf 15944730714125) (lf 17047249022) (lf 15944730714125) (lf 15944730714125)) (lf 104466155454618) (lf 139103322218653) (lf 3178785))) (node (node (node (lf 10000375941) (lf 3309933) (lf 10000375941) (lf 10000375941)) (lf 11611185315) (lf 12101460473106039078920) (lf 16175128777)) (node (node (lf 11879456905) (lf 85772107743256) (lf 11879456905) (lf 11879456905)) (lf 97318390292645) (lf 6107619411) (lf 9372022478413690945710)) (node (node (lf 100615582834835) (lf 138550545711156) (lf 100615582834835) (lf 100615582834835)) (lf 11363446580124630417428) (lf 123709622509769) (lf 140204243271870)) (node (node (lf 121506840682637) (lf 15301640271) (lf 121506840682637) (lf 121506840682637)) (lf 34638576148511) (lf 105784551419033653416149022) (lf 3522869))) (node (node (node (lf 1122313) (lf 3473785) (lf 1122313) (lf 1122313)) (lf 56628540203047) (lf 1794255) (lf 15906726059)) (node (node (lf 1220629) (lf 138548666662936) (lf 1220629) (lf 1220629)) (lf 11879702695) (lf 121510599237843) (lf 1666398938913718322)) (node (node (lf 84628054252196339615170568) (lf 12482797626) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 11437233557518980268054) (lf 14967087323) (lf 3318163)) (node (node (lf 10671579287) (lf 139652204838996) (lf 10671579287) (lf 10671579287)) (lf 140200551833775) (lf 6510338129) (lf 3178821))) (node (node (node (lf 95117487743109) (lf 10469212167) (lf 95117487743109) (lf 95117487743109)) (lf 12416491657) (lf 15906480325) (lf 132507057873069)) (node (node (lf 46732801122309) (lf 16107405340) (lf 46732801122309) (lf 46732801122309)) (lf 11879686289) (lf 12617969311018801217558) (lf 16443416757)) (node (node (lf 32437673631771) (lf 1695939) (lf 32437673631771) (lf 32437673631771)) (lf 1515703) (lf 68725718556749) (lf 3244303)) (node (node (lf 10805813401) (lf 16108011622) (lf 10805813401) (lf 10805813401)) (lf 1614019) (lf 1013430876934635680) (lf 3473749)))) (node (node (node (node (lf 1597603) (lf 3457381) (lf 1597603) (lf 1597603)) (lf 15235113123) (lf 56630687899719) (lf 15906676933)) (node (node (lf 1433759) (lf 15033171975) (lf 1433759) (lf 1433759)) (lf 1053937981860438178) (lf 132505178579089) (lf 13503516619794991923246)) (node (node (lf 7822230220957885309074) (lf 102266661453876) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12148170915) (lf 6510288981) (lf 14020088513050138345532)) (node (node (lf 85837127663781805736280084) (lf 117661166649416) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 33539064504349) (lf 139103053652125) (lf 3178789))) (node (node (node (lf 13221666949) (lf 3309935) (lf 13221666949) (lf 13221666949)) (lf 125906229436579) (lf 14564335817) (lf 1974501)) (node (node (lf 7674638256168252833928) (lf 102264782405656) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 130303739125925) (lf 14698586323) (lf 16175194289)) (node (node (lf 118209782161559) (lf 13087719478) (lf 118209782161559) (lf 118209782161559)) (lf 1098979476296319140) (lf 123709622493337) (lf 8523849825)) (node (node (lf 990879889489084556) (lf 1966159) (lf 990879889489084556) (lf 990879889489084556)) (lf 12819325103) (lf 140202833862875) (lf 3473719))) (node (node (node (lf 9740205138888510980100) (lf 3219847) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12282290339) (lf 1925339) (lf 1941613)) (node (node (lf 29139004465171) (lf 100066027552796) (lf 29139004465171) (lf 29139004465171)) (lf 12819226795) (lf 121510330671253) (lf 2007219)) (node (node (lf 101715094462613) (lf 13893058618) (lf 101715094462613) (lf 101715094462613)) (lf 9076653869361651925158) (lf 14967070875) (lf 3449251)) (node (node (lf 14966579351) (lf 16107880534) (lf 14966579351) (lf 14966579351)) (lf 12819308705) (lf 123710025212065) (lf 3490121))) (node (node (node (lf 95118293049477) (lf 12080021511) (lf 95118293049477) (lf 95118293049477)) (lf 1515657) (lf 15906480269) (lf 132507057823949)) (node (node (lf 117108257235091) (lf 100067101294636) (lf 117108257235091) (lf 117108257235091)) (lf 132503030833297) (lf 8191327264458147414166) (lf 17114783927)) (node (node (lf 10404224882845128286226) (lf 14362894422) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12416622745) (lf 105181121531399715726917660) (lf 3358995)) (node (node (lf 15100813469) (lf 17047617662) (lf 15100813469) (lf 15100813469)) (lf 1613893) (lf 7181492323) (lf 3408215)))) (node (node (node (node (lf 2483200005) (lf 3408231) (lf 2483200005) (lf 2483200005)) (lf 55528357404707) (lf 8486430125394151096454) (lf 1892455)) (node (node (lf 1187857) (lf 15435874311) (lf 1187857) (lf 1187857)) (lf 24741897609229) (lf 132506252353681) (lf 132507192090799)) (node (node (lf 1237015) (lf 12080242740) (lf 1237015) (lf 1237015)) (lf 12282388627) (lf 5973385241) (lf 16980476124)) (node (node (lf 88521223397525) (lf 16107765832) (lf 88521223397525) (lf 88521223397525)) (lf 68723570860061) (lf 9298167940976811278492) (lf 3309863))) (node (node (node (lf 73735) (lf 3391859) (lf 73735) (lf 73735)) (lf 15369412773) (lf 876623) (lf 1925227)) (node (node (lf 82814444134824463330082835) (lf 10201194520) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1062946280693907596) (lf 1744981) (lf 132507057660081)) (node (node (lf 7895918115861830975622) (lf 116560447045686) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1098979476296204436) (lf 1008925627905540248) (lf 3187075)) (node (node (lf 2080595991) (lf 17046683727) (lf 2080595991) (lf 2080595991)) (lf 12819292319) (lf 140202833862815) (lf 3391803))) (node (node (node (lf 110511187435657) (lf 3473789) (lf 110511187435657) (lf 110511187435657)) (lf 127005875364007) (lf 7315497029) (lf 68726792429645)) (node (node (lf 29139004497941) (lf 109961632350236) (lf 29139004497941) (lf 29139004497941)) (lf 8781505959783715651750) (lf 9003002018649834406036) (lf 1859763)) (node (node (lf 119309428007061) (lf 125356808634426) (lf 119309428007061) (lf 119309428007061)) (lf 9076653868811560468630) (lf 53332555816989) (lf 3547567)) (node (node (lf 18144022470681) (lf 126458870415456) (lf 18144022470681) (lf 18144022470681)) (lf 12752126112) (lf 123709890961617) (lf 3293515))) (node (node (node (lf 918828892453732493) (lf 12482723847) (lf 918828892453732493) (lf 918828892453732493)) (lf 58827026571307) (lf 778319) (lf 132507057627309)) (node (node (lf 86321931657349) (lf 109962706092076) (lf 86321931657349) (lf 86321931657349)) (lf 16174686353) (lf 9076798001593970114710) (lf 1144050110474928310)) (node (node (lf 102814874558611) (lf 15302418532) (lf 102814874558611) (lf 102814874558611)) (lf 94902964506261946789871642) (lf 139103053766869) (lf 3326231)) (node (lf 15100813457) (lf 55530236715013) (lf 15772475619) (lf 3359067))))) (node (node (node (node (node (lf 1204357) (lf 3244383) (lf 1204357) (lf 1204357)) (lf 2886000675) (lf 125908377215173) (lf 59930162520101)) (node (node (lf 9961593105864873607174) (lf 13422878792) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 129204361732267) (lf 1958095) (lf 9298240007368016167084)) (node (node (lf 117110136316053) (lf 123156845821996) (lf 117110136316053) (lf 117110136316053)) (lf 3557187603) (lf 48934106603545) (lf 8523833403)) (node (node (lf 981871590655615122) (lf 16912449603) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015911211163) (lf 123709890928797) (lf 3244315))) (node (node (node (lf 10000343173) (lf 3359083) (lf 10000343173) (lf 10000343173)) (lf 55528894275589) (lf 12101460473106039095364) (lf 9076870067985174806694)) (node (node (lf 10805715085) (lf 16912539772) (lf 10805715085) (lf 10805715085)) (lf 90673421238059478307651620) (lf 5839167571) (lf 140203773452463)) (node (node (lf 47832446984211) (lf 125356405981236) (lf 47832446984211) (lf 47832446984211)) (lf 33538661720085) (lf 123709622509781) (lf 140204310257855)) (node (node (lf 121506572230797) (lf 14362001487) (lf 121506572230797) (lf 121506572230797)) (lf 11658900734477227884572) (lf 53332690034719) (lf 3424565))) (node (node (node (lf 1237127) (lf 3408249) (lf 1237127) (lf 1237127)) (lf 8412526040113556504708) (lf 1679555) (lf 109412288176133265261609002)) (node (node (lf 10403111059) (lf 125354526933016) (lf 10403111059) (lf 10403111059)) (lf 7449468967) (lf 12544200349672429731860) (lf 811091)) (node (node (lf 48929945346069) (lf 16107618358) (lf 48929945346069) (lf 48929945346069)) (lf 34638307581975) (lf 8255168603) (lf 3260675)) (node (node (lf 10805829783) (lf 126458065109076) (lf 10805829783) (lf 10805829783)) (lf 140200551866551) (lf 9371950412022486253726) (lf 3277119))) (node (node (node (lf 24740957888517) (lf 3441023) (lf 24740957888517) (lf 24740957888517)) (lf 1515687) (lf 15906513101) (lf 13429788191944845393964)) (node (node (lf 29139004465157) (lf 123155772080156) (lf 29139004465157) (lf 29139004465157)) (lf 1450159) (lf 47834326425623) (lf 16980549813)) (node (node (lf 7969822190145161576584) (lf 13422362691) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3825639449) (lf 68725987057749) (lf 3244301)) (node (node (lf 10805829785) (lf 16107995236) (lf 10805829785) (lf 10805829785)) (lf 581699) (lf 1013431976714764448) (lf 3375445)))) (node (node (node (node (lf 1335431) (lf 3375461) (lf 1335431) (lf 1335431)) (lf 15235063971) (lf 8412634141899923931268) (lf 1603336999258325028)) (node (node (lf 1695889) (lf 14228185172) (lf 1695889) (lf 1695889)) (lf 102816082649251) (lf 123709085556937) (lf 9298240007367613317292)) (node (node (lf 117110136283269) (lf 138550008840236) (lf 117110136283269) (lf 117110136283269)) (lf 3959840787) (lf 48934106505241) (lf 8389615725)) (node (node (lf 51131384569877) (lf 13422420040) (lf 51131384569877) (lf 51131384569877)) (lf 104466155389082) (lf 139103053717709) (lf 3359011))) (node (node (node (lf 11074117765) (lf 3211631) (lf 11074117765) (lf 11074117765)) (lf 12148056227) (lf 14564270279) (lf 1974503)) (node (node (lf 11879587985) (lf 94568200896536) (lf 11879587985) (lf 11879587985)) (lf 97318390292621) (lf 5839151123) (lf 16175194349)) (node (node (lf 118207768879251) (lf 139650057355316) (lf 118207768879251) (lf 118207768879251)) (lf 11363464594523139899412) (lf 123709622509721) (lf 140204243140798)) (node (node (lf 121506572181645) (lf 15302516836) (lf 121506572181645) (lf 121506572181645)) (lf 69823216705591) (lf 105785658228184424664121374) (lf 3359031))) (node (node (node (lf 40133852209157) (lf 3506553) (lf 40133852209157) (lf 40133852209157)) (lf 10846928735012479320070) (lf 1925327) (lf 16040943843)) (node (node (lf 15944596496403) (lf 139648178307096) (lf 15944596496403) (lf 15944596496403)) (lf 12819243183) (lf 121510599237829) (lf 2023669)) (node (node (lf 84628054252200188107210760) (lf 13087752250) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 11437260579666835849238) (lf 14832853203) (lf 3326211)) (node (node (lf 12819095707) (lf 123159664394326) (lf 12819095707) (lf 12819095707)) (lf 140200551833759) (lf 106389051217826615441096736) (lf 3211591))) (node (node (node (lf 95118293082253) (lf 10470088732) (lf 95118293082253) (lf 95118293082253)) (lf 1515685) (lf 13758931085) (lf 139104127639781)) (node (node (lf 83418980732527781374738436) (lf 138548935098396) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16174686381) (lf 12617996333166656798742) (lf 1135041811574325428)) (node (node (lf 32437539397651) (lf 14227767363) (lf 32437539397651) (lf 32437539397651)) (lf 12416639129) (lf 51132995575837) (lf 3260687)) (node (node (lf 123705863938201) (lf 138553901154406) (lf 123705863938201) (lf 123705863938201)) (lf 1630403) (lf 6913040483) (lf 3490133)))) (node (node (node (node (lf 873787397950718084) (lf 3506533) (lf 873787397950718084) (lf 873787397950718084)) (lf 8338730055520019054755) (lf 98530627489893313900199942) (lf 15906676901)) (node (node (lf 1695903) (lf 15033491552) (lf 1695903) (lf 1695903)) (lf 1053944579064430763) (lf 132506252353737) (lf 13503584176538449985582)) (node (node (lf 7822230218758660702340) (lf 12080144436) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12148170899) (lf 53332287332377) (lf 139104597410012)) (node (node (lf 85837127663781805736280076) (lf 123158724870216) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 68723570860085) (lf 9298167940976811344076) (lf 3309861))) (node (node (node (lf 13221798021) (lf 3342703) (lf 13221798021) (lf 13221798021)) (lf 12148121765) (lf 7969930299079227113608) (lf 1876169)) (node (node (lf 1204243) (lf 10201096216) (lf 1204243) (lf 1204243)) (lf 792728653582860428) (lf 14295916691) (lf 132507191877809)) (node (node (lf 118209782145171) (lf 109963377180726) (lf 118209782145171) (lf 118209782145171)) (lf 1098979476296319124) (lf 119311307448473) (lf 1040481)) (node (node (lf 990878240020267148) (lf 1966287) (lf 990878240020267148) (lf 990878240020267148)) (lf 12819325087) (lf 123710025195679) (lf 3506487))) (node (node (node (lf 9731907717) (lf 3391869) (lf 9731907717) (lf 9731907717)) (lf 12282355879) (lf 1053962173398220994) (lf 68726792478821)) (node (node (lf 46731190509587) (lf 102265050841116) (lf 46731190509587) (lf 46731190509587)) (lf 16040452267) (lf 134705007206549) (lf 2023651)) (node (node (lf 88520954929289) (lf 116560715481146) (lf 88520954929289) (lf 88520954929289)) (lf 9076653869361651925142) (lf 999920078253867162) (lf 3482023)) (node (node (lf 14966841503) (lf 138552827412566) (lf 14966841503) (lf 14966841503)) (lf 104465954111648) (lf 123710025179345) (lf 3195211))) (node (node (node (lf 112711552966797) (lf 12080701492) (lf 112711552966797) (lf 112711552966797)) (lf 828759099600830600) (lf 8707854109071898083468) (lf 132507057823917)) (node (node (lf 99516339626131) (lf 102266124582956) (lf 99516339626131) (lf 99516339626131)) (lf 1450129) (lf 9076798002144061571222) (lf 16577781975)) (node (node (lf 10404368998033204142098) (lf 15033172035) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12416622745) (lf 123709890978005) (lf 3522835)) (node (node (lf 10805780625) (lf 139654889193596) (lf 10805780625) (lf 10805780625)) (lf 46734412161093) (lf 6913024035) (lf 3473751)))) (node (node (node (node (lf 4630683653) (lf 3424615) (lf 4630683653) (lf 4630683653)) (lf 55528894275619) (lf 8486466157489704943750) (lf 56631493189671)) (node (node (lf 1140957193) (lf 15436144742) (lf 1140957193) (lf 1140957193)) (lf 59926403964965) (lf 8265082710607389065360) (lf 140203907735783)) (node (node (lf 30238247673875) (lf 13893009460) (lf 30238247673875) (lf 30238247673875)) (lf 12550824099) (lf 6510288969) (lf 139104597410012)) (node (node (lf 88521223397517) (lf 138551887888456) (lf 88521223397517) (lf 88521223397517)) (lf 33538661785629) (lf 9298154428528259072156) (lf 3457325))) (node (node (node (lf 188423) (lf 3506547) (lf 188423) (lf 188423)) (lf 15369281669) (lf 876611) (lf 7449976939)) (node (node (lf 10134659219) (lf 13892780056) (lf 10134659219) (lf 10134659219)) (lf 1062946280693858444) (lf 46734814781461) (lf 1085498367919390896)) (node (node (lf 7896026202252887867526) (lf 117659958689846) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1499191) (lf 1008925627771322520) (lf 3195139)) (node (node (lf 4228112411) (lf 17047347326) (lf 4228112411) (lf 4228112411)) (lf 17114325175) (lf 140202699612375) (lf 3440955))) (node (node (node (lf 13490069641) (lf 3539325) (lf 13490069641) (lf 13490069641)) (lf 8486322024707295297670) (lf 7315628109) (lf 68726792429613)) (node (node (lf 46731190542357) (lf 10469629980) (lf 46731190542357) (lf 46731190542357)) (lf 1450033) (lf 9002984002601856041108) (lf 1728691)) (node (node (lf 6789122479188201341064) (lf 126456320278586) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1515577) (lf 68725718605909) (lf 3383707)) (node (node (lf 18143888220177) (lf 16107962464) (lf 18143888220177) (lf 18143888220177)) (lf 104465954111648) (lf 123709890961569) (lf 3342667))) (node (node (node (lf 918828892453707908) (lf 12483354682) (lf 918828892453707908) (lf 918828892453707908)) (lf 32438613270563) (lf 909391) (lf 139104127590605)) (node (node (lf 99516339658901) (lf 11543371820) (lf 99516339658901) (lf 99516339658901)) (lf 1466419) (lf 1777753) (lf 25233653816)) (node (node (lf 120407060603027) (lf 15435874371) (lf 120407060603027) (lf 120407060603027)) (lf 94905178124558541550665770) (lf 121510733455517) (lf 3375385)) (node (lf 8264866511433774596240) (lf 55531042086981) (lf 15504007331) (lf 3490139))))) (node (node (node (node (node (lf 1335429) (lf 3318163) (lf 1335429) (lf 1335429)) (lf 87650737709102135901454371) (lf 117111478853765) (lf 59930162274341)) (node (node (lf 1187975) (lf 1105999) (lf 1187975) (lf 1187975)) (lf 102815948431523) (lf 1712209) (lf 8855504637150434525356)) (node (node (lf 99516339626117) (lf 125355869110316) (lf 99516339626117) (lf 99516339626117)) (lf 3959873587) (lf 6510288983) (lf 8255266875)) (node (node (lf 981886983952621714) (lf 16913031292) (lf 981886983952621714) (lf 981886983952621714)) (lf 102816351084699) (lf 139103322218701) (lf 3277083))) (node (node (node (lf 11074084997) (lf 3441003) (lf 11074084997) (lf 11074084997)) (lf 10773132750418740527108) (lf 12101460469257547055112) (lf 16175128805)) (node (node (lf 14026940557) (lf 17046683655) (lf 14026940557) (lf 14026940557)) (lf 90673421238059478307651596) (lf 6107603027) (lf 9372026984762366017742)) (node (node (lf 47832447049751) (lf 126455917625396) (lf 47832447049751) (lf 47832447049751)) (lf 11363464596172608782372) (lf 119311441764553) (lf 140203773386943)) (node (node (lf 88521223348365) (lf 15033172047) (lf 88521223348365) (lf 88521223348365)) (lf 1564735) (lf 69825498701911) (lf 3473717))) (node (node (node (lf 1368199) (lf 3424633) (lf 1368199) (lf 1368199)) (lf 1368103) (lf 1794253) (lf 16040960235)) (node (node (lf 12013723795) (lf 126454038577176) (lf 12013723795) (lf 12013723795)) (lf 7449600047) (lf 12544182333624451366932) (lf 811059)) (node (node (lf 31337759301641) (lf 138550679928886) (lf 31337759301641) (lf 31337759301641)) (lf 11437260579666835947558) (lf 6107586587) (lf 3285391)) (node (node (lf 12819112095) (lf 16107864148) (lf 12819112095) (lf 12819112095)) (lf 140200551866543) (lf 1843297) (lf 3350935))) (node (node (node (lf 42334217805837) (lf 10200743943) (lf 42334217805837) (lf 42334217805837)) (lf 1368201) (lf 14027432077) (lf 132507057873125)) (node (node (lf 46731190509573) (lf 125354795368476) (lf 46731190509573) (lf 46731190509573)) (lf 16174686383) (lf 12617996333166656897094) (lf 16443547861)) (node (node (lf 7969822190145161560200) (lf 13423370312) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12416639157) (lf 53332555767837) (lf 3162383)) (node (node (lf 15100813471) (lf 138553766936676) (lf 15100813471) (lf 15100813471)) (lf 680003) (lf 1013431976714698912) (lf 3391829)))) (node (node (node (node (lf 1335443) (lf 3391845) (lf 1335443) (lf 1335443)) (lf 11476983971) (lf 8412670172895966150788) (lf 13134568224772871192612)) (node (node (lf 1302663) (lf 14362001415) (lf 1302663) (lf 1302663)) (lf 129204361715875) (lf 132506252353741) (lf 1957999)) (node (node (lf 6641530511650192507012) (lf 139649520484396) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12282405043) (lf 5973401625) (lf 68727732019293)) (node (node (lf 85835946946058649289785356) (lf 13893173320) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 102816283967642) (lf 121510330736797) (lf 3391779))) (node (node (node (lf 13221601413) (lf 3244399) (lf 13221601413) (lf 13221601413)) (lf 15369281699) (lf 14027399365) (lf 1892553)) (node (node (lf 14027071633) (lf 98966247473176) (lf 14027071633) (lf 14027071633)) (lf 130304007577771) (lf 102157552558725185994768402) (lf 132507192107217)) (node (node (lf 100615985504407) (lf 102266795671606) (lf 100615985504407) (lf 100615985504407)) (lf 11363464596172608667668) (lf 119311441666201) (lf 140203706269886)) (node (node (lf 720662262378037388) (lf 15435874383) (lf 720662262378037388) (lf 720662262378037388)) (lf 11732696719070832476190) (lf 105785658223678075989245982) (lf 3408183))) (node (node (node (lf 40133852274697) (lf 3539321) (lf 40133852274697) (lf 40133852274697)) (lf 10847144907794593103878) (lf 1794243) (lf 16040943787)) (node (node (lf 29138736029715) (lf 94568469331996) (lf 29138736029715) (lf 29138736029715)) (lf 16040468655) (lf 121510599237781) (lf 2007267)) (node (node (lf 84628054252200188107194376) (lf 109963645616186) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 105015642742935) (lf 14832853147) (lf 3350935)) (node (node (lf 14966579355) (lf 125358687682646) (lf 14966579355) (lf 14966579355)) (lf 9371806279240076607646) (lf 123710025212121) (lf 3375433))) (node (node (node (lf 112710479126669) (lf 11543085063) (lf 112710479126669) (lf 112710479126669)) (lf 1351817) (lf 15906611405) (lf 139104127639725)) (node (node (lf 86321931657363) (lf 139648446742556) (lf 86321931657363) (lf 86321931657363)) (lf 11879686289) (lf 12617996332616565440534) (lf 17114783975)) (node (node (lf 50031738724379) (lf 14228676692) (lf 50031738724379) (lf 50031738724379)) (lf 12416639129) (lf 68725718556701) (lf 3293455)) (node (node (lf 10805813393) (lf 139653412798566) (lf 10805813393) (lf 10805813393)) (lf 1728707) (lf 7181475939) (lf 3539285)))) (node (node (node (node (lf 2483101701) (lf 3539301) (lf 2483101701) (lf 2483101701)) (lf 1351717) (lf 127008023060679) (lf 15369543845)) (node (node (lf 1695919) (lf 15301640199) (lf 1695919) (lf 1695919)) (lf 1053944579064422562) (lf 123709085524113) (lf 132507192090855)) (node (node (lf 7822230220957683957892) (lf 13087703092) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12550856883) (lf 5973385289) (lf 16980541676)) (node (node (lf 85837127663780156267462668) (lf 125357748158536) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 33539064438813) (lf 8265136760400524181660) (lf 3211559))) (node (node (node (lf 7231862348606289805445) (lf 3482023) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11611185285) (lf 647245) (lf 1974473)) (node (node (lf 1543675923) (lf 13087473688) (lf 1543675923) (lf 1543675923)) (lf 1062946280693907620) (lf 14698602707) (lf 16175177937)) (node (node (lf 118209782210711) (lf 12214460470) (lf 118209782210711) (lf 118209782210711)) (lf 9002839869819446395028) (lf 123709622395033) (lf 1024097)) (node (node (lf 990879889489035404) (lf 16912449615) (lf 990879889489035404) (lf 990879889489035404)) (lf 17114325179) (lf 140202833862871) (lf 3522871))) (node (node (node (lf 10268778629) (lf 3416479) (lf 10268778629) (lf 10268778629)) (lf 15503581351) (lf 1679437) (lf 59930565189677)) (node (node (lf 46732801122323) (lf 10469531676) (lf 46732801122323) (lf 46732801122323)) (lf 12819226791) (lf 9003002018649834406084) (lf 2023635)) (node (node (lf 119307817394327) (lf 117660227125306) (lf 119307817394327) (lf 119307817394327)) (lf 9076626847213796245654) (lf 1810525) (lf 3514795)) (node (node (lf 8191210140627843104918) (lf 139652339056726) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12752191664) (lf 123710025179297) (lf 3244363))) (node (node (node (lf 918820095555379332) (lf 12214255623) (lf 918820095555379332) (lf 918820095555379332)) (lf 1400875) (lf 663631) (lf 139104396091597)) (node (node (lf 117108525670547) (lf 11543273516) (lf 117108525670547) (lf 117108525670547)) (lf 1974449) (lf 9076770979996205891734) (lf 16577781943)) (node (node (lf 102815008792731) (lf 15033983072) (lf 102815008792731) (lf 102815008792731)) (lf 1515673) (lf 139103322218715) (lf 3178773)) (node (lf 123705863905425) (lf 55530505183301) (lf 15772459235) (lf 3490135)))) (node (node (node (node (lf 4630814725) (lf 3457383) (lf 4630814725) (lf 4630814725)) (lf 29140078338053) (lf 1646665) (lf 1612349146651181126)) (node (node (lf 2214731785) (lf 1966087) (lf 2214731785) (lf 2214731785)) (lf 59927477723173) (lf 8855378520966094717072) (lf 140203907735727)) (node (node (lf 47830433718291) (lf 116560312827956) (lf 47830433718291) (lf 47830433718291)) (lf 12550824083) (lf 53332287234073) (lf 2089087)) (node (node (lf 121506840682651) (lf 139651399532616) (lf 121506840682651) (lf 121506840682651)) (lf 68723570810925) (lf 9298167940976408625308) (lf 3522861))) (node (node (node (lf 319495) (lf 3539315) (lf 319495) (lf 319495)) (lf 99517413499013) (lf 876635) (lf 8255283307)) (node (node (lf 10403094675) (lf 116558433779736) (lf 10403094675) (lf 10403094675)) (lf 1433647) (lf 48933972254741) (lf 1007715)) (node (node (lf 7896026205551422750854) (lf 123157516910646) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 34638441930791) (lf 1794139) (lf 3219847)) (node (node (lf 4228112407) (lf 117661971955796) (lf 4228112407) (lf 4228112407)) (lf 17114325167) (lf 140202699579551) (lf 3522875))) (node (node (node (lf 13490135177) (lf 3359103) (lf 13490135177) (lf 13490135177)) (lf 12416508069) (lf 100344827939109294114897932) (lf 59930162339885)) (node (node (lf 29138736029701) (lf 13892812828) (lf 29138736029701) (lf 29138736029701)) (lf 11879702701) (lf 9003002017000365523092) (lf 1108019663920054450)) (node (node (lf 7969714099905612644488) (lf 16107651130) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 31339772813337) (lf 51133398294557) (lf 3178761)) (node (node (lf 53328528777241) (lf 138553498501216) (lf 53328528777241) (lf 53328528777241)) (lf 12349472928) (lf 123709890896033) (lf 3440973))) (node (node (node (lf 647185) (lf 1105987) (lf 647185) (lf 647185)) (lf 58827831877675) (lf 1712335) (lf 139104127590573)) (node (node (lf 117108525703317) (lf 13892943916) (lf 117108525703317) (lf 117108525703317)) (lf 3691421747) (lf 53332287348821) (lf 8389615723)) (node (node (lf 120409073885339) (lf 15436636262) (lf 120409073885339) (lf 120409073885339)) (lf 94905178124558541550665754) (lf 139103053766813) (lf 3408153)) (node (lf 1335331) (lf 55531042021381) (lf 15772442787) (lf 3244381))))))
set_option maxRecDepth 524288 in
private def p2313460 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b66510832a95af0bfc1b0832a95ab0ef4569c6f30e552b4615a82b708e601da567c3b501312b3640988370fd52b2e12a8ac395860ee4564c6d906b12b1e129831906a12b1616681c701312b0e1dc83508f131d6c3c4479d906e1e72560c6371215284e509880e957f0b9404c4abd90ae203a55dc51315422a4255cc22d06652ade1db838a956b0e8c1cb896095670c4c1994ab1876e1cb2557c6790e2d1de625984da8e971d2c3bc4aad83f2057a555c503094a131a554c3a10ade1c4a513c6e3144d2a9e3728334954b0c54551c0f106692a8654686fc953f0ba411a8a9d86e209d254dc2e905ee242a54cc7a70eaa204c30647518ea22a5e42286fc952b1b8433f8716952714d407981629523159c28984c8951f131c546ca2d108920663ae88190c3d25be4b78014951712943654a898bda1832543c88d13460262408c84910212a164a6887d00292a0e31b89c6950307e44ec4a7f923218dc4944a7d8c6e279253dc6e50dd6272253cc1cf030929de0a487ad10c21df23b4c08508821da442987d494eb0d4c1ab81d1027529ce2c8871894e3160c26d480990162022537c4b109ed29b618a80f906692076424881c8f6f1d6c3db485f90c2217a535c849108d29a6524884294cf072c062813894cb12c427a4a638b221c723d8c8490f6129862c4857908a9297e287899294431d6c3d549f7896213c23b8c14b0eaf1e8c42b877e8e7f1fb43d442f981e612d426d412793ee22144c7869f146e24d409382f906ba0d8c45c82f70eae0f045128098879320e436542f9824e0f244ce89f70d3a28dc49a86990d3e1a3c39f872d0de20be23abc37314c20f7217cc935144221343ab8781108a1d4440788430eba20643d68993110a263c17c80990ee222e41ba8a0185ee07941ee47719332048c2878a01048e0bdc1b883dd0ee229560ec804b0299293e04280530ece21443af4a1b82ee0e2a50bc10b06710be617c8a5094031884363834a8e7f1a74442898f0d3e0e9c39f8843108a1d743a887ad101e0f041db8099129e0bec1838347048e0dc43b880a907bd1dc64cc8275046a23ec10b823b132e17b4500474f810a1d3c3b84127879226744fb869d133228dc49a869f0d1e24641b08a1b024e1e8c3a888450e7d049e50b893505fe0d840938326942f0e545274127949e0e9c49a82ff06c222144c7839506520f0400d809901361cfc421875d0f5a2064093473f931e22141e08a170131049e4c6896511060d241a380b704960924000873d0c661cfc4cb87690f9a17b4042861f024e105250dc9f70d5a1acc51b893512320d841e4899d0d3a266434c869f0d1e1cb43788a21108a1d4452a894f05fe0d8451088450ea21e8c1ca83270652006c421875d107220643d6899307b6297c50d4a6183ca07d404c4a5f8e060bfc1b08885131e26344b288830bda087430f86210d96092c25684e500020d2439e83ab0e7e1da4042809b0132079c39b899494bb05a40eb4a558f461b6449a891905fe0d8452e8217064e29541ed4a5d8f461b6449a891905fe0d84442898f0c66265c52d88fb07160af41ed81c3014a026252dc39f14b308841934a2194421bf252bc20f04b92956442898f07420e2c46d81c314a707bc04c4a4d83ce07ec04c4a21932622144c7896709fa28844fe8503013226440f385e90bca123c2ba8454942f285c39b81fb1329285e37e8737142e13f42f4899494731eac37e875b109d28de37983bd0e59280632e860a90ab287442c47ed8eae1fb2414c30106511d0e15e82bb04120a5a3a0c5750b02115239dc85710a9199624d85e687932934366872d079228da31fc06d05790f2652686cd0e5a1b9448c8a390dc2265c4fb869d13320e9c37189910da222144c7896708361a6434f82ff0792264c27884fb09fa046c37e83490c0f291c42143c985fe28e42f683a70e16263c4b389651106140c25286fd108621143ae87510f5a20e43d187e7101e0d241a386cb024a049c12582490792194c31f8607065603a438d8a0111b5181e11082250c0e0004261873908ba1cec4148664879322144c7898d12ca220c3058609044a0ff4000873d0e821cfc3a187690fae021404d80990792253c3838709088129461b883d6949b29344fb4a4f876e253a526c6ad0e2d292e4068a4990c22062523c8610f5908361068600948b06640c9806502da05ac521c001010a1cf442987689483000451fc7430e8128f62f6860b0f4e28ee41b881294730d8451bc3bd126928d625b84fa94670bfc1944a318af6163422a4a2f82360d22516c8570fcd28ae1fe8a29800211043a088410fad289e2c1871493ef1ca437989350de2264c39783a7110a263c1e083bf076e02644a782fb14420c1c4fb86fd10861d743d68349024622e41bb8a2583ea0f7a4fbc88512ce0d741b08363123227dc45c4a2386ba0f7a510c4fd13fa287e24d81fb0bd128763a987a4943718cc4cb474d80021d3c3a64a1986ee0f7a50bc885131e1cdc4ca83c10936026250ac8551427215c4224a11908a283e42b87a2941b1cdc4ce4a0b846a0af2504c3850575281e0f983da940b253c4ad895507f2130a501c209052611462288014940315fc2c9845493ff13a4364834893fb27f4283851d132527f64e6850b132927ee2838521118127e620284d693ef1b643668333066a03c4080822d0029) (q (ReplayFast.packedGroup 6 0x2f4e39889f297a3074404c4bcf87760ee404c4bc58de216dc2f484971789204e4098753064d2f36381837c979717442dd8b290d792efe5788b3d8b761cba2cfc59f17422cf43798bbf10d222f41de836b0e5a174c2dd83dd157f0bd455f4bbf86de07e41de8b3707ba0b945e485d10b9e2efa5e4c6f30e590f361e583cd01312f1e0998164978b2bc43964b3d967a2e844648b3d0b3e07e41bb8bbb05ea22844da8af107b12f0e3f888429783260c22a4bbf8bd2120c2dd8099008a010c0b24bbd89fa140c2f484830b6e16ec4488098967b167c5d082f7167a2eee0fc8a18977318cc3454bb780b202ca59ecbb7073e21a445e88b106c20bfc5dd8b3d077e29345dc4b3d91620bfc1b088bd10d222dc59e81fb177317a427e8bb8977716dc4608503177318cc508822111892cf617b8bb90ba6152c2dd83dd01321a7c35e8265167a0b6a5dcc72f05ee1a7c52683da976f0bdc2ab847f093612542ef848f0ba2286445b8869116222e41b08af10e5e1cb434c86f108aa23042bc88ab01d2145c5b44bb58d9a1ca25d9c2f717630edc1ee459f8e6e167a5d7c4a509d52eb632e89e4888b111422785948b3f2e842cf88c29757140c37e459f8e1612ec2cc81eb135222541bb859f077e0f0404c8ba985ea0f7a2cfc3770e1612ec2cc81eb07ba0bdc4ee45998b3e111c2cc4ba186ca038c28d8a3917412e9e1b28ba58f46215c5d1c84516a12e861cf855706521b245b34b9f90fa02625cec36514712e6e3278292973308ac14382b4972f0c041ca832c8e73214439c80008ec721043b14a8d951a130a5cac6f3079a1caa2fec6ef0bfa1b7a5c9c6770e292b2e1b58aca97230ba41eb4159815200940ac8060971f0ca439f84c4971b11c403b4b8b86e20cc23eec7dd08812e261888338970f0bfc1a54b858dae135a270c6eb066e1b7426e44d989b21b4427048138d861b1c38988130c152e0e2f985f514512e0636084c496931ba45a44b7f85fe2cfa5bec121023a290a5bdc2ff065520a61ca882895170fe45454b7986562dde36484c4962b1c4c58a84c494eb094c53a4b7582460d225b9c4130c45216e17782e10131204e42d88128f070c04508475b8eb61e0a5b8c5ed0c3d284650886fc8f5b073c0c3475d8f5a1d745b7c8430df90b26164829496db18dc4cf4b6b84b20d4a5b4c4a516cf1bf454684c4969308ec1b883328483090419c480f969227a23a8c751101d2d9609a83568faf1f5c2204b6392920d8c37e4b618ca613245adc5570e35203e3f3880f16b52a2e2f68608907317b425284c715161f9443088388b9317240a44b5f81d22d762b38b5896b7183436284c696b314445aa4b578b4217325aac3f909912d4e17482bc96a3146c37e4b4f8a2e1bf25a6c63313d12d2e0f5871b08e606da5a4c63313e505560aa827495ef0fe457b899e968f28e419447d984a60d4a3a3c4410e8e1f623d2c07505791e06168820f052d1d5640587808ea71e943d387530eaa21644098b458e261afc3054b4382660d5a529c3610a3a1bf219dc3d707be0f04529433186621b4c19d4a1194220c9a598c57b16611fc643087f096830c5c1d8838a967f0e7c1934b3d88de192c22a4b3b817e2ce62a78184966f07d417a8b24966b0c4419947c58db21bbc1c4838b0516073c354872e8edb1db441887c4966707243bbc0ad013103b600080ed0e7221443bb4b318966137a597c1e703f62b82596c12f01312cae10b8326963b12cc26b4a1f877a1caa3a0c6fd0e8223bc39a873111ca23ac4768a1f146318dc46d4a1f943e237c46c85170a16238447185b11461287e27e8a1f11c2160c2f285e303f21254455852311b5287e27e851b0a2e22ac58e88da8e831bf427e8a1f11c6141c287850b11ca22ac46d874111d62c7624a81f90bd11d0637e8a1f11c6141c472850311c2142c46d850f115613f447585bb11be2364436849503f217ac2c0874116521a6458e86bc96530bec1738098963b237c436866b163a026417383bf164b0ddc1ee4b1d91be236443682fb00b602cc315807d083a00bc21a4a318dc6160c38a86691649287e27e88df11b2287c47285130e6e148447088eb11da22ac37184b1163a16f45188b278cd21c5a518c6e31462115457284d6963b12c437186f111be236427a87290e5a04b434c83b7163a28c42aa8715164b19dc22a4a1f8de216dc47584fd11be21b4394872d0d3e0f0450f80989647126c2f442cf815a0b3c04c4b218bda182a58fc349068e049412582491485106620e862f08312c760e681828c7b18f43208608963712942744b19884e028c212451981c6146419486c9098d2c5e382837c962b21643f4c8490fd12bf61748afc96270eb41a44b1183f20f7a586c28316192bfe1418afe961f1be41aa47d58faa1102586c3c307112c2e2dd872c96131bcc1aa41d782ee075a583c92f072223ca582c63713b92c0e2db8b018de21cb257fc17701312bf6115827495f718dc4a24af9850e0e3a57bc63713e52b3e1d98ace95eb070c574c38b071e071c5744a738dc629ca0f6c58b03da2bce24a85370bd52bc61df83c101312bbe1d8835495db1cfc1964aeb863e0c7400a4ae985a60262573c6530aae1c52572c46b08d21c52571c6e506652b8634f809895bf1a743954add882e1bd427b4a4b9496183242dc83710b52b6e129831906ad) (ReplayFast.packedGroup 6 0x56602181589677068c59d4a67808a299a611c5ed0c4130861de83dc906b16dc2f247c7894a048c274477b8ef61f1c41a4c1f84ae0b6a39ec73d0001015602a8274983b032c0d8428985120ada60dc68f0c4130664258a3b0c211efe3e487be982f0dfc5ec83268f1718dc3c54c0f8c66256a5fec37f17b31e843dcc8610f712b160568ac4972b21643894a618d8e182a51fc13506a91e162db84950a56178a3bfc5bb0bce1ad635a872e879321841e442e385e60b8c04c459f850e0e222ccc2eb013105d60ba8001147e1e12222c3850569049e2cf8127088a2a6c2cc476d80b22edc0b38471005601f22ccc599119e03a41d0855709761c2c5ec88ad0a360d9460945998b3223fc43888f90e6e1cc4482890b121e29845948699172916662cc836b07ad16661de8850888b049c22282e90b31167637c813706a9166638584bb0eda16642ab8c0f17fa1cc42ce8c05182e174c5e4877e8f470d4c12a8a4c8eff076445488cd149a146c071836515961e8c08d88570efe052260bcc0f17fa0dac1ee4c138f561bf23f3c54b0e591e8e3d187e68f57213c42287c910ae1eac3f3c7e716ef2ddc194459d8eda166418b83db17f6304c526859d0506305623784710575304e022804711521bcc1ad4bfd87620ef439888cd12c6146c071836517f9304600580450006010c08b815c981f1c2c25d8bd997b20db41ef4c098d3e1af2222c127088a0ba46044c0d826613ca5cfc953173d30260f9836b07bd2fe602f816695f71a643954445888a0ba409387370e622bec1de89e095f71c2c25d8bf907b607bc0f18afb01321bcc5d08c078d3e1caa5f6c46308de1af25d0c73713b92bee39b89e0888b1cdc44a41278b3e2bec09388f311f6145c2228bed119d211e323864b18121caa222c4450b3e049c47f88f914c22bec47d851711e60d8443885570976242c5d088f5072a1cc44878699108e2e9e5e5872f15e20bec24d86bc908f194c33388469743167c0938445121623fc0f9887110922146398890e909321445e24127888a2bec25d870b0e622e843b68127126a21e44a2894911a62f5417883a101d22f144978301144613e628b8b46824f0d8417f84f9180a049c4cd88eb0a2e301a093c4f9180a0bfc1b0884911b6267c07483290f46215c4228a050a06264c2db8126940b0d8437e48498a2e2e9c4248bed10d9212638584bb0eda301428b82ff06c22f544248a04979b01640ae4a0585e230141ed83a70dfa2844421884f042e21843e482b70f721eac13b832901d22f3446a48498a2e155c25d86530cea211e37e8847108a212442b88590fce1c4c3608703140930161d0839511a913e638584bb0eda301417882e105de22844f98a4d09f1301638584bb0eda30346028885133e2f545e24c0d914227cc1db83db0ba62934396828318131b641c44c058e1612ec3b68ba7076e0f6c2e981e717aa1cb400586d917f62ef60c2838a974f145c17f8361181223ba5d0c55703e62e845d3848508fe023404b893912a626d44de8bbd06c21c0c1ca82f10d7a194c5f0c6fd142b28543894ba7980a2e9c442896713362f844cf4c05926621e44a2894917c329841788bef140e126c5784ba785d20bfc1b0851717422e9c440887d114222a45308703072a30125d3c1f307be145c5d08377174e257c5f088c8974f281c6068c0f174e2bc424d8bee974f0bfc1b088cd12c6038c1ca8ba70651303e530898b15e20efc0368742981b06243358a61129a22dc5f0c39501c62f825d0cba1090a120c4de8c0b876e1cba5d0c1f317420bc417082ef114213e44f94ba1940e0edc45489f3131629843358ba098130e84603c0e9168d301634c866b17de174439787290dfa0e9c36a88430ca2218413b87b906f92fa631988ea89f30edc27c8be8974329841458ba10575300e25e84c2888b167c2228737120930064838bff8c66242a428c3b705ce2ca40bb838d07161b6418e8b9b0e55111657d878b09761c2c39b8731112a24fc4ee89e106c20bc442888c301c611144ac8bfd947220a2222c599076e0f6c0f781a908892146178870b17b228623b3c76701091e2e28b851313291d9e3b388510f152c2e0458089079d1f1607188cc89f31f1458544f389e61b5c27c476d8886112c2ce43af875e1db404244458b322fe4222819f03c60264141838c95ff144c28d88c2888b11142cc8aeb15fe11bc2ca4aff97f211142cc8aeb0b2a11c40d78aff05752bae2a78bfb035e01cc5754bfb8a9e0e2a5fcc443089616525fbc67b0d792fd61b083651161103e1f5840e978b0edc1ed494d929a298446a4afb95f618dc5e24bf3831216725f8c05d01652fbe34c866b0d792fb61d080e917c30bfc1b08b4697ab174c0fd8a4d15e21a7c3974bc58e621cdc2ab870b13e627745ea8bed17c22f144e94bed8e6e27742cf80e901c623ac46481f317d72a6c50c4be995e2026417083da97c30d845b44bc5914226d439b89dd0e6227cc17f83610a562f140fc81f3119223ac0718ba707420ca25eac8a1136a12ec27e85030a36274c4648bd9178928be1d38a2e819307440644ba180e60694575838e897b1b1425e860c8b3f2e842cf8be117a92f9e25284c497cb032c0b04be3894a2c525f0c7370e62278446681f917bf0ddc5eec2f707bd2f6e12a835297b307ac0fc859897af00c408b4bd58b3e))) (q (q (ReplayFast.packedGroup 6 0x32a60e28138994f135c652c4db194700cc2064ca18b02123c2f54c9f8aea16cc2f24b2d81b60e4c194425b86da2f3c1a9835504b62cb25fbc4ab095a28a2249c31906360faa179c2f309262fda64ec5b713ed1a8e351872a99370bc41ef4c998c121b1426147b58fbe1ed264bc2430fc532564698107104d324e2828be68c8319041e443ab87560ea43a44c918ce6199c3b74c8f93c2267c4eb84950a5617aa31fc2ef0c7d323625484c68d371a6c35e4c8b87b20f7c1778af09913041c07a881e990f0c2c2f8878e990b17bc3044c6d860e0484636482b8d321ca2331c7d70be22902220c663088220aa641c4a709853206291899098ff0c3c584c3bd161131f647280f5020e20ea63dc315104d31e61f383e3098531de4d58979112e1da263ac6e50e31315e1b383df18ae0f623bfc3db0efe2ca2639c307069117e62fc861898e31ba44f34c6f860e0dfa636c3ab069131ae379830f06ce0ef41a94c699372004c0048011106d21064d1884098cf1b843388714987f318461f4c65891e179a631c6790d022f02630c6710cfa2f064da8bc0987f27944d686770026002461f467f8cf219fa62fc4950bcd31764858671120d2006187874786ce0cca2a0c541098a20043a34c5b861e0d9c19a467f8cfe27921f8c3ef07e21b7a3e1c0010f85316622d84c89003131422c84c68e8f1d1c40085728a93129c0b7855f0a8215222d5c5410b551d9e1f383e3098d15062538541098907863b381e098af0eec5944c55894e1564262484180122102629c16d070531461ef83d90776216a615c0091855313e55e87d0989b205c3064c3b923a30ea625c6470d51312605e813a988f24e400980090022209a3bec7f10ef9311651684c89887145406e85670989172609184a50a2a1e843d487f10eaa1fb42e44c2d8bda188a2e4c7c70b9213123b7c009185916a633c871a8b47168c2d487688beb09f42fa876e8eb312a408e8758988323fc4858677186300246184c3f80221fea61ec4a9098930ee00980110012209261cc0e3065130760b48c1c986f0c4c1188332986b0c5407a83349867046c5894c318022004c3f14c2f842e0cca616c01300222a12615c01300221ff2420c0131081290e13c8a42985301b415a4bcb893617aa52fc2f107b5295e4d485211179293e18f84d913f702fc1c549f99062143c405498b90761484418498793f6273428788c293070bfc4408329141e1eba4bfc8cd0a46267a4bdc97b14be22e24bdc50b0a4623024bbc9771186148c4ca49778a42147445c497389e613d437a841a92df0c7c18e844e92d71b9c4fc496986060c14520496788de11ac26f485790ae0e2a499c317078a0e22170c2e105de22da48bc5ef079123e636c838a91b31b9c30c48b7959e02640bb838c90c3153c430888d863a0e3a444c6d30dba137a440c2ff069121b617f834690c3113c42b831f071d215e0c0844e90a7268c143828b00122106008881e907f0fac26f483d811e293a00ac8a1002920ee44a883a906f229441b483190d220c2413c879104d209643a8824903f22344b7480b9122207a403c89d10151ff643688068ff722643fe47f791521fea3f1c8710fed120644287e28833120420c4455911211523eac8870fa90fb602483ec87c321fc1f047e1808e295a20ec4810839106e240841a882b22243f043e588f20f9420a445591021152009c01308a9002600484548023004422a40159306005241dc977002920de4c38014906322dc00a482792660052412c9170029207e4b98014901725fc00a480791b200523fec97b00291fee4c580148fef23e400a47e392ce00523f0c96b00291f564b48014889f113c00a43ed87da00521f0c3e100290fbe1f7801487d70fac00a43f187e20052220c8070881021640380848003201c000474590621d123ccc8410f311f2642987d48e7b214c39e42078f92081a05dc7c9017500863e480208f3f1f243cf478f90ae1e3a3b5c8570ed51eee42b87ba8eeb202c3ba47df90161fda3e9c80b0fa51dce41b87728fb720dc40f478d90c21e322a4c8610a911dbe430876e8eb321843ac46cb907a1b2a3c8c83f0d951e3e41d86ca8c8b209c322478d904a19122a4c7fb0a911dd63fe8548895f1f8c257445f8fbe117a3b9c7e108bd11063ed8440840f1e44103476f8f1a081a3b5c78f040d02ee3ba80ba8eb31dcc05d40858ede02123a4c76b010900863ac802080031d2400047458e8a0002522c39714892bae2278aea9707120c5e54849984e21225bec03d16f92da61f48b8295eb140c5b44a4f812a2bd201dc03b149d1f1e28287c69697164c5a54a0186ee2802613c2f1178930960fc8af2929b254c4a6441987da1062586c31716192c4e1838b12849b00fc126424f807e093a257c3e7095d1a5623e86948d2711f434945af88f616ba2d5c47b0b5516b623d85ac88030f8c20040538076014a028c03b00a110560208414825300f409442cf890a0b3a599c48316652cc63718b3094db1bac53640618086018224fc47f093d127623f849c894311fc250413b808a04ea09fc045027d04e6022813894af0b4452b46a9890a1aa212ec04704b9170e24185c2881b0fac20646a7890a1a9a106c3f1041918061f886008b8b120c2e245c18906170220ec3ed08391aae24286aa88370fb420d413d808a04f25cdc2d51735) (ReplayFast.packedGroup 6 0xe7465c4b1d848e09d2331c5ef0cc50d661bb82f505ca2f3c04c812f06b12b860958a92958f04cc37c852914dd1ac6131873712b1124659b8a0115c1115e1b08d0084c7115c3588365116607e41b0892f06ba0624191860312a621f462888f5158e07e44a9887d04c630841ee8bcf07761242563c221073a1ac41b288b30a5a14dc2998957129e25541fc80e919561fbc3f58a21147633b4196449180b2059c0b2834f017a04cc13a8031022e1b8c2c185eb0bca125c24885c5081a2c72131c95310fa0bd41728bcf013204bc6828ac702c2015c1318a8501820d42358ccfd1776115c3588d150df9252e3778d0a8d631ac422bc45712c11ac64a588b30d62345628d89551a271b8c675c5830e31252e4228abd109e288443d88f5073a0884193832f0d8e03a430589550ca6289a43dc37705d22c42358c845145a036c6898221043a089447a860512aa1ac44a9887b129625442ab85870aee1314264876f0952129c1fe8cea9a27211455e8a2d109e2884197832b0f961b1c36489550c1613143298b5a88af0e8422b425b8dee096a688c3f90a2e1d42687c69915a91f2e1ce860511e9100639c87cb08013436509860a9a171a941df872a9a0b0dbc09781649533136c26b80cb07e62a641974d0388ae258267fc6f109e133e61938ced8d8e1832660c21d148132e61108a10995703a4607c3f915552efe2c98b92965f0af415a866b052d1e8e0f787a28f4b0bb43d2494d8dc6332a3d1c1e301311c3637087188d6316a44af466583d62862302c6e319810b3e1de86f307b20f5c67682ce8233152c3f381190e5113be2db872888af254c43e87370e6225644af896309de194c332845706ba0bdc59744578e6e25644af873112c613bc332865312a621f417b8b2f177e303c655869908ae0dac49786370d62253c2f387a31299115e398896312be21f44a9873712b213bc329866505ee2cbc6078cab0d320dac497837112260bfc1bb88b30e1a21ec4a589510b6616dc3b7895708ae143c31986fd1422256c4218605044a087432a8bf7079132ae35e872f093616ec04c4c0f8ca6254c34f86bd0e5e123c31982650b66256c16d876f0cba0a1447a4bbf949a1a7c35e85d90e5d2cbe1ee8b2f149a176460447a386e20ddc48988b305fe036c2918b468ccb194c4a9887d07820efc5788b29149a126c35e86990e4e19943d18955024e244c319837112b6322c67f47a392a616042ba876e89df257c277862d12b913be3d189550e62258c4af873712b2254c43e84ef06ba2efc607869f149a0bdc1ee4c0f977e1cbc5df835d12a621f42dd8b2907ba07e452688b306c60d9449789130de609546554bbf86ba254c43e83bd077e2bc44978a4d06c60d8445989130a660164082816689df21f44a9873712b2257c39889630f46255430d8d0312ae34144a784130a161bf44218845109a291c3f8873b0fa6303c67c85a10b66139c25186c10e26155c2778487093617542128af107e61cac36684d689df21f44a9861b1a06255c28586fd1086292420987f109ce1b1430f8623058a12b425184ed05ee211455e8a4710f6252c5df86bd12b632e43048b2111ea0fcc1fd820104421cf448987970dd6093426f834509de04144594cf98f462554398896312be1cdc4ac895310fa1cbc1d383bd077e2bc44978a4d093619942f485570a661c4c45986c316e9303e3d189551a0a210c524887d12a61cdc4ac895f0e62258c30d8d0312ae253c209868f0c3e17b46074bbf92a621f467c8c91177e1af2648c953192133e62d985750e5e33e42f34d099642341e50986fc9a0b18dc4af4d038de216dc29289f7083612542f48bd50bc533ce4218b4e8f471cc44b1895f0e6e25644a9887d177e1e8c66ec637129d32e64a98bef19e52efe17d8b290d662efa3d1c73712b21e8c5ddcbbb11651e8e3d18cb906e21e8a65cc35d122632e44ad851987f214644228cdc8f471cc44b1895f0e6e1e8c4ac4b2f87ba2cbc39747a392a621f431982f70c5a256c4ae8a8b157a211466e8b4f12260d8c49786f3077a0c3c3d14d0185fe0c9a67fc65d11e933f617b895e8ee3141409182ff01c61dc461c4cfb882613b22d6c8030b5933e61df8a4c89e716dc27884f3097204e40e8872c89df048c5ba86c909dd33de36484ea99eb03345204cf38cf61dba627c609189e1092678c6d709b933be3ed87ea94c329841934ced83921cb2675c63b145133a6510832699cf08dc03982bd056a3396325829699c7032c26d4ce1820a138266fc3f30c112b7e3778ade99bb0d945a74a7794ee220266dc4f709e2074c05e813899b308d45714cd7894a139a66ac4250c3e29243e74cd38962135a668c6c50c3d333e2fd86de99771ab434c8cbb0e29333617f80e30b9230e2665c7170cd232ec38c4119877e1aa2089c113000a0462664c1ef1751331e25284c509ce1fce51687f2998b038c4c14cc38c122b3656684c299831c5c38c866f19751df6274877d029132ee4a9857b197532fe0ef8148997b1f7c4104cb7866e138418a8313196d32ee2c6876e997318cc4af4cb788160faa65ac92f0e06251a657c4a50952188c39e87cd07c90b461688cae99670894195459f863a167a658c31f02f60e2a3dacb750f6a1f1a657c20f05251e8e3d183dc8a33283c5168518995b00c40884cab861e0d4a577c31715dd)) (q (ReplayFast.packedGroup 6 0x42c07e80f51162209c6b989471afa23642c48be291b323646234d7d8f0635cc4a3857917c71cdc49f48d9928e24ec065855708a617fc4468595125e32d41cc851b10c21a6432884ef0ca62f8c49e48618e6225223c1c2f712222e5c47981a30196155c43087831276164408480f709a6361c4a388270bfe223449788551282199c46c4855873e197411088548f0735f45cb88f30352068c2c58ccb1ae20f7c49f894106ba088438b86d3071e24bc58385130f0521865cb81a90346032c01888611b02251c2c883df0e2e1b841228377001e04526c3c58f0afa311a6c0c911172e23cc1cf80cb034600c410b85571b0224bc42a865d128208bc0188911104e03dc6c2c127127536061c7820b063e209a430c217122223cc2ab88790ca611bc6b88947073e21544978861188e199c1c7820b048935c62378d7090ab1c0c42a4b979b0a360242acb9710aa1c4a6c2c46f0cd6311c2bc893f0cf2360e39b89469b030bc40d481ad057a09b41ef4d7f928e1cd42c5893e9afb049c4a34d7b85060ad26bcc17f071535de1b882390661359e3258388992b359c4a38007000a06244978399072a23cc488823f192a2e2a6b3cbd11ace19e433b8669160e311c488857f18e9359e5e8800510f224e438d8d450afe311c6b98911160e0bc403982bb057a0a1401887a3035e297c0e6818697a3001c43c893917a2355438b871b0da6162c49f8d7703de359a6bbc879127221246bac7351291355633b8669188e15fc0bf87190da635541c54d738dca31d45dfc717177e35c62bf8d6f8cd2311a5e8c67905e216a40398d450afe0aec1458c468157010c1ef83d9059a02ac5e84d6d8ce6199c6344d578b6e14b42f24ccd8cf619ac6344697851619ac34b8650995f05fc2aa4bcd8dc615ec38a476786ee2f322a0c7670a810f9e1f38cae998b0d7c6624a7186be33323acc3650eb10c2606883088d1b12c453846858d0a1124346454188f61502657c6c5195d353636c8d569a6b0f8c69a411988a6046253bc35f14ed152638485488b4711ec2d14d0b8dd6342a673c36b1a9910061f18400996f001c6734bf787ce2fda596c6e7196d29d60068a74943f0d8450f477186be1dc23d2c67b0f491d661808b2c8beb0c2c2fa430986121d620c0c00b030129c63718a7087971bcc1e544ef8de213ba69dc503163531066308c40907b022441e4b658df22d92644c6f91a75318e0858c8898c319bc6314c5d8cda318233fc67f18b930c647f8c308edf254c3b744198092106220ec0490839106e024841a8f6f06dc0d8807302f61fda23ac9bd001211d23c8cb750f6e1e426b5c283071135a62a585c49acf067c5744cef87f21b3438b87190ca6155c5668a8a898f17b425284130a020fe43118cef098d35962808413094a17b41fc860d101a20543f887d30fda13ac21384c70236012c06581629ac704046b0c239066d357e145838e9abb19bc38b45098246142465f427184e20f726adc5750b02004a6acc3fb044a183223ac9bd002600443fb42b388c2127a035c66f0e35009e0358005006a009c15582b3071602cc23a819f0309215e1d9838f04120a4a0c0c181063e003c00284531aaa215a6abc8f91aab0e3c1d9829299a31fc45248cd109d5015617a80549aa70fe42634d5187620c5c1a94cdf8ca6337a6a7c6f9039510b627d842d09e9353669f8cc9179d352e33687169a93155c5ac4d47979e167404c43c3862e09541e183529a8b164c38d4d438dba13c26a0c36506c6244269fc3d707b20b943d14d3d81ba2d7253ac00f14e91e3613f878c9a7712e409a84fa9a7317b45b9442b891610aa69bc3410c4534d61fb83fb145134ce1fc87e89a1b239c0838d0c8ed70c1c2f6824904fa086c311876b103534c627587df0d9534be1ef83d7077e1e8a68ac4491a2934b60a384ec9a570c6c09d47e98e2621643f48811193134a6395872903aa1702693c4b51a4a1b7419b4d25845a08e41f74d2389ba136c234840c9a4301140238356879709541e58352997b1afc3608623197a13aa326c64d0dbd29d618c8a748fb30c643ec4d1f896a02f426f4d1d817a0d5268dc25906ad346668c892b0722243268cc395073223c20e5c0c50395345e11682390fed2ae61898ab89a2b114c2cb4d0d8ff603d44734d0b89b6135c07c83ea9a030ec41eb4cfd8c960a4a603c3bf180d33b624284830e5133764a2835f1251332e3708cbb8ce21c5a0e5c1cb027529c62928a70985703a406d88be96cb0c6c5b24ac981b60ca246fc8df18550d46564835097fb12c429286e30b06329a3bbc3010e062ff459f41c383861dda65cc963073623ba655c2d305ae08521e7c095012e0f3a559c6e904662aca551c31506e62a8a628c39706fd28d6227880b07da01143788a34942f004c50b4a1f85fe284250bc0110012115419083f090fb03a457a42898cd60a223e5c3bd07ad1ac63758a168c0b131c362860889231b1c68686fc84c7098c4ac895f0922147466e449192be18dc13189590e6a258c4af86b112c2253c43e8491109e21145108a2d16be255437187cb0c0a24bc65d8a1e8c0b0bfc1b086b112c20c9c194822101d223d4302895490fb098c4ac873512c6257c35889610d9a1bcc378892f12ae294c4228a2d1956332c4aa449192a621f452986fd125e0d941de8a1f092222ca5ddc36105fe) (ReplayFast.packedGroup 6 0x3c2258095089a11fc2418443090a2c1c605891d137a088439a8b211352205c59e8a2111be06141ce8b4108ae24e2107c9b9136a083c3df873113791efe24184851815083e13b8097089a254c14b8295000e082410782af0f7e247452bc37117162a7c31b815919351efe4dc87030ca611fc241839517322de41b5837712721efc427885d0dfa1c4c27e8a570aae178a3dfc39506021c0c24184850f7e0df41d383ad0e5e26f25ccc35d16f326e404682750c6e01841ef81f90e6e26a259ec1f30b16179a583c3710dca2ae257cccc9159e34fa0dfc1bf029122364e180e311891d5e3ab81488ebf31e406b873c8b331ce43af4287850e167a2a1ca1315110a1e0068543059a0a1c0e68598850f0a1c4464ad985fe2dd22a1c287001a001c2a1831d04562e646148075002617fc4468cab039a0262430c6810cde004a118c2310d611e0e38b846f0e311dde1d683468e6715ec2c68c468a8705fc4b78af88677034461e406f80de251216ec3b70711068e1d9838c82e3162c38c406f927201bc0f7887902e22bc416e417180de07cc49f81a302e223cc2d48d82854b118426c417182e224bc14c82a5160e0e644888d73128d0a960d1806f03e605c41528371125e2444180835d127e0cec3298be3128e19c44a08221064e1e9c3168b3c86771c6c6c1428185020ad20b8c879127201bc3d1817111f2301c16ec94903e61e0a0b8c1a302e201bc38d833b128d0a9603788791272078c59483d682e301bc0bf887912721e8c0f9893f02e2311c33b8d8282e3359c33486d9128e301c399894880df24e443c8171109225240d1806f0b5211620b8c1a300de16a44a382f110f224e40b88543036d05c649781a300de16a44a3817112220e541808cb505e221e449c80cb054a0d7441482dd0a8701b443083da85bb1e843dc81b302d20dfc1d38a5e854b326c037417180de0dc464d406f834621e449c88f3054a0bec0b881b7036201bc053816915b225246b8884907b60d7449783a716f2251c5df8c470a8625043bb82dc97a329ac37e4777873208843bb4bbf95b2252415281a302e206dc05381b10aa6179c49c8879109201bc5bc8be3128d2de6497893910f225246b8835d11e6068c38d84d518ce194c6238d730e3225042a989110d9a088458383010e520c9c34e87a7167b250c51d8b2095b30a940d18171036e01bc0d882fb0e3e1cc44a384d507b6311c0bf8b0a82e30a9417d83df06e20d74488817112922b6422cc731128d05c656c894711e60e7c06582a505f6026c0d18879127221241ed892f196a0e9c18088290f421e9c50e87b9147621641be837f04fe09e413e8169036601bc0538459128208840b844598a86311c22c86530d7a1c9c2f38be288b3116438945438cce1a6435e445988b216cc5f144598aaa179c259893f0aca24ea0b8c94711e624dc43b89310cba21542a186110c1611642f68769128605c43158d3512692b6606582a505f623cc0d1887912721c6c1ef86530ce20d744a08d730e322444371822112762b644a48849160e0cbc3d487a70fda28ec59089430c5624d4595c3f90a2e181256cc1a309aa1c6c33b8c470e321b8c6b982a505f60f6c38f8b0b17a20604332811485b32b6442742a591e6068c43c893905b2032c5ee835d054a24bc41383a715e225243828b2b128e1c6c3388677128235cc4888b070602088419587a10f720dfc0b481b3005601e2595c93910f2209c430caf110c11e7631686aa854b2f7416c88f310f224e4567879d128e0a945bc4a1b82fe06ca46cc56509911e760d1887912721c6c1ed8d5516520c7450d42a5927221e41ae80cb054a0b761b88910854b1974567839f04420cbc3d3879d07b60b7417382a504ee22da16cc1a3036e2364233847303622cac43c8939165202641ed82d90d7923660d181b102d206dc4798879127201e459e8b2907b60f7c1d38af1159e0d744a4892f192a1c1446c8ccb1ae6250448882210602305a59ec1a303622cae0e6882785ee0f6a26ac6690e3506a634c872e834721e449c81a3165624440d4858903e6209c6ba8b2905e20bec5df84d50d322cf26bac1a903e62cac5d3891083532f8c0d44d719a5e34cc0f18b2898f70c4c63d4833810a20ca699c3df07b20bec5784bbf87a2073419881af005a01e25d3c37107bd2cae5958d8503512e5e32e8d32965706a42c28be289ab21840d4433b83e62f8a0d4c8791272251c2c58bbf127e1b340d487a3180e35d20d4c9470b16164c6b8857f188e35cc4888bbf03521b3449f887912721cd44a48699180e1ca4424872b03aa2c1c5788b29067609b431f41a9928e162c49f8bbf0afe164c62386cd0d9e35cc4888d71034635d443c89390d32301c39486510e561e8c13b83a703aa0edc57882c9165224bc35e8301014e06bc0b4818706f6003c3de8291143a2cac15e41a38aae21e449c80cb03522e5c0d1891109aa21245838ba7128e162c2c8893f12760b242898c12974f06a45cb84d5127221e442481a3122224bc47980cb0aae21545bcc6331281135626a8bbf11b321844a348278af2162462344d59292068c48884d51276049c6bf47838e6a24fa2caca2d16f10b261ae8bdc8347068c5cb81a910f224e40858d73128e218442482c90892114c325864f174e1652164c29505920b4c1ed41a3972e23cc0d18783020e)))) (q (q (q (ReplayFast.packedGroup 6 0xada50dc57f143534de1fe84c88b2b283c2ca4d318a422bfc45f447f86ea2ae45528d1708fe1fda3c7c4130bda1e3c698881b1a6d36de18a80f1066d1866552883a8bef17dc30c44af8e9a12ba693c6eb1a4d120e31b89f082c704142418163096a35c26dac3750906058a6b8c337047635c2652cca519a536ce1108db1892228426d3c073046e369a6d7ca831321300e2898c029b5b0804127473f81d60ffc6d5873f099136ae0758cb29b530dd455c8aa5103e361423f46cb8fda1b2a6d3ca9b0579323606b8c8c8c5318cc31489ea9b4b2424316890a9b4711b403c4da1871236841c74c3d81ae30f26d0c1cd0309367e33488409abf0c7c0bd8d5f0021367604480789a871b646a14cad8af632b21a6c0e9146500f601e803f0699366e017840c9b330c445534d978cde004400484809b2b241c1fc88fa8a872d3c1fc85429b270fe45444d239a4600d426e4d659aca27a26b1c221065d120e02f8057008604143758337045a08ec2418d2282c704143758163066e358c022822d1a4a0fac26e4d91960a26526c7cd3b09da104c4c8445b88b610026c6c82d0d29362e25680b709d5362612a82749b0f08b411c883a8f2f1cf43cb824c9b0b08b411c881e907f0fbc41f4d818c6e274a566c5ed07f22b343064b77941e28b45bb4d7f8ace21f26bec59308e935d620988da9ae719dc61d45a78b4e34ea5f3c56701d22f9a412c26312b503ee07d882498070fe455e8a2d18062d626b8c6eb066e08e469143f181f204341f84051884e2c640284d559aaa1cb26adc58d1a5f00240098d2e9a9f0dbc6a7435984b20d625cac56f172935562df80989a9f09641a84d4780b2059269fc1f503ca0262014c0291a4534ce2de87289a5f00444184caf8012004400987fa95d72bac65744198d4a1062676c3a70d1e168439741e980b607a40b34ce98a4a07cc2c288349903146c6404419883218925bfc57516fd17ee35085fb0c49339e4ed862d13b9331631989ea8c3319b430c4cb58c66278a656c58d185124e60bf8c2886b70f1418b835a923b12ec48e8938995715fc38c4ca38b1a15ec23a4b7f8b0214945bf800900220fb44fb42a5854a17aa64ac52b0bd1322e1c988ec98af00240088013101530a60088009002620ea60cc011002600244034c1781b6233a605c40709b12f8e009848097ab1a7c04c4bcf883613c2167c2cf15a92efe0bb85c095f301140238350931f12c44c7402380462be2055c02301552afe0118abe90c3008c4304bb9804634ba5ccc0231a652dfe0118d5a850f008c14341c38046070a1acc02306b12de60118d3e942f008c50b4b3d8046351a594c02319cd1e8e01187a29623008c645425b8046096a3bfc0230efd2bc60118c568013008c00440118046004242dc02310b50b8601182e0916f008c45b40138046004a574c023179d2b160118ac4879b008c1e64ae580462bc2568c02317a92126011884885c7008c1714acf80462ca2526c0231499295e0118ae8937b008c5674099804602624dac90f073e27d24d8c1af036e153c0c349ad80ea0ad460a8031036d26a626b803309b5268e26b84db15ca328a037c06f11a51a5e2fd8696931f149c4b5495382362bba202c40509b124e64e488ed0b1e15f4634491d8b2215ec2c688de91ff0c3c5a448bd86c62dd242bc39d14651efe11c847e8f2b0d845bf422782463312000c0010f2a089a3d7c41309cd090637482408eef215c1c544f386a6353c1a8448583d60f52241c4b507dd11fe0808330889b03f4198444b8b161c6a218c4df09b6185c01a84310819008e01189b508fe1214221c2f70d79105611b802b05790f3e11a8b8a852b0c1c3bb42658a5227da107c6e5100232b462d40978a2e0fe460c86fc812b1bc4279408d957a2a2a011c9b5012a19d44d6844b18c233341078653012e18b44d88295127209941e78023042e08d4590891d102e0bfc6744023852a24e41e78a57123a0bb415a844b011a11342218731137a18dc3df898f12a6105446f8ad1004609d41bb88bd08af148c210ca390eb1105639b89a908fe120c0f985e7024e16144d14265936a02542258c61199a025c39889bd0f7e254c1ca8264879f0d84132c91d046a295a04bc9b5012a19d44d6844b18c233341078653012e247413282958906121439889bd077a1cba132c2ed0c6e263c31689b104ca091c49c8361052a21b41d383d6852b17b43d787b3148e2af43ed88430c1230b421086fc812f0bb413280970e621f2c4de409785da09843168265012e023412e80071716326c15a81a715a1025647f89b5012a11342218bb8812b26d431689b1041e112c2268c3f012a18b44d8865305ee18dc4a982950dca105448e4295931e254c2f687190aae105448e8a51052a1b641878ced079d10562f68485060208841c8860b102e2884193835d06c20d9449c88bd15aa2c444de873513510a56583837106660cd410b82390196182c20a8815154629b43f688bd1346148c5aa40958ca6025414a891d06221b941c78c7506e22cec19a4295844217b4225844d08fe120c22184850c16205c40a8a210fda302c31b89bd131e1cd44d48b3d11be0a5438c85570b06268c074851716a90a5636986e30712268c1d880e915ae24e2107c653136a112c04b844d041e31846208c3f052a0a4c3168457136126e62528cee88af) (ReplayFast.packedGroup 6 0x316c3a38239017e280a5dec367113a0b3c4f7873513b627ac2ce8af10772293251fc3df07b21a0e1dd8abe8b3b0f5c1ec82e714990a4e37c83551bb2167455f83d503f61f6451f8b4107122ef40c28a790526111c5e78683057933b639b89da999f19a44f5404d93da0e7c1d08395121223a44ae81f30b0a0a1c5bf880701ee01325bfc0731bc12d162c18ad98e6227b233ec36b04a613ca2fcc1a3036517de37384d70bf217dc259867c8fcb199c33980088f5b16dc7248b7e8f370d8c2098cec89732af439d8b4483731bbc6674153819e376a042c15b02a613da01dc5530f59005e09180e305fe1f943f78a470fe228843ad8ad906962ebc195814b029206e41618017013e00ec04284130f3636b2096c4b9025a13da729c3df07ae07d44de4a438e0a0dfc58b816b02da290a6bcc4630939196e25684ab17ee34d432d4bbf876e1c6436986cd156e35e45df872c93470c5407c89a28c9b19343954b858d9a2e12654c151017a32a2645c92f064d30167298c051915394e495839b11a1378e6a081231bc519f633e8e4e9ca31b8c38c4e4f88aa004c004801107d60fbc26b4e4d8ad6130a725c703079133ee2d08cfa9c9316dc4154ced82461fc467b8cd119da13b26d3c2991b4d391e1c48e070e55391608581b69ad71b4c1d98d6a9ab715ec6ad4e43860208841c8832683471e8c14181a29c8303742844e3f941e211471d4e3d8a461bf271dc5210df938e622384530d0d38de2928cd29c6b111c229868a9c67142c37e4e058b06135a25fc80d0f420cbc25f8cf889830d942918a1081d7381427640d787f2144437e8751108a035c0758abd0982300a09ac30f026938c63758cb71001058e26d86dd02c5106631988a084af095c20c4d9d836206dc716802d1b39358618783691ac138be0e2813a9c5b12d425981869c570bdc61081fb079938a6187836706a529a62858a691a7120ce23e88330d2932762db86f1193a20ac5bf87851c25389e38b87190af6318265bca6d1b8d28fe18d8a3e85d7022c1758cb68eaf1d5c5194e25823616842764a9984422a626faccd1101933061108b20993b149464e4bf197e228ca083c225198103d608380f50fed158e474862d11d513062b18559098237d2711c5890af21152341c6370d0506d60da80a5036138866308c410cd2242a70fc12314ed000612480009c3b27a428c8b6c95cf1bf44228a2d157a2b9a70dc5510b892f3e29e8bce9c3327b4372892698e3278c374892697cf2f9c638892a9c2f18dc4cc4a6994d21bf2430c8fb0d0221825eac57708a90f3637983cd17a938563568728885b13ec216841a9c2718b420d4d378ac634da497c2ff060224ba62ecc5d187e19a44f24ae787f22cac57384c8992b12542db8c949c2309bc0594747861e08d43a34e0f8eba22f2706cc5f0a721792632c58918c9382e37e8a13165538265d28c389c0f193c16a86a89c0b1fc45b74e03894e1312700c8ed0b12277a6ffc567032531166228844837f073c2a985c0837306e40df488f934a223a6fec0e31b2e14145f8c1230ead1df6091877c97ab1cb439585bb17a92c3e5678bf0826b04d45874a798aa629e24b8c0cb020e3724405488f92e2223c3b44dfb8de61f623bac7010aba1dd26fcc5a10f8d37de3198c769beb0fa43064df3861609f458b4b3f8c6e2a2c46d47118e2213224b4ca4112d2086459f4df18dca36a26f7c6371321320e2ae8c828c0b025c19286049bdb18dc4ce4deb8016000c4184de98c6e265a40cc8191085379e1a38349049609245be4de58c960e3a330c30716e9196633086590fb933de0918a470fe233da6f1c0db1305378608481b688db11b426c4d0b94da043441b4cf799ee2dd24d4c9a91a15377e08680f90029302e19883330626318a081c1031815102e205810309b1374e01a83ea9b3719e42254d6f8cee35ba6b8c58f0afa357a68dc2391ba50106020803f0c45196e32d8608983b0da437b8d1a961f0da45874be78dc21b94492474b8f361d2c0944775894e1dd206ccc1d06fd009e223802680430364010475f81d61d7a0b1c6eb02c513fe27f8be6963f118c232871a804f0224013403d807a2c7a010c3fb0041268e3758d708cc71b8c4d1416386ea058a1f4c3e90cc50fc637583f08f6f0a1c3db43598dee0d62152c58105491d9e0fa876681df03f40774d318b8e34c2656c583195917de37085f69a671bc4699435b8de60d6a2fdc6ef0bf511361b9844c999b19e46664d6d8ce235b2118c313046111b62368d9a98f70c3c63d4ddd80b209d26edc30506513766022813701312d0e37c8b428c0319243004d9785fe30e2626c67d18612f8e008800917c5218647d88611b2d093e2c386810e350816102824e87c70f8c1f48608809b05ec0d885790b12357a010c065044601340108c4c81f701640b340ef81de03ea6ebc9990c6e27aa6eac6531641374e11688369ba315b41fe84c28907120c4ce4c0d8a5a3032121c233048600526e7c4a50a021eba6e6c63711712ef62298bbc9b9708e43fe4dc9894a140c2624b6b8dee2daa6e3c235045a08e43f14dc5803e1322571c31115c5305660a847117da370e16a87429b8308e411680149b7f03d408380149b7b0c543f14dbb8c6e24626dcc2d50d5528ae16186208f831f041d247ff843a28aa2b9ca410ffe15ca337c66f0516)) (q (ReplayFast.packedGroup 6 0x1bc43d688348bef287c4a1440b8226147c4ed85330b06289c20586130c2a17da44dc5bb0bc9201e08983770a3e276c0fc8ad9124e22741ef83d9157e0ba41da8909072225723bfc3771ca60f6417a89bc8b3b1cac396859d17360e241c6831f14f11676007831d14f20e2a205c1130a3e276c29986e708160be440344d383ee2c8a259c4b318310c2651c834c822727ac08989c5061227bc26987311ca227b2269c30913de044c4e2851f168a276a1e6cb75148e210c71e43098a3e276c08989c515b2249c26988c706120e9c1db83bd125e250c64e89d10a1e383a184c51f13b62b6449384d3118e22742ce830903b229340fd81f30d3e23a439780db0b6e274428786fd109e1d6c0a48123079a250a2cec51f13b6044c4e284d3118e2b64493889d0b0616042ba804d18322c0c34c81a913a22e0c28786530cce19ac4f18db312110c2628f89db113a1dfa139c2730165044e46384d316a2213c510830902262422184c30913da231c2ce84d315b2249c1cf8d971135044e463851f13b62b6449384d301c6146c18489ed108a280c47481f3109e2884414895d024e12ec44e8c8d02251c4628d80e31c7a14641fc8845145a1c44705430986121b846da430986122ddc4638ad9124e038c2ce89e313d616a4484822115ae226e1b589428613147c4ed88c70a362b6449380e309a626bc4be889b0aae161c2bb8c190c760c244f18a970fff28b42ca84c91c0630f411287fe8613147c4ed86e106112dde463851b09a628e2501c3a10ade2dda2cec59d0a3e276c56c89271406344c0264a0393d618cc5d9895d0b3a231c56c89270a3e276c50189ed13d6160c2d48909060235c44f14a0395b2249c463851f13b6280c0f988e901b607642ce84d3113a1cc44f589ef1c56327472a4bb38b3a147c4ed8e5b1b5a1cc44f58bb313dd396e44e851f13b6293417283b307ad39564a189d10a1e2fc22cec9c5198a16726ebc65d1b6516766eb89eb0a3e276c56c8927113a0bdc2ce83df1caa293447483b31cb9375e4f188c709a62b646eb89269c2f2b6449382ff060239a44a14dd78a32375a089c1b7022617e2269c8c715b20d94493444580be04cc2228acb1a7d133626684d302cd32d61d8831707113236143889d1cb52f1e0f5837700be14bc0b341579a7e055c56544458a5e2f1a089c11318e202fc0bb81a1022a216c018844507b531c60cd81a285df0f7c1ec82ef1379147e28f89ea8cfb0c741d8867d16812dfe1808395064d1f061ec83df05f626f228fce170a3e31c44a182f7196a2b644938a53108a28b43e0895d07260e541c888e913da242433285a9118e155c2c889c501c62d623e0cad9124e227428f8c71128632d45298845157a28b428e836105ee26bc4be889b06f239b44638e6f11d22dfc4e280e307f2035c5ac8b2b191a0a7c08385650f812dfe56c89271cd62dfc4f6839f121139be44e82f718e239b44638ad9124e147c4a18cb514a6211451687371a7a27b473589c49cdb0ddc7294e6b95b2249c53986e311d21c6438b839d1b4f15ec7104d718442130470b4d558de22b946aa4c719ae2231c39a89ef0e6e27b428f894315b2249c1b082f7196a31c41ed83b712ba369c4748e679c7e1d626d3cad9124e0d8453989c50a32385a638ce671ae2231c290873713da1cd44f7851f12862b6449383610b8e22741e98da71cd623a453987a3138a1a7c5388c709cd707644638ad9124e062406d81fd17e2072458089d09b4f35c4463851f12862b64493836103de369a733cd71118e1cd44f7851f12862b64493836105ee22745dc8da791d2036c71f8a329ae31cd44f782f7113a0ddc1eb83df03ea2b925bfc2f7113a2dfc72c81a30cf619ac0bf8c1896ff0a1c5bf880702f603dc6b881b096ff369c5bf867b0cd615f460c451f9cce147c4744e5f86ca1244260451f9cbe231c31b89990a3e0dac17b8ad9124e0d9437e884f14421d64734cd0112b9399e44e8b289ccb0c0411084c09cbf22747308e5e9cc700c40ae4e6186d60bdc61086f3180e34fa72fc73513dd39761c9895c9cb701b403989bd1962201a72cc7a303460a0c0ce82ba9caf12c429484da9c930c041c14a638dc6298a667cccf1831386632e80969bc30e9c1a44db5997627aa676c10519d936b668989ec99db0be426d86dd1b692b661b88ad8992b022c04981fc98e337644e84bd186220b72184c5870aee352c60c41db82da0c22090c12103b60522568c3b716051e1664a8ad10f092ef65e8885895b327ac5de89e3064631c456c89db0e6e32ec4f64ad993d62ef44f1832318e2378444e8ced13de32ec56c4ced877e29345cc4bbd864636b44f68e19177a242455789ea977b2ef46d68c7513d92ef61918dad1c3227b438b8ccf1b5a27b414c83231c321c5c3c18ced1c9214845de894306c6180c60c86870afe15ec47489c501ba2b9c70b4b3b8622366457183b5167637943bb4e499b5a276c4f683231c3231d42c385771832333c38b4dad9c9236b44e24e5583e60f7a724ce4911d2378444e873113de33245724e4999da03742b7851b177a250c1b186fd108a28b426483f91bad33b619188c71c92386467681f91407280c1ef4e49918e2a8c55c87bf100d378650183d69bb70b941eb4dd98de21caa6d6ca6d0dd62ae44038239179f04341984a0385ee27aa3a3c367166a) (ReplayFast.packedGroup 6 0x11541278075114a06cc39881870fee309c450406b83da07cc21980cb001a000c005806b114a1cc43fb88a114be0bc45f78699076e0f7c24a84ef150a0d7444288910a161bf44278a2106e220a443a41ed83e6023c0438003001607b428f8187088606cc22480788a3f147c45288a1001a000c00587310fee21c40f68a8507321c0c0f98087088e16cc03c85e50bce28d40d984fd02d217dc1d386b507b517de0b8830706fe1ef43d88a6b117a1bf4434836101dd110e28f88a511420034001800b0e621fdc0f681f3011e11540c3848f18ca06cc23985f70e4e110a2fbc1f30bed147e38d865303da21c40f98171010e0034001800b114219dc3388079113206cc63a8a73007621d440f8c5f06c2088404b888483db21c40f9843302e20034001800b0a3e229438d8a730e3231d4329881f022a1b8443a889906c2088404b888503da228228fc1f3001a000c0058731100e1fda219c087000610cc224851f114a01ac341451f8866114c2248087001a000c00587310fee228428f868380f206da28fc08f0016297c0d883b7030d10ce0b8800d0006002c28f8683150a0c1c0d881690076179427e8433114a1c0c4508a5f05e20e9c1ef835d0dfa210c3dc837106fe0e5443a44338a3e06c4047800b0d0600ec2f389b1010e366c219451f8006002c28f808f010e21e403c89b09137011c02182f706ee09d243cc00b011e111c0c381b0906b088450f451f810e000c0db807908e6201c225851f1151201e1db85f68f5b0ba41ed455d8aba380a3cac0cb0122023c0438043008a03a406d8a8710d214cc556469387260d32219c5e508661a4a3bdc043008a14b40fc837302c91d4e02180450a5a2ab2349c467093d184e024804509461294309889081df07ac021800d008a21d4077868d86e60572341c1b7036201d40bf84548c2b1bc455846138de213ea2fbc3db09a70bdc450429781be32ca0b8c87902e21bcc454851f052e05c436687170e321e0c2bf84550cd2228214bc003001600343fe887902e21bcc454829710ea134c28fc7311149134e43c81710de622a436688a10e6a31d438b8783112a19a45ea44b389a627e2230cdd50e2d10863668aae852f0a5c210887902e2011c37988a911420c8c021800d00061cd444a82f710f609d43198244884321e40b884610df20034001800b1bd627e41b28420881715fc22a42a58b1a11520b8c00d0006002c43c840b001a002c00182a50bee147c43c8047008a12cc309886906da07e41ab8c110da605c2309c8790a3e17dc45084b310ea00340058003103e011c02280e306ca146c1b583570c6618dc369889915ce22122fbc879001a000c00585f710761cd420545f79a26147e43c88a5001a000c005873108171fdc1de840a89a7010c02284fd0a0e05940fc8894896721e40018c7b06ce3482230c879011e021c0488b9f076221e4205c36b15f10a9639a883a852f0dac43c4129948e2dd44488ce90e6222a2089c013052d02e605f803a809b044c28f89db009a21ec484404d998a2b6449380b9009a271407488e90196147c4ed811303f204a429682a513da162c5a5871b0bca16c466742a58252013430a89c482532b6449389e3044201344e289d1025227b41cf865d054a147c4ed811303f22b64493889d0e62049c28189ef13d6226c5e58acf15ca36c41ae83dc854b044c28f89db15b2249c44e84fd0a6e266404b8731143e0d744f789eb1c56250a094cad9124e088405c804d138a03a447480cb0a3e276c08981f9113a162c5a5871b036206dc38c86530d9a04a429b8999012e0d741b083df07b21a0c4a141298a3e276c08981f9113a17ac2f280a70aa6073c04c8c190b8a0efc351404d8172032c28f89db025227b4205868d009a2742094c0b90196147c4ed811303f214cc152873113de27ac64f8c190d3213bc4e88cc5009902e656c8927198a278c110851f13b6227405c89d1009a2714281812913da0e7c32e873113de27ac50f8db112860d747154129998a02e44e8804d138a2b6449389e30442044c28f89db13d611846128999181e1fbc1bb88070251118628f89db198a278c05c89eb13a201344e28ad9124e08842ab858b1b922bd447487ef06ba0e74094ca21065a0bdc70b404d93c601344f5851f13b6160c089853303f232846128a270cc619a4259404d8226147c4ed853315b2249c11081f913da013432e873113de27ac64f8ca118321a6456a89430f2a287c3a9850b0aae30944cc40b9998a147c4ed811303f214b405c89c50c26044c28f89db0a5a07e437185830bd638dc2308bfd15e627aa05cc1130a3e276c2968ad9124e33144f1822103f218544f689eb017204a42f285e90b161254474841b13320e7460685170bed04a628f89db022607e444e85b9159e2c9205cc61513da33144f189eb0f5a044c28f89db0a5a138c14c81f9113a134c2d085b9159e02e424d85eb0b160ddc3b640b9874e2b644938cc513c608840898141113a2ba44de8099128624bc4ae82bf06c22b5c1c887050f42260c3dc885f06fe0df439180b9037609fc349877b0251134e56c89270442147c4ed811303f222742f284d30bd2162c574849511d2250c4cc839d0a2e287a3d6c1130a3e276c296889d13de16dc58184d315c9185628f89db022607e456c89270e62049c6ab89ee8c2727b439889ef13d6))) (q (q (ReplayFast.packedGroup 6 0x211c1ed868908e611940d985e7039e2afa042c003076e32c44a283610646271c32988470c5a242c34e870d0e321a344f286870da61b34368800b044211cc16e852f1736025c16a800713361e8c20583d9036e021408a469d88de15fc5e0468d80060edc423870d177e1a1c0f98b1f07b6179c2dd8abe8c5b000c2cf8c61002a05fc2bf80730bf118561db82d1128a062434683a1073a27c4485861513a6140c54d8b910c5a155c2b3871913ba35ac31c468d83120d8417f834d141e211434689f10c2a1a5e5d589d28c2b0edc37886150b3a16f4630468d8d1a274c5688ba08d1b03a42b78503094a2e3a168c3171ace2d0416882990d1a27c451b855318811a3649982d1055e2c345d08639800629345e242d192660c5c6b386f305a20dac6a8462f872e290a316c9b3113e0d741bb8371119224a406e8017192518ae1c88e64804f000c231846f00e605dc0cf885b135a0af45048283070e009c04c462781b632fa312cabf07b5186e1d08a328c27000c41883eb07de13f428d898b103e1b8c70246018d3e0efc39745fd97021c4a2fdc6c30d922c522fbc61b1b710a4e30d829284af186c703404d84ae01320dcc1b9009914be30d8e468a3f186c625442d8c3610b2277c61b0c01134e60e804c89672dac026435986b2013222acd4f0099110e34b804c8867252c02641198c36046220ecadf0099096e12d804c8837307c02644198bfa013220bcadd0099102e20b804c854b1a9402642918d42013212cc25900990976377804c848b1bd4026420d8c5e01320f6c6f7009905c6315804c8253186c3f041178c361aa2077c61b04b9025630d86a681231a74026408f8c360832035c61b0839012630d86aa808f186c31c40458c36106a021c62d009900e6313804c801b186c37d400b876e3762001c00d0006002c01c88a50e621cdc3fb889501de011c2ab804500d611542c0881f024e010c43a8af511221dec2db80490c262d9a035c4d3008e03bc01c88a511421cdc44a800d0006002c39887f700d61ff40b8869909de224404786bd0ba212540d4882b110a0e9c1db86d50a162a1432886fd060e1c0c1cd827710861ee41be408f914219ac0478870808b002c023855701de00e44528737112a003400187310fee15d42a5881f146a2bd4021c039114a011c09388750e6e2254001800b001a01ac3fe8043008a032c06e886903f21a32023c043008e002c006800301de02443f180950dfa213c510811701de00e44528737112a000c005800d00d61ff40b882ff07421e541944091812a22843168090812b00e445288a10e6e2254006800300161cc43fb8049184a07e44428d570129024602684190072229444c865d0dfa284c0484117953e21d204ac50b1121012601c88a50e6e2254006800300161cc43fb8171067a012427e809513f103be01c88a511421cdc44a817106ba03ba047c0030016003403587fd007222941d1865311421cdc44a87310fee05c402480470bf61a64333804d09de2264043887501220dc404780ef86c621a40fc8bdc812305c4001800b001a01ac3fe8039114a0e8c04388751142011c0218b21042e0bdc54e408f91220034001800b157a21141b884b30df9021e17f836114b2088451e4039914203bc45080870cd2093c006800b0006023c44a8583103e155c043863b00d61ff40b8887f110e00e443a811706c21e5443e88910ea637ac28d86fd108a1ffc6658898811f021c03585c71a2a22843718b26810f2284006800b000604a40f6881f048a11542bb854b10761cd428987f70c26021c33888990d5a18b431b8729009a33bc4424087801a002c001812903da207c2a5857710761cd43fb86130a26023c0358b390aae1ff40b88091010e093c43a82ff06c203a45c783930e2e2e7c3698ab6848b00340058003025207b440f855702e211bc2c3883b0c6618dc44c8885048a0d8443a824f8dca1c5a122c3f90a26000c005800d00d61ff437e8abb108a03746018869042e226a0f6c57b054904a645080ef98ce2264001800b001a01ac3fe817118ea16a443a8871048a0bfc1b0839d14b2283c42286371136221471e8dea80d705c40068003001601ac41d87370e6a229445087f714e6207c2898129009a093c43480ef06c21bf44228abd052207b42d48c670e3621c444c865319810a4604880870092003402284530cd2135434c87170d9e1b3436886510e5634a41db84f70a5e0a446bc82f117dd093e0068003001601ac41d8737114a29cc40f8513114205c443f888700720d8c37e884f108a2884127855703da18ec33487170dca1b8443a889901c61ffa127c00d0016000c539881f02e216a46338c7510e2226443a80e304422dea0f6c57f0b261152094c049008e17ec377869d0c4a1b3c38c8783081501ae0b8800d0006002c035858b0b0a229440f812701de37ac1b1851b0dfa01ac2c480870006388c2c588a5001a002c39887f71142161440f812710ea03bc6f5812900f21a64277889103e6155c0b8808f108621143f88a2d0f8e25c42d089b1076e06a20adc51b06c61e6c6794129808e010c54f406b9142002c0358003001a07b412787f70b6628d427181f30bca13f421981710b52297c17888a5074e0edc1ef8a8506ba056c18386fd1bd638340948842849f1cc44508d9b114901ae03581ed03e6023c00680030016) (ReplayFast.packedGroup 6 0x1a9c0d3828085ab094c1748664836b06d416a81b0878b0c5c1e286f30a5d0f9e1878369066d0cd60f68d5084a7339c19a80cb04a627044ee8357120a24244ec865d07ce21145168abd165622da1f3c90907ce25644d8892306e2277417b89eb1186094c4e08b5106c6340449f43e7920a0d5c1cc8703066a094c4e089b11246276432e83e70bf6085c1168b2118fa20445ca45fb9362248c1b889dd05ee0cd413a863702b20f7a1f3c9b112460d5c4828371066a032c4f588c304a6270428d89dd1126091c1f388e518fa158412889e10d4e1bba1f3c5ed0cba0e64381856f0bfa1fa45cb8b150e2617ec40d83ff10ba0f9c13e821b040d17f639d8a2d074615bc2fe433593ba0bdc4d88923066a24fc1b383570f96111219ac9dd0c0e27ac46189b112460d8c1ab8905066a1ba44ec865d04a627045c58217012e05c44ca460793d6230c4d8892306c60d5c48283350dd2276432e82531382146c37e884506e22af4590821706610cd64d8892306e20cd2129c9b112461bac12988e502160dc44fc897284a7094c1ab89050cba249a129c9dd0c66094c4e245618e620d5a129c9d913de07fc003890506ae0e8c4d889230dd612ec4ee89eb118625d44498977045a0dc44fc8b3512b21c0c02185ed0c0e091c129893f06c60c1c37e8843108a291c1e48abd0e760d2c5908713023a048c1118561095d181e2f689b112460dc44ee82f713d6230c48289a712ea09d431b899500c20564010809b18420f7449f83a706c60c1c37e86071bcd27e6189822d06e20cda4bbc9eb12ed27be4d8892306e225ca4f6c3710626001c0078b8b06661bac08849eb9362248c4e2837513ba278e17b89d093bf0c1c72540fb83ea03ea4edc0571639274637783d703ea167a3ffc2f70ffd27162228356937b2c2422249b186ae26c4222c73113c10db61b68444936326c449f89bd107e27724dec9bd12ef2c144bb49bd93ba230c1b28357120a0e7c3198dd713b126e61638694890b0ddc24249b186ae241467389a9124d26be603809893530e7c32e8086855b0b8434482ad02ee17e24ccc56f172d262e0ea83d892fb07941c3478b951e1bf230cc0910e510d5e4ef878b12461b941b88b0712e627044be8c7d0312186457f88c313ba0bdc5d383d7192a071c04c863313b2262c18a80bd0666085c4cc80430c6e09844ca8b6506ae26e44e6499993ba24fc1b180430a8622da4c5c9df0f16248c1b88b0712fa186463e818912e6083c0888d8700aa03bc021461993be1e2c49186e5020218624bec78b12460dc44ef86e5066b0cd419883151b0d25ce536883b1b0e2f3a4b8c57b1ca1070e1b58d0107622d041ec82e5038525be37187168c5f37cc317495d8dee05924a5ca391465250e3718aae8f171e2c4ef89dd0dc61c645938cac926738f445b492793b2242631989dc915321145ad85948f171e2c1b289c113be277417b88a9127e1aa41b588e51a022564474cba50eb1231e157838a916f18dc4ca48a986ca146c0718ba515ae332c4ec8221120a16a42ab8b51108a28b4264863707f226523c5c8c313ba1e2c49f889986ee0bdc44c83d707721bda452c62507b91e2e1bb82f70cca239445289c106c20d344e0878b147122961c987ff12b122861ce8d62913b0db4610489b8ca61c5a44cc36d07b20f7c17d8624912b1b846a54891825e0d42165c12f013107160828e56815b0f6416581c5015a0262443c10115460052442c2f5176d1a1614c868490ff066c43f47679102046c3b3487f93e621c439a88798dc633ac4ee48758e6227c2438cbd313e1066e0cd895e8007000c51f477f80061dfa222c0030889055e001815690d3000c63842ef80060bba3e0c0030f81216e0018e6c9093000c6aa483f80063982418c0031cb11e1600187848e8f000c3a3429380060a4a2fcc0030bf1068e00181a2900f000c6e947ff8006394a3f0c0031c551e8e0018b0e8f2b000c4d4477b8006349a3a9c003107d0d6600183588df7000c57546f7800634fa167c003059d0fc600183f08047000c01146f580062ee2377c0031731070e00181c28dab000c5bc46b580063492355c00316791aa60018b288d4f000c3d144938006124a352c0031621096e001825a8d43000c596469d80062bc2346c00312dd1a26001885a87d7000c1f5444f8006113a228c00308a10fbe00183ee85c3000c1704639800622da316c00312e518960018ae88c2b000c562459f80062b9220cc00310910b8e00182e2870f000c56742dd80062cca16ac00314ad0abe00189bc8133000c04c425780062afa0cdc085076e211c0cd82dd071a1b4c36c86dd063a0c7c396801514f2154c08489671781066e1db819b0e5e1cb412b825c8337000c1db8085055e211c2a981cf178211bc23582d5149e136453c819b0c490b5600183b7055e073c16a85d70c490b561db8085055e154c1c389dd037e1bc4258800b0a5e0b542ce8b9b14e61064373868485ab3184168c73713e10abe1db884711f20e2c39582d10da60c7438c8b9b13e20abc5d042d188de1f9c5e04085876e021449483111ace0b4463a846f17f62f02168c31117a20b5416882af855e0a0c31c42d5974227c2168cb490d09021600189c7076e0b4430a88eb196202144f8812705aa167c00a80730bf205dc42d8ba103e62f1216ac00313e20edc39b89dd03e6)) (q (ReplayFast.packedGroup 6 0x1fc20d8df68f3712744d282ab12361b9423d84790f5e335c25189a1020a1e6a1abc47b0fe229241ab87ae8f372cc426e85c10a651d5e2bd875709c90b261ae82c903f2079c0fd88bb070e0d8c1eb8625126d1e5e225891a8f0b1c643c1857709c91d5e33489b28ddf162c39446a58a621c62317c53703f2177a1afc3970c5d005e1af80168c730c8c6f1450d8a1a1e6a311c35f17e1035e22580d68c0f0d7c3ab403f807e1e5a094c377025117ee1af8dfc8bd702243d140fb86ee03ea2f4c1f51109000e1b580028bcf0d7c6cb45c786f23012081c535020514f62e3853c83fb171c0fe459b8b8e166a2cbc5c70b2d14ee2e3853a8943171c25045c38b8e170a2e0c5c70b81029e2f480a68bcb179c05345e38bca029a2f0c5e3014d177e2f580a683ef07dc05341fb83f6029a0f3c1e7014d16c62d880a68af315e405345778aee029a2bac575014d17762ee80a683f307e405345d78bae029a292c525014d14b629680a68a5714ac05345378a6e029a2eac5d5014d176e2ef80a68bb3176c05345d38bc2029a24dc49b014d17462ec80a6892f125c0534495892a029a2e7c5d3014d16ee2e880a68b7316e405345b78b76029a2dac5b5014d16ce2d980a68b1716dc053448f891e029a2c0c581014d16262c480a68b0f161c053448d891a029a2c2c585014d07c60f880a68b07162c05345618b9e029a299c533014d14c62c180a683e707cc05344198a62029a0dfc093011218e2005c41903e61a9c3008c070db207bc463869f001606fa272c013002200243ea44c182e226ca25fc2f710b5127602189b2889726cc1558042888b11f423c84770bda0fe466a441b8bda094a20ac7f11492139c1abc6c504a50d3e1408bc31c650aae15585ed05c226aa155c9b304a62074432847b08fa0aac1ae836506c222ec49b82f7107e26ec39a885b014e25440fc870507ba0e9c39142ab9366094c52488430dfa0aac15c8735014e0d3c47e89431342146c43d88ba869f0b844d582531492210c37e881b157a0884590865308961c5c46e86e3073a12fc4d042ab85c226ac1298a4910861bf427e89b310362af44118a2113760d3c4d08357136e1cdc05382ab11fa1974110860a85570bc420d88dd082a0aac49b441b85e207cc2c28a071796167a20ac3a11466032c06d88bb06ee07e407d859f07b90d5e17089ab04a6292442189b30dfa26ec1a789a110362af44118a2114e61b8c46e8357014e38ec28388bb134a1bc460386f710920bec44e893705fe0f5455788fc87ab0e7452c4357944e250c3298cc111f90d3e2898b4f0a06029c4c6878513490b8631989b285731cc44db42ab86d61f82140c50b0f5d094e23c847d0c3d05560078007021d05163668cf0825b0b8415a40df83c61a9c3448d7a819f0aac17040a7814e033c47280df11860d8c354893e82531bdc12a81551595033e06780df814e0d7412982e906ae277439889d113c1033e05388c3019e0d8c49f40cf91860624053835d04a60d5c1b28923046a0c3c1e789ed019e009441d80bd1379033e1ab8253014e230c1b2892306ba051411a88010da206244f6830f16920f3c3858a9f137a096412a82e9017a0d3c08883d5082a00ac71782b505263392053c9dd06ae271406f895904a6029c10b822b046a08dc491883b16fe283c42280cf0dfa13f431b89fd0de204b40228ce6819f037c4ac80a704a608d449180cf02522392053c0df12b2033c47280a706e20ddc49181299186115c45b40a7814e022c4e280df12b2033c472825305d218dc4ca81291186115c49186a513da097e0528b2e82530ba44e840a7938a094c053863313b2037c4ac80cf11ca0ba42cf82d5124604a41bb89d08253167c20e85ed0ca60d5c1cd870311861d643d38a1d141e28ec42c88450c121c4c55486fd07e6155c4e084fd130e2e146038848814f271412982e904be029c4918371057a029435240a784be18dc4ca863313b2010c2f6825305d2271406f8959019e239422b88c306ee20fc59b8059127e0e9c13a8247025221b415c87b3014e1f6c60d86bc84bf18dc4ca89c501be256406788e504a60ba42cf82d51246115c4618a0101321a7c35e828104bd0b561748a508503119c24e425f96a6094a0a2c2991c61037e12982e901be248c1b883570e6227841db83d681bf037c129836b05d2340206fc25305d2216c49f8357019e23941d088c301b628cc507884512662772067c0cf12b2277412982e906ae037c20c844481bf094c41881a30cf619ac49c40cf93ba0b5446180cf108624ca067c56113c2094c174814507b61a9c30083570daa0dc449183950d5224fc0f181d9060e1c0c16a88c3031225d44498a470f7231b412f8277050a392414089cd130e17040918bf10a7e0d2c06f80cf086609240ba428184a616f4614826d0f49097e5248a4704a60ba40a283db0d4e18cc4ec856113c21a7c30086a9127e1b541ab83070e06106c16d85ed048e097c1e4862306961e9415b84e50cd627342de8c28828b17ec16a88c30d5224fc1838357028a0a044918217072a13046c845fb86ae051412982e90bf505161d382530d5224fc18383570e060b5446182e904ee0b4c35383df06e2248c1ca837d0f7a28743d88a6b10520d240a286fc8503094c1748371046a0f3c0c48c7d05020f541ab85fb856a01b42cf84448503) (ReplayFast.packedGroup 6 0xfec306487b824a13aa3e7c3751386271c038890105ee1f7432e8b210f9e085c6ee87da90bb24ec42e89c690cb270c4e38a6910bb0d741b189e3117d20f603889c914f61c5c59d8c7490770dc418883d707b220f412b4823876e1da240ec3c10b3e095c0fd83de8feb18940fd80028f47302c61a8d848f2f05b40b784e48ed30dc43b4477186ce1da61eb83d903ce095a2fbc3c104ad119e229859680ef162c278407180e21da403b89c6834f0af415b80a505d901de178823506e20f3c15e8c9b005602940d3807685db071c3b84071938e1da417680710d7a119c505407188921fd43d189c90ed220740388235056e010c2fb87370f2d20766e182ba85db0bb44e347a3849e1da63b489c90cf2271a3b4c769138d097e176823511321a7416a89ed0c4a0ee412f47698e62272c39b879b0b661da43d187968feb1fd44e58731139229ec55789c68feb0edc16a42e385c61af23f4c1e703f602623f0c6771b3d13864e387170e321e0c33484e08fbb29ec6d447db8b3e1f5e39889ca8fab126c05347cf86e60f5a3e4c1f307b51ec624d85d311491e9624d86bc8f4707ec3d188e10bca15dc4e48557014e13f432982f10f4a1cc44e58bc512aa0e6c3818be08f4b0bc451147a383e615e42f247978b3e1e5c52f479b8cf619ac420479785e2079c04c869f0c0216cc2e88bef0d7a19ec420477185a602623b4c6af0f491d3e378858b0e59188e1d0862285df0bbc1eb81fb055d06d60bf81b489c315dc4204029820a1bac1b98d2302ce00a427047498cd2328a32dc16d019a064a17dc1fb05f60f6a30cc25d0c3117ee0c28da1012633f22e4cbb50e2d0d7e18083290f42291c63685c916ea17ec3b883a903c3027c0f0405b80b60d7a32cc05b0cb5005e02d80168c3b016c32c44e580b628a2260c05b1bcd0fa602d83e8893b016c69a447d80b62fda1d7c05b075d0eae02d83aa83c3016c0f0447b80b61da2220c05b088111e602d87c888ef016c3ee447380b61d3a225c05b0fad111602d87488877016c5b4443980b62df201ec05b007910de02d8a4485b3038c16c8b508853123c2ef441b83f2178a20ac36315e90b860fd862485bb238461c88aa84a7062408741a18d8e0d0c5b94181834200ac2398115018206046f28010816301b415740838aa21b7a040c7f1148e146c2528123079213ac30e834a80ff0dc412783d707b20bdc17282dd0a3e1cba02dc253093a10ec03f8083086e10e4040847908f6016c4d080b1134a140c66b87f50fb60b820dcc1e7013102c605881b90b161f3a170c41b05c106e60dc898d087601fc04184370872020402d89a1093a145c22282e185c231da0dcc52b016226dc15c81b90b3e1ec20dcc1b9160226ea15cc49703f6029a129c0b10e6e26da0dcc0b10571016e05889b70e6e1e5c0dc80b1136e016c2c587b080b726cc17089ab134a016c27e8533083222ec3cd898c80b726944d982e11356016c4c68253008509160fc816080b726cc0dc80b105c226ac23e8479098217b430f882114921f7c42182b9137616dc1c38245117604141b981f902ce0f7402d859e848b11ec23c850f09da1bf408d812306ba31fc49b41b985c226ac0dc87a3016210ec21c84370106020403f82b9137609144c68253008a223c2588cfe84a717b41298a49108620843ef87d308f611e423b850b1c6613b4214841506ba046c02588bb03f20592122c637136506e64d98171131a1e8c4d9844b12361bac3c2843b087210dc041808100fe06e4447824509ca1eca3e7c2b913751ece2588ca489cb26cc3d18785016226dc2ba84e510561ec639889ba8f0b123c2c085e083731e8c4d980b1136e06e43c28731117626ec0fc8091014e1e9639784e78936167a0dcc50b0896246c37580b108f611e423b8843109a1fc43e984e70572109425181b913751e8e4d984fd0a4a14cc20c89a51176263431989ab0f3710540214785816226dc71e873106c61e144dd441588f611e423b841508361f3c4218821085238f43ef8d2c83730fcc26e84d7021a03e42c085750faa139418981b88f0b28dc49b40af8bc602bc2f047578de2162c41540b1816226ca155c5870e3502c6058849d0556246c3728b270f0902c6058849d0556246c3728735137626cc12787830cd213943568d32859308e40a3c101171502c605889a1093a0aac48d86e5049e1c643c18756816326cc23c847b093a2694058850719ae1fd43ed82ab12361b9421d8439086e020c040807f04a617b465d8c768163269423d8479028e02c445d850f0f36268466b87f1108626cc1648b508f371274155891b0a6231d2058c49d08f602c429b8533131a2684252834f059226ca058c49d0556246c1b981f907b20f7c166847b08f231d405385570a6202c44d080990a0607445f28cc686af210c7194147828e1274155891b0dca0dc438c85770b9e262c2e24147934a051c4c6879b06ad105623d847908291e6e24e82ab12361b9427e85030a1e268445d853119d90d5e24e82ab12361b9423d847906ae206c4108abd0fbe335c27389a109461b1420c853112d61c5426b8cdf13550d5e24e843b087210dc041808100fe094c2f6863518ed051e2db81470fea1f6c3d189b2828f11dc24e89a50a1611e41ab87cf084a0fcc214884308f613b43cd88bb028e38ca3d1c49d087610e421b80830102))))) (q (q (q (ReplayFast.packedGroup 6 0x138c041821302121614007803b0e32346207bc447091e17940ea85c48077042439a81f3067a1c7c271808301ee084c00785850b5200bc28782f107be0d7418383ad1c1d00be45783951195003e2c281f3021639140d8802f0076297c1188075039a1d4c71683150482003a01dc58503e639140178da30075084e58582fa807716140f9810b0362137c44484b50d6200ec6ce848f0bc900be08584bb000e00b401788890f9d042619e871f09c61cd4041894d0e62258207bc5850a6603fc17c85e3007606c2041c58503e60bdc41380830d3a0abc369849b0bca177c2e284d10369020e2c281f305ee209c34e82af093617942e2817f036203dc084844f0d1a0e3c1098083001a010a0a3c3730dca2a9458387fd1b96051a145c53717f10a1e02189f0847f0b9437b41e18a6a25aa0d7c011002617ea0d1c1b1005606ca060c0c113f5067645784bf125105ee0fc83dc81a31bac61b80d082970dac00187f503ce095c1eb412d86d60bdc3fa83d681bf05240f0814a81a329b43fe823f179d033e110865d1cbd03161b582590669027e1a282c301b628cc3d487550242052c303809f075d02c63858395074226d44b188ef004f0a1c013844908a60a2c6af87f700e608dc0964027804e0ab40588869018a11d40bf85f900da01cc34688c6818b0a1c03a81b302f605dc3fb8031135a009415e828308ca02cc04c40b1804e0a1c3db81a3033a05ec06f82370fed009e01381a3019e11bc23a854d0a96031437d80b1035d031601381a3035a0312067c0cf0c7e0abc1748384819f0344013838d0562033a013c17f004e11d2067c0cf10620312013c28702f6009c3fb4385850e0af40398cb10fed097e047892c81af229c5b6825f125a0ecc1c28a7313961c6c38b85170aae160c37089e901ae1bf41108845153628b433287c516b10ece12f892d16da194c338867913d2243c1108a7313960e1404b425f8dca31d4593825e870b023c49683610d52252212fc57f1af903d63d58b5081a30a1c157806d07661a9c1da8689018a0e140bd817f0fee26b423a40c5850e06bc2fc80f5125a034423a858f0b260312068ca1b0afa03164fa81271395030e2098d8b01d9003e3758005001e03e43ca84df08321032047c0d10d52023c4fa825f01a20da418783b109662d241f4847f168219f465a84f304aa1d1c36686d115de072c0628d170fee0a4c0158330811f23bc068830f08fe2334372860f11fe223c58389cb041e27a410b8c5b018602f4269877108c2275c37c86df09de023c38e844908cd11862528c430fd628ec37284608ee31fd43b8425f91de258c65c870301a227cc12f880e8d571be43128bdb0d55203e40786370c6603444cf890f06d227a44cc83e91395203e23f856481a303444e5860f86e20fa22b2c63712fd0fa63758a6d1572345c5e787f681a311fc466851b101e2bdc06840e184ae0bd40bb88c681a30344422847f16c62332068c47f119a28b445b80d1117623ba068cabd145a11fc4668371114e229437289f51906159406580e101a20cc41e78217121e197430786c51c9a0fa22b2ca2d09922aac2ab856503e6323c4f948b7945a11fc4668949117623bc1b188b69177037426485570ade31d44fa48b786e2229437289f5116e032c19883cf042e386448748b7957a28b459584c90cba159448789f303e6326a452c371186a2ae468b80f50661224e20985ed07f2210c422884d0fe2292455e87d31b9e2ebc69c861f16320704162863d1065219632f865710c917c628b83f90c122cac3088c850d8a17c400d80d509861d342af856d08ed11fe1ba847f13ea2f4c39b82f703f20f7a447c6e5100111fe372847e910b0a8410d8797032912f65168abd0986132425384a901ce12f4432c21b09c920f65168abd1931208600f801d065d1a9637186a4903312c433147df8dc614c438a47dd870e1af23edce3308262062038c071138d071e29581c68faf155c2f247cf98c60ce2038c63300e118662d986188d3b078c1da83da80e3271c038804289c315dc2c38840838f12542c582b90c0206e40534071938e37bc4e387cf137e0bdc1b880710fba071c29681f907ba1384053849b0fb513862c587d6838f01c439b87dc80e3071c53d873700e224044e1869d127622fc1b18e3d108a2af40e38a7b0cba2c8410b86d10d9a271c20f87cf137e0dc417b804506970f7c1988cdb1952175c27d41c7917e071c1a584e113910d2e34e893b06c6270c71e8845157a213c3ad8843148e148c4e3841f0f9e26fc1b882f7008a17b403889010cba2c84398821713962cd4378858b12aa0c1c38183c9094613ec08d834b0692091c1d3827514aa0f720e3c7370d3a24ec45f8363138638f44218a47138e0dc417b85ed00e224044b68ba70f460f5c47083a7107a071c010895503fa0c1c3e5c09b09811a761b487cf137e1be420f8045138e1f2c4e5873114f6200462d88990d3a14f46c280bd018613da3e5c30f161204dc1c387ca8f9f107c4e185ed0a161f3c187886513961bcc1b38b09077a046c714824716e620843ef8d8f0b421cb2432c7cf0e6a1a764e382e18d3a0b843b8485d8e6227223e7c93b0f9e272c42e88bf0e621f7242ec4130a16107c1b181231c7a210c3f88cf719a21c846c747cf92762194123885d1c66210c422850d157a1f3c45f460d8446) (q (ReplayFast.packedGroup 6 0x38c45680cb0e62243c1d98843148e0db44798361153612141d387670b3d0ece1b688f303ae2814478428b8b16243a0ebcbff06e201641b688f30e6e1cc4487890b1536208c47a83070e060a2c06e81d711590a2e37a88ce83af243c483805901960db4479886f03f205ec145859f11f603ec2968903094a010c3c788931c65016639b8059121504f61db83db19621d3c083c257027a16dc0eb405990a20db447983b31206129402c81d90fd207e430088ad0b420d8c3be405985ee288c1d9890309760db44798059115a1bf457a88430aae1fc46fc802e80b30bdc1bb83dd0b3e126c02c8537020d0ece2c5836d11e60bdc0e386010fd2041c1ae836307ba22b42cf852d09360162083c6fd11f6041c4228a2d1c160e06319890686f7002c47a41078702041a1a5c4950a6e029a083c7310e6e243c1d98aa1020e1c3c5c0410791ee243c1d98aa10aba0dec2258441069622b408388f515360ddc0fc8bb0820f180c1d9834b115a23dc43783cd11f636541da8d530ea223c42548106879b0db44798307121605c42f686fd1086071c1e484a512050ed63018d950ea2132410b856f089a233a1d9c90b069622b41b688f306ba0d844788a9b104607e431b83dd11ea167c1838703093618cc02c89071b2a010c296883912050d2e1b688f306c60e041a583b30ab90d2e398890f12160ed447b844100860db4479836302820bdc37e8845157a28b442186030c6e23ec6ca80450e2214346c98d5311b223c4481821709460dc4378834a876b0db4479836306f60ece5168ba287031954600436d86d60db21bdc56b18b10dbe3728c5a86d30f641b483d686db0db41de890f07760ee439a890b0fd20e1c1ef43558636200419886cd1a3902b61aa80ad07ad0db61eb82cf07b2243c39a890b06d3079c1c343598e62243219ac1f30b0a00ea182c6e30f050c0e37983bd06d60f0c17dc25702650b7e30087e90bc90b6e1c383da85971cdc48642c3848e308c12c42698a4a334a130c32719f2298418183051042116a12dcac111f5091625884b50dae1bac18783690d6a0cdc0828a7507e108f638c8da70e2d08ce1198c96845f0c1c47a422b94da04343f142098e2e1c642bf81f78cda31320f6c533048906e6293804482c312642f541578dba1b5c25a84b11c5e0d520a8c52514dd04ce09981b907b904ce0fd83dc825f17741ee412b8bfe1b7a094c5b50bc9040e58481d3146d03de2d985770bc901660fb80590166059c1d981ad0bbd03ce398892a812b11e42d6406b86f61b0c1c0404d80b207dc0b240478dd60f9a01ac2df1b1100b63758d6080070b0c094804d06de03dc079800306da04cc37c8b4316ca0114165812f06a22b6c36e84fb006214b41de844f0b85000e07b836f01e6095c0948103025e04ac0018095005a00c401a402d812a000c081812f025603dc1b780f304ae04a4016823d006900b6081836f02ce07ac04a802d000604bc095811b009a04a410b80470c6e20fc0f6823904b5011e08180fb06de04a4097812b012a201c001804d00d603dc0798257008e10d42508447079a0ab204ac0030206013403580f706de03cc12b802d097604a40038209041608bc115863702a2058407d83b907960b6c04a8449081e128421a415181ee0dbc0798257045618dc0018103025e05440ab422b81ee0dbc0798257025208bc0268047107e08b40168003020604bc095811b042e08ac0b381eb04b7096c39a89d684b7096c39a8d6484b724644cf88db0b4e1fcc27f422b845a12ec3328bd6800707e4001415787ba0ef4156410382ae000a07bc261025103ce1dd8890806b113c39a83cd0fed00b6026812906de09a4130802d06da18dc01a80f315c203dc1158103055908ae026836d00d614d421a81f9092e189412d412f86de0bea081c36f077a1bcc1a887d9025e113c1e640f786de2b8429a86370252201c21780f7055a0ef46fd40f786de07e426685de81e72a0c016403580d600d401889c70a6a040c1c280fb086a118c250402d825209a4026836f01e60cd407b823d006200b4023883f13961cd40fc817b02ce18943d88bb681ef04a41308269009a0dbc40f820b045608bc5a18047107e272c39a81f902f61894354849b01ee17a219ac36f063604ac58489cb0e6a04b44e340f381e60cd41da83590fee20fc00a43cd877a0dbc5e483dd0b8207e21dac3350e3e03cc0268045158e04a4134836f0e6a07e429983851a0a03fc1da844f0b8a00540fc817b0faa18921dac1f9025209a4026836f045608bc023817b0c4a126c1d9c76d0bbd0cd60268129047a0cd21d7c3f70cbe313a1c2c1f90a66059a1acc129045e0d62079c12b01e60b2a1acc04d066b226402342fb95962572165c36f15961bdc0ae42c384de04a207bc07d08e203da158c05f0a6e0592094c003047e04a212dc36f07ba341412b41618dee0dbc07d82cb02c107b639a87f6806700cc249404d809a07d4001404d83da096c31286db08aa04bc0998099009a0d64021836f07ba07e4156c73513e501de29284b10de201da120c67f0e2d08c65a7899a8427125c04c41e18b0e15dc5e041098a2e304a041c53303c2127c2f0402f8bca178c24a8538801f1cd408483ad001e1bac371873103e600ba01dc419092a177a017cd1905e20f7c1ae830706ee18dc01783cd1339003e19e871f0e6a) (ReplayFast.packedGroup 6 0x3e02c835906da23cc00d88f106c2003c480815f0a06145c48188fb02c6027451941638f42291c007890102be144c28d88ad03f2145c47d805906da23cc00d88f106c20ddc3bf83270561057e485801b11e20db44798a9b06c2003c48086370dfa23ec42781cf144206a202cc36d11e6006c4788361001e240402c89030a06074c007890100b2240c00d88f106da23cc54d8665115a089c53883a70f910166487836d11e6006c4788361001e240402c890d02be23ec28b81630e9e0f0412b81cf03a70c2446741cf86da23cc00d88f106c2003c48082090cca241c28c88ac83530d34467416386da23cc00d88f106c2003c4808a9b14a6213c510834d0bce233c33288ac82bf0db4479801b11e20d84007890100d2144c4a5809d803623c40078901019603a407188cf178e22b2034c52b0b161d3c15c859e80b3006c478800f1202049c02c840909fa146c2c5841b1159006e0078901003624340eb825a8037093c33f800f12020db4479801b06c6000408088cf01ba051420f856703be037428d8b511576213c1fe83ff0eb61e240a78199013a01a43b2876300a505163018d95157504063728c750afe00a2000c90106da23cc1b186e511ee21bc07689070e2e194c00088fb1c7a21145168abd0be2233c2c18c748003240437280ed120e1c5c32980010419007e28d836316a2210c523834905fa30bc248400186da23cc1b1832311ee21bc2f68b51108621141b88769148e2af41d38b210c12085c00f833305fa0d241a3811d000103b60fb871680371b9400d88ac81071b9400dcaa31b8e0dcc3728331066604040b1400f803623c4007890d0dd608f2014ce210e2d003e39b890b158223ec1b688f30d4a2434014849b01060ecc00788ad0e62057c48788430b3e080a041c02909362b0447d86a5121a020c00788ad10a223ec1b688f30eae167c481841d0466057a041c02909361a9448685bb0e62243c2cf81a880531a9448680830052029c3f4860110a100a656088fb003623c401488ad0a4a240c352890d02be210c5238731121e0ed4076408386da23cc00d88f1158200a4456836311f6051429285611206048c041884302bf0db447983631c79020e48185a101060db44798a470fe227fc27683a7082639444868731083a243a0a2c36d11e6006c4788ac1005222b41b188fb1c7a210c52381450bbe14c44868731121e0e04481850d01db03b420e414586da23cc01488ad06c623ec71e88430b9e394448687310516243c17c890280531bac1b68373020a14cc0fc81ed014e074c0a284dd0052185c3504145896a12c409f40ed86da23cc1b183a7076e08bc5ba40c38aa6073c2e0404b8fd2178c2ef85b70425006e48586371b4a0db4479836111f6020c37e884f144228cc028890d081a243c485801b001e0dec60b88ac80371034487890b06da23cc17f836111f6020c50886fd109e2884519801b019621343e988430fe2014448682cb076a030c2c08575119e30c406d80d30c761d5c34c88ad120607e4209804b07e60514076404b884a109c243804b014e38940af40ed86da23cc04183610dfa211455e88f710de03b439487390b421e4c1a782290d8a1962165c05105951036398890d1ca21cc448687350a610e062c587570f0a0e042f042038e9e080c20e44098a260162201c6430c8107de0fb85770e190fc661e873d0ebe371456b43e9892a029a1e6ce5112010cd66838a88864f30cc47a41e986ee0c9c0f580ff066a003c26c88fb080e100c0f48682866b14d447d800f064f1644165858484131b8410442f98a1a010a119c50d1085058e1898dbc801f242c00780518dc608f2007c90d0e6e21bc1b688f3066a240c4868233120e058c17f808306c21bf4007884f14420c9c398890f043a28cc00d80cb109a1f4c0a088f70a6613641f9837b0086233c20980d30b320142007c90d06da23cc1d08151119e003c487416391e2243439b81050dd6107c0b14233921a107c19a89030dce0f34478810507d2243c01c87370a660be426d84d90ef208cc25186d7081230c4350882b06ba16841a743e9820a1b9c39a81638a66058a1e6c90d066a240c1e6803906da23cc1b086e7066a240c71988430fe20cd448180830e6e14cc0fc84db0bc6128c2d087ae879b0db44798361019603fc46783a11466283c4228e32866b14a419a890b18ce0f3219ac90b0a52107c19a83cd921a1cdc398828b121e126c2cf874e85171cdc398828b0bc10cd629488188107107c27e850b0a46147448188ad079a0cd448686e319a6020c3d9846b0e35020e3718cd30962319c20487df03ee16c40578082879b1474298890d066b21440eb89010a16240c28e84fd083e162c37889f7008a0cd448543b38b020e062ba8c30866b1bc42c5882b01221e146998c3083af145c02c41518e160c8c1d081d7119d03b610e83808187006c523818906da23cc1b08059120223dc4378043066a23ec02280c3074e21b44408201023602dc0a880ed0407143448140c380362924061820104061d3c1d940c38fe20db447988f710de1d3c481850d01850ed61b688f30a4a14cc481850d11590dee1b688f306c22dbc00588f50e060164480873701960db447982ff0f720dea1d9cb7312050546378815086f707cc2c281b102d20dfc1d3882683af34641bd405980b2075c47880e9119e))) (q (q (ReplayFast.packedGroup 6 0xd3420c804b080a10cc4f28bad010d0d364e9850f000227c41ae899b019e27941a68628889f14942c585e288970ba439b858503e606dc0368bd30b3e0f6a07ec377089a03f2118c2ff06c213e207fc3291306283c08d8845056208c207ec0fd089627c207ec44f01fa24a4001894506c207ac07f89c70b0608bc02c86650e1a1c6c1158a9b13ca194c1588221012e266a227c1eb089627c422685830cca0f640d881cd04ad113611782ac889708bc5e9444195722a9400a40bb861a05b406684ad01761fe4275443f960e10d65368ddf1b822e2a147c04509ed09462ff8251051e0852141c2830001016602c885a856b0ad400042c7858e22ba217cdd911c629cc4df442789621494378858b09e91096455812311c5090e4f2824310e1106e64d8000881f0e2c3698716881b01c448f44098a62319c4e9898f13350f361e686e50f0634bc38b866911910f36372871718ea152c46483cd1c2a23321f6cc750f06165a178c68105e230542d443af89120eba1e6c73503690ed646683b51191045e396872b022e147c22484530c9a1c542cb84b10b810dee40e876886570c1c1e441b591920cac38d86770e321b4c63a88af0b52000438688c504421354697865300862c8440b8a21029608844588bf505fe2dec72183d5019622cc0da88aa86570dec33483cd0b0622ac2988c2b117e155c31b86331172231428b83f9025a13245fa8a2d108a2d3a167c2cf065619a434c87150d9e1b34328882b0e560b4c2db83b381320e1c3d2432b859e0d1c167832b0e521ab438d432b859e16842c585b30b6e2304697867706561c5445f86e5094a22bc1f680910c6e22e41d98bf5069d0fb624787dc859f155c2c188ab0a6222fc1bd86690eae230431b82cf11710f3612788ae859f0b3c12788af17ea21f21bdc57706f50ed66e683b387660b3c46543818f562d3a167c043083e1bcc1de8a371a1e2b543478381059e34bc2a885bd0fce230429d8c7518ce16a42098663115e23140008b71117e17b41fc822114950b3e33b832b1a8a22ac12788af185622fc1c087830dc2231416783f906ba2aea1c0c381146d0ece3798737077a1cb41c0cd0f077a010c37985a10b1616cc2db88c11a5e0e1c24783b3118a19cc35e8c07070204cc362835d069d0ece1de85ed15a60e06347869f0fb60d74099437b8b0e34ba179c2f300010db628e8dcc86b316a400043578cea00020d7c6e30e2e1b8c1db83050b3a211c38c86d911f215ec0d7434d8a1a0d5a1a3c6cd0e310cae37183278b1a1c5213dc69104f61912192c7371255090e370837315462acc121888706610c2629580a685fb125431742fb8f76218c39142f98026002400883ec859b0b342c38e00859b31a42c188de82f70ddc0bd42cb860e0eb458b42c78a4629fa145c5b705f5096e1db872a84830bc4000423f8cd235ca11ec58d172508ce1db8b910b3908be1bb82090dee0efc6ed422b87b20f7c58581d1059a0262109cab9042508a61b283611156000c469421394da372c5e787fc84130f642fb83de84070d8c1b088ab028e23420fbc7591049075e0e1814b06d60b3c001808f119a258c49681d701ae23bc0f4c75906ca38fa0ebc36b059e27ca0e9c0db114106760ce8912839f1fc425583c90a8a1eba0dec52513ed06a632b865f08f105d62ac84c282c70b1c515415f8bda0104616861f058a168c34a8833105a169423c41518cbe195c51683f918f212f2085c4a70abe130a080c3f90a2e13243f787eb0f1228ec6c98a8b0446086c32f82a10f2e065a076c0031269006e539801a81072fd46a088ae803736bc000800b94e6006c005891f0dca0dc43d1400b80161aa449d400b81060ddc45f80ed0afe164c42088951386002c3158954801703b42c189c700161cd44e540ed81060ddc45f82ff0e361c344e182210c5638f44aa884f0e322884369832b019606d43f089c681071b54664859f13961cd40f983df05ee271a00dc35d003622fc1b2891f0dca1e8a00dc0031be224ec1b0891e801f0c0421f827f0e0e39241be81bd02e9000600d80010216020c2c183cd0216006c00080830b061c6c32980ed120e003c56088fb028a0402041c10b00360004080810b003600040418a731201020e00780e30216006c0008ac111f608244838e3d028a21143298a2d1a921c6a007c8ad1582042c00d800103d2240404188f111f6145c0078209120e365437e8845145a0544329871b0aae160c5ac83251805054628b86fd108a2af45168604828b38f44228a2d0a46038c7054101820223c2085c90d001e042c485815110a1042e00d8001158223ec0eb890111e2042c0af401b958223ec1b688f306c20d8c47888ad010624340eb8901020a057a000c8cf158223ec00d890103ae24340a288f10dca020c45680dd035200020a2cac111f6006c48081d7121a233c074800f072623d40b188ad039e051448386e10481073e0fc877e82c703a456088fb03ae243428b81630dc2241c6ca8e3d0f1621143628a2d157a2d843044163958223ec0eb890d01d2058c0d4c1450481058e56088fb03ae243428b80ed15ce241a00dc8cf02c6243400d823c82c7006c00783a111e20dc455c822b02bf0dc465b8b8a81db1b84076409d8e7e038c5a882d9108a08745168e03067634dc2724059847e1dfa00dc00f0dd61b8c47883a11219) (ReplayFast.packedGroup 6 0xc84014c371087e0b42012c01512be008c4758003061e23240f48928802b007c0258945004a00a436986dd06320c6c01a80151336101c20c84dc8053012c4a280df0066266c014804b128a037c012836f10e100ce025894501be27cc012841f006624a41b78874804b012c4a2836b003e00944cd803501be00cc494843f10e100ce4af899b00062324011803311d500d600188c912be008c475830f125200ce1b28456804b032c025894500060dac00f895f0046106402686d30dba0c3c18d80331252043c26b80310c6a00942ab853113ca27c442a8001153621c401a83bd026501360258945003e037c4f9804d1bbe00a6494804b128a000c464802311d6257c3ac8a0f108a1e9c51d8365083e007c37e850f00520832026c0030046055458388748097007c025892906e21bac02e404b803e012c065802311d6036c46481f906ee0e1405581ec80970d844af802311d60e4c183801f06521e84523804b119214cc1bb81f9045e27cc589811b009a0ac40b288710dc614c42f185df0566135c13881d504d2386a025c95f060e0d8401188eb07260ca402589f31472148c287899b00d2274a025c95f060e0d8401188eb07260ca43d38a3b0f42291c19e801f0e3e0eb458986390236274c29284b1168e148c4cd84170053274c258852510e21024371853113ca1c5426b85ed19bd007e4af802311d6271c0148929013a00a449489c712be02f41838361004623ac07483930652283c4228697119200a449489c712be02f41838361004623ac074839306521e843dc8a47003e138c11789f30e0a0eb414a8b1305960dfc160820502d605b43a54029803e18a405e802911920d8c4e389e50096266c00f820c8097008c47580dd0a3638f41fc8845145a382c26486530aae15bc38d89f08053012c1b8802906f621c2025c01f017a271c28982d1004623ac01486e5119218a410680dd06c62794573899a803f03844f98735003d00a61bb8028803f257c05e80e113e60eb43828307138e008c4758981113e012c464851b01ba0d8c39889f1010224a41b886e518ea155c2bb81e10e2e18ec3298c5d1c42007c2f6839716a2047442188450f720f245168df3094e13241fe83ff09c902064e3895f004623ac025809d1191012e4af80bd01c227cc1d68307138e008c47581f906ee012c494839301d20d8407f404b8102274c07080bd067a14b41bb81f9009608ac36686d105620a3a040c95f017a03844f98705060e271c04088c906ee0454494887100531b940144115817a0d844e380bd12be0c1c07089f30e0a020446484a50a06008c47586fd1086213c1e48a210bda090c34989288103140c1b1808116dd0386070813d0db21b4c05e89c712be008c47585670a261cdc4f88119022a24a208ccc7502320fb209ec02301c204f449482d106e21b945a4824f19b238e41f6413d938e0384289802311d6159c4af80bd022b0e4c0748361182503864e3895f004623ac11788c901c2041e1b8837a81fb037420a40bd817a008c475895f138e251400188c901fa02744948107077a01fc4f8873701bd041e4f98735029502f601188eb12be271c4a28003119203f404e892904b2134c6358871041e02f41b740fd800623244af802311d60c3c070c09d1251037e1b583bd07960a2c5e4409d86ca23a202ecab90869012e1ba80298f7e1102011c04b004624a402e86e510e1008e01480fd119202744f880df03e6160c01186d519921c341ef895f13ca0ba412b8a9b0c5607340ea899b0366068c2f2848d00f1037e02582ac813b2f4c025c04b0052082202ec029186a2ae46e08dbf0661012e01486a7077e1b52014c0fd11920d741b8836b1252251417f8029138e146c02e89f100960f4c35381f3055a027438d870d0e32279436686fd05b21a8c3968843044231042d087f10b7a1f1c4e9404b8096257c1b8892901fa232401489c701c60dac4a282ff06ba062444f80df07b6095c17a82e515360e442f3835f0f42274c52387b9109227cc1568705075a2c4c2dc837f0236297206fc05d13e2012c4af80fd119200a44e3851b06e224a41b5894506ba062444f83a701be27cc15687050b061c6c386865313ca05144cd80e113a614ac2f185b11c420e44043820c81c3038c17f84a5002e1ed43c885ef0a81037e02e89f10096257c1b8892901fa232401489c70a360dac4a282ff06ba167c1e0809d0e1a037c4f2806d00020e4441a409d8a36260444f85570b06164c2bf8bc10c76225404e89e481bf1c6c38681b3036e02fc08a818705d638e202ec04b12be0dc449480fd119200a44e380e306ba2e94414404b8052271c1b8892906d60d7407e88c9009627c406f869d01c20f4c1db82af055a160c38d870d0ca627940a2899b00ba125c05985df0bca01b42958e390b8903861bc87c907b60ab40cd871b033e103a06fc2e904ae0f4417280e102ee06fc18e8cfd081d012e39b8bd303e604f2014c36b01fa00a41bc887f14c627c439b8bd30b0a07cc1db8cb1089e041c3e440298976012c00d86e3053232ac014404b92be0dc4494836b128a0bfc1ae80fd1192062444f89f1072a012c06583290f421ea4523875518da1cdc5e9858503e6113c4e981230a1e22f41d480de809727c439b895f13e2112c1b88929072a03f4464858503e621c400089f106d625141b88929089e)) (q (ReplayFast.packedGroup 6 0x2e3203fca9b11aa070c469805911560d8c3a0884f0eb6288428d870b11ae21ac1db8bc500fe076446880e30bce08940a483a5023a1f0a058c3610e81007e369838a8003007c00080d8803f007c0ec8827000227d4047892d025a252417f80b106ca007c1d38637133e38f4421884f148e28841a48143048505962ef85e50b6214e2000c0d711de05944e5851b01ba023c4968365033e27a4000863118ce0e744cf85570701067e0b289cb011e24b41b2851b003e035c47781dd03be07644c4812d104e25241d382ff033e155c39f80430eba13020cfc01f01ae23bc0ef81651396076441383a7025a2524047892d06ca0d641ce8519044e323a0b2c01f01ae23bc0ef86a4804f047c0668148803f097c1b28027016227d406b88ef073a0e4c000824100560d644b189e90e2e1b8c09889cb0a36033c00f86370aee267c23a83f902ca045410b8334803f009c05889f501ae23bc1ce824100560d641c989630e2e04c437180cf003e165a067c4490f3a2fb200fc027016227d406b88ef0726258c1ce802b0e2e1b8c4e581c31292146c36886d306b2036c0a08bfb0a960e9c70f8a770c6e275c08d801e804f009c06780d98e6e27d2067c0d711de08dc5ce80db06ca1d64519896303862522013c027139618cc1b28e1c804f2d3431b899f046e0d943018e3d1086213c3dc8a21019e067c12089f5047623bc2c281f3004e031c4b183a706021c0c06c88288477036c11d40cf86ca08840678db113ea194c3ef424386ca28cc0968948847727a41b28a3303ee22844a4836b035d08de0a08564846b0bfc037423388e61872108c2af03f61f02107c0031279083606d86228417219c001887684130d8c70742058952035426241ed8d661ab402f41e988d611bc26b4001952a00020f2c2f10001078614c8e3880370a6400d41cd982a0002013c0270001072e1718000837f1e6c00041af85de0002068c0d10001069e0d38000833f250c0004181853206020cdc2d50001061e14c8b3a82db35740004165888600020aac421000104f63d68000826335ac0004119853238d208bcaaf000104563378000821f0f3c0004103999a000207fc2991a990386144800081bf2e4400040c794be0002062c8530001030614c8b9a817f2a7c000406d80da000205ec285000101f614c807c81570a64345409f85321a1a039c073000101ee14c807a80f30a6403c40858e860002040c2bb000101d603a800080bf0adc000405d857a0002025c66b000100ce33d8000805719e40004029846e0002012c2350001008e37886ee803f14f43164015802a00a44f8801f06220dc43728cd90e3220ec59d8716803f005400f802913e20de4011802b055a1cd40cd83b704ba0094207871b04661674371854f05d2165c238826d057900ae00a801f018a2514494802b1192008c47580db06c600a44f88879138e146c01987170e361b842ab89e50096266c026ce3d07f23112019c02b119200a44f8801510f2271c28d801f018a251401188eb006615dc62e8bbb1c4100ce3298015003e03144a2802b11920d8c01489f10e1a27940a28032805300ac464801f002a008c475873717a61cc41db80c510461d3c4948cdd13a60e84014404b841a007e00f88c90057016400a401f803e27c43988015005624a401188eb003e27c402683a10e6e27cc1db874f078a00a44e9402b802a0c44026804b13ca007c4f88141004623ac4c0837100ba2cd4198802b0d9a1b4437580cb128a271c28d856f16a22bd4421884513a6291c51684c509921b241ff8035071603045338a79085901761b8802311d6370411a8a6d0002271c5d6851b01ba2d442fe8844809b00541b28363125225141d8883a80570ec41888b3506620d5436686d10dd6044457783c3168200ac14981ca80970054025835d06ca24a4374823b1669012e00f89f1002a008c475873717a61cc441183b70e9e24a44e983a100520c5c06f40298a1e008c47580db002a0de444f8945146618e4091809f0f42291c5c3401f802a007c014802593e6005401180251c4e06ba014c9f30da61b341db852e803f007c1ae8015004623ac4c080290dc61b9437089c71252279406e8b510386210c4278945148e288439a82ff1b5622840008d6b0fd21eb401ac3a70f960aba014c01f06e224a439a801503862514011802911d5007e00a801f1252366418886e519b22b8c6e080bf071e1ddc3258716803f007c4e38015038625141b1802305fe00d436686e1046627944f982d90e6a08840008a9b05dd00d600f80150386251401188eb004a27cc39a80298e2e1c64329857718ba38841ce8086804b021438b401f802a0de443f896e802b008c00f8015004a00a44a2836b0e6e1cd44f889f30dc60ef437983cb0206045c2594029802a0ab4014822f119100a602580150052007a019c20d1335009600a801f0e6e27c4012892906e210fa012c02311d6257c019899b004a251401a88c906c6115a01ac44d002900ce00f80350066031c02688c906ee017c549404d804a251401a8033062a012e494836112be008c4758e67002900d60128945002a257c01188eb062624a41b0803506ee399c4644035803e082c31a89e5004a2514189892906c2257c01188eb0726084400a8e671192017c29a8afd04ea000412b883503ca141c0b2813113a500ce0128015003e) (ReplayFast.packedGroup 6 0x132410186bd0c9e09b40f680f5124a0fe448c4203893616ec2ec82af09e207dc49041e58fd2176c34d41dd829603dc27e85170a06146c4c981b509ee07e425f83770455071e2c184d482e303742a441118a362d4407188a8812f025c1278097055604420adc1b503ee283c42286fd1c7a13f4640897b132e1b8c25885ed1531044661d811106ca0d840da8003188d044617b80970c6e2f8c00880090026041c0da86131c7a2114516863717c61c2c38d86330aae0b3429884e1195e03745aa410783f2286204bc097036a04440838042822319dc1b2836318760b846b741078cee00240098011012e184c61f802b0ca6342410b822118760bdc5c58ba703e61a9408840978cee041c3f080970a2e080a04bc1f90cee025c61d83730d720f7a04bc677020e1f8461f802b0ca608840ad80971a1205c45f1415b86c2000c6b741078a6214cc3718e4e81ef077407b86530cee00ac0838c7502b6162c2db85b318ae0e1c61f823f0442071c0da81f905fa22745f18d6f0a160d8441a80970035071e110850f06ca36c424882d90035056e08382df09ce0792083c0f7005619dc0ee857700260024008822f059e184c2bb853109c21c2c166855701ea041c61d40f581ba0d941ce80f481ef08bc3ef82cf02b608443f480f70c6e084a07bc2cf02b608443f480f7049e1f7c0ee870b0b0e0b342708c3b0c660bdc657809d178a098a0adc7df03ba123c24d84950b3e10743a782270b7615dc27081c7146e2f8c0ad8c46844f126c2cf871503ca1b342db89ae84270b7c2ef858b0a7108461738c08840718dc5f141e58e5a1cbc36686af0e29077634c86690b9219a434c85b703ba1c5436786cd0ca21cac16983b283bb19a42db85bb0fb9071e2bb858718ad03663988000804f143c32e86fd109e21143ad8abd0e761c4c2ab8571007607640b880270bda03620b7c7030f7a21641be837f0e2609e40b7816b046505460a885f08387186400041b9947222820c3ca9b07bd01662ef8d69014d000602c8000828f18dc00a405980b2035e00a808f83f22f7a02cc015030e272c289873713ea051c047892d06c2035c01480e90ace01644b1819f8726304a0c3c73713ea0ab437187170e921c6200dc39d003600a20bdc043002905b62c28028828f25240018001919a000400a41178a2603a462a411583e600a2068c8cb13aa19844b0408184c60dc4489402991d602044778731005102c63f480c6805323b401488e10dc61c5c38c8669123902065f488e70102024408a87411086292434780d111c62dc431b8d748103051c068808111aa0edc12d872f0db2030c1c54081828e1cdc5f488e7022a1d044278a21005223844768081123a02c2040c02911c21b8c5f488e7022a1d044278a2102da19a4721808081a30344378802911c2045c57d872d0b7a237c18288ed0e6e051a08bc1150e82210c52383a7076e0ef446a8c7311a50346378802911c212c408d80d1022e1cbc27a84fb0372024208bc63700862fa447385ed0de2046c0688afb0b7a237c2df8147022a1d044228abd109e28844218a49148e00a447088d711b6011453785291156061c347869f0c420264123809b022e23541ad88d306860d1426082970c1a05ea08bc24717d2239c2f681150e82211455e884f1442235c08b8e430c1a234463588d30496092421c411786f2051c0f28116830f138c014842f022d05ee0cd88d081a31bc401488e1074e0edc2cf83bd11aa026c46983070c6e010c0228a6f0a5222ac08a87411086291c5f488e7108a2af401488e111ae149c46d80430bda13046ac860d01a1051e08a87411086291c01488e1030e234c0a383a7076e0efc2cf88d50fd20c1c1a4811b02f6109c212417b8a660ddc6a3414785ee061c46981150e82210c3f8817b1156051c2d0858b11c6109428784ed0c6e35d4021414797d2239c08a87411086292401488e10c021cbc3f4868f01222dc40a388e31aea10641f4418785ee1bcc1de836b180e04ca0a3c077038e01120a1c21106d10346468837101a1045e39b88ec822b00a4470822911a21bac1ae821281b3182c30482230436100203fc07f09d5033e3838916805300a42b1407f83820252014c02911da1cc401488ed11de1cdc03f810711a101fe01488ed024e01fc46a80cf073e1cdc39888ef11d60edc06c82f702f5036625d80d9076e1d3c47582290e82213c51082dd005e08d42db830281b323ac1148741109e28843f481f9180e0b743798234819f01fc46a82290e82213c3ad802911da2a6c39b8731002a216c477812d11560edc3a78bc511a6146c07181d9084a052203fc02909760c041148741109e288419185c705ba23b4398822f11dd00a65f488d711ce23ac014837901b2234402c81c305ee08a445588d3046a1d0416c8843042e08741128221148e04541ac811700fe04c401a86d3019e2fec46f40d9805223ac372871906221c5c3c181170cd2237c5fd8371030d00a601488eb025a1cd40eb402991aa23ac47388d304061d044278a21005202c61ac8e4318ea2342014c8d304061d044228abd11ce23ac0148653167d00a62ab88d304061d044228a2d11ce23ac01488ab0a36093c46880e309920fe45184081849e2342014c2f711aa000c1bb814711a6234410180b1109e2884721802b06b2037c11783df16160bb40d380810052)))) (q (q (q (ReplayFast.packedGroup 6 0x158413d84dd070e2c94129408d8d5a18dc006827d0b9e09ec16d400d811e1cc4017800500860c8c006840d0aea05b4375846f0ca6232c451898501ee279c4ce8c690206008c2f68d091c7a008431d83710436210c427884502861ee43c48abd12c22ad4304870507ee1e5c0468459075a31ba046c02f06e2050c55a82170aae0f9c16580cb074e065c14d806a801b18cc25d808d00860014329802f0dfa1cc4422800d13cd02fe46589e7133a1bf406e8845145a0822046cc810a2e22e202ac97b0df90036046899c800b1ab40968005011e020a002c00506ba11bc017800d0fd218cc05f80ab05ae066a006c02f0582106a002c043025a0d74237802f08a6012c3248005011e020c17b809300fa2fcc37580550bba17640978525099e132c4fc8451062a0cdc36f826f001a02cc0034093822a0f7a02ac12d011e0bdc0418637000a192c324804b06ba11bc0b6822900fa1144189822d042a094435b826702661fa405980a703aa0262018c1050dd61dec6918ce0800f09c41348098800b010c35c8453025a0d74237802f000a173c08a81f917e6020c375810d04720cdc36c803100010016003812d06ba0f7404980ef00aa015c002827503a2398a02ac007025a03bc1ae802f010608e402a8099006209c2049c12d06ba00bc049826905ae0014018c73111960d8c4a34005800a015c13a803102ce0574296813e859b251c1b0892a85970bdc021812f07ba04cc0fd81e70b9e0954561863704ea011403080050276350c03442c18c6602aa15ec6ad00010aee11a800082b308d412d8282817f18dc31980ab021e056405f42b78e62279a159c6e312e21c5c3348a16856324d4488893b1282089c458423f8dc61c642bd823f0e2d0abe32f856900ce0fdc3b942ad85ee0a62155c22101d22d741ce8aec854b036438d429986ee07ac1ef428985121c6a119c4b10a4a08dc0db82330c5900a60368028852b15bc43e42938c9601720f4c4b103d21eca0f8c1f1051617920e5c04b039507f6121827e831306240fe42918312165a0d9c1890b3501f60c4807c80f7062403d418583120612014c1b3005107c60f88028851f1624014428b8af200a20f1c1e3005101b60368028835706ac01441ad835a00a2039c073005107be0f7802883d707ac014407580ea00a2144c593005105fe0bf8028834b0694014417782ee00a2006c71f0019012638f8048850b1c7c2e240018e520002141c72d000109fe395800084fb1cbc000427b8b6e000213cc3c7000109c61e0800084d30efc000425f8b7a000212ec3b70001096e1de800084b31c9400042438d3e000211ec69900010246048800084771c9c00042378de2000211ac6f3000108ce2938a6482030e5c080416f873205ba007c43d001d03d628d80f4839b11240e64231867a18e2104c5171c15047e28782088177047c05d422f8a46397a00bc505002d07ce2b381f282531c1c094422b8be609ea0bac4a702e908a625a89a2844f0d9428c417d804a05f2109c6e30479069e30a81a681ef180c07b41c58dd60712016c10d0059008e291802284231b5c36685bb0baa329a101c5b30001066607280d309c9064e0c9819900ca1e5a056c367061e02b471441f381ba077c0cc40a1814210aa0f6c02f002906de2c5800083631cc40d1c22f0001002e06d80e3001600a20c1c0031281060639a8731005e279a0beca9b056905e6222847b148209fc1868c5282cb0fe4280883882b706dc014413786e61ffa094c6570f1903de62e8d6d13e103662bf8028815f00bc4ce4097817e2a6c3c082b480ef0d84076402380ee267401180d880ef14843528c8080d30dac35540238a46148427e80970b1601a46408077008a008c05785750b022f8a057c0af0bc6167c3f482a50e5d008e148802280d314840348097828225ec2878d8080b30a0c3f4813c805f04a404b85770d4a18dc09b853900b200bc157871b0e32007c2a986b70bc100be02180970aee1c6c32981370c6e00bc01480f7000204a40da8c750d4a0d64633853f025a35040c1839d02b501663528637025204dc29c80f70112126c0fd8058826f04dc35b816482b706d464086fd02b62114492840d011a24620b2c0970aee1c6a09bc637012e15dc352812902ca076425b85b10aaa00bc01481b518ea010c022817906ba35040a1813682f3320463a80790dfa213c3ad814902360d1c216407981ba036c48f402f81ee04a404b857718ea1a941ac844703e61c6c01784950bca16d42a9838700f206c40d983db030204b4585402f812e15dc38c86d10d9a07cc38d81290d4a0d64223816509361aec03c83db0aa605e40be8625005e04e470984fa825307e41bb80970aee1c6c1ef83870d7604a20c1c91510e624942068913124224643828503094a0fe437e878b108a039c06a8a2d157a321c3a68dd10be2195c23b40798366068c03c41378df213ec6448137030507962bb8c7483bb09f413f84e482a3145c5168abd02a1052e1118864812f052c04b41c781d208c20a5c6690e3622540e380290fbe093c17b8043029618dc08381b51a8207941ed81dd19021bf448f893b12da270c421884f18560bfc5238a2103ee32cc01a41dd85ee19a438d81e507be0f6c127814b020e06d46a080430c6e011438b86d10d9a155c44a81c70052077406e86fd15ea213c4228a21145a) (ReplayFast.packedGroup 6 0x1b4c070805f00ba02f40d581ad034a01b4039809907b6032422840f581ea270c371819f064e32ba07ac19f195e0a24078892502e6159c28989e5030623141b280f502220d64120821708e201720c1c0f1124a03a40c186fd0f560e4c25f895a830703c449283610305067e0dd80f1124a07544a08173054a2f344e180e90ace1c6c38b854b0d9a0a0c289836104ba067c4ad41d5837605642a5871a83771cd40b9418183022792078c1bb13ce03c40b9c02f13c903c607881bb13ce05cc0ea83711aee2a9c18a87fa83ab06ec58389e682e706ec4f38b071a1903c64f2818103aa06ec4f3804303d21fbc3ad832317ce02b438b8c75128231741b88b070af61534553833309de270c0b986df01e208dc46289cf06c639020f4c1bb13ce0c8c5f389e5008607540c0871718ea31742ab857b0a9a270c1b88b07154e13bc06586df1b9208dc4e741e1870e28920eac1810376279c63a832317ce1c5c62e854b0db20af20e8c2f70125007600e85de83870dcc0f583d907be09c41c341bb86e206ea01ec5e5007a1af20e0c3db0ba21af2061c27d04fe08dc0614177918e05dc04c41bb8e6e06ea056c25b046a02b20dfc1ef013106ee3b4870b03420adc00341a183f62ea20ccc2f5000d065e0f0829082e708e411687fa81d724444578083024603aa0b7c3a7000e097412d849b122624442f285df060e06dc2998921023e22ba0b3c25b046a09fa048c1b702ba09f4208868f16e2024209fc489055d04e627287970e123142097c3a9075633d421b4109800a1a1207bc293056902de12d83dc812b000c1b588cb06ca1d64313895312c102363758ab91a1501560b68525022a11b40ad40398a4a07a200ec005014e1af42a58285047500363478b70800b18dc017801d007a03dc4f38103000200143298557133a04fc0b6800d12560e74110822f011e232a00ec01d0a9600e40fc834a807b1cc4000403980021cc42ba8001000a194c2ab802f027e0d5c006803c803b0a2c2ba8001000a194c2ab802f0c6e2174398800d027e232c49580f506ad000631b846f0002199c356801d0fca004c00883ef011a315c02a8038811b004417c81b7046e13c427d852d04fa074412d813880ab0004333846f003a2f8c0178c6900aa1ab41ab8005094a02341a783990b4204bc648401d80aa12ec356800106ae00143298557005e14fc2a5828b038609f415d807f003a0e8c04a8197177a1c4c381825d129d02565a788450e761c4c381825d1a0500764518985133a251c4ea8b4f0a2e2bd425280ab0826210c00e80d5069e0fd43f88a4908762ebc3ed81c10342100c04a4055800200bc02a80f70aea272202ac46f0002199c02a8357016e210417c816d02ba0e8c62b808d8d5a000400286530aae38cc422873b0e260234381825d192102de23780010cce01543568357000a155c2a58575051609f415d807f081a25b444583a704ba001c4df8955125e026c7198a6b02dd01564c8857517c500f64ce80f712560a2c1ce810880031ab400080551386265c28b8979000a155c03f89cf15ea129405586fd003a210c52387f11492010c6e784130b4213ac13e82bb03820e9c4a081a1007a026c0034001805e155c329800500aa04fc0b389910002049c48c4001805e0154237819908a62fcc025863b000a059c0cb86ad00fe264c37e88450e7621344218557132202ac57a8653027e0004684804280031fc41fe801d019601fc4c984a51106259410b821b0002168427480b709ca1d1438087750f0e1c4c0dd839902e5000600086d90d9a0ce20ccc02f000a01540b3819708de1ab403f89930dfa210c4c8855715ea032c2528653027e2f8c2a5828b0386000415d82950bda342436689351232085c4ef8b89129d065e4c8850313261ab403f4167805e155c329800500aa04fc0b384fd0046142c28b88bf137e07e40db80a70d5e126c003827c82cf001432985570dfa213c4228a21157a1cec1f1819707f20fdc206888b02ce182c110821d037e14fc2a5828b02b20e8449d87130c361bfc0cc4167800a194c2ab86c70d7e296c0b341978e762af43298557107a1824308840d0d7e08840b3c713037e0e84145413f933a279c4e4851707f220f454b40ab894a2a3437e407f836e08dc000405582da15d4002846f0ca6155c02a804b020632bc17c8009002600445f1815d07c2202c28586fd108621143f88abd0e7602ac38986bf0d821bfc380860900fe010a055c3a1073630ec3b78371028501560b6802f000a11bc32985570156191c02a89e7132e0e8c021804502ba273c71988450e761c4c3608703069e340c2d0812f84ba09f202ac02f08de02ac31d816d000a194c2ab81670746065c021804502ba04bc490813f011e255c02a87031429065e0b6802f08de02ac31d81670086138c1d1802f08de02ac0028557032e023c02a41978bda18ec3298843108a1fc455e873b097218241f1871304421b0438187011a0601fc09f891880ff142c20983f700fe0d3a0b3c0050ca600bc4518985133a010c02285ed02ba27542858a691c66104c3ed8d090402210c162869504461fc4417879914820934256887a82bb06dc11b81bc827f0c4412e8d66825f088440941098aae15d414589c901d20422046c08d005e199c2378c3b0012004c0088c69024e0fbc1f588410e6205b4373827d0b9e)) (q (ReplayFast.packedGroup 6 0x17b420983af060e073c1a0833f09d613b436084ad0b960df462783fb03b90276253810b0e121b2a033c3f90ace17b45458cc3101a205c40a88110d82129c25487b90f3e1fb45ae80e700ce07741c1837d0122062c0b5816304360a9c050817880cf019c244845e81230aa40c5838280a71d8440180530b5e028c2e640818bda330c1ff83fd060e2c844068815019e0f243f68709040a03d4272407f86ca34243298110809714ec653403d87fe0894544403380ae20da014c5111599009e3c18717032e1c62008c7170e320364710400d846e09fa004c3531a560d42000c1ed0022003c00089470012009c0068033035a232c01489d5036e012a014c02912560d8c091803d009709f40a981a4807b143c2d0827b04ae0f740ec85cf0bae1bf4421884f0fe21d6c58d84e90292272453d84a319c500a61b182ff00520f52019c11507b100360138009001e000454d819b030206bc1ee82cd125625840fc88cb03ee02743d08a0f139229244228e3d0dfa2674287800c804f00240d08006803f232c4e480dd130a228c007899d017e052c68840098002251c007835d06e20ddc49588cb05fe007c01380db0012215c014c7a1148e29245dd851b0a1e27244ea8091002900260078001128e0d741b883771196007c013892b001207dc3d08a0f1492211471e899d0dfa2d4428789c9001b27540ae81b70822102c006827c804f067c0c0401f80020ddc465837112560d7400783a704ba001c1e98961004e007c0fb8393141e08c442289d51c7a06dc0c6899c804f25844658e430c561e844ce8a47092e03440db8308803f0f441e9800700da005424d827280030004008c36b003e067c05b4001800200541b4800f002a010c000835d06e20ddc0138827022a1fa4121863704fa06dc008402786ee0dc417b8181027a07643f482430c6e09f40e081b70406012c019897b18ae30ec697820d188d00464bd865d1a120884457891110e61bf442187f1074616840db8921024634ec07584e9081a104c36080271231002602c813d0712079c36c812703090006007825d000e07ec0008009002219741d180150936029c2f284fd0aae340c381871310b229ac37e835d034100460048001000e07ec138825704d2096c12e8015093600f405385e5047a13f400881a08027098c4894011800a18dc1d3800f06ba0dc41bb808104da1bf40e687030736017c421827702261ee41be8575060e0ac2004c001000e07ec138825704ba003c0148015093600f405385e503e208f427e8557051e05b400488410ede004c00886370e060e645cb84808053000400381fb04e2095c134825d00da00a400a849b00fe179400280848053095c083806d03f6005424d8161003a17940b685388003001c0d0825b036e08ec00381fb04e2095c12e800f06ba0dc41bb8173005202041cd80150306126c31b86bd0dfa007429c8001109e05bc510892f159100a6007837706e2096c0db823b04b2080c00381fb04e2095c12e8029002a01bc021849b0c6e1af44d4801d0a7204240b7402980da00a42dd828f02da02cc376826b01ee285a014c06d005202e40ad417386ee0dc412d823b000e07ec45888af002a010c4d4817282a7054c3f441ad83f206961ee819f85ee00520c2c05907120e3418f8184831b14ac15c418389fa143c01189d3092a00720c0c11507b505ce12083db04e205cc003417f8b0210a20b9c49b05e6072c01e82031a5d02461198a2f0121054e1218014824f080c14140fb85fe2dd409183a704fa33ec02140ab8a061bf44228a2d07f2303c0c680aa80ff08f403f40f1836a232a064cde104fd003e064800e818f09e40fe400f8302003a00fc25b06d6000c11a81e70fd209545658353063605640db813a801f003c1b5825b13ca0bdc1eb400f928229f4078892506c2007c4f3800f0742265c4f282f70086031c02281c71466270c507815d108a38cc4e740c7801e03c449280cb01b603a446289c306ee2a0429983dd01f6001a007c1810192003c11a811504b60dac1ee825704f60a0a007c181128203c449283611282049c06480f1124a231417f801f13ce031c1cf8979112e04540b9816d13ca00ec4cb802302fe256c37e8a1f1086213c10f82190f7228840a98969001e010c4178045030605744e741838246047c20989b919a105fe08a825d104d05ce0788925118a0bfc00f89e7018e0e7c70489c2824f007c0d889e6818f031c064c01f0e6e279a063c115027a007c4f381150192256c06389c302da1cc40b940c7803e279c0788925024e1cc40b980c713c905ce1d3801f13ce03c449283950e060c0412d8007128201b4014836102b605a4065837f17b20ca2064c115003e279c09e873104b9007e0dd801f138603244b88c5c803f007c0eb8940803f068c46280f1124a007c0b983651c7e179a00fc0f10192249400f839d0cfd007e06480f1124a05fc1c8895b18ba036400f871882ff19fc064401f84ba05fc00f40f5849217d2070c25d04fd005e0718017192503264b7817313ca032407a845308921c6c14882ac8193270c07880f50c7624944bc8897118a22341b2851b13ca00bc5ad80c901c2086410f8b51108a28b419d8c55099213941fa8de881c303c44928365022103264f2802f13862314078892506ca1c5c07a845308920d641488073042e0442039c2410da2) (ReplayFast.packedGroup 6 0xb64421884f044a291c3ad8031027a07640f181ef029202640918243001a2752018c3a70f96001a014c10300ba017c0368075000e31a409e80bd03c60262013ca9b053100460048a9b002a0044015835902aa00a40188027010a01b40d580070279009e54d800b04da01ca00dc365076a020a004c17b001e006c00480270002005403f80810e6e00dc4a3803300ee258201bc3710e6e08d412d87d90c6e26740518071005a20dc11481350a7500ce03f83970102148439b89851146077c2f68363060e1bf4421884f108a1d6c3c48abd006629ec038804f0cbe195c31b899d006e00844ea84b10096155c2ad80571512086c150814b0f2e03340c7405791460fcc26f80cb01f204340a48837023a07fc24e404b8bda008432b865f0a420d8c37e884f0f120e5c0ef88850bda008429083630dfa2134404884f0f121d6c421833501ea012a027c52106c61bf44268809108a2af442787890eb6210c523884b0e6e261445181df0bda3424304821b04460fcc31b899d027e012c2ab80570a7612c426f80cb0292053c08e804f00f5015e26c8cd3019614244ea404b948e0e5c0ef865b0096290434780570136122c003806280670d8c29086fd1086291c636884d10122114516884f0f121d6c1cb856701ba07cc03384c900ca342410d803281031cdc465407f86e2002c17a8257000e078c1ec407b9482015a03bc25d1075018e5ab827c80af0c1c1d584c0809729243dc83070bda04a4310861f0272108c1a2814c80170f5c00583de803700240078001004e005412786690036012c290824f0cd202b43298c7506e22c1c17b8ba707ae001c13480a901de09d431b82171a120d8c3998935014601c2025c0ad18ea155c12786530dca1e0c45a8867079a22c41b88d5b1a5e2c1c36c82371a6201c42a78333118203fc10b84a5010222ca00dc37105ee2e9c1eb800b83de001a004c0270002003c00483250e6e232c1b28e3b109e2884721896103a627c417b825d00620f6c36c88f903de0e240618177051a0302004c015001e0004013800b003622bc17b800906ba350412d816702b20f7411e8057123e1b8c10981571876152c12f86370095015e013800f0002002c00d88af014636ea004c00f0002009c005801b05ee22bc0ef82c71c76210c4278a490eb6015c11a825b06d6059c0ac83dd0d1e08f40e482c300120d4412f811b18760524109807880af0004013800f0016006c4578e3b109e1e240ef82c71222018c329805712260974207823f0e3605a420680790aae06441518dfe80af197c3298e3b109a20244228a2d109e1d6c4218a4703be24542f68c6d00ce247c10986371232008402b821b01e9019e0ef85671a7a390406e8a9102e2053c1ff81a900a5018e0078001004e002c00d8911115e38ec4268809108a2af4516884f0eb6077c163891510e62c8410d8223047e103403c85671a7a39041028c55029e048439e805280af1b8c1838397109e1e2442187b9122a21cc5e687151876155c31d865b0f2e04e40ca8063025d00ce1cb8845145a213c3c488430f7229ac0ef856703e603741fe817103262e04031822b02f1006e00d852106ca036c0dc401b802a0ed4458836d1775002e00582c7115e075c0418015003608fc20686fd108a28b448a88730ca62d6c19d86371232150c1fc81750295006e11f840d0dfa211455e8a8b1b75002e2f68221006614841b28e3b00fe210c4278845003629245108abd065e010400582608067005411083b505ee2fd403780330722006c459851300623424366889a8067088450f8087013e34c2018c25d018e0f6c14181c9037d00a613481fc804f0054001800f004e00a41b98147008a17b400081c3026e0bdc55a8a0d0a3a1cdc4518985128e2584033830700e229ec08289f90062275420983af0ed600cc32b8037101a210c30686fd08fa1e3c38484e5016a049468d883713b632f201bc657082617b452481cf16e62dc40d4824b1b1900ce082877b001e1cdc4518985128e019c53d85ed006620345908609042e0fcc6db84df106e015c01b827508e203bc045807a80672614451851d0bda29240508b731a12091c10b82751b6e00ca018c373000208dc29481c504ca097c01884690365009e014837300ee009c053407781660f5c4be83d88053051c000800f00520054192800300ee14741568bbb1b0501de4ce89a901d900a600781470282000400a80a700ee00a44398915033a000c4888067047e247a033c307072e14742f6856707f2054404e881b0fa2019c32f865702020354073814b09ca07746c98249040e205a014c00f0002051c00a80a700ee00a428e8bbb000624ec371889b0006005425f892f001e00040a380a7002601dc014851d177624ec498814104160e7411085ed0c16203440b87b90fe22924510879f065a039406980b7046e083c20981cf075e0774154809100c61b04383815f050102de10984bf00060aca03bc045123203b400184bf044201dc1ce8bbb05fe322c04384fd0a26141c3d086531322264c5238bcd042608dc5378be3023608f406440298442159c15586c9005102ce13881e1000d027e329896e804f0ddc00086e5049e31d4583846f0592009c5368451013d029e0f5837707b2066414c40a38bda34f41fc87ef0fd61e2451d8d930c120a8414f81f28143292469c87f10f72))) (q (q (ReplayFast.packedGroup 5 0x31442a3811d095d004e02180070002000c1b882f70126004406e851b005e050c4b08705156a2614451800f0bda004c4a3830f0c6e2674010801700d218944ea81330826059426382bf01760c2c01f4017801e0fe42f6809b011602240fd849b02660e9c00c8609002e195c2d087d702010066000800f101a20543dc87ed00b61b246a94017801e17b400087050c122a24329865f0cae086c14e87dd0f2e1a3c17d806a8027003c2f6851b097600043828141005e0d8c1838b511086076c1e484a70c6e007a008c007011e03c2004c7050655000e0008007000624a401780f28007000439880090006001c00a80f106ca003c0e98a0f108a38f4006c02f1bd9002600380d6800700043988009000224a4001892a80130024005c731000100260bd8009002a003c00380f106ca002c096806e80170454017898504420bfc16c89c902da00ec4ce80230c5638f419a896110860fec4138a47006900261568014800f1cd400040038e6a00ba000c0010e6e0024001802515360dc40cd83df04ba001c0d380a5015205f4325809680070034008892b00160d9416680031195002e0068011001624ac00480010026148406d8019109e28843ad801703ee085c12e80db02822a6c1eb83db06d6251c284801513aa08dc14181c904be062408180a500b900660098e3b0001005e5108b7b128e08d400c4013801a00440d188ca80170024006801100260004007828713e224ac54d88cb06ca38ec005836b128e0bfc4218a47130a213c5108297006204f40f781e301321fc4290824304fa18dc4ce80fb13aa097c136802880270024013401180120142006c001001e0034008892b1392004c4658365000214540078017128e08d400c884f1c750066510875b0129005e4c288a30a2a0d942b382ff0e7e005c0ef80e90dfa2aec16c884f108a21341fc821d14421d6c516880907e2053c090811700a5004e4958003059a03a455d83f9090500460068011000234c40048013123e22fc615801b1536075c49d801500560d6438b86fd0da6213c5108ad703ee085c12e838900ba2fec23880c48027075c0008009001e05ec04185671a6217b437e8843109e21144268a4714921d6c5168809008231e41028013115e244403c81df01fa053c69e8c4302422aec62a892100321b24029823700621cf413f82491835004e2b38d3101061bf44228a2d040a31e42f688431492010455e8c2b1afe1eac2ca8b5f007a0e4c10e873d00261f3400a83e502aa2dc434780e0802300241bb818701be07d4003400d801200040078011004e27242898a9b00160dac00a80431256251c17f89c91196038c1b289850dfa) (ReplayFast.packedGroup 4 0xd940264019802603c406e851b0002003c001855f0ada005400b8011005e09041b2822707f238f44518985017e34441c980ab0f16210c4278845025a194c10b8225043a017c13186c10952217c3ad8a2d157a251c2728a4100b2048431e8805074e16ac391401783da24aa009c00303f22faa008c0af133500160058015011e00bc0018011025a18dc021800f005e24ac4658365128e00044ce8e3d109e288442187f1148e008c17f89850bda00144ea812308261f6c08f872109d900162588525008a00140b6811500aa05fc2f185df0422336a002c2ff001e0d9414b80030482036c0fb8ad7006a085c05880590262017c00280388023043c1b8808c80130dc40e8400380021cc400a8043000e00bc0008003002629ec0388637133a0044011837102860bdc0498ab512c205044c288a3001e17b402280210012251c0168245002e2754209801903ce1fa40fd82551596018408d813b189209d411482170bba174c2188d1f12ce0fcc3ee8a890d1e37d200cc003005a001c1b882f7012600bc00083dd0c4a0eec1dc849b003a006414285e50b02133c03e8e11008d00660008453023201243ee4017848a00b41878371005e149437c81bd00d208a42d881fb106e05fc0958c6880131c141b18307075a1bf408f8843148e1ee40048b131be6)) (q (ReplayFast.packedGroup 3 0x260018009001e005400b8241020e03c400980e3003a0032009c0030016090408380f101c6146c0078013028a0032009c02f130a228c22e8637133a0fe4688878b043a089425384a90ae5002600580090029002e000800b000a2174002800b002300bc4e3400b8016004400980f100320d8c00a81ed05c2251a00cc0030022003c00980f101ba006400e81470035007628d804c803726740f28861003500660a380188037009454d83710336069c1ef40198aae004c07880dd0a36000c008800f0032344400a81ed042e02fc0cd83710ca6069c20d401998ea2672008c00b028e004c07880dd0a36003c00c80170022) (ReplayFast.packedGroup 1 0x150c66001c0008003000a2174002801100070004398800b022a000c004835d030d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2313460 : (runProg 6 (evenMask 217) (s2313460,get4 s2313460 0) p2313460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h56 h58 h59 h60 h64 h84 h94 h96 h116 h125
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2313460 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3746,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u1 Z814 1),Z1734,Z2537⟩,⟨⟨(R u7 Z315 7),Z3914,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1050,(R u101 (R u71 Z1997 71) 101),Z2799⟩,⟨⟨Z480,Z4008,Z480,Z480⟩,(R u57 Z1242 57),Z2225,(R u57 Z3111 57)⟩,⟨⟨Z644,(R Z4095 u56 56),Z644,Z644⟩,Z1471,Z2366,Z3437⟩⟩,⟨⟨⟨Z61,Z3791,Z61,Z61⟩,Z882,Z1820,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u7 Z340 7),(R Z3932 u56 56),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1095,Z2061,Z2843⟩,⟨⟨Z499,Z4026,Z499,Z499⟩,Z1282,(R u60 Z2242 60),Z3231⟩,⟨⟨Z683,Z4114,Z683,Z683⟩,Z1519,Z2382,Z3563⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3854,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z908,(R u37 (R Z1888 u5 5) 37),(R u37 Z2712 37)⟩,⟨⟨(R u65 Z421 65),Z3952,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u7 Z1141 7),Z2135,(R u57 Z2924 57)⟩,⟨⟨Z546,Z4044,Z546,Z546⟩,Z1349,(R u37 Z2278 37),Z3321⟩,⟨⟨(R u7 Z723 7),Z4133,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u96 Z1589 96),Z2430,Z3601⟩⟩,⟨⟨⟨Z189,Z3881,Z189,Z189⟩,(R u116 (R u84 Z1000 84) 116),(R u101 Z1932 101),Z2773⟩,⟨⟨Z455,Z3971,Z455,Z455⟩,(R u96 Z1210 96),Z2169,(R u121 Z2977 121)⟩,⟨⟨Z595,Z4063,Z595,Z595⟩,(R u60 Z1398 60),Z2339,Z3352⟩,⟨⟨(R Z782 u32 32),Z4152,(R Z782 u32 32),(R Z782 u32 32)⟩,Z1659,Z2479,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u65 Z843 65),Z1755,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u71 Z320 71),Z3920,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1056,Z2022,Z2803⟩,⟨⟨Z484,Z4012,Z484,Z484⟩,(R u57 Z1251 57),Z2230,(R u57 Z3124 57)⟩,⟨⟨Z652,Z4101,Z652,Z652⟩,(R (R Z1495 u94 94) u125 125),Z2370,Z3458⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3810,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z887 u20 20),(R Z1843 u52 52),(R u116 (R u84 Z2677 84) 116)⟩,⟨⟨(R u71 Z365 71),Z3938,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1101,(R u57 Z2074 57),Z2855⟩,⟨⟨Z515,(R Z4030 u56 56),Z515,Z515⟩,(R Z1311 u58 58),Z2253,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z691,Z4119,Z691,Z691⟩,Z1564,Z2392,Z3569⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3861,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z932,(R u101 Z1892 101),(R u101 Z2732 101)⟩,⟨⟨Z436,(R Z3956 u56 56),Z436,Z436⟩,(R u71 Z1158 71),(R Z2143 u58 58),(R u57 Z2928 57)⟩,⟨⟨Z569,Z4049,Z569,Z569⟩,(R Z1364 u59 59),Z2299,Z3325⟩,⟨⟨(R u71 Z740 71),Z4138,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1595,Z2439,Z3620⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3896,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u116 (R u84 Z1009 84) 116),(R u101 Z1936 101),Z2781⟩,⟨⟨Z459,Z3975,Z459,Z459⟩,(R u96 (R u84 Z1219 84) 96),(R Z2193 u59 59),(R u121 Z2981 121)⟩,⟨⟨Z599,Z4083,Z599,Z599⟩,(R u84 Z1422 84),Z2344,Z3384⟩,⟨⟨Z795,Z4157,Z795,Z795⟩,(R u37 (R u1 Z1678 1) 37),(R Z2486 u128 128),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3778,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u65 Z851 65),Z1765,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u71 Z328 71),Z3924,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1070 u69 69),Z2052,Z2819⟩,⟨⟨Z488,Z4017,Z488,Z488⟩,(R u121 Z1268 121),Z2234,Z3178⟩,⟨⟨Z674,Z4105,Z674,Z674⟩,Z1505,Z2374,Z3486⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,(R u65 Z69 65),(R u65 Z69 65)⟩,Z895,(R u116 Z1858 116),(R u116 Z2685 116)⟩,⟨⟨(R u71 Z370 71),Z3943,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1108,(R u121 Z2093 121),(R u116 Z2891 116)⟩,⟨⟨Z526,Z4036,Z526,Z526⟩,(R Z1335 u94 94),Z2260,(R u64 (R u60 Z3265 60) 64)⟩,⟨⟨(R Z701 u94 94),Z4123,(R Z701 u94 94),(R Z701 u94 94)⟩,(R u96 Z1580 96),Z2409,Z3575⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3866,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u84 Z944 84),(R u101 Z1899 101),(R Z2748 u125 125)⟩,⟨⟨Z444,Z3962,Z444,Z444⟩,(R u71 Z1167 71),Z2159,(R u121 Z2933 121)⟩,⟨⟨Z573,Z4054,Z573,Z573⟩,Z1388,(R u101 Z2313 101),Z3331⟩,⟨⟨(R u71 Z748 71),Z4142,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u96 Z1637 96),Z2463,Z3653⟩⟩,⟨⟨⟨Z289,Z3902,Z289,Z289⟩,(R u116 (R u84 Z1015 84) 116),(R u101 Z1940 101),Z2790⟩,⟨⟨Z469,Z3999,Z469,Z469⟩,(R u96 Z1223 96),Z2217,(R u121 Z3037 121)⟩,⟨⟨Z611,Z4087,Z611,Z611⟩,(R u96 (R u84 Z1431 84) 96),Z2349,Z3390⟩,⟨⟨Z799,(R Z4163 u56 56),Z799,Z799⟩,(R u101 (R u65 Z1704 65) 101),(R u57 Z2497 57),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3784,(R u1 Z39 1),(R u1 Z39 1)⟩,Z869,Z1813,Z2592⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3928,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1076,Z2056,Z2834⟩,⟨⟨Z492,Z4022,Z492,Z492⟩,(R u121 Z1276 121),Z2238,(R (R (R Z3207 u94 94) u125 125) u128 128)⟩,⟨⟨Z678,Z4109,Z678,Z678⟩,Z1509,Z2378,Z3501⟩⟩,⟨⟨⟨Z88,Z3833,Z88,Z88⟩,(R u84 Z904 84),(R u37 Z1879 37),(R (R u116 Z2694 116) u124 124)⟩,⟨⟨(R u1 Z398 1),Z3948,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1125,(R u121 Z2106 121),(R u116 Z2898 116)⟩,⟨⟨Z540,Z4040,Z540,Z540⟩,(R Z1339 u94 94),(R Z2273 u124 124),Z3317⟩,⟨⟨(R u7 Z713 7),Z4129,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u96 Z1584 96),Z2415,Z3589⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3876,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z952 84),(R u37 Z1910 37),Z2762⟩,⟨⟨Z451,Z3967,Z451,Z451⟩,(R u71 Z1175 71),Z2165,(R u121 Z2938 121)⟩,⟨⟨Z583,Z4058,Z583,Z583⟩,Z1392,Z2330,Z3338⟩,⟨⟨Z758,Z4147,Z758,Z758⟩,(R (R u96 (R Z1655 u94 94) 96) u128 128),Z2470,Z3666⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3906,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1025,(R u37 (R u7 Z1971 7) 37),Z2794⟩,⟨⟨Z476,Z4004,Z476,Z476⟩,(R u84 Z1227 84),Z2221,(R u121 Z3041 121)⟩,⟨⟨Z629,Z4091,Z629,Z629⟩,Z1447,Z2359,Z3428⟩,⟨(R u96 Z803 96),Z1726,(R u121 Z2523 121),Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3752,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u1 Z821 1),Z1749,Z2541⟩,⟨⟨(R u7 Z316 7),Z3915,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1051,(R u101 (R u71 Z1999 71) 101),Z2800⟩,⟨⟨Z481,Z4009,Z481,Z481⟩,(R u57 Z1244 57),(R u60 Z2226 60),(R u57 Z3112 57)⟩,⟨⟨(R Z646 u69 69),(R Z4096 u56 56),(R Z646 u69 69),(R Z646 u69 69)⟩,Z1472,Z2367,Z3439⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3792,(R u65 Z62 65),(R u65 Z62 65)⟩,Z883,Z1822,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u7 Z341 7),Z3935,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1096,Z2064,Z2847⟩,⟨⟨Z503,Z4027,Z503,Z503⟩,Z1288,(R u60 Z2243 60),(R Z3237 u59 59)⟩,⟨⟨Z685,Z4115,Z685,Z685⟩,Z1520,Z2385,Z3564⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3858,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z910,(R u101 Z1889 101),(R u37 Z2714 37)⟩,⟨⟨(R u65 Z422 65),Z3953,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u7 Z1146 7),(R Z2138 u58 58),(R u57 Z2925 57)⟩,⟨⟨Z547,Z4045,Z547,Z547⟩,Z1355,(R u37 Z2285 37),Z3322⟩,⟨⟨(R u71 Z733 71),Z4134,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1590,Z2432,Z3603⟩⟩,⟨⟨⟨Z261,Z3882,Z261,Z261⟩,(R u84 Z1002 84),(R u101 Z1933 101),(R Z2776 u56 56)⟩,⟨⟨Z456,Z3972,Z456,Z456⟩,Z1212,Z2170,(R u121 Z2978 121)⟩,⟨⟨Z596,Z4064,Z596,Z596⟩,(R u60 Z1404 60),Z2340,Z3353⟩,⟨⟨(R u96 Z787 96),Z4153,(R u96 Z787 96),(R u96 Z787 96)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2482 u128 128),Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u65 Z845 65),Z1758,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u71 Z321 71),Z3921,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1058,Z2029,Z2804⟩,⟨⟨Z485,(R Z4013 u56 56),Z485,Z485⟩,(R u57 Z1253 57),(R u60 Z2231 60),Z3158⟩,⟨⟨Z657,Z4102,Z657,Z657⟩,(R (R Z1496 u94 94) u125 125),Z2371,Z3469⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3816,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z891 84),(R Z1844 u52 52),(R u116 Z2679 116)⟩,⟨⟨(R u71 Z366 71),Z3939,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1103,(R u57 Z2076 57),Z2858⟩,⟨⟨Z522,Z4032,Z522,Z522⟩,(R Z1312 u58 58),Z2254,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z693,Z4120,Z693,Z693⟩,Z1565,Z2404,Z3570⟩⟩,⟨⟨⟨Z141,Z3862,Z141,Z141⟩,Z935,(R u101 Z1895 101),(R u101 Z2736 101)⟩,⟨⟨Z440,Z3958,Z440,Z440⟩,(R u71 Z1161 71),Z2144,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z570,Z4051,Z570,Z570⟩,(R Z1365 u59 59),(R u101 Z2304 101),Z3326⟩,⟨⟨(R u71 Z742 71),Z4139,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1597,(R u64 Z2443 64),Z3632⟩⟩,⟨⟨⟨Z285,Z3897,Z285,Z285⟩,(R u84 Z1010 84),(R u101 Z1937 101),Z2783⟩,⟨⟨Z460,(R Z3976 u56 56),Z460,Z460⟩,(R u84 Z1220 84),(R Z2194 u59 59),(R u121 Z2982 121)⟩,⟨⟨Z602,Z4084,Z602,Z602⟩,(R u96 (R u84 Z1425 84) 96),Z2346,Z3385⟩,⟨⟨(R u96 Z796 96),(R Z4158 u56 56),(R u96 Z796 96),(R u96 Z796 96)⟩,(R u101 (R u65 Z1692 65) 101),(R Z2487 u128 128),Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3780,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u65 Z856 65),Z1773,(R u116 Z2579 116)⟩,⟨⟨(R u71 Z330 71),Z3925,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1072 u69 69),Z2053,(R Z2829 u56 56)⟩,⟨⟨Z489,Z4018,Z489,Z489⟩,(R u121 Z1270 121),(R u60 Z2235 60),(R Z3183 u58 58)⟩,⟨⟨Z675,Z4106,Z675,Z675⟩,Z1506,Z2375,Z3488⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3824,(R u65 Z70 65),(R u65 Z70 65)⟩,Z899,(R u116 Z1861 116),(R u116 (R u84 Z2686 84) 116)⟩,⟨⟨Z386,Z3944,Z386,Z386⟩,Z1109,(R u121 Z2096 121),(R u116 Z2892 116)⟩,⟨⟨Z529,Z4037,Z529,Z529⟩,(R Z1336 u94 94),Z2262,(R u64 Z3267 64)⟩,⟨⟨(R Z702 u94 94),(R Z4124 u56 56),(R Z702 u94 94),(R Z702 u94 94)⟩,(R u96 Z1581 96),Z2411,Z3577⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3868,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u84 Z945 84),(R u101 Z1901 101),Z2753⟩,⟨⟨Z446,Z3963,Z446,Z446⟩,(R u71 Z1169 71),Z2161,(R u121 Z2934 121)⟩,⟨⟨Z575,Z4055,Z575,Z575⟩,Z1389,(R u101 Z2317 101),Z3333⟩,⟨⟨(R u71 Z749 71),(R Z4143 u56 56),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u96 Z1638 96),Z2465,Z3658⟩⟩,⟨⟨⟨Z290,Z3903,Z290,Z290⟩,(R u116 (R u84 Z1016 84) 116),(R u101 Z1941 101),Z2791⟩,⟨⟨Z470,Z4000,Z470,Z470⟩,Z1224,Z2218,(R u121 Z3038 121)⟩,⟨⟨(R Z620 u5 5),Z4088,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u96 Z1432 96),Z2353,Z3401⟩,⟨⟨(R u96 Z800 96),(R Z4164 u56 56),(R u96 Z800 96),(R u96 Z800 96)⟩,Z1712,(R u57 Z2499 57),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3786,(R u1 Z43 1),(R u1 Z43 1)⟩,Z871,Z1814,Z2594⟩,⟨⟨Z334,Z3929,Z334,Z334⟩,Z1082,Z2057,Z2836⟩,⟨⟨Z493,Z4023,Z493,Z493⟩,(R u121 Z1277 121),(R u60 Z2239 60),(R (R (R Z3208 u94 94) u125 125) u128 128)⟩,⟨⟨Z679,(R Z4110 u56 56),Z679,Z679⟩,Z1510,Z2379,Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3835,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u84 Z905 84),(R u37 Z1880 37),Z2700⟩,⟨⟨Z410,Z3949,Z410,Z410⟩,(R Z1126 u94 94),Z2117,Z2901⟩,⟨⟨Z541,Z4041,Z541,Z541⟩,(R Z1340 u94 94),(R Z2274 u124 124),Z3318⟩,⟨⟨(R u7 Z716 7),Z4130,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u96 Z1585 96),Z2418,Z3591⟩⟩,⟨⟨⟨Z185,Z3877,Z185,Z185⟩,Z961,(R u37 Z1911 37),Z2770⟩,⟨⟨Z452,Z3968,Z452,Z452⟩,Z1177,Z2166,(R u121 Z2943 121)⟩,⟨⟨Z588,Z4059,Z588,Z588⟩,Z1393,Z2333,Z3339⟩,⟨⟨Z759,Z4148,Z759,Z759⟩,(R (R u96 (R Z1656 u94 94) 96) u128 128),Z2472,Z3668⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3907,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1027,(R u37 (R u7 Z1973 7) 37),Z2795⟩,⟨⟨Z477,Z4005,Z477,Z477⟩,(R u96 Z1228 96),Z2222,(R Z3050 u124 124)⟩,⟨⟨Z631,Z4092,Z631,Z631⟩,Z1468,Z2361,Z3430⟩,⟨(R u96 Z804 96),Z1728,(R u121 Z2525 121),Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3753,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u1 Z823 1),Z1752,Z2548⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3916,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1053,(R u101 (R u71 Z2000 71) 101),Z2801⟩,⟨⟨Z482,Z4010,Z482,Z482⟩,(R u57 Z1245 57),Z2227,(R u57 Z3118 57)⟩,⟨⟨(R Z647 u69 69),Z4099,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1487,Z2368,Z3445⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3801,(R u65 Z63 65),(R u65 Z63 65)⟩,Z884,(R Z1839 u52 52),Z2646⟩,⟨⟨(R u71 Z362 71),Z3936,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1098,(R u57 Z2067 57),Z2850⟩,⟨⟨Z509,Z4028,Z509,Z509⟩,Z1305,Z2250,Z3256⟩,⟨⟨Z687,Z4116,Z687,Z687⟩,(R Z1524 u32 32),Z2386,Z3566⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3859,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z915,(R u101 Z1890 101),Z2722⟩,⟨⟨(R u65 Z424 65),Z3954,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1148 7),(R Z2140 u58 58),(R u57 Z2926 57)⟩,⟨⟨Z550,(R Z4046 u56 56),Z550,Z550⟩,Z1358,(R u37 Z2290 37),Z3323⟩,⟨⟨(R u71 Z736 71),Z4135,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1592,Z2434,Z3610⟩⟩,⟨⟨⟨Z264,Z3883,Z264,Z264⟩,(R u116 (R u84 Z1005 84) 116),(R u101 Z1934 101),(R Z2777 u56 56)⟩,⟨⟨Z457,Z3973,Z457,Z457⟩,(R u96 (R u84 Z1213 84) 96),Z2185,(R u121 Z2979 121)⟩,⟨⟨Z597,Z4079,Z597,Z597⟩,(R u60 Z1410 60),Z2341,Z3375⟩,⟨⟨(R u96 Z790 96),(R Z4154 u56 56),(R u96 Z790 96),(R u96 Z790 96)⟩,(R u37 (R u1 Z1672 1) 37),(R Z2484 u128 128),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3775,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u65 Z847 65),Z1761,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u71 Z322 71),Z3922,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1060,Z2048,Z2805⟩,⟨⟨Z486,Z4015,Z486,Z486⟩,(R u57 Z1254 57),Z2232,(R u64 Z3160 64)⟩,⟨⟨Z671,Z4103,Z671,Z671⟩,(R (R Z1497 u94 94) u125 125),Z2372,Z3477⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3820,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z892 84),(R u116 Z1852 116),(R u116 (R u84 Z2680 84) 116)⟩,⟨⟨(R u71 Z368 71),Z3941,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1105,(R u57 Z2080 57),(R u116 Z2886 116)⟩,⟨⟨Z523,Z4033,Z523,Z523⟩,(R Z1313 u58 58),Z2256,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z696,Z4121,Z696,Z696⟩,Z1566,Z2406,Z3572⟩⟩,⟨⟨⟨Z156,Z3863,Z156,Z156⟩,(R Z938 u20 20),(R u101 Z1896 101),(R u101 Z2738 101)⟩,⟨⟨Z441,Z3959,Z441,Z441⟩,(R u71 Z1163 71),Z2154,(R u121 Z2930 121)⟩,⟨⟨Z571,Z4052,Z571,Z571⟩,(R Z1366 u59 59),(R u101 Z2307 101),Z3327⟩,⟨⟨(R u71 Z745 71),Z4140,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1598,Z2457,Z3644⟩⟩,⟨⟨⟨Z287,Z3898,Z287,Z287⟩,(R u116 (R u84 Z1011 84) 116),(R u101 Z1938 101),Z2784⟩,⟨⟨Z462,Z3978,Z462,Z462⟩,(R u84 Z1221 84),(R Z2195 u59 59),(R Z2998 u124 124)⟩,⟨⟨Z605,Z4085,Z605,Z605⟩,(R u96 Z1426 96),Z2347,Z3386⟩,⟨⟨Z797,Z4160,Z797,Z797⟩,(R u101 (R u65 Z1698 65) 101),(R u57 Z2490 57),Z3713⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3782,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z859,Z1787,(R u116 Z2580 116)⟩,⟨⟨(R u71 Z331 71),Z3926,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1073 u69 69),Z2054,(R Z2830 u56 56)⟩,⟨⟨Z490,Z4020,Z490,Z490⟩,(R u121 Z1271 121),Z2236,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨Z676,Z4107,Z676,Z676⟩,Z1507,Z2376,Z3495⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3825,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z901 84),Z1866,(R u116 (R u84 Z2689 84) 116)⟩,⟨⟨Z387,Z3946,Z387,Z387⟩,(R Z1123 u94 94),(R u121 Z2100 121),Z2895⟩,⟨⟨Z535,Z4038,Z535,Z535⟩,(R Z1337 u94 94),Z2264,(R u64 (R u60 Z3270 60) 64)⟩,⟨⟨(R Z703 u94 94),(R Z4125 u56 56),(R Z703 u94 94),(R Z703 u94 94)⟩,(R u96 Z1582 96),Z2412,Z3578⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3874,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u84 Z948 84),(R u101 (R Z1904 u69 69) 101),Z2758⟩,⟨⟨Z447,Z3964,Z447,Z447⟩,(R u71 Z1171 71),Z2162,(R u121 Z2936 121)⟩,⟨⟨Z577,Z4056,Z577,Z577⟩,Z1390,(R Z2325 u125 125),Z3335⟩,⟨⟨(R u71 Z751 71),Z4145,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u96 (R Z1653 u94 94) 96),Z2466,Z3663⟩⟩,⟨⟨⟨Z293,Z3904,Z293,Z293⟩,(R u84 Z1017 84),Z1957,Z2792⟩,⟨⟨Z472,Z4001,Z472,Z472⟩,(R u96 (R u84 Z1225 84) 96),Z2219,(R u121 Z3039 121)⟩,⟨⟨(R Z621 u5 5),Z4089,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u84 Z1434 84),Z2356,Z3410⟩,⟨⟨(R u96 Z801 96),Z4167,(R u96 Z801 96),(R u96 Z801 96)⟩,Z1723,(R u57 Z2503 57),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3787,(R u1 Z44 1),(R u1 Z44 1)⟩,Z873,Z1817,Z2610⟩,⟨⟨(R u7 Z335 7),Z3930,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1083,Z2059,Z2837⟩,⟨⟨Z496,Z4024,Z496,Z496⟩,(R u121 Z1279 121),(R u60 Z2240 60),(R (R Z3209 u94 94) u125 125)⟩,⟨⟨Z680,Z4112,Z680,Z680⟩,Z1517,Z2380,Z3531⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3840,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 Z906 84),(R u37 Z1883 37),(R u37 Z2703 37)⟩,⟨⟨(R u65 Z415 65),Z3950,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1128 u94 94),Z2126,(R Z2909 u128 128)⟩,⟨⟨Z543,Z4042,Z543,Z543⟩,Z1341,(R Z2275 u124 124),Z3319⟩,⟨⟨(R u7 Z719 7),Z4131,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u96 Z1586 96),Z2420,Z3593⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3879,(R u84 Z186 84),(R u84 Z186 84)⟩,Z969,(R u37 Z1913 37),Z2771⟩,⟨⟨Z453,Z3969,Z453,Z453⟩,Z1182,Z2167,(R u121 Z2944 121)⟩,⟨⟨Z593,Z4060,Z593,Z593⟩,Z1394,Z2335,Z3341⟩,⟨⟨Z769,(R Z4149 u56 56),Z769,Z769⟩,(R (R u96 Z1657 96) u128 128),Z2474,Z3670⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3908,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1028,(R u37 (R u7 Z1974 7) 37),Z2796⟩,⟨⟨Z478,Z4006,Z478,Z478⟩,Z1235,Z2223,(R u60 (R (R (R Z3076 u52 52) u58 58) u59 59) 60)⟩,⟨⟨Z632,Z4093,Z632,Z632⟩,Z1469,Z2362,Z3432⟩,⟨Z806,Z1729,(R u121 Z2529 121),Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R u65 Z22 65),(R u65 Z22 65)⟩,Z833,Z1753,Z2560⟩,⟨⟨(R u71 Z319 71),Z3919,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1054,Z2011,Z2802⟩,⟨⟨Z483,Z4011,Z483,Z483⟩,(R u57 Z1248 57),(R u60 Z2229 60),(R u57 Z3123 57)⟩,⟨⟨(R Z651 u69 69),Z4100,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1490,Z2369,Z3446⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3805,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z885 u20 20),(R Z1842 u52 52),(R u116 Z2674 116)⟩,⟨⟨(R u71 Z364 71),Z3937,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1100,(R u57 Z2070 57),Z2853⟩,⟨⟨Z512,Z4029,Z512,Z512⟩,(R Z1310 u58 58),Z2251,Z3257⟩,⟨⟨Z689,Z4118,Z689,Z689⟩,Z1553,Z2388,Z3568⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3860,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z917,(R u101 Z1891 101),(R u101 Z2729 101)⟩,⟨⟨(R u65 Z427 65),Z3955,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u7 Z1149 7),(R Z2141 u58 58),(R u57 Z2927 57)⟩,⟨⟨Z554,Z4048,Z554,Z554⟩,(R Z1363 u59 59),(R u37 Z2294 37),Z3324⟩,⟨⟨(R u71 Z739 71),(R Z4136 u56 56),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1594,Z2435,Z3613⟩⟩,⟨⟨⟨Z267,Z3895,Z267,Z267⟩,(R u116 (R u84 Z1006 84) 116),(R u101 Z1935 101),Z2780⟩,⟨⟨Z458,Z3974,Z458,Z458⟩,(R u96 Z1217 96),(R Z2191 u59 59),(R u121 Z2980 121)⟩,⟨⟨Z598,Z4080,Z598,Z598⟩,(R u96 Z1421 96),Z2342,Z3382⟩,⟨⟨(R u96 Z794 96),Z4156,(R u96 Z794 96),(R u96 Z794 96)⟩,(R u37 (R u1 Z1677 1) 37),(R Z2485 u128 128),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3776,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z849 65),Z1763,(R Z2566 u58 58)⟩,⟨⟨(R u71 Z327 71),Z3923,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1062,Z2051,Z2806⟩,⟨⟨Z487,Z4016,Z487,Z487⟩,(R u121 Z1265 121),(R u60 Z2233 60),Z3166⟩,⟨⟨Z673,Z4104,Z673,Z673⟩,(R (R Z1498 u94 94) u125 125),Z2373,Z3479⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3821,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z894 84),(R u116 Z1856 116),(R u116 (R u84 Z2683 84) 116)⟩,⟨⟨(R u71 Z369 71),Z3942,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1106,Z2086,Z2888⟩,⟨⟨Z525,Z4034,Z525,Z525⟩,(R Z1314 u58 58),Z2258,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R Z699 u94 94),Z4122,(R Z699 u94 94),(R Z699 u94 94)⟩,(R Z1577 u32 32),Z2408,Z3574⟩⟩,⟨⟨⟨Z159,Z3864,Z159,Z159⟩,(R Z940 u20 20),(R u101 Z1898 101),(R u101 Z2742 101)⟩,⟨⟨Z443,Z3961,Z443,Z443⟩,(R u71 Z1165 71),Z2156,(R u121 Z2932 121)⟩,⟨⟨Z572,Z4053,Z572,Z572⟩,Z1384,(R u101 Z2311 101),Z3328⟩,⟨⟨(R u71 Z746 71),Z4141,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1605,Z2462,Z3652⟩⟩,⟨⟨⟨Z288,Z3901,Z288,Z288⟩,(R u116 (R u84 Z1012 84) 116),(R u101 Z1939 101),Z2788⟩,⟨⟨Z467,Z3979,Z467,Z467⟩,(R u96 Z1222 96),(R Z2196 u59 59),(R u121 Z3036 121)⟩,⟨⟨Z609,Z4086,Z609,Z609⟩,(R u84 Z1428 84),Z2348,Z3388⟩,⟨⟨(R u96 Z798 96),Z4161,(R u96 Z798 96),(R u96 Z798 96)⟩,(R u101 (R u65 Z1703 65) 101),(R u57 Z2493 57),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3783,(R u1 Z38 1),(R u1 Z38 1)⟩,Z864,Z1799,(R u116 Z2583 116)⟩,⟨⟨(R u71 Z332 71),Z3927,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1075 u69 69),Z2055,Z2833⟩,⟨⟨Z491,Z4021,Z491,Z491⟩,(R u121 Z1274 121),(R u60 Z2237 60),(R (R (R Z3206 u94 94) u125 125) u128 128)⟩,⟨⟨Z677,Z4108,Z677,Z677⟩,Z1508,Z2377,Z3500⟩⟩,⟨⟨⟨Z87,Z3830,Z87,Z87⟩,(R u84 Z902 84),(R u37 Z1873 37),(R u116 (R u84 Z2692 84) 116)⟩,⟨⟨(R u1 Z389 1),Z3947,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1124 u94 94),(R u121 Z2102 121),(R u116 Z2897 116)⟩,⟨⟨Z538,Z4039,Z538,Z538⟩,Z1338,Z2267,(R u64 (R u60 Z3276 60) 64)⟩,⟨⟨(R Z704 u94 94),Z4128,(R Z704 u94 94),(R Z704 u94 94)⟩,(R u96 Z1583 96),Z2414,Z3579⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3875,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z950 84),Z1905,Z2760⟩,⟨⟨Z450,Z3966,Z450,Z450⟩,(R u71 Z1172 71),Z2164,(R u121 Z2937 121)⟩,⟨⟨Z579,Z4057,Z579,Z579⟩,Z1391,Z2329,Z3337⟩,⟨⟨Z754,Z4146,Z754,Z754⟩,(R (R u96 (R Z1654 u94 94) 96) u128 128),Z2468,Z3665⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3905,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1023,(R u37 (R u7 Z1962 7) 37),Z2793⟩,⟨⟨Z473,Z4003,Z473,Z473⟩,(R u96 (R u84 Z1226 84) 96),Z2220,(R u121 Z3040 121)⟩,⟨⟨Z628,Z4090,Z628,Z628⟩,(R u96 (R u84 Z1437 84) 96),Z2358,Z3412⟩,⟨Z802,Z1724,(R u121 Z2519 121),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3789,(R u1 Z45 1),(R u1 Z45 1)⟩,Z881,Z1818,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u7 Z339 7),(R Z3931 u56 56),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1094,Z2060,Z2841⟩,⟨⟨Z497,Z4025,Z497,Z497⟩,(R u121 Z1280 121),Z2241,Z3211⟩,⟨⟨Z682,Z4113,Z682,Z682⟩,Z1518,Z2381,Z3534⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3841,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z907,(R u37 Z1885 37),(R u37 Z2708 37)⟩,⟨⟨(R u65 Z418 65),Z3951,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1129,Z2132,(R u57 Z2923 57)⟩,⟨⟨Z545,Z4043,Z545,Z545⟩,Z1346,Z2276,Z3320⟩,⟨⟨(R u7 Z722 7),Z4132,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u96 Z1588 96),Z2427,Z3596⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3880,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 Z998 84),Z1931,Z2772⟩,⟨⟨Z454,Z3970,Z454,Z454⟩,(R u84 Z1209 84),Z2168,(R (R u121 Z2945 121) u125 125)⟩,⟨⟨Z594,(R Z4061 u56 56),Z594,Z594⟩,Z1397,Z2336,Z3351⟩,⟨⟨Z771,Z4151,Z771,Z771⟩,(R (R u96 (R Z1658 u94 94) 96) u128 128),Z2476,Z3674⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3913,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1032,(R u101 (R u71 Z1988 71) 101),Z2797⟩,⟨⟨Z479,Z4007,Z479,Z479⟩,(R u57 Z1239 57),Z2224,(R u57 Z3110 57)⟩,⟨⟨Z635,Z4094,Z635,Z635⟩,Z1470,Z2365,Z3433⟩,⟨Z811,Z1732,(R u121 Z2532 121),Z3745⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2313460 ok2313460)
