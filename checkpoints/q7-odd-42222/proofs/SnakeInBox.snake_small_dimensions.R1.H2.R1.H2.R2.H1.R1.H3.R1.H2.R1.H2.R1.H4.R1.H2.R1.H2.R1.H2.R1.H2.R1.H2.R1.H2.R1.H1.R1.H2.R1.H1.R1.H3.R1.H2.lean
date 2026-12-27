import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 10469900316) (lf 286725) (lf 286725)) (lf 1044931881915941000) (lf 745551) (lf 13503521126143666798638)) (node (node (lf 1302663) (lf 138550679928886) (lf 1302663) (lf 1302663)) (lf 106114751766673) (lf 1531274456747122756) (lf 70926889394241)) (node (node (lf 32437539397651) (lf 123159530176596) (lf 32437539397651) (lf 32437539397651)) (lf 68723839311931) (lf 123709890863261) (lf 3211591)) (node (lf 15235080355) (lf 8657575997) (lf 1071984270166999238) (lf 3424627))) (node (node (node (lf 11074084997) (lf 125355600674856) (lf 11074084997) (lf 11074084997)) (lf 59926672416781) (lf 14832738501) (lf 974947)) (node (node (lf 14027071633) (lf 12885549120) (lf 14027071633) (lf 14027071633)) (lf 12282388627) (lf 1777753) (lf 3547567)) (node (node (lf 14832345243) (lf 15301738596) (lf 14832345243) (lf 14832345243)) (lf 68723570745373) (lf 1843297) (lf 3375445)) (node (lf 99517413531813) (lf 1630403) (lf 62129454227529) (lf 3506557))) (node (node (node (lf 1122313) (lf 125355869110316) (lf 1122313) (lf 1122313)) (lf 8707709974640019669132) (lf 53331750363153) (lf 7986798679)) (node (node (lf 1286277) (lf 15033172035) (lf 1286277) (lf 1286277)) (lf 855784546461073558) (lf 14564368585) (lf 3522845)) (node (lf 35736342749213) (lf 103915996946589) (lf 6778806307) (lf 3318163)) (node (lf 56628540203047) (lf 125907571875973) (lf 128108407095464) (lf 1597575))) (node (node (node (lf 9887797112474236461060) (lf 12080513076) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 16040452263) (lf 6107586579) (lf 14020102025498287898684)) (node (node (lf 14429708439) (lf 138551887888456) (lf 14429708439) (lf 14429708439)) (lf 1531963) (lf 51133398294557) (lf 3473717)) (node (lf 106113677893777) (lf 106115691372703) (lf 1062977070778040516) (lf 3506535)) (node (lf 8486322024707295297670) (lf 40136939708425) (lf 68727060930637) (lf 2080903)))) (node (node (node (node (lf 1335429) (lf 98967321215016) (lf 1335429) (lf 1335429)) (lf 58827831877675) (lf 1695949) (lf 131407076245678)) (node (node (lf 927837191354318982) (lf 109963645616186) (lf 927837191354318982) (lf 927837191354318982)) (lf 864788446912512144) (lf 1761367) (lf 70926084087873)) (node (node (lf 102814874558611) (lf 17047388244) (lf 102814874558611) (lf 102814874558611)) (lf 33539064438813) (lf 139103053717661) (lf 3408201)) (node (lf 55528357404707) (lf 106115691421857) (lf 1071983720075411622) (lf 3424633))) (node (node (node (lf 13221601413) (lf 17047027752) (lf 13221601413) (lf 13221601413)) (lf 90673421238059478307651620) (lf 14832738445) (lf 1007699)) (node (node (lf 1237139) (lf 123158187999296) (lf 1237139) (lf 1237139)) (lf 1482805) (lf 6510288983) (lf 3326217)) (node (node (lf 1302559) (lf 17047535718) (lf 1302559) (lf 1302559)) (lf 139101174472891) (lf 106390194929471084095537184) (lf 3490133)) (node (lf 125906229469349) (lf 55530505183301) (lf 57731139051561) (lf 10470088732))) (node (node (node (lf 9731907717) (lf 100067638165556) (lf 9731907717) (lf 9731907717)) (lf 4228243495) (lf 101553901350691461298487312) (lf 860249)) (node (node (lf 1745029) (lf 917571) (lf 1745029) (lf 1745029)) (lf 104465886920854) (lf 6241869907) (lf 3211559)) (node (lf 53330676293661) (lf 9298023808194401632412) (lf 15504007331) (lf 3473761)) (node (lf 96218610196643) (lf 8412670172895966150788) (lf 8255299691) (lf 14227767303))) (node (node (node (lf 112711552966797) (lf 105565330604086) (lf 112711552966797) (lf 112711552966797)) (lf 35737416622125) (lf 14295916691) (lf 139104060407996)) (node (node (lf 118209782210711) (lf 14362001487) (lf 118209782210711) (lf 118209782210711)) (lf 94905178124558541550665754) (lf 68725987057741) (lf 3408183)) (node (lf 15101075617) (lf 105015911309487) (lf 1062977070777794724) (lf 3211631)) (node (lf 92919941079177) (lf 99135754527523827993837576) (lf 68726792233005) (lf 100066027552796)))) (node (node (node (node (lf 1335443) (lf 11274838056) (lf 1335443) (lf 1335443)) (lf 102266259734699) (lf 1794243) (lf 62129856913457)) (node (node (lf 5435957257) (lf 123157785346106) (lf 5435957257) (lf 5435957257)) (lf 3959873587) (lf 103367511432038939215052822) (lf 3252619)) (node (node (lf 981871590655615122) (lf 14362214486) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738221977629) (lf 9298167940976811344028) (lf 3195211)) (node (lf 88255274378863047984037892) (lf 106115624304800) (lf 57731273498697) (lf 3539321))) (node (node (node (lf 73735) (lf 105564659515436) (lf 73735) (lf 73735)) (lf 103915728511147) (lf 778319) (lf 679987)) (node (node (lf 12013723795) (lf 138551351017536) (lf 12013723795) (lf 12013723795)) (lf 103366241173668) (lf 5973385289) (lf 3244303)) (node (lf 6375858207) (lf 103916399599773) (lf 123709823844560) (lf 3490135)) (node (lf 125905692565637) (lf 55531042086981) (lf 7047028777) (lf 11543830572))) (node (node (node (lf 110512261111941) (lf 13087703092) (lf 110512261111941) (lf 110512261111941)) (lf 11879702699) (lf 941365585509941392) (lf 8389615675)) (node (node (lf 14295670941) (lf 2080835) (lf 14295670941) (lf 14295670941)) (lf 450613) (lf 104576584825608357357961242) (lf 3522857)) (node (lf 106113677910173) (lf 35738356211743) (lf 13134568226422340206660) (lf 3391845)) (node (lf 127005338443943) (lf 98531217785703672605851654) (lf 62129722712165) (lf 15033171975))) (node (node (node (lf 385041) (lf 12214460470) (lf 385041) (lf 385041)) (lf 35737416605713) (lf 8043744303020015894674) (lf 2089150)) (node (node (lf 1777815) (lf 15435874383) (lf 1777815) (lf 1777815)) (lf 855787295844221082) (lf 68725718556701) (lf 3408193)) (node (lf 2886000675) (lf 140200551866527) (lf 108203214755541699262988326) (lf 3342703)) (node (lf 97318121808009) (lf 128107668971721) (lf 139104127393965) (lf 13087506460)))) (node (node (node (node (lf 1089541) (lf 13892911144) (lf 1089541) (lf 1089541)) (lf 59926403964965) (lf 6241755205) (lf 111225344864161882050265136)) (node (node (lf 10805715081) (lf 17047175226) (lf 10805715081) (lf 10805715081)) (lf 12148170915) (lf 118761685926038) (lf 3416479)) (node (node (lf 10478020867438799962124) (lf 15033303136) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 68723839311901) (lf 53332690034719) (lf 3211601)) (node (lf 125905424130211) (lf 581699) (lf 62129454243881) (lf 3391869))) (node (node (node (lf 1122439) (lf 13892943916) (lf 1122439) (lf 1122439)) (lf 6936768500368374268044) (lf 1958095) (lf 15168323762)) (node (node (lf 1745043) (lf 14227767363) (lf 1745043) (lf 1745043)) (lf 93696104730988573316399126) (lf 123709622509769) (lf 3490065)) (node (lf 10671579287) (lf 139101174472885) (lf 1013430876934635680) (lf 3211615)) (node (lf 8412526040113556504708) (lf 117111747322053) (lf 128108474212521) (lf 12214919222))) (node (node (node (lf 13490266249) (lf 116560312827956) (lf 13490266249) (lf 13490266249)) (lf 11745452199) (lf 6107603027) (lf 14020102025499227553884)) (node (node (lf 10256777031044682629126) (lf 117661166649416) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 4362510377) (lf 53332555817045) (lf 3326257)) (node (lf 123708011454623) (lf 106115691405487) (lf 130307766132963) (lf 3539301)) (node (lf 127005875364007) (lf 8486430125394151096454) (lf 59930565189677) (lf 1106032))) (node (node (node (lf 9961593105864873607174) (lf 123157516910646) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 106114751783085) (lf 12544200349672429731908) (lf 8658067553)) (node (node (lf 1777801) (lf 16913129596) (lf 1777801) (lf 1777801)) (lf 1548349) (lf 139103053766869) (lf 3522881)) (node (lf 12013838499) (lf 9371810785588751483038) (lf 131407277777063) (lf 3457393)) (node (lf 1044931881915957412) (lf 8560262138234951729288) (lf 1957999) (lf 116558702215196))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 138548935098396) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1400875) (lf 876623) (lf 13503516619794991923246)) (node (node (lf 1433735) (lf 17047142454) (lf 1433735) (lf 1433735)) (lf 106114751733905) (lf 14832804051) (lf 8657969249)) (node (node (lf 50031738724379) (lf 125358553464916) (lf 50031738724379) (lf 50031738724379)) (lf 33539064504365) (lf 139103322218653) (lf 3227975)) (node (lf 8338730055520019054755) (lf 8657575985) (lf 1071984270166999206) (lf 3252619))) (node (node (node (lf 13221568645) (lf 126455112319016) (lf 13221568645) (lf 13221568645)) (lf 59927477723173) (lf 15906480325) (lf 974931)) (node (node (lf 14027202705) (lf 13893107776) (lf 14027202705) (lf 14027202705)) (lf 12550824099) (lf 53332287348821) (lf 3178761)) (node (node (lf 14832345229) (lf 138553766936676) (lf 14832345229) (lf 14832345229)) (lf 106115557187765) (lf 53332689952801) (lf 3391829)) (node (lf 95119098552453) (lf 1728707) (lf 62129454227497) (lf 3539325))) (node (node (node (lf 40134925950981) (lf 11543642156) (lf 40134925950981) (lf 40134925950981)) (lf 8707709976289488437388) (lf 62128917192721) (lf 7986798647)) (node (node (lf 1482909) (lf 15033983072) (lf 1482909) (lf 1482909)) (lf 104465887019174) (lf 15101272265) (lf 3277089)) (node (lf 53328528793629) (lf 139100905971885) (lf 7181492323) (lf 3342687)) (node (lf 88858040197222780681601030) (lf 125908377247941) (lf 7449976939) (lf 13422878792))) (node (node (node (lf 95117487743109) (lf 138550545711156) (lf 95117487743109) (lf 95117487743109)) (lf 16040583343) (lf 102157552558725185994768402) (lf 16980476124)) (node (node (lf 14429905047) (lf 17047289928) (lf 14429905047) (lf 14429905047)) (lf 34638576050203) (lf 68725718605853) (lf 3506485)) (node (lf 123708011454621) (lf 140200686117047) (lf 1062977070778040484) (lf 3359083)) (node (lf 1384489) (lf 48933703852101) (lf 68727060930605) (lf 92369446043676)))) (node (node (node (node (lf 1597573) (lf 100066832859176) (lf 1597573) (lf 1597573)) (lf 102816082665643) (lf 1679555) (lf 139654017433774)) (node (node (lf 1187857) (lf 12482895930) (lf 1187857) (lf 1187857)) (lf 1466419) (lf 103367511432038939215151174) (lf 3162371)) (node (node (lf 120409073885339) (lf 123159664394326) (lf 120409073885339) (lf 120409073885339)) (lf 68723570860077) (lf 139103053652125) (lf 3424585)) (node (lf 55528357437477) (lf 106115557105825) (lf 1908841) (lf 3449251))) (node (node (node (lf 1351813) (lf 98967589650476) (lf 1351813) (lf 1351813)) (lf 90673421238059478307651596) (lf 15906480269) (lf 1007667)) (node (node (lf 1269907) (lf 125357211287616) (lf 1269907) (lf 1269907)) (lf 1387141674136125476) (lf 5973401673) (lf 3326221)) (node (node (lf 2214846487) (lf 16912449648) (lf 2214846487) (lf 2214846487)) (lf 103916399665325) (lf 106390194929471083827036192) (lf 3539285)) (node (lf 125905424130181) (lf 55531042054213) (lf 7584161865) (lf 11274616839))) (node (node (node (lf 92918464454789) (lf 102266661453876) (lf 92918464454789) (lf 92918464454789)) (lf 7449468967) (lf 123709085556881) (lf 1693423836555182168)) (node (node (lf 1745077) (lf 1597552) (lf 1745077) (lf 1745077)) (lf 855784546461073558) (lf 8255152219) (lf 3227943)) (node (lf 53330676293649) (lf 9298010295745849426076) (lf 1876069) (lf 3490145)) (node (lf 100616656707747) (lf 1630279) (lf 7449960491) (lf 14228185172))) (node (node (node (lf 918820095555379332) (lf 12214362166) (lf 918820095555379332) (lf 918820095555379332)) (lf 62125695688749) (lf 14698602707) (lf 139104060407996)) (node (node (lf 7896026205551422750854) (lf 15033172047) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 94905178124558541550600218) (lf 68725987057693) (lf 3359035)) (node (lf 123708011454609) (lf 105015911309471) (lf 1892455) (lf 3244399)) (node (lf 128104447402149) (lf 99135754527527676485877768) (lf 139104127590605) (lf 102265050841116)))) (node (node (node (node (lf 1597587) (lf 13087604776) (lf 1597587) (lf 1597587)) (lf 102266259726498) (lf 119860593524930) (lf 70926084202577)) (node (node (lf 5436088337) (lf 125356808634426) (lf 5436088337) (lf 5436088337)) (lf 3959840787) (lf 119311441748167) (lf 3293443)) (node (node (lf 1286173) (lf 138552827412566) (lf 1286173) (lf 1286173)) (lf 68723839311925) (lf 9298154428528259072156) (lf 3244363)) (node (lf 88255274414891845003001860) (lf 106115624206496) (lf 57731273498665) (lf 3187075))) (node (node (node (lf 188423) (lf 13087637548) (lf 188423) (lf 188423)) (lf 130303739125925) (lf 909391) (lf 13651140118577370775602)) (node (node (lf 12013756563) (lf 17047224384) (lf 12013756563) (lf 12013756563)) (lf 1499191) (lf 6510288969) (lf 3260687)) (node (lf 10805829787) (lf 139100906021037) (lf 123709823844512) (lf 3539287)) (node (lf 125906229436549) (lf 55531042021381) (lf 128108608659657) (lf 12080021511))) (node (node (node (lf 11342585993) (lf 109963242962996) (lf 11342585993) (lf 11342585993)) (lf 11879702695) (lf 1008921229322190992) (lf 8255266875)) (node (node (lf 14295670917) (lf 2080963) (lf 14295670917) (lf 14295670917)) (lf 4362526761) (lf 14832853203) (lf 3457325)) (node (lf 123705863954589) (lf 34638576148527) (lf 13134568226422340206628) (lf 3424613)) (node (lf 127005875314855) (lf 98531217821735768159698950) (lf 68727060930667) (lf 15033491552))) (node (node (node (lf 647185) (lf 13893025846) (lf 647185) (lf 647185)) (lf 62126769446957) (lf 1744981) (lf 17114710206)) (node (node (lf 10805764233) (lf 917583) (lf 10805764233) (lf 10805764233)) (lf 855787295844155546) (lf 68725718491165) (lf 3440961)) (node (lf 3422871587) (lf 140200551833775) (lf 108203214782563847118569510) (lf 3375473)) (node (lf 128104984289445) (lf 8560262142083443769540) (lf 138554371768524) (lf 109961632350236)))) (node (node (node (node (lf 872488965) (lf 116559507521576) (lf 872488965) (lf 872488965)) (lf 33538393350181) (lf 14027432133) (lf 111225898279995991730552880)) (node (node (lf 11879456905) (lf 12885450816) (lf 11879456905) (lf 11879456905)) (lf 12148170899) (lf 972895731106496662) (lf 3449251)) (node (node (lf 10478164998020239958042) (lf 138553498501216) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 33538661785629) (lf 53332690001951) (lf 3244369)) (node (lf 99517413499043) (lf 680003) (lf 7047274569) (lf 3416479))) (node (node (node (lf 1237127) (lf 116559775957036) (lf 1237127) (lf 1237127)) (lf 8707709976289488486564) (lf 1712209) (lf 974951)) (node (node (lf 12147990675) (lf 14228676692) (lf 12147990675) (lf 12147990675)) (lf 105015642841255) (lf 15101272279) (lf 3227927)) (node (lf 12819095707) (lf 106115557073053) (lf 1859683) (lf 3244383)) (node (lf 8412526040113757855876) (lf 125907840344261) (lf 128108541542600) (lf 12483354682))) (node (node (node (lf 24740957921293) (lf 117659824472116) (lf 24740957921293) (lf 24740957921293)) (lf 12819226795) (lf 5704933395) (lf 14020102025499227553852)) (node (node (lf 12282159251) (lf 123158724870216) (lf 12282159251) (lf 12282159251)) (lf 532533) (lf 68725987057755) (lf 3375413)) (node (lf 10805813393) (lf 106115691405471) (lf 130307497681093) (lf 3359079)) (node (lf 6715398561535624495238) (lf 8486466157489704943750) (lf 68726792478765) (lf 16912449543))) (node (node (node (lf 1187975) (lf 125356540198966) (lf 1187975) (lf 1187975)) (lf 106114751783081) (lf 1531274456747122770) (lf 8658067521)) (node (node (lf 118757994446984) (lf 2080847) (lf 118757994446984) (lf 118757994446984)) (lf 35738222026805) (lf 139103053766813) (lf 3547567)) (node (lf 15235063971) (lf 9371810785588483047582) (lf 128108608413863) (lf 3482023)) (node (lf 8560081976655523119240) (lf 8560262142083443769480) (lf 62129856929895) (lf 117658213859356))))) (node (node (node (node (node (lf 1106053) (lf 17046929436) (lf 1106053) (lf 1106053)) (lf 32438747504683) (lf 876635) (lf 140203773452463)) (node (node (lf 1433759) (lf 105565599039546) (lf 1433759) (lf 1433759)) (lf 797232803100295312) (lf 14832804037) (lf 8657969217)) (node (node (lf 50031738707987) (lf 14227996756) (lf 50031738707987) (lf 50031738707987)) (lf 33539064504349) (lf 139103053717709) (lf 3342663)) (node (lf 1351717) (lf 96718788228421268288176160) (lf 1044962122311188646) (lf 3375481))) (node (node (node (lf 1155205) (lf 11275206696) (lf 1155205) (lf 1155205)) (lf 59926403915789) (lf 13758931085) (lf 974899)) (node (node (lf 7674638256168252833928) (lf 116561118134336) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12550824083) (lf 48934106603593) (lf 3211529)) (node (node (lf 14832607389) (lf 17047519332) (lf 14832607389) (lf 14832607389)) (lf 106115557187757) (lf 53332555800657) (lf 3424597)) (node (lf 125905692598437) (lf 1859779) (lf 7047258185) (lf 3383707))) (node (node (node (lf 9740061023700435124228) (lf 138550008840236) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 7449485359) (lf 101553310987325458780586000) (lf 974953)) (node (node (lf 1745053) (lf 15301640259) (lf 1745053) (lf 1745053)) (lf 104465887019158) (lf 1008925627905638600) (lf 3178789)) (node (lf 35736342732817) (lf 139100905971869) (lf 15504023779) (lf 3408225)) (node (lf 88859811084653856798556166) (lf 125908377182341) (lf 7315742763) (lf 1105999))) (node (node (node (lf 95118293082253) (lf 17047126068) (lf 95118293082253) (lf 95118293082253)) (lf 8781505959783715651750) (lf 14430150867) (lf 16980476092)) (node (node (lf 100615985488019) (lf 14227767375) (lf 100615985488019) (lf 100615985488019)) (lf 94902964506261946789871642) (lf 68725987057749) (lf 3522869)) (node (lf 12953329809) (lf 140200686117039) (lf 1044961022799544484) (lf 3441003)) (node (lf 89464347790445215167578120) (lf 57729796874309) (lf 68726792429613) (lf 94568469331996)))) (node (node (node (node (lf 1204359) (lf 102265856147496) (lf 1204359) (lf 1204359)) (lf 102815948431523) (lf 1794253) (lf 62129856946257)) (node (node (lf 5435957261) (lf 116560715481146) (lf 5435957261) (lf 5435957261)) (lf 3691421747) (lf 103367511432038939215151126) (lf 3195139)) (node (node (lf 120409073868947) (lf 125358687682646) (lf 120409073868947) (lf 120409073868947)) (lf 68723570860061) (lf 9298167940976811344076) (lf 3457353)) (node (lf 55528894341157) (lf 869299194305052832) (lf 62129454243941) (lf 3473785))) (node (node (node (lf 1613957) (lf 100067101294636) (lf 1613957) (lf 1613957)) (lf 90673421238059478307602444) (lf 663631) (lf 811091)) (node (node (lf 1466515) (lf 126456722931776) (lf 1466515) (lf 1466515)) (lf 12685058227) (lf 53332287332425) (lf 3162383)) (node (node (lf 6375596059) (lf 2080880) (lf 6375596059) (lf 6375596059)) (lf 103916399665309) (lf 106390194929469984315408416) (lf 3359063)) (node (lf 99517413499013) (lf 46734143692805) (lf 7584161833) (lf 11275395112))) (node (node (node (lf 11342520453) (lf 105565196386356) (lf 11342520453) (lf 11342520453)) (lf 7449600047) (lf 123709085524113) (lf 8389615723)) (node (node (lf 12147990661) (lf 16912449603) (lf 12147990661) (lf 12147990661)) (lf 4362526773) (lf 6241869851) (lf 3309863)) (node (lf 10625756967207516225552) (lf 1564735) (lf 57731139018789) (lf 3514795)) (node (lf 127004935774371) (lf 56630687899719) (lf 109412288176133265261609002) (lf 14362001415))) (node (node (node (lf 918828892453707908) (lf 13087719478) (lf 918828892453707908) (lf 918828892453707908)) (lf 62126769446959) (lf 14430134419) (lf 2089198)) (node (node (lf 1319063) (lf 15301640271) (lf 1319063) (lf 1319063)) (lf 94905178115550791936065562) (lf 68725718556749) (lf 3440955)) (node (lf 1335331) (lf 140200551866551) (lf 108203214782563847118798918) (lf 3285391)) (node (lf 97318121824393) (lf 99135754527527676485861384) (lf 139104127590573) (lf 105563585773596)))) (node (node (node (node (lf 1597603) (lf 109962437656616) (lf 1597603) (lf 1597603)) (lf 1417261) (lf 5436448837) (lf 111225898279995991999184976)) (node (node (lf 82209907429036952849055752) (lf 12483166266) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12282405043) (lf 118211661586583) (lf 3326211)) (node (node (lf 18143888236557) (lf 17047404630) (lf 18143888236557) (lf 18143888236557)) (lf 35738221912093) (lf 9298167940976408625308) (lf 3342667)) (node (lf 95119098552483) (lf 106115489988768) (lf 7584161895) (lf 3219847))) (node (node (node (lf 319495) (lf 109962706092076) (lf 319495) (lf 319495)) (lf 130304812884139) (lf 1712335) (lf 1859763)) (node (node (lf 1286291) (lf 13423370312) (lf 1286291) (lf 1286291)) (lf 4228309015) (lf 123709622509781) (lf 3293455)) (node (lf 10805829783) (lf 106115557138605) (lf 123709823778976) (lf 3359067)) (node (lf 6641602578041397330052) (lf 97926090784102505085681668) (lf 128108608659625) (lf 12080701492))) (node (node (node (lf 13490069641) (lf 12080242740) (lf 13490069641) (lf 13490069641)) (lf 12819243183) (lf 1728595) (lf 8255135803)) (node (node (lf 954862087519223940) (lf 13422420040) (lf 954862087519223940) (lf 954862087519223940)) (lf 532535) (lf 120960977617050) (lf 3522861)) (node (lf 12953329823) (lf 34638576148511) (lf 13134550210374361710628) (lf 3457381)) (node (lf 100617059360931) (lf 127008023060679) (lf 62129722712109) (lf 15301640199))) (node (node (node (lf 647199) (lf 116560447045686) (lf 647199) (lf 647199)) (lf 91880723694654925561987088) (lf 48933972369477) (lf 17114710206)) (node (node (lf 14563942551) (lf 1695856) (lf 14563942551) (lf 14563942551)) (lf 846779546229620890) (lf 139103322218715) (lf 3473729)) (node (lf 11208532131) (lf 140200551833759) (lf 128108608643271) (lf 3408241)) (node (lf 128104447385737) (lf 7969930299079227113608) (lf 130307430383788) (lf 10469629980)))) (node (node (node (node (lf 4630814725) (lf 117659019165736) (lf 4630814725) (lf 4630814725)) (lf 26941055082509) (lf 14832771277) (lf 111225898279994892218925104)) (node (node (lf 14026940553) (lf 13087801408) (lf 14026940553) (lf 14026940553)) (lf 12550856883) (lf 118761685827734) (lf 3482023)) (node (node (lf 10478164998020038606860) (lf 17047486560) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 68723570810925) (lf 12913153249393756454942) (lf 3342673)) (node (lf 125905692565667) (lf 811075) (lf 7047274537) (lf 3441021))) (node (node (node (lf 1368199) (lf 117659287601196) (lf 1368199) (lf 1368199)) (lf 8707655931444491223180) (lf 62128917192781) (lf 974935)) (node (node (lf 14295474323) (lf 14362001475) (lf 14295474323) (lf 14295474323)) (lf 100617327796375) (lf 14564384969) (lf 3277079)) (node (lf 12819095703) (lf 139101174472877) (lf 6913040483) (lf 3277151)) (node (lf 1368103) (lf 125908377215173) (lf 128108541542568) (lf 12885426183))) (node (node (node (lf 24740957888517) (lf 123157382692916) (lf 24740957888517) (lf 24740957888517)) (lf 16040452267) (lf 6107619411) (lf 14020102025499227422780)) (node (node (lf 14429642899) (lf 125357748158536) (lf 14429642899) (lf 14429642899)) (lf 434217) (lf 53332555816989) (lf 3391797)) (node (lf 12953329821) (lf 140200686117051) (lf 130307497681061) (lf 3408231)) (node (lf 8486285992611741450374) (lf 1646665) (lf 68727060930661) (lf 16912539772))) (node (node (node (lf 1302673) (lf 126456051843126) (lf 1302673) (lf 1302673)) (lf 106114751766697) (lf 1531272257522516036) (lf 70926889525345)) (node (node (lf 17044376608787) (lf 2080975) (lf 17044376608787) (lf 17044376608787)) (lf 35738222026797) (lf 139103322218709) (lf 3178821)) (node (lf 11476983971) (lf 1581121) (lf 127008828350631) (lf 3506545)) (node (lf 1044928033423917192) (lf 8560262142083443753096) (lf 62129856929839) (lf 123155772080156))))) (node (node (node (node (node (lf 1204357) (lf 94569274638376) (lf 1204357) (lf 1204357)) (lf 32438613270563) (lf 12175328519692063703106) (lf 139654017630414)) (node (node (lf 1695903) (lf 13087752250) (lf 1695903) (lf 1695903)) (lf 864788446912544912) (lf 990910679573217476) (lf 8657838145)) (node (node (lf 102815008792731) (lf 138552693194836) (lf 102815008792731) (lf 102815008792731)) (lf 68723570860085) (lf 121510330736797) (lf 3375433)) (node (lf 55528088969251) (lf 106115691421873) (lf 1071984270166769830) (lf 3408249))) (node (node (node (lf 11074117765) (lf 138549740404776) (lf 11074117765) (lf 11074117765)) (lf 90671650296583557193433100) (lf 15906611405) (lf 1007715)) (node (node (lf 3422740499) (lf 117660629778496) (lf 3422740499) (lf 3422740499)) (lf 6863008549520194945170) (lf 5973401685) (lf 3293449)) (node (node (lf 8117414157133615939724) (lf 15435956326) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115557187741) (lf 106390194929471084095537232) (lf 3473749)) (node (lf 99517145063557) (lf 1613893) (lf 7047258153) (lf 10469212167))) (node (node (node (lf 9740205138888510980100) (lf 17047060524) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 7449468971) (lf 101553901283135817486237712) (lf 1056857)) (node (node (lf 1482885) (lf 15302418532) (lf 1482885) (lf 1482885)) (lf 100617260679318) (lf 6376104027) (lf 3326245)) (node (lf 53328528777233) (lf 7084401006900703232156) (lf 15369789603) (lf 3440993)) (node (lf 88859811120682653817520134) (lf 7822338331541218279556) (lf 7449960547) (lf 1695879))) (node (node (node (lf 112711552868493) (lf 102266795671606) (lf 112711552868493) (lf 112711552868493)) (lf 1450033) (lf 14698586323) (lf 16980345020)) (node (node (lf 118209782145171) (lf 14228774996) (lf 118209782145171) (lf 118209782145171)) (lf 94905178124558541550665770) (lf 53332555767837) (lf 3359031)) (node (lf 15100813457) (lf 140200686117023) (lf 1062975421309026468) (lf 3162479)) (node (lf 97318121824421) (lf 99135754527527676485877828) (lf 59930162339885) (lf 98966515908636)))) (node (node (node (node (lf 1335431) (lf 105564391079976) (lf 1335431) (lf 1335431)) (lf 95669055742114) (lf 1794255) (lf 62129856913489)) (node (node (lf 3288473609) (lf 117660227125306) (lf 3288473609) (lf 3288473609)) (lf 3959857203) (lf 103367511405016791359471638) (lf 3227907)) (node (node (lf 837756402579759250) (lf 126458199326806) (lf 837756402579759250) (lf 837756402579759250)) (lf 35738221977645) (lf 8265136760400524181660) (lf 3490121)) (node (lf 55528357404677) (lf 106115624304816) (lf 7047274597) (lf 3506553))) (node (node (node (lf 13221798021) (lf 102266124582956) (lf 13221798021) (lf 13221798021)) (lf 97318390292645) (lf 647239) (lf 811059)) (node (node (lf 1728659) (lf 12885819456) (lf 1728659) (lf 1728659)) (lf 12685058213) (lf 6510288981) (lf 3211535)) (node (node (lf 6375596055) (lf 17047715964) (lf 6375596055) (lf 6375596055)) (lf 139100906021045) (lf 123709890961617) (lf 3473751)) (node (lf 125906229502117) (lf 55530236715013) (lf 62129453998121) (lf 11543085063))) (node (node (node (lf 13490004101) (lf 12080144436) (lf 13490004101) (lf 13490004101)) (lf 91277957943850287122169894) (lf 1008921229322191048) (lf 8389615707)) (node (node (lf 14295474309) (lf 16913031292) (lf 14295474309) (lf 14295474309)) (lf 3691421737) (lf 6107586587) (lf 3326247)) (node (lf 10805829789) (lf 35738356244511) (lf 59930162274341) (lf 3375461)) (node (lf 100617059377319) (lf 98530627489893313900199942) (lf 1941613) (lf 14362402902))) (node (node (node (lf 253969) (lf 109963377180726) (lf 253969) (lf 253969)) (lf 62125695672361) (lf 14698569875) (lf 17114710206)) (node (node (lf 1237129) (lf 15302516836) (lf 1237129) (lf 1237129)) (lf 855787295844221098) (lf 51132995575837) (lf 3350935)) (node (lf 2885984291) (lf 140200551866543) (lf 108203214782563847118798886) (lf 3309935)) (node (lf 128104984289447) (lf 128107132035269) (lf 130307497500845) (lf 10469531676)))) (node (node (node (node (lf 873787397950718084) (lf 11274936360) (lf 873787397950718084) (lf 873787397950718084)) (lf 26941055131685) (lf 6241787981) (lf 111225898279995991999184944)) (node (node (lf 10805715085) (lf 138550948364346) (lf 10805715085) (lf 10805715085)) (lf 12550840499) (lf 118761685926086) (lf 3350935)) (node (node (lf 51129505521691) (lf 125359358771296) (lf 51129505521691) (lf 51129505521691)) (lf 68723839311917) (lf 53332690034775) (lf 3178833)) (node (lf 99517145063587) (lf 565315) (lf 62129454243913) (lf 3375485))) (node (node (node (lf 581639) (lf 11543371820) (lf 581639) (lf 581639)) (lf 130304812916909) (lf 1695943) (lf 1728691)) (node (node (lf 1482899) (lf 1597519) (lf 1482899) (lf 1482899)) (lf 3691307031) (lf 14564384981) (lf 3326223)) (node (lf 12819112095) (lf 106115557138589) (lf 123709555343520) (lf 3490139)) (node (lf 8412526040113757855906) (lf 97926681115943859833552900) (lf 128108608430249) (lf 12214255623))) (node (node (node (lf 110512261177481) (lf 13893009460) (lf 110512261177481) (lf 110512261177481)) (lf 16040468655) (lf 5839167571) (lf 2072701)) (node (node (lf 1237015) (lf 116561655005256) (lf 1237015) (lf 1237015)) (lf 450601) (lf 1810525) (lf 3440943)) (node (lf 15100813471) (lf 106115691405495) (lf 13134568226422339960868) (lf 3506533)) (node (lf 127005875298467) (lf 7896134315035445444742) (lf 68726792478821) (lf 15301927012))) (node (node (node (lf 647215) (lf 117659958689846) (lf 647215) (lf 647215)) (lf 97318524526761) (lf 51133264076869) (lf 8658067569)) (node (node (lf 1319049) (lf 16912449615) (lf 1319049) (lf 1319049)) (lf 855786745484361882) (lf 123709890977949) (lf 3506497)) (node (lf 11476967587) (lf 7084410014100092207262) (lf 128108608643239) (lf 3441009)) (node (lf 792726454291169416) (lf 8560226109437932765320) (lf 138554371571884) (lf 13892812828)))) (node (node (node (node (lf 1122437) (lf 123156577386536) (lf 1122437) (lf 1122437)) (lf 59926672416805) (lf 15906513101) (lf 1007735)) (node (node (lf 11879587985) (lf 109964048269376) (lf 11879587985) (lf 11879587985)) (lf 12282388643) (lf 118211594469526) (lf 3514795)) (node (node (lf 10478164998020239958028) (lf 126459138850916) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 68723570810909) (lf 12913148743045081579550) (lf 3342675)) (node (lf 125906229436579) (lf 1614019) (lf 7584161893) (lf 3473789))) (node (node (node (lf 1630343) (lf 123156845821996) (lf 1630343) (lf 1630343)) (lf 8707709976289488486540) (lf 62128917192777) (lf 974903)) (node (node (lf 14295670931) (lf 14362894422) (lf 14295670931) (lf 14295670931)) (lf 105015642742935) (lf 15101272277) (lf 3391773)) (node (lf 855771900802187414) (lf 139101174472861) (lf 7181475939) (lf 3293535)) (node (lf 56628003266595) (lf 117111478853765) (lf 128108541313192) (lf 12886007872))) (node (node (node (lf 42334217805837) (lf 125356405981236) (lf 42334217805837) (lf 42334217805837)) (lf 12819226791) (lf 5839151123) (lf 14020088513050138345532)) (node (node (lf 12282224791) (lf 13422690376) (lf 12282224791) (lf 12282224791)) (lf 532521) (lf 68725718605909) (lf 3424565)) (node (lf 15100813469) (lf 106115691372719) (lf 130307766132933) (lf 3457383)) (node (lf 8486322024707362447494) (lf 44535120453701) (lf 62129722662957) (lf 2080775))) (node (node (node (lf 1433745) (lf 12214730806) (lf 1433745) (lf 1433745)) (lf 97318390276241) (lf 1531274456545771588) (lf 70926889525313)) (node (node (lf 32437673631771) (lf 117661971955796) (lf 32437673631771) (lf 32437673631771)) (lf 35738222026781) (lf 139103322218701) (lf 3227973)) (node (lf 12013854883) (lf 4362592305) (lf 131407143297191) (lf 3359091)) (node (lf 1044931881915957384) (lf 647245) (lf 62129856897071) (lf 125354795368476))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ee4498c2d50f7d 0x21ec2cf887e9267 0x167c2c78926926b 0x247c2ca8920924f) (w 0x165443f491f924e 0x12a4480492790fa 0x12ac46d493791fe 0x12cc46c49399216)) (q (w 0x14a249cc9390952 0x15ba49dc4dd0a2e 0x7fa0e0c1c10bfe 0x1e6c36e493d83a6) (w 0x1e6c3c346dd8f0e 0x196a4a0c799127f 0x1a6c36f49438ca2 0x251e19c8664928b))) (q (q (w 0x1c4a4a4c4fd0cc5 0xc203868f0f06 0x1f403f83769297 0x253e3cd8722929b) (w 0x1d5237cc6a10df1 0x254e37089518ef6 0x1a3e00186910d1d 0x1e434687950d5d)) (q (w 0x17408080ff0006 0x1b9a08dc11f0236 0x1e943ad46918f4a 0x18e23adc74f0dcf) (w 0x1e6c3cc495588de 0x256634f872892af 0x11f24a2c9450f39 0x5ac044495b874e)))) (q (q (q (w 0x5f40f0495d82b2 0x2586275852892bf 0x1a5e03c86970d6d 0x22235bc77f0c65) (w 0x614100496382ce 0x259e278865c92cb 0x1e5a4b4c9590dc5 0x19743bf896b8f4a)) (q (w 0xd8c338477f8c66 0x25be232849692db 0x104a4b8c6a10dc9 0x126227bc50109ee) (w 0xa8400b497388ca 0x1e124bbc17912eb 0x25ee2b789798dce 0x25f62a285b50b05))) (q (q (w 0x14a24bfc78b0f11 0xb124c0c4e70292 0x255c3ba498381b6 0x261e3cd8744930b) (w 0x1bdc3a5c74d0e95 0x262628486668def 0x17da4c5c5470c71 0x1e54388498d884e)) (q (w 0x263e03c84070d5e 0x7f24c8c5ff0bf6 0x207a4c9c5b90352 0x3ea4cac80f02d2) (w 0x199a4cbc4c302d2 0x1eec00b49998672 0x1e2c3a947bb910e 0x266e05c8016910f))))) (q (q (q (q (w 0x26763e588e70111 0x210245dc8bb002d 0x253c3c3499f8342 0x268e2f686649343) (w 0x2696421827d115d 0x269e13e81a103ed 0x12024c3c9870e45 0x11f24d4c4e7095e)) (q (w 0x266a4d5c4a708ae 0xcf4332499b8a8e 0x106c1e449ad8bda 0x19c24d7c3fb07f2) (w 0xa6415849b186ba 0x26d60cb82b09367 0x8040ff81750371 0x26e63cd8750936f))) (q (q (w 0x26ee30e85570eea 0x1d424dec27b0111 0x1dec3694751927e 0x1a8436046d38f3e) (w 0x9ec0e781fe8d43 0x72c14f82c68d83 0x270609b8088937f 0x1d343d049c384aa)) (q (w 0x72c14f82c0938b 0x73c1af82c88583 0x1d543bd8726938f 0xd6e1ad80889393) (w 0xfe24e5c7450a59 0x5c4e6c39f0742 0x27460e581f6939f 0x15924e9c1c903ed)))) (q (q (q (w 0x1dec3cf49d5877a 0x8b4369865a93af 0x276615082c48da7 0x19724edc57f0ce9) (w 0x19724eec47f0c52 0x1d6c2b849df8ca2 0x27860e580168eb7 0x21824f1c3d50935)) (q (w 0x1e1c32549e58d0a 0x24724f4c69913cf 0xd0c15849eb8ce2 0x27be0e981fc93db) (w 0x27c621184210cc5 0x1afa4f9c3750589 0x66c4f646bf8f36 0x27de2f6856293eb))) (q (q (w 0x15142b049f9835e 0x27f60cc81fc93f7 0x5a4ffc25b0111 0x2782500c2a50546) (w 0xc4c4224a03816a 0x83411d4a05861e 0x28260e78088940f 0x802505c3570589)) (q (w 0x222506c1ff02ea 0xe44507c36506ce 0xc3c17d882e9423 0x1a1c34289189427) (w 0x142419f8666942b 0x1a6634c89ca8a13 0x2224e5c36d0589 0x4dc4ff4a1784ee)))))) (q (q (q (q (q (w 0x4ce09982f105ea 0xd6a4ffc27b071d 0x83417a435b86b2 0x286e34287d89433) (w 0x25d250ec19503ed 0x19c44594975853e 0x288633b8918943f 0x222511c36d1165)) (q (w 0x192a1b8c36f06e2 0x9f41ca4a258b16 0x28a612b8674944f 0x27ae0ab813713d5) (w 0xbc2515c2fd112d 0x1c442034a2d8656 0x28be1de85608e23 0xe52518c20d05dd))) (q (q (w 0x9f450e4a3382d2 0x1e7439489dc943b 0x1b7c371869b0d3e 0x1b8e3c587248d3f) (w 0x197423f89dd8f3a 0x1a7c155862b0c62 0x98412b81fe88ff 0x5740af88a88d3f)) (q (w 0x11fe272847e946b 0x28de1f4809107cd 0x1542246c4570919 0xbba2e1c5c30b8e) (w 0x28e6305826304ba 0xc1c15589450cb5 0x16dc1eb4945851e 0x14f42a94a3b87b6)))) (q (q (q (w 0x278e07189e2947b 0x28fe04f82570111 0x290602783bf07f1 0x121a521c1990ac5) (w 0x25ac3754a4588ce 0x291e06f808892d7 0x1592524c46b092d 0x1592525c1ab078a)) (q (w 0x29362a283bd0b66 0x196a527c1ab03f9 0x17743258a519282 0xa5c1584a538b3e) (w 0xe4a52bc32314ab 0x6ea52cc1650506 0x1cb20dbc1b70012 0x4e408841bb8f4a))) (q (q (w 0x4e631c82f708ce 0x154c17bc6270cb5 0xf542d9858494b7 0x38c1634a5d8a8a) (w 0x298600f897494bf 0x298e07182c701f6 0xf1a0abc15712c5 0x158c2b284230046)) (q (w 0x8e52581ab03fa 0x258e2a285b51485 0x290e32f86270aa5 0x1a6c34e879d0eaa) (w 0x159234dc6df0dc2 0x5f4109469d8782 0xf0c2b3421384b2 0x1b860e582c28dbf))))) (q (q (q (q (w 0x158a532c0f303ed 0x38c1624a678b6a 0x29ae31d892894d3 0x139c25683ab0901) (w 0xeac2d0855694db 0x29c6071849a94df 0x24b2539c53d0aa1 0x1c4c2034a758d0a)) (q (w 0x29de31f88828e27 0x14b253cc0e7058d 0x6a41584a7b887e 0x26864d0847a94fb) (w 0x29fe32587511479 0x842540c1d30585 0x1be41c2425184a2 0x1c5c3c986ac9507))) (q (q (w 0x254c15546ad80f2 0x1abe35780788e2f 0xac24a9c5dd0cb5 0x275c3aa4a85866a) (w 0x2224ebc5510eab 0x15c2543c28104f2 0x5841ad4a89879a 0x2a364c2861c9517)) (q (w 0x221c2a84a8f8cb6 0x2a4e4ee847a9523 0x173c2b34a958cbe 0xd041584a97874e) (w 0x29ce1d58a729533 0x11ea54dc62908f5 0x1641fc4a9d89ca 0x197c3aa8552953f)))) (q (q (q (w 0x250a550c62b0c5e 0xc1c4ef4aa38602 0x2a744ee865c954b 0xb1412f89c0954f) (w 0x13e426a49c1858e 0x2aae2d6892c9553 0x101a556c2d910c9 0x74c16444078e2a)) (q (w 0x1944275865c8e2b 0x2ac616f8828955f 0x21924b4c96908f5 0x1a643cc4ab38622) (w 0x2ad62a486388d33 0x1dda55bc2dd1099 0x21a255cc7890f16 0x1640ff4abb85a2))) (q (q (w 0x167c3254abd83a6 0x1e0c37f4abf8c7a 0x18f433c864a8dff 0x117428b848a9583) (w 0x145e02c820088bb 0x2b0e14783070555 0x60a562c05703fd 0x83411c4ac7841a)) (q (w 0xdb43384ac9832a 0x2b3633b88ae9597 0x2b3e01d803f093d 0xf5c527c051149d) (w 0xb242c2897501c6 0x16d40e985450586 0x1454206851095a3 0x145616888788a23))))))) (q (q (q (q (q (q (w 0x1972569c8a912da 0x18142c14ad58c3e 0x10fc30e4ad783a2 0x1e6431d89e895b3) (w 0x178c2da866110fa 0x11fa56dc87f1016 0x263433c8567074e 0x11fe18e8657042a)) (q (w 0x25d256dc58b15b5 0xb2401e8add8182 0x2a944a08ac095bf 0x25d40d5880d103a) (w 0xa7456f803b01c6 0x25043304ae18cf2 0x102c208850c95c7 0x1584017897495cb))) (q (q (w 0x2b8456f858b0076 0x30400b4adf8c6a 0xec06d817515c3 0x144456f82c50586) (w 0x2b9426b84af05ba 0x195c2398215131a 0xec06d8ae095bf 0x11fc31a8547058a)) (q (w 0x1444572836315be 0x2b7e569865708e6 0x249c43e863b0c95 0x2b9e05a801695c3) (w 0x151423f81990356 0x1e643cd878715c2 0x21fc40585e30cc2 0xb7433c8adf0f72)))) (q (q (q (w 0x195c239851115ca 0xc7456984af05a2 0x2a84155447f89ae 0x24d443d85e30d36) (w 0x135c18e82d110fe 0x1bec37282aa8d37 0x189430f865d0f46 0x135c18e86790c96)) (q (w 0x17942f189209543 0x2b8622b848e95bf 0x38c2c289110796 0xb0c164863501ae) (w 0x222574c82503a6 0x1b040ff80df0506 0x23740e980590592 0x16ac41087d711de))) (q (q (w 0x191448f8ae90b3e 0x1cb43c38aa10b16 0x1e5c3cc87a50f36 0x1a6c1b18adf0cc2) (w 0xb7433c831d08fe 0x11fe26b8ad3095e 0x74c46e805903f9 0x24842c5891f0b56)) (q (w 0x1a6e311847a8c8b 0x1e643cd87870c96 0x1b063ce878b0e4a 0x1b0432282d11269) (w 0xc7456f88210cc2 0x61425782dd0cf2 0x18a423c4645831a 0x1e6c3ce87230cba))))) (q (q (q (q (w 0x1cb63c487870f16 0x178c39489c50cc1 0xb4443f87298902 0xe9c33c84af063a) (w 0x23be32281850ad2 0xc7447782d115b5 0x191425782dd0cf2 0xb0c0f7838c91df)) (q (w 0x209444a829d064e 0x1b0455286610bc6 0x192a49ac31d0b16 0x19e425786c115aa) (w 0x95c13081f8938b 0x20943ec8ad10c12 0x143420786750e52 0x24d42b483a70842))) (q (q (w 0x61432288ef06c6 0x144418e815d08fe 0x2b4c25782dd0cf2 0x8544c68ae509ae) (w 0x192a23fc65708e6 0x19162cf85530c42 0xe9c2a285b50ac1 0x188c31d8479115a)) (q (w 0x1ca633c84af0c96 0x614477c6511289 0x74c1b681fd110a 0x164168886915a2) (w 0x16542d588ad113e 0xb7440787290b16 0x1e6c3c387bf1146 0x1e743c587250f32)))) (q (q (q (w 0xc7433c85e30cc2 0x22ac0c686448e53 0x1e2c3c387530e52 0x19843cc879d0f36) (w 0x263423f88af0bc6 0x12bc18e821509ae 0x11cc5728ad30cf2 0x25dc4c1447f8cae)) (q (w 0x145c50681ab002e 0x192c2cd889f00b2 0x19e456888ad0c76 0x22b2394c7bf1146) (w 0x4941a547538b36 0x24d61c9839506ba 0x21ca4a2c0530149 0x5a449a497785a2))) (q (q (w 0x1ee249ac6570552 0x6ec3c2498d85a2 0x2b4e50786709543 0x24d4141898d12ee) (w 0x24d623f82151576 0x229c45681d314c5 0x1efc44e863d0c76 0x263607180fa92ef)) (q (w 0x18dc4e04a6380b2 0x38c07d849902ce 0x129c44f88a700b2 0x1efc45184a10962) (w 0x2b6e226853695ab 0x2b5c0ff8157050e 0x15140e980590986 0x16ac45588ad113e)))))) (q (q (q (q (q (w 0x192c2c5859f0b2a 0x19843cc879b0f0e 0x85445786770bc6 0x222574c7bf1146) (w 0x2782575c37306ea 0x2bac16282c301b6 0x2786029804d12ea 0x2ba656a84d715d1)) (q (w 0x2bb624c8637058d 0x22b425d80e303a6 0x2ba431e863b114e 0xa0c4de4ae992da) (w 0xc74574893495df 0xb74407447f88fe 0x2ba623f896d126b 0x202a578c4a71219))) (q (q (w 0x2ba4579c2d105ba 0xd7c044447f88fe 0x25d41628ae986c2 0x38c07d801f00aa) (w 0x2bd6261816915e6 0x1644cb80e31105 0x234c23f8af505a2 0x2bd623f88fd0fc2)) (q (w 0xe441ca813d1379 0x115c253847a937b 0x11fc57a891515ef 0x19843ce878b0e4a) (w 0x135c18e86770bc6 0x108420e83f295eb 0x11fc57a88b287e7 0x192c2ca892895eb)))) (q (q (q (w 0x1e6c3c3863d094e 0x19dc2f186610f32 0x16407d4af9863a 0x243c41180e3097a) (w 0x192c1688595124e 0x1e643cd878705ba 0xc7433b85e30cc2 0x5742ca88ac9047)) (q (w 0x1e6c3c388230c96 0x19dc2f186610f32 0x29ac48e84af063a 0x134c24b482395f2) (w 0x12f41ea83f30a1a 0x144441185b7122a 0x195c2398af508fe 0x11fc16e882909ae))) (q (q (w 0x1e743c5872515ee 0xc7433b85e30cc2 0x16ac47143f389ae 0x1e643cd87870c96) (w 0xc7433b85e30cc2 0x1e743c587250d36 0xc7433b85e30cc2 0x208c25888e29047)) (q (w 0x24b423f84d707e6 0xac06a43f388fe 0x5740b4851088ff 0xb0c06f8a089047) (w 0x27a43cc490f858a 0x27a6318847a924f 0x1262504c45708f5 0xb4443f4af581ba))))) (q (q (q (q (w 0xf2257dc67715f3 0x18fc43b43c9873e 0x103c2864afd8c7a 0x129c485450d8812) (w 0x16dc4af4aff895e 0x6545068a1d0472 0x11cc41183949603 0x1444581c33b0cae)) (q (w 0x2bca582c65708e6 0x1aca582cb0504fa 0x2c1455d46b38eda 0x2c16168882c8edb) (w 0x2b6a3b6c3f30eda 0x144a56dc4c31046 0xd6a204c409081e 0x1272207c35d11fa))) (q (q (w 0x1f1c209451387aa 0x2a9444c47c18f82 0x250432e47c789ae 0xec01c8996960f) (w 0x2c0412f8a1c9613 0x48c060838d002e 0x48e02c827d0676 0x96411e84270be5)) (q (w 0x7dc2dc85b703c2 0x240d180250402 0x265c054812301aa 0x2c24436827d00b2) (w 0x208c15482d115e6 0x1db4582865708e6 0x236a091c3f31576 0x1f3a3b6c4b1095e)))) (q (q (q (w 0x16ac43f4997893a 0x2bca584c6c11603 0x11cc4118325144e 0x2c245524a278cae) (w 0x21bc2588a2710ce 0x48c26b8abb05a2 0xc7c18387ea8247 0x6040bf8638944f)) (q (w 0x2c1457d812282ff 0x2b44455412387e6 0x1efc2cd85a5115a 0xdb409082f095a3) (w 0x48c4598331053a 0x18242db893c8243 0x251420e844f0cda 0xdcc575806502b6))) (q (q (w 0x24f6572850d13c2 0x278631d85950c95 0x1efc459893d0ce1 0x2b74163493d8cae) (w 0x9dc13f808901be 0x278445681d3127a 0x1e6c3c382dd101e 0x4844428aa50f32)) (q (w 0x22a42578679115e 0x2b9409184d70f7e 0x48632b84730a1a 0x24f607d805515d1) (w 0x48256ec1610729 0x208c1c84ae59606 0xa0416e87ad15d2 0x48419d8ae504fa)))))))) (q (q (q (q (q (q (q (w 0x48c23986570a1a 0x14364a086588243 0x18f44bb84bb114d 0x2b9657588b292ef) (w 0x2bee3df88a30246 0x48444e88a309ed 0x2c0e1b1889889ef 0x2c1619d81630729)) (q (w 0xd8c3f088fd15d1 0x2c1414083911613 0x2262582c33b02c6 0x38c24e4b0b8ce2) (w 0x48458284f6961b 0x288c09141218246 0x2c163c38a2489ef 0x1e640d2879b0402))) (q (q (w 0x19dc5298aa51156 0x135c0298ad5115e 0x221432887ed063e 0x484288897709ee) (w 0x2b94091865708e6 0x1efc23984090246 0x22ca27bc6570242 0x2b563df815706e6)) (q (w 0x48c56a84f71269 0x195c23984090a22 0x9fc57d44f78242 0x288c44244f789ee) (w 0x13de27b893495f7 0x129c07d80e3114d 0x2a4c32e4b0f8942 0x13de27b8a1e9623)))) (q (q (q (w 0x1b0250fc6771259 0x24b447184b10b56 0x2b6c50f87c71627 0x195c239851109ae) (w 0x352288c35706c6 0x2ba23e3c00d000a 0x195c3e384090a22 0x20a2204c2a908e6)) (q (w 0x10241c9451185ba 0x102632b84731046 0xa0458486710a21 0xb12204c40904fa) (w 0x102427b47c781d2 0x211a090c1230242 0x48c090883112da 0x2804518412187e6))) (q (q (w 0xcc405a80c1002e 0xfce3d286b68247 0x222084c10905e1 0x288c55d440984fe) (w 0x48e3df889d0246 0x22b422b89a113c1 0x14c0e988a7161e 0xb1448782c301c6)) (q (w 0x13c416e880f1446 0x228c45781230fda 0x48e55d829d0f7e 0xa7451180ed0589) (w 0x48e5668abb0246 0xb2a032c06515c9 0x1e4c36244f793b6 0x7400181910d16))))) (q (q (q (q (w 0x27140b7845b0a9a 0xc1c5618a9d0902 0x8541a682e709ca 0x1944147889b0f7a) (w 0x1e9437582dd060e 0x1e643cd87870f2e 0x1c943d186fb0dca 0x1394552879d0f16)) (q (w 0x1ca4455416f9152 0x12044e2854d0b16 0x1394183889d1586 0x1e1c372872502de) (w 0x1e743cd86fb0f16 0x139455287990f46 0x48c4428abb1152 0x8f20b7c2dd101e))) (q (q (w 0x80c2e7818500ca 0x1b94173865b1586 0x1e2c37d86eb0f3a 0x1e143c487910f4a) (w 0x194414787bf1146 0x227a032c34d060e 0x7e428b81d30ea6 0x6462c582dd101e)) (q (w 0x6440d1819515cd 0xb7440787bf113a 0x1efc451890e8a9b 0x14c50181f68d17) (w 0x61406089750d16 0x2aec3df889d1586 0x1b940328123110a 0x153432587910df6)))) (q (q (q (w 0x221455d816f12ee 0x19616e880f0246 0x2b0c0c281910d81 0x2a943d186fb0dca) (w 0x1940b7c7ed09e2 0x19609188851576 0x2c3c0c8c059113d 0xb7440780650962)) (q (w 0x228c57240659576 0x6440ff454d8f7e 0x228c44e858b15a2 0x229c07182c88323) (w 0x1e1c2a681911582 0x2a940e787990f36 0x56c0a784e50112 0x5bc3df88a3146a))) (q (q (w 0xb220b7c2dd101e 0x55c07181cf15aa 0x12bc25388a9114e 0x19416e880f02de) (w 0x221455d87bf1146 0xb12032cacd0246 0x18bc2a9412381ce 0x6462a3818282df)) (q (w 0xb74407827f15c9 0x19455d87bf1146 0x278438a88ac8a9b 0x19743cc879b0f0e) (w 0x2b9a345c4e5095e 0x22406f80c10582 0xb74407827704fe 0x2aec3df88a3113a)))))) (q (q (q (q (q (w 0x278235bc54d00ca 0x2c3c4568799127e 0x221402681d3154a 0x37c14e89750592) (w 0x9dc13f8089121e 0x13c416e880f134a 0x8542a686b70fda 0x2aec3df88a3113a)) (q (w 0x27c4e1454d80ca 0x203c0a78a168d6f 0x27c3df88a305ba 0x1a2a0a7c0650a9a) (w 0x37c45488850ca2 0x243c0448157053a 0xb7440789a504ee 0x1adc0a787ed063e))) (q (q (w 0x228c10a854d013e 0x2b340328abb0f7e 0x53e3d286ea80cb 0x15362d385ad1241) (w 0xe52345c0531439 0x7da362c0650676 0x1a3400146eb8096 0x1ace35980788d1b)) (q (w 0x1602394c3d5153d 0x2594155475387aa 0x208e32589e90b16 0xe341ab835d1105) (w 0x24fe032832505a2 0xb124b2c3630725 0x12ec07180fb14c2 0x1fa44b2880492eb)))) (q (q (q (w 0x2c04437497785a2 0x1b04311882300b2 0x1e1c372872508f6 0x1e743cd86fb0f16) (w 0x219c55287990f46 0x2c4a360c2d115e6 0x11ec311882300b2 0x1e2c3c386e50e4a)) (q (w 0x1e8c3ce879b0df6 0x22642888aa50f32 0x2a6c32e4511944e 0x1e6c3ce87230dcb) (w 0x1c8e3c487870f16 0x1c9630f86231621 0x289c36089650a21 0x15ba288c97709e2))) (q (q (w 0x14cc43c46c18a7a 0x298c471478985a2 0x12c42508965122a 0x24f44ba4799894e) (w 0x207440f881501c6 0x1e243cc88191026 0x12bc25884a105ba 0x1b1449f8511094e)) (q (w 0x83a032c0650242 0xe841ec451184ba 0xf5e1d083d687b3 0x182a1edc3a107b5) (w 0x10e4303460b8872 0x11c61d184708c0f 0x782362caff126d 0xf40ed41e1807a))))) (q (q (q (q (w 0x182621c860883b7 0x77a0eec03d03b9 0x9644af41df807a 0x3ae01d80ea8f13) (w 0x114a227c435089d 0x10d42284453886a 0xf1e1cf83c6886b 0x28fa228c29913e9)) (q (w 0xdb433a47998872 0xce01980d88f37 0x111206cc42d0891 0xdc1e74445885a) (w 0xf4601b83d0879f 0x1121e9c03707a5 0xc402340458062 0x11e1cb83b48063))) (q (q (w 0x14721dac397076d 0x10c428f43b78862 0x147621986028893 0x1802223c42d088d) (w 0xe6c231451f8866 0x71e01a81c688c7 0x70a0e2c0350389 0x1644c941c3806a)) (q (w 0x180e1d08a3a8c03 0x2902411c58f1479 0x119c55449378982 0x70632181c0927b) (w 0x2b02321c29d0589 0xdd4338493f8952 0x25d64e689ae92bf 0x4ca4bbc3a51335)))) (q (q (q (w 0x10e451c4087810e 0x8e00580228267 0x46a4c9c03b1379 0x1a54001411b8612) (w 0xe34980028d2b 0x1e2349c6b100f1 0x1ae404a40798d6a 0x93e36b824e812b)) (q (w 0x1342231c71f08c5 0x1cd426846b18e6e 0x1ad63b185cc89a3 0x18ca2e6c7650b99) (w 0x1e9426846338f02 0x1ad63d286b489a3 0x1d7a35cc77b0e19 0x1dec3bc46d78ef6))) (q (q (w 0x1c3e3a6870e8e1b 0x25238fc74d0e61 0x1d3435840958e9a 0x1c2e3c5870a8d63) (w 0x1b52319c78b0c65 0x1bec36846d58df6 0x1bee3c987668da3 0x1c42346c7950d19)) (q (w 0x1e0c38147118f2a 0x1aee3c186ba8e07 0x1cfa365c7830d95 0x1d0435347318e82) (w 0xe3a080028d4f 0x1aa203cc74100f1 0x1bbc35546a98dde 0x1b1e37786c68d57))))))) (q (q (q (q (q (q (w 0x1b62367c6ef0d9d 0x1bbc34a46d98dde 0xe961d280168d2b 0x5a1cfc39f002d) (w 0xe8c00b440b8816 0xe861d080168747 0x5a208c411002d 0x22d400b46ef916e)) (q (w 0x1cde41980168e6b 0x5a39fc813002d 0x231c00b474191a6 0x1d7e3f880168e9b) (w 0x5a3b1c8bf002d 0x227400b476590a2 0x1de643680168ecf 0x5a3bdc8cf002d))) (q (q (w 0x232c00b47819186 0x4e0098412802f 0x104a005c00b0825 0xe641e74015802a) (w 0xf461cc83d0879f 0xf3a1e9c39907a5 0x10bc1e843cf885e 0xf4e21783d287a3)) (q (w 0xf5a1ecc43707b1 0x10dc1ed43d7886e 0x104e01e878887b7 0x1bba1d0c03f0741) (w 0x10dc30146ef8f8a 0x180e3e18734886f 0x1cfa39ac7b10e6d 0x1f843a047378f5a)))) (q (q (q (w 0x1d063eb874c8e7f 0x1d8a3a6c7a90ebd 0x1f2c45d475f8f9e 0x1d963da87648ec7) (w 0x1de23b3c7bf0ecd 0x1f743bd47798f72 0x1e063e987808ef7 0x21a00bc7d9002d)) (q (w 0x19dc52940878102 0x83400987668f07 0x1e26451800b1146 0x10423c5c0130ec5) (w 0x1934389410d821a 0x198432d84e309e6 0x22408382f28f27 0xc9413c828106b6))) (q (q (w 0x1e9602580a48f2b 0x1ea614e836d05dd 0x1ec6083836b05e5 0x1efe53581d70e7d) (w 0x1f1615282a30821 0x190a3e5c27d0719 0xe34543864381be 0x2523e9c357064a)) (q (w 0xa1204ac05b0882 0x108c1e347f180fa 0x1872409c5650ac6 0x19c4432483384e6) (w 0x1e2e00a878a90a3 0x21b600a80130e99 0x227600980150e69 0x11ac23680150745))))) (q (q (q (q (w 0x22d624e8499007e 0xac245bc43d131d 0x22fe14c88bb8336 0x1d9a461c5df14dd) (w 0x231e00a80130016 0x54009800b0ec9 0x2276005889c9197 0x1872467c671108d)) (q (w 0xa0450848d38a46 0x14f42b8499b872a 0x1a4c38183d09343 0x1c0e1e583e687a3) (w 0x26ea12bc2570c11 0x26be13785df087e 0x7724ddc2950561 0x1d2c3be49bd84be))) (q (q (w 0x2c00987788efb 0x154a439c873002a 0x215c46549c38316 0x1c22465c5eb10af) (w 0xfa42aa89c59372 0x21b6005886c939b 0x2a1a451c8a3118d 0x231e1ca839106c2)) (q (w 0x1e2a4edc6711211 0x1f4144478b8016 0x16cc2b04289810a 0x136423d49e98776) (w 0x14fc2a949f588b2 0xcf446345d18ba2 0x5400987369403 0x11ea40cc8190016)))) (q (q (q (w 0x11f2501c459098e 0x1342508c39b072e 0x116408184e11406 0x11ec20c847c89a3) (w 0xe8c1d286388833 0xd0c1a287e49447 0x105c20a8480944f 0x10b4219861a882f)) (q (w 0x28ee28c85289473 0x28f619c83450fd9 0x1eea51fc1470a59 0x294e05d8a41819a) (w 0x21220c3c1870aa5 0x18f42464a618c7e 0x2c009801694c7 0x1e2a47ac8f5002a))) (q (q (w 0x4c3bd478b91ce 0x239e47c80150016 0x187412586ad0889 0xd8c16246ad8c2e) (w 0xa541b182c291f3 0x2a9631d856c953f 0x194c32a8419080d 0x151c2b34aa98c52)) (q (w 0x28a651482849583 0x18e2561c5fb0ad9 0x1f544c74acd88d6 0x158a3eac8ed118a) (w 0x61a462c5450b66 0x10cc30a41878a82 0xe5c23c4ad1885a 0xa6c3bc4ad58736)))))) (q (q (q (q (q (w 0xcdc19a87e495b7 0x2b9e133861695cb 0x2bfe3ef88d1131d 0x2902542c1af1509) (w 0x2906158829b0532 0x2c062a481d70b05 0x1e9e3d387ef131d 0x14ec2a28aa511e1)) (q (w 0x15c2478c433085e 0xc344b34aa58c5a 0x2ec3b149678ca2 0x4bc2944b0f819a) (w 0x14fc4e1412b8256 0x11bc14d86389627 0x110c21e8990962b 0xfca4c8c61d0c2e))) (q (q (w 0x3343bc45c78b8e 0x2ec39a4b178fd2 0x6bc0d9819f0fca 0x1f9c19d882a9633) (w 0x20fc19d87fc9637 0x266e19a899a963b 0x2c7e2f1826f151d 0x2c862a8862d08f1)) (q (w 0x270a0edc26103b5 0x261430a4b238bca 0x1e7c32d4b258cb6 0x2c8c2f28b2792a2) (w 0x2cae2fc856c9653 0x1fac520819b14a5 0xc5c18c884b105e 0x185a529c2f90626)))) (q (q (q (w 0xa841cf4b2d930a 0xa541634b2f853e 0x2c4e2ec8b129663 0xb0c16281d9148d) (w 0xa745054a4795d2 0x2cce1d383f49417 0x68414b832b0561 0x2cde0be820e966b)) (q (w 0x28c2084c2a50211 0x96459b4a318546 0x294e1808a52966f 0x220259cc6330f39) (w 0x161259dc8670ca2 0x2cc26a4b3d8a8a 0x1b9c595866c89ab 0x14b43be861c9657))) (q (q (w 0x2cfe19c8a7c8efb 0x12b434481490ef9 0x11e23bec4e7087e 0x18225a0c5511392) (w 0x2d0e338866d04c6 0x5845a2c2830729 0x19b41b28608968f 0x253c23d4b498ce2)) (q (w 0x2d3621386669697 0x2d463328b4f8bea 0xf1a5a9c5df0c2d 0x110c45b4b55805e) (w 0xf2c02083ea916f 0x2d66232848696af 0x11e25adc4570915 0x2a40754987930e))))) (q (q (q (q (w 0x2d565aa856096bb 0xf1a5afc1a113d9 0x151c2b285630bd6 0x2d8e543838e96c3) (w 0x15425b2c3351375 0x19825b3c3f5074e 0x14343254b698eaa 0x2dae31086270a1b)) (q (w 0x15ca3a2cb4b0e89 0xac0fe4b4b837a 0x13945534b6d803e 0x193432d4aa788ae) (w 0x189c32c45d38ba6 0x2a36546866096df 0x5840a88ae916c5 0x2dc61378a8c96c7))) (q (q (w 0x1c9a5b9c6270aa1 0x151c0f046d78dae 0x27141f34b758a8a 0x15425bcc55116ef) (w 0x18bc2b849c5938a 0x2df639c83b696f7 0x2dfe41785e51125 0x196a5c0c28315a5)) (q (w 0x19825c1c64d0bb6 0xf5458646998d32 0x2dce5b9865a970b 0x23e04780910c39) (w 0x212c3f581a91481 0x290617c831d0642 0x151452e81db0ea5 0x5840a88088970f)))) (q (q (q (w 0x2e261d589aa82c3 0x3ea5c5c6370931 0xd943374b8d81be 0x154a5c8c605171f) (w 0x9f45194b938ea2 0x2c0c4334a33867a 0x2c2c16d888505a2 0x38c25b849c9607)) (q (w 0x2e5606f82c89617 0xa0c13d8ae90112 0x2e6607882c6972f 0x15425cdc1bd03ed) (w 0x196a5cec47d0c5a 0x19622ebc64d0bae 0x10e43364a9b9536 0x1f041538a22973f))) (q (q (w 0x2e8600a80130016 0x60a4d9c19f1365 0x149a5d1c25b04be 0x1fdc4364987930e) (w 0x21b614b8a2c8fef 0x6ac0cc83a10b09 0xa8453c4a2d8a8a 0xc7c18888b094f3)) (q (w 0x102612a8408974b 0x26e0fc809b03f9 0x21a25d3c29f0741 0x202a167c2d9059e) (w 0xb66167880f059a 0x3ea5d4c16f0555 0x75c1634bab803e 0x3941624bad853e))))))))) (q (q (q (q (q (q (q (q (w 0x14f42c6856e81cb 0x2ba40728088975f 0x1d1429440e58542 0x14f42c685528e8b) (w 0x20125d9c5dd1763 0x9940b04bb592da 0x18c41554bb7871a 0xa7c15087668c63)) (q (w 0x2294139883a9773 0xa5c19782f09777 0x26d614c89b4977b 0x2efe0cb81a70e7d) (w 0x2f0617c8a5514a5 0x1d160a484e70e89 0x1445e1c1ab0401 0xc1c185882a978b))) (q (q (w 0x218c1818844978f 0x74c1634bc7978e 0x1441e083f69793 0x2a96552848e80a3) (w 0x802370c29f0dc1 0x2f2e13f804b0346 0x2f360fc802103fd 0x2f3e2ee8b271765)) (q (w 0x2f460e783730585 0xa1e0fc809b050d 0xb1a5e9c30d0fd9 0x1a625eac03b007a) (w 0x15b234cc4eb0292 0x1d3c5bc86e70c26 0x184e1d5853d14e6 0x1e7437188871641)))) (q (q (q (w 0xf41644b798cbe 0x1c5c5d84bd78076 0x19b25ecc5df031a 0x1c7c3ab4bdb8c12) (w 0x2f7623886388e3f 0x17325efc3430cc9 0x2de22e6c5fb0412 0x4f41614be18756)) (q (w 0x14f45444be3858e 0x52c2964a898b22 0x39c24f414b8882 0x16444d04be588da) (w 0x94c2a281e09343 0x2db401682010aca 0x17da5f3c009003e 0x12c1004be9846e))) (q (q (w 0x177c5d8404b8506 0xda41614beb831a 0xf5a1b4c29d039e 0xaf424f43d7807e) (w 0x256c2b242bd8c6e 0x248a5f6c53b0c5a 0x16d459e4bef8bc6 0x293e2dc8a4e967b)) (q (w 0xb0a375c1a30dd5 0x2fce1ab8bf1853a 0x2cf25fac3ab08f9 0x16442a94bf783a6) (w 0x1d0c1db4bf98a7a 0x14c07580fa97f7 0x1d5432f40eb80fa 0x2ffe33e866097fb))))) (q (q (q (q (w 0xfca600c5d90a3d 0x25a41554c038caa 0x256423e496989ce 0x16441d585550eae) (w 0x301625284570a7a 0xeac2b886d708f9 0x14f422b83cd094a 0x101c1e78ac28daf)) (q (w 0x5f40ee4ac38e0a 0x116c34a8ac2980f 0xfc1ec4ac388b2 0xf6e01f83da87b3) (w 0x227221bc03f086d 0x34458748399072 0x2b965728b1a913b 0x29da043c07d010d))) (q (q (w 0x129c53147bf8f7e 0x27a62a289e894c7 0x142587c5b91789 0x164453940518b72) (w 0x1bae13f86ea94e7 0x290258dc5b3170d 0xc345574a418616 0x28b62da8a2c955f)) (q (w 0x8a4f1c4bd13c5 0x2f544e04023949e 0x2560a380949383 0x2bfa3d3c7f50f4d) (w 0x245b047f591f6 0x2a9e2518aa6949f 0x1a62072c00d01c9 0x195426846998632)))) (q (q (q (w 0x22de21688b689a3 0x26ba57fc33b16c5 0x165c30945af8b5e 0x26be5cf8ad28c27) (w 0x1ab24c8ca391321 0x1a0434c46ad9472 0x16be0c585ae8d33 0x198a356c0350d59)) (q (w 0x6545634ad389f2 0x14ca563c2a30a92 0x1aa43824b618976 0x60c12d837896c7) (w 0x2bd21bccbe30586 0x255c54d4af588da 0x17945f04b87929e 0x2f1603c876e973f))) (q (q (w 0x1b4a56dc29915b5 0x2e72369c5e50316 0x14325f0c3ab0962 0x2c5a286c4e5095e) (w 0x16ba58bc2b10532 0x115423d45af8756 0x302e1ae82ee9813 0x2862606cb870f0d)) (q (w 0x42e198810b0f8a 0x286627c850510e5 0x1992607c61f0cb5 0x17742ab4b4d969a) (w 0x304e1988a309823 0xdea283c5070029 0x521bdc2550f2a 0x42c00a4c158be2)))))) (q (q (q (q (q (w 0x5260bc00f0012 0xcc4564806980d2 0x306600780090216 0x3c004810b00d1) (w 0xcc4283812680d3 0x141e00780090216 0x6760ce85ef0dbd 0x1b7e4148aad1165)) (q (w 0x2a2c36f815b06e1 0x3c06886b71832 0x2a2e198839482b7 0x2ada556c2df1161) (w 0xb544054ab785be 0x2adc60dc80f1833 0x307e36f836d183b 0x3c60f8a871515))) (q (q (w 0x1a40ad85070276 0xb6c4074a8b81a2 0x308655b8809183f 0x4ec54584091591) (w 0xcc4007815b0a0e 0x9fc50b415b80d2 0x28c2204c00f1592 0xb620adc33102b6)) (q (w 0x73456345078f52 0x2124169884c942f 0x2b1e16888809517 0xb744304c2390c6) (w 0x49e2138126984b 0x28c2167c2cf1515 0xcc4007816106b2 0x92c12281e482c3)))) (q (q (q (w 0xcc43ca8394848b 0x5860b0800f041a 0x2f72545c1d70585 0x3c004810b0022) (w 0x42e151854902b6 0xf54099c1330b11 0x15240eb87a90216 0x42e198820d0546)) (q (w 0x15240eb87a90265 0x4ce10683310546 0xf5c15181d714bd 0x2292085c10b0266) (w 0x285c16c41338242 0x20a20adc10b02c2 0x60c5d181df0f52 0x20a20efc20d0546))) (q (q (w 0x77c0cd88090a0e 0xdea0efc37d041a 0xa24177825517b6 0xa8c167819b0472) (w 0xcc4007820d00d2 0x5ec0ef425583c6 0x8345648239101e 0xb6415888088513)) (q (w 0xcc415181df02f6 0x77e6098255101e 0x10241208107024d 0xa2435b81df032a) (w 0x83403482551826 0x49e60b8331001e 0x1e5411c8175176d 0x8341988069001e))))) (q (q (q (q (w 0x77c56e835a83bf 0x49c3ca8c0b0c0e 0xcc4007820d0546 0x77e1ab81de824f) (w 0x20a4120c2df1165 0x1b7c0cd89ba84ab 0x10243d4860703be 0x1a410681270f62)) (q (w 0x153441240698662 0x77e0618808824f 0x56c0ef88bb059d 0x1a450b81610216) (w 0x222034c2a30662 0x24ba085cbe306d2 0x19b447e415b86da 0x1d6c53941618872))) (q (q (w 0x25ba0efc53d079a 0x38c24f4289896e 0xb6606d82c6859f 0x177423c89dd0cb1) (w 0x5741c6435b8756 0x10262f1865a86f7 0x122a21cc5e10cc1 0x72c1434507879a)) (q (w 0x17742cf850c8bc3 0x9f403246df8cee 0x110e2218a3e8eb7 0x270a3cac32f0ccd) (w 0x154a3d8c5df0b46 0x18843d848bb8b46 0x27405181fe8f63 0x23f64a88550813b)))) (q (q (q (w 0x2e9440183130fd9 0x22c418e883092a3 0x13941ad496f940a 0x2224e1c6230c3e) (w 0x5844ae408982c2 0x55e0b0815692bb 0x243a4e0c1611381 0x5844c9490f82c2)) (q (w 0x28160b08a0e9327 0x2baa1b8c16106e1 0x58435b4a0f82c2 0x28fe0b08ae88d6f) (w 0x523e9c1610fa5 0x58445a401582c2 0x2a1e0b08a86916b 0x2a009c1610025))) (q (q (w 0x584500400b82c2 0x291e0b08a469403 0x231a4cdc1611335 0x5845c048c782c2) (w 0x2b760b08afe9593 0x2e82072c16101c9 0x5845cb4ae982c2 0x2bfe0b08c1495d7)) (q (w 0x1a2577c16115dd 0x584085406982c2 0x5863a184488217 0x2e062fc85cf1649) (w 0x2e5e2a281a50ac9 0x231a53dc68914f5 0x16b446f4add95ba 0x16ac4124ba18b62))))))) (q (q (q (q (q (q (w 0xa744e54ba3902a 0x2e962f586629397 0x541cf4bb78a0a 0xf0c3e08bdb8026) (w 0x2c0da4bdd878a 0x2c00a8780836b 0x13fc5d24c138026 0x3056059810e974b)) (q (w 0x2225d3c2a1174d 0x2e9c59e4c17839e 0x167c46e4c2783a6 0xa741654c298b56) (w 0x169446f42cb86da 0x304a614cc291242 0x309c31c4c138a0a 0x30ae2da85451496))) (q (q (w 0x6142c38b5703f5 0x18542a982670bf2 0x1e6a0fdc6210c3a 0x4ec60a45878bf2) (w 0x309c1614c158ce2 0x3052616c1d306c6 0x18e4439893d0f8a 0x22043dc8509176e)) (q (w 0x16d42a28a4b185a 0x2f345d3450988ca 0x2ede31a81d30b0a 0x1de25e6ca190ccd) (w 0x20b41ae8a170212 0xbe4183831d10ce 0xc143f640cf819e 0x142c4394109910a)))) (q (q (q (w 0xbec3f5450b89f6 0x4260848a178622 0x30562c484370b05 0x7da616c31f0fd1) (w 0x2eac35b8c2f8056 0x16d40114c31809a 0x2db60e98b6c9867 0x222596cb2d0cb5)) (q (w 0x37c0444c3580aa 0x283c16182c503b2 0x12b44e14c3797aa 0x27f60e589fc9387) (w 0x2f565ea8a0f121d 0x305261cc1d70b09 0x22431a8c3b8c0a 0x2ba261ec1d317aa))) (q (q (w 0x2ba261fc4f509fe 0xeec2b24c41969a 0x27de0d289f68777 0x21d2505c0e31415) (w 0x270e43d886f1386 0x310e0b281550111 0x6c61e281b10acd 0xf160e98aeb03fd)) (q (w 0x27ca622c1d315d5 0x38c4b949f381be 0x2cf45d382c692e7 0x312616d88b2988f) (w 0x311e0e98b6d188d 0xa7c0298c2f0e7d 0x1c5453c82c7147e 0xb7441481d3188a))))) (q (q (q (q (w 0x29dc07187e11892 0x22d251fc63d122a 0x55c5b084ff0016 0x126424e846b007e) (w 0x19ec342892a82af 0x19ec343891a88d7 0x142c18d87e8916b 0xbe44d18667105a)) (q (w 0x268e01685648a17 0x1124b9c4b712e5 0xf9c1f683d316c6 0xfb616d88a687a7) (w 0x12f45c24b638c7a 0xb7438a8c1e970b 0x307a617cb6301c6 0x30cc6134c4b85ba))) (q (q (w 0xe82613c63503a6 0x31365858c338192 0x10fc2ef89c507a5 0x22c37588af1062) (w 0x1400c83ab141e 0x1d9c44f88ab095e 0x30a416d88a51152 0xa7c4f18c27189a)) (q (w 0x74c53c82c70c6e 0x2d8c0718c2f1896 0x28fc31e863b0c42 0x6651f896d05ba) (w 0xfec20d8a4910e5 0xf5402c85b70e52 0x6144b443d3897a 0x16d4284820110ea)))) (q (q (q (w 0x21bc25986230c4a 0x202c51f8afd07a6 0x154a284c63f05ba 0x21ec2ef818d0e2e) (w 0xcfc41687e90a12 0x14c1ca82f9067a 0x19c41b38a0515de 0xb6c4348b911886)) (q (w 0x1ee432b86210c4a 0x21bc43c887f0b56 0x2bf416e880b07a6 0x142631f8019147e) (w 0x18961f48a370089 0x6438bc2db10d1 0x2e044be49698c7e 0x1de418f81cd12c6))) (q (q (w 0x32406280b90fd2 0x142444086790c3e 0x21bc2d58879087e 0x2bf416e880b07a6) (w 0x20b24b1c63f0032 0x271617c831d0f96 0xc1c4e2835d10cd 0x21d42728724938b)) (q (w 0x21bc259867912c6 0x271443c8afd07a6 0x16d42a28ad71886 0x142444089690f72) (w 0x28fc00c82dd1016 0x18fc00c887f0c7e 0x33e0678c2c8e4b 0x73402680b90ef1)))))) (q (q (q (q (q (w 0x16220fdc1fb0402 0x258e0e68a1d16ae 0x126c06e80c90ef1 0x15ee23284b70af6) (w 0x15ec2c48b5703ed 0x3bc24d457b92c6 0x15ec2bb857503ee 0x6140c6882d03f6)) (q (w 0x221c4bf870d0c8a 0x1e7c2fc82670e16 0x196c5928a8f0f3a 0x10fc25b8465019e) (w 0x19e430f89c30bba 0x21e425985091102 0x1c9443d85a512d2 0xb7440583d310de))) (q (q (w 0x18fc00c8a3f15fa 0x6631f801910fe 0x18dc27b8363183d 0x38c25d849d0932) (w 0xb7451f863d103a 0x37c61e40cf8032 0xd8c38a8a5917ae 0x7ee0678a3f16c6)) (q (w 0x7ec07184bb15d9 0x33e00c80cf03a6 0x1a2a0fdc63f0e2e 0x3241a58779039a) (w 0x220227bc12509fa 0x13dc43a8121187e 0xa0c52c839506ba 0x14cc29b841d086a)))) (q (q (q (w 0x2bd40fd837d02d2 0x2bf440584bb07a6 0x28fc16e8019019e 0x22b200cc63f0552) (w 0x25b431d801905b6 0x18ec31f887d14d6 0x152461c40198032 0x15240cb8378819f)) (q (w 0x1d7a090c1d3052a 0x1dea0fdc0b50182 0x1d8a1bcc0b50182 0x6b40cd83d3816e) (w 0xbf441544f793da 0x2022284ca131096 0x15de16d857585be 0x1d921e8c42f07a1))) (q (q (w 0xb6c432457b8182 0x1c9637587648e2f 0x22ca43ec4e71411 0x31c51149638e2e) (w 0x270e063876692d3 0x169c32549c5816e 0x74c0788b309427 0x1f9250ec96304aa)) (q (w 0x4244254a3f8622 0x2b5e01c8c3494d7 0x301a576c3cd0fe5 0xa7417782c304b2) (w 0x26f64de8b3084b3 0x2c960d9819f0f01 0x2d5e5eb8c170591 0x1d7a1f4c3cd07d1))))) (q (q (q (q (w 0x1d8a5b1c0b7018e 0x301e05b8b81818e 0x305e0cb81a70ebd 0x307e0cb81a70ec5) (w 0x11ec0fe894f1609 0x65c0d38766960b 0x1a3436481c2985b 0x30d60638780985f)) (q (w 0x30e60cb81a70f01 0x1fea61ec1cf03ed 0x1f9a188c85b0622 0x1cfa627c2ff05f6) (w 0x1c5c5f28c51818e 0x38c25e89bf07b2 0x24b45f5884698a7 0x9dc13f808898ab))) (q (q (w 0x1cfa62bc19503ee 0x316606080b5137e 0x131262dc7690a3d 0x249c32e4c5d8196) (w 0x3186328858b18bf 0x1cfc27381cb1609 0x30c0638bbf100a 0x1644848457016e)) (q (w 0x31244328c5d0982 0x245448e84a10d0e 0x287412a88b318a6 0x2c162ef8846943b) (w 0x314e31b8ba714e1 0x2c8a62ec32f0561 0x29aa2c9c53d0b26 0x253c6044a6b85fe)))) (q (q (q (w 0x3196195884498c7 0x122a633c0c70741 0x2844e0448b88aa 0x273c59780db01f6) (w 0x27f41fd83f90782 0x15c2634c0590b72 0x16e41fc497992f2 0x27ba635c059077a)) (q (w 0x31b60e985b5145a 0x30ca637c0c90ecd 0xa843c04c338172 0x30d64df8c3498e3) (w 0x38c58689bf18cd 0x31ce35c878c98cf 0x126263ac0db0e7d 0x31d2604c0e31812))) (q (q (w 0x74c0858b310242 0x30c432410b9252 0x1e1c51281fc8243 0x11ec39f894f0396) (w 0x319c48a8457018e 0x139c25788b30d0e 0x2efc48e8121100a 0x219412a8a1d016e)) (q (w 0x282448a4c679892 0x192c3c3894f1812 0x238c08584af0b36 0x319c026805300b2) (w 0xa54090880509ce 0x1a1c12a8c4910ca 0x22cc48e87e1143a 0xd34541410b9212)))))))) (q (q (q (q (q (q (q (w 0x42c065896284ab 0x6cc0cf87368217 0x1c9c31388fc8fc3 0x4c00586028e4f) (w 0x16040ba81da91fb 0xb5c43441db8b0a 0x282660d896385be 0x287614b81af0561)) (q (w 0x27e62d9854513f1 0x281a604c4f91825 0x31c39b4a078336 0xa944aa4c13816e) (w 0x4ee09d811092ab 0x15a260dc4ad14f5 0xc0441743c18782 0x4ec17a4569908a))) (q (q (w 0x2e4637413b85de 0xd1405d8b169893 0x69c3bc4b178fd2 0x1fa458b80bb032e) (w 0x31c05b8778962f 0xe12633c32f136a 0x1bde1398a7b0dee 0x301a637c9b51389)) (q (w 0x10fc4194c75936a 0x118a419c5a10bbe 0x16d42b244638d2a 0x31de2d285c28d2b) (w 0x25da63cc0b70f01 0x2dc6284c7b8192 0x201263fc9b518fb 0x17744964c818186)))) (q (q (q (w 0x321616a88829907 0x462085c8b30216 0x1bfc02342218442 0x3226354871c990f) (w 0x15ba645c5f11145 0xa545af4c8d8492 0x324614d8734991f 0x324e0d38197002d)) (q (w 0x2a62066c0cd0ef5 0xa5c62e4a998342 0x336066880298bb 0x44264ac2951305) (w 0xbbc06f817d0822 0x31c16282c305e2 0x32545eb82950186 0x6b40cd873682fb))) (q (q (w 0x69c39a419b900e 0x66e0cd81a1032e 0x20020d6c32f18c9 0x6a43f04c658bc6) (w 0x1f8c0d3874c8fc3 0x326616d8764992f 0x197236bc5910dad 0x2a845704c9b89be)) (q (w 0x115c25285069543 0xe641ce856c993b 0x67c0d98016873b 0x3286258864a993f) (w 0xe12651c0c30ffd 0x51618a814504e2 0x1f82652c1970ef5 0x3042653cc5d016e))))) (q (q (q (q (w 0x2c9e1d585dd164e 0x1e424b4c54912d1 0x2d42bd4a839506 0x32a61398b528af7) (w 0x220260cc9631831 0xb5443b4cab85aa 0x32be16a886e995b 0x66a658c0e101f5)) (q (w 0xdf460c4cb3816e 0x2c9e2d08b269833 0x33265ac9f10791 0x23f205dc8030176) (w 0x17d2066c83515fe 0x2a643fd48fd842a 0x2cd43f24a99907a 0x35c5704aff8186))) (q (q (w 0x13bc02f811c996f 0xec0748088823b 0x1044321811081d3 0x2f5c62e80c702ee) (w 0xcbc5de82ef192a 0x7da277c0c3053a 0x15144fb464380a6 0x247c55e8c2893ef)) (q (w 0xa5456d4abd8b16 0x2ef619c89b495b7 0x15ea604c4fd1811 0x151c0ce4cb98186) (w 0x2a2e14f8a8a833b 0x281a5cbc5b5172d 0x44c5354a078656 0x2a263208a8894d7)))) (q (q (q (w 0xf4250ec32b1439 0x190464e43d1806e 0x1a562a28694993b 0x1ca236bc6410dad) (w 0x3c62b4729897a 0x2f9e0d58be698af 0x77a2e6c6530b99 0x16d462341df8b22)) (q (w 0x194e0028c308b23 0x55a286c6790a19 0x1a2437b41578976 0x2b0e3118ac28def) (w 0x1ca2535c37d14d5 0x128c43e47298b6e 0x17362ea85cc90fb 0x2b0a0efc64103bd))) (q (q (w 0x32cc4f645d588ae 0x30c3f149ed852a 0x27de2da89f69587 0x1ac2618cc671091) (w 0x4243f346b188b2 0x319e4da874c988f 0x204a659cad707e9 0x545114cbb9346)) (q (w 0x1b3c3b84cbd8016 0xdc01a85708ee3 0x32960d38ca4806f 0x2752017c02f073d) (w 0x15b263dc5b918f6 0xa8c31c4cbf8a86 0x34c05f87809983 0x17a42ed8406817f)))))) (q (q (q (q (q (w 0xcb419587e48bb7 0x1f9c198882a865b 0xa54534432d865a 0x31722f4c88f0663) (w 0x26d406187eb192e 0x12ac3254c97816e 0xd1463a4cc38b4a 0x2d565aa8562998b)) (q (w 0x28aa08bc11708f5 0x326a2b4c569062e 0x13b421c4a2b8c9e 0x193c26f86b08873) (w 0x21b643688ce8d63 0x1f3645e87cd131d 0x23a245ec5e31231 0x1f3264dc42f16b6))) (q (q (w 0x140448d47cd91d2 0x4c65e45019006 0x116622c847a997b 0x182265ec7c11979) (w 0x1c34654425d84ba 0x33262cf8cc78f1a 0x27c64f885eb13f5 0xac2665c1a10561)) (q (w 0xa546654ccd8336 0x333e10881829997 0xdb41614cd18a8e 0x335609b837699a7) (w 0xa36146828f10cd 0xfd2537c18d14dd 0x33266bc3fd086e 0x1822066c8350be2)))) (q (q (q (w 0x2fb42b845f18ad6 0xc6418087ea8c13 0xc5418787e697db 0x336451f882a99b3) (w 0x1f8c64787e4947f 0x20bc647880c99b3 0x32a45f7861699b7 0x6345fc4bef84e6)) (q (w 0x6640fc4bf98bca 0x337e25a853299bb 0x48a670c5dd1205 0x141457441238542) (w 0x123a569c66315a6 0x147a671c3990736 0xb0a5e2c433178a 0x166c2b84ce5852a))) (q (q (w 0x42a673c63d079a 0x2782674c1671886 0xe82583c677160e 0x33ae526819f0366) (w 0x1974330865116fd 0x210232ec64b1282 0x22125bfc5d71706 0x15a445888310616)) (q (w 0x6cc0cf83a28ad3 0x21e416a88a89707 0x30ee0e88c3a99db 0x203a2e0c5c10b09) (w 0x33be45588310316 0x315a52dc5e514b5 0x19e462f4cf18396 0x16a45914cf389d6))))) (q (q (q (q (w 0x27264e48b888b53 0x147225ac4b516b1 0x1bf602386fd0df6 0x22a22fac40d0be9) (w 0x1a0c458866709fa 0x33d60658ab696b3 0x14143c44cf7901e 0xbd4119866b09f2)) (q (w 0x2b405e89510212 0xac0ca87670156 0x1fb2055c0cb109a 0x20c44b7831b1312) (w 0x33dc065884d0156 0x22143d488b28157 0x1d644b882ab051e 0x2f616888691046))) (q (q (w 0x199a119c7a90c15 0x23bc55a88b10906 0x30541318233110a 0x22b45408bad01c6) (w 0x177c1688869017a 0x19dc5ac40bd9156 0x5dc0bd8179017a 0xac0c281b902ea)) (q (w 0x2ac67b80cb109a 0x2e43b340ab9062 0xac0558199017b 0x65405e40ab99ee) (w 0x22bc0158cf70156 0x2f601580bc8157 0x2aec165836d0271 0x4406283471166)))) (q (q (q (w 0x5dc0bd8179109a 0x32c05e8175032a 0x32c42689350156 0x2f62fd8cbe8157) (w 0x4e633084e90e25 0x19ba0dccab90c95 0x2d0a119c2ef04ba 0x255c37242cb8ad6)) (q (w 0x1bfc38d42f5929e 0x14161908660868f 0x275c32c46e58bc6 0x1e2659c865e8e37) (w 0x30523d4c65107e5 0xe820dbc1b702ea 0x16e46358a4b0332 0xee45ed48ad98f6))) (q (q (w 0x7464343bf877e 0x16a42f28bfc91df 0xe3c0b2840e8b53 0xd8c4c14951872a) (w 0x13ac33e86e492df 0x26261b183309307 0x126e23680dd0935 0xf22025c1ab0095)) (q (w 0xf02014c029084a 0x26fc61943c18b72 0x299a212c0e31616 0x16dc0fe4a678a8a) (w 0x30c4264b3980b2 0x255c5214b5985ba 0x16842a84a439372 0x62c52d4bdb8bba))))))) (q (q (q (q (q (q (w 0x254a52dc9571372 0x25ac32d4bfd8cee 0x190c5ea496b85d2 0x24a2321c29f0396) (w 0x26f416249299686 0x26f614a801101b6 0xfd25a1c3a70aad 0x321e0638c33996a)) (q (w 0x2dce18b85e516e5 0x2bba65fc4f115ed 0x33e61ca839106c2 0xe3a67dc1430a51) (w 0x27244614cfd84f2 0xac431a8cba9393 0x302e14b8c0a9977 0x1962204c30b0811))) (q (q (w 0x303226dc64f09b6 0x72c66e4cff8bba 0x2f0e0268bc299bb 0x3406193835706f5) (w 0xd5c14e8b3705dd 0x2dc62f18b709a07 0xe541c88281081d 0x263625e898c9a0b)) (q (w 0x31aa67dc4e719f5 0x3d44e34c6b8982 0x6644e840f59886 0xed400e82aa93a3) (w 0x277e27289de876b 0x341e1ab829d05dd 0x38c4c689c71885 0x19442044d0980b2)))) (q (q (q (w 0xe44141840e9a17 0x254a686c32912a2 0x16ac6504d0f8eaa 0x344e33b87d89a23) (w 0x1cfa68ac637093d 0x286c3b34d1792da 0x1e0434187d89437 0xb1c14a8c989a33)) (q (w 0x1d9c3dc803d0076 0x3266007800d000a 0x326439f836317ad 0x1ee40078005001a) (w 0x2f5e2788c5e8f73 0x1f663eb859f0fb1 0x5a43b184af0f01 0x24cc3da80fb0196))) (q (q (w 0x1401d800d05a2 0x1ee41598039001e 0xb443da49338942 0x346e06587b91933) (w 0x1ee24cbcaf7132d 0x253c4cb49319262 0x265e01f803b0f0e 0x7f43f089751851)) (q (w 0x192c16b858b0f5a 0x5743a684e7132e 0xe401d893101f6 0x1ee431f803f007a) (w 0x346c3b187811266 0x3264007800d000a 0x2abc3a649978f72 0xce419b87bb0fba))))) (q (q (q (q (w 0x3c002800d0646 0x135c4cc87dc9a3b 0x34860078cb89a3f 0x3c3a687b905a2) (w 0x1f62691c005001a 0x342c581fd0fc2 0xb443da803d0072 0xe63dc82d70f5a)) (q (w 0x192c3c3894f1351 0x24cc3dc863f0072 0x346c3b187811a46 0xf6007800d000a) (w 0x1f5c53e8637159d 0x1d8c25e87c30756 0x1400687811a3a 0x2bdc3e747c3801e))) (q (q (w 0x1e1c4a789570f86 0xe43da87ad0c96 0xf449882d105ae 0x346c3b18d2309ce) (w 0x140068781132e 0x24cc3dc863f001e 0x11ec65f8d1e807b 0x192a3d6c4571266)) (q (w 0x24cc3dc863f0072 0x1eb4690874c8073 0x3401c8787129e 0x24c4154800f000a) (w 0x1f3c25d849c8073 0xf401f803b0072 0xe4065899c8073 0xe603d80830102)))) (q (q (q (w 0x326201dc4df08b1 0x1f7201cc7b90072 0x266464c403d9a26 0x140068a1b0f72) (w 0x1f0201fc039001e 0xfc68c84f509fe 0xe40078005001a 0x11e2002c039007a)) (q (w 0x19f4272835b0e4e 0x16fa006c3ab095a 0x15ac1ec400f8ad6 0xf62b585ba8073) (w 0xf6a01fc56b0b79 0x1514494407b8ad6 0x20e2be89288103 0x181a1adc56b123d))) (q (q (w 0x160449443d98ad6 0x12762c2892887b7 0x24a22a2c5831251 0x15ac0f0457d8b12) (w 0x7762b581dc83c3 0x24a2209c56b0825 0x16dc49445818b66 0x16162da89288b07)) (q (w 0x24a20e9c1d31251 0x181449445498a92 0x15e62bc89288b13 0x24a21eac3d51251) (w 0x73449441d783ae 0x15fe2bf8928839b 0x24a20e8c1d11251 0x297449441d983b2)))))) (q (q (q (q (q (w 0x16d652689288b67 0x24a22dbcab51251 0x231449445bb9602 0x16fe4f489288b7b) (w 0x24a2302ca471251 0x2c6c494460793de 0x1eb64fd89288e4f 0x2d223a9c7531251)) (q (w 0x2e4449447b58ad6 0x1f0651689288f73 0x24a23e1cb3d1251 0x144c49447cf93c6) (w 0x1f5e54589288a27 0x24a23eccc151251 0xf1449445918b22 0x1f765b68928878b))) (q (q (w 0x24a2394c7291251 0x2e5c49440cf819e 0x247e6158928918b 0x24a238ac7151251) (w 0x309c4944931976e 0x25f64be89289267 0x24a24cbcb851251 0x3114494499d986e)) (q (w 0x27a65d6892893c7 0x24a24f7c9f91251 0x31b449441db83b6 0x9662b5825893f3) (w 0x24a234ac6951251 0x2fdc49449f793ee 0x286e540892893f7 0x24a2516cbc91251)))) (q (q (q (w 0x27c4494496992d2 0x291e675892893e3 0x24a2526cb391251 0x15ac11945c18b82) (w 0x297653389288467 0x24a20dbc1b71251 0x15ac12e49299876 0x26f62b589bc84bb)) (q (w 0x344212bc56b04ad 0x18b438d456b8cee 0xeac2ee800d0c52 0x36272867d0b42) (w 0x288a38dc26f0c2d 0x2412533c00515b6 0x13f425a4a8199c2 0x218414a887e896b))) (q (q (w 0x2eaa545c0190c7e 0x22255acc5301c6 0x144bb4089800a 0x103e002840e92ef) (w 0x1e624aec00512b9 0x144874799800a 0x28160028a04921f 0x283a1b8c00506e1)) (q (w 0x1435b4a0f800a 0x19600280648d6f 0x102a3e9c0050fa5 0x141d1440b800a) (w 0x273e00289ce8747 0xe92208c0050821 0x141cf43a5800a 0x2a1e0028a86873f))))) (q (q (q (q (w 0x4323e2c0050f89 0x14500410d800a 0x288e0028a229403 0x266a302c0050c09) (w 0x14463499b800a 0x2b3e0028b2e918f 0x26ba564c0051591 0x1457549af800a)) (q (w 0x2bbe0028aee95d7 0x310a1e2c0050789 0x144f14b01800a 0x2c6e0028c6893c7) (w 0x1d6a4b4c00512d1 0x144a8475b800a 0x22b600288ac92a3 0xefa017c005005d))) (q (q (w 0x145c143bf800a 0x2ce60028ce8965f 0x2b7259ec00518f5 0x146824add800a) (w 0x3d600280f49693 0x34325b6c0051a11 0x1467c4b83800a 0x834034813a800b)) (q (w 0xa0c4a240698022 0x83605b80168277 0x5545434b85818e 0x2225a4cb4912a2) (w 0xe441298135013e 0x6ec3738aa4826b 0x2e464b6892c954b 0x1c7c5394b9790fe)))) (q (q (q (w 0x1c7e1e6864115c2 0x1e6a5d6c3050555 0x74c526479b8be2 0x1b145b6876c976f) (w 0x2fde58483929793 0xbc260ac32912a1 0xa7c31c42f1881e 0x2c0407d4c278a92)) (q (w 0x14544b6891c9857 0x130445645159152 0x30de584890e915b 0x8e228ac2db0a29) (w 0x31c63c4c3b8426 0x311628a885d1887 0x246c28a885d177a 0x1454061885c98d3))) (q (q (w 0x21744da8c4498db 0xa546764c798a2a 0x31ee28a885d18d2 0x93a64ccc6919d9) (w 0xf340e382090bfa 0x236c36587110d66 0xfd439d87390e7a 0x10640a083a7076e)) (q (w 0x2b841c284d11356 0x6ec37c894f14c6 0x1e143c8878712fe 0x285431e84570c96) (w 0x242c36284371232 0x3c413380a30b16 0x26c1a680d701c6 0x26fc321808b00a6)))))))))) (q (q (q (q (q (q (w 0xacc0e58bd50dc2 0x24040b6891d1932 0x31ec06380cb0f02 0x1f4446088eb016e) (w 0x1ff463488a903c6 0xcbc44882f918da 0x246c63c8343107e 0x192a0e3c51510ba)) (q (w 0x93e34282731506 0x21740e382af18f1 0x1db448041c78a2a 0x207a1dbc0cb00b2) (w 0x71e0e385fd85be 0x126a3e8c0810c71 0x26cc6224a1587aa 0x246c28a885d0672))) (q (q (w 0x2a0e10a8b5094c7 0x145442e8b518672 0x71c4548a631236 0x20fc2288c44838f) (w 0x246c28a885d038e 0xa6414d8780838f 0x298e2788b9e9237 0x19bc0bb822f0a21)) (q (w 0x29541ae8c0b071e 0x14465148392845f 0x147a183c3071285 0x1641e24a29849a) (w 0x247252ac583078b 0x145442e829511f2 0x115c45e8a94973f 0x32c48086c509e2)))) (q (q (q (w 0x38c485851510ba 0x31b43fe8321173e 0x181245ec83f038e 0x340c6694a9582ca) (w 0x1944448891d0646 0x217414a81c7117a 0x14c10048bd8a2a 0x42c5658890973f)) (q (w 0x22f40e3861f0ca2 0x22f416f88a89597 0x30c1a44c45903e 0x31140e58c4298d3) (w 0x1b12622c51510ba 0x1e744bf864b0196 0x26c48c858b0812 0x22a445a883f1872))) (q (q (w 0x2b2c0e38657117a 0x283c669889101b6 0x38c485863d0586 0x217414a8c45058e) (w 0x22f445485fd0a2a 0x30c3fe45fd923a 0x217441f81c70642 0x288433048bd8a2a)) (q (w 0xc8c4a84a21838e 0x1ea614887a89597 0x15aa622c5b90d39 0x194433b84091282) (w 0x12044ee8a208813 0x22f446d876d0756 0x240406187fd09e2 0x179428a885d0196))))) (q (q (q (q (w 0x19d23b6c1c7107e 0xc8c1ae8c0b04ba 0xa44328863284bb 0x154423a825d1122) (w 0x167c32588870a7a 0x25fc16a88a90c7e 0x19843ce85fd10f2 0x179427889190cee)) (q (w 0x32c48088bd107e 0x145442e80c30ffa 0x293212ec91d038e 0x30e412e8941839a) (w 0x21e43b682d7103e 0x31c05b87810bfa 0x159212ec51510ba 0x16042de80150846))) (q (q (w 0x15ac48588db159a 0x1e74371897f197e 0x20fc2f186770cc2 0x22f42fe88790c7e) (w 0x30c3fe84f11236 0x2c940e380cb1202 0x1e0412e89170a8e 0x145442e80c7016e)) (q (w 0x32c4577476d9232 0x1642dc82010716 0xb5c67689b3103e 0x278448588db0942) (w 0x1b8c4bf8cbf0ad6 0x178c33b86610f3a 0x245c592876d1232 0x1e0448084f104ba)))) (q (q (q (w 0x31c05b80cb0ffa 0x21e431f88bd0186 0x145442e883f0bfa 0x75c0c1425d838e) (w 0x189c5c9864a8a2b 0xd1c22245fd8c3e 0x2a7a023c415008e 0xa8416c434783ae)) (q (w 0x8f6109823c85b3 0xa5420ac0e31459 0x18fc42e890b10f2 0x1db600c863b0c7a) (w 0xfa241fc0db1395 0x236c2cd890b1272 0xa741b6823287d3 0xc9413e89508467))) (q (q (w 0x16941e288da917b 0xe3a510c58b0b1e 0x21e2592c27d066a 0xb6c16888a91792) (w 0x3243c04bc988e6 0x16405c825d19e2 0x302c0aa8b8c9817 0x21e4212893900b2)) (q (w 0x240416d82d11152 0x30d249cc4a11792 0x2dc06586c501c6 0x72458083948d8b) (w 0x269c06380b70f02 0x1b14676827d066a 0x24e442e825d076e 0x1e1c2b58918876f)))))) (q (q (q (q (w 0x71c1d58481129e 0x19dc67f89e08d8b 0x236c28b85831232 0x13c454289170d8a) (w 0x32c06389011236 0x33b442e827d0342 0x71c43c82d10eda 0x2242362c3b704ba)) (q (w 0xc7c186885d02fa 0x246e36281c705f2 0x1944448832512a1 0x24741b1891b17fa) (w 0x19dc325878712ae 0x97413e8a211232 0x1db40e386c5076e 0x192c27887229273))) (q (q (w 0x80405f858b1202 0x1f413f805319e2 0x21740d0829517aa 0x42c16d8319116a) (w 0xedc12e86571152 0x2fe3b681c70d8a 0x2c040e78a65138d 0x7dc3068b4a916b)) (q (w 0xfa41e6804107ce 0x1bfc21283b51216 0x174c2e7871314ba 0x25c44ab870f0cb6) (w 0x1e3c27984e30dce 0x317c3c287910f0e 0x2cf446d85ab0c96 0x1944147875b1202)))) (q (w 0x19dc42e88bd1122 0x190c48d89191886 0xedc47588c106c6 0x22d41be876d038e) (w 0x9f449c8917034a 0x247436280bf04ba 0x83 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14942159955973048942596),(2,869298094457823392),(5,14631403653),(6,4612194980717128228937),(7,128106527785063),(9,14631403667),(10,14631403683),(11,89070240825456),(12,974901),(17,8560320698772056490117),(20,125358554259597),(23,108312969625746),(24,1188989885118226436),(25,1252047977422446610),(27,13208400238713586335751),(28,13423403111),(29,1531292598890332245),(30,128108407095399),(31,128108406833255),(32,123156644495389),(34,1188972292932182020),(35,29017319088586640263872516),(37,8560320680630114459781),(40,8449545644995675234437),(50,435807185773686822540839223349),(52,8043627195683594150051),(60,14942214005766452543494),(61,14362927207),(64,15369789542),(65,124807925784678),(67,846779546229547167),(68,11678236816),(71,111225898279994892218408969),(74,1062181872851422762905601449992),(77,1044928033423917201),(78,1044950023857815697),(85,117110874611776),(93,1135006622772330524),(94,108203214796076295335501894),(102,9335119974268909715500),(103,1044943977483362406),(108,12396716473473078755344),(114,869295345074593936),(116,968374536876777616),(117,65289890285401574774816913),(122,977387234293784737),(132,864793393506000949),(133,139653010686070),(134,986391133604241540),(139,102761941677051503249170459),(141,3166831055063687135480226230592248869797625862),(142,85836869485941361704411162),(144,17046937652),(145,118210252169363),(147,125355600773225),(149,106390194929469984315006999),(153,8154415749262129758261),(154,7121298999747059966103),(156,539070410129024256552091744578518364209212),(157,7674714822310727131276),(162,96718788228421267281387537),(165,871548476862218111511356252177),(167,3383611),(171,1139534415212691606),(173,1135012122008674428),(176,1837520880809984030),(183,13134568226422339821604),(190,855787295844262069),(191,14094229667),(195,13134568226422339739683),(200,8449410519962276364451),(205,815242252061605928),(206,1031441426414936227),(214,851283146057941036),(216,8707894651364685750405),(218,65893984251321865720864930),(219,4827778054639216519737397866684518),(220,1661898639163588696),(221,3383639),(224,108203030288100962167349295),(225,10846928735012546469922),(226,10847144907794660253730),(230,92919941062758),(232,96218610196582),(233,100616656707686),(235,100616522457190),(236,100617059360870),(237,70126036357782601903415398),(238,783718705347706983),(239,32644797613785568709779494),(240,819750800901554279),(253,117658617094230),(262,99516675031152),(265,12483649703),(272,703182887756510484755759996954),(279,1148524020469555381),(281,1148521271623344231),(286,71333486338787194642399372),(288,17047224361),(290,89464606297067124970258440),(295,2393604139115093835673298943713312),(296,102266461061291),(298,130873267206016255668912160),(299,16040468583),(300,7010609527556194762855),(302,15033794656),(323,70124781871093701105991844),(324,14430150854),(326,102266795630643),(350,968382783818195111),(352,855784545857069206),(357,2089063),(359,118211594469559),(364,12282282131),(376,7121289991998116413584),(378,126035239624308497970798652),(379,14020102025498287956028),(387,14020102025498287628341),(392,7896017197248293642301),(406,851283137400242204),(408,118210252169397),(419,9408708772937415811174),(429,15301681255),(436,102816619552937),(440,140200551866512),(444,138549338022012),(445,869299194305052829),(462,13208400242012188368963),(463,108312768168068),(464,109412279795844),(465,116009349562500),(466,124805442584708),(477,8560320698774472695972),(479,119861063262405),(480,8707894637617837539461),(482,8560194579841487806566),(483,954875284611965060),(484,1026937276964839556),(487,179226167279687),(488,3763460089245669244944),(489,954862637677576276),(490,118210990497894),(491,14362935495),(492,17047609447),(493,1071984269831225446),(502,117660629778485),(505,15237560108916392214578),(515,15053020595190753755202),(516,37783285803512049200226349),(517,112710814679172),(519,106115691405456),(520,120407396073604),(521,100067035111527),(522,968374537145360486),(523,1531272257522507853),(524,1531272257522516045),(530,118211795673257),(538,114912656949392),(539,128107467563177),(540,114852675792884722775466044),(545,871548477452536442068228349969),(546,12396644407632368042000),(547,12396716465226405969936),(548,1576312102422495262),(551,123159329734856),(552,139100369035427),(553,123159329734800),(556,1531274456948473941),(558,103367511445551387431854150),(561,1825629815405912092242252031639556),(565,16912490561),(568,981902380739747986),(575,954862088123285650),(581,103370942634526338850676806),(582,103367511432038939215175702),(589,118761685827731),(590,1044959371652808806),(602,1139534415213011140),(616,124834135071056535090585629),(618,990912328639078547),(621,14020102025498287939675),(631,1139515171880231093),(635,9335007363935784771668),(640,9298154421375527026716),(642,114852675792881974465896477),(643,846786653983331405525146026057),(644,837768498280669245),(645,9335083925671353172021),(646,37783433399995283477897301),(648,77076142299423560250425488),(649,972895730502123622),(650,68311061118291729234288742),(651,1044945626281091236),(654,1648378493627318318),(655,1648379043718709294),(674,1071984269830963302),(676,15235047526),(678,15301681193),(692,1135012671697289277),(693,13872514558261774164041),(698,98967321321524),(699,12080971841),(700,131407277252710),(701,98966919422004),(702,1071980969417031782),(703,131404995551334),(704,128108474212454),(705,128106594902118),(706,128108473950310),(707,140200283398255),(708,140203772993638),(712,1031424931324412006),(713,13134644787066249257001),(724,2535603288355037357259617449910313),(727,316946805938140662435689111593),(729,1031442525658071142),(730,1031441426146426982),(731,115460667629670),(733,1071984266945257574),(734,1062975419631042662),(735,1062975419899781222),(736,68917110547183968076480614),(737,13134581738870691110980),(739,124826092412250233525387314),(742,126941380505638513257439277),(744,13134590746069945851940),(745,14020102025498623565884),(746,267897727131297793740453417331652345778334388377927684),(747,14020102025498220863548),(749,123315045777652445849600045),(752,574462213420050001635780624547),(756,7010600518157781876794),(760,16040444007),(762,130307430506668),(766,38690164613156207279669284),(768,1031434827734524070),(769,900808995714924616),(770,869295345343004774),(771,8560113501852780265574),(772,3992296213108250974287000341677700788001488934),(773,17047609518),(777,21436195036172093023793642868339974214),(786,6653284013773808845578436851597316),(792,1387154318989631524),(793,15532708014095745040434),(801,9408663733092046110883),(802,931038508663427117728634961956),(809,7969853720291227910277),(814,37886770833946445341073338469815353404),(837,7121222428107295973521),(838,14499438098204019703812),(839,14647012050793696116740),(840,3383607),(841,14610172612439680614406),(842,1031432078150107238),(843,15089787958356128956422),(844,37782916796574630708518941),(845,1531289300422557781),(846,8560320698774203957381),(847,1076487866035806344),(848,3547421),(851,3318025),(852,3350793),(853,3350797),(854,4103511359879034376755541690397597659153285136),(855,14462598659850004201478),(856,15827869416879370706970),(857,14794640053176776130566),(858,124826092376219787239112746),(859,12819243169),(860,3481929),(861,3252503),(863,3416349),(864,108203214782563847118823462),(867,3350821),(869,3252519),(871,3350823),(872,3547433),(873,2596457951153199170125421045161996),(874,3547437),(875,3800484190580992712742),(876,3350833),(878,3088693),(879,37783433399998032055640149),(880,104465886945443),(881,3449173),(882,114852675792884723244965917),(883,3383655),(885,779215655408902277),(887,89070240825423),(891,18777313062001057206856292859377983520),(892,3547457),(893,3187055),(894,2251609940124371713167009396408324),(897,99139259480963673854910532),(901,3449161),(902,3481969),(903,3514697),(904,14499618272979467206722),(906,855784545856962662),(907,17047126081),(909,911162558709727166457323036713),(911,267426182052135883570458206230),(913,113945981428162206223736892),(914,445710706420182415197703643188),(915,69218936178212807294337126),(916,968384433957970022),(918,933445479859504793384852684860),(920,3318111),(922,774708206148550700),(923,756693807639068712),(927,139648849559684),(928,1026909785281298532),(930,316941969976567254491014373405),(933,3514721),(934,729668911339962396),(936,3088741),(937,8781695138458540515430),(938,3121509),(941,3914933431841384546748081767972917),(943,963859390498111574),(945,954852191243370580),(946,810737003167514676),(947,864780198695960640),(952,3006759),(956,819744202422255670),(957,1134996176338190460),(958,2292179711696774761222180664901661),(959,2596457951153826530584904748990514),(960,1008895386771816544),(961,37783433399998032055566396),(964,2535603293493341052535310234648626),(965,119860996178004),(969,8032775076166156777010240961347613),(970,139102986395829),(972,131403519107230),(973,1148520721599021159),(978,62870636635070970534658181),(979,386269332112014665571836854288),(980,124826203092707527279206455),(982,1062977070777794662),(984,13134617770966043172905),(986,17114341479),(988,140200685985894),(989,837758600931737658),(991,1144006124372000887),(992,8449369985366539518054),(993,1031433177661751398),(994,120409074065540),(995,968378385771675807),(997,7121298999746791547040),(998,529870376669163829950157144080),(999,968389382095954022),(1000,125908175700070),(1001,869297544702042272),(1002,564532698138107373520033136656),(1003,104465886896230),(1004,8781668110260619231334),(1006,1044935730206384230),(1008,1031423831544315944),(1016,797232803100295327),(1018,76770700660638330011238416),(1019,119860458913820),(1033,70126147164364328548991108),(1036,119860459012136),(1041,1603340847884836900),(1049,911162558709686628011282538541),(1052,119860459044908),(1055,140200283398291),(1064,12752158772),(1067,119860459110452),(1078,855786745685557292),(1081,119860459126838),(1086,1531277205459083293),(1091,3449189),(1102,99516675235924),(1105,119860459208768),(1110,8449626716386238996626),(1114,7121267467952061710497),(1115,2292174757820739162940200003551238),(1117,107598567396306946577735716),(1119,103366241132707),(1121,107598567364772951415431204),(1122,1031432078418583654),(1123,869298094457856160),(1125,9335119980317432512564),(1127,12752093228),(1129,7464243680950011142623852033867809),(1139,138553096503420),(1143,14647093138680357363749),(1144,1612414575914582095),(1146,14631403632),(1148,1148524020133937302),(1150,130307430383661),(1159,855784546461098128),(1167,8449568167940607778918),(1171,1715941834692034648),(1172,9408857408767146664038),(1176,8560113507351143981158),(1177,1031424931995656294),(1178,105564391079989),(1179,1044952225028817029),(1181,871548476862213607912668135453),(1182,139102919499930),(1183,1693422186348159063),(1184,905316444841205862),(1185,14020102025498287636539),(1186,7674638261117061832844),(1187,139104060186805),(1188,139104060448981),(1189,2150158270771006118228631549427716),(1190,864796144299327633),(1191,3416405),(1193,114852675792889672457035836),(1194,124259512311955),(1195,3416445),(1196,3514709),(1197,1531332181107581010),(1198,123708011561121),(1199,17114259615),(1200,871548477895258300936769241117),(1201,12886392873),(1202,1148524020133920928),(1203,14020102025496744124445),(1204,1022416633161990246),(1205,2596457951153457433556250242990106),(1206,17114341559),(1207,1148524020133937299),(1208,3547445),(1209,14430150839),(1210,574473094970082794893887996036),(1211,125909316837508),(1212,113945612398711187842842662),(1213,113945612425733335698653222),(1214,1071982616738316390),(1215,3449209),(1216,871548476862227118711416299549),(1217,14020088508101597437981),(1218,3121521),(1219,2596388618048186536255428714168388),(1220,1148536115432972469),(1221,125908175700131),(1222,968384433085481096),(1223,2150158270771006118235229424582662),(1224,4103511359879034376757658085426249045511487494),(1225,7121289982101303779472),(1226,756693254527254568),(1227,118210990366822),(1228,139102986444981),(1229,1148524019999678624),(1230,1148518522239975526),(1231,8412530542063915925548),(1232,108203214751036998446268454),(1233,1044961022799282309),(1234,797230050293841964),(1235,7121258459103539544200),(1236,1531277205324726301),(1237,186922815889476),(1238,139103590424749),(1239,17114341520),(1240,17114341563),(1241,125906699329699),(1242,103366241099939),(1243,574473093641755076055350182020),(1244,3416421),(1245,103366375415972),(1246,824258248886607975),(1247,100616656674966),(1248,824256599149428880),(1249,864790645130281024),(1250,105565264298048),(1251,869295345141883030),(1252,34155881038276065239605284),(1253,140200283398294),(1254,2109620692289638907222691686940680),(1255,70125667436400930001584260),(1256,8449433041259149418632),(1257,6494042136800291741832),(1258,8560320698775009566884),(1259,14056905430107817787460),(1260,104465886789779),(1261,14228635732),(1262,3121493),(1263,114852675792875926682304571),(1264,1693423836219629656),(1265,869295345276100710),(1266,98964704075828),(1267,1873567821650002008),(1268,100616253915238),(1269,10805829728),(1270,9334876759546254426152),(1271,9335083936124767674470),(1272,1139538264443166822),(1273,140200014921887),(1274,1531277205727543381),(1275,1139536611417333862),(1276,8449433037409314996326),(1277,1031433178601300070),(1278,8560320675132556468360),(1279,869299194305044649),(1280,1139516820879155360),(1281,1531276106215915605),(1282,140200686117008),(1283,8707705475438841536675),(1284,12886393000),(1285,118210453528759),(1286,1044931881915932808),(1287,140200551833744),(1288,186922882998339),(1289,13872528069059850993705),(1290,972895730502099046),(1291,837755296960454709),(1292,1139532216055283766),(1293,855784546461098086),(1294,125906632220845),(1295,17046708349),(1297,97867407704196),(1298,1693481561586843736),(1299,1139514621720625180),(1300,1648379043718709311),(1301,14020102025497146990652),(1302,824256599686299750),(1303,8707908163813708046537),(1304,855787295844180131),(1305,1139534413736288425),(1306,88521222914112),(1307,99135754527523827993837585),(1308,13577380161131920351280),(1309,871548476862218113161630056479),(1310,1139514621720789020),(1311,810742501396193341),(1312,8449446548206787207213),(1313,1032479775680835256241600561188),(1314,990912329042010308),(1315,69218862391245859177250918),(1316,120411020517574),(1317,8560320698775009304709),(1318,905316444975431782),(1319,76473118411316372855619747),(1320,13909421561056970244156),(1321,102262970523709),(1322,905329640255856742),(1323,106115422920868),(1324,106115624149137),(1325,1032480683002389265717458739241),(1326,1062975417483559014),(1327,118209782366374),(1328,100067638698036),(1329,20771662145633012813227876524625338397),(1331,815240602794885174),(1332,118210252169394),(1333,837768491099987997),(1334,12544240887016878317597),(1335,881447464110546499220133027885),(1336,972895731106496695),(1337,13134568225872584286281),(1338,17046708289),(1339,17047142519),(1340,118209782268051),(1341,871543943390394556651951104032),(1342,1031427680909017257),(1343,316948317353701132848966860836),(1344,1026937271662518356),(1345,139103523274797),(1346,1031430429688086701),(1347,106114751766686),(1348,13208332683068834390054),(1349,12013461616),(1350,2596457948433374528592112544874544),(1351,2596457951153642108186760862728240),(1352,15532644956004581916740),(1353,1715922041469313106),(1354,869295345343144038),(1355,1031448570488528965),(1356,64684209872470991880683548),(1357,940937193274485744606053597269),(1358,12544348973408136634450),(1359,1148524020133961894),(1360,113945612326644796839477270),(1361,14020102025498287677499),(1362,8376927351593282970459234346778646),(1363,38690238463179047670816828),(1364,1010261835289832953431772905531),(1365,17046511657),(1366,138551351017513),(1367,14020102025497549430813),(1368,17047027777),(1369,1144013265761181725),(1370,972895729294401696),(1371,12886376489),(1372,3088753),(1373,105565330604085),(1374,1026921332166959209),(1375,13872528066311071924311),(1376,1062975419295498403),(1377,99517076930588),(1378,8560194570494699421841),(1379,138550679928885),(1380,140200686002345),(1381,106115422920880),(1382,124259512541362),(1383,108314177724548),(1384,13577380161132188991567),(1385,9335115467919564652724),(1386,1531274456747122755),(1387,110512596828297),(1388,911162558709718157058575507504),(1389,99517815881782),(1390,869298094457856157),(1391,125352715067437),(1392,103367511405016791560798230),(1393,13909421561056030588988),(1394,869298635421351964),(1395,111227706128470859347492968),(1396,981896881436541108),(1397,869295345276100774),(1398,7379400247656378327068),(1399,106114751733918),(1400,1026938369496260693),(1401,12215189557),(1402,14497276051),(1403,186923151450197),(1404,12214730805),(1405,864796144097034298),(1406,14362787959),(1407,842272647462354972),(1408,12953436321),(1409,12482723893),(1410,1144008870936289381),(1411,37783433377474535756595260),(1412,106115691372688),(1413,118211795796151),(1414,118761685827767),(1415,1031434827398979717),(1416,316950433490340241070950596668),(1417,13134563722822712401961),(1418,124259512262803),(1419,9334872255946358702108),(1420,1031423831543480348),(1421,8449581673792694313129),(1422,8265010643660253265948),(1423,2596457951153642090159166871412777),(1424,7221379650771543236788617971671108),(1425,107599010100150317097525289),(1426,869299193835266217),(1427,2596457951153642076651117640908836),(1428,2596457951153310035264936822022185),(1429,124830999246169991707115590),(1430,2596457951153642117196160751337520),(1431,1031440325292630162),(1432,100617462005910),(1433,7969930299079226622021),(1434,102816485318825),(1435,11544125607),(1436,1144009973669437558),(1437,1135009372893569078),(1439,9335083931726721204393),(1440,2190757759251544686370865824809028),(1441,13134969048988400787492),(1442,869298093518225553),(1443,869298093518200977),(1444,106115490078893),(1446,16980222140),(1447,1139541013154988204),(1448,1139536063003795501),(1449,911162558709727164258098479149),(1450,71335183677961896250147016),(1451,7010586999660775391376),(1452,105563652882473),(1453,103367511432038939215175750),(1454,117659959279767),(1455,1139510223473844393),(1456,123709823836320),(1457,117659892203606),(1458,869295345544568996),(1459,59155027327946957275708018381730652258),(1460,13171551798107648524348),(1461,38690238400132501983690840),(1462,968384433756758185),(1463,14020102025498287956060),(1464,2596457948433226900589728927948841),(1465,7708197101385844333972135791304749),(1466,1031449121452834983),(1467,107900466719733738002497604),(1468,20771662155537440301522509057554415676),(1469,108203214755541697383784486),(1470,1765463836863447070),(1471,114856365353376896194011196),(1472,954862637677690964),(1473,1139516821147558048),(1474,12148031600),(1475,126035239624317294332280917),(1476,1531279404482338889),(1477,118761685672086),(1478,972878135564689544),(1479,140203706032303),(1480,12953510000),(1481,13909331477518141374500),(1482,104465886920863),(1483,12952928310),(1484,119309293994150),(1485,792726454156722215),(1486,881516070650823149021779632196),(1487,1044931881915941009),(1488,13422633001),(1489,109962437926952),(1490,139103590686925),(1491,109413689352324),(1492,881506399244266231986502672420),(1493,118757994446981),(1494,11363460090923512528925),(1495,108203214796077944535818278),(1496,13134590746619634556964),(1497,13134644792563942072356),(1498,106115154280476),(1499,905324141758152806),(1500,864791745782644800),(1501,7822284272946888998961),(1502,1139516820744904867),(1503,1144013822497169554),(1504,815241700896677949),(1505,1044961019443880069),(1506,33854018603800831694340102),(1507,1135006073687089211),(1509,1044930232648343685),(1510,1139527816331051062),(1511,316950433490434824910536146980),(1512,1148518522240229545),(1513,7084252354570109820987),(1514,1148518522240180368),(1515,2596457951153826557604303691284509),(1516,34155954888289009623515181),(1517,107599010140682713744089156),(1518,125908712857797),(1519,139104060088493),(1520,107606942218118060183298121),(1521,100617260679327),(1522,118210789040275),(1523,1044961019846533253),(1524,1135037411917013169),(1525,13134590743870720876589),(1526,837755300987019325),(1527,7464550724837109141155108247576621),(1528,104466155495590),(1529,106115422937254),(1530,12544240882069076066377),(1531,869295345208918160),(1532,107599010095646715792498733),(1533,1837521430901375006),(1535,114852565058374337016070204),(1536,110620845065370569225388077),(1537,124825944748214654507376690),(1538,3800484190580992712740),(1539,116560380575828),(1540,139103053717600),(1542,113945981428171002585219157),(1543,14020102025499026227260),(1544,107599010140684363212816420),(1545,99517077930024),(1546,139101174456496),(1547,7896021708000048857174),(1548,12215189569),(1549,871543943390394555002683662368),(1550,105565331554472),(1551,7822234731705210650708),(1552,12886376616),(1553,138550680387708),(1554,12080513065),(1555,115461003173990),(1556,15302459497),(1557,972883634062278792),(1558,7084364968756828586048),(1559,1338772745269375909803418336673796),(1560,9334894774494251368500),(1561,5132014195671603366200473560350852),(1563,869295345343209616),(1565,56826376503411644545925260),(1566,6752301060730723270792),(1567,9335065932721710088372),(1568,9335034389382376636596),(1570,8449626709787021705349),(1571,7084387492801674715164),(1572,117110874587200),(1573,12886278197),(1574,968391030155264146),(1575,810733699196231739),(1576,139650124759186),(1577,972895729294401668),(1578,13135225789351465885749),(1579,6383334649110935617672),(1580,1144014922008731798),(1581,1765472634030342190),(1582,139100771754148),(1583,316950433490457343457825062972),(1584,576918748545432370003441057851),(1585,1878117049264963669),(1586,702630268661768220),(1587,56826192004436362800431132),(1588,9298023808194401706156),(1589,1031441426146705577),(1591,864794494696235072),(1592,8264965602170851328096),(1593,3088713),(1594,954866487243645012),(1595,13134581738870489555012),(1598,17047134370),(1599,139650594676905),(1600,17047134236),(1601,139646366228581),(1602,17047142465),(1603,5132014195671603366200473560719496),(1604,2760969),(1605,9335119974268373672000),(1606,886400735498763035597200678959),(1607,1139511323186798761),(1608,6678527593585029709868),(1609,815244452360765552),(1610,104465887043731),(1611,76471494881641455270821916),(1613,103371053314990781107970127),(1614,12618036868861838139465),(1615,1031423831544316016),(1616,13872528069060052295753),(1617,125356473090076),(1618,9297974257601974780028),(1619,1139536612356956200),(1620,911162558709727164258098618413),(1621,138550679928897),(1622,117659958689857),(1623,109963377180737),(1625,65289669010057028514988190),(1626,1139536064278995076),(1627,103368729025234195102474310),(1628,10872922164),(1629,70126147101307335890870436),(1630,14631403698),(1631,1531292598621872157),(1632,124258908332195),(1633,13872528069059850985545),(1634,9335007363935180660820),(1635,933445479416864009206282854445),(1636,113945981374128907172192301),(1637,846777347407716521),(1638,6936791021113678594088),(1639,559605119375428575655932231843),(1640,567032759611140857305326977187),(1641,1148520721599053990),(1642,7084410014100092207265),(1643,65289890402512759688601736),(1644,76471310414193570410201116),(1645,76471421103678956757155880),(1646,8560320675133026279587),(1647,1013430876867567776),(1649,12618104419557713666070),(1650,104465887043750),(1651,13208332681419566948390),(1655,8412580083309285474341),(1656,6752287546632903573640),(1657,309521886412743344003530326045),(1658,14295760937),(1659,117110874636352),(1661,871548476862227118711416021021),(1662,869299194305044653),(1664,869297544702066845),(1667,869298094726373546),(1669,14020102025498623172653),(1671,107901352330105554702475324),(1674,118210789007510),(1675,869295344269279364)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22205fc05317ed 0x31c20e3c27f04ee 0x283c5ea86e10182 0x22a408582cd10f2) (w 0x217400c827f04fa 0x1043fe825d0186 0x1e040e5868a8217 0x5741c680c11612)) (q (w 0x2d40858215163a 0xed602087fd04ba 0x21741da82db1151 0xed602087fd0186) (w 0x22a451a8b1d0729 0x42c1da8879059a 0x97410a80c310ba 0xe3a020c0410ffa))) (q (q (w 0xcd41ca81651612 0xe42085c8a904ba 0x42c543815506c2 0x21744548879066a) (w 0x97416e82df05ae 0x2d22020c041103e 0x175c09c410b864a 0x9765dd89048273)) (q (w 0x2782166c4ab0a0d 0x23ca1dac6830966 0xb2c47d43b78d06 0x23a4245848687d3) (w 0x10bc25f84b509fa 0x198c47b44878862 0x185426b85cf0bba 0x1e343a5870d0a4e)))) (q (q (q (w 0x23cc341864b0f1e 0x10cc21680190b4a 0x2b42245c4b30862 0x12cc34185ab0372) (w 0x1eb42e788f3096b 0x6424588ed0b0a 0x122e16e881707d2 0x16ac3258c7307cd)) (q (w 0x122c1d388f30d06 0x12cc217842d0032 0x138e0d28a5c8917 0x23dc19e84fd0cd1) (w 0x175e2ef85dd106e 0x20dc2f1894911ed 0x175e2eb88ed09c6 0x255c18389b11115))) (q (q (w 0x19dc56888fb0eea 0xfa42eb894911ee 0x122c02082dd102e 0xb6c45088f30b56) (w 0x74c55a8a5e8baf 0x12ac43888e902d2 0x25fc32582d10942 0xfa400c8ad10eee)) (q (w 0x122c02082dd102e 0xb6c45088f30b56 0xf9c1d384868cd3 0x1dcc3bb81bb0e16) (w 0x16ac217842d0032 0x257466f88e90956 0xb6c45083e90f72 0x10433b88f709fa))))) (q (q (q (q (w 0x19a447988fb0916 0x3aa243c5d70b9e 0x12fc05c89af12ca 0x1864133895d19be) (w 0x23dc27e87b9090e 0x173c334867711f6 0xfa4219842d0bae 0x122c02082dd102e)) (q (w 0xb6c45088f30b56 0x1d6c2f18836890f 0xb7440b86770cd2 0x5a424388e511e6) (w 0xb6c450848b0082 0x2045d28b5489fb 0x173c2ef88ed0b0a 0x55c0718c3e8baf))) (q (q (w 0xb44438415796c2 0x55c1eb89fb0cd3 0x5a45c183dd0552 0x23ec3dc82dd102e) (w 0x122c02084fd11ee 0x55e16d88a107d2 0x23b453783ab16ed 0x28cc41b85d702ae)) (q (w 0x239425884fd11ee 0x16ac16d88a1090e 0x205c245804111e6 0x10bc21683dd05ba) (w 0x1a14479415787d2 0x122e16d88a0890f 0x122a24ec3d50939 0x55c46a8583078a)))) (q (q (q (w 0x29241df43c587d2 0x19a21dfc3d50e52 0x2c37743c5878a 0x16fa245c0150026) (w 0xb7440b44fd8bd6 0x58c02043c5878a 0x12fe25f804082c7 0x102281c5030081)) (q (w 0x13fc020415f82be 0x1136226804089ff 0x102225c44b0081 0x130c020452f8a5e) (w 0x12e625c80408987 0x10225dc4bb0081 0x13d4020416982d2 0x5660ac804089eb))) (q (q (w 0x1020a9c1530081 0x59c020416b82d6 0x14e629c804082cf 0x102298c5310081) (w 0x14d402045338a66 0x10629b80408a6b 0x114a227c521089d 0x148428744538a42)) (q (w 0x131629084c48a1f 0x27b2290c07f1671 0x59409d4537842a 0x16fe25e8a148277) (w 0x20ca2ebc1e3192d 0x190428346698d12 0xd601a8c2e8a0f 0x25aa344c37d0eb5)))))) (q (q (q (q (q (w 0x3114377468b8ca2 0x2ef4040829b0d8b 0x205c3ea8a7d0352 0x1d403985ad0b3e) (w 0x100c20083ff00ee 0x1bfe1e288550672 0x1c2e25780cb11c9 0x13fc245c4f50915)) (q (w 0x215438587139332 0x2d34245470b878a 0x1c4c42a448b8cce 0x2b44479475b878a) (w 0x1d2438686650b9e 0x10c421684d70a4e 0xce4385875b0cce 0x23ca385c3c510aa))) (q (q (w 0x1c4a37fc70b0dfe 0xf1442a86ff076e 0x33c16a8870876f 0x1bfe1db88a107aa) (w 0x21c415789290bc1 0xb542458451102e 0x23a4253874505be 0x15242db84550dfe)) (q (w 0x31c3d386ef0532 0x1cc21880b70186 0x10041ff807700ea 0x239447d84870806) (w 0x121e1db88a10196 0x160c2dbc2df102d 0xede1db88a1090e 0xede1db83c510a9)))) (q (q (q (w 0x173c47984b50915 0x121e1db88d50cca 0xac05b89e914cd 0x1f3443889bb01c6) (w 0x1cc243863d0c7e 0x10041ff807700ea 0x23540ab88550806 0x12ac2484487876e)) (q (w 0x297c06b88e90c7a 0x10c421781d3145a 0x16dc0ab8855052a 0x1dcc0dd82d510e2) (w 0x9cc2d586851472 0xce44508343106e 0x23540ab8855090e 0xede1f488f3076e))) (q (q (w 0x205a243c68513c1 0x98c2f8448b8c02 0x14cc05085308923 0x16040408a2e896b) (w 0xf1406588548a63 0xf9c54b86148b6f 0x1b9c387870d11e2 0x192c3c2878f0f1a)) (q (w 0x19dc219842f085a 0x18522f0c3b711ee 0x10cc21685dd0b3e 0x6e4219c3b711ee) (w 0x16ac2f041b98b3e 0x1bfe1f489968bc3 0x205c4f081d30c01 0xb6c16f878510aa))))) (q (q (q (q (w 0x10c437f8c9b0376 0x100403a81b90faa 0x100c039807707fe 0x261a37fc5b711ca) (w 0x113427284af0cf2 0x2b5c1fc83fb074e 0x125c07084550112 0x2394218842d0a26)) (q (w 0xf541db88f70b6e 0x734362442d897a 0xb5c42a88170fc2 0x10b2362c08105a2) (w 0x16cc040875304c2 0x31c37742618b02 0x2154450829512de 0x205a216c2dd05be))) (q (q (w 0x1bfc2d688a114aa 0x1e1447986770c96 0x129c5ad88f70376 0x10bc21885b711ca) (w 0xedc13088e90c7a 0xb5c245885484c3 0x10be130887105a2 0x1b1416880b710a9)) (q (w 0x986217826110e2 0x286c0e9838703f1 0xa542c281a914fa 0x23ec1a3842c885f) (w 0x55c42a842f102e 0x204a1a3c26111aa 0x205c06385850352 0x16dc1a388a105be)))) (q (q (q (w 0x23540ab88550102 0x1784479434784c2 0x18fc16b88170352 0x2394258834710e2) (w 0x23540ab88550b6e 0x11dc5b7415784c2 0x25fc60885530c8a 0x1dd43bb89b912ae)) (q (w 0x19dc21985dd0b3e 0xedc47b85b711ca 0x55c476818511e6 0x11344d788fa84c3) (w 0x3b416a80411142 0xf542898b0d10e2 0x12bc25887cd11aa 0x1d403984a1094e))) (q (q (w 0x100c20083ff00ee 0x26ea039c5b711ca 0x18fc607887105f2 0x255c42a80730372) (w 0x10cc2ee8775078a 0x23b413088f30cee 0xfa41db88f702ae 0x11340b5804080e7)) (q (w 0xe4c0708aee80eb 0x12e402c816901f6 0x55e25d8b0c80ef 0x19720dcc1590111) (w 0x986257867909ca 0x19e427287230c95 0x2b241c74347895e 0x17fc135861a876f))))))) (q (q (q (q (q (q (w 0x1d0c4fa844884d7 0x50c291826b0d2e 0x267a0a1c073028e 0xc3462f41478352) (w 0xf161418b9e84d7 0x8b430e808d00c1 0x1fb41d682730326 0x1fac314832308fa)) (q (w 0xaa42f18d0b0cb6 0x10e420386c70d56 0xbe42e98a110076 0x12ec24b403b80e6) (w 0x26ac23e8a9908aa 0x196c2e78ac1074e 0xec57f87eb0ca2 0xbe41a382f509e2))) (q (q (w 0x5b42a581e314fa 0xe431d85ab0532 0x255c4a787910daa 0x27843c6870d0f0e) (w 0x6a423988130b0a 0x19dc00483dd0a8e 0x18622683f48077 0x26ac27383a70986)) (q (w 0x540da408d95ee 0x64e16d8858802b 0x26ea0dac0850fe1 0x5ac58443ad8672) (w 0xffe0e9897c87d3 0x46a200c4a710b5 0x1cc3c9411b80e6 0x10b603986928807)))) (q (q (q (w 0x1aba03cc07300f1 0x1cc359442f80e6 0x10ce03986968863 0x1c42203c073080d) (w 0x1cc4c7443980e6 0x122e0398aa888ef 0x252a24bc0730ba9 0x1cc2ed452380e6)) (q (w 0x1ce03981388b67 0x11ea09cc0db1661 0x228a2dbc457094a 0x17e41ed45d389fe) (w 0x176e58b88488bab 0x18e22f0c2db1832 0x2dc3df461b852a 0x297c0718bab0c53))) (q (q (w 0x297a32eca77052a 0x219453b82950c52 0x31c31e89150032 0x192a314c01910ca) (w 0x32c43246939556 0xb5c441469785ba 0x1a5e34b89088d57 0x19e43148693095e)) (q (w 0x1a4e05c873e8c53 0x9040b489e91756 0x24240718b0b0072 0x238c25584b1122a) (w 0x1abe25086ab0c52 0x2ad402a8b0914d1 0x1ace071816901f6 0x219448a84bb0cb9))))) (q (q (q (q (w 0x192a32ec0190c7a 0x22cc0b4865d143e 0x1a5a32ec62905be 0x18a43598915094e) (w 0x197435784a10d56 0x144a314c2df1166 0x2aac314451381c6 0x144e26185128c53)) (q (w 0x197647f85f90ea5 0x1d8a34bc4f50f15 0x1abe05b80c71366 0xce448346c58646) (w 0x2c041b289088d8f 0x330a377c38f072a 0x307c52688d70c7a 0x2cc452f80db11fe))) (q (q (w 0x229416d8859052a 0x204a37fc1d315d6 0x6a42c286010046 0xce463a40238102) (w 0xb5443a470b920e 0x199c5a686968e23 0x1c4e1b689088d2f 0x2221b8c3710ce1)) (q (w 0x21d2391c15902d6 0x19c4452836d05a6 0xcac59a822f1036 0xcd4452422f9212) (w 0xd0456e474998ea 0x17ce20685f28eb7 0x2afc40d841511fd 0x21d433f89e105be)))) (q (q (q (w 0x17cc3c5441585aa 0x59c5ea476d8cae 0x24fc16f85391036 0x17c433647738942) (w 0x31c3b181d70f03 0x297c198825f016e 0x10543b988ff052a 0x167c16a8875052a)) (q (w 0x1db4213841f120a 0x196c3ce897f1206 0xc0432889050cfe 0x1056484822f111a) (w 0x266c580836519f9 0x105445283351212 0x19b41b985f0882b 0x206a213c9090ce2))) (q (q (w 0xb543a4476d85ae 0x22923a4c2d71036 0x1e4e19a877385aa 0x121c2558acd11fd) (w 0x206c2dc858511ae 0x1e744bf855905be 0x19dc32883010cb6 0x337400f83d28ab3)) (q (w 0x6bc66582370402 0x1e9e16f881a846f 0x2d944528559046e 0x1e2c3a48875052a) (w 0x10540d785ef120a 0x241a11bc22f111a 0x1db220ac29509ee 0x21d41a184f798ea)))))) (q (q (q (q (q (w 0x8de11b8907082a 0x68452e441597be 0x167c2ca881b1206 0x257c48445598b5a) (w 0x240c0b782e68bdf 0x8fc0c281af0406 0x2814484416f8486 0x53c443816f012e)) (q (w 0x194432d87970f3a 0x19dc19a822f111a 0x8dc2ac8415120e 0x5743fc416f869a) (w 0xe3c1ca816f061a 0x241c19a822f111a 0x17bc43a416f882a 0x9f4543881b05ae))) (q (q (w 0x19bc484416f82de 0x8de16b88748407 0x301a0b7c16f1209 0x24245ea827f0c86) (w 0xa5416f881b0342 0x5bc45282d510ea 0x2a1c502838e82df 0x21d211fc15902d6)) (q (w 0x90e43a879309ee 0x3e407b8cf30a71 0x274425584210836 0x8c447f88d7078e) (w 0x6445608a5f0c02 0x31c05b87630396 0x2a040d782df1036 0x19440b785cf0ab2)))) (q (q (q (w 0x22341808243052a 0xd043fc863b045e 0x332c12140f9920a 0x1e9a07cc0f90f4e) (w 0x173c54081af14ba 0x16f207cc0f902de 0x3e4452422f835e 0x3e45428a8081f3)) (q (w 0x3e60b78243052a 0x173c07c8bdf120d 0x2d3c4a340f982de 0xeda0b7c90701f2) (w 0x206c3778aef06ce 0x262447f423185ae 0x25fc118893f10ea 0x24240b78d0b0f3a))) (q (q (w 0x240c2cf80f91076 0x206a0b7c9050d06 0x8c645282df18ea 0xcc447f416f82de) (w 0xe440ac8aee8487 0x5a41c84341871e 0x4040818522876f 0x24241b18236882b)) (q (w 0x106e0b78231076e 0x2814577816b0729 0x106c40d890906ce 0x5be0b78231076e) (w 0x1b0c279814d0235 0x814218842f0872 0x3fc08182070412 0x22c148868b05ce))))) (q (q (q (q (w 0x22e41b18a0510ea 0xdf41a685df0f92 0x1a843cb814f0ca2 0x242433b8d0b0f46) (w 0xcdc19c87f9120e 0xbe448280f91076 0x1bfc2fc8cc6829b 0x307c4b481f70fb2)) (q (w 0x28b40e980db01c6 0x21d414a86850b3e 0x6f404d423185aa 0xf7c1ee89a1007a) (w 0x18740c2818f008e 0x26e438688230aa2 0x1e143c3878d0dce 0x18ec045859f0bbe))) (q (q (w 0x28c619409b8a7a 0x7dc03d8349007a 0x307c06180c7050e 0x3ec05b82bf01c6) (w 0x8c404d89e10942 0x283c1b9816700a6 0x1a1448482d510ea 0x20ec0a688a504ba)) (q (w 0xb84482890301f2 0x2e020a6c81b02de 0xa5416286e101b6 0x206c45282d510ea) (w 0x10ec0204287829a 0x5a41c98267151e 0x167c31f87830942 0x80a20dc6770ca2)))) (q (q (q (w 0x167c59682038bf2 0x2f4448444218cee 0xe4c0ac816b0112 0x21d414a842104ce) (w 0xce448386510836 0x20ec2ef814d050e 0xbe4482890301f2 0x90a0a6c81b02de)) (q (w 0x80c65441598952 0x342c4838339114a 0x1e1c3c689570e1a 0x286c31d81590c96) (w 0x1a0c2cf80f91076 0x149408d4203852a 0x32a430e81890bfe 0x1c34118882313c2))) (q (q (w 0x14c35f89b912fe 0x1bc437986f50116 0x5244848385141e 0xd14452825d0ff2) (w 0x1f2445c89070672 0x240c2cf883b0bbe 0xd34482868305f2 0x38c4df8c068237)) (q (w 0x1e744bf893f11fe 0x20ec101811b1a16 0x5bc481859f01f2 0x24140a686831036) (w 0x342c36388a48237 0x80e3c3895705aa 0x35c1578b9b0571 0xd341c4838701f6)))))))) (q (q (q (q (q (q (q (w 0x3b457783928463 0x274c580424381c2 0x1d8c12180fb0716 0x16415780b7018e) (w 0x1643cb86910462 0x1c2c46b88ff1a16 0x229425084b30952 0x18fc10182d50c96)) (q (w 0x1a0c08d88750522 0x3e441d881b029a 0x5bc48289030b3e 0xd340ac80468237) (w 0x10542ab868b07c6 0x14fc2a088871426 0x1743c3862f0c42 0x2c7c3ce805f00b6))) (q (q (w 0x342c3698a5b1652 0x1fe448386510cee 0x1f2445c83370672 0x62c17c859f0bbe) (w 0x11e16b887504de 0x11c0a6c2df1149 0x3e441d816f0236 0x276a023c9051206)) (q (w 0x46e023888d0e26 0x566191835d0681 0x5be38889b11149 0xe3c1c8808715dd) (w 0x5bc4844087852e 0x11e023888d0236 0x155208dc12915dd 0x198a094c18f075e)))) (q (q (q (w 0x1074020416f89fe 0xc2c4a142038a66 0x97614a89f28487 0x293405b81cd0ec5) (w 0xa1e04081a9188a 0xe2619b89b31139 0x268a1c5c3390d5d 0x204c04085850352)) (q (w 0x2042c283dd07c7 0xa1c46b441b8352 0x53220dc0470836 0x107620d881b0672) (w 0x1e2c269861b046d 0x20420e8667169a 0x107620d881b008e 0x255c4c180c30ff1))) (q (q (w 0x1a0c21f861d0eea 0x10862f185ad04de 0x206c0a68389008d 0x197430b414d8836) (w 0x1e7c4bf870d127e 0x5343fc89830f3a 0x178c21088d70b02 0x9bc2d6841d120e)) (q (w 0x20ec341841b1036 0x11c040890501f2 0x21d44b688a4829b 0xe2616b82df1212) (w 0xe2e16f838b1149 0x11c1c482871035 0x297c0eb83d2850f 0xf8a1c4c295018e))))) (q (q (q (q (w 0x20440d87e10b0a 0x53425d8af5046e 0x8de1c48047050e 0x342c44686c50ee5) (w 0x19dc325878712ae 0xe2c4fd881a8713 0xce445282d510ea 0x5360a680470d2e)) (q (w 0x9bc44685870c2d 0x255c386881b1a16 0x21d43c3878d13f6 0x178c33b83890c96) (w 0x18f4255814d120e 0x20ec11b88ff07ae 0x235c2d5804701f2 0x5364848905050e))) (q (q (w 0x53211bc2570ce5 0x21d212bc9090f6a 0x53440d82d3084e 0x2d5a143c257114a) (w 0x1fc042825b01de 0x96e128821103ee 0x31c3b181cb0322 0x2dc357832f052a)) (q (w 0x11c14387110352 0x11e12b88a501f2 0x21d440d8bd10f35 0x53448482d505be) (w 0x53614b8257114a 0x53440d8c6918e9 0x95c452804705be 0x36c4fc404781f2)))) (q (q (q (w 0x11c0c940f98b22 0xa7c150873e829b 0x30405a873e84af 0x95e12b8c36850f) (w 0xce4169c2d51165 0x27f21c4c88318fe 0x31c39f8a4f00b2 0x2dc0d480cb0712)) (q (w 0x72c12d81828713 0xce445982d51106 0xec4978ca70686 0x78c14c85470186) (w 0x12c44968c7f0352 0x2dc62885b911c6 0x220c19a82d28077 0x734622873e84b7))) (q (q (w 0x1dc48a438b8102 0x1654583850d094e 0xe1c40284f10716 0x80416a88b30186) (w 0x178c47180590c02 0x194412d88470812 0x31fc17c80b70352 0x96e53b88830076)) (q (w 0x96c44c8a5705a5 0xe2212dc8830352 0x16440942d38076 0x31c39f854713fa) (w 0xb4c497892d04b6 0x2dc0d484730076 0x96e06589088077 0x10e462d403b8076)))))) (q (q (q (q (q (w 0x253c4dc8b2085a7 0xe2e4a784808713 0x74c48a829514bd 0xf4e31d863d14ee) (w 0x32c4848a751941 0xf4c01d89250b4a 0x106e19c8c7e87c7 0x106c20eca1f125d)) (q (w 0xf4c65083e31166 0x242401d89250b4a 0x13c424043e38196 0x32c48480c3100a) (w 0x12c401d89250756 0x1e1c4a780cb1212 0x109e2d28be08843 0x211c21385df1259))) (q (q (w 0x10844978c7f0686 0xf8c3c3894f1372 0x32c484803b124a 0x13c4331892e87c7) (w 0x173c065890909ae 0xb5452f88828843 0x106c31c88b30302 0x13c422a8299125e)) (q (w 0x120423e873f122a 0x242405b80c71356 0x24b2213cc810196 0x13ce01d89250b3e) (w 0x201227bc5211381 0x2454061852190fa 0x32c48484c3097a 0x13da292c3e311c6)))) (q (q (q (w 0x148a27bc98d01c6 0x116423d816d08b6 0x116646887df18fa 0x14fc48a84970e51) (w 0x116457b847b02da 0x192c3c286e718fa 0xec41e988d10fbe 0x242401d89250766)) (q (w 0xe9c49684f30196 0x5b61f188e3084e 0x1a14497841b1165 0x335a22cc92d143e) (w 0x220c21d829509ee 0x211c13982d50c3a 0x106c63f88b30686 0x5b42788421125e))) (q (q (w 0x1e3438680c3100a 0x13cc49684590c96 0x242421383a70a4a 0x238c02c83d30196) (w 0x1164325416d87c6 0x1412210c3d309e6 0x1e1c210442789ce 0x2cca0b6c16d129e)) (q (w 0x2242a883cb089a 0x6f40e4853d0ae2 0x2bbc28b81f70b06 0x22cc0b480fb01c2) (w 0xa6427b888305aa 0x221c05b8c7d177e 0x24943cb879d0dce 0x12bc02c83d30076))))) (q (q (q (q (w 0xf8c47184a109e6 0x24240b684a7122a 0x17cc50344218196 0x211c13e8c7d00d2) (w 0xc6419082971166 0x259c330889905f2 0x13c432b803b0842 0x32c48480c3100a)) (q (w 0xee01d89251906 0x22cc15684f71909 0xec497841b18fe 0x2424253891507a6) (w 0x238c02c816d0196 0x2d9a01dc45907c6 0x2f12034c43b0c1a 0x4bc12585c30c1a))) (q (q (w 0x15b45398a3707ce 0x1c3c64e8ae11512 0x1e3c0dd86e71372 0x14f41d587850f0e) (w 0x17745ce416d879a 0xf4e4dc894f0b3e 0x27521f1c0810ac9 0x169462f441b8b72)) (q (w 0x1cfa210c6790966 0x116605b80c7117e 0x62c2ef8b931425 0x13ce31d85990a7a) (w 0x2b6227bc51d0c31 0x12cc32545058cfa 0x212406187e88a4b 0x24e04985268ab3)))) (q (q (q (w 0x14a22ccc0810ac5 0x6ac62240938126 0x17be13d8b008b87 0x18363f180d11035) (w 0x1d3230ccb590fd9 0x1f8c5de865d818e 0x13d447a4673816e 0x73424e467d89fe)) (q (w 0x113429c449d8a92 0x59c22680408d2f 0x1afe23483a28d5f 0x1094635807b01f1) (w 0x27ac04446c380b2 0x2db448846c582ce 0x1b1e25984a911be 0xf5c029826301d1))) (q (q (w 0xffc2c889331436 0x2442074c9fb01f2 0x18f454581d314be 0x22d405f43ff8c76) (w 0x24b2378c1f70ddf 0x3b41c946f58d06 0x1d9237fc71513c6 0x1c460c2802b0556)) (q (w 0x182a389cb090dfd 0x74c3ec86ff06c6 0x1bfe31a871300fe 0x1bfc0158ba7059d) (w 0x182c3ec46ff8c6e 0x1fc0158749874a 0xd8c16380db0e26 0x74c37f8a5f1436))))))) (q (q (q (q (q (q (w 0x152430581b68edb 0x297c1b1876d032a 0x3e40e986ff1436 0x1d220dbc71300fe) (w 0x65c0d38a5f06c6 0x6dc14a8a1b016e 0x6de0e9871300fe 0x14c0fa89310c09)) (q (w 0x278c37889e3036e 0x7b457541b783a6 0xa0c12b41ed8dde 0x95e1818bd883eb) (w 0x219444c8925108e 0x7d40168565125a 0xa541458635036e 0x2bac0f7827d053a))) (q (q (w 0x7d60168ace83df 0x2bbc1b0867103dd 0xa2e27882f483df 0x7dc45a82bb0725) (w 0x192a0f7c1ed03de 0x166c31d8aa50f0a 0x2bba17ac4ab079a 0xd8c52c460b971a)) (q (w 0xe4a377c1ef17aa 0x17bc45a460b8c16 0xa1c29089088dff 0x19043258787129e) (w 0x243a290c5950dea 0x140f78283070e 0x32434947138dfe 0x1bc40e584a90a42)))) (q (q (q (w 0x148637781b70e26 0x24b21bcc33f06f1 0x222290c5210dde 0x1a4e06f82bf14b2) (w 0x1bc457783871729 0x1a4a378c6ff000a 0x3ea349c6f1039e 0x25ea389c0590986)) (q (w 0x1fd23a4c64b0c4e 0x134420c812f0bfe 0x253c28380bd0ae6 0x1e143c381bb0dce) (w 0x115c320864b05ea 0x40c5fd44d1879a 0x189c2ff82e90866 0x141c6738573025e))) (q (q (w 0x53c0dd86e7154a 0x17322b9c3cd0c82 0x10e424585430c66 0xfac02286a50d52) (w 0x135c27085350876 0x16dc23e8419003a 0x1b6c38387210556 0x107450088470ae6)) (q (w 0xf34147880509a2 0x238c43282871132 0x78c01d87df11a2 0x19040e581bd05f2) (w 0x2c240458357069a 0xb141c382010b16 0x1bbc37880fb0942 0x7b400281b703de))))) (q (q (q (q (w 0x1bfc34985210e26 0x148425f890908ae 0x1bfc377869301f6 0x76377892d03da) (w 0x149c2968143108d 0x253c3a5870d1402 0x1e1c3c7878d125e 0x1a0c1da834709ce)) (q (w 0x16544718909087e 0x20145b684250976 0x24543ef892d050e 0x72c00282f90dde) (w 0x7b407d84a10de2 0x18ec00e86ff0d26 0x2c24164401d836e 0x11600e81e900a6))) (q (q (w 0x182a0a1c1990079 0xa3c5d641e99612 0x7be4e38c2a83db 0x6da155c4a90c95) (w 0xd1e00e8199007a 0x741c3c1ab0079 0xd1c68b43eb836e 0x24221a3c0b907d6)) (q (w 0xfae15080db11f2 0x740db81430ec5 0x6dc1a383eb070e 0x1a0c55f4143803a) (w 0x25b448443478952 0x11f62428538870f 0x7a212bc28f04ad 0x1304062806d0276)))) (q (q (q (w 0x2c241ec82648917 0x6dc24581651602 0x122c1b186e08917 0xfbc1dc8177032a) (w 0x740f581f3005e 0x11340f441f38172 0x1ec26083f502d2 0x102a0f4c1b716da)) (q (w 0xee658484530dc2 0x26e43c382ab1229 0x2492155c6f50c76 0x1b740f6448b9046) (w 0x2254400864b03db 0x740c286c710c2 0x249458281b70c76 0x29641ab82ab0916))) (q (q (w 0x740c281b7032a 0x1cfc06286f50196 0xfd40f4896d0772 0xe1c26080b903e6) (w 0x2db42dc807b0056 0x6dc00e858b0286 0x7a605c8d168287 0x28320f9c3611729)) (q (w 0xe1e00e817515d6 0xe1c00e802b03d1 0xee6015801c83d3 0x1d8a245c1e70725) (w 0xe1c0f483b907d6 0x2c0424541438286 0xd2a0f4c01d039e 0x72c32b8689050e)))))) (q (q (q (q (q (w 0xd5c1b181cf1602 0x27821c3c01d055e 0x24b4402889903da 0xd8c25081b7030a) (w 0x7a41c3837906ae 0x72c0e78b0101f6 0x10720f6c01d0286 0xde60e78b011402)) (q (w 0x198c27f84f50025 0xd2c31c86f50aba 0x74157847f015e 0x11cc1bc89b7050e) (w 0x79c0f581cb0286 0xaec1ab83630056 0x7ae00e82af03d2 0xabc0f581ed10c9))) (q (q (w 0x140f48363003a 0x1e920f4c1cf1602 0xafc1c94027804e 0x73c0f38b0103d2) (w 0xfc401e41e7803a 0x345c5fb81ab004e 0x2bbc0ff81b7003a 0x9e07a81e703e6)) (q (w 0x223c48682571079 0x315443240f590b6 0x1b841b189250556 0x6dc01e84c303d3) (w 0x7cc57781ff0b16 0x65c0cc819503ce 0xb6401341eb803a 0x1c42013c1e703d6)))) (q (q (q (w 0xa3c181873312e2 0x34041e687bb15c2 0x1d9423f87350c06 0x18ec0d481a50b72) (w 0x2bbc0ff8473036e 0x36c06b81e703e6 0x50c253801d0056 0xfd42268bf683d7)) (q (w 0x7ac3a08c050c06 0x50c0c2802f0ebe 0x1ec0f381f315de 0xac0f780db036e) (w 0x7ae00e802702d2 0x1458481250d2d 0x65c23f81690c16 0x36c0a1847303d6))) (q (q (w 0xf400e802703de 0x740db81eb0332 0x79c0f98aef03fe 0x162c0f481b6800b) (w 0x65c0cc8195000a 0x7cc57781ff003a 0xac68b400583ce 0x9c0f780db000a)) (q (w 0xe468a4005803a 0x145b680e314be 0x2fa002c1b703ce 0x140f8804501e6) (w 0x73c0444005803a 0x16542cd88de803b 0x72c0cb81fc804f 0x2fe16d8852808b))))) (q (q (q (q (w 0x65c05f40f3834e 0x2f52079c0f30c06 0x14c3018143853e 0x9dc61e4195809a) (w 0x227c06380be836f 0x9440c841e7800a 0x7f4669827f007a 0xa7c0e5864317aa)) (q (w 0x65407981e70c06 0x3ce002889f11c6 0x1444f80b7017d 0x50c3af40bf81e6) (w 0xfb2079c04d00a6 0x65642d8143800a 0x1b843af81e7818e 0x7a648a883f06da))) (q (q (w 0x14658780a300a1 0x2dc0f5c2db10b5 0x229c0f381ed8ebe 0x315c10841ef800a) (w 0x3cc5e88be30322 0x4414f81cb0332 0x7a60f4891503de 0x6520f8c29503d5)) (q (w 0x31c0f54195852a 0xed455c866884ef 0x229c02281ea850f 0x24545ea8053000a) (w 0x7b613b81ec851f 0x7aa0f7c28f03dd 0x6540f742778342 0x9746788b62832b)))) (q (q (q (w 0xf402c814310b6 0x50e0ca81e9122a 0x2f8c3758cf10ebd 0x245416c80f317aa) (w 0x22406f871483df 0x24a43af86eb141e 0xb640f78635053e 0x50e48a814303a6)) (q (w 0x31c60b818314cd 0x7aa147c2db10b6 0x334c108828f12d2 0x74c16c81f117a2) (w 0x50c45389150566 0x3c41fa4143800a 0x216c60b81f70146 0x229c5ea82c705b6))) (q (q (w 0xf402c8437000a 0xb640ca81e90286 0x72c0f64143922a 0x1445381f10286) (w 0x229c64781ea8287 0x343c2a84195800a 0x14f433f85dd0ca2 0x65448941eb8b1a)) (q (w 0x14453888f03d6 0x50c1d381e9121a 0x161c5d7419583a6 0x17742a8874f0dce) (w 0xccc42d89130032 0xe9c0ca82330656 0x163429e81bd0286 0x20f448a891103a6))))))))) (q (q (q (q (q (q (q (q (w 0x2e520cac1e9121a 0x7dc37581c7141e 0x3cc017839f032a 0xbe41e8143122a) (w 0x19e21180670479 0x1e00380b90791 0x9fc003827700cd 0xa8441f82d917aa)) (q (w 0x14453883d005e 0x1e0a181e9122a 0x20fc48880b701e9 0x1c10a81e9122a) (w 0x79c1cf400783a6 0xe7a003c143000e 0x50c00382d9005a 0x1524108828e800f))) (q (q (w 0x4400288a70566 0x7bc48a8cd317a2 0xbe003829f0396 0x3c406583ef190d) (w 0x244c42d8045007a 0xe9c48881eb05b6 0x334c447807b137e 0x72c00880f3053e)) (q (w 0x229c48a8143000e 0x7a4486802f000a 0x223c17e883c800f 0xa7c0e58cd303de) (w 0x1c48a8005114e 0x216c06187fa8023 0xc42017c2fb05fe 0xdb417c817d03f6)))) (q (q (q (w 0x1c017888f0022 0x1e48a8005114e 0x175c162815b112d 0x28fa008c0e3052a) (w 0xc5418b80111972 0x38c4df8215061e 0x32e43f3401185f2 0x20140718c58805f)) (q (w 0x272c55980e31396 0x3043dd406781c6 0x19c4258a17016a 0x225a033c0e3137e) (w 0xec4e58cdb14a6 0x38c0f1801100ce 0x2ec0618cd88023 0x15ec627406783c6))) (q (q (w 0xbfc18082fd00ce 0x38c4df801105f6 0x2d406087668023 0x26fc00282e10212) (w 0x22ca033c01101c6 0x213403388851396 0x31bc00880e3000a 0x4600282f90022)) (q (w 0x38c4df80051389 0x253c34189e680cf 0x22ac2c58a6d115e 0x2f9205dc5910fba) (w 0xed445740f38072 0x3cc0e940f5800a 0x1262079c00714f2 0x38c23680f3097a))))) (q (q (q (q (w 0xf2c4bc40f3800e 0x12bc34183f50c96 0x162c45781670142 0x6f40e782010112) (w 0x1432986b7026e 0x2e2c53440a1809a 0x64071853d0142 0x213406488a50056)) (q (w 0x1ca425e800500ce 0x286026898d005a 0x2d5c20f845313d5 0xf0435b809f07fa) (w 0x2844558b0f0b72 0x38c002898d097a 0x27e016802b009a 0x1c5431b803914e1))) (q (q (w 0x3d2050c0e314d2 0x115423d894f0f0e 0x29c425684e701eb 0x74c044803902ce) (w 0x2843298137039e 0x3043f6804d01f6 0x27c44f80c9114a 0x38c4df80f30ece)) (q (w 0x3d2050c005000e 0x12ec3f684e70942 0x227c01c849f000a 0x32445280a1013e) (w 0x26fc07987670182 0x3d6002800701c6 0x3d400c80050175 0x227c05084a10976)))) (q (q (q (w 0x3243f688a5013e 0x213407987670182 0x38c4df800500ce 0xe415e4067800e) (w 0x29a431b8499097a 0x1c07187150592 0x192c2578192813f 0xaec4e040a18d0e)) (q (w 0x38c5d5865302ce 0x2ee00384bb013e 0x14c079c16701f5 0x42601c8b0c81eb) (w 0x74c07a89c10e26 0x12ec05d8c5314be 0x74a05dc00701c6 0x1646298a5f0212))) (q (q (w 0x1c07180fb1756 0xaec3298c52826f 0x50e04f800701c6 0x15c429e82db10bd) (w 0x18ec05087850dce 0x2c341e58039161e 0x31c01582010b16 0x27c35b80bb00ce)) (q (w 0x109409b80f7037a 0x1c0a18a5f03a6 0x26fc57a83a081ef 0x4de07b800701c6) (w 0x4dc538849b0745 0x1c07189bf01ee 0x139c53d886081ef 0x4de16d88590fce)))))) (q (q (q (q (q (w 0x5240a1c2db0fcd 0x192c3c7874b026e 0x18ec34380bf004e 0x12f425080bb00ce) (w 0x31c52f80c103a6 0x11b407189bf1446 0x1c07b84b70c6e 0x56e14a8a2c826f)) (q (w 0x4de09b82cf000d 0x20ac0a484e70ded 0x283c37580c10fce 0xb6c430885310b2) (w 0xd3405d84a1096e 0xe840088067013e 0x74c59889bf14f2 0x3dc25e81370072))) (q (q (w 0xb6c432800701c6 0x4dc01c81d31662 0x38c03380f7097a 0x167c1274007800e) (w 0x13142e1886110be 0xd34244863d0192 0x1bac41586530942 0x18d4004802f0292)) (q (w 0x1c4328a0f058e 0x460608a3e8013 0xdac42540f78dd6 0x6dc0608089189e) (w 0x2407b80110346 0x26fc3b24009809a 0xbaa004c00905b2 0x1e02008c2e50c56)))) (q (q (q (w 0x2443281d3039e 0x3244ec87648013 0x219207bc0090582 0x4de0048b5712be) (w 0x9c16281f507ed 0x14b4050843b0b16 0x1b8c4a787470f0e 0x122403d868715ee)) (q (w 0x52400487150c82 0x216427380070946 0xbc09b805301ee 0x3282004c0090582) (w 0x27ec2cd83cd1542 0x18f424483d710a6 0x14400e81fc8143 0x27f403d87650356))) (q (q (w 0x28402c85b901f2 0x36c06b80070912 0x283c428401d81be 0x234c24640f790ca) (w 0x1e3412781bb0e1a 0x167c2ef82730f0a 0x1a1c31e84a3157e 0x5f62848861026f)) (q (w 0x33c4669834d1056 0x35c06f829f0dc2 0x1a1c00e886510be 0x2442c80070946) (w 0x5f20c9c0f700a6 0x217c06b834d06da 0x1c2518687003a 0x5f641588650012))))) (q (q (q (q (w 0xafc0be81930e49 0x2406d80f710a2 0x33c43b2417d90b2 0x37c06d80530dd6) (w 0x2f5431a89288327 0x20ac0e981930112 0x37c2448669007a 0x1e34386885f0012)) (q (w 0x18f4343858b0c96 0x65642980070952 0x21820dbca0f0ce9 0x3243b24195832a) (w 0x20ac284824e83cf 0x33c40a48cd3069a 0x1f9c14f81cb0dc2 0x218406480c50eca))) (q (q (w 0x36c2c5819500b2 0x18f40be800901be 0x2720cac0070952 0x24dc1fd87650396) (w 0x218204ec0530982 0x6f40c9882b0cd2 0x1c3404e88531512 0x192c3c2878d0dce)) (q (w 0x36c244807b0b1e 0x1a1c31e817d0012 0x7a642f80070952 0x32a429d85f90a89) (w 0x1e344dc870d0aa6 0x2afc2cf85df0f0e 0x64c43081851056 0x14c0f481d30c0e)))) (q (q (q (w 0x1c25486870012 0x6da0f4c19510be 0x1b843b2804d0d3e 0x6540f48089141e) (w 0x219400480df01b6 0x6440c98210832b 0x6645e88bd519a6 0x3243b2829f03d3)) (q (w 0x27ec17a81bd10ca 0x65436183d710a6 0x35c06d817d0d0e 0x2600384890012) (w 0x1d9414f81e9137d 0x15ca0bec86505b2 0x121c3c286e716f6 0x115c43083cd0c7a))) (q (q (w 0x29ac429802710b2 0xd3438984a1097e 0x22c0b380f5005e 0x20fc5ea82c51096) (w 0x74c3b282a101b6 0x21940be81bd0396 0x9e00487b3000e 0x1f42f881b710c9)) (q (w 0x6ac0fe81cf01f2 0x1822017c027009a 0x1e143c386e7129e 0x21642cb83cd090e) (w 0x14425084bf10a6 0x73c017808901ea 0x6ac00481fd037a 0x3e4320848900f6))))))) (q (q (q (q (q (q (w 0x21840038027009a 0x14621c8b7c805f 0x2f409784191406 0x6ec373894f193a) (w 0x28465087850f0e 0x24427885908ae 0x3e41e6858b0c82 0x1c2558027009a)) (q (w 0xbc34285b910a6 0xbe01380c910c2 0x1c34284a70039 0x216200ec02f10c2) (w 0x76013801d0192 0xa7c013cbd510c9 0x14c013402f8eca 0x32405c8765053e))) (q (q (w 0x3d44e080fa804f 0x1d9414f8009097e 0x13601380c90172 0xbe06480b9005d) (w 0x29341fe81851685 0x330c429844d0b06 0x1dd43bb89b912fe 0x167c2ef86851952)) (q (w 0x1f6443085f90c7a 0x217c00384890a92 0x72c00484bf003a 0x13406f8cf11056) (w 0x9c06480b90eca 0x26c24340a1805e 0x214c43084ab0d0a 0x240ff809d04ce)))) (q (q (q (w 0x20ac0e5847310be 0x1d9402680df19e2 0xbc01380c90172 0x1c24480a100f6) (w 0x113401e409b803a 0xf423e83f4813b 0x26c04e807b097e 0x134076802f0142)) (q (w 0x240038489004e 0x113466b4027803a 0xe9c1d588530986 0x74c3ec402f80a6) (w 0x32a429d853d0bf2 0x1e344dc870d0aa2 0x129c3428abf0f0e 0xbc2cf85df0912))) (q (q (w 0x217c013885901ee 0x1c2448009003a 0x292017c8611056 0x74c5e58063013a) (w 0x59c06d81930eca 0x14c03e8cf1038e 0x1e1c4f28cc2809b 0x214c31e8bf5129e)) (q (w 0x115c42f84a10986 0x74013800710b2 0x13407a40278012 0x7407b802f004e) (w 0x7616d80098012 0x204a013c25d1561 0x2b5c079400f801e 0xbe15f825f0112))))) (q (q (q (q (w 0x18407d83cb196d 0x1360448ad702ce 0x200a031c0810c35 0x13d429a409b944e) (w 0x4e2f580128143 0x2b12079c549199d 0x3de1b08b0915de 0xe4a0bec16b0725)) (q (w 0x8020bec17d0372 0x132432f41938b72 0x1bb40a786330f2e 0x13342678788832b) (w 0x29120cac19505d2 0x13fc41c41ab89f2 0x6e60a48c1a836f 0xba0f4c59f1085))) (q (q (w 0x20d45348a5f004e 0x129c258883d000e 0x7ae14a88310942 0x20c40f6c2df100d) (w 0x30c14587e483df 0x20c433d81471782 0x2f6c2b482f683e3 0x286c421836d0bba)) (q (w 0x7d641888450cf6 0xeac0fa85a502d9 0x1e1c4dc895703e2 0x18f425882950f5e) (w 0x7c64238845000e 0x162c2cd81470c0d 0x14c0f88ca11986 0x18f414a884717aa)))) (q (q (q (w 0x20c4422867b000e 0x7d605b8ccc83e3 0x1140798cd10079 0xabc05b87350396) (w 0x31c02981f5035a 0x7c45e88bd50cae 0x20d414a81e3108e 0x6b6415883103da)) (q (w 0x210a0f5c4af03d5 0xb7c0fa41f1957e 0x31a20fdc831052a 0x7ec42388cf06da) (w 0x1e1c4a7808c8467 0x2edc0f8807b047b 0x78c300819b1082 0x7c614a8a5f107a))) (q (q (w 0x7ba13bc4c30d5d 0x2b5c50781eb03e2 0x289c12e88cf06e6 0x7ec42382d90466) (w 0x2840db853883d7 0x1a1c26186c5089a 0x233c1b98a0f03d6 0x2861198831108e)) (q (w 0x7b20dbc4c3005d 0x2dc39a41eb8396 0x6b405081eb018e 0x106a050c82b1062) (w 0x160c24e41ad8a8e 0x284065883a83d7 0x92c0e140a19056 0x74a0f6c56d0ae2)))))) (q (q (q (q (q (w 0x2820f7c1bd0d82 0x2864b6883105b6 0x3de0e9858301ed 0xe3a050c0a1108d) (w 0x256c0264135826a 0x7c622b84c300fe 0x29720fdcad71319 0xc341454233828e)) (q (w 0x278441787e50f0e 0x51c1198a570186 0xb4416a882b1062 0x19dc2e780a1105a) (w 0x51e42185dd1082 0x30c41789670fc9 0xb5c403423394ae 0x2844168147051f))) (q (q (w 0xaae4d88846828f 0xa3e050828f1059 0x28441682d51061 0xaf606187e48577) (w 0x2041fc857f0ea5 0x130c300883d074e 0x2bdc240884100b2 0x1b8c2c5859f106a)) (q (w 0x1e74325856b13c2 0x13c414586610f0e 0x284416863f057a 0x210c33b828f028e) (w 0xafe168882a857b 0xaf6050882d057a 0x195c5e382ab105d 0x1f92155c2bd0576)))) (q (q (q (w 0x20bc502830d168e 0x56617c81590682 0x211a160c3d30f0d 0xaec15e82ab02b2) (w 0x7a44204159851e 0x151c063873483d3 0x1b8c24083a70aca 0x6a405b82330f3a)) (q (w 0x162c415883103d2 0x1e1c32582d105aa 0x56433c84e5170e 0x20b431f8147051e) (w 0x56625881478142 0x28441680cb057d 0x28416a882c83d3 0x156c2ea86148467))) (q (q (w 0x3242147c5cf0abe 0x151c66042ab8532 0x64e02c81928577 0x148a15ec5f915cd) (w 0x17242e340bd817a 0xb3e2ca89908593 0x1ca172c4af028d 0x136c2a884e911de)) (q (w 0x177429e8bb30cc2 0xac406382aa80e7 0xaae11988310672 0x28441682d70335) (w 0x14420cdc0b70556 0x211c03a8a0500ee 0x1284253883d02d2 0x5640a382e5106a))))) (q (q (q (q (w 0x8cc418819b108a 0x28120a3c1e91076 0xafa0acc67100ea 0x286050882d028e) (w 0x6b20a3c5ef1705 0x1440a419b8332 0x26e45d441e990de 0x8ce3c8878712e2)) (q (w 0x174a155c2d11099 0xeac1c542bf89ea 0x1da428c843885cb 0x15b4125851f178a) (w 0xbde29e80371342 0xf7c2aa8225023d 0x14f42d2863b05ee 0x2f1208fc5e70bb2))) (q (q (w 0x92c10f83850262 0xe5c1ce89a10aaa 0x14b4294811f0732 0x1be41438149062a) (w 0x1e1c4dc87910d42 0x14f43c286e7006e 0x1e3c3a5814b0bb2 0x12cc31d85a50c96)) (q (w 0xa1c464411f8d0e 0x189435386cc844b 0x31742f442fb83da 0xbf404f857685fb) (w 0x2202181c5e105fb 0x47a04fc827013e 0x414176411f89ba 0x47c18186550526)))) (q (q (q (w 0xdc0a784390d1a 0x179c2ec8219030a 0xbec1e6809f044a 0x1e3c387818f0312) (w 0xe141a687850dce 0x87c16a87910df2 0x62c2a885e50446 0x1e1c4dc853d0aaa)) (q (w 0x169425986870c96 0x9240e141058c76 0x864514856e8433 0xb5408286c90ed2) (w 0x1e4437c8287070a 0x6240c587850dce 0x17642aa8223043e 0x192c3c389b90aa2))) (q (q (w 0x169431d84b30d0e 0x93464641058a7a 0x1c3068576843f 0x22042ed880a8447) (w 0x1c56185768493 0xb54124c249049b 0x1c3c3528625079a 0x12cc343864b0f1e)) (q (w 0x206a149c1490c76 0x2162181c7e3018a 0xc3e0628907198a 0xc3c188c2d50fd1) (w 0x11e2187c303000e 0xf3422e433389b2 0x1a342308333061e 0x4140a482930872)))))))) (q (q (q (q (q (w 0x17942ec85e7044a 0x62c0c6818f0312 0x253c0dd85550aa2 0x1b9c01b87871372) (w 0x12cc343864b0f0a 0x41629e85a50c76 0x117c16480a7091d 0x208c0c482d5006a)) (q (w 0x26e414382d30bb2 0xebc1d483970f0e 0x92c0dd845d020a 0x2a2429e83cd0ada) (w 0x1a1c32587850dce 0x29e31d85a50966 0x1e4247812f0599 0x7b401a86cd08be))) (q (q (w 0xf342b6824b006e 0x6ec16a82258c76 0x1a1c32587850dce 0x29a149c63b0966) (w 0x26e414382d31626 0x4141d483970f0e 0x15b412581bb08ba 0x1b9c544853d079a)) (q (w 0x12cc343864b0f0a 0xb4a053c63b0b4a 0x179418b84db16fe 0x582164c2150a96) (w 0x7b20b0c1310866 0x4c41a8852b07be 0xc3e263852a859b 0x147a0a5c14b0882)))) (q (q (q (w 0x5cc4d043338ed6 0x132c26483df07e6 0x146416685290a56 0x1d2c3c286e70a7a) (w 0x12cc343864b0f1e 0x1b2c5e2863b0b4a 0x1e1437380370666 0x1d2c0a584050a7a)) (q (w 0x18ec2d2864b0f1e 0x9220b9c4b30d0e 0x14b2124c2d505b6 0x3443f442cd861e) (w 0x88c16a88751092 0x29c3c389b917f2 0x12cc32581050756 0x924343863b0b4a))) (q (q (w 0x15b2053c2df014e 0x4c4514852b07be 0x5c4113805b08ee 0x10e436487690432) (w 0xa1c41185d9023e 0x1d2c3c389b90daa 0xea41cb80370f1e 0x87c16a82df020a)) (q (w 0x5243c886f9070a 0x1e1437380a7062a 0x14f425986870c96 0x219a08fc5a50c76) (w 0xbf410cc80b1862 0x1bc1a78293013e 0x15b2037c34d05b6 0x8ac1f084070b96))))) (q (q (q (q (w 0x10b402d80950296 0x1b2c367840300de 0x6142a781890386 0x1e1c4ab86d5023e) (w 0xe5c01b878f0e96 0xb7c08283af0752 0x1be41c2821f05aa 0x29c18a81490f22)) (q (w 0x1a1c32587850dce 0x169431d853d0966 0x14ac04a816080b7 0x15bc1ef83e102e6) (w 0x87c02d89a11512 0x1e3c3a58287070a 0x14f43c286e7006e 0x1e4437c82df020a))) (q (q (w 0x18ec2d284b30c96 0x29c18a86870292 0x462037c37f00b7 0x8644404095843a) (w 0x1c585881c813f 0x25407e80348233 0xb4c2ec88230312 0x1a843c286e71342)) (q (w 0x52416f83af1372 0x1e4405382d5062a 0xe5c1d4805b04d2 0x12cc3258787020a) (w 0xa1c343863b0b4a 0x25608c881a806b 0xbac04fc09f000e 0xb6c16a85c90b96)))) (q (q (q (w 0xf7c295812d05a6 0xe41648035079a 0x1e140a7828707ba 0x1e3c3a5878712ae) (w 0x4141d483ab072e 0x9a418a814905be 0x192c053806f00b6 0x18ec2d284b30d0e)) (q (w 0x6241108822806b 0x3f621c86c90386 0x208c10b8011013d 0x13ac09680fd0bb2) (w 0xf341ef852d0a56 0xe401a856d0ade 0x1b9c0a7853d07ba 0x1e1c4dc86a10f0a))) (q (w 0xeac1cb878f0e96 0x52416f81050752 0xb5402d8269062a 0x1e44053806f05b6) (w 0x169425986870c96 0x118c76 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14942159955973048942596),(2,12953510057),(3,12282306646),(4,824257699197231156),(5,14631403653),(6,4612194980717128228937),(7,567044850123832692000477446247),(8,255046177048807320418534137887),(9,1139541013222342803),(10,8043699249428938686629),(11,89070240825456),(12,974901),(14,100617394921537),(17,8449563648397122256998),(19,824258248886706241),(20,125358554259597),(23,65289410710595752024064096),(24,1188989885118226436),(25,1252047977422446610),(27,13208400238713586335751),(28,13423403111),(29,17047134377),(30,128108407095399),(31,128108406833255),(32,118761215754336),(34,8560113508450185797768),(35,14228562004),(37,8560320680630114459781),(38,465542171180979666169953345879644259934293),(40,32040076422541273087885342),(45,31133566534268890969931821),(48,65289410742128094764662880),(49,1031439775671165030),(50,435807185773686822540839223349),(51,100616656044096),(52,484597983728557160397603940590513384341585),(57,34714633593499626101381148613002825393715834011708),(58,972888033383817312),(59,7933005281335832813664),(60,1823983139865886726),(61,14362927207),(64,15369789542),(65,124807925784678),(67,7121298999747731169449),(68,11678236816),(70,841859982542057971955014475805),(71,111225898279994892218408969),(73,106390194929471084095537169),(74,7305734904285540024360),(77,6973684497164993396764),(78,8597209673972388257888),(80,1409068),(83,31133566534268890969907228),(85,117110874611776),(93,100616656126038),(94,32702415033070578003093229486564827089663913148420),(95,900820542130282568),(102,9335119974268909715500),(103,1044943977483362406),(108,12396716473473078755344),(114,869295345074593936),(116,1031434278112927846),(117,65289890285401574774816913),(121,460567498233375961318052618342),(122,972870438312091744),(123,7416460417374965014630),(124,1031424931324297318),(130,31133566534268891171397677),(132,972895730435285095),(133,12953542829),(134,986391133604241540),(139,102761941677051503249170459),(141,106114751733791),(142,85836869485941361704411162),(144,17046937652),(145,118210252169363),(147,125355600773225),(148,107598235323386771469082629),(149,106390194929469984315006999),(153,8154415749262129758261),(154,869299194304979095),(155,18777394204018570417658745509109932054),(156,100617462005907),(157,936854836707729548),(161,98966516015132),(162,96718788228421267281387537),(163,1139516821147623593),(166,14227767361),(167,3383611),(169,88521357631584),(171,118210789040224),(172,1148536665725739104),(173,824258248953741414),(175,10805813344),(177,106113677893728),(179,10805715040),(180,12953329760),(181,106113677795424),(182,62642262883220053145554774862628200454),(183,139104060285024),(190,869299193499730016),(191,14094229667),(195,13134568226422339739683),(200,8449410519962276364451),(201,1031434827398979748),(202,20771662180297449902364746847497969714),(205,1031441426146468003),(206,1031441426414936227),(213,1139531116745236676),(214,8449568162991865888931),(216,8707894651364685750405),(218,97318323159199),(219,7416451405776589930592),(220,871543943390394555002683662365),(221,3383639),(224,108203030288100962167349295),(225,10846928735012546469922),(226,10847144907794660253730),(227,97318390276254),(230,92919941062758),(232,96218610196582),(233,100616656707686),(235,100616522457190),(236,100617059360870),(237,70126036357782601903415398),(238,783718705347706983),(239,32644797613785568709779494),(240,819750800901554279),(243,959365687549247540),(244,900826033178460200),(245,968384432145981542),(246,59488916131983744046680402108340305954),(247,886420382720331309042683936869),(248,56831393336770048847266801168534921301),(249,106115154362527),(250,846776247693705256),(253,7933005275837200859294),(257,118761014427744),(262,99516675031152),(265,12483649703),(271,108203214755541699262930991),(274,2194789538803565300027646482035837670055021834992267427844),(279,8707894637618642919526),(280,421986028052827891151355782421874213314610),(281,113945243463828611589906468),(283,140200484675687),(286,933467545449176112297549668381),(287,9408708775685657993312),(288,17047224361),(289,14020102025498287628333),(290,89464606297067124970258440),(294,824206015171199004),(295,2393604139115093835673298943713312),(296,102266461061291),(298,130873267206016255668912160),(299,4169428086949274886189),(300,7010609527556194762855),(301,17047134292),(302,140200014946463),(304,4624849955315617479051654812311612),(309,2596457951153826557606502915858461),(315,13490069600),(323,34155954888309351930929197),(324,14430150854),(325,126035239624306298746011677),(326,102266795630643),(327,61149295304218582688834378242651373648),(341,105565196386359),(349,125908175773859),(350,111229993745420627611582568),(351,1139532214645293120),(352,113945870693659516240306244),(357,2089063),(358,106390194929469434559594528),(359,500916914047733688266597211885199369158662),(364,12282282131),(370,15385039471619571621961),(376,7121289991998116413584),(378,4722830401464919441430),(379,267898183939766524827427024594004150859299438960590864),(381,267917366215656006098630006159504758719104582359990276),(385,92364614205468),(387,14020102025498287628341),(392,100066027642908),(406,851283137400242204),(408,118210252169397),(419,1693415589077065815),(429,15301681255),(436,102816619552937),(440,17114292368),(445,869299194305052829),(452,1032474637598514425730978979908),(463,108312768168068),(464,109412279795844),(466,124805442584708),(470,1139516820879220900),(475,106115624304736),(477,8560320698774472695972),(479,7969961830873889579110),(482,1044941227764777105),(483,954875284611965060),(487,179226167279687),(488,3763460089245669244944),(489,126035128889805807987368004),(490,118210990497894),(491,14362935495),(492,17047609447),(493,1071984269831225446),(497,1044961020786016358),(500,869299743725199456),(511,100616656314480),(512,963869282277171252),(516,37783285803512049200226349),(517,112710814679172),(519,106115691405456),(520,120407396073604),(521,100067035111527),(522,2150123604822501335320604474130436),(523,1531272257522507853),(528,309521886412729833204916756540),(531,940873120095289137576087494685),(534,1783450743219552262),(535,1765436344710070278),(536,1805968741356404742),(537,1841997538375368710),(538,114912656949392),(540,1769972933713297474),(545,871548477452536442068228349969),(546,12396644407632368042000),(547,12396716465226405969936),(548,1576312102422495262),(549,114912723607648),(550,114912455172192),(551,114912656949345),(552,139100369035427),(556,139650594676909),(561,1825629815405912092242252031639556),(565,16912490561),(568,981902380739747986),(571,262470491963644309505084358662),(579,1693415589211209793),(582,103367511432038939215175702),(584,16040583271),(587,32702359268957250212457692545293912996525304233988),(602,120960775757920),(604,119311441666144),(605,14564384864),(607,14564368480),(609,14564270176),(610,977398781112287329),(618,990912328639078547),(625,1062975417752035430),(631,1139515171880231093),(633,38689795655755084811575337),(634,139103053766752),(635,61151911447828160451754000649919266862),(638,1139536613565079654),(639,139103053652064),(640,9298154421375527026716),(641,139103053258848),(642,911161652015353446086694477872),(643,103366958029716727928602697),(645,9335083925671353172021),(646,37783433399995283477897301),(647,8154442781860312612961),(649,968384433085005920),(650,68311061118291729234288742),(651,1044945626281091236),(654,1648378493627318318),(655,1648379043718709294),(657,262470491963644302907209203716),(658,13872528069060052394057),(663,121510599204960),(664,1062975420436652134),(665,120960775880800),(666,120960239009888),(667,1139511323186798632),(668,990910679237263456),(674,1071984269830963302),(676,15235047526),(678,15301681193),(684,100059182432284),(693,13872514558261774164041),(698,98967321321524),(699,12080971841),(700,131407277252710),(702,1071980969417031782),(703,131404995551334),(704,128108474212454),(705,128106594902118),(706,128108473950310),(707,140200283398255),(708,140203772993638),(713,13134644787066249257001),(716,1062977070777532518),(724,2535603288355037357259617449910313),(727,316946805938140662435689111593),(729,15053106174029839482925),(730,1031441426146426982),(733,1071984266945257574),(734,1062975419631042662),(735,118210990071910),(736,68917110547183968076480614),(737,1031448572972048517),(742,126941380505638513257439277),(744,13134590746069945851940),(760,16040444007),(761,138554371768539),(762,130307430506668),(766,38690164613156207279669284),(768,1031434827734524070),(769,900808995714924616),(770,869295345343004774),(777,21436195036172093023793642868339974214),(780,105557411569692),(781,124258908299445),(786,6653284013773808845578436851597316),(788,206725232697385),(792,1387154318989631524),(801,9408663733092046110883),(802,931038508663427117728634961956),(814,815240603466088476),(825,9334921795541387247644),(830,139103052890208),(836,477897147441575262054209200181),(837,316950432973696283623354155034),(838,14499438098204019703812),(839,14647012050793696116740),(840,3383607),(842,1031432078150107238),(844,37782916796574630708518941),(845,1531289300422557781),(846,8560320698774203957381),(848,3547421),(853,17047142441),(854,4103511359879034376755541690397597659153285136),(855,118760745869408),(856,15827869416879370706970),(857,7969961824276283056224),(858,124826092376219787239112746),(860,3481929),(861,3252503),(863,117112149655684),(866,11678261344),(869,3252519),(872,3547433),(873,2596457951153199170125421045161996),(874,3547437),(875,3800484190580992712742),(876,3350833),(879,37783433399998032055640149),(880,104465886945443),(881,3449173),(882,114852675792884723244965917),(883,3383655),(885,779215655408902277),(892,3547457),(893,3187055),(894,2251609940124371713167009396408324),(897,99139259480963673854910532),(901,7822288781498077118548),(902,3481969),(903,3514697),(905,905316444572663904),(907,17047126081),(909,911162558709727166457323036713),(911,267426182052135883570458206230),(913,106114550341728),(915,69218936178212807294337126),(916,968384433957970022),(918,933445479859504793384852684860),(920,3318111),(923,756693807639068712),(928,1026909785281298532),(930,316941969976567254491014373405),(932,316949828879937554757280530470),(933,3514721),(934,729668911339962396),(936,3088741),(937,8781695138458540515430),(938,3121509),(941,869295345544568989),(946,810737003167514676),(947,864780198695960640),(952,3006759),(956,819744202422255670),(957,1134996176338190460),(958,2292179711696774761222180664901661),(959,2596457951153826530584904748990514),(960,17114185831),(961,37783433399998032055566396),(970,139102986395829),(972,131403519107230),(980,124826203092707527279206455),(982,1062977070777794662),(984,13134617770966043172905),(992,8449369985366539518054),(993,1031433177661751398),(994,120409074065540),(995,968378385771675807),(997,7121298999746791547040),(999,968389382095954022),(1000,125908175700070),(1001,869297544702042272),(1003,104465886896230),(1004,8781668110260619231334),(1008,1031423831544315944),(1019,119860458913820),(1036,119860459012136),(1041,1603340847884836900),(1055,140200283398291),(1067,119860459110452),(1078,855786745685557292),(1081,119860459126838),(1086,1531277205459083293),(1091,3449189),(1110,8449626716386238996626),(1115,2292174757820739162940200003551238),(1117,107598567396306946577735716),(1119,103366241132707),(1121,107598567364772951415431204),(1122,1031432078418583654),(1123,869298094457856160),(1125,9335119980317432512564),(1139,138553096503420),(1148,1148524020133937302),(1150,130307430383661),(1167,8449568167940607778918),(1171,1715941834692034648),(1178,105564391079989),(1179,1044952225028817029),(1181,871548476862213607912668135453),(1182,139102919499930),(1183,1693422186348159063),(1184,905316444841205862),(1185,14020102025498287636539),(1186,7674638261117061832844),(1190,864796144299327633),(1191,3416405),(1193,114852675792889672457035836),(1194,124259512311955),(1195,3416445),(1196,3514709),(1200,871548477895258300936769241117),(1201,12886392873),(1203,14020102025496744124445),(1204,1022416633161990246),(1206,17114341559),(1207,1148524020133937299),(1208,3547445),(1209,14430150839),(1210,574473094970082794893887996036),(1211,125909316837508),(1214,1071982616738316390),(1215,3449209),(1216,871548476862227118711416299549),(1217,14020088508101597437981),(1218,3121521),(1220,1148536115432972469),(1221,125908175700131),(1225,7121289982101303779472),(1226,756693254527254568),(1228,139102986444981),(1229,1148524019999678624),(1230,1148518522239975526),(1234,797230050293841964),(1235,7121258459103539544200),(1236,1531277205324726301),(1237,186922815889476),(1238,139103590424749),(1239,17114341520),(1240,17114341563),(1241,125906699329699),(1242,103366241099939),(1244,3416421),(1246,824258248886607975),(1247,100616656674966),(1249,864790645130281024),(1250,105565264298048),(1252,34155881038276065239605284),(1254,2109620692289638907222691686940680),(1255,70125667436400930001584260),(1258,8560320698775009566884),(1259,14056905430107817787460),(1262,3121493),(1263,114852675792875926682304571),(1264,1693423836219629656),(1267,1873567821650002008),(1268,100616253915238),(1269,10805829728),(1271,9335083936124767674470),(1272,1139538264443166822),(1275,1139536611417333862),(1277,1031433178601300070),(1279,869299194305044649),(1280,1139516820879155360),(1281,1531276106215915605),(1282,140200686117008),(1284,12886393000),(1285,118210453528759),(1286,1044931881915932808),(1287,140200551833744),(1289,13872528069059850993705),(1292,1139532216055283766),(1293,855784546461098086),(1294,125906632220845),(1295,17046708349),(1297,97867407704196),(1298,1693481561586843736),(1301,14020102025497146990652),(1304,855787295844180131),(1307,99135754527523827993837585),(1309,871548476862218113161630056479),(1310,1139514621720789020),(1312,8449446548206787207213),(1313,1032479775680835256241600561188),(1315,69218862391245859177250918),(1317,8560320698775009304709),(1318,905316444975431782),(1319,76473118411316372855619747),(1320,13909421561056970244156),(1325,1032480683002389265717458739241),(1326,1062975417483559014),(1327,118209782366374),(1328,100067638698036),(1329,20771662145633012813227876524625338397),(1331,815240602794885174),(1332,118210252169394),(1337,13134568225872584286281),(1343,316948317353701132848966860836),(1345,139103523274797),(1346,1031430429688086701),(1347,106114751766686),(1348,13208332683068834390054),(1350,2596457948433374528592112544874544),(1352,15532644956004581916740),(1353,1715922041469313106),(1354,869295345343144038),(1357,940937193274485744606053597269),(1358,12544348973408136634450),(1359,1148524020133961894),(1361,14020102025498287677499),(1363,38690238463179047670816828),(1366,138551351017513),(1367,14020102025497549430813),(1368,17047027777),(1371,12886376489),(1373,105565330604085),(1374,1026921332166959209),(1375,13872528066311071924311),(1376,1062975419295498403),(1379,138550679928885),(1380,140200686002345),(1381,106115422920880),(1385,9335115467919564652724),(1386,1531274456747122755),(1387,110512596828297),(1389,99517815881782),(1391,125352715067437),(1392,103367511405016791560798230),(1393,13909421561056030588988),(1394,869298635421351964),(1396,981896881436541108),(1398,7379400247656378327068),(1399,106114751733918),(1400,1026938369496260693),(1401,12215189557),(1403,186923151450197),(1404,12214730805),(1405,864796144097034298),(1406,14362787959),(1407,842272647462354972),(1408,12953436321),(1409,12482723893),(1411,37783433377474535756595260),(1413,118211795796151),(1414,118761685827767),(1416,316950433490340241070950596668),(1417,13134563722822712401961),(1418,124259512262803),(1420,1031423831543480348),(1421,8449581673792694313129),(1425,107599010100150317097525289),(1426,869299193835266217),(1427,2596457951153642076651117640908836),(1428,2596457951153310035264936822022185),(1429,124830999246169991707115590),(1430,2596457951153642117196160751337520),(1431,1031440325292630162),(1435,11544125607),(1437,1135009372893569078),(1439,9335083931726721204393),(1440,2190757759251544686370865824809028),(1442,869298093518225553),(1446,16980222140),(1448,1139536063003795501),(1449,911162558709727164258098479149),(1450,71335183677961896250147016),(1454,117659959279767),(1455,1139510223473844393),(1460,13171551798107648524348),(1461,38690238400132501983690840),(1463,14020102025498287956060),(1464,2596457948433226900589728927948841),(1465,7708197101385844333972135791304749),(1466,1031449121452834983),(1468,20771662155537440301522509057554415676),(1474,12148031600),(1475,126035239624317294332280917),(1476,1531279404482338889),(1478,972878135564689544),(1479,140203706032303),(1480,12953510000),(1483,12952928310),(1484,119309293994150),(1487,1044931881915941009),(1488,13422633001),(1489,109962437926952),(1493,118757994446981),(1496,13134590746619634556964),(1498,106115154280476),(1499,905324141758152806),(1500,864791745782644800),(1502,1139516820744904867),(1505,1044961019443880069),(1507,1135006073687089211),(1510,1139527816331051062),(1511,316950433490434824910536146980),(1512,1148518522240229545),(1513,7084252354570109820987),(1514,1148518522240180368),(1515,2596457951153826557604303691284509),(1516,34155954888289009623515181),(1517,107599010140682713744089156),(1518,125908712857797),(1519,139104060088493),(1521,100617260679327),(1523,1044961019846533253),(1524,1135037411917013169),(1525,13134590743870720876589),(1526,837755300987019325),(1527,7464550724837109141155108247576621),(1528,104466155495590),(1529,106115422937254),(1530,12544240882069076066377),(1535,114852565058374337016070204),(1536,110620845065370569225388077),(1537,124825944748214654507376690),(1540,139103053717600),(1542,113945981428171002585219157),(1543,14020102025499026227260),(1545,99517077930024),(1546,139101174456496),(1548,12215189569),(1550,105565331554472),(1552,12886376616),(1553,138550680387708),(1554,12080513065),(1555,115461003173990),(1556,15302459497),(1558,7084364968756828586048),(1560,9334894774494251368500),(1565,56826376503411644545925260),(1568,9335034389382376636596),(1571,7084387492801674715164),(1572,117110874587200),(1573,12886278197),(1574,968391030155264146),(1577,972895729294401668),(1579,6383334649110935617672),(1583,316950433490457343457825062972),(1584,576918748545432370003441057851),(1585,1878117049264963669),(1586,702630268661768220),(1587,56826192004436362800431132),(1591,864794494696235072),(1595,13134581738870489555012),(1598,17047134370),(1604,2760969),(1605,9335119974268373672000),(1609,815244452360765552),(1610,104465887043731),(1614,12618036868861838139465),(1615,1031423831544316016),(1616,13872528069060052295753),(1617,125356473090076),(1618,9297974257601974780028),(1620,911162558709727164258098618413),(1621,138550679928897),(1622,117659958689857),(1623,109963377180737),(1625,65289669010057028514988190),(1626,1139536064278995076),(1629,70126147101307335890870436),(1630,14631403698),(1631,1531292598621872157),(1633,13872528069059850985545),(1636,113945981374128907172192301),(1641,1148520721599053990),(1642,7084410014100092207265),(1649,12618104419557713666070),(1650,104465887043750),(1651,13208332681419566948390),(1655,8412580083309285474341),(1656,6752287546632903573640),(1657,309521886412743344003530326045),(1658,14295760937),(1659,117110874636352),(1661,871548476862227118711416021021),(1667,869298094726373546),(1669,14020102025498623172653)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d2c00884dd1475 0x12cc343864b0f1e 0x29c0a4863b0b4a 0x17640c488228023) (w 0x13741ef847703da 0x1e1c4dc85290a56 0xea41cb878f0e96 0x1b9c01b842d0d96)) (q (w 0x18ec259864b0f0a 0x112201ac53d0b4a 0x208c0c481c31512 0x10cc3a184770bb2) (w 0x18ec01b842d0d96 0xbda037c53d0b4a 0x1bc20282cd07be 0x9c416a8011006a))) (q (q (w 0x52416f805b04d2 0x4141cb83a9014e 0x1e3c37389b90e96 0x1a1c32587850f0e) (w 0x18ec2d282870966 0xd62d281288023 0x26e41c187871985 0x14f431d85a50aaa)) (q (w 0x1e4097850680b7 0x894366839b19c6 0x92c01b84ab03da 0xb541e6863b0ada) (w 0x169429e81890316 0x1dc40f6406f9512 0x31dc24382d50a3e 0x1c2438789b90f1e)))) (q (q (q (w 0x15b4125806f146e 0x14f431d85a51512 0x6240c583cd0956 0x364644862480df) (w 0xf9c51b84870bce 0x26e438787850aa2 0x16943ae87610dce 0xf3425580110a7a)) (q (w 0x1ae416a82fa813f 0x62404f806f0e5e 0x14f431d85a50316 0x3002037c3cd0956) (w 0x6fc1c082290df6 0x192c24381710d46 0xbec3128a890ada 0x1b9c36a870f0f0e))) (q (q (w 0x1d5c4dc82d505be 0x16c2aa874f0eb2 0x14f431d85a500de 0x147a037c3cd0956) (w 0x1dac113822d0b8a 0x121c365824b0702 0x7b4544856d0c96 0xb5437386d50f0e)) (q (w 0x1d644dc80430036 0xd402d89cd0e9e 0x16940378001031e 0xf34255853d0c76) (w 0xb4433987e68003 0xe541b38aee8037 0x6c3f440358722 0x1fa2021c1e3176a))))) (q (q (q (q (w 0x1be168805b800a 0x27e03780cb0fcd 0x1fec02c823100ed 0x98420484a70fe6) (w 0x1e0c250809f0ff2 0x143f4863f0522 0x1bc3f38ae5066a 0xbe44a987970d22)) (q (w 0x19dc3ff859f05c2 0x1de02188030ca2 0x264a04fcaef0729 0x5a4389809f00fa) (w 0x32841d582c0813f 0x167c04f87f30962 0x167c286863f0cee 0x27e31f86510bba))) (q (q (w 0x27c053c0cb0ff1 0x1bc3f3405b80b6 0x10c401807700b6 0x5ac50240438ffe) (w 0x16e5648035071e 0x14f41d583b1092d 0x27e19e80a080ef 0x27fa06cc0c510e9)) (q (w 0xd601a8b0106ca 0xb0a07ec36f05dd 0xc940504105941e 0x47e2ee85048233) (w 0x4a632083cd1655 0x2132096ca010141 0x5a41c9414b85aa 0x5c62d5852482c3)))) (q (q (q (w 0x17320b9c63b0e91 0x302429941bf8a86 0x19dc2f186168387 0x239c28187f683db) (w 0x85c27f8500842f 0x1b944c281ec842f 0x2820f6c5ad0cee 0x15241d24219834a)) (q (w 0x88611780a0843b 0x2e12111c0ad054d 0x89e19c82259366 0x6962dc81a50a2d) (w 0xb542bb80091091 0x9261908a5a845f 0x1afc1eb87c10359 0x2820d6c46508d2))) (q (q (w 0x160434e424b88a2 0x6bc05041b38366 0x98634089de835f 0x142134c1a90775) (w 0x1d446504271825e 0x2d4a143c59f1186 0x26b4050429384de 0xb061a180a0854f)) (q (w 0xb264cc8b4d0a1d 0x442166c6830e35 0x1e645c7410d821a 0xe441c78b0102aa) (w 0xe7c2b342d38672 0x200419b886085c3 0x31c45f82e085d7 0x11c42c42e1816e)))))) (q (q (q (q (q (w 0xbee064897685ef 0x2f7c33384f51915 0x6d40be42fd8686 0x3ea042c08506ce) (w 0x287c49540a98152 0x6d6224809282fb 0x203a187c4310e76 0x2032192c869000e)) (q (w 0xcce003881d1416 0xc6c085c10b0141 0xccc06c88670fd2 0xb4416d82dd064a) (w 0x19c06c806e8667 0xc9419983050606 0x12bc16e82db05a2 0x25cc40e40678952))) (q (q (w 0xf6206cc0071036 0x219c1ac82651362 0x2840bb887b04ae 0x315c0fb887f0b72) (w 0x1de413d81c9141a 0x3ec05c8b0102aa 0xcf45e6417780b2 0x187436c827484cb)) (q (w 0xf2c1e780690e0a 0x1c342b785710bfe 0x1cc3cb879f0dce 0x17745b485dd0a7a) (w 0x1fa4132888109d6 0x724044808b018a 0x21d40508c57037a 0x16e443d887f10d6)))) (q (q (q (w 0x21bc02c8aef141a 0x2f62039c32501b2 0x220c03989b1051a 0x283443f85b910f6) (w 0x38406e8aef0ef2 0x19c323864902ee 0x21d44378af300b2 0xb6c19280d910ee)) (q (w 0x12cc25482dd05a2 0x32400c84a1095e 0xb7416880d910ea 0x273a033c4af0952) (w 0x160c0f585bf126e 0x2bcc02c806707aa 0x36443b887510de 0x12bc25082d105ba))) (q (q (w 0x282033c4a90966 0x16401e40738472 0x305206cc1f703f2 0x82c05040dd828e) (w 0x5de5de8b84828f 0x2f42094c1290e41 0xb5443f420b852a 0x8364da820c8473)) (q (w 0xb6c457800515f1 0x9d634480a084cb 0x218211cc239115d 0x384389427b85a2) (w 0x9961328860851b 0x32c43043038186 0x22bc19ec2db0667 0x71c2c58b9e8683))))) (q (q (q (q (w 0x9742538c5f17aa 0x21fc00383ff052a 0x13c432881a105aa 0xbfc495846b0692) (w 0x21841818801112a 0x25a21a1c8af05b6 0x19f429c43498c6a 0x190c4df80f10146)) (q (w 0x31c1598c9314ce 0x82c362829517aa 0x24b41a18239016e 0xb6c4308341120a) (w 0x31c1064239915e 0x8e416d8861041b 0x99c12a4239915e 0x2bdc32186e10e56))) (q (q (w 0x218405b82af002e 0x21fc063800705b6 0x139c49682d5041a 0x218444a82ff120a) (w 0x8e40a4868705b6 0xcf445783031002 0x2d7c4954239915e 0xc1418680a110c2)) (q (w 0x95618188010612 0x5f6495817d17ad 0xc1643f8b910471 0x5f6181817d1001) (w 0xcf60b484bb0a65 0x1d4502823702c1 0xb2c49640758986 0x9461d89a6846f)))) (q (q (q (w 0xa640d08017003e 0x95405089a50536 0xc0c40082f90612 0x7e11c837d112a) (w 0x1ca461481a907c5 0x32fc4d48911074e 0x1b8c2c583031002 0x200427384af18be)) (q (w 0x1e7448286790606 0x24ac328867912ce 0x2414181880102ee 0x8dc44a83050c7e) (w 0x298a12ac01f0472 0xc0c40089211852 0x5f2165c8df0962 0x284258833500b6))) (q (q (w 0x293461482cb11be 0x324c00b81cd0046 0x24ac32880b7018e 0x18fc482889502ee) (w 0x7c11c8237060a 0x7e182827b04aa 0x2e5c00f82d10665 0x10d4020401f8472)) (q (w 0xdb4370801680b7 0x21fc496801f107e 0x31c19188af05aa 0x7e132801f041a) (w 0x2b2c0438283081d 0x1cb465040878646 0x5de25885a50756 0x26620bec36d1435))))))) (q (q (q (q (q (q (w 0xb5c412420d8cfa 0xd5c12c4237803e 0x9563ad80a08473 0x209211bc23710fd) (w 0x22bc12cc01f05be 0xb24106c20d04cb 0x22bc11385f50186 0x22fc00b422784b2)) (q (w 0x22ba13dc0b7018e 0x9ec11342c985be 0xce413242278cca 0x26244964227844e) (w 0x24fc16b891110fe 0x99600f88250a9a 0x21fa165c96f1259 0xcd413d430385ae))) (q (q (w 0x2e1c56f827b8142 0x12bc13284e50f0e 0x28942b242658cf2 0x120423d83a70c46) (w 0xb2c64f80170a8e 0xb5c43f8295018e 0x2abc3ce86e312fe 0xcdc1918801112a)) (q (w 0x9644578265044a 0x209433c84af09ca 0x10200bc92b003e 0xa14112c0a301e2) (w 0x2a7c47c816104a6 0x5a44cd829506c6 0x5c4968237003e 0x89c00f88250592)))) (q (q (q (w 0xcd40504161920a 0x8de19d80a0844f 0x28212cc2810141 0x9fc05041a18342) (w 0x68e0d180a084cb 0x28213fc32b0141 0x8541a542818bda 0x8ee11d80a0850b)) (q (w 0x83a108c2150421 0x9f4050420f842a 0x8d611a80a084fb 0x1b2164c2150bed) (w 0x9e4050406d842a 0xb2e4d380a084f3 0x282128c21504a1 0x1f4c050406580ca))) (q (q (w 0xc2654380a0860b 0x282195c7cb0141 0x266c0504333950a 0xcee46380a0866b) (w 0x2821a0c215166d 0x674050434396be 0xd2e37580a0833b 0x2821a7ca310141)) (q (w 0x27dc0504351943a 0xd8629b80a086b3 0x2821b5c21519dd 0x27bc050436f99e2) (w 0xdf645f80a086f3 0x2821bfc8c50141 0x85400a438189c6 0xe0e59280a0802b))))) (q (q (q (q (w 0x2820e3c1c70141 0x116405041b18362 0xe2e10a8bc6870f 0x3ca11fc23f0141) (w 0x69405040f3842a 0xb8617080a0834b 0x212050c2fd0141 0xc045e94085842a)) (q (w 0x89c11f8334842b 0x1de1d98076847f 0x159a17ec0c715b5 0x2212180c1af0502) (w 0x11ea1cbc27f044e 0x14414439988b6 0xe7600f88248737 0x85a1d1c00710ed))) (q (q (w 0x92c4e2421789ea 0xc1414e8a94874b 0x254c3aa88ba8753 0x98c36243af8bba) (w 0xee64b687e8876b 0x2c041af8279071d 0x6a096c09f025a 0xd7e5da87e905ae)) (q (w 0x1be16e806f0fc5 0x1fac20480750fe5 0xd7c401863b010e 0x1d6400806f0fce) (w 0xcd403a82d70fc5 0xee403787e702d2 0x2c6431a82e080eb 0x173c2ee87ff0666)))) (q (q (q (w 0x253c4ab8a9b05c3 0x2b9400b89e10f0e 0x19e4272806f0fce 0x1d4257835f1006) (w 0x30344f04017900a 0xd7c401867909ca 0x20044028075095e 0xd7c401801718ca)) (q (w 0x26cc05b865c802f 0x5c16a87ec80eb 0x31c12e810c866b 0xcb44368c95069e) (w 0x9c2086c36d0fce 0x339c64e82f50a86 0x1b9c4a781f10fe6 0x192c3c287870376))) (q (q (w 0x8040fb858b037a 0x97404481c700a6 0x1fa400381a10416 0x1f9c16f82d50fc6) (w 0x19ec31d87ef05b6 0x139400b87ed100a 0x9c663284df09da 0x14c3f58c610401)) (q (w 0xa545ea810d04ca 0xb543f187e90342 0x3194154867b05be 0x5c3f688050c76) (w 0x5c3f6814304e2 0x9c616f87e284cb 0xc5c5f687e715fe 0x1fb4132831305eb)))))) (q (q (q (q (q (w 0x6dc52f4265802e 0xa5400380270662 0xb6c0dbc7e70622 0x129c25887fb0fe6) (w 0x5c3f68265095e 0x1fb424481b684cb 0x55c3f441b7802e 0x55e0db8039066a)) (q (w 0x4bc276864d00a1 0x2b84330865b1456 0x1e1c0dd8957193a 0x2bb42cd864b0f0a) (w 0x19ec31d87ef0fe6 0x5c3f684a704ca 0x6f42c3817280a3 0x2a8c32d87eb19a6))) (q (q (w 0x18ec325878712ae 0x201425382650cf6 0x1f8a097c0170fda 0x163c2ce87ff1636) (w 0x14602884c3025e 0xc5c5f6810d1009 0x5c3f6829500a2 0x55c03d87fb0fce)) (q (w 0x14600b87ed0622 0x1e744bf84871001 0x5c3f6867b0cc2 0x14425784e504ca) (w 0xb6c00b87ed05ea 0x222028c0170fda 0x253c3c281bb03e2 0xb6c3f6410d8f0e)))) (q (q (q (w 0x2b820abc017025f 0x1ffc0dd860115da 0x35c32581370f0a 0x26fc2c58801069a) (w 0x299c02281cb0dc2 0x1a1c257863b016e 0x200c0638361049a 0x20145ea805300a2)) (q (w 0x1fa40ab87e7052a 0x5c3f682df0fc6 0x190c11289be80a3 0x1b1405b8a67032e) (w 0xa54063820b17aa 0x1f9c02882710fd2 0x5c3f6880502ae 0x14600b87ed05aa))) (q (q (w 0x4de00b82710fd9 0x1e020abc3711009 0x55e402815700fe 0x311c05b80c718cd) (w 0x14417c813702ae 0x23f41a54017802e 0x14c16c874d01f2 0x1fa450781d3184e)) (q (w 0x134c16f87e305aa 0x199c5a686710fee 0x1463328017100a 0x2cba09bc657042d) (w 0x2041d6861b015e 0x1441af87ec82af 0x4be037812e80a3 0x65c32182510305))))) (q (q (q (q (w 0xb6406389690e9a 0x1f8c3f481d3052a 0x26c40282df05aa 0x14409787e7147a) (w 0x2012028c657002e 0x14414e801702fa 0x1f9c1ab84ee8137 0x1f8c16f82dd0fda)) (q (w 0x1fb2028c0510136 0x1fa416a82d70036 0x5a4182401b80a2 0x2c8c2f28b6e80a3) (w 0x273a04dc9571372 0x160c02c81eb0b7e 0x69613e81a482e7 0x129c31e87830ffd))) (q (q (w 0x1f8c0e980bb0046 0x25b43f6821505be 0x1f9c400801708e6 0x6c4018651025e) (w 0xf144d740bb900a 0x1f8c02181a90b0a 0x1fa416a82d70fda 0x200400b88050176)) (q (w 0x1fca021c12f0fce 0x734204874d0366 0x1d401180b7044e 0x1fb43f187ff0102) (w 0x18fc16a82d70dbe 0x1f9c400801708e6 0x6c4018651025e 0xc2c17040758086)))) (q (q (q (w 0x19dc62f850d05f2 0x1394328812f0fce 0x10c257801b1006 0x1fa400287e30b5a) (w 0x1fea05dc80100ea 0x2ec31e88051312 0x1d43f4812f0fce 0x8c1a387fe8177)) (q (w 0x1e740e9800712fe 0x85416f82610fc6 0x5c23980bb0fda 0x1f9c400801b1006) (w 0x1d43f48043025e 0x59410783048037 0x18140ec81d705de 0xc8c14b835717e6))) (q (q (w 0xb5c04387e28087 0x1f9c00b80430fd2 0x10e00d87eb025e 0x20143f1817d0fd1) (w 0x10c3f682df05aa 0x1f9c00d87eb052e 0xb2200bc017025e 0x5c053401b8846)) (q (w 0x10e3f68143002f 0x262a00bc0170fcd 0x1bc00b40758532 0x249c12140178086) (w 0x10e31d85e50b1e 0xa3a037c5a50a49 0x1c343c7870f0e06 0x250a043c3a70f1a)))))))) (q (q (q (q (q (q (q (w 0xb7409040a7861a 0x79404784448177 0x24b40de82670c3a 0xd5c5f9838d0e32) (w 0xeac44c81630872 0x13b426f801705f2 0x296c2ab824309ca 0x1794589809b0492)) (q (w 0x1e4436888d10316 0x1c343c389571372 0x12bc028408f8f1a 0x13c40538b871132) (w 0x255c2ee8255002e 0x18a42d3808f0f0e 0x31f2028c92d125e 0x2264191808f9366))) (q (q (w 0x2494061801712ce 0x18a43c3895700a2 0x1464978a1f125e 0x5a053c03b1561) (w 0x89c1c3412182c6 0x2ec414412f9166 0x290c3c340bb8076 0x1794314832109e2)) (q (w 0xec414818b0b4e 0x50c5a8892e8287 0x22cc09780bb002e 0x2ee12d8925014e) (w 0x32c48480510d55 0x23a028c03b1052 0x20a412080bb0672 0x22ca01dc0510076)))) (q (q (q (w 0x2dc201dc03b014e 0xb744324051887e 0x2e340e3408f8076 0x1645c6810c814f) (w 0x292c0d640bb8986 0x16140e98081123e 0xec38b410d93f6 0x23c441839b1166)) (q (w 0x4be25e8172811f 0x23a0a1c0b91159 0xee01d886505a2 0x5a047c237002d) (w 0x27c1ca40c5818a 0x2a4075416384fa 0x57c00b40eb80a6 0x5ce394887682bf))) (q (q (w 0x1cda0bec6850739 0x2dc07781ad93d2 0x12660c85770092 0xa54024899d0075) (w 0xf1a024cc190aee 0x8d42388ac1081a 0x26cc0c8807501e6 0x98c66985c10fc2)) (q (w 0x75c1eb857d0076 0x87439b80e30fae 0x2dc07d80cb018e 0x3ce60c8577052a) (w 0x31c39b80ed13d1 0x15dc02480f3016e 0x31c2bb40499832 0xe1413683d081e7))))) (q (q (q (q (w 0x1cac0dd86f915c2 0x1d1457b851b0e42 0xbfc357814909ce 0x22c1ce880d0d0a) (w 0x115c01d899d19a6 0x30c40d8017094e 0x20741a6863d0196 0x75c06b80e30586)) (q (w 0xa5405b873713d2 0x1241ee8c190aee 0x283c01d404981e6 0xa5407782c68117) (w 0x1cda079cc190aee 0x1cda010c1750042 0x13e0278ad703aa 0x206c36b800f1041))) (q (q (w 0x6f439b81810196 0x3cc02788150042 0x12460c8577004e 0x4242bb80c7103a) (w 0x15dc01380f3009e 0x2e22010c0491832 0x14f42c7803b0252 0x2240ea8104809f)) (q (w 0x205401f897481e7 0x31c010854b009e 0x32c40d8c19137a 0x124244807b0aee) (w 0xe743c38486807f 0x1ec253808d129e 0x1f842a3800f0912 0x5c010803f1042)))) (q (q (q (w 0x206c01d80f30186 0x26f406387370196 0x15dc14a80270092 0x27841ce403f9832) (w 0x115423d894f0f0e 0x1a1c27384af0932 0x207407180fb0d8a 0xec079807f007e)) (q (w 0x31c40d80170e6e 0x26f401080cb0186 0x15dc01382950092 0x20c31c40219832) (w 0x297c25e84930072 0x8460c8577052a 0xfe3288b10804f 0x3c4163857f0cd9))) (q (q (w 0x306401d8021052a 0x9e013807b0aee 0x1262c580cf1825 0x154024823d0c95) (w 0x30642bb8295133a 0x18f401380210942 0x253c57b40498076 0x84250864b0f0e)) (q (w 0xe7202ac4e70c7a 0x131402480550b2a 0x126239881d0042 0x31c05b80f10359) (w 0x1f842a3800e80ab 0x31c02a89bd0e6e 0x1e1c4a78b891042 0x130c40a8ba30c96)))))) (q (q (q (q (q (w 0x8425085770092 0x306440e84730c7a 0x32c40d400f82fa 0x3e2bb800f0093) (w 0x192c24f8c630f0d 0x12842bb80550c76 0x12ec273868701c6 0x306424480951746)) (q (w 0x9c010800f097a 0x860618016801f 0x5a007c577001e 0x9e0618af709ce) (w 0x151202ac4e517fd 0x28142c4839304a6 0x20426181f1009a 0x208440a858b074e))) (q (q (w 0x15ac3258479160e 0x18f42538457157e 0x56440a404d8cee 0x12ec405863f0ad6) (w 0x25fc026881d1312 0x1e5c3ce81bb0dc6 0xe7404286770dca 0xbe4413801709e2)) (q (w 0x20343288337044e 0xec19c88270646 0x2a9a026c80f132a 0xc3a041c6790ca2) (w 0x1af435d82050206 0x4ac01982e705d2 0x1e2019c291056a 0x7143668731036a)))) (q (q (q (w 0x81c102810301fe 0xa4417382e90572 0x24c08e847680f3 0x13c43d588110d62) (w 0x47421c40858e96 0x21450184490e72 0x1e8440882e30412 0x1e7437187a30d42)) (q (w 0x110c1ce408593be 0x236224873d0862 0x8ac22386110d69 0x1c742d983e508ee) (w 0x10cc31689a9082e 0x149c0498117022a 0xbb4081808d12c2 0x1e41a98355010a))) (q (q (w 0x18fc1488cf30066 0x1eac40889891016 0x1e5c0a786910ca2 0x1e843a587a30daa) (w 0x277c3ce86e30732 0x207425784f10cf2 0xce40780830076 0x12bc0198b070739)) (q (w 0x13c411382f9009a 0x20343288337002e 0x203c19c88270646 0x3c4074033801e) (w 0xce0198048809b 0x20744c4863f1015 0x107c47e40798076 0xc2c4ef40838a6a))))) (q (q (q (q (w 0x23630c880e810b 0x2122049c01914c1 0xdc401d40958296 0x33e337803a8187) (w 0x22c2079c6710075 0xb9207fc84d0266 0x7340c141038962 0x1d5c4ac89aa820b)) (q (w 0xe42084c3ab0aae 0x7642a241158646 0xb4416e81e8822f 0x4a62c4803a823b) (w 0x19dc32884f104d5 0x9f410980728267 0x13ec00b414f8596 0x5d606d874082b3))) (q (q (w 0x27520bec1790c71 0x27a20d6c547033e 0xdb401d41b581c6 0x71611f803a836f) (w 0x21ea0eac9b10075 0x217c01d890d1312 0x76600c863d0c7e 0xdec48180850611)) (q (w 0x2abc00b80d1066e 0xd8c169825d1246 0x34642f89570076 0x21ec16880c710bd) (w 0xd401d41e5800a 0x30a41ad8940806b 0x7c626083be83d3 0x3f2102c66d0075)))) (q (q (q (w 0xb6c11740fd828e 0x17ec2ff88b6840f 0x82e4b6803a8413 0xa5467281350589) (w 0x3f607e803a826b 0x33a107c6851241 0x85630b82138bf2 0x21820a1c2fb0285)) (q (w 0xb44192420d841a 0x9a210bc84d156e 0x534452421d8b72 0x3e16f800e844b) (w 0x286a093c01f024d 0x13d44cc422b852a 0x8f626186b2846f 0x64a11fc70b0449))) (q (q (w 0x2040d941938352 0x85e10382168367 0x6e2120c4a50e3d 0x1a0c0b841b989ce) (w 0x90e2d1829282e3 0xb3208fc5a1023d 0x9bc0f6424d8b5a 0x5b6320816c83db)) (q (w 0x1a20cac64f0329 0x1a0c16740698c1e 0x9561b1803a84a3 0xea12dc35d0075) (w 0xdcc01d425d86ea 0x9961b2803a84c3 0x5a01dc3670075 0x2d400b4107820e))))))) (q (q (q (q (q (q (w 0x9a619b8016816b 0x5a135c33f002d 0xc9c00b426d868a 0x5760ae801684e3) (w 0x5a092c125002d 0x54400b40c18182 0x5e0a9801682a3 0x442087c113021d)) (q (w 0x44c03541118226 0x1b6089806c80d7 0xa1206ac11301a9 0x44c28741538226) (w 0xa162fc82048227 0xa4e386828f8c2a 0x5c04442b58f1a 0x3ca00bc533096a))) (q (q (w 0x98404442cb84ba 0x30405a8766859b 0x13946068346816b 0x81424880f2859f) (w 0x29622680a485a7 0x1852170c5790409 0x6dc06742e38426 0xeac25883d285cb)) (q (w 0x1d5c4ac8bf485cf 0x192c310862317b6 0x12c41d582e70f0e 0xb9e45586770b4a) (w 0x34c0738c270ecd 0x119467a880f02b6 0x18fc453884d10d2 0x192c55f89e10032)))) (q (q (q (w 0x37c077836e81a7 0x22ac12b8afa81cf 0x3124055819b176e 0x6420adc0cb109a) (w 0x5c429c41918422 0x177c61382330906 0x644455803d031a 0x7dc05188af0b16)) (q (w 0x3b4077808903fa 0x2e645f181b704c2 0x18f405582c3137e 0x31240e580c91772) (w 0x314065884d0636 0xacc0f1832507ba 0x22bc0ad86e08157 0x2ae62480ab113e))) (q (q (w 0x72c05580e7058d 0x2ae0648c491772 0xe52076c59f1951 0xb5c42440ef82ba) (w 0x284a0adcaf31012 0x26e2d3809b0f0e 0x192a0c8cb8713cd 0xb4442b419b95c6)) (q (w 0xb1e1038aba83fb 0xba601d82650111 0xe52176ccab1161 0x21ca177c12104d2) (w 0x14c17441fd83fa 0xbdc1d58b4085eb 0xbee31086230032 0x158a17fc2d710f5))))) (q (q (q (q (w 0x94c5ba821d0592 0x16e40c981a90c02 0x4220c9c005034a 0xe4a10ec5df0316) (w 0x4a4067425384aa 0x1416e8826861f 0x181414a831190c6 0x36c063877a8627)) (q (w 0xa5467282c503ae 0xb242cc432384aa 0xa941518764864f 0xcb616a887a8547) (w 0xc2e440830b10cd 0x220219ac2e9019d 0xcde31e863f000e 0x4ec03684290a71))) (q (q (w 0x3640e48089089a 0x7ac070819315de 0x64e25d81690e26 0x215a0e4c255019d) (w 0xdf43a041eb88ce 0x248c16080c7016e 0xd3c64a8740867f 0xb5443d81b7018e)) (q (w 0x31c3a0434584fe 0xd1e14a82c501b6 0x18f42538abd0265 0x5340078007038e) (w 0xd1c651835384ba 0xd1e19f83451126 0x841a986e1001d 0xd14449833f068e)))) (q (q (q (w 0x12ec020433f865a 0x32c19f8920868b 0xb0e13082c2867f 0x65e0d381970e81) (w 0x8aa0d3c2731241 0x1b840ba4347836e 0x2dc3a04175858a 0x25fc325858b008a)) (q (w 0x14c00384a70c7a 0x5240d38384808b 0x1bcc1a6833f062a 0x98412e8089008a) (w 0x83c065814d018e 0x28c02040458042 0x26fc0e580f103ee 0x1b1405b81970e82))) (q (q (w 0x9840448053008a 0x31c0ba80c704ba 0x1161968295001e 0x2d120a6c28305d1) (w 0x9e4391417582d6 0x1aa0d3c38f0722 0x964174406b8856 0x4d612a8134841f)) (q (w 0x222196c20b10f5 0x8aa083c2f1020e 0x1534614882101ee 0x3de02288ab06b6) (w 0x64a178c29701f9 0x195c02288ab032e 0x243406380b70e82 0x1b943ce86e315ee)))))) (q (q (q (q (q (w 0x240c27889210cee 0xd411380210196 0x15ac46e82d71042 0x248402288ab03b2) (w 0xdf20c9c0cb1206 0x22ac4ab86e5044e 0x1d044908677008a 0x240c27880c7016e)) (q (w 0x192a0cbc0210196 0x21ec07b823d15e2 0x1e1c2b5819311ba 0x7640658903032e) (w 0x248433b80451156 0x1b8c013890c81ef 0x19dc11386e50f3a 0x114455803504d2))) (q (q (w 0x64e49080f709ca 0x20840c981e5025d 0x12bc32589e10a9a 0x24840b888dd0cee) (w 0x11445581d901ee 0x64c06589028327 0x24844c180208327 0x64c3c3895701ee)) (q (w 0x224c06882fe832f 0x248433b82a90216 0x20840c9878701ee 0x1144558197006a) (w 0x89c4c1826881a3 0x64c3c3895701a2 0x114455892101ee 0xce409a82fe81a3)))) (q (q (q (w 0x11445580d11246 0x248c19c80351042 0x11602288ab01a2 0x34619d83e9034d) (w 0x11442f82d10659 0x64e17480f281ef 0xd20cbc4f50679 0x17c450d4035813e)) (q (w 0x22ac0228206813f 0x83c1c8404581ee 0x3de047815d072a 0x48412d82710721) (w 0x766141838c834f 0x2fc20f2c1290d89 0x255c5b9420f836e 0x229a17fc7871372))) (q (q (w 0x8455b432d8c7a 0x3ca19ec04d0677 0xcfe1028533076a 0x9740eb802f0071) (w 0x297c1988b0d138a 0xd4e1868884805f 0xc4038809109ed 0xcfa018c6a50ed2)) (q (w 0x17740c84071857e 0x129c31e86770123 0x169c45388af06ab 0xcf411284f1008a) (w 0xa5425d802e867b 0x130c10e889e805f 0x22c41d2820d00e2 0xaa42d38225067a))))) (q (q (q (q (w 0x2adc4b1802f114e 0xbe55b80cb008a 0x222038c4f106a9 0x222030c26100c2) (w 0x3cc13b812904ba 0x13d4066420d840a 0x238416086650cce 0x134007802e819b)) (q (w 0x8760198a82805f 0x1942618059014d 0x22bc1738677113e 0xbc42682c702be) (w 0x2afa032c021044a 0x253c3c388af0cee 0x13c410b84a715ee 0x8ec0358072814f))) (q (q (w 0x11d42a8406b818e 0xa443ce877f110e 0xbe41cb86610ca2 0x160c209853d00d6) (w 0x684278820103ee 0x27ac146406b80b2 0x125431c4073838e 0xa414c81811966)) (q (w 0x59c07a894503c2 0x160c04e807f00fa 0x11410081f700d6 0x1cc02c84b90342) (w 0x1c192863f0322 0x19dc1aa889f114e 0x78c17385dd0b3e 0x89403280a709e2)))) (q (q (q (w 0xc92014c045005e 0x22ba032c63d0c7e 0x73c16140298052 0xbc05582c680d7) (w 0xa4065884d0052 0xd2c1b787668053 0x4a412e808900a6 0x74c16c820501e6)) (q (w 0x9dc045404f809e 0x114027889f01e6 0x21341638217005e 0x13e01488b10142) (w 0xb1c02780ab0449 0xa445880a1109a 0xb9c4574029805e 0xddc09e8712809f))) (q (q (w 0x814079826319aa 0x13e027889e80e7 0x1f612082b703bd 0x4ba03fc04f0449) (w 0x30c039408b818e 0x167c038409d84ee 0x27403f40a1915e 0x1134166407f805e)) (q (w 0x3fc05a85390dc2 0x130c0af8021171a 0x1c02780a100b2 0x195c112802f00fe) (w 0x253402d404f808a 0x3cc27f826319aa 0x16e25d833f040a 0xdda03fc0b70691))))))))) (q (q (q (q (q (q (q (q (w 0x27606787d904be 0x271415782ad0209 0x31bc04e81290422 0xafc0418662813b) (w 0x1f403f809d13d6 0x31bc197805b114e 0x89443482d1109a 0x22c400f80290bbe)) (q (w 0x227c022802f009e 0x20e0c689c880fb 0xf340b686130c95 0x1d9a04ec4b10b3e) (w 0x4e41088c2d0306 0x8ac0e9807f04c2 0x31bc063832f013a 0x1c041884d052a))) (q (q (w 0x1943de889f00fa 0xa42ef822503c6 0xbc02788b1003e 0xcbc039407d808a) (w 0x21a4168884d18de 0x1f4017804f1162 0x95c0db8b0280ff 0x7c014820d01e6)) (q (w 0xbc03f807d008a 0x1ec5f180608053 0x32d45db81cb0dc2 0x2dc0638c2d0ece) (w 0x1224014884d052a 0x130c02c807f000e 0xbc02788b100fa 0xb4442680cb0053)))) (q (q (q (w 0x167c093404f90d2 0xa4055804e80c3 0x9743e34029805e 0x1f60108206809f) (w 0x1c62cf80711959 0x1fe176807d003e 0x2862cf85dd0335 0x1f418c84f1003e)) (q (w 0x1c253863d0cf6 0x1b1405d8006814f 0x2ec5c480cc8177 0x253c103829500d6) (w 0x18f43428abf0f0e 0x29c00f8007094e 0x1ca03fc22500fe 0x9dc0618489000e))) (q (q (w 0x122400382d510de 0x13c417d8176814f 0x29c258807d0632 0x19ec112859f0bba) (w 0x1c176807f003e 0xbc014807f0912 0x2d74389407f808a 0x2540388020814f)) (q (w 0xbfc650407185b6 0x30e33d85a50756 0xa2038c071003d 0xd1c44440cd85b6) (w 0x1e0c05d8651017e 0x1c31e84a7157e 0x2400f829500d6 0x1c31e80c3019a))))) (q (q (q (q (w 0x11418b867b00e2 0x252038c029005e 0x332455f40cd85b6 0x15f400f846b0bf2) (w 0x40e982d90692 0x129c1ee83ab07ae 0x7a4235864a8003 0x31c05b877b194a)) (q (w 0x1ac00088e10176 0x129c176801d052a 0xbc03883371226 0x1ab2000c0450052) (w 0x15c41c281450282 0x1a406783cb069a 0x15445f783b10bf2 0x1b9c37c88870e1a))) (q (q (w 0x1e5c3d1879d0f3e 0x19fc2c686e5151a 0x14f418b85e504e6 0x33200ec4f1008a) (w 0x303a034c489000e 0xeac061862113ae 0x19ec18b85e50b4a 0x22c31d801c80d7)) (q (w 0x1c65780590042 0x403484bb0912 0x114014806b005e 0x1c176802f003e) (w 0x89401780010912 0xb54014400180fe 0x31c56d81f4803b 0xb6c00e88490582)))) (q (q (q (w 0xbc014800103c6 0x30c4039805a803b 0xd84103405b85aa 0x401481e3003a) (w 0xa14654401d805e 0x129c55f878d0e1a 0x1a1411282d50746 0x1142cf801d0052)) (q (w 0x16a00ec02f003e 0xb6c00e8489000e 0x32c014802f0002 0x1562000c029040e) (w 0x761548269026a 0x2202014c20b1015 0x96c08a402f8416 0x1a6113813480b7))) (q (q (w 0x56a035c2670429 0x40e280718566 0x1fe16b882680e7 0xe743c184a10081) (w 0xe5432882e90146 0xcc190880d0722 0x5a4038802100b6 0x18fc000804505ae)) (q (w 0x56a02dc07f00e6 0x84c596407184aa 0xbe442582670ca2 0x56c068810b04a6) (w 0x169c33b85dd05ba 0x1c45cb81c502d2 0x16c0008045038a 0x77414f82c480e7)))))) (q (q (q (q (q (w 0x9e418980df03e6 0x9541c982590612 0xa4039888102d2 0x1a2a039c05b0002) (w 0x150402e805f082a 0xebc369862f0a7e 0x8443f867704de 0x2cec3db886b00e2)) (q (w 0x96c12a830b10ce 0x179402d8001069a 0x17e02280730316 0x188411e84010f05) (w 0x194459383af10a6 0xbdc17c82691096 0x156406281a70722 0x5a402d82dd0cee))) (q (q (w 0x114039818b0002 0xbac1c8408b80be 0x40b4808b05ba 0x1dd410a408b80be) (w 0x179433b826f0492 0x17c0458b970b4e 0x4039805b008a 0xbc02d80010052)) (q (w 0x3aa014c00100b6 0xb4442d402f8942 0x1024433405b8746 0x17e168811d10ea) (w 0x212c429840905ed 0x29c07584bf00be 0x2bbc1778afd02d6 0x21d2039c175011e)))) (q (q (q (w 0x4ca045c27505a2 0x212c42982f70956 0x30a433b808b10b6 0x3aa045cafd003e) (w 0xbc0c840a3897e 0x167c33b8afd09e2 0x28e0b580a2805f 0x17940b5802f008e)) (q (w 0x5a017c17502a6 0x1cc0ba84bb024a 0x99412a825b003e 0x417480290076) (w 0x29c051808a802f 0x1ce0b58175044e 0x10ec33082930f3d 0x12ec25a804109ae))) (q (q (w 0x1cc0ba82f90083 0x7c33b859f0bba 0x95412d8029008a 0x4174816b0076) (w 0x2c0c4254073802e 0x10401780448117 0x96c01486770b3e 0x4174816b04aa)) (q (w 0x1cc19080450bca 0x3cc014801f002e 0xbe2cf801e802f 0x1b2020c0171845) (w 0x4ec29a80250852 0x15e4100402582d6 0x814084818503ee 0x244c3ed85df013a))))) (q (q (q (q (w 0x28c4708907003e 0x5ac31f8053014e 0xec577802f1102 0xbe1748175044e) (w 0x1ba426b8103120d 0x8c429980cb11c2 0x11402984bb04ee 0xbc0b588810c7e)) (q (w 0x225c0ba82910082 0x5c440825b05d2 0x3cc02280010052 0x11200bc0010416) (w 0x2a0c00b402980c2 0xba40b5839504b2 0xbe00083b70002 0x65c25d820315d1))) (q (q (w 0xbc19c80708083 0xbe07980170002 0x1860ba82e9076d 0x21ba039c4bf0385) (w 0x16c16888750106 0x1040b48005014e 0x5a40b18005003e 0xec06e80610672)) (q (w 0x3ac29780248083 0x198a02dc00502d2 0x16c012844b11fa 0xba4135816902c6) (w 0x400b802f00c2 0x12ec1018856804b 0xce40208025032e 0x4017816900c2)))) (q (q (q (w 0x1cc0798017008a 0x600b800102d2 0x9fc1a78c951385 0x188c54e4017836e) (w 0xc343ce8c5f0dc6 0x19e4278865112ce 0x26a012c5a7095e 0x6dc00b8331065a)) (q (w 0x12bc55b8025110a 0x203c45884f10cf2 0x8940008045011a 0x13c13081fa802f) (w 0x38c5d58c5314d2 0x28240078016804b 0x2ada00bc00f19ee 0x284a00bc017074a))) (q (q (w 0x26e44ac87870d36 0xbe34184af0eae 0x1dbc01882450a39 0xe6412180030d1a) (w 0xecc368894f0e1a 0x155c3c887870f1a 0xbc5898645030e 0x177c13784f30b5e)) (q (w 0x169c44d87bd0d06 0xdac45784e7095e 0x114000833b002e 0x5e06582248007) (w 0x1340078ab70006 0x19e42cf80908007 0x12bc27281e300ca 0xc6458801f005f))))))) (q (q (q (q (q (q (w 0x27a020c43f051d 0xb941b481b7053a 0x1e1c4ab8307110a 0x19e4163806701a6) (w 0x22c42ee859f109a 0x32c00f8031044a 0x40018031044a 0x1c340204031808a)) (q (w 0x12f41fd404d8f1a 0x10ec1ea80590b06 0x3434c8487195e 0x24fc1d18007095e) (w 0xc645ff879d12fe 0xb542cf84eb0bba 0xb6c1178021002e 0xc40008003008a))) (q (q (w 0x1e743138a90809f 0x7a02dc66116f2 0x362027c003009e 0x82416581ef038e) (w 0x1c5db893b0a36 0x14b447082d51102 0x1b9c3a581b91302 0x167c32587850f1e)) (q (w 0x1a1c02288cd0fb6 0x139c0a484af066e 0xc410381a10042 0x894000804f0006) (w 0x81a027c003003e 0xc6018804f0196 0x26fa027c2c118dd 0x1232030c0b501ce)))) (q (q (q (w 0x182039c12b0a36 0xb44434832510fa 0x1e1c4a7804f109a 0xc0f180650c96) (w 0x1142cf86830062 0xaaa030c001095e 0x2ac434404f809e 0x8940188003009e)) (q (w 0x13e001801f00c2 0xbf41a1406185aa 0x10fc1714083840e 0xc0308082811b) (w 0x892018c04f0062 0x114458802f018a 0x260048094805f 0x13e1d3872910dd))) (q (q (w 0xbc16d80210011 0x2942004c0010006 0x7a017c64b0bfa 0x1512004c0030012) (w 0x21a40e981ff057a 0x154c2c1853b05a2 0x1644dc870d17d6 0x192c44f87870f1a)) (q (w 0xa42ef8683050e 0x411284af115e 0x63400181e300ca 0x114018807d109a) (w 0x9b46374061818a 0x24001807d00c2 0x18600f80028013 0x1f62c7863b14fd))))) (q (q (q (q (w 0x14a434781310859 0x87c56a83990886 0x1b9c4a7874b006e 0x1e1c3c78189031e) (w 0x121c127807d0f0a 0xc540a484e7095e 0x14f42cf85df0d0e 0xde02280170c76)) (q (w 0x1e34386821301d9 0x1a1c127864b069a 0x1c0b940838b3e 0x188c31e8b41074e) (w 0x12bc16a80830c42 0x177c18a814909ce 0x11401b80170b3e 0x18400480310002))) (q (q (w 0x32ba01bc003040e 0x93a008c011017e 0x286c254863d069a 0x5a003c007052a) (w 0xb54003886f0efa 0x177c18a81490022 0xdc03082730b3e 0xc0008045040e)) (q (w 0x642003c0090062 0x13ac0cd4011895e 0xde2f283210cf2 0x177c0c6806700f9) (w 0x1dc23d40838d06 0x624373894f0712 0x278403e87850f0e 0x1a0c2ef84e7095e)))) (q (q (q (w 0x226c3de80170b3e 0x229a00bc083109a 0xe241d3872915ee 0x12bc3258787129e) (w 0x2460f1806509ce 0x177c0c6831b0465 0x32c42640958b3e 0x229c2548abf012a)) (q (w 0x177c048822503e2 0x18400b859f0d06 0xc40018001008a 0x5c2004c0070012) (w 0x16940f18065009a 0x227c03086830bbe 0xc01880070012 0x3ba001c001008a))) (q (q (w 0x5741358391029a 0x2618e8054800f 0x96c128811b0719 0x212c17c821b0e1a) (w 0x10c050864f0f1a 0x139436f89e100fa 0x1a0c31d85df095e 0x2164041884f0f66)) (q (w 0x314010808310c6 0x78c0ae839d000e 0xec46018522802f 0xe240df80770732) (w 0x6240c786e7129e 0x1f43c2878712fe 0x14f427384af13c2 0x1a0c31d858d0bbe)))))) (q (q (q (q (q (w 0xc6041884f0f66 0x6f406c817b02f9 0x2bbc1c9834d0572 0x3ec3b280d701c2) (w 0x10e00288490152 0x32402181650325 0x12a4348885b08ca 0x1645d8807d0e9e)) (q (w 0x1304341863b0bbe 0x2124148803110b2 0x5c06e808b000a 0x78c1ce80830006) (w 0x64a021c0450002 0x2e43b2404d8506 0x32402680d902fe 0x3aa026c00308ca))) (q (q (w 0xcd402ac00502ca 0xfd421d86150bf2 0x26e43868551074e 0x12a44f087870f1a) (w 0x614026807b10b6 0xc442c84c10086 0x14f406e808b0522 0x16342ef801700b2)) (q (w 0xe7404188490d06 0x14022800103c6 0x40423140318006 0xa443d481950d16) (w 0x3cc1a6825b0116 0x221c5d88189031e 0x1e5c3ce84af0952 0x218c1908983006e)))) (q (q (q (w 0x1ecc42788490062 0xc00b80050a7a 0x1a0c31d858d0bbe 0x40f1839d0106) (w 0x2d440014031808a 0x14641e780bc8087 0x1c042178cfb00e6 0xe641d884430d1a)) (q (w 0x253c1c4874b0382 0x233444081bb0dce 0x1e3c0c4818f0fb6 0x1f401b87850f0e) (w 0x14f427384af13c2 0x1a0c31d858d0bbe 0xf740028047009b 0x78c1ce80310086))) (q (q (w 0x40228003002e 0xe4200bc0310196 0x30941ce403184d6 0x196012885a80c3) (w 0x95453480c918a5 0x12a40ad885910b6 0x202427984a1095e 0x11403086830106)) (q (w 0x1ce00b80030002 0x1de19c81350605 0x19e42758b690b25 0x1dc49585e50642) (w 0x40228021073a 0x87203bc0730006 0x1ca03dc073002e 0x12bc02440918042))))) (q (q (q (q (w 0x1ec4138091006e 0x1142c68073002e 0x5e00080770c76 0x13cc25780cb008d) (w 0x1cc03b8683002e 0x64a00bc001008a 0x1874133820100a6 0x1f43868809030a)) (q (w 0x12cc21f878d09e6 0x1a0c01e885300de 0x403085df0106 0x1142c780170006) (w 0x19e403e403d8c76 0x2d4401e40618bca 0x5341ca406f8006 0x1ce0ae82690722))) (q (q (w 0x8402680cb11ad 0x14037803d002e 0x41ce80450006 0x241c1448912809b) (w 0x6f45448021006e 0x29cc30e826701b2 0x61437389b90e1a 0x1f43c287870f1a)) (q (w 0x1342598171087e 0x41ce85df0d06 0x1bc01e80170072 0x13631d80450b1e) (w 0x209c25980370041 0x163c31d804d102a 0xf400b8001008a 0x2c2c437403780de)))) (q (q (q (w 0x12a416b88d711b2 0x179433c807d095e 0xe60c5803911c2 0x24aa01ec68309e5) (w 0xe4259803d00c2 0x5c03780370316 0x4200bc0450002 0x1540c9401189ca)) (q (w 0x544018403783e2 0x954018403985d2 0xc003815d02b6 0x206c00288748063) (w 0x19c119864a807b 0x41ce85df0d06 0xa4022818d0032 0x13601882dd0636))) (q (q (w 0x1e0a02ac3111845 0x1a0c2fe8055063a 0x19c014839d0bbe 0x63400c80030002) (w 0x13616e804d008a 0x96c138806b0719 0x255c3868d0b1096 0x2162030c7870f1a)) (q (w 0x1be257806b818a 0x24c03780610c95 0xa433c815d000a 0x1794001880910c2) (w 0x1340188863008a 0x57401240618002 0x1494250885b10a6 0x1e1c424802f127e)))))))) (q (q (q (q (q (q (w 0x2ca452d82d70c42 0x19e42f2838b0ca2 0x962d3818b10c6 0x56c6838341041d) (w 0x78c012884b04e2 0x4022803100c2 0x214a012c04d0006 0x12bc2598859006e)) (q (w 0x2bdc42d402f8942 0x139c1c483a70e52 0xda018c853129e 0x214c01888590982) (w 0x10401788610bbe 0x192c3c3878d0e1a 0x177c002802f0126 0x11401488610d06))) (q (q (w 0x13400b80030002 0x960268809004a 0x1284254806510a5 0x25fc3d886450a4a) (w 0x9343ba87771372 0x17e458085df0d06 0x62c0e4830f10c2 0x78c0ad82550b4e)) (q (w 0x4022804d004a 0x10c012c0170006 0xc612a822a805f 0xde00180730049) (w 0xe9c39480271225 0x253c081838911c2 0x139c257864b0f0e 0x8fa013c3370bbe)))) (q (q (q (w 0x2bf2013c0270196 0x4402d863f009e 0x23fa020c4af001a 0x10e06580c7025e) (w 0x21d446b863f0a49 0x24fc02080430196 0x13ac4c1879d12fe 0xa42ef80270642)) (q (w 0x1140178001073a 0xc00b80250062 0x41ce8683006e 0xc612a8330804f) (w 0x12bc00882cf00f1 0xe7402480378cf2 0xbc41385e50052 0xc0128045004e))) (q (q (w 0x32c0b040278002 0x2dac2d44041804a 0x12cc2fe832109d6 0x19e42d385e50316) (w 0x12616b85588087 0x2202026c2d71101 0xc16b802f0646 0xbe0138025002e)) (q (w 0xc16b801d0049 0x4437e401d804e 0x17442ab824700ba 0x221c114822d0f62) (w 0x1e8c3ce843d0daa 0x260c0218a8d03da 0x177c0c5832109d6 0x74341826f0b46))))) (q (q (q (q (w 0x5c0138041005e 0x3ba00bc001008a 0x3dc001401d84fa 0xe41844025802e) (w 0x9e04780ef04b2 0x56a00ec08f0039 0x5c001812d006a 0x145a017c00300aa)) (q (w 0x8e41d440398b06 0x92c01a8c128083 0x286201ac0170006 0x5c4cc806905ae) (w 0x104201ac0350006 0x92c0638043816e 0x401380350226 0xc1138b4d1332))) (q (q (w 0x2640a74027802e 0xe5412d82e9012e 0x68413e82270706 0x9c0018827006b) (w 0xe42027c017005e 0x1a4026405585d2 0xbc013804f0006 0x96c1954027802e)) (q (w 0x282017c81b111a 0xe7400c867900ce 0xa22026c4eb063e 0x3640de85710796) (w 0x7c429e8bcf030a 0x216442986e710b6 0x1b7c21087970952 0xc343288aaf0142)))) (q (q (q (w 0x24c13e867909d6 0x20241ce8029000a 0x40018017009a 0x8ea027c027008a) (w 0xbcc0d181110be6 0x3f40a382a3054a 0x4641958b0102aa 0x9f4027808b04b6)) (q (w 0x4022804d1012 0x9c32b80170006 0x1394035404d804a 0x16e05c81e6809f) (w 0x2eac42d84bd10a5 0x1c343b2893f023e 0x1e743cf829f12fe 0x37c0728659058a))) (q (q (w 0x96418482790ca2 0xc141c6884b04ce 0x1774027815b00e2 0x78c047815d10c2) (w 0x214a027c5a70cf2 0x12bc0068b070f9e 0x18dc14f8c4d10b2 0x24fc42d8a690246)) (q (w 0x1944557879d12fe 0x1762758679061a 0x17442581190081 0x13c430815b04aa) (w 0x1340f185a705ba 0x5c0018001008a 0x32c01e4041804e 0x22341788b00807b)))))) (q (q (q (w 0xbe11380cb005e 0x10400084af008d 0x21ba026c0410196 0x9f40d080050072) (w 0x4401b863b0c7e 0x162ee8679001a 0xf4186863f0141 0x13ac33c8005005e)) (q (w 0xc014839d009a 0x9400b8041008a 0x21d2002c0270002 0x3606588ff0062) (w 0xa625784a905ae 0x187c3118a930cb1 0x32008c6790022 0xc3405082d70c7a))) (q (q (w 0x32c085888c801b 0x17740148011001a 0x169c275867904f6 0x9c0008025000a) (w 0xc00b8041008a 0x1ca4016812e8003 0x297c0eb89c48007 0xc641a94005852a)) (w 0x4621a8534801b 0x5e33381591881 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,228),(1,118210990252134),(2,7932964743441023811648),(3,139101174308892),(4,940872212958202568835177291821),(5,14631403653),(6,864793391425626141),(7,1376321),(8,8117486236718087667808),(9,1139541013222342803),(10,8043699249428670226477),(11,9334899280293775441948),(12,974901),(13,138554371514413),(14,106114213838876),(15,1384560),(16,1482780),(17,8449563648397122256998),(25,103915996905512),(26,106115020169260),(29,12953575583),(31,316950432383517580600399069243),(33,120408671273092),(35,14228562004),(36,100059048124444),(37,8560320680630114459781),(40,21270183513564994954152550458213113897),(42,106115489857680),(45,117110069280820),(47,35228598848122077895982400577839996973),(49,1031439775671165030),(51,6510288949),(54,918811848412078109),(58,125908175724707),(63,138549740404791),(64,15369789542),(66,114852675792875926682296365),(67,513185192341309917337010310462732262572105),(68,11678236816),(70,911181297613347026219700068425),(73,12215287927),(82,60755016410204726159802464),(84,118757994422408),(96,1089564),(98,1744924),(106,954862086848020509),(116,1031434278112927846),(121,190),(124,1031424931324297318),(130,68310876614821645363994726),(131,58337607614448571002257436),(134,1031441424938508390),(135,837756402512576541),(137,8154442781860312129565),(139,8781695138456392818790),(142,109964115378229),(144,106113677393948),(148,16040452198),(153,309520677302456283689256443933),(155,139103052759068),(156,100617462005907),(157,936854836707729548),(161,125908377215145),(165,105565196312628),(169,9298010295745848385565),(171,9335083931726855446630),(172,139103053766684),(173,12215287976),(176,14228562032),(180,12953329760),(183,139104060285024),(184,1693418338661441609),(186,869298093518102624),(201,1581200),(205,316950433342838354871874945084),(206,1031441426414854188),(210,1031434828539830316),(213,1139531116745236676),(214,8560320691627378516131),(215,125906229436460),(216,8707894651364685422636),(217,1031434827734229094),(218,118209782243430),(225,1139529467276034144),(226,106115019571244),(230,92919941062758),(232,96218610196582),(234,1581243),(235,100616522457190),(236,7121298999746523037841),(237,70126036357782601903415398),(242,131402444882016),(245,959382732798328884),(246,37783101322564359634100253),(254,119860459126964),(258,238),(259,1474625),(261,1581239),(264,102266259726381),(267,12886376534),(268,125905424130092),(272,8707894637618642337836),(273,837769598330101922),(274,14228652116),(282,130304812867628),(283,1139531115201470560),(298,12953575607),(301,12953575611),(309,139101174472732),(312,106115557187612),(314,477895938183570137258234650668),(318,106114751733804),(320,139104127590444),(325,126035239624306298746011677),(337,842272098378350644),(339,139103590424620),(346,13909421554458960920656),(349,125908175773859),(352,139100905971756),(355,105565331554357),(356,138554371571757),(361,103),(368,15637733478),(372,12953575568),(374,138551351492732),(378,106115691257993),(382,12148170806),(384,9335083949869669720108),(403,76170886956408315099004973),(405,7121298999746523037740),(406,117660630048832),(409,1031430429688086572),(418,118211459940448),(424,125906632220716),(428,1139536611148349484),(444,9335083936124767092780),(447,1031432078149599276),(448,1062975417483051052),(463,108312768168068),(464,109412279795844),(483,954875284611965060),(490,118210990497894),(491,14362935495),(493,1071984269831225446),(516,37783285803512049200226349),(517,112710814679172),(520,120407396073604),(531,940873120095289137576087494685),(551,114912656949345),(568,981902380739747986),(607,14564368480),(609,14564270176),(618,990912328639078547),(634,139103053766752),(638,1139536613565079654),(645,9335083925671353172021),(649,968384433085005920),(650,68311061118291729234288742),(664,1062975420436652134),(665,120960775880800),(684,100059182432284),(693,13872514558261774164041),(698,98967321321524),(699,12080971841),(704,128108474212454),(706,128108473950310),(730,1031441426146426982),(733,1071984266945257574),(734,1062975419631042662),(737,1031448572972048517),(769,900808995714924616),(792,1387154318989631524),(842,1031432078150107238),(863,117112149655684),(881,3449173),(882,114852675792884723244965917),(902,3481969),(913,106114550341728),(915,69218936178212807294337126),(937,8781695138458540515430),(946,810737003167514676),(970,139102986395829),(982,1062977070777794662),(993,1031433177661751398),(994,120409074065540),(1000,125908175700070),(1008,1031423831544315944),(1036,119860459012136),(1067,119860459110452),(1081,119860459126838),(1125,9335119980317432512564),(1178,105564391079989),(1182,139102919499930),(1184,905316444841205862),(1190,864796144299327633),(1191,3416405),(1194,124259512311955),(1195,3416445),(1201,12886392873),(1208,3547445),(1214,1071982616738316390),(1215,3449209),(1217,14020088508101597437981),(1228,139102986444981),(1241,125906699329699),(1250,105565264298048),(1255,70125667436400930001584260),(1262,3121493),(1268,100616253915238),(1272,1139538264443166822),(1284,12886393000),(1297,97867407704196),(1312,8449446548206787207213),(1315,69218862391245859177250918),(1317,8560320698775009304709),(1319,76473118411316372855619747),(1326,1062975417483559014),(1327,118209782366374),(1366,138551351017513),(1379,138550679928885),(1385,9335115467919564652724),(1389,99517815881782),(1396,981896881436541108),(1399,106114751733918),(1401,12215189557),(1403,186923151450197),(1406,14362787959),(1408,12953436321),(1418,124259512262803),(1431,1031440325292630162),(1439,9335083931726721204393),(1446,16980222140),(1450,71335183677961896250147016),(1464,2596457948433226900589728927948841),(1488,13422633001),(1489,109962437926952),(1502,1139516820744904867),(1505,1044961019443880069),(1518,125908712857797),(1523,1044961019846533253),(1524,1135037411917013169),(1545,99517077930024),(1550,105565331554472),(1552,12886376616),(1553,138550680387708),(1555,115461003173990),(1573,12886278197),(1629,70126147101307335890870436),(1630,14631403698),(1631,1531292598621872157),(1642,7084410014100092207265),(1650,104465887043750)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478455 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x202442d800310a5 0x16ac21f8086804b 0x2024429838106fe 0x75442540278002) (w 0x15941e183268053 0x5c2016c0010102 0x214c43084b3004e 0x56c00081e3034a)) (q (w 0xe4a013c0930cf2 0x86413e820105ea 0x2022017c0010b0a 0x5a4017803185ae) (w 0x66a013c849004e 0x16a01bc5e30b56 0x42c2802d0332 0x52c42480270062))) (q (q (w 0x203a013c0cb1092 0x218a016c2d705aa 0x9e10580270196 0x9e01382071099) (w 0x2018c3bd0001 0x159c00040398352 0x1062b08000807b 0x2022c3c30001)) (q (w 0x67c000404d8bd6 0x16e0cc8000809f 0x202ec5650001 0x232c00040619496) (w 0x1a659f800080cb 0x2035ca4f0001 0x2f9c000406f9482 0x1ce4d9800080e3)))) (q (q (q (w 0x203bc19d0001 0x2f7400040798a16 0x1f63f0800080f7 0x2041cb550001) (w 0x291c000404b8096 0x23e59780008117 0x2048c6950001 0x16d400040958e4e)) (q (w 0x2662c08000812f 0x204dc7c30001 0x27c4000409d8b7a 0x28665d8000813f) (w 0x2051c7ad0001 0x297400040818102 0x2ae4be8000814f 0x205ac5850001))) (q (q (w 0x2f0c00040bb89fa 0x2fe2e18000817b 0x2011c0230001 0x88400040c381f2) (w 0x33e2988000819b 0x2068c7d10001 0x4c00040d38576 0x35e0d980008027)) (q (w 0x206cc3330001 0x6c400040dd86a2 0x386153800081bf 0x2071c3590001) (w 0xa0400040e5835e 0x3ae1bc800081cf 0x2076c1a50001 0xc0400040ef8432))))) (q (q (q (q (w 0x1d603a800081eb 0x207bc1570001 0x43400040f98286 0x21e043800081f7) (w 0x207ec1ad0001 0xc9c00040e981d2 0x6031800081ff 0x9a031c0db1445)) (q (w 0x11416440278196 0x29c043805c808b 0x36e03d805c810f 0x172080cba11745) (w 0x2d404080a7008a 0xb04242866a808b 0x204043410381ce 0x40c07a4087816a))) (q (q (w 0x5e4151822281eb 0x19423380d10056 0x22a015c097019e 0x1afc0ed80d10536) (w 0xac06b80fd0072 0xae0408099012e 0x19620880b31279 0x1afc3b282a101a1)) (q (w 0x20407380df01ea 0x1dc0f58c268117 0x1de04080f50116 0x32f2045c0fb1269) (w 0x2c409f40cf809a 0x22458084110166 0x7440e6863905d2 0x8040fc846700a6)))) (q (q (q (w 0x184077827d01b6 0x14e5798081016a 0x255406980c90821 0x14c163408988ce) (w 0x9a029c0270552 0x5c408e40b1958e 0x3144c1879d12fe 0x2bcc00c80f9003e)) (q (w 0x660588053004e 0x1ec20582c90081 0x1afc31c87c5054a 0x2d4030804500b6) (w 0xaa416340458102 0x6600c80b1804e 0x14c02281d51839 0x152022c0270552))) (q (q (w 0x5a4062815302ea 0x9c02982a915e6 0x2aa00cc019008a 0x64058404583a2) (w 0x9a029c20b0033 0x6407d80531896 0x3074013c0e10033 0x6404080f501c6)) (q (w 0x20407a857680a7 0x1dc013808b01c6 0x64a013c01900a6 0x27c036844f0276) (w 0x56c003c0b5000e 0x6406580270056 0x3e4003402b8192 0x1e0648019004e)))))) (q (q (q (q (q (w 0x2245a682dd1031 0x6401580810652 0x2b4c00c4007800e 0x24f401d810e8057) (w 0x2ba407980b9018a 0x32c003802b009a 0x6ac00a40078032 0xc426080970176)) (q (w 0x70a00ac0270032 0x6400384bf02d2 0x32c2448217000f 0x5607c8014804f) (w 0x73435f806501a1 0x9c00a83d70136 0x6404080b500c2 0x28c02681fc802b))) (q (q (w 0x6405a801500f6 0x66067866a802b 0x32c00380151839 0x562ba884c800f) (w 0x3ec00a85770115 0x1e06580070416 0x2641ea81db0139 0xe405340158102)) (q (w 0xcc0398c12804f 0x174063839e8057 0x8c05b8039039a 0x242018c0070102) (w 0xe414d8071073e 0x14e05a8069177a 0x7c2f185ab0119 0x214c042884b04b6)))) (q (q (q (w 0x178c004405590c6 0x11609480448013 0x3bc19582f50401 0x1c3402a806184fa) (w 0x5c43c3878d12ae 0x11458080b5003e 0x94001800710b2 0xba02ac1e30912)) (q (w 0x7a032c0451602 0xbe40328037806e 0x24c244802500aa 0x1394257867903c6) (w 0x308c00382d110b2 0xa8c0ec810680ab 0x1e74330806f04b6 0x139433c8af70dc6))) (q (q (w 0x2c0403085e310b6 0x1c42c80c1003e 0x2bda034c0b5008a 0x109c037c79d0dc6) (w 0x2164272867900d2 0x1842f1885b000e 0x7c05a80451602 0x18602a82d11846)) (q (w 0x1394138803f1095 0xbe4003885908ae 0x7c03786e4807f 0x13942578679007e) (w 0x184032800710b2 0x308c168805510b6 0xc01b886e807f 0x2c0413a831d0126))))) (q (q (q (q (w 0x21240038875008a 0x7c0378008806f 0x114580827509ca 0x19e401b88770cf2) (w 0x2204424806709ca 0x56c003803f10ea 0x199c0ac88568013 0xde1358b4d04d6)) (q (w 0x35405680af01a1 0xfe0038081017e 0x16ac21f85cf0569 0xfc429808302e2) (w 0xdc0ad80b5013e 0x24c04088610d06 0x5a01bc009000e 0xfc00bc26b03aa))) (q (q (w 0xde1688036807f 0x614273863108f5 0x21c00b8971129e 0x16ac21f87910f0e) (w 0x24c01f886f02e2 0x1e4033800710ea 0x56c43f86831092 0xc2004c009006e)) (q (w 0xc60048017816a 0xaa00dc01b00b9 0xaa42ac803785ae 0x2bf201fc0310012) (w 0x7b40cd85f90ea6 0x3642d683210bc6 0x26406b8adb02c2 0x36202ac0070102)))) (q (q (q (w 0x1440b0406185fa 0x21bc2d880610642 0x12bc273867900aa 0xdc43a88811016) (w 0x240038031007e 0x21cc16b88188063 0x104201fc159006f 0x2c542698075018e)) (q (w 0x26645a6803f0226 0x24018833900a6 0x2132004c0070102 0x24018c207058e) (w 0x260048a09002e 0x25400a804f0035 0x44a00ac0990102 0x16c4a0401789a6))) (q (q (w 0x16405480c1139e 0x2409080b50986 0x1024429401b8062 0xa642c88630052) (w 0x74014805f1845 0x1c04981d5003e 0x6e0ad80310036 0x21641ee8cbf0049)) (q (w 0x1b9200ec1e3000e 0x19dc076801d13ba 0x1c42c84f1003e 0x218c424801b0296) (w 0x212c0ea814a803b 0x12c400f85ab0266 0x2124049801d10a6 0x6c003885910c6))))))) (q (q (q (q (q (w 0xc437401d82b6 0x25fc65f856b10ee 0x19dc372879d0dc6 0x21d4017801f09e2) (w 0x2416382d102d2 0x6c61180070126 0xd2001c15b003a 0xe402e842301fe)) (q (w 0x6e01380b50102 0x35c05e8be90141 0x8c05b81cd073e 0xe4013805d0846) (w 0xc0038081016a 0x7e1548048803b 0x5402a84a710ed 0x58433b84f105ae))) (q (q (w 0xd1457e4015800e 0xb5c00a886f0ad6 0x2dc43ce843b12fe 0x7c27883210dca) (w 0x714023802b0b5a 0x1c0b0867702d2 0x2400e802d002b 0x258c405401f8006)) (q (w 0x2400e8015003e 0x6c17640158006 0xc00a888100fe 0x4dc13586668007) (w 0x6e02d806a802b 0x2fc03680570149 0x11bc26a80d0803b 0x2ba427a804b0822)))) (q (q (q (w 0xba4577801d0036 0x1c8c0ea80f30076 0x20405a8045013e 0x5600a80e1000e) (w 0x56a00dc04d02dd 0xc40048003002a 0x8dc00d8036802b 0x13d4067401d80a6)) (q (w 0x41200fc2970f2a 0x8e01c80810532 0x42009cb150025 0x13d4079894d19aa) (w 0x4c1cf80d70016 0x11400f82110046 0xe40138091009a 0x5400e808101c6))) (q (q (w 0x812005c0090006 0x4627a853303ca 0x13d433382df0065 0x740058a08803f) (w 0xe0048003002a 0x4a408b40098416 0x164061400b8102 0x24610401581d2)) (q (w 0x84004c003002a 0xb140eb8062803b 0x31c14a825519ca 0x8d428a839e8047) (w 0x33405b82b100ba 0x31c14a808101ca 0x1f415840258132 0xf6a013c033016e))))) (q (q (q (q (w 0x7b42fc85bb0742 0x26401280b702c2 0x5401380c70102 0x8c11284f1052a) (w 0x141964025800e 0xa2c3c382df0c96 0x89414a8015004e 0x6d446c4029800e)) (q (w 0xa425884a70c06 0x2dc00680298cee 0x5406e81610202 0x360038225018e) (w 0x2dc0b081010051 0x54012800d0642 0x1c0118225018e 0x540118027155a))) (q (q (w 0xc0048295003a 0x640398042801b 0x23c28a8a228033 0xcbc33180130422) (w 0x20400b800b0032 0xc0008295000e 0x35c05d80eb0132 0x2e00e8009001a)) (q (w 0x10402e8013011d 0x2dc00884708027 0x1c00584c30a26 0xc004800d0002) (w 0x3c196864a8017 0x253c0eb878714be 0x1a0c05b847b1446 0x139c06381610202)))) (q (q (w 0x422a8295095e 0x5400380f7044a 0x34004800b0042 0x3c4008400f8006) (w 0x2dc4e2847113d2 0x3dc0028001000e 0x23c1708138800b 0x7c06740118002)) (q (w 0x4c008803d000a 0x3c063801b078e 0xa5400080150016 0x1c040800d0012) (w 0x2d30006 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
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
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h58 h60 h63 h74 h76 h111 h117 h120 h122 h123 h125 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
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
  have u10 := (R u74 Z440 74)
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3976 u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1022 u92 92),(R u37 Z1879 37),(R Z2830 u63 63)⟩,⟨⟨(R u71 Z327 71),Z4048,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1222,(R (R Z2143 u10 10) u58 58),Z3280⟩,⟨⟨Z605,Z4133,Z605,Z605⟩,Z1504,Z2370,Z3644⟩,⟨(R u65 Z853 65),(R u28 Z1619 28),(R Z2641 u123 123),Z3837⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3993,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1092,(R u101 Z1936 101),(R u57 Z2920 57)⟩,⟨⟨(R u71 Z369 71),Z4068,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u121 Z1277 121),Z2223,Z3339⟩,⟨⟨(R u74 Z685 74),(R Z4154 u120 120),(R u74 Z685 74),(R u74 Z685 74)⟩,Z1520,Z2435,Z3707⟩,⟨Z901,(R u101 (R u65 Z1698 65) 101),Z2659,Z3878⟩⟩,⟨⟨⟨Z141,Z4011,Z141,Z141⟩,Z1127,Z2029,(R u57 Z3013 57)⟩,⟨⟨(R u76 (R u74 Z477 74) 76),Z4089,(R u76 (R u74 Z477 74) 76),(R u76 (R u74 Z477 74) 76)⟩,(R Z1388 u92 92),(R u76 Z2264 76),Z3458⟩,⟨Z761,Z1543,(R u57 Z2497 57),Z3756⟩,⟨Z935,Z1754,(R (R Z2699 u120 120) u124 124),Z3914⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z4030 u120 120),(R Z269 u5 5),(R Z269 u5 5)⟩,(R u71 Z1174 71),(R u57 Z2083 57),(R Z3184 u58 58)⟩,⟨⟨(R u76 Z526 76),Z4112,(R u76 Z526 76),(R u76 Z526 76)⟩,Z1447,Z2336,Z3568⟩,⟨Z798,Z1585,(R Z2588 u122 122),Z3791⟩,⟨Z969,Z1822,Z2767,(R Z3938 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3981,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1032,(R u101 Z1889 101),(R (R Z2855 u117 117) u120 120)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4053,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1233 u120 120),Z2170,Z3284⟩,⟨⟨Z631,(R Z4139 u63 63),Z631,Z631⟩,Z1508,Z2374,Z3653⟩,⟨Z871,Z1635,(R Z2646 u123 123),Z3860⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3998 u63 63),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1098,(R u101 Z1940 101),(R u57 Z2924 57)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4072,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1288,(R u60 Z2229 60),Z3359⟩,⟨⟨Z705,(R Z4161 u63 63),Z705,Z705⟩,Z1530,Z2458,Z3713⟩,⟨Z905,Z1724,Z2663,Z3898⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4017,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u7 Z1146 7),Z2035,(R u60 (R u28 Z3072 28) 60)⟩,⟨⟨(R u76 (R u74 Z481 74) 76),(R Z4095 u120 120),(R u76 (R u74 Z481 74) 76),(R u76 (R u74 Z481 74) 76)⟩,(R (R Z1392 u92 92) u123 123),(R u37 Z2281 37),Z3500⟩,⟨Z774,Z1550,(R u121 Z2529 121),Z3761⟩,⟨Z944,Z1763,(R u37 Z2714 37),Z3921⟩⟩,⟨⟨⟨Z293,Z4035,Z293,Z293⟩,Z1184,(R u121 Z2100 121),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z538,Z4116,Z538,Z538⟩,Z1470,Z2343,Z3574⟩,⟨(R u76 Z803 76),Z1590,(R Z2593 u122 122),Z3820⟩,⟨Z999,Z1842,Z2773,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3985,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1073 u69 69) u117 117),(R u101 Z1898 101),Z2866⟩,⟨⟨(R u7 Z341 7),Z4058,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u57 Z1248 57),Z2195,Z3322⟩,⟨⟨(R Z647 u69 69),(R Z4143 u120 120),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1512,Z2378,Z3663⟩,⟨Z887,(R (R Z1655 u92 92) u128 128),Z2650,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4002,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1104,(R u37 (R u7 Z1973 7) 37),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z427 65),Z4077,(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R Z1336 u92 92) u122 122),(R u60 Z2237 60),Z3385⟩,⟨(R u7 Z725 7),Z1534,(R (R Z2482 u111 111) u128 128),Z3722⟩,⟨Z909,Z1729,(R u60 Z2667 60),Z3902⟩⟩,⟨⟨⟨Z183,Z4021,Z183,Z183⟩,(R u71 Z1158 71),(R Z2060 u120 120),(R u57 Z3112 57)⟩,⟨⟨(R u74 Z485 74),(R Z4101 u63 63),(R u74 Z485 74),(R u74 Z485 74)⟩,(R u60 (R u28 Z1398 28) 60),Z2299,Z3515⟩,⟨Z787,Z1559,(R Z2562 u58 58),Z3776⟩,⟨Z950,Z1788,Z2754,Z3925⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4039,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1196,Z2112,(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨(R u76 (R u74 Z576 74) 76),Z4122,(R u76 (R u74 Z576 74) 76),(R u76 (R u74 Z576 74) 76)⟩,(R Z1496 u125 125),Z2348,Z3615⟩,⟨(R u1 Z823 1),Z1595,Z2618,Z3825⟩,⟨Z1008,Z1861,Z2799,Z3967⟩⟩⟩,⟨⟨⟨⟨Z35,Z3989,Z35,Z35⟩,Z1083,(R u37 Z1910 37),Z2882⟩,⟨⟨(R u71 Z365 71),(R Z4064 u63 63),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u121 Z1270 121),(R (R Z2219 u111 111) u123 123),Z3331⟩,⟨⟨(R Z673 u10 10),(R Z4149 u120 120),(R Z673 u10 10),(R Z673 u10 10)⟩,Z1516,Z2386,Z3690⟩,⟨Z894,(R u37 (R u1 Z1672 1) 37),Z2654,Z3874⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4007,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1123,(R u101 (R u71 Z2000 71) 101),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u76 (R u74 Z470 74) 76),Z4085,(R u76 (R u74 Z470 74) 76),(R u76 (R u74 Z470 74) 76)⟩,Z1367,Z2254,Z3397⟩,⟨(R u71 Z742 71),Z1539,(R Z2487 u128 128),Z3752⟩,⟨Z915,Z1749,Z2689,Z3906⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4025,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u71 Z1167 71),(R u57 Z2070 57),(R Z3179 u58 58)⟩,⟨⟨(R Z515 u12 12),Z4106,(R Z515 u12 12),(R Z515 u12 12)⟩,(R u28 Z1405 28),Z2330,Z3551⟩,⟨Z794,Z1581,Z2568,Z3783⟩,⟨Z961,Z1814,Z2760,(R Z3932 u120 120)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4043,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1210,(R Z2138 u58 58),(R u60 Z3276 60)⟩,⟨⟨(R u76 (R u74 Z587 74) 76),Z4129,(R u76 (R u74 Z587 74) 76),(R u76 (R u74 Z587 74) 76)⟩,Z1500,Z2361,Z3619⟩,⟨(R u65 Z845 65),Z1603,Z2627,Z3829⟩,⟨(R Z1018 u92 92),Z1868,Z2806,Z3971⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3978,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1023,(R u37 Z1880 37),(R Z2832 u63 63)⟩,⟨⟨(R u71 Z328 71),(R Z4049 u63 63),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1225,(R u74 Z2150 74),(R u60 Z3281 60)⟩,⟨⟨Z609,Z4134,Z609,Z609⟩,Z1505,Z2371,Z3645⟩,⟨Z859,(R u28 Z1624 28),(R Z2642 u123 123),Z3854⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3994,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1094,(R u101 Z1937 101),(R u57 Z2921 57)⟩,⟨⟨(R u71 Z370 71),Z4069,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u121 Z1279 121),Z2224,Z3351⟩,⟨⟨(R u74 Z696 74),Z4156,(R u74 Z696 74),(R u74 Z696 74)⟩,Z1527,Z2444,Z3708⟩,⟨Z902,(R u101 (R u65 Z1703 65) 101),Z2660,Z3879⟩⟩,⟨⟨⟨Z157,(R Z4013 u120 120),Z157,Z157⟩,Z1128,Z2031,(R u57 Z3014 57)⟩,⟨⟨(R u76 (R u74 Z478 74) 76),Z4090,(R u76 (R u74 Z478 74) 76),(R u76 (R u74 Z478 74) 76)⟩,(R (R Z1389 u92 92) u123 123),(R u76 Z2267 76),Z3472⟩,⟨Z762,Z1544,(R u57 Z2499 57),Z3757⟩,⟨Z938,Z1755,(R u37 Z2703 37),Z3916⟩⟩,⟨⟨⟨Z285,Z4032,Z285,Z285⟩,(R u71 Z1175 71),Z2086,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨(R u76 Z529 76),(R Z4113 u63 63),(R u76 Z529 76),(R u76 Z529 76)⟩,Z1461,Z2339,Z3569⟩,⟨Z800,Z1586,(R Z2589 u122 122),Z3801⟩,⟨Z970,Z1829,Z2768,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3982,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1051,(R u101 Z1890 101),(R (R Z2856 u117 117) u120 120)⟩,⟨⟨Z334,Z4054,Z334,Z334⟩,Z1235,Z2191,Z3317⟩,⟨⟨Z635,Z4140,Z635,Z635⟩,Z1509,Z2375,Z3654⟩,⟨Z877,Z1646,Z2647,Z3861⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3999,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z1100,(R u101 Z1941 101),(R u57 Z2925 57)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4073,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,(R (R Z1313 u10 10) u58 58),(R u60 Z2231 60),Z3380⟩,⟨⟨(R u7 Z710 7),(R Z4163 u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1531,Z2460,Z3715⟩,⟨Z906,Z1726,(R u60 Z2664 60),Z3899⟩⟩,⟨⟨⟨Z179,Z4018,Z179,Z179⟩,(R u7 Z1148 7),Z2052,(R u60 (R Z3073 u58 58) 60)⟩,⟨⟨(R u76 (R u74 Z482 74) 76),(R Z4096 u120 120),(R u76 (R u74 Z482 74) 76),(R u76 (R u74 Z482 74) 76)⟩,(R Z1393 u123 123),(R u37 Z2284 37),Z3501⟩,⟨Z778,Z1551,Z2541,Z3762⟩,⟨Z945,Z1765,(R u37 Z2716 37),Z3922⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4036,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1186,(R u121 Z2102 121),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z545,Z4118,Z545,Z545⟩,Z1471,Z2345,Z3589⟩,⟨Z804,Z1591,Z2594,Z3821⟩,⟨Z1000,Z1843,Z2796,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3986,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1075 u69 69) u117 117),(R (R u101 (R Z1904 u69 69) 101) u117 117),Z2867⟩,⟨⟨(R u7 Z343 7),Z4059,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u57 Z1254 57),Z2198,Z3325⟩,⟨⟨Z652,Z4145,Z652,Z652⟩,Z1513,Z2380,Z3665⟩,⟨Z888,(R (R Z1657 u92 92) u128 128),Z2651,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4004,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1109,(R u37 (R u7 Z1974 7) 37),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u65 Z430 65),(R Z4078 u63 63),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1341,(R u60 Z2240 60),Z3386⟩,⟨(R u71 Z733 71),Z1535,(R (R Z2484 u111 111) u128 128),Z3724⟩,⟨Z910,Z1732,Z2676,Z3903⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4022,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u71 Z1161 71),(R Z2061 u120 120),(R u57 Z3123 57)⟩,⟨⟨(R u74 Z486 74),(R Z4102 u63 63),(R u74 Z486 74),(R u74 Z486 74)⟩,(R u28 Z1399 28),(R u101 Z2307 101),Z3531⟩,⟨Z788,Z1564,(R Z2563 u58 58),Z3778⟩,⟨Z952,Z1791,Z2755,Z3926⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4040,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1197,Z2117,(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨⟨(R u76 Z577 76),(R Z4124 u120 120),(R u76 Z577 76),(R u76 Z577 76)⟩,(R Z1497 u125 125),Z2349,Z3616⟩,⟨(R u1 Z825 1),Z1597,Z2619,Z3826⟩,⟨Z1009,Z1865,(R (R Z2800 u117 117) u120 120),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3990,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1087,(R u101 Z1932 101),Z2884⟩,⟨⟨(R u71 Z366 71),Z4065,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u121 Z1271 121),(R Z2220 u123 123),Z3333⟩,⟨⟨(R Z675 u10 10),Z4151,(R Z675 u10 10),(R Z675 u10 10)⟩,Z1517,Z2389,Z3691⟩,⟨Z895,(R u37 (R u1 Z1677 1) 37),(R u60 Z2655 60),Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4008,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1124,Z2011,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u74 Z472 74),Z4086,(R u74 Z472 74),(R u74 Z472 74)⟩,Z1378,(R u76 Z2256 76),Z3425⟩,⟨(R u71 Z745 71),Z1540,Z2488,Z3753⟩,⟨Z916,Z1750,(R (R Z2694 u120 120) u124 124),Z3908⟩⟩,⟨⟨⟨Z261,Z4026,Z261,Z261⟩,(R u71 Z1169 71),(R u57 Z2074 57),(R Z3180 u58 58)⟩,⟨⟨(R u76 Z522 76),Z4107,(R u76 Z522 76),(R u76 Z522 76)⟩,(R u60 (R u28 Z1407 28) 60),Z2332,Z3563⟩,⟨(R u76 Z795 76),Z1582,Z2573,Z3784⟩,⟨Z964,Z1817,Z2762,Z3935⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4044,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1213,(R (R Z2140 u10 10) u58 58),(R u60 Z3277 60)⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z4130 u63 63),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,Z1501,Z2365,Z3620⟩,⟨(R u65 Z847 65),Z1604,Z2630,Z3830⟩,⟨Z1019,Z1869,Z2807,Z3972⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3979 u63 63),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1025,(R u37 Z1885 37),Z2850⟩,⟨⟨(R u71 Z330 71),Z4050,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1231 u120 120),(R u74 Z2161 74),(R u60 Z3282 60)⟩,⟨⟨Z618,(R Z4136 u120 120),Z618,Z618⟩,Z1506,Z2372,Z3651⟩,⟨Z864,Z1630,(R Z2644 u123 123),Z3858⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z3995 u120 120),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z1095,(R u101 Z1938 101),(R u57 Z2922 57)⟩,⟨⟨Z386,Z4070,Z386,Z386⟩,(R u121 Z1280 121),Z2225,Z3352⟩,⟨⟨(R u74 Z697 74),(R Z4157 u63 63),(R u74 Z697 74),(R u74 Z697 74)⟩,Z1528,Z2446,Z3710⟩,⟨Z903,(R u101 (R u65 Z1704 65) 101),(R u60 Z2661 60),Z3881⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4015,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u7 Z1139 7),Z2033,(R u60 (R u28 Z3061 28) 60)⟩,⟨⟨(R u76 (R u74 Z479 74) 76),Z4091,(R u76 (R u74 Z479 74) 76),(R u76 (R u74 Z479 74) 76)⟩,(R (R Z1390 u92 92) u123 123),(R Z2270 u124 124),Z3488⟩,⟨Z772,Z1545,(R u121 Z2516 121),Z3759⟩,⟨Z940,Z1758,(R u37 Z2710 37),Z3919⟩⟩,⟨⟨⟨Z287,(R Z4033 u63 63),Z287,Z287⟩,Z1177,(R u121 Z2093 121),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z531,Z4114,Z531,Z531⟩,Z1468,Z2341,Z3570⟩,⟨(R u76 Z801 76),Z1588,(R Z2591 u122 122),Z3805⟩,⟨Z993,Z1830,Z2771,Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3983,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1054,(R u101 Z1891 101),Z2862⟩,⟨⟨(R u7 Z338 7),Z4056,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u57 Z1239 57),Z2193,Z3319⟩,⟨⟨Z644,Z4141,Z644,Z644⟩,Z1510,Z2376,Z3656⟩,⟨Z882,(R Z1653 u92 92),Z2648,Z3862⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4000,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1102,(R u37 (R u7 Z1962 7) 37),(R u57 Z2926 57)⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4074,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,(R u74 Z1320 74),Z2234,Z3382⟩,⟨⟨(R u7 Z720 7),(R (R Z4164 u63 63) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1532,Z2461,Z3716⟩,⟨Z907,Z1727,(R u60 Z2665 60),Z3900⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4019,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u7 Z1149 7),Z2055,(R u57 Z3110 57)⟩,⟨⟨(R u74 Z483 74),Z4099,(R u74 Z483 74),(R u74 Z483 74)⟩,(R u28 Z1395 28),(R u37 Z2285 37),Z3505⟩,⟨(R Z783 u12 12),Z1553,Z2557,Z3763⟩,⟨Z947,Z1773,Z2722,Z3923⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4037,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1191,(R u121 Z2106 121),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨(R u76 (R u74 Z573 74) 76),Z4120,(R u76 (R u74 Z573 74) 76),(R u76 (R u74 Z573 74) 76)⟩,Z1472,Z2346,Z3593⟩,⟨Z811,Z1592,Z2615,Z3823⟩,⟨Z1002,Z1844,Z2797,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3987,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1076,(R u37 Z1906 37),Z2880⟩,⟨⟨Z360,(R Z4061 u120 120),Z360,Z360⟩,(R u121 Z1265 121),Z2211,Z3327⟩,⟨⟨Z654,(R Z4146 u63 63),Z654,Z654⟩,Z1514,Z2381,Z3670⟩,⟨Z891,(R (R Z1658 u92 92) u128 128),(R u60 Z2652 60),Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4005,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1111,(R u101 (R u71 Z1988 71) 101),(R u121 Z2943 121)⟩,⟨⟨(R u76 (R u74 Z467 74) 76),Z4080,(R u76 (R u74 Z467 74) 76),(R u76 (R u74 Z467 74) 76)⟩,(R u28 Z1347 28),Z2250,Z3388⟩,⟨(R u71 Z736 71),Z1537,(R (R Z2485 u111 111) u128 128),Z3733⟩,⟨Z911,Z1734,Z2677,Z3904⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4023,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u71 Z1163 71),Z2064,(R u57 Z3124 57)⟩,⟨⟨(R u74 Z491 74),Z4103,(R u74 Z491 74),(R u74 Z491 74)⟩,(R u60 (R u28 Z1401 28) 60),(R (R Z2325 u111 111) u125 125),Z3534⟩,⟨(R u76 Z790 76),Z1565,(R Z2565 u58 58),Z3780⟩,⟨Z954,Z1799,Z2757,Z3927⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4041,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1203,Z2119,(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨(R u76 Z579 76),(R Z4125 u120 120),(R u76 Z579 76),(R u76 Z579 76)⟩,(R Z1498 u125 125),Z2358,Z3617⟩,⟨(R u65 Z840 65),Z1598,Z2623,Z3827⟩,⟨Z1012,Z1866,(R (R Z2802 u117 117) u120 120),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3991,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1088,(R u101 Z1933 101),Z2885⟩,⟨⟨(R u71 Z367 71),Z4066,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u121 Z1274 121),(R (R Z2221 u111 111) u123 123),Z3335⟩,⟨⟨(R Z677 u10 10),(R Z4152 u63 63),(R Z677 u10 10),(R Z677 u10 10)⟩,Z1518,(R Z2406 u63 63),Z3696⟩,⟨Z897,(R u37 (R u1 Z1678 1) 37),(R u60 Z2656 60),Z3876⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4009,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1125,Z2025,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u74 Z473 74),Z4087,(R u74 Z473 74),(R u74 Z473 74)⟩,Z1381,(R u76 Z2258 76),Z3427⟩,⟨(R u71 Z748 71),Z1541,(R u57 Z2490 57),Z3754⟩,⟨Z917,Z1752,(R (R Z2695 u120 120) u124 124),Z3909⟩⟩,⟨⟨⟨Z264,Z4027,Z264,Z264⟩,(R u71 Z1171 71),(R u57 Z2076 57),(R Z3181 u58 58)⟩,⟨⟨(R u76 Z523 76),Z4108,(R u76 Z523 76),(R u76 Z523 76)⟩,(R u60 (R u28 Z1409 28) 60),Z2333,Z3564⟩,⟨(R u76 Z796 76),Z1583,Z2574,Z3786⟩,⟨Z966,Z1818,Z2764,Z3936⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4045,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1219,(R (R Z2141 u10 10) u58 58),Z3278⟩,⟨⟨Z600,(R Z4131 u63 63),Z600,Z600⟩,Z1502,Z2367,Z3632⟩,⟨(R u65 Z849 65),Z1606,Z2636,Z3831⟩,⟨(R Z1020 u92 92),Z1870,Z2810,Z3973⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3980,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1028,(R u37 (R Z1888 u5 5) 37),(R (R Z2853 u117 117) u120 120)⟩,⟨⟨(R u71 Z331 71),Z4052,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1232 u120 120),(R Z2164 u122 122),(R u60 Z3283 60)⟩,⟨⟨Z628,Z4138,Z628,Z628⟩,Z1507,Z2373,Z3652⟩,⟨Z868,Z1634,(R Z2645 u123 123),Z3859⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3997,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1097,(R u101 Z1939 101),(R u57 Z2923 57)⟩,⟨⟨(R u1 Z401 1),Z4071,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1282,(R u60 Z2226 60),Z3357⟩,⟨⟨Z702,(R Z4158 u120 120),Z702,Z702⟩,Z1529,Z2456,Z3712⟩,⟨Z904,Z1712,(R u60 Z2662 60),Z3897⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4016 u63 63),(R Z163 u12 12),(R Z163 u12 12)⟩,(R u7 Z1145 7),Z2034,(R u60 (R u28 Z3071 28) 60)⟩,⟨⟨(R u76 (R u74 Z480 74) 76),Z4092,(R u76 (R u74 Z480 74) 76),(R u76 (R u74 Z480 74) 76)⟩,(R (R Z1391 u92 92) u123 123),(R u37 Z2278 37),Z3496⟩,⟨Z773,Z1547,(R u121 Z2523 121),Z3760⟩,⟨Z941,Z1760,(R u37 Z2712 37),Z3920⟩⟩,⟨⟨⟨Z289,Z4034,Z289,Z289⟩,Z1182,(R u121 Z2096 121),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z535,Z4115,Z535,Z535⟩,Z1469,Z2342,Z3572⟩,⟨(R u76 Z802 76),Z1589,(R Z2592 u122 122),Z3818⟩,⟨Z997,Z1839,Z2772,Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3984,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1072 u69 69) u117 117),(R u101 Z1895 101),Z2865⟩,⟨⟨(R u7 Z340 7),Z4057,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u57 Z1242 57),Z2194,Z3321⟩,⟨⟨(R Z646 u69 69),Z4142,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1511,Z2377,Z3658⟩,⟨Z883,(R (R Z1654 u92 92) u128 128),(R u60 Z2649 60),Z3863⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4001,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1103,(R u37 (R u7 Z1971 7) 37),(R u57 Z2927 57)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z4075 u120 120),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,(R u74 Z1331 74),(R u60 Z2235 60),Z3384⟩,⟨⟨(R u7 Z723 7),(R Z4167 u63 63),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1533,Z2472,Z3721⟩,⟨Z908,Z1728,Z2666,Z3901⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4020,(R u76 Z182 76),(R u76 Z182 76)⟩,Z1151,(R Z2058 u120 120),(R u57 Z3111 57)⟩,⟨⟨(R u74 Z484 74),Z4100,(R u74 Z484 74),(R u74 Z484 74)⟩,(R u28 Z1396 28),(R u37 Z2294 37),Z3506⟩,⟨(R u76 Z785 76),Z1556,Z2560,Z3775⟩,⟨Z948,Z1787,Z2753,Z3924⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4038,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1195,(R u121 Z2109 121),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u76 (R u74 Z574 74) 76),Z4121,(R u76 (R u74 Z574 74) 76),(R u76 (R u74 Z574 74) 76)⟩,(R Z1495 u125 125),Z2347,Z3613⟩,⟨(R u1 Z817 1),Z1594,Z2616,Z3824⟩,⟨Z1003,Z1856,Z2798,Z3966⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3988,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1077,(R u37 Z1907 37),Z2881⟩,⟨⟨(R u71 Z362 71),Z4063,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u121 Z1268 121),(R (R Z2217 u111 111) u123 123),Z3328⟩,⟨⟨Z656,Z4147,Z656,Z656⟩,Z1515,Z2383,Z3689⟩,⟨Z892,(R u37 (R u1 Z1666 1) 37),Z2653,Z3873⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4006,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1117,(R u101 (R u71 Z1997 71) 101),(R u121 Z2944 121)⟩,⟨⟨(R u76 (R u74 Z469 74) 76),Z4083,(R u76 (R u74 Z469 74) 76),(R u76 (R u74 Z469 74) 76)⟩,(R u28 Z1349 28),(R u76 Z2253 76),Z3390⟩,⟨(R u71 Z739 71),Z1538,(R (R Z2486 u111 111) u128 128),Z3739⟩,⟨Z912,Z1737,Z2683,Z3905⟩⟩,⟨⟨⟨Z186,Z4024,Z186,Z186⟩,(R u71 Z1165 71),(R u57 Z2067 57),Z3158⟩,⟨⟨Z493,Z4105,Z493,Z493⟩,(R u60 (R u28 Z1403 28) 60),Z2329,Z3539⟩,⟨(R u76 Z791 76),Z1580,(R Z2567 u58 58),Z3782⟩,⟨Z958,Z1813,Z2758,Z3928⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4042,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1209,Z2128,(R u60 Z3275 60)⟩,⟨⟨(R u76 (R u74 Z583 74) 76),Z4128,(R u76 (R u74 Z583 74) 76),(R u76 (R u74 Z583 74) 76)⟩,(R Z1499 u125 125),Z2359,Z3618⟩,⟨(R u65 Z843 65),Z1600,Z2624,Z3828⟩,⟨(R Z1017 u92 92),Z1867,(R (R Z2803 u117 117) u120 120),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3992,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z1089,(R u101 Z1934 101),(R u57 Z2919 57)⟩,⟨⟨(R u71 Z368 71),Z4067,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u121 Z1276 121),(R (R Z2222 u111 111) u123 123),Z3337⟩,⟨⟨(R Z678 u10 10),Z4153,(R Z678 u10 10),(R Z678 u10 10)⟩,Z1519,(R Z2408 u63 63),Z3706⟩,⟨Z899,(R u101 (R u65 Z1692 65) 101),(R u60 Z2658 60),Z3877⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4010,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1126,Z2028,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u74 Z476 74),Z4088,(R u74 Z476 74),(R u74 Z476 74)⟩,Z1384,(R u76 Z2262 76),Z3452⟩,⟨(R Z754 u111 111),Z1542,(R u57 Z2493 57),Z3755⟩,⟨Z930,Z1753,(R (R Z2698 u120 120) u124 124),Z3910⟩⟩,⟨⟨⟨Z267,Z4028,Z267,Z267⟩,(R u71 Z1172 71),(R u57 Z2080 57),(R Z3183 u58 58)⟩,⟨⟨(R u76 Z525 76),(R Z4110 u120 120),(R u76 Z525 76),(R u76 Z525 76)⟩,(R u60 (R u28 Z1412 28) 60),Z2335,Z3566⟩,⟨(R u76 Z797 76),Z1584,Z2579,Z3789⟩,⟨Z968,Z1819,Z2766,(R Z3937 u63 63)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4046 u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1220,(R (R Z2142 u10 10) u58 58),Z3279⟩,⟨⟨Z602,Z4132,Z602,Z602⟩,Z1503,Z2369,Z3635⟩,⟨(R u65 Z851 65),(R u28 Z1611 28),Z2639,Z3833⟩,⟨(R Z1021 u92 92),(R u37 Z1873 37),Z2813,Z3974⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
