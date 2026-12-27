import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2331633 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 140200551833759) (lf 9445881518900173848766) (lf 9518817198302440767492)) (node (lf 118209782145171) (lf 132506252353681) (lf 3391869) (lf 118209782145171)) (node (lf 8486322024707295297670) (lf 123710025212065) (lf 138551351017536) (lf 8486322024707295297670)) (node (lf 12282388643) (lf 13577312605488510795824) (lf 12282388643) (lf 12282388643))) (node (node (lf 11342585993) (lf 1614019) (lf 3350935) (lf 11342585993)) (node (lf 981886983952629915) (lf 1108007568553951430) (lf 589831) (lf 981886983952629915)) (node (lf 1417261) (lf 1892455) (lf 15435874376) (lf 1417261)) (node (lf 450601) (lf 1666398938913718322) (lf 450601) (lf 450601))) (node (node (lf 1187857) (lf 1679555) (lf 3359035) (lf 1187857)) (node (lf 8191210140627843104918) (lf 16846135515) (lf 105564391079976) (lf 8191210140627843104918)) (node (lf 16040583343) (lf 62129722662957) (lf 125358687682646) (lf 16040583343)) (node (lf 12953559227) (lf 8389615675) (lf 12953559227) (lf 12953559227))) (node (node (lf 1220629) (lf 15906480269) (lf 3457381) (lf 1220629)) (node (lf 97867944738979) (lf 8265136760400524181660) (lf 117659958689846) (lf 97867944738979)) (node (lf 132504104607917) (lf 69826572574827) (lf 132504104607917) (lf 132504104607917)) (node (lf 69823216705567) (lf 1153060609606910172) (lf 69823216705567) (lf 69823216705567)))) (node (node (node (lf 1597587) (lf 1581121) (lf 141304358904033) (lf 1597587)) (node (lf 10134659209) (lf 14430150867) (lf 3506557) (lf 10134659209)) (node (lf 96768366002312) (lf 1153045214564941984) (lf 14228676692) (lf 96768366002312)) (node (lf 1458324) (lf 132507192107185) (lf 1458324) (lf 1458324))) (node (node (lf 42334217805837) (lf 55531042054213) (lf 3211535) (lf 42334217805837)) (node (lf 121508719763613) (lf 1108007568553853078) (lf 14228185172) (lf 121508719763613)) (node (lf 1062952877965025450) (lf 135255904018598) (lf 14227767375) (lf 1062952877965025450)) (node (lf 94905178124558541550665754) (lf 2056403) (lf 94905178124558541550665754) (lf 94905178124558541550665754))) (node (node (lf 10805715081) (lf 1925315) (lf 3244363) (lf 10805715081)) (node (lf 15100813471) (lf 1810525) (lf 117659019165736) (lf 15100813471)) (node (lf 62125695672361) (lf 139104396091627) (lf 139652339056726) (lf 62125695672361)) (node (lf 12953559213) (lf 17114833147) (lf 12953559213) (lf 12953559213))) (node (node (lf 10537312403) (lf 909391) (lf 3260783) (lf 10537312403)) (node (lf 55528357404677) (lf 69825498701911) (lf 12482838586) (lf 55528357404677)) (node (lf 132504104607889) (lf 110621361574202983892762670) (lf 132504104607889) (lf 132504104607889)) (node (lf 106115691405487) (lf 2089087) (lf 106115691405487) (lf 106115691405487)))) (node (node (node (lf 73735) (lf 141300197744817) (lf 141304224686273) (lf 73735)) (node (lf 10067542152) (lf 5704933445) (lf 3408255) (lf 10067542152)) (node (lf 11812544648) (lf 6913040483) (lf 15436636262) (lf 11812544648)) (node (lf 105015642742935) (lf 1153054011731837104) (lf 105015642742935) (lf 105015642742935))) (node (node (lf 9961593105864873607174) (lf 116561924366530) (lf 3227927) (lf 9961593105864873607174)) (node (lf 10805829783) (lf 794711) (lf 15436144742) (lf 10805829783)) (node (lf 11879702699) (lf 16040960235) (lf 117661971955796) (lf 11879702699)) (node (lf 9224227823600260169882) (lf 17114783975) (lf 9224227823600260169882) (lf 9224227823600260169882))) (node (node (lf 14027202705) (lf 5436448781) (lf 3211615) (lf 14027202705)) (node (lf 106113677893777) (lf 123709890978005) (lf 126455380754476) (lf 106113677893777)) (node (lf 106114751783085) (lf 139104396091565) (lf 139653412798566) (lf 106114751783085)) (node (lf 12684992669) (lf 17114816731) (lf 12684992669) (lf 12684992669))) (node (node (lf 1745045) (lf 1958095) (lf 3457393) (lf 1745045)) (node (lf 100616656707747) (lf 123710025162911) (lf 126456320278586) (lf 100616656707747)) (node (lf 3959873587) (lf 132507192058031) (lf 3959873587) (lf 3959873587)) (node (lf 106115691372703) (lf 1720444884026638398) (lf 106115691372703) (lf 106115691372703)))) (node (node (node (lf 1237127) (lf 1153027620096835744) (lf 1157564759124345024) (lf 1237127)) (node (lf 32437539397651) (lf 117112082825364) (lf 12214919222) (lf 32437539397651)) (node (lf 58827831877675) (lf 1603340847750594596) (lf 14227767368) (lf 58827831877675)) (node (lf 1107986125593821334) (lf 1007715) (lf 1107986125593821334) (lf 1107986125593821334))) (node (node (lf 1302663) (lf 1035941177349128326) (lf 3408169) (lf 1302663)) (node (lf 14966579355) (lf 794697) (lf 10469572636) (lf 14966579355)) (node (lf 12819226795) (lf 1126030764565946538) (lf 131955623329876) (lf 12819226795)) (node (lf 68723570860077) (lf 16577781943) (lf 68723570860077) (lf 68723570860077))) (node (node (lf 10403111059) (lf 14832738501) (lf 3342687) (lf 10403111059)) (node (lf 15101075617) (lf 139103322218709) (lf 13087719478) (lf 15101075617)) (node (lf 106114751766697) (lf 139104127393965) (lf 106114751766697) (lf 106114751766697)) (node (lf 1564735) (lf 1711436586065559612) (lf 1564735) (lf 1564735))) (node (node (lf 12282159251) (lf 62127843385361) (lf 3252619) (lf 12282159251)) (node (lf 127005875314855) (lf 9371950412022486253726) (lf 116561118134336) (lf 127005875314855)) (node (lf 1532083) (lf 9372022478413690945710) (lf 1532083) (lf 1532083)) (node (lf 140200551866551) (lf 9445881521099734106334) (lf 140200551866551) (lf 140200551866551))))) (node (node (node (node (lf 1204359) (lf 7084410014100092207262) (lf 141304359002353) (lf 1204359)) (node (lf 118209782210711) (lf 1080978823360118928) (lf 3416479) (lf 118209782210711)) (node (lf 1384489) (lf 123709890896033) (lf 589891) (lf 1384489)) (node (lf 12282388627) (lf 1657386792527724592) (lf 12282388627) (lf 12282388627))) (node (node (lf 92368641532038) (lf 1630403) (lf 3547567) (lf 92368641532038)) (node (lf 1286173) (lf 999917328870719638) (lf 1105992) (lf 1286173)) (node (lf 90673421238059478307602444) (lf 1612349146651181126) (lf 16107044936) (lf 90673421238059478307602444)) (node (lf 532521) (lf 2056439) (lf 532521) (lf 532521))) (node (node (lf 5435957261) (lf 1794253) (lf 3547567) (lf 5435957261)) (node (lf 10625756967207516225552) (lf 14832853147) (lf 13087604776) (lf 10625756967207516225552)) (node (lf 1450033) (lf 68727060930605) (lf 126458199326806) (lf 1450033)) (node (lf 12685107373) (lf 8523833451) (lf 12685107373) (lf 12685107373))) (node (node (lf 46731190509587) (lf 8707854109071898083468) (lf 3359079) (lf 46731190509587)) (node (lf 55528088969251) (lf 9298167940976811278492) (lf 126456051843126) (lf 55528088969251)) (node (lf 106114751733905) (lf 69826572574823) (lf 106114751733905) (lf 106114751733905)) (node (lf 69823216672815) (lf 1153060609606910140) (lf 69823216672815) (lf 69823216672815)))) (node (node (node (lf 1597603) (lf 106115691421873) (lf 141304358904001) (lf 1597603)) (node (lf 10805764233) (lf 14698586323) (lf 3539325) (lf 10805764233)) (node (lf 11812544678) (lf 9445746397716005126304) (lf 14362894422) (lf 11812544678)) (node (lf 1540244) (lf 132507191877809) (lf 1540244) (lf 1540244))) (node (node (lf 94568470151309) (lf 55531042086981) (lf 3244303) (lf 94568470151309)) (node (lf 121508719730837) (lf 9076798001593970114710) (lf 14362402902) (lf 121508719730837)) (node (lf 1062952877965025420) (lf 130857387475110) (lf 14228774996) (lf 1062952877965025420)) (node (lf 105016045559979) (lf 2056371) (lf 105016045559979) (lf 105016045559979))) (node (node (lf 11879456905) (lf 1925339) (lf 3490125) (lf 11879456905)) (node (lf 123708011454623) (lf 68725987057693) (lf 138549740404776) (lf 123708011454623)) (node (lf 62126769446957) (lf 132507057873069) (lf 126458870415456) (lf 62126769446957)) (node (lf 12953559197) (lf 16980599019) (lf 12953559197) (lf 12953559197))) (node (node (lf 14295408787) (lf 1712335) (lf 3285391) (lf 14295408787)) (node (lf 1368103) (lf 105784551419033653416149022) (lf 13893058618) (lf 1368103)) (node (lf 7084346957107568115856) (lf 132507192090855) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 106115691405471) (lf 1720444884832075870) (lf 106115691405471) (lf 106115691405471)))) (node (node (node (lf 188423) (lf 1153027620231151792) (lf 141304224555201) (lf 188423)) (node (lf 10738647176) (lf 5704818709) (lf 10470088732) (lf 10738647176)) (node (lf 1400875) (lf 7181475939) (lf 17047249022) (lf 1400875)) (node (lf 855784546461073558) (lf 9445818464107209818288) (lf 855784546461073558) (lf 855784546461073558))) (node (node (lf 1187975) (lf 125358017388738) (lf 3522845) (lf 1187975)) (node (lf 12819112095) (lf 712777) (lf 17046757502) (lf 12819112095)) (node (lf 11879702695) (lf 15906726059) (lf 123159530176596) (lf 11879702695)) (node (lf 1548349) (lf 17114783959) (lf 1548349) (lf 1548349))) (node (node (lf 1812127763) (lf 100344827939109294114897932) (lf 3277151) (lf 1812127763)) (node (lf 123708011454621) (lf 139103322218715) (lf 102266795671606) (lf 123708011454621)) (node (lf 106114751783081) (lf 132507057627309) (lf 138554572243056) (lf 106114751783081)) (node (lf 16980091053) (lf 17114816699) (lf 16980091053) (lf 16980091053))) (node (node (lf 1237015) (lf 1712209) (lf 3482023) (lf 1237015)) (node (lf 127004935774371) (lf 140202833862815) (lf 13087801408) (lf 127004935774371)) (node (lf 3691405331) (lf 140203907735727) (lf 3691405331) (lf 3691405331)) (node (lf 140200686117047) (lf 140204578693311) (lf 140200686117047) (lf 140200686117047)))) (node (node (node (lf 1368199) (lf 565315) (lf 3195139) (lf 1368199)) (node (lf 50031738724379) (lf 120960574849172) (lf 12483354682) (lf 50031738724379)) (node (lf 837765199746654370) (lf 1603340847750348836) (lf 14362001480) (lf 837765199746654370)) (node (lf 1107989974220062870) (lf 1007667) (lf 1107989974220062870) (lf 1107989974220062870))) (node (node (lf 1433735) (lf 4899528773) (lf 3457325) (lf 1433735)) (node (lf 12819095703) (lf 6376087579) (lf 116558702215196) (lf 12819095703)) (node (lf 16040452267) (lf 1941613) (lf 138552693194836) (lf 16040452267)) (node (lf 68723570860061) (lf 16577650871) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 12013723795) (lf 15906480325) (lf 3514795) (lf 12013723795)) (node (lf 123708011454609) (lf 123709890928797) (lf 12214403126) (lf 123708011454609)) (node (lf 97318390276241) (lf 8855504637150434525356) (lf 97318390276241) (lf 97318390276241)) (node (lf 69823350956091) (lf 14020088513050138345532) (lf 69823350956091) (lf 69823350956091))) (node (node (lf 14429642899) (lf 101553310987325458780586000) (lf 3449251) (lf 14429642899)) (node (lf 127005875298467) (lf 1843297) (lf 117660629778496) (lf 127005875298467)) (node (lf 1466531) (lf 1974385) (lf 1466531) (lf 1466531)) (node (lf 140200551866543) (lf 9445881521099734106302) (lf 140200551866543) (lf 140200551866543))))) (node (node (node (node (lf 1335431) (lf 9371810785588751483038) (lf 141304359002337) (lf 1335431)) (node (lf 7896026205551422750854) (lf 5704933395) (lf 3441021) (lf 7896026205551422750854)) (node (lf 10920688686960707141640) (lf 141302345474209) (lf 1597512) (lf 10920688686960707141640)) (node (lf 1540274) (lf 141303419363565) (lf 1540274) (lf 1540274))) (node (node (lf 24740957921293) (lf 1728707) (lf 3211529) (lf 24740957921293)) (node (lf 85837127663781805736280084) (lf 1108007568553951382) (lf 1695879) (lf 85837127663781805736280084)) (node (lf 103915728511147) (lf 1612345298024710182) (lf 16912449608) (lf 103915728511147)) (node (lf 1531963) (lf 2023635) (lf 1531963) (lf 1531963))) (node (node (lf 5435957257) (lf 1925325) (lf 3227973) (lf 5435957257)) (node (lf 106113677910173) (lf 14967070875) (lf 11274879016) (lf 106113677910173)) (node (lf 62125695688749) (lf 68726792429613) (lf 131955757547606) (lf 62125695688749)) (node (lf 12685107357) (lf 8523833435) (lf 12685107357) (lf 12685107357))) (node (node (lf 1220755) (lf 663631) (lf 3211631) (lf 1220755)) (node (lf 55528357404707) (lf 9298154428528259072156) (lf 131953610063926) (lf 55528357404707)) (node (lf 132504104607913) (lf 69826572574767) (lf 132504104607913) (lf 132504104607913)) (node (lf 69823216672799) (lf 1153060609606779068) (lf 69823216672799) (lf 69823216672799)))) (node (node (node (lf 106663500726406) (lf 106115691421857) (lf 141304358772929) (lf 106663500726406)) (node (lf 87970997764232) (lf 14698602707) (lf 3359103) (lf 87970997764232)) (node (lf 11342758024) (lf 1153045214564843680) (lf 15033983072) (lf 11342758024)) (node (lf 1499191) (lf 132507057660081) (lf 1499191) (lf 1499191))) (node (node (lf 112160656195725) (lf 55530505150469) (lf 3260687) (lf 112160656195725)) (node (lf 6375596059) (lf 5839167561) (lf 15033491552) (lf 6375596059)) (node (lf 3154468903) (lf 135255433986214) (lf 15435874383) (lf 3154468903)) (node (lf 9224227824150620029098) (lf 1728691) (lf 9224227824150620029098) (lf 9224227824150620029098))) (node (node (lf 11879587985) (lf 1053962173398220994) (lf 3244369) (lf 11879587985)) (node (lf 12953329821) (lf 68725718556701) (lf 11543314476) (lf 12953329821)) (node (lf 62125695672337) (lf 139104396091621) (lf 131956831289446) (lf 62125695672337)) (node (lf 16980123837) (lf 16980599003) (lf 16980123837) (lf 16980123837))) (node (node (lf 1286293) (lf 1695943) (lf 3309935) (lf 1286293)) (node (lf 88859811084653856798556166) (lf 140202833862875) (lf 116560715481146) (lf 88859811084653856798556166)) (node (lf 8855234388183685070992) (lf 140203907735787) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 140200686117051) (lf 1720444884832075838) (lf 140200686117051) (lf 140200686117051)))) (node (node (node (lf 319495) (lf 1153027620231151776) (lf 141303419248833) (lf 319495)) (node (lf 10738630792) (lf 120960574963908) (lf 11275395112) (lf 10738630792)) (node (lf 32438747504683) (lf 6778806307) (lf 647240) (lf 32438747504683)) (node (lf 1107989974220161190) (lf 1153054011731607728) (lf 1107989974220161190) (lf 1107989974220161190))) (node (node (lf 1302673) (lf 125358554259650) (lf 3277089) (lf 1302673)) (node (lf 14966595743) (lf 794709) (lf 100066027552796) (lf 14966595743)) (node (lf 16040468655) (lf 16846282987) (lf 125358553464916) (lf 16040468655)) (node (lf 68723839311931) (lf 17114783927) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 82814444134824463330082835) (lf 14832771277) (lf 3293535) (lf 82814444134824463330082835)) (node (lf 12953329809) (lf 139103053766869) (lf 105565330604086) (lf 12953329809)) (node (lf 132503030849705) (lf 139104127590605) (lf 132503030849705) (lf 132503030849705)) (node (lf 16980091037) (lf 2072701) (lf 16980091037) (lf 16980091037))) (node (node (lf 10256777031044682629126) (lf 62127843418185) (lf 3359091) (lf 10256777031044682629126)) (node (lf 100617059377319) (lf 140202699612375) (lf 12885491776) (lf 100617059377319)) (node (lf 3959840803) (lf 140203773485287) (lf 3959840803) (lf 3959840803)) (node (lf 140200686117039) (lf 140204310257855) (lf 140200686117039) (lf 140200686117039)))) (node (node (node (lf 1630343) (lf 680003) (lf 3227907) (lf 1630343)) (node (lf 837756402579759250) (lf 1761367) (lf 12886007872) (lf 837756402579759250)) (node (lf 1053937981860438178) (lf 1933541) (lf 15033172040) (lf 1053937981860438178)) (node (lf 9076653868811560468630) (lf 811091) (lf 9076653868811560468630) (lf 9076653868811560468630))) (node (node (lf 1433759) (lf 5436416069) (lf 3522861) (lf 1433759)) (node (lf 14966579351) (lf 14967087323) (lf 126454307012636) (lf 14966579351)) (node (lf 12819226791) (lf 59930565189677) (lf 139652204838996) (lf 12819226791)) (node (lf 68723839311917) (lf 2056315) (lf 68723839311917) (lf 68723839311917))) (node (node (lf 14161207443) (lf 15906611405) (lf 3391845) (lf 14161207443)) (node (lf 2886000675) (lf 139103322218701) (lf 13893025846) (lf 2886000675)) (node (lf 132503030833321) (lf 9298226494919463764140) (lf 132503030833321) (lf 132503030833321)) (node (lf 69823216705591) (lf 1711436585126035516) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 12282224791) (lf 132506252353741) (lf 3219847) (lf 12282224791)) (node (lf 127005875364007) (lf 6510338129) (lf 126456722931776) (lf 127005875364007)) (node (lf 1466515) (lf 1657386792662171728) (lf 1466515) (lf 1466515)) (node (lf 140200551866527) (lf 9445881521099733975230) (lf 140200551866527) (lf 140200551866527))))) (node (node (node (node (lf 1335443) (lf 9371806279240076607646) (lf 141304359002305) (lf 1335443)) (node (lf 10805764245) (lf 102157552558725185994768402) (lf 3473789) (lf 10805764245)) (node (lf 97318121824393) (lf 1153045214564942032) (lf 14227767363) (lf 97318121824393)) (node (lf 12617924756) (lf 132507192107217) (lf 12617924756) (lf 12617924756))) (node (node (lf 24740957888517) (lf 1613893) (lf 3227913) (lf 24740957888517)) (node (lf 85837127663781805736230924) (lf 1108003719927611542) (lf 14227767303) (lf 85837127663781805736230924)) (node (lf 846773498580123788) (lf 135255904018630) (lf 17046683720) (lf 846773498580123788)) (node (lf 94905178124558541550665770) (lf 2023603) (lf 94905178124558541550665770) (lf 94905178124558541550665770))) (node (node (lf 10805715085) (lf 1794243) (lf 3195211) (lf 10805715085)) (node (lf 12953329823) (lf 9224371956933029675162) (lf 116559507521576) (lf 12953329823)) (node (lf 26941055115281) (lf 132507057873125) (lf 138552827412566) (lf 26941055115281)) (node (lf 16980091067) (lf 8523833403) (lf 16980091067) (lf 16980091067))) (node (node (lf 14295408787) (lf 778319) (lf 3244399) (lf 14295408787)) (node (lf 55528357437477) (lf 1826911) (lf 138550679928886) (lf 55528357437477)) (node (lf 132503030800529) (lf 110620845065368920025317422) (lf 132503030800529) (lf 132503030800529)) (node (lf 106115691405495) (lf 1153060608667254972) (lf 106115691405495) (lf 106115691405495)))) (node (node (node (lf 4630814725) (lf 141300197744829) (lf 141304224686305) (lf 4630814725)) (node (lf 10738647188) (lf 14430134419) (lf 3383707) (lf 10738647188)) (node (lf 96768366002312) (lf 1153045214430625952) (lf 15435874371) (lf 96768366002312)) (node (lf 11437260579116744491030) (lf 1153054011731837136) (lf 11437260579116744491030) (lf 11437260579116744491030))) (node (node (lf 385041) (lf 97926090784102505085681668) (lf 3424531) (lf 385041)) (node (lf 10805829787) (lf 712789) (lf 15435874311) (lf 10805829787)) (node (lf 7449468971) (lf 1108016365720617126) (lf 17047347326) (lf 7449468971)) (node (lf 9224227824150620029082) (lf 137455463973042) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 14027071633) (lf 5436448837) (lf 3342675) (lf 14027071633)) (node (lf 15100813469) (lf 68725718491165) (lf 116559775957036) (lf 15100813469)) (node (lf 97318524526761) (lf 139104396091597) (lf 138553901154406) (lf 97318524526761)) (node (lf 139101174472877) (lf 17114816747) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 14295474325) (lf 1827023) (lf 3408241) (lf 14295474325)) (node (lf 88859811120685952352403462) (lf 140202833862871) (lf 117660227125306) (lf 88859811120685952352403462)) (node (lf 8855301943827497320592) (lf 140203907735783) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 106115691372719) (lf 1720444884831944766) (lf 106115691372719) (lf 106115691372719)))) (node (node (node (lf 1122439) (lf 1153027620231053472) (lf 1157564759124345056) (lf 1122439)) (node (lf 32437673631771) (lf 120960574963860) (lf 12214255623) (lf 32437673631771)) (node (lf 32438613270563) (lf 1603340847750594628) (lf 1695816) (lf 32438613270563)) (node (lf 1107989974220161174) (lf 1153054011597390000) (lf 1107989974220161174) (lf 1107989974220161174))) (node (node (lf 1433745) (lf 963883583311200390) (lf 3227943) (lf 1433745)) (node (lf 12819095707) (lf 696393) (lf 13087506460) (lf 12819095707)) (node (lf 11745452199) (lf 16040943787) (lf 126458065109076) (lf 11745452199)) (node (lf 33539064438813) (lf 16577781975) (lf 33539064438813) (lf 33539064438813))) (node (node (lf 10134659219) (lf 15906513101) (lf 3318163) (lf 10134659219)) (node (lf 15100813457) (lf 123709890928845) (lf 12214362166) (lf 15100813457)) (node (lf 132504104607919) (lf 139104127590573) (lf 132504104607919) (lf 132504104607919)) (node (lf 9298023808194401632412) (lf 1711436586065690684) (lf 9298023808194401632412) (lf 9298023808194401632412))) (node (node (lf 10671546515) (lf 62127843418129) (lf 3424627) (lf 10671546515)) (node (lf 127005338443943) (lf 9371954918371161129118) (lf 13893107776) (lf 127005338443943)) (node (lf 1499315) (lf 8855513644349823500462) (lf 1499315) (lf 1499315)) (node (lf 140200686117023) (lf 140203773386943) (lf 140200686117023) (lf 140200686117023)))) (node (node (node (lf 9740205138888510980100) (lf 811075) (lf 3326211) (lf 9740205138888510980100)) (node (lf 981871590655615122) (lf 122609976533143) (lf 1597575) (lf 981871590655615122)) (node (lf 1053944579064422562) (lf 1876164) (lf 15301640264) (lf 1053944579064422562)) (node (lf 532535) (lf 811059) (lf 532535) (lf 532535))) (node (node (lf 927837191354318982) (lf 12175328519692063703106) (lf 3359031) (lf 927837191354318982)) (node (lf 14966841503) (lf 14832853203) (lf 100066832859176) (lf 14966841503)) (node (lf 16040452263) (lf 68727060930661) (lf 123159664394326) (lf 16040452263)) (node (lf 68723570745373) (lf 8523849851) (lf 68723570745373) (lf 68723570745373))) (node (node (lf 7748434236364146507923) (lf 14832738445) (lf 3424613) (lf 7748434236364146507923)) (node (lf 11476983971) (lf 139103053717709) (lf 116560447045686) (lf 11476983971)) (node (lf 106114751766673) (lf 1957999) (lf 106114751766673) (lf 106114751766673)) (node (lf 69823216705583) (lf 139104127525053) (lf 69823216705583) (lf 69823216705583))) (node (node (lf 14429905047) (lf 123709085556881) (lf 3375485) (lf 14429905047)) (node (lf 8486285992611741450374) (lf 123710025212113) (lf 131954281152576) (lf 8486285992611741450374)) (node (lf 12550856883) (lf 1657386792662171696) (lf 12550856883) (lf 12550856883)) (node (lf 140200551833775) (lf 9445881521099197104318) (lf 140200551833775) (lf 140200551833775))))))
set_option maxRecDepth 65536 in
private def p2331633 : Prog := (q (q (q (q (q (q (q (q (q (w 0x155624c819f0939 0x155e15882b90a35 0x155c29f82b30a39 0x155e07c810e8a7f) (w 0x107a2acc1c90309 0x136a20fc0010842 0xfe41da8421833e 0xa0406d830c8ab7)) (q (w 0x7dc0fa803f0a7e 0x128c28b855b09ea 0x156e1fc83ff0766 0x11222aec1cd07c5) (w 0x411f841d08f2 0x11261a6831c883b 0x157e16a82df0499 0x10a22b0c47308c1))) (q (q (w 0x4018841b08fa 0x9c04c80970ac7 0x10fa2b2c0a7014a 0xad428e443f891e) (w 0x118e24784628a3b 0x14fa2b3c0210221 0x64404982a901ae 0x13140b380210212)) (q (w 0x1c40c445698346 0x15a22b6c1770ad7 0x128c100803f076a 0x15a60f984f50a2e) (w 0xff2240c4830901 0x8e41b983b50ad2 0xdbc25185170a0a 0x8408745698ab6)))) (q (q (q (w 0x5942b3803e821f 0x35401f456f83ee 0xe822b8c217018e 0x15bc2b8447588ea) (w 0x67c26284f502ca 0xdcc2b484db0342 0xdce2ad84a30a2e 0x11fa2adc2cd07b1)) (q (w 0xa241504569891e 0x15c60bd800c8adf 0x12322b9c1770309 0xeb40c4448d891e) (w 0x6122bbc2970aeb 0x120423745718ae2 0x15ee14482a68af3 0x1ae035817d0311))) (q (q (w 0x111a2bec3c907c5 0xc411f842908fa 0x16060ee83ee8aff 0x15c22c1c17b0309) (w 0x27a2b8c4a30a0a 0x11ec22f409f8172 0x1426284800c88bf 0xf8a2c2c1790309)) (q (w 0x1940c3435786ae 0x7340c2458782fa 0x162e0f681ae8b13 0x11bc22ec48308b9) (w 0x16360a9803e8907 0x10ee24384730875 0x64a211c4230865 0x2cc01f443383de))))) (q (q (q (q (w 0x66e1d3819a8b1f 0x10ce07a843303de 0xb20f5c1eb007d 0xb6093812904c2) (w 0x9860f983b507f5 0x164607881810331 0xf5a2c9c473090d 0x6ba21dc1230876)) (q (w 0xf5a0d7c1970746 0x6c22cac3bf068a 0xf241f041b187a6 0x96c12c83e08b2f) (w 0xed410081968b33 0x167607a803e8b37 0x167e0fa81f7007d 0x16861f7848d08fd))) (q (q (w 0xfba2d1c1f9032d 0x7a40f542e985d2 0x7ec0fe803e83d3 0x7ee223823e83d7) (w 0xdf20fec4070af9 0xf1c0d3423f86c6 0x27605b809c86fb 0xc6205bc3bf07ad)) (q (w 0x4d401f44078622 0xadc25c4447809a 0x55c01f44b98976 0x55401f415782d2) (w 0x15a62b484408afb 0x7f22d2c07d007d 0x1c414b41fd839a 0x16160e085848b4f)))) (q (q (q (w 0x16a606a8163042d 0x16ae18c839907ad 0xf040ee85a107ad 0x16b603f81988b43) (w 0xe661ed83990631 0xc722d7c0f10329 0x22c084435586aa 0x16c603f81968117)) (q (w 0x4aa2d9c07f054d 0xadc293425f84be 0x3e40ca45b58792 0x17e03d805e8b6f) (w 0x16e60e68071030d 0x157c2ddc3a90b4d 0xf2c28985b50a7a 0xc8a297c3c90a5e))) (q (q (w 0x10a401843238622 0x157e19f83d68853 0xfa230c59308c1 0xe0a2c9c15f02a2) (w 0xc622dac3d70af2 0xe7c1ed846188c2 0x72c0c5439b8736 0x6241d682988b7b)) (q (w 0x65c09e858e8b7f 0x11e4213458f8332 0x111623c8444884f 0xfa2e0c3bf07dd) (w 0xe8c1ff449b8936 0x80401f43ff8802 0x3e41bb420183fe 0x9c41d58335032a)))))) (q (q (q (q (q (w 0xcd61da83ff07fa 0xfa200c1630b19 0xa822c6c1f103de 0x6522e1c2bf057a) (w 0x1e404645c581ea 0x65403e859c811b 0x1fc152459d832e 0x172605182e48b8f)) (q (w 0xaa2216c46b0859 0xfea151c2a3074a 0xd410342a986ea 0xd7c1c84037806e) (w 0x147615b851c840f 0x172e205836f0721 0xa8a24dc4eb0935 0xeac0ca44eb80fe))) (q (q (w 0xcd619a83fd01ea 0x173616082bd07f9 0x65a2e7c3ab07f9 0x11d2041c3bb0106) (w 0xe2c1ff4475891e 0x110624784408ba3 0xc2000c41b0001 0xbbc184441b885a)) (q (w 0x7cc2058216885b 0x8e61118238891f 0x8da1bcc27106f1 0x9bc17c42378446) (w 0x8d6110823485f3 0xbda119c2210465 0x6c080426f84de 0xbde13883768203)))) (q (q (q (w 0x21207fc01b01fd 0x9ac14140858032 0x8e00b802284d7 0x111a118c2210461) (w 0x4c03a427184e2 0x1d6132827a8027 0x8ba00fc011003d 0x99c175422f8436)) (q (w 0x9ee134836884cb 0xa1a141c26906cd 0x54076421d843a 0x5600a80ee81db) (w 0x1592077c17f035d 0x10ac01841af836e 0x15621780548063 0x872129c44b04a5))) (q (q (w 0x11dc1d0421d889e 0xbae2398470850f 0x152129c45b04a5 0x11ec143405588f6) (w 0xd9e221843c850f 0x7ea000c47d0001 0x11e421841fb88fa 0xdde23c843686d3)) (q (w 0x11521d0c46b08d1 0x884006442b88ae 0x906120800c8443 0x32112c2250019) (w 0x88c00642498492 0x91e123800c8447 0x32217c5050019 0x144c00644318986))))) (q (q (q (q (w 0x10f625b800c886f 0x32221c5110019 0x13cc00644478a16 0x113e26c800c8897) (w 0x932006c50d0019 0x2c12640098012 0x93624f824c8017 0x8da11cc26d0471)) (q (w 0x74111423784da 0x936252824c8447 0x10c2136c4a3085d 0x12cc21b442f892a) (w 0x10de249843c8863 0x111a21ec4b10885 0x12a428444438956 0x112e24e844a888f))) (q (q (w 0x32227c499089d 0x24225400d895a 0x115e004844688ab 0x17a22dc3d30b15) (w 0x7e40d8405f80ce 0xedc11c406782fe 0xa5a0d8c2a3054a 0xdd419342a58752)) (q (w 0xd40b644698762 0xc7412d823088d7 0x5241c1431d863e 0x11c608a85628707) (w 0xeba22bc00b08ad 0x1a40c3447382f6 0x2c22a406982fa 0x94091445589ee)))) (q (q (q (w 0xd441f34147828e 0xf9223cc1cf08ef 0xc44192447b839a 0x11f61b183ec864b) (w 0x4f407f4493878e 0x17602e83ae81ff 0x113a241c48306fd 0x125626e800b0012)) (q (w 0xba224ec0e70631 0x55a174c3c703b6 0x76c249449f83e2 0x12a60bb85888947) (w 0xc6225bc225075d 0x78c21440e381c6 0xd341f041e383ca 0xc66295845683cb))) (q (q (w 0x115e10c849f0429 0x10c2071c31501c5 0x7741f6443182f6 0xdb41e783f8893f) (w 0xf040dd855a8987 0xa0c1d0845289b3 0x81c1f643a184ca 0x8640af859e840f)) (q (w 0xc4c24e44dd842a 0x13de0bb818889e7 0x16d226ec1c909b9 0x61a282c3430292) (w 0xd1424e41878396 0x5840e48218893b 0x158424383d68a13 0x143624e83450a17))))))) (q (q (q (q (q (q (w 0x2dc288c57906fd 0xecc177856e8a27 0xeec03f857a8ab7 0x158e0bb81988ac3) (w 0x169219ec33d09e5 0x16340ca819701fa 0x16e02d808481fb 0x70e0bc81c30309)) (q (w 0x472279c1670af9 0x139a06fc13701be 0x88208ec4d30782 0x16fc0be813782f6) (w 0x166411945658312 0xa5c12c82328adf 0x15ee05a82f88af3 0x58e06881630431))) (q (q (w 0xde22bec1f505ed 0x4d61cb838f026a 0xf0e1e183c50afd 0xcba1e2c2890b4d) (w 0x65a2c5c3b106de 0x7242b945998b9e 0x159603885648ae7 0x16d2191c3630645)) (q (w 0xd842bf45a5867e 0x2d42cc436186ca 0x15f41fc45998162 0x9c22bec2bd0b9a) (w 0xed410a82130b32 0x33410c459983e6 0x344062803e819b 0x49c1a5811e818b)))) (q (q (q (w 0xee407e40d18256 0x47e230859481fb 0x64a093c1b70351 0x12c08641938336) (w 0x604111419b8216 0x16fe01180928b4f 0x17360c080fb0331 0xd8c11f82fd07d5)) (q (w 0x121c175847f091a 0x5c40ee818e847f 0xfae19f840685fb 0x133a2e7c1e70425) (w 0x16522e9c4f90296 0x5ec22745d5837a 0x144a034c069030a 0x3e40cc444f867e))) (q (q (w 0x16be0c085ae8baf 0x176619f850b07d5 0x5be085819b02dd 0x176e00c801b0331) (w 0xfea2bcc5790531 0xc7a2eec3d303f2 0x2ec0ca45df8462 0x20415545e18332)) (q (w 0x3cc1944081851e 0x8540a980c48557 0xeb415040c58426 0x1634041803e8653) (w 0x8de00e82368107 0x31606281630b19 0x5161a0814506fd 0x8e20b1c0850125))))) (q (q (q (q (w 0x104423c4239803a 0x2061dd808088f3 0x16ca02fc28f00bd 0x176c2c745b38776) (w 0xd8613483608b1f 0x15f61e8824b0af9 0x86410a81690b3d 0xd14073843a8bc7)) (q (w 0xe5412b83908bcb 0x120e1b1848284af 0x179e1f1825d07c9 0x148a2f4c33f0635) (w 0x120c20345eb856e 0xadc2b2852a880f 0x16c2241c517094a 0x1b42de44a58776))) (q (q (w 0x14ae1a183d68a2f 0x52e0a583430a25 0xa520ccc17f0331 0x120c01f456f8ade) (w 0x7a624181e8807f 0x163a0abc48302ad 0x120c2ce458f8906 0x167e241859e8b3b)) (q (w 0x8020f5c48303d5 0x120c2c642018906 0x2e241800a8b1b 0x222c9c4830b25) (w 0x120c22b40098906 0x13ce24184f288af 0x137207ec48301f9 0x120c06244dd8906)))) (q (q (q (w 0x20e2418082818b 0x10022d8c4830bc5 0x6c0c944018906 0x166413044838032) (w 0x6400e82a68b33 0x16f6005826c803b 0x322d1c17f0b45 0x110a2f1c0090016)) (q (w 0x169a2f6c0090016 0x3e419685a78306 0x7e40bf819c8bdf 0x178e16f85e2833b) (w 0x432288c51107ad 0x8042ce410d81e2 0x3ec19645db8bb6 0xe3c02883908be3))) (q (q (w 0x354063803e80a3 0xaa61e782a88be7 0x15822cdc07d0b35 0xee42e645f58b4e) (w 0x17de032844a8b9b 0x16ca07fc0ff0ac5 0x163a2d3c3ad0b4e 0x126048808f0092)) (q (w 0x12722c7c3bb00fe 0xae428c449d8622 0x88a2fdc2b50bf3 0x7641f745fd80ca) (w 0x66410245ff85ce 0x6c01c803b0906 0x5c04841998032 0x19403c80908c03)))))) (q (q (q (q (q (w 0x68c0d084d48123 0x178e16a85e28c07 0x6c2194c3a70651 0xc62302c28f00f6) (w 0xf0c1f646078692 0xa242bc436186c2 0x96c1ad43c380e2 0x18260bc818884b7)) (q (w 0xfc228ec51d0a65 0x111a133c26904ce 0xca2134c5830b0e 0x1ec09b43f18446) (w 0x25404780170ad6 0x2d4137413780e2 0x9be0018604816b 0xe9c0bd801d0441))) (q (q (w 0x4dc05a826f0ad6 0xa2414c829705aa 0x762fd853f00e2 0x9bc2b5817b07e1) (w 0x62c05482e3057a 0xa6414b813704b2 0x7429f80710512 0x107c10e401d8bf6)) (q (w 0x5f403281888153 0x5f40bd800c816b 0x14720bec56b026f 0x7600e817d003a) (w 0x8e20bec28508e9 0x7c082421d81f2 0xa161dc85b684b3 0xb560738341080d)))) (q (q (q (w 0x1312171c363089d 0x19411243a78346 0x163c2d981990b22 0x6660bb83bb00fe) (w 0x17f21f8c2af0a35 0x1fc2c781990b22 0xfc40ccc1770776 0xadc1f48209074e)) (q (w 0xcfc28585e8874f 0x8404a42298452 0x180c0cf84be880f 0xadc210444f8412) (w 0x142e0cf84e2897f 0x52a1d3c3a7097d 0x87c18b414b837a 0x374076421b8436))) (q (q (w 0x12fe00485bc81bb 0x1312299c3bb0b59 0x954172453f856e 0x16de15b85248b5b) (w 0xa122dec3b90329 0xfa2f7c3b90bde 0x7240c5414f829e 0x17f60e685828bf7)) (q (w 0xaa22f8c3b90be1 0xed42d142a98762 0x6761da819c8b47 0x1a22f1c2d90bc5) (w 0x102c2d840698396 0x99e13383608b63 0xb521b0c3b50bb5 0x19413642d58292))))) (q (q (q (q (w 0x12de00584b68bb7 0xfc22ebc3b90bad 0xadc29043f1856e 0x6241d685788c0b) (w 0xd1408f457980e2 0x11de0e98476823f 0x1462305c3bf0abd 0x183e298860d8566)) (q (w 0x13bc252c1770949 0x184615b853489df 0x67c26f81990c1d 0x6661f48209098e) (w 0x9a2309c079088d 0x68c0cc461583a6 0x45c1be4199874e 0xcdc06f417582ea))) (q (q (w 0x8d611a826281bf 0x12da04fc2c5013d 0xbda131c24d0012 0x65209dc3370276) (w 0x2cc10142c583f2 0xbde07c858a8407 0x53e0cd814f0215 0x66e13a827904cd)) (q (w 0x72133c1770329 0x64300427581ae 0xcde1a285aa84f3 0xfb2196c3b10659) (w 0x4be0ef81a7025e 0x7840d480ad07dd 0x77e1da82c4815b 0xfea0f0c17f0b79)))) (q (q (q (w 0xb161e981ad0276 0xf72222c4450899 0x13d225bc343037e 0x163a2c5c4fb055a) (w 0xf1c24f45ab82ee 0x8841128294893f 0x936126800b0012 0x11c22dec0bb0b7d)) (q (w 0x6a41be80970132 0x3540f44471878e 0x12da300c2190426 0x7cc25244b78596) (w 0xa3c03d82a68c2f 0x11742408398854f 0x186619f83168733 0x120422e80e7066d))) (q (q (w 0xeac0368186866f 0x6a42b483d6830f 0x10f62c1843c8ad3 0x604078810f06c1) (w 0x1e407f8196821f 0x662003c177000e 0x19404640ff8ada 0x14dc038858e811b)) (q (w 0x1482302c1770c0a 0x18142a1861b8566 0x8540f884008c0b 0x161c21e461d8432) (w 0xd40258162887b 0x167c2e8821682c7 0x174620a830d0502 0x1742290c2b90a41)))))))) (q (q (q (q (q (q (q (w 0x26c1d045d185de 0x49c2e083ed0232 0x12341be80ad025e 0xf12093c3c10882) (w 0x13641ec85370592 0x15440ee812708fe 0x36430d85430ba2 0x12c41bd85210a96)) (q (w 0x13440e584bd0366 0x181427181710392 0x13c40e6854f0782 0x48a093c43d0382) (w 0x53413b8253001e 0x7ec20d8027059e 0x114c22c8119083e 0xdf40ba812f08a2))) (q (q (w 0x1104246836704ca 0x122404b80990136 0x16842b4847f0916 0xd0c1e08171016e) (w 0x14b428784af03ba 0x72c25e81b30a42 0x704278860509c6 0x7342a781270a9a)) (q (w 0x3e21e81c909a2 0x8e412a855b05c9 0x364216830d0afa 0x14842a5840d05de) (w 0x10f40e681270396 0x150c00785510766 0x6e4295400f8c36 0x48e1e38580816f)))) (q (q (q (w 0x142a093c3430705 0x3e00784fd0c0a 0x7a2129c4030b2d 0x9de10a821902d2) (w 0x2da172c3bb0b8d 0x120c24c40b78782 0x9e603882788687 0xd0c0f3844b0332)) (q (w 0x67425980050006 0xe4019803b0936 0xce24c80190036 0x126400c801b0ac5) (w 0x24c06c84ac8037 0x12ac00b80190562 0x67624c801b0776 0xe40ce82050905))) (q (q (w 0xcc0d2801b076a 0x3200dc4990076 0x9e406c8447056a 0x6400185550126) (w 0x6c0c68017000a 0x5e40e0845a8007 0x36038829a800b 0x8e200bc557001d)) (q (w 0xc841bc40198642 0xce1b7800e8037 0x3a01cc327001d 0xcbc007403b8656) (w 0x4061908100831b 0x3a0cec3b9001d 0xec40074205876e 0x3e607c800e8473))))) (q (q (q (q (w 0x3a13cc36b001d 0xdc4007429b86ea 0x3ee07d800e864f 0x3a079c0f3001d) (w 0x11a400740f781ee 0xcbe2e5800e8657 0x4d207ec0fd001d 0x17c400741358642)) (q (w 0xaa6154800e8687 0x3a1b5c5cd001d 0x175c0074285850a 0xaae155800e86df) (w 0x3a17bc2f7001d 0xcb400743718bde 0xb1619082c4865b 0x4ea007c1e1001d))) (q (q (w 0xc84003413b8642 0x7862f1824c800f 0x91c124819905f6 0xc1f4801d0482) (w 0x936079803a803b 0x8e20dbc1b708e1 0xc01f43218276 0x7a600181e8807f)) (q (w 0x9c20abc00302ad 0xc2ce42718006 0xde6001859e86eb 0x8020f5c00303d5) (w 0xc2c642018006 0x6c600181b08707 0x892120c0030481 0xc12442258006)))) (q (q (q (w 0x91e00182468493 0x164a110c0030441 0xc22b43a18006 0xede00184f28763) (w 0x137207ec00301f9 0xc2b243b98006 0x31600180c487b3 0x16c2041c0030105)) (q (w 0xc20044038006 0x107e00185988803 0x53a216c0030be5 0xc300414f8006) (w 0x9de0018276887b 0xfa001c0030c39 0x1f40c9444b80fa 0x84610884010327))) (q (q (w 0xe0a228c383042d 0x10b21b8c3710042 0x114e1d8821303de 0xdd222bc3b50bb9) (w 0xa7c04944598706 0xf2c13c8338853f 0x27604e83fc8673 0x4dc0c480710a39)) (q (w 0x116e01983f8826f 0x114c063c0c702ad 0x11a603e85be88a7 0x10f217bc23705ed) (w 0x3541bc44718382 0x101a241c4030426 0x111403a440781aa 0x622117c24f045e)))))) (q (q (q (q (q (w 0x17840a7424f82f6 0xb1207cc17701f2 0x53e0bf81f9076a 0x2be05880af01dd) (w 0x2c60ac81c90425 0x5a068c04701a1 0x22c21940ef86e2 0x120a045c42d01ea)) (q (w 0x174c29c42c58816 0x104e209813686e3 0x4da069c0d3026d 0x101409b440d881a) (w 0x103e2078136880b 0x4da16cc2d9026d 0x33c09b4415882a 0xb6e16d8136819f))) (q (q (w 0x4da204c409026d 0xb5c09b42dd85ba 0x9f613e813685af 0x4da177c2ef026d) (w 0xbcc09b42ed85da 0xbc6178813685e7 0x4da17fc2ff026d 0xa0409b43018602)) (q (w 0x9fe13f81368503 0x4da181c303026d 0xb4409b40d981b2 0xc16182813685a3) (w 0x4da169c2d3026d 0x32409b40cb8196 0x36e06d81368193 0x4da06bc0d7026d)))) (q (q (q (w 0xc1c09b430f861e 0xc261848136860f 0x4da185c30b026d 0xbec1704137861a) (w 0xbee17d841685c3 0x2b2057c0b3015d 0xf1c09740ad878e 0xc361e08568825f)) (q (w 0xfe21e3c2d907c9 0xadc294441785de 0xe941fc44338a2a 0xc1c1a683870ade) (w 0x13c183434d85b2 0xb5c183404f8612 0x41c01d430784fa 0xf642194445872a))) (q (q (w 0x21e04381888867 0xe82241c2ef0541 0x122610a821903e2 0x72229c4530761) (w 0x7622a80090016 0x240058221063d 0xd561aa83cd0796 0x116201ec03d08d5)) (q (w 0xe0a1d1c3a30756 0x9fc187445981b6 0x6be21981ae84ff 0x10a2018c4330061) (w 0x10cc20d44298866 0x7ee21981fa8837 0x78a235c4330afd 0x10cc20e41e38866))))) (q (q (q (q (w 0x6de21981b6883b 0x10ce16b82d10929 0xeba22dc23908b5 0x23a1d7c177033a) (w 0x15ac29e449980e2 0x11a601a84688937 0x12ae16982dd0039 0xd8c0e1814b099d)) (q (w 0x5fc0d184c7050a 0x111c07880e08297 0x61427b81ab00ca 0x52e29c814b02fe) (w 0x52c0bfc1a3098d 0x6ae1db83948297 0x111c100818306e9 0xed408781110042))) (q (q (w 0xecc17783fc8223 0x4e609c803e86c7 0x67c27c81c90589 0x4dc177860e86eb) (w 0xd2c18c44ad8502 0x105409b434b86a6 0x12be140813686a7 0x4dc0e5828d0b59)) (q (w 0xbbc20182a10612 0xecc28c82b901b2 0x14ec0e682688807 0x12ce0cf84de8963) (w 0x79225ec34f0c0d 0x36c01f41e586aa 0x68c27c44d18196 0x6b419083fe89b3)))) (q (q (q (w 0x13e2190c3d307fa 0x66429e43fd833e 0x9a40e484f889bb 0x5741ba44e38332) (w 0x12ea1bac4e30a7a 0x131a0ddc1bb0a2e 0x13e21bac3750342 0x72422944e38332)) (q (w 0x342278c1a309f2 0x2c42c1838303de 0x138c0ae81c90762 0x3460e184f1098e) (w 0x14f40bf815d0221 0x4461ba84df01a2 0x13e220fc1c9083d 0x14f41e8841f0222))) (q (q (w 0xdd426f834b01a2 0x111c078817e81a3 0x5dc299858f00ca 0x67c26f81118c1e) (w 0x35411f80fc8697 0x7240bb848901b2 0x33401b802c847f 0x131c08980b102b2)) (q (w 0x5c40ee81a1034e 0x11fc220823f09be 0x70c27683c10c16 0x13b40dd853d0392) (w 0x14e41a584f90386 0x84a016c53501a2 0xee421681f502a2 0xd2c27c81c9005a))))))) (q (q (q (q (q (q (w 0x185429d402d863a 0x67407c402d805a 0x3460598138819b 0x131c0d0857309bd) (w 0x11c068812881f3 0xb40e480478256 0x3460e482130432 0x346068815901f1)) (q (w 0x136207cc281072d 0x35c256412981a2 0x81a095c3610572 0x1464095853d03b6) (w 0x5740cf84df02ee 0x12340168129098e 0x13e40da83d708fe 0x185429d83c101a2))) (q (q (w 0x111a016c1c309da 0x56c010810f0122 0x334251853d06c2 0x70c27681a3098e) (w 0x14e40cf84df02ee 0xf5c23f848d005a 0xf0406884f9036a 0x70c27686150a76)) (q (w 0x5640238218805b 0xcec0d084c70162 0x67c27c81c9005a 0x13e4088802d89be) (w 0xb601681770ab2 0x1072023c4a50a61 0x9aa058c0990136 0x30c0d740cd84aa)))) (q (q (q (w 0x7ec0308435059e 0x454203841b0852 0x25c04d81170232 0x1040b8830d034e) (w 0x141c0f9837909be 0x8240ec8341094e 0x108c23f84410782 0x5a030c0b70916)) (q (w 0x9ac10580370042 0xb9c09b830904aa 0x18429e849307de 0xf0405b847f091a) (w 0x73410684bb0a76 0x14e401684cf0396 0x5e0ec81b3034a 0x84049819102dd))) (q (q (w 0x137c10081ff01ae 0x13e40cc853d033e 0x9a429a802d002e 0x16bc3094017898e) (w 0x5dc29e83b5032e 0x13e40cf84df0332 0x14f201bc017098e 0x4dc17382f30246)) (q (w 0x50c20085b504e6 0x1861e080d9042e 0x8bc13080410745 0xb8c11e835f0a7a) (w 0x85a068c5b50a22 0x3a406881430116 0xa1418883eb062e 0x117c03084df02ee))))) (q (q (q (q (w 0x2dc23f8485091a 0xdc0e6853b0782 0xb42678341002e 0x9a40d985390a6a) (w 0xac40234017898e 0x5e2fc8016806f 0x8f40ec8037045d 0x117c058831b061a)) (q (w 0x9c1cf8313062a 0x14142428029004a 0xf0405b85e50a1a 0x72c0e684bb0a76) (w 0x6cc1a084a70a0e 0x68426f814901ce 0x133c134801709b2 0x5e29c8535005a))) (q (q (w 0x4ec0338059013d 0x115c1da85a3066a 0x14e414282e30a7a 0x52c29e402582f2) (w 0x68c263802503f2 0x70429d84f906e2 0xb40d981c7038a 0x9600b84ed0a6a)) (q (w 0x5e40fc814f0509 0x9400b84ed09ba 0xde27c817f09f2 0x4cc29e82d5001d) (w 0x10040b68457098e 0x854057804d04e2 0x9401b81e70b9e 0x14d429c802d099e)))) (q (q (q (w 0xff2007c01709da 0x2e420040258382 0x140f683210426 0x131c0bc84b309f2) (w 0x1626f80250342 0x1429e858509c5 0x1600b84ed001e 0x14ea007c2e101b1)) (q (w 0x31425d40178952 0xf5c26381b3037e 0xd1422e8481093a 0x12942ff84ea804b) (w 0x133c1df80250922 0x14c400c8535005a 0x185c29e80170566 0x138c00bc2b30a62))) (q (q (w 0xb1c040809c804b 0x12f41ef82f5051a 0xeec2e140378776 0x13615c82ee808f) (w 0x130c18c82b905b9 0xdc1f08047009a 0x14bc0c281d5038e 0x1429d80250a7a)) (q (w 0x14c41dd81770032 0x3ac29940258566 0x117c18b823b064a 0xc4423f848508c6) (w 0x6b40e284ba806f 0x77c1b180df0596 0xf0427681f908ae 0xf5c1ee853d077a)))))) (q (q (q (q (q (w 0x6f41a280370baa 0x133c00b84f9004a 0xacc2988535005a 0x95409b401782ee) (w 0xa3404383190612 0x130c19482a10546 0x66429e83b305de 0x14c400c80050572)) (q (w 0x2a423a40258566 0x39423f80990136 0x47c1eb830d01d2 0x72c25d84030a7a) (w 0x36410b821903b2 0x6e40b883c10572 0x11c41ea834509da 0x68426381650962))) (q (q (w 0x5c26f802509f2 0x141c00c82b30a62 0x1401684cf094e 0x166a00bc5350622) (w 0x5c28c402582ee 0xb4c16e8318802f 0xdbc03f82f6806f 0x66426f853d02ee)) (q (w 0x11e0d1819f098e 0x5c02384b109f1 0x18340094059800a 0xddc07682fd00a6) (w 0x464141846706d2 0x5d40d3849f015a 0x10fc220848d025e 0x7742ca830d08fe)))) (q (q (q (w 0x6e40b8834506f6 0xa7c11b40138782 0xaa41bc820d0042 0x95c1ae84c30656) (w 0x8e401982c5065e 0x137c27680130a7a 0x40c0b280ef08e2 0x1400b805907aa)) (q (w 0x4e01684cf0a6a 0xc6c15d822d08d5 0x2b418681b7025e 0xc54220845f0b82) (w 0x1214248839f0626 0x165419b850d08fe 0x13b429e81d90782 0x70424782170976))) (q (q (w 0x5a406a81b30396 0x5dc07e84530082 0x131c07381a109be 0x1425385070026) (w 0x133c02c8345002e 0x12009c535005a 0x5c00984f9008e 0x116a009c31d000b)) (q (w 0xa041ca401785da 0xce0e084ec805b 0x13da020c2d907c1 0x10c40c4404780ca) (w 0x14f2029c071016a 0xfa029c053056e 0x14c293405984ea 0x18620a850880a7))))) (q (q (q (q (w 0xeec1c185c50105 0x20613d838080cf 0x85a034c0690969 0x10b2041c41501b2) (w 0xcc27c408782a6 0x93c03584368067 0x504101409d80e2 0x13c184820103d6)) (q (w 0x13e1d9836307f2 0x27e06b80c9007d 0x424045802108a1 0x2be108810a8153) (w 0x10b4203844b011d 0x1e403f8442816f 0x110a05cc0af01e2 0x24c023802100ce))) (q (q (w 0x10b407881770172 0x111a033c0af01ea 0x3c40238071055a 0x19c05780f5016e) (w 0x19c023826c80cf 0x22a023c0af01e2 0x16a401f4067810e 0x64a043c07d0322)) (q (w 0xc05484010416 0x21a001c04700ce 0x21e00180f5008e 0x11c010810708a1) (w 0x21c049800300ce 0x36404a400380ce 0x19e086826c808f 0xd84293856b0331)))) (q (q (q (w 0x13d40bb80670042 0x13ea033c0b50006 0x21e2a4800301fe 0x22e0c181810885) (w 0x21c1b080210219 0x8404884428153 0x22c054808706c2 0x14ca045c5a7010f)) (q (w 0x22e043808b043a 0x22c2d982a70449 0x21c1dd807f0b22 0x22e0598468810f) (w 0x22c25282af0a91 0x940bb849b004a 0x5dc024402581fe 0x22e169847a8093))) (q (q (w 0x85410980cb02ad 0xd541f240a9882a 0x2ce0b9817c815f 0xa5205bc0710aed) (w 0xf9c1d483cb04b6 0xddc01840b9878e 0xadc1ec84ce8063 0x158426340c5899a)) (q (w 0x7429740d18992 0x35602083cb079a 0x78a04ec09d0971 0x7741be40df8002) (w 0xd541ab40ed82e2 0x2c004822281df 0x3d615e813681e3 0x30e20d84350185))))))))) (q (q (q (q (q (q (q (q (w 0xcda027c2ef009d 0x74c06240fd837e 0x42623b80c481ff 0x4361a4834f0039) (w 0x11e200ac01504b1 0xd640e7816104be 0x4461578534821f 0x364030c0610189)) (q (w 0x47e0e480c4822f 0x15e04980570129 0x17ea091c2210531 0x3bc062412980ca) (w 0x4ae03d808e81df 0x33609b80cd0611 0x151209cc5eb0a71 0xecc20b413b8786))) (q (q (w 0x52e0e880c48287 0x3120a7c15f0189 0xd44062415182ba 0x56609081d682a7) (w 0x5aa08dc1210235 0x484015415b8242 0x576090835a8057 0x3120afc12106b9)) (q (w 0xe840624125824a 0x5ae28480c482c3 0x2e201ec1210079 0x43c06240b98242) (w 0x31609480c4821f 0x31e10a80c70879 0x15a01ac0350b79 0x5a40f440238046)))) (q (q (q (w 0x31e0e080c7087a 0x9da090c3cd08f5 0xc3a094c1e901b6 0x90c13e83070af6) (w 0xe620b4c2950466 0x5b60738345037e 0x42416f85b90039 0xf2c1e6852f0756)) (q (w 0x5be0a980ff07c6 0x43c0c3800f02d5 0x3fc1f183cd0212 0x12aa007c16f02a6) (w 0x5bc002800f056a 0xf8c077852f0796 0x160a9810901fe 0x3e19f84610abd))) (q (q (w 0x2a2077c4050081 0x27207fc4150252 0x34c04e41098a2e 0x43e16d809c81a7) (w 0x272037c06f0139 0x15c0b140cf819e 0x5e00b80528253 0x194044836b085d)) (q (w 0x8dc1a1842e8113 0x224024858f00f2 0x126227819d02ee 0x8dc1d3832d00a5) (w 0x10bc03f84c701f6 0x254046809300e2 0x50402c4079889e 0x65411b818d065a))))) (q (q (q (q (w 0x10bc1b580fb00fe 0x1e4048819d02ee 0x9622780250092 0x12626482b30989) (w 0x3441d3804d00a5 0x12400c829d09d6 0x96012844f098a 0x992024c1570105)) (q (w 0x136236842b055e 0x14fc02cc3d9098d 0xabc241844280f3 0x17b2044c2250446) (w 0xe3a046c2d305ba 0x94c1a4840f05fe 0xadc28d40918692 0x34620783c90286))) (q (q (w 0xdca048c36d0121 0x3bc00980d1055a 0x103c048836d0692 0x13c29840918792) (w 0xdcc15982b7006e 0x2441e4840f069a 0x34615984be809f 0x13c17782ed0bda)) (q (w 0x94a027c34f0122 0x94a0a0c04f05a6 0x240444143809e 0x13c07783190016) (w 0x2261e480910282 0x2241d980d10119 0x22604881410286 0x13c04482dd04a5)))) (q (q (q (w 0x12fa044c1fd009f 0xb6401b808d856e 0x2241a7809105a6 0x103c1e4804f08f6) (w 0x78404684bc806f 0xeac2ae404f869e 0x13e027840f0b12 0x1572044c0d90431)) (q (w 0x103c02783490796 0x2362d584fa809f 0x664048c2b709e9 0x103c1a4824501aa) (w 0x354009803700a6 0x34620782450692 0x741a7827d0269 0x14c027840f01a2))) (q (q (w 0x81411b40d1806e 0x46c06ac2ab049a 0x4c4092815b038e 0x9e419c839100a2) (w 0xf8c027840f01a2 0x8d2028c40f0796 0xae13e81670056 0x3be04f827f02b5)) (q (w 0xac0778327071d 0x754002827d01a2 0x74255840f07ce 0x14c027844900a2) (w 0x7413e8397006e 0x14c027840f00a2 0xb642dd4005806e 0x43420780050082)))))) (q (q (q (q (q (w 0x1601b8053009e 0x4a00ec0f301c1 0xdc02981990122 0xf140b4402b881e) (w 0x79401b802b0516 0xae207800505a6 0x141e6840f0115 0x70410a40058056)) (q (w 0xde0e080fe8057 0x10541d884590151 0xe0c10580f88083 0x59420a8088809f) (w 0x226177805280a3 0x272045c40900a5 0x104c09040a9838a 0x29c01380b081a3))) (q (q (w 0x16c02e40a5814a 0xacc26d405b810a 0xadc27c405d89c2 0xd2c27c40a789ea) (w 0x960d1802481df 0xca06ec12d01b9 0xb4c06840338696 0x3e625880ee81a3)) (q (w 0x13a07fc3bf07d9 0x2bc05c404f841e 0x2e61e98052815f 0x14a086c3b500a5) (w 0xf3c029411b8766 0x4961e880528243 0x14a096c23900a5 0x7e402941318816)))) (q (q (q (w 0x5061fb8052826b 0x14a0a1c3f300a5 0x7cc029415387ea 0x58e0f6805282b7) (w 0x14a0b3c1f500a5 0xa6c029416983ee 0x5be206805282d7 0x14a0b9c2f300a5)) (q (w 0xfec029417587fe 0x14e1fc805282fb 0x6a0bfc3e905f1 0xfa420c401b87d2) (w 0x60e1f482fa8303 0x272036c06d0139 0x2ac04e41858396 0x2760a5809c8157))) (q (q (w 0x562050c0a30141 0x5b408740a38146 0x4d40be414b8592 0x1bc0878296826b) (w 0x13fc002850080df 0xe6078803882b3 0x3c609681250242 0xe52092c06d0315)) (q (w 0x7bc10582810036 0x1c123401b8706 0xb0415f801708e6 0x16ac2c54007821a) (w 0x5b6087806d01de 0x974125856d0b91 0x94260860302da 0xb9427d416d800a))))) (q (q (q (q (w 0xafc16880ef055e 0x9740b68455057a 0x5b601284c10c06 0x30606c80c10091) (w 0x6e20a801b08a5 0x6c024807d0181 0xb041618007075e 0x1408485c90496)) (q (w 0x56a003c41504ba 0x2f403f804902fe 0xaf42e480ab011e 0x36412e8005000e) (w 0x88a003c41508a6 0x14cc02f801901f6 0x4dc0bf85f50b66 0x7c40f382810142))) (q (q (w 0x36420a815b0706 0x17e23480488037 0x1c168810f0036 0x1f40cb400781b2) (w 0x6e1d283ad0092 0x6c1c1820b0059 0xea415f82630662 0x97400383ad074a)) (q (w 0x1722003c41508a6 0x4dc15e80bd0932 0x20c024838d01b2 0x6e002841504ba) (w 0x1262016c0d90069 0x54c044814300b6 0xb9c15e85c10b92 0x76427380d904ba)))) (q (q (q (w 0xf0c1a38432806b 0x8c15b80850026 0x4dc14084db0b7e 0x123400d802d006a) (w 0x4740df83db08fe 0x139c03480c7022e 0xb2400281a1000e 0x5b406c84150676)) (q (w 0xacc033400780f2 0x177a00dc007010e 0x67c22a402385a2 0x8c01ac495005b) (w 0x1c00d825d02ca 0x4b401c4023868e 0x5e04580f1002e 0x3cc18f80b50441))) (q (q (w 0x8e00380230216 0xb6168802d0865 0xb401cc199014d 0x186268806080b7) (w 0x6c08580f700b6 0x1412e815f02a2 0x97400b80070046 0x24c11b8444802f)) (q (w 0x27c09b80bd05e2 0x8e1ca8155076e 0xfc11b80f70075 0x194047807700f6) (w 0xa0401dc0d50492 0x5c00380230606 0x92401080568047 0x8c18280d50076))))))) (q (q (q (q (q (q (w 0x6aa00bc007002e 0x382010c0c90606 0x194083824902f6 0x4dc05e808f0126) (w 0x841998395076e 0x17240364023800e 0xee0bd81890ad6 0x3bc2c5819f00b9)) (q (w 0x924035826f00af 0x1401182ff0076 0x8e00d825d0496 0x22c01cc5790071) (w 0x1722011c3470046 0x8c02881850af2 0xd1c125825d000a 0x59c01f4023800e))) (q (q (w 0x61410c403b82d2 0x84003405181a6 0xa8c16880568043 0xfc08080bb0016) (w 0x42c17f8281027a 0x8c00c801b072a 0x5e00b800704ba 0xedc1c680bf026d)) (q (w 0x5e0108007002e 0x57c18f83d90461 0x15e1d380908043 0xd202dc25d00b5) (w 0x5c02d8175057a 0x5e12e80230036 0x45a01ac3d90639 0x97401180170042)))) (q (q (q (w 0x16c0454017800a 0x8c00d8017082a 0x8607a85c8802f 0x27c016818b013a) (w 0xe1c01a815f00c2 0x42c09f801b070a 0x1c002825d0662 0x1b2011c0170712)) (q (w 0xb404f80230042 0x4fc01a815f00c2 0xcc41c483870216 0x1c00d8017070a) (w 0x48a003c25d000a 0x1c40058009044a 0xacc2a3400985a2 0x4d200bc3c30017))) (q (q (w 0x46c029401b821a 0xadc29d40218112 0x66427a40238a4a 0x5e00b8022805b) (w 0x364003804f00bd 0x132c0d084e70082 0x5fc0a04023800a 0x1c09b8393057a)) (q (w 0x2c1e18198800f 0x2dc0cc400b8a4a 0x15b415c8420806b 0x2c0cc803505b2) (w 0x139c0dc84d28017 0x56c086817c806b 0x13e06c83528083 0x4c40ba81730091))))) (q (q (q (q (w 0x1e003830e80a7 0x16e28f83c30c21 0x16c2a085790221 0x8540b4816080b7) (w 0x2e400d405d8432 0x17e00285b68037 0x3ea030c0250981 0x163c27585f70032)) (q (w 0x11404040198a66 0x1094232801f005e 0x5dc0448018803f 0x13ec15780ee8033) (w 0x5dc2b586030032 0x2200cc1a30c06 0x6403c400985ae 0xbe14883168033))) (q (q (w 0x3ba022c579014d 0x21c210406587e2 0x19e07782b7053a 0x192034c0d7095d) (w 0x15e400c804500ce 0x11602581288033 0x32015c1630055 0x11740a5831b044e)) (q (w 0xa92006c34501ce 0x2603881210012 0xa040348089000d 0x3640b781690076) (w 0x5bc06c805c800f 0x5f202ec019023e 0x196096812102d6 0x1a033c1090031)))) (q (q (q (w 0x1e2003c16902ae 0x2c418640698342 0xc4c18a80270052 0x52400785e5073e) (w 0x135c084800709ca 0xd4269811d092e 0x640ec816302b6 0x174073834500d2)) (q (w 0x1764032400780b6 0xc3c08e80130866 0x5bc270802b055e 0x152014c1bf01b2) (w 0x427780630132 0xabc1148011003e 0x87c1898315004e 0x414242839f073a))) (q (q (w 0x10ec2ec801300e6 0x65c075855f001e 0x5dc13383bd0012 0xa408680410036) (w 0x9cc1af81750112 0x10e4237812706fe 0xd140b7814901fa 0x13a000c1bf01ce)) (q (w 0x12402981730716 0x11a004c4e50106 0x124025813900e2 0x65c099807d007e) (w 0x43410b817704ce 0x1c03380010012 0x174034816f00b6 0xc2a000c01901b2)))))) (q (q (q (q (q (w 0x12402981730716 0x60008078800f 0x25403882af0a75 0x4cc2a3803f0096) (w 0xdec01e8267094a 0x56c06c8217021a 0x8c003400982de 0x56c10b80090aa6)) (q (w 0x17400084e701b2 0x600c816f00d2 0x45406e80970061 0x9c2003c1a70352) (w 0x2610a82130196 0xec0b484010acd 0x332007c0190002 0x85c0b2840102e6))) (q (q (w 0x3c0b780d90b52 0x572000c0190002 0x3e1f185e70662 0x240ba830107c9) (w 0x26297816f042a 0x53c00780210089 0x56c01d80db0432 0x14bc00c816f0012)) (q (w 0x640e68001000a 0x15e428c40018002 0x415c8001056a 0x131c00184de8003) (w 0x5c4003818e800b 0x13a41748086800f 0x123405484f50842 0x6cc2ca82b908fe)))) (q (q (q (w 0x3e2004c00100b6 0x14ea007c2b50af2 0x1462008c0130822 0x6615a82b907b2) (w 0x15e4008401b80be 0x400581590036 0x104c05740118032 0x4e42a982d9039a)) (q (w 0x400581590022 0x15c00040118032 0x5e4051806e8037 0x1c42b585750316) (w 0x6400d80ef003f 0xa1a00dc01107aa 0x1341418311005e 0x2b409781190136))) (q (q (w 0x136c0b880ed0352 0xd1400c82b709d2 0x121422f8441077e 0x11fc24685c101fe) (w 0x16c00881bf0b2a 0x15e400940218002 0x20c0ec80210047 0x59402880370006)) (q (w 0x8600d8019082a 0x2b409780c30149 0xc6c1cd822b0526 0x39c0a3833d01c6) (w 0x128428184e9098a 0xd1400c82cd056e 0x108c23f848d0882 0x121422f848b06ce))))) (q (q (q (q (w 0x4400081bf0b2a 0x31c084802300b6 0x6400d84150412 0xacc09d40118042) (w 0x4600881390a46 0x394074814d01bd 0x1764171847d0166 0x157c23f848d0622)) (q (w 0x41df801100b6 0x400584f48033 0x161c2fe826c8037 0x51200dc01b039a) (w 0x6c292402186ca 0x3bc16c80b68037 0x8402d4023856e 0x8a010c0110002))) (q (q (w 0x40058501001e 0xadc134400b8036 0x17f4120824903c2 0x7342c380d10036) (w 0x6c00b800b001e 0x2430480a28017 0xad407783d500e2 0x3bc038818b0016)) (q (w 0xb40004009856a 0x15b421084f4801f 0xadc077400f801e 0x2c1ea801e802f) (w 0x18400780170012 0xad40c180128013 0x4ac136400f87aa 0x13a2009c51b0bb6)))) (q (q (q (w 0x38408980ed0b0a 0x1104009817b01e6 0x157c00c847f055e 0x2c1df801100b6) (w 0x136c28184a10002 0x492001c00301b2 0x146400181b3037e 0x441bd800b001e)) (q (w 0x15e426280090002 0x16940a680068007 0x6c404d819b00e6 0x5c4173830d015a) (w 0x10fc00185a103ba 0x86c23f848d0882 0x841a0848508be 0x442af848705d6))) (q (q (w 0x16c000800b077e 0xc8c11d8618800f 0x44000805b0622 0x117c23f84630016) (w 0x741124013890a 0x1c08983ad051e 0x157c23f844101da 0x400583bf0022)) (q (w 0xcc134400780b6 0xefc2af8013000e 0x2c0848005094e 0x14c4000801100b6) (w 0x2400182b70566 0x2c0048109037e 0xadc02c40058af2 0x29a001c003000a)))))))) (q (q (q (q (w 0x160018103004a 0x113421383770029 0x9c18a836500ea 0x144c21c82510086) (w 0x6842f285050a1a 0xefc1a081bf01fa 0xb540a480e70016 0x16c00880010006)) (q (w 0x160848004800f 0x121411e845f0bd1 0x1c2af85050013 0x39c1df8005037e) (w 0x16c005800f0006 0x16000801106f6 0x146a007c08d09a9 0x17a411382990512))) (q (q (w 0x42425b848508be 0x940738071001e 0x684002800b0206 0x16c00880030572) (w 0x604187400f8562 0xf540878109019e 0x34237812704e6 0x402d800f000a)) (q (w 0xc005801106f6 0x1c004855e8027 0x11bc0938013037e 0x1407383bf001a) (w 0x40058003001e 0x2001c05b0022 0x3142b840018072 0x415b8003023e)))) (w 0xc08f8268800b 0xc7400285790002 0x7b2 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2331633 : (runProg 5 (evenMask 217) (s2331633,get4 s2331633 0) p2331633).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h44 h60 h64 h66 h76 h82 h90 h100 h113 h116 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u59 := (R u60 (R u44 (R u28 Z3062 28) 44) 60)
  have u58 := (R u60 (R u44 (R u28 Z3068 28) 44) 60)
  have u52 := (R u60 (R u44 (R u28 Z3072 28) 44) 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2331633 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1598,Z3262,(R (R u1 Z18 1) u5 5)⟩,⟨Z535,Z2057,Z3874,Z535⟩,⟨Z969,Z2465,Z4077,Z969⟩,⟨(R u121 Z1276 121),(R Z2882 u52 52),(R u121 Z1276 121),(R u121 Z1276 121)⟩⟩,⟨⟨(R u76 Z184 76),(R u101 (R u65 Z1692 65) 101),Z3328,(R u76 Z184 76)⟩,⟨(R Z649 u69 69),(R Z2217 u108 108),(R Z3915 u100 100),(R Z649 u69 69)⟩,⟨Z1076,Z2594,(R Z4109 u100 100),Z1076⟩,⟨(R u60 (R u28 Z1403 28) 60),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u60 (R u28 Z1403 28) 60),(R u60 (R u28 Z1403 28) 60)⟩⟩,⟨⟨Z334,(R u101 Z1890 101),Z3589,Z334⟩,⟨Z754,(R u101 Z2310 101),Z3984,Z754⟩,⟨(R u71 Z1175 71),Z2766,Z4141,(R u71 Z1175 71)⟩,⟨(R u90 Z1527 90),(R u57 Z3112 57),(R u90 Z1527 90),(R u90 Z1527 90)⟩⟩,⟨⟨Z440,(R u101 Z1941 101),Z3780,Z440⟩,⟨(R (R Z859 u82 82) u113 113),Z2377,Z4042,(R (R Z859 u82 82) u113 113)⟩,⟨Z1223,Z2808,Z1223,Z1223⟩,⟨Z1569,(R Z3205 u122 122),Z1569,Z1569⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1606,Z3298,(R u65 Z32 65)⟩,⟨(R u76 Z574 76),(R u121 Z2093 121),Z3878,(R u76 Z574 76)⟩,⟨(R (R Z1017 u82 82) u92 92),(R Z2484 u108 108),Z4086,(R (R Z1017 u82 82) u92 92)⟩,⟨(R (R (R u90 (R Z1338 u82 82) 90) u92 92) u122 122),Z2889,(R (R (R u90 (R Z1338 u82 82) 90) u92 92) u122 122),(R (R (R u90 (R Z1338 u82 82) 90) u92 92) u122 122)⟩⟩,⟨⟨Z267,Z1726,Z3384,Z267⟩,⟨Z694,(R Z2221 u108 108),Z3922,Z694⟩,⟨(R Z1124 u82 82),(R (R Z2642 u113 113) u116 116),Z4114,(R Z1124 u82 82)⟩,⟨Z1470,(R u121 Z2940 121),Z1470,Z1470⟩⟩,⟨⟨(R u71 Z365 71),(R u101 Z1899 101),Z3665,(R u71 Z365 71)⟩,⟨(R u76 Z791 76),Z2329,Z3991,(R u76 Z791 76)⟩,⟨Z1195,Z2781,Z4146,Z1195⟩,⟨(R u90 Z1537 90),(R u121 Z3132 121),(R u90 Z1537 90),(R u90 Z1537 90)⟩⟩,⟨⟨(R u90 Z472 90),(R u37 (R u7 Z1974 7) 37),Z3822,(R u90 Z472 90)⟩,⟨Z883,Z2388,(R Z4053 u100 100),Z883⟩,⟨Z1228,Z2832,Z1228,Z1228⟩,⟨Z1581,Z3211,Z1581,Z1581⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1641,Z3305,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R u76 Z596 76) u92 92) u108 108),(R u44 Z2119 44),Z3882,(R (R (R u76 Z596 76) u92 92) u108 108)⟩,⟨(R (R (R Z1022 u82 82) u92 92) u116 116),(R u57 Z2490 57),Z4094,(R (R (R Z1022 u82 82) u92 92) u116 116)⟩,⟨Z1384,(R Z2907 u116 116),Z1384,Z1384⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1760 u66 66) u100 100),Z3425,(R u7 (R Z317 u5 5) 7)⟩,⟨(R u71 Z736 71),(R u60 (R u44 Z2229 44) 60),Z3930,(R u71 Z736 71)⟩,⟨(R u71 Z1158 71),(R u101 Z2729 101),Z4132,(R u71 Z1158 71)⟩,⟨Z1499,(R u121 Z3036 121),Z1499,Z1499⟩⟩,⟨⟨(R u71 Z370 71),(R u37 Z1909 37),Z3752,(R u71 Z370 71)⟩,⟨Z798,Z2356,Z4012,Z798⟩,⟨Z1210,Z2794,Z4161,Z1210⟩,⟨(R u90 Z1543 90),(R u121 Z3143 121),(R u90 Z1543 90),(R u90 Z1543 90)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R u101 (R u71 Z2000 71) 101),Z3829,(R u90 (R u76 Z482 76) 90)⟩,⟨Z945,Z2415,Z4060,Z945⟩,⟨(R u57 Z1248 57),Z2839,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1585,(R (R Z3236 u59 59) u64 64),Z1585,Z1585⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1658 u92 92),(R Z3312 u124 124),(R u71 (R u65 Z125 65) 71)⟩,⟨Z605,(R (R Z2167 u108 108) u122 122),Z3906,Z605⟩,⟨Z1032,(R (R Z2563 u52 52) u58 58),(R Z4105 u100 100),Z1032⟩,⟨(R Z1391 u92 92),(R u57 Z2923 57),(R Z1391 u92 92),(R Z1391 u92 92)⟩⟩,⟨⟨(R u71 Z327 71),(R Z1814 u100 100),Z3509,(R u71 Z327 71)⟩,⟨(R u71 Z746 71),(R u60 (R u44 Z2240 44) 60),(R Z3968 u100 100),(R u71 Z746 71)⟩,⟨(R u71 Z1169 71),(R Z2748 u113 113),Z4136,(R u71 Z1169 71)⟩,⟨Z1509,(R u121 Z3040 121),Z1509,Z1509⟩⟩,⟨⟨(R u65 Z424 65),(R u101 Z1936 101),Z3757,(R u65 Z424 65)⟩,⟨(R u76 Z803 76),Z2367,Z4037,(R u76 Z803 76)⟩,⟨Z1219,Z2799,Z1219,Z1219⟩,⟨Z1553,(R (R Z3181 u58 58) u64 64),Z1553,Z1553⟩⟩,⟨⟨(R u76 Z522 76),Z2030,Z3854,(R u76 Z522 76)⟩,⟨Z952,Z2434,Z4070,Z952⟩,⟨(R u121 (R u90 Z1268 90) 121),Z2858,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z1592,Z3258,Z1592,Z1592⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1600,Z3292,(R u65 Z25 65)⟩,⟨Z538,(R Z2060 u100 100),Z3875,Z538⟩,⟨Z970,Z2476,(R Z4079 u100 100),Z970⟩,⟨(R u121 Z1277 121),(R (R Z2885 u52 52) u64 64),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨(R (R Z190 u66 66) u100 100),(R u101 (R u65 Z1698 65) 101),Z3339,(R (R Z190 u66 66) u100 100)⟩,⟨Z652,(R Z2218 u108 108),(R Z3916 u100 100),Z652⟩,⟨Z1102,(R (R Z2615 u52 52) u59 59),(R Z4110 u100 100),Z1102⟩,⟨(R u60 (R u28 Z1412 28) 60),(R u121 Z2935 121),(R u60 (R u28 Z1412 28) 60),(R u60 (R u28 Z1412 28) 60)⟩⟩,⟨⟨(R u7 Z338 7),(R u101 Z1891 101),Z3620,(R u7 Z338 7)⟩,⟨(R Z783 u12 12),(R u101 Z2311 101),Z3986,(R Z783 u12 12)⟩,⟨Z1182,Z2768,Z4142,Z1182⟩,⟨(R u90 Z1531 90),(R u57 Z3116 57),(R u90 Z1531 90),(R u90 Z1531 90)⟩⟩,⟨⟨Z447,Z1957,Z3784,Z447⟩,⟨Z868,Z2379,Z4045,Z868⟩,⟨Z1225,Z2811,Z1225,Z1225⟩,⟨Z1571,(R Z3206 u122 122),Z1571,Z1571⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1634,Z3299,(R u65 Z33 65)⟩,⟨(R u76 Z577 76),(R u121 Z2096 121),Z3879,(R u76 Z577 76)⟩,⟨(R (R (R Z1018 u82 82) u92 92) u116 116),Z2485,Z4088,(R (R (R Z1018 u82 82) u92 92) u116 116)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u92 92) u122 122),Z2895,(R (R (R u90 (R Z1340 u82 82) 90) u92 92) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u92 92) u122 122)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z1729,Z3385,(R (R Z294 u66 66) u69 69)⟩,⟨Z697,Z2222,Z3924,Z697⟩,⟨(R Z1128 u82 82),(R (R Z2643 u113 113) u116 116),Z4115,(R Z1128 u82 82)⟩,⟨Z1475,(R u121 Z2941 121),Z1475,Z1475⟩⟩,⟨⟨(R u71 Z366 71),(R u101 Z1901 101),Z3677,(R u71 Z366 71)⟩,⟨Z794,Z2345,Z3997,Z794⟩,⟨Z1197,Z2783,Z4148,Z1197⟩,⟨(R u90 Z1538 90),(R u121 Z3136 121),(R u90 Z1538 90),(R u90 Z1538 90)⟩⟩,⟨⟨(R u90 Z476 90),(R u101 (R u71 Z1988 71) 101),Z3823,(R u90 Z476 90)⟩,⟨Z917,Z2404,Z4055,Z917⟩,⟨Z1229,Z2833,Z1229,Z1229⟩,⟨Z1582,(R (R Z3232 u59 59) u64 64),Z1582,Z1582⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1654 u92 92),Z3306,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R u76 Z597 76) u92 92) u108 108),(R u44 Z2132 44),Z3898,(R (R (R u76 Z597 76) u92 92) u108 108)⟩,⟨Z1023,(R u57 Z2493 57),Z4102,Z1023⟩,⟨(R Z1388 u92 92),Z2909,(R Z1388 u92 92),(R Z1388 u92 92)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z1761 u66 66) u100 100),Z3458,(R u71 Z319 71)⟩,⟨(R u71 Z739 71),(R u60 (R u44 Z2231 44) 60),Z3938,(R u71 Z739 71)⟩,⟨(R u71 Z1161 71),(R u101 Z2736 101),Z4133,(R u71 Z1161 71)⟩,⟨Z1500,(R u121 Z3037 121),Z1500,Z1500⟩⟩,⟨⟨(R u1 Z398 1),Z1931,Z3754,(R u1 Z398 1)⟩,⟨Z800,Z2358,Z4034,Z800⟩,⟨Z1213,Z2795,Z4163,Z1213⟩,⟨(R u90 Z1544 90),(R u121 Z3144 121),(R u90 Z1544 90),(R u90 Z1544 90)⟩⟩,⟨⟨Z493,Z2011,Z3830,Z493⟩,⟨Z947,Z2418,Z4066,Z947⟩,⟨(R u57 Z1251 57),Z2841,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z1586,Z3253,Z1586,Z1586⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u37 (R u1 Z1666 1) 37),Z3319,(R u71 (R u65 Z126 65) 71)⟩,⟨Z609,(R (R Z2169 u108 108) u122 122),Z3908,Z609⟩,⟨(R Z1070 u69 69),(R (R Z2567 u52 52) u58 58),(R Z4106 u100 100),(R Z1070 u69 69)⟩,⟨(R Z1392 u92 92),(R u57 Z2925 57),(R Z1392 u92 92),(R Z1392 u92 92)⟩⟩,⟨⟨(R u71 Z328 71),(R u44 Z1820 44),Z3531,(R u71 Z328 71)⟩,⟨(R u71 Z748 71),(R u37 Z2291 37),Z3971,(R u71 Z748 71)⟩,⟨(R u71 Z1171 71),Z2753,Z4138,(R u71 Z1171 71)⟩,⟨Z1510,(R u121 Z3041 121),Z1510,Z1510⟩⟩,⟨⟨(R u65 Z427 65),(R u101 Z1937 101),Z3763,(R u65 Z427 65)⟩,⟨Z804,Z2368,(R Z4038 u100 100),Z804⟩,⟨Z1220,Z2802,Z1220,Z1220⟩,⟨Z1557,(R Z3183 u58 58),Z1557,Z1557⟩⟩,⟨⟨(R u76 Z523 76),Z2033,Z3861,(R u76 Z523 76)⟩,⟨Z958,Z2435,Z4071,Z958⟩,⟨(R u121 (R u90 Z1270 90) 121),Z2859,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z1594,Z3259,Z1594,Z1594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1603,Z3293,(R u65 Z26 65)⟩,⟨Z545,(R u57 Z2074 57),Z3876,Z545⟩,⟨(R Z993 u52 52),Z2477,(R Z4080 u100 100),(R Z993 u52 52)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u92 92) u122 122),Z2887,(R (R (R u90 (R Z1336 u82 82) 90) u92 92) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u92 92) u122 122)⟩⟩,⟨⟨Z261,(R u101 (R u65 Z1703 65) 101),Z3352,Z261⟩,⟨Z675,(R Z2219 u108 108),Z3920,Z675⟩,⟨Z1104,(R (R Z2618 u52 52) u59 59),(R Z4112 u100 100),Z1104⟩,⟨Z1447,(R u121 Z2937 121),Z1447,Z1447⟩⟩,⟨⟨(R u7 Z341 7),(R u101 Z1892 101),Z3635,(R u7 Z341 7)⟩,⟨Z787,(R u101 Z2317 101),(R Z3987 u100 100),Z787⟩,⟨Z1186,Z2771,Z4143,Z1186⟩,⟨(R u90 Z1532 90),(R u57 Z3117 57),(R u90 Z1532 90),(R u90 Z1532 90)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R u37 (R u7 Z1962 7) 37),Z3820,(R u90 (R u76 Z469 76) 90)⟩,⟨Z871,Z2380,Z4046,Z871⟩,⟨Z1226,Z2815,Z1226,Z1226⟩,⟨Z1572,(R Z3207 u122 122),Z1572,Z1572⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z1635,Z3300,(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R (R u76 Z593 76) u92 92),(R u121 Z2102 121),Z3880,(R (R u76 Z593 76) u92 92)⟩,⟨(R (R (R Z1020 u82 82) u92 92) u116 116),(R Z2486 u108 108),Z4090,(R (R (R Z1020 u82 82) u92 92) u116 116)⟩,⟨Z1341,Z2901,Z1341,Z1341⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z1731,Z3386,(R (R Z295 u66 66) u69 69)⟩,⟨(R u7 Z720 7),(R u44 Z2225 44),Z3926,(R u7 Z720 7)⟩,⟨(R u7 Z1141 7),(R (R Z2644 u113 113) u116 116),Z4122,(R u7 Z1141 7)⟩,⟨Z1495,(R u121 Z2944 121),Z1495,Z1495⟩⟩,⟨⟨(R u71 Z368 71),(R u101 (R Z1904 u69 69) 101),Z3691,(R u71 Z368 71)⟩,⟨(R u76 Z796 76),Z2348,(R Z4005 u100 100),(R u76 Z796 76)⟩,⟨Z1198,Z2790,Z4158,Z1198⟩,⟨(R u90 Z1539 90),(R u121 Z3137 121),(R u90 Z1539 90),(R u90 Z1539 90)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R u101 (R u71 Z1997 71) 101),Z3824,(R u90 (R u76 Z478 76) 90)⟩,⟨Z940,Z2411,Z4056,Z940⟩,⟨Z1231,Z2834,Z1231,Z1231⟩,⟨Z1583,(R (R Z3233 u59 59) u64 64),Z1583,Z1583⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1655 u92 92),Z3310,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R u76 Z598 76) u92 92) u108 108),(R (R Z2164 u108 108) u122 122),Z3900,(R (R (R u76 Z598 76) u92 92) u108 108)⟩,⟨Z1025,(R u57 Z2497 57),(R Z4103 u100 100),Z1025⟩,⟨(R Z1389 u92 92),(R Z2910 u116 116),(R Z1389 u92 92),(R Z1389 u92 92)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1762 u66 66) u100 100),Z3472,(R u71 Z320 71)⟩,⟨(R u71 Z740 71),(R u60 (R u44 Z2235 44) 60),Z3963,(R u71 Z740 71)⟩,⟨(R u71 Z1165 71),(R u101 Z2740 101),Z4134,(R u71 Z1165 71)⟩,⟨Z1504,(R u121 Z3038 121),Z1504,Z1504⟩⟩,⟨⟨Z410,(R u101 Z1933 101),Z3755,Z410⟩,⟨(R u76 Z801 76),Z2361,Z4035,(R u76 Z801 76)⟩,⟨Z1215,Z2796,Z1215,Z1215⟩,⟨(R u90 Z1545 90),Z3158,(R u90 Z1545 90),(R u90 Z1545 90)⟩⟩,⟨⟨(R Z515 u12 12),Z2023,Z3833,(R Z515 u12 12)⟩,⟨Z948,Z2420,(R Z4067 u100 100),Z948⟩,⟨(R u57 Z1253 57),Z2843,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z1588,Z3256,Z1588,Z1588⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u37 (R u1 Z1677 1) 37),Z3321,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z646 u69 69),Z2170,Z3910,(R Z646 u69 69)⟩,⟨(R Z1072 u69 69),(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),(R Z4107 u100 100),(R Z1072 u69 69)⟩,⟨Z1393,(R u57 Z2926 57),Z1393,Z1393⟩⟩,⟨⟨(R u71 Z330 71),(R u44 Z1829 44),Z3534,(R u71 Z330 71)⟩,⟨(R u71 Z749 71),(R u101 Z2304 101),Z3975,(R u71 Z749 71)⟩,⟨(R u71 Z1172 71),Z2760,Z4139,(R u71 Z1172 71)⟩,⟨Z1515,Z3105,Z1515,Z1515⟩⟩,⟨⟨(R u65 Z428 65),(R u101 Z1939 101),Z3776,(R u65 Z428 65)⟩,⟨(R u1 Z823 1),Z2369,Z4040,(R u1 Z823 1)⟩,⟨Z1221,Z2804,Z1221,Z1221⟩,⟨Z1566,(R (R Z3184 u58 58) u64 64),Z1566,Z1566⟩⟩,⟨⟨(R u76 Z525 76),Z2051,Z3868,(R u76 Z525 76)⟩,⟨Z961,(R u44 Z2440 44),Z4074,Z961⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z2880 u52 52) u64 64),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z1595,Z3260,Z1595,Z1595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1605,Z3294,(R u65 Z31 65)⟩,⟨(R u76 Z573 76),Z2086,Z3877,(R u76 Z573 76)⟩,⟨Z1002,(R Z2482 u108 108),Z4085,Z1002⟩,⟨(R (R (R u90 Z1337 90) u92 92) u122 122),Z2888,(R (R (R u90 Z1337 90) u92 92) u122 122),(R (R (R u90 Z1337 90) u92 92) u122 122)⟩⟩,⟨⟨Z264,Z1712,Z3353,Z264⟩,⟨Z678,(R Z2220 u108 108),Z3921,Z678⟩,⟨(R Z1123 u82 82),(R (R Z2641 u113 113) u116 116),(R Z4113 u100 100),(R Z1123 u82 82)⟩,⟨Z1469,(R u121 Z2938 121),Z1469,Z1469⟩⟩,⟨⟨(R u71 Z362 71),(R u101 Z1898 101),Z3663,(R u71 Z362 71)⟩,⟨(R u76 Z790 76),Z2325,Z3990,(R u76 Z790 76)⟩,⟨Z1194,Z2780,Z4145,Z1194⟩,⟨(R u90 Z1533 90),(R u57 Z3118 57),(R u90 Z1533 90),(R u90 Z1533 90)⟩⟩,⟨⟨(R u76 Z470 76),(R u37 (R u7 Z1973 7) 37),Z3821,(R u76 Z470 76)⟩,⟨Z877,Z2382,Z4048,Z877⟩,⟨Z1227,Z2829,Z1227,Z1227⟩,⟨Z1580,(R Z3210 u122 122),Z1580,Z1580⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1636,Z3304,(R u1 Z45 1)⟩,⟨(R (R (R u76 Z595 76) u92 92) u108 108),(R u121 Z2106 121),Z3881,(R (R (R u76 Z595 76) u92 92) u108 108)⟩,⟨(R (R Z1021 u92 92) u116 116),(R Z2487 u108 108),Z4093,(R (R Z1021 u92 92) u116 116)⟩,⟨(R Z1367 u59 59),(R Z2906 u116 116),(R Z1367 u59 59),(R Z1367 u59 59)⟩⟩,⟨⟨(R u7 Z305 7),Z1734,Z3405,(R u7 Z305 7)⟩,⟨(R u71 Z733 71),(R u60 (R u44 Z2226 44) 60),Z3929,(R u71 Z733 71)⟩,⟨(R u7 Z1145 7),(R Z2646 u113 113),Z4131,(R u7 Z1145 7)⟩,⟨Z1496,(R (R u121 (R Z2945 u113 113) 121) u122 122),Z1496,Z1496⟩⟩,⟨⟨(R u71 Z369 71),(R u37 Z1906 37),Z3706,(R u71 Z369 71)⟩,⟨(R u76 Z797 76),Z2349,Z4008,(R u76 Z797 76)⟩,⟨Z1209,Z2793,Z4160,Z1209⟩,⟨Z1541,(R u121 Z3142 121),Z1541,Z1541⟩⟩,⟨⟨(R u76 Z479 76),(R u101 (R u71 Z1999 71) 101),Z3827,(R u76 Z479 76)⟩,⟨Z943,Z2414,Z4057,Z943⟩,⟨Z1232,Z2837,Z1232,Z1232⟩,⟨Z1584,(R (R Z3234 u59 59) u64 64),Z1584,Z1584⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1657 u92 92),(R Z3311 u124 124),(R u71 (R u65 Z115 65) 71)⟩,⟨Z602,(R (R Z2166 u108 108) u122 122),Z3905,Z602⟩,⟨Z1028,(R (R Z2562 u52 52) u58 58),(R Z4104 u100 100),Z1028⟩,⟨(R Z1390 u92 92),(R Z2911 u116 116),(R Z1390 u92 92),(R Z1390 u92 92)⟩⟩,⟨⟨(R u71 Z321 71),(R Z1813 u100 100),Z3501,(R u71 Z321 71)⟩,⟨(R u71 Z745 71),(R u60 (R u44 Z2237 44) 60),Z3967,(R u71 Z745 71)⟩,⟨(R u71 Z1167 71),(R u101 Z2742 101),Z4135,(R u71 Z1167 71)⟩,⟨Z1508,(R u121 Z3039 121),Z1508,Z1508⟩⟩,⟨⟨(R u65 Z415 65),(R u101 Z1934 101),Z3756,(R u65 Z415 65)⟩,⟨(R u76 Z802 76),Z2366,Z4036,(R u76 Z802 76)⟩,⟨Z1217,Z2797,Z1217,Z1217⟩,⟨Z1550,(R (R Z3180 u58 58) u64 64),Z1550,Z1550⟩⟩,⟨⟨(R u76 Z520 76),Z2027,Z3837,(R u76 Z520 76)⟩,⟨Z950,Z2432,Z4069,Z950⟩,⟨(R u121 (R u90 Z1265 90) 121),Z2855,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z1589,Z3257,Z1589,Z1589⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R u37 (R u1 Z1678 1) 37),Z3327,(R Z163 u12 12)⟩,⟨(R Z647 u69 69),Z2214,Z3914,(R Z647 u69 69)⟩,⟨(R Z1075 u69 69),(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),(R Z4108 u100 100),(R Z1075 u69 69)⟩,⟨(R u60 (R u28 Z1401 28) 60),(R u57 Z2927 57),(R u60 (R u28 Z1401 28) 60),(R u60 (R u28 Z1401 28) 60)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u37 (R Z1888 u5 5) 37),Z3572,(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z751 71),(R u101 Z2307 101),Z3982,(R u71 Z751 71)⟩,⟨(R u71 Z1174 71),Z2764,Z4140,(R u71 Z1174 71)⟩,⟨Z1520,(R u57 Z3106 57),Z1520,Z1520⟩⟩,⟨⟨Z436,(R u101 Z1940 101),Z3778,Z436⟩,⟨(R u65 Z849 65),Z2372,Z4041,(R u65 Z849 65)⟩,⟨Z1222,Z2806,Z1222,Z1222⟩,⟨Z1568,Z3204,Z1568,Z1568⟩⟩,⟨⟨(R u76 Z529 76),Z2052,Z3873,(R u76 Z529 76)⟩,⟨Z966,Z2463,Z4075,Z966⟩,⟨(R u121 Z1274 121),(R (R Z2881 u52 52) u64 64),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1597,Z3261,Z1597,Z1597⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2331633 ok2331633)
