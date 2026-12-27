import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2368220 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 55531042054213) (lf 3424585) (lf 9518817198302440767492)) (node (lf 954846693886673028) (lf 9003002018649834406036) (lf 17046929436) (lf 954846693886673028)) (node (lf 12282290339) (lf 15772475619) (lf 15034138720) (lf 12282290339)) (node (lf 104465887019158) (lf 9445818464106941382832) (lf 104465887019158) (lf 104465887019158))) (node (node (lf 11074183301) (lf 1477224663142137864) (lf 3449251) (lf 11074183301)) (node (lf 972861642219094152) (lf 123709622395033) (lf 14227767348) (lf 972861642219094152)) (node (lf 127555161325704) (lf 1071984270166999238) (lf 127555161325704) (lf 127555161325704)) (node (lf 35738222026805) (lf 16980599003) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 13490069641) (lf 1053962173398220994) (lf 12886007872) (lf 13490069641)) (node (lf 121508719730843) (lf 139103322218701) (lf 15302312036) (lf 121508719730843)) (node (lf 11745452199) (lf 68727060930661) (lf 11745452199) (lf 11745452199)) (node (lf 1135011022429847708) (lf 1153061709118554334) (lf 1135011022429847708) (lf 1135011022429847708))) (node (node (lf 936845489248239752) (lf 132506252353737) (lf 13892780056) (lf 936845489248239752)) (node (lf 11476967587) (lf 9371954918371161129118) (lf 14362869824) (lf 11476967587)) (node (lf 12953460881) (lf 132507192090855) (lf 12953460881) (lf 12953460881)) (node (lf 140200551833775) (lf 3162371) (lf 140200551833775) (lf 140200551833775)))) (node (node (node (lf 1597573) (lf 125908377182341) (lf 3408225) (lf 1597573)) (node (lf 100615985504407) (lf 122610110881943) (lf 13087637548) (lf 100615985504407)) (node (lf 15503646887) (lf 1603340847750348836) (lf 16913186940) (lf 15503646887)) (node (lf 532533) (lf 2007219) (lf 532533) (lf 532533))) (node (node (lf 1122439) (lf 8560262138234951729288) (lf 3416479) (lf 1122439)) (node (lf 32437539397651) (lf 14832853147) (lf 1884212) (lf 32437539397651)) (node (lf 129205167038635) (lf 1071983720075411622) (lf 129205167038635) (lf 129205167038635)) (node (lf 68723570860077) (lf 16846250171) (lf 68723570860077) (lf 68723570860077))) (node (node (lf 95117487743109) (lf 14832738501) (lf 15301927012) (lf 95117487743109)) (node (lf 846763051944411276) (lf 139103053717661) (lf 2080950) (lf 846763051944411276)) (node (lf 1450033) (lf 132507057873125) (lf 1450033) (lf 1450033)) (node (lf 106115691405471) (lf 1148555359906676926) (lf 106115691405471) (lf 106115691405471))) (node (node (lf 12013756563) (lf 8855446076609906966728) (lf 125354526933016) (lf 12013756563)) (node (lf 1351717) (lf 123710025212121) (lf 131954281152576) (lf 1351717)) (node (lf 12550856883) (lf 140203773485287) (lf 12550856883) (lf 12550856883)) (node (lf 11806208975238779502624) (lf 3326217) (lf 11806208975238779502624) (lf 11806208975238779502624)))) (node (node (node (lf 1597603) (lf 1630279) (lf 3391845) (lf 1597603)) (node (lf 118209782145171) (lf 999917878962176150) (lf 138550008840236) (lf 118209782145171)) (node (lf 15637815463) (lf 9003056068993060733092) (lf 131956697071716) (lf 15637815463)) (node (lf 1414164371881811994) (lf 1859795) (lf 1414164371881811994) (lf 1414164371881811994))) (node (node (lf 1122313) (lf 1679555) (lf 3539325) (lf 1122313)) (node (lf 120409073885339) (lf 53332555767837) (lf 12483739706) (lf 120409073885339)) (node (lf 97318390292621) (lf 16175145191) (lf 97318390292621) (lf 97318390292621)) (node (lf 68723570810909) (lf 208915598770236) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 1302673) (lf 1712335) (lf 85772107743256) (lf 1302673)) (node (lf 12819095707) (lf 9298167940976408625308) (lf 14362820666) (lf 12819095707)) (node (lf 12953460911) (lf 139104396091621) (lf 12953460911) (lf 12953460911)) (node (lf 140200686117047) (lf 141304358904033) (lf 140200686117047) (lf 140200686117047))) (node (node (lf 46731190542357) (lf 14698586323) (lf 17046896664) (lf 46731190542357)) (node (lf 11611185315) (lf 141302345474257) (lf 1753283) (lf 11611185315)) (node (lf 12550824083) (lf 1974385) (lf 12550824083) (lf 12550824083)) (node (lf 140750441906352) (lf 3522869) (lf 140750441906352) (lf 140750441906352)))) (node (node (node (lf 11074084997) (lf 8486430125394151096454) (lf 3539301) (lf 11074084997)) (node (lf 84122774184073) (lf 119311441764505) (lf 12885426228) (lf 84122774184073)) (node (lf 127555161342116) (lf 128108608643239) (lf 127555161342116) (lf 127555161342116)) (node (lf 9224227824150620029082) (lf 16980549861) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 10268778629) (lf 1925327) (lf 425991) (lf 10268778629)) (node (lf 18143888236565) (lf 123709890977949) (lf 1695926) (lf 18143888236565)) (node (lf 8707709976289488486540) (lf 16175145161) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 103916399599773) (lf 139104664395965) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 1187857) (lf 1712209) (lf 102264782405656) (lf 1187857)) (node (lf 999903581552459926) (lf 140202833862815) (lf 13087801408) (lf 999903581552459926)) (node (lf 11879686289) (lf 9298240007368016167116) (lf 11879686289) (lf 11879686289)) (node (lf 105015911309471) (lf 141304224686273) (lf 105015911309471) (lf 105015911309471))) (node (node (lf 86321931657349) (lf 186923151433796) (lf 105563585773596) (lf 86321931657349)) (node (lf 15369347237) (lf 1153045214564909264) (lf 15302516836) (lf 15369347237)) (node (lf 105015642841239) (lf 141303419347153) (lf 105015642841239) (lf 105015642841239)) (node (lf 1630403) (lf 3547567) (lf 1630403) (lf 1630403))))) (node (node (node (node (lf 1106053) (lf 97926090784102505085681668) (lf 3424597) (lf 1106053)) (node (lf 954848892909928580) (lf 9002984002601856041108) (lf 11543150636) (lf 954848892909928580)) (node (lf 15503515811) (lf 15504007331) (lf 15302574180) (lf 15503515811)) (node (lf 100617260679318) (lf 9445818463007429755056) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 13221798021) (lf 119311039013063) (lf 3187075) (lf 13221798021)) (node (lf 118757524684936) (lf 1008925627905638600) (lf 1753140) (lf 118757524684936)) (node (lf 1400875) (lf 1071984270166999206) (lf 1400875) (lf 1400875)) (node (lf 35738222026781) (lf 17114816747) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 13490135177) (lf 14027432133) (lf 1597575) (lf 13490135177)) (node (lf 121506572181645) (lf 123709890863261) (lf 1884342) (lf 121506572181645)) (node (lf 12819226795) (lf 62129722662957) (lf 12819226795) (lf 12819226795)) (node (lf 1564735) (lf 1153061709118554302) (lf 1564735) (lf 1564735))) (node (node (lf 10134659219) (lf 123709085524113) (lf 116558433779736) (lf 10134659219)) (node (lf 12013838499) (lf 1843297) (lf 123158187999296) (lf 12013838499)) (node (lf 16174817457) (lf 140203907735787) (lf 16174817457) (lf 16174817457)) (node (lf 140200551833759) (lf 3449251) (lf 140200551833759) (lf 140200551833759)))) (node (node (node (lf 1204359) (lf 7822338331541218279556) (lf 3490145) (lf 1204359)) (node (lf 118208171548823) (lf 119311441649815) (lf 13892943916) (lf 118208171548823)) (node (lf 127005875298467) (lf 9003074085041039229124) (lf 2080982) (lf 127005875298467)) (node (lf 434201) (lf 2056419) (lf 434201) (lf 434201))) (node (node (lf 1237127) (lf 8560262142083443769480) (lf 3441021) (lf 1237127)) (node (lf 87421711769747) (lf 9224371956933029675162) (lf 16107044916) (lf 87421711769747)) (node (lf 837765199746654370) (lf 132506789404901) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 68723570860061) (lf 16846119099) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 95118293082253) (lf 15906480325) (lf 1884295) (lf 95118293082253)) (node (lf 990895282651873428) (lf 9298167940976811344076) (lf 105565599039546) (lf 990895282651873428)) (node (lf 62126769446957) (lf 139104396091627) (lf 62126769446957) (lf 62126769446957)) (node (lf 140200686117051) (lf 141304359002353) (lf 140200686117051) (lf 140200686117051))) (node (node (lf 7748434236364146507923) (lf 8265082710607389065360) (lf 15436283928) (lf 7748434236364146507923)) (node (lf 55528357404707) (lf 123710025212113) (lf 138551351017536) (lf 55528357404707)) (node (lf 12282388643) (lf 140203773452463) (lf 12282388643) (lf 12282388643)) (node (lf 106115624304816) (lf 3522845) (lf 106115624304816) (lf 106115624304816)))) (node (node (node (lf 873787397950718084) (lf 1468216364241534982) (lf 3424613) (lf 873787397950718084)) (node (lf 118209782210711) (lf 972895731106496662) (lf 17047060524) (lf 118209782210711)) (node (lf 15637733513) (lf 9003074083391570215076) (lf 16913318012) (lf 15637733513)) (node (lf 105015911211163) (lf 1859763) (lf 105015911211163) (lf 105015911211163))) (node (node (lf 9739988966106397196292) (lf 1794253) (lf 3383707) (lf 9739988966106397196292)) (node (lf 837756402579759250) (lf 68725987057693) (lf 12886392896) (lf 837756402579759250)) (node (lf 103915460010125) (lf 15638257865) (lf 103915460010125) (lf 103915460010125)) (node (lf 68723570745373) (lf 208915598639164) (lf 68723570745373) (lf 68723570745373))) (node (node (lf 1433745) (lf 1695943) (lf 94568200896536) (lf 1433745)) (node (lf 12819095703) (lf 1826911) (lf 15436562490) (lf 12819095703)) (node (lf 16174686383) (lf 132507057823917) (lf 16174686383) (lf 16174686383)) (node (lf 140200686117039) (lf 141304358904001) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 46732801187861) (lf 14698602707) (lf 10469408796) (lf 46732801187861)) (node (lf 15369281699) (lf 141302345441489) (lf 1884355) (lf 15369281699)) (node (lf 837769598262853778) (lf 1657386792662171728) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 565315) (lf 3359035) (lf 565315) (lf 565315)))) (node (node (node (lf 13221568645) (lf 8486466157489704943750) (lf 3408241) (lf 13221568645)) (node (lf 119307280507029) (lf 123709622509769) (lf 1597492) (lf 119307280507029)) (node (lf 1044931881714614408) (lf 131407277777063) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 9224227824150619963546) (lf 16980549845) (lf 9224227824150619963546) (lf 9224227824150619963546))) (node (node (lf 13490004101) (lf 1794243) (lf 1105972) (lf 13490004101)) (node (lf 51129237069845) (lf 139103053766869) (lf 14228570196) (lf 51129237069845)) (node (lf 8707709976289488437388) (lf 16846282987) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 106115557073053) (lf 9445872513900345131228) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 11879456905) (lf 62128917192781) (lf 105563317338136) (lf 11879456905)) (node (lf 53328528777241) (lf 140202699612375) (lf 109964048269376) (lf 53328528777241)) (node (lf 16174686381) (lf 9298240007368015970476) (lf 16174686381) (lf 16174686381)) (node (lf 140200551866551) (lf 141303419248833) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 117108525703317) (lf 186923151433748) (lf 13087506460) (lf 117108525703317)) (node (lf 15369281669) (lf 1153045214430691536) (lf 1884367) (lf 15369281669)) (node (lf 105015642742935) (lf 9445818464107210014928) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728707) (lf 3178821) (lf 1728707) (lf 1728707))))) (node (node (node (node (lf 1204357) (lf 125907571875973) (lf 3473749) (lf 1204357)) (node (lf 100615582834835) (lf 9003002017000365523092) (lf 12215222316) (lf 100615582834835)) (node (lf 12282355879) (lf 195720318328900) (lf 1884374) (lf 12282355879)) (node (lf 104465886920854) (lf 2056437) (lf 104465886920854) (lf 104465886920854))) (node (node (lf 73735) (lf 8560262142083443769540) (lf 3375485) (lf 73735)) (node (lf 118757524668552) (lf 977398781112287384) (lf 15033172020) (lf 118757524668552)) (node (lf 102816082665643) (lf 1044962122311188646) (lf 102816082665643) (lf 102816082665643)) (node (lf 33539064504365) (lf 17114816731) (lf 33539064504365) (lf 33539064504365))) (node (node (lf 7379382255801213173892) (lf 14832771277) (lf 1695879) (lf 7379382255801213173892)) (node (lf 121508719730837) (lf 139103053717709) (lf 16107618416) (lf 121508719730837)) (node (lf 12819226791) (lf 68727060930605) (lf 12819226791) (lf 12819226791)) (node (lf 106115691405495) (lf 1153061709118423230) (lf 106115691405495) (lf 106115691405495))) (node (node (lf 10403094675) (lf 132505178546321) (lf 14362542104) (lf 10403094675)) (node (lf 11476983971) (lf 1585320401457348688) (lf 125357211287616) (lf 11476983971)) (node (lf 16174686353) (lf 140203907735783) (lf 16174686353) (lf 16174686353)) (node (lf 7084410014100092207262) (lf 3514795) (lf 7084410014100092207262) (lf 7084410014100092207262)))) (node (node (node (lf 1335431) (lf 8412634141899923931268) (lf 3514795) (lf 1335431)) (node (lf 118209782161559) (lf 122609976533143) (lf 15436447788) (lf 118209782161559)) (node (lf 8486322024707295297670) (lf 9003074085041039229092) (lf 15436873824) (lf 8486322024707295297670)) (node (lf 532505) (lf 2056403) (lf 532505) (lf 532505))) (node (node (lf 1368199) (lf 8560262142083443753096) (lf 3473789) (lf 1368199)) (node (lf 102815008792731) (lf 1810525) (lf 16912449588) (lf 102815008792731)) (node (lf 1053944579064422562) (lf 128108608659657) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 35738221977629) (lf 2072701) (lf 35738221977629) (lf 35738221977629))) (node (node (lf 95118293049477) (lf 15906611405) (lf 16107233392) (lf 95118293049477)) (node (lf 990895282651873420) (lf 9298167940976811344028) (lf 13087752250) (lf 990895282651873420)) (node (lf 11879702701) (lf 132507057873069) (lf 11879702701) (lf 11879702701)) (node (lf 106115691372719) (lf 141304359002337) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 1220629) (lf 8855378520966094717072) (lf 131951596797976) (lf 1220629)) (node (lf 55528894341157) (lf 123709890961617) (lf 17047224384) (lf 55528894341157)) (node (lf 12282388627) (lf 8855513644349823500462) (lf 12282388627) (lf 12282388627)) (node (lf 140750441922748) (lf 3424565) (lf 140750441922748) (lf 140750441922748)))) (node (node (node (lf 1089541) (lf 127008023060679) (lf 3457381) (lf 1089541)) (node (lf 7895918115861830975622) (lf 999917878962077846) (lf 1490996) (lf 7895918115861830975622)) (node (lf 15637717129) (lf 9003074085041038983332) (lf 2080998) (lf 15637717129)) (node (lf 7010609527555859234970) (lf 1728691) (lf 7010609527555859234970) (lf 7010609527555859234970))) (node (node (lf 84122371432581) (lf 1925325) (lf 10201653272) (lf 84122371432581)) (node (lf 981886983952621714) (lf 68725718556701) (lf 1597622) (lf 981886983952621714)) (node (lf 6936768500368374268044) (lf 16175145189) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 106115557187757) (lf 1711436585126035516) (lf 106115557187757) (lf 106115557187757))) (node (node (lf 1433735) (lf 1827023) (lf 10200973336) (lf 1433735)) (node (lf 14966579351) (lf 140202833862875) (lf 131953878499386) (lf 14966579351)) (node (lf 132504104607919) (lf 139104396091597) (lf 132504104607919) (lf 132504104607919)) (node (lf 140200686117023) (lf 141304358772929) (lf 140200686117023) (lf 140200686117023))) (node (node (lf 86321931657363) (lf 14430134419) (lf 12215091228) (lf 86321931657363)) (node (lf 125905692565667) (lf 1153045214564942040) (lf 2080963) (lf 125905692565667)) (node (lf 3557072917) (lf 1657386792662171696) (lf 3557072917) (lf 3557072917)) (node (lf 581699) (lf 3350935) (lf 581699) (lf 581699)))) (node (node (node (lf 10000375941) (lf 1477224663142154308) (lf 3457393) (lf 10000375941)) (node (lf 84122707067016) (lf 123709622509721) (lf 13422362676) (lf 84122707067016)) (node (lf 127554490237064) (lf 128108608413863) (lf 127554490237064) (lf 127554490237064)) (node (lf 9224218816401005428890) (lf 16443547861) (lf 9224218816401005428890) (lf 9224218816401005428890))) (node (node (lf 10268844169) (lf 1925315) (lf 1491079) (lf 10268844169)) (node (lf 85837127663781805736280084) (lf 121510733455517) (lf 1753270) (lf 85837127663781805736280084)) (node (lf 12819243183) (lf 9224444023324234498218) (lf 12819243183) (lf 12819243183)) (node (lf 139101174472877) (lf 9445872513900345000124) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 14026940553) (lf 62128917192777) (lf 13087473688) (lf 14026940553)) (node (lf 53330676293661) (lf 140202699579551) (lf 13893107776) (lf 53330676293661)) (node (lf 106114751766673) (lf 9298226494919463764140) (lf 106114751766673) (lf 106114751766673)) (node (lf 140200551866543) (lf 1157564759124345056) (lf 140200551866543) (lf 140200551866543))) (node (node (lf 117108257235077) (lf 1531274456545656852) (lf 13892812828) (lf 117108257235077)) (node (lf 125905692565637) (lf 15504023779) (lf 2080975) (lf 125905692565637)) (node (lf 855784546461073558) (lf 9445818464107210014896) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1859779) (lf 3342663) (lf 1859779) (lf 1859779))))) (node (node (node (node (lf 1335429) (lf 125908377247941) (lf 3490133) (lf 1335429)) (node (lf 118207768879251) (lf 122610110881991) (lf 105564659515436) (lf 118207768879251)) (node (lf 15503581351) (lf 195720318328868) (lf 16107880560) (lf 15503581351)) (node (lf 855784546461073558) (lf 2007267) (lf 855784546461073558) (lf 855784546461073558))) (node (node (lf 581639) (lf 8560226109437932765320) (lf 3391869) (lf 581639)) (node (lf 1269787) (lf 14967087323) (lf 15301640244) (lf 1269787)) (node (lf 102815948431523) (lf 1071984270166769830) (lf 102815948431523) (lf 102815948431523)) (node (lf 68723570860085) (lf 17114816699) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 86321394720901) (lf 15906513101) (lf 1753223) (lf 86321394720901)) (node (lf 121508719730829) (lf 121510330736797) (lf 16912924796) (lf 121508719730829)) (node (lf 16040452263) (lf 68726792429613) (lf 16040452263) (lf 16040452263)) (node (lf 106115691405487) (lf 1153061708313116862) (lf 106115691405487) (lf 106115691405487))) (node (node (lf 10403111059) (lf 132506252353681) (lf 123155503644696) (lf 10403111059)) (node (lf 8338730055520019054755) (lf 1585320401323032608) (lf 15436611648) (lf 8338730055520019054755)) (node (lf 132504104607889) (lf 140203907735727) (lf 132504104607889) (lf 132504104607889)) (node (lf 1581121) (lf 3547567) (lf 1581121) (lf 1581121)))) (node (node (node (lf 1597587) (lf 8412670172895966150788) (lf 3375461) (lf 1597587)) (node (lf 100615985488019) (lf 999917878962176198) (lf 131952938975276) (lf 100615985488019)) (node (lf 11879637129) (lf 8707908163813707907236) (lf 131956428636256) (lf 11879637129)) (node (lf 1414164371881812010) (lf 2056371) (lf 1414164371881812010) (lf 1414164371881812010))) (node (node (lf 1630343) (lf 1695949) (lf 3506557) (lf 1630343)) (node (lf 102814874558611) (lf 68725987057749) (lf 2080820) (lf 102814874558611)) (node (lf 1417261) (lf 15638257893) (lf 1417261) (lf 1417261)) (node (lf 68723570810925) (lf 208915598770268) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 1187975) (lf 647239) (lf 2080903) (lf 1187975)) (node (lf 990895282651824268) (lf 9298154428528259072156) (lf 13893058618) (lf 990895282651824268)) (node (lf 106114751783085) (lf 139104127639781) (lf 106114751783085) (lf 106114751783085)) (node (lf 106115691372703) (lf 141304359002305) (lf 106115691372703) (lf 106115691372703))) (node (node (lf 15944596496403) (lf 14430150867) (lf 138548666662936) (lf 15944596496403)) (node (lf 55528357404677) (lf 141302345474265) (lf 1695939) (lf 55528357404677)) (node (lf 12550824099) (lf 9372026984762365821102) (lf 12550824099) (lf 12550824099)) (node (lf 140750441922736) (lf 3506485) (lf 140750441922736) (lf 140750441922736)))) (node (node (node (lf 10000343173) (lf 7896134315035445444742) (lf 3506533) (lf 10000343173)) (node (lf 7896026205551422750854) (lf 999917328870719638) (lf 12482723892) (lf 7896026205551422750854)) (node (lf 96768164659336) (lf 128108608643271) (lf 17047617648) (lf 96768164659336)) (node (lf 9224227824150620029098) (lf 1126034062429536434) (lf 9224227824150620029098) (lf 9224227824150620029098))) (node (node (lf 9731907717) (lf 1794255) (lf 11543830572) (lf 9731907717)) (node (lf 1286173) (lf 139103322218715) (lf 13423263816) (lf 1286173)) (node (lf 8707655931444491223180) (lf 15638241481) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 106115557187741) (lf 1711436585126035516) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 927837191354318982) (lf 1958095) (lf 12215058456) (lf 927837191354318982)) (node (lf 14966841503) (lf 140202833862871) (lf 17047175226) (lf 14966841503)) (node (lf 12953460909) (lf 139104127590605) (lf 12953460909) (lf 12953460909)) (node (lf 105015911309487) (lf 141304224686305) (lf 105015911309487) (lf 105015911309487))) (node (node (lf 117108257235091) (lf 1744981) (lf 102265050841116) (lf 117108257235091)) (node (lf 11611185285) (lf 1153045214564942032) (lf 1753295) (lf 11611185285)) (node (lf 1387141674136010772) (lf 1657386792527724592) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 1614019) (lf 3506497) (lf 1614019) (lf 1614019)))) (node (node (node (lf 11074117765) (lf 1477224663142154248) (lf 3482023) (lf 11074117765)) (node (lf 118757524684948) (lf 119311441666201) (lf 1695796) (lf 118757524684948)) (node (lf 127555161342088) (lf 131407143297191) (lf 127555161342088) (lf 127555161342088)) (node (lf 1548349) (lf 17114833147) (lf 1548349) (lf 1548349))) (node (node (lf 110511187435657) (lf 1925339) (lf 12483354682) (lf 110511187435657)) (node (lf 121506572230797) (lf 139103322218709) (lf 15033876576) (lf 121506572230797)) (node (lf 16040468655) (lf 1941613) (lf 16040468655) (lf 16040468655)) (node (lf 139101174472861) (lf 140203773386943) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 14027202705) (lf 132505178579089) (lf 109961363914776) (lf 14027202705)) (node (lf 11208532131) (lf 8265145767599913156766) (lf 116561118134336) (lf 11208532131)) (node (lf 132504104607917) (lf 1957999) (lf 132504104607917) (lf 132504104607917)) (node (lf 140200551866527) (lf 1157563658807279808) (lf 140200551866527) (lf 140200551866527))) (node (node (lf 117108525670533) (lf 1531274456545656852) (lf 15436316700) (lf 117108525670533)) (node (lf 1026915284114751620) (lf 15369789603) (lf 15436775508) (lf 1026915284114751620)) (node (lf 104465887019174) (lf 9445818464107209818288) (lf 104465887019174) (lf 104465887019174)) (node (lf 1613893) (lf 3408201) (lf 1613893) (lf 1613893))))))
set_option maxRecDepth 524288 in
private def p2368220 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x9dc0c581af025e0ab41ad803508b613a41a283b708561084209809109ca03b41834091835e0d141db842b0842100c27084b3011a09e427381ff05fa0cbc084830b0712060a01ac3ad04ee04bc1ad810b055a062c0d7803508da0d141db842b0842100c209805508ae0744183846901220cbc2354091886a09e40ff811301e603ec00980e3030202442324035875a09dc097835b02160ab416681af006a03a406f820503a2044408981ff04920b2c11f8237074a0a9c1e4813f068a0edc2158421080605d413f413f889a03f41b6813f028e046216fc169036e0662168c055076504460d780550b1a0edc1a284d502d206dc0bf811103d5081606f85a701be03a408981ff035e05d4262827f068a0766203840d076d044e18a8387061d037e0d780df076e01562158421080605d413d403585a209dc01a805481bf0d1c1a2851080ab015415681af076610c421583f908420fc4209817700da168a02ac2ad035e13142608345076a0edc2088177085610a403684210836104c2d04035855a06bc16883ad04ee0b340858055087a13141a283b7084e10ac21484210836104c26182fd006a03cc07d801300ea168202ac2d1075a09dc166812f06b6042c0e88055006a0e1c1c982ff030205fc015808d010a004c03c80df062a044c03c80a5066e0a8a06fc01b040901561d6827702160b3402a818102fe00ac04280df0a01042e118823b0595015602a802b01f614c202ac185005a14c403c8019013900d61d68277025e0d6c01a822f046608d41248313061e0e241c285a90b4e07440c0808d01120b7a01ac2ad035e0eb413b812f06b60b2c11f823b046e0e9415385a903fe07640368035061a169c0e883c90b4a042c1b68055027e051c298801b022d042e196831b0416061400d808d0b5900d60ff8277071216ac0e8818102fe0f24015808d010a02240a3805706da042c0098035040b08142d6c2a3014916ae2628345076e10ac210840304f116a6189830f071216942d3c32f098516960e8817f0792051c18d836c86b709341ad823f0595168e0e883ad059a030406c802b011a13c427b85070a0a0d1407e83070a0503662a38185013a00b4084803d09f6015a060c1d10112061406c809d021e03040f545a1875a0b3425a84b9087a131426184bd068a0c1c260832f05fa16742cf805703aa022c06c809d0182010c0f584b7029209741bb459f820e0dac191459d82c200f404e81210ac2021c280c0fb00250b460c584e30a02119a06cc0d9013e027416e804305450b3616882330599166e0e885730b32041402b8089030207bc0f68169021e0704062809c8b3305fc0c2838f011a02241e282a705bd140625f81d10a0214342cbc08d0b2b04240c240fd865e042417e817f030a0c94298808d042e00ee01d80fc8b2703c4093813481cf049c073417b83c6078402b8165007a02740bd811e8847069c0bb43e18096033a000c42307c200022c8c0a3014a018c04b458f86ca0c8209dc13b04f50aae15d82aa8b1b069c1d9458b80f201d40094229808608a22c4c2af04f5161e1f2827a8b0b0ec429a83768aa305740a78056882b154420a458386560c322c0c25d05cd15fe04881828afb0234149430984020c222bdc2b1040209fa2b7c39f095e142c1cf84fd089e13d41d0838f071a062c0c484c908e213b404685470306060408481cf00ae00f4051829d053e0b8410c829687db055c0f843e3831213b2080c10102fd0ed61f683e308560ed2188c2fd065e15ba125c57101f6047418683110496006c1054579811a060c04f80a3002e14c22bbc08d0305104620883068aeb05a40e281988ae705840f740fd81f6047207ac0fd01ea004a2b8c39d01f60824188434f81160a42095c399073e0bf41b4834f06460f0c19e830d0206041c0e580f9025509ce139828e8adf03cc186456d82a6015a2b5c07d0505059e0b3815500ad159e04682150525148e10d8333042d0fbe0d381770a460ec20ecc2af03b205da1f2c42b04fb108420141d987de0f94203827c8393055c0e44125824a015c05681d90331049609285668ad305440f58145023d159e0eb819683bf076402b41dd83ba077c02b456585ae0f12298c16b0a6107260788116838f071c0e442c9859206fc1de456383a6075402b4561823e037c090455f838a06022aec10500ad056e0ad80f90241156e0b8816f0025156612582490775155e084811c8aab0e7c1dd45538202004a2a8c41f0859153e080816b030515360e883c28a9708bc277825104a6083c113454983e207ac0e883dc8393072402b4405882a107c2024547820a07340c2442f802604040b5817c881b103421743eb82a2041408f43e787ce0faa2a2c15100ad150e21484108a83048408f80df01fd0d4e1a9815f04c20f6c1c1453f842a0c92247c48f02ae056c274448f890e058c247453d8842104a266c4cd087e004a29dc2a101450fde1fb840b881a102a29cc4270852102229bc26f052514d6294841a8a670bf4197832281c7038c298c16d002514be16182b9048114b61f383f0827704ec1f7452b81ca0432292c1d502c6015c01e85248a47148c215413b87ca101a070c13b0272038409645298852109a293c23f059d149608f812101be0432291c3e307d9148613381650701147e1d183a504811476198851b8212047a28cc23d0025) (ReplayFast.packedGroup 6 0x19e21883f907e2019c240410b8316116a06fc36706fd034e2c383b28193062c22d83ad009e09dc16680bf0039030e0ed84ec809f007402780d302ae06ec0f581bb055a070c0c581f105e20bbc08581a70b1a109421983f30322063c05381230192012c06180df014a027c014808d09ee038a064c0c9027204d4036833f01d20fba085c1c5099e10fc22c822301c5037e230843501c5034e027801d0316116c05fc0df053a1382031c16903720ea40948196809f013c0ab806306e2013c0dd801d075a1522041c1d10309018e0278157009e00740318029089a14742254063837607ac1d682770316018c0dd80d303a20734071804b03e20f740418471075a09dc069811101c5020e1228379059608fc0704063837607140f5404f875a09dc069810b003a0ab42208063009e132c2c68427085210240c5845b09ce0424041814d02b2015c04481830a6202de03c80390139020e08483ad06e20f7c271844109da034c2cc810b01a6054c15681e1027e012c0888259048a0b94165851f04d20b4c11f83c106da0ccc28d404f88820eb413b80d3003a062c22d808302b2013a041c16901050246093801280c7018c2764083846a075c0ef404f8372042c02585930222091416582a9009d018e2748441075a09dc069810b003a00d40c5845b091e054c28e84e6803b00d400e8484809306c40d38476803b031c00e82ad0966012425881a70b1a10c41fc83f100c611d4033c07300aa05da031c06103760fb2030c3d50991012625c843d04ee06d4030815703d607c40e382f105de00f408880a50146012405b4061836a12e421e84b50a5e04a41d4806300c207ac0f881c705e20442030c1b5029e05740e3806080c706e405f401d806a12141d68277059a12cc0dd80d3003a132421e80c702ae07c40f583d30ac6012c088824504d100fe1e9836506f9007601a84b3007e031c24283ad04ee019c1508113096a055c02180a50a76018c0ad80910106001c07b801d0242045c19b8333021a050409b824d06b1056e02181570376030c03c81eb0026056c0a281c882630ab42c684d6816f018c041403f818e00d424284b302ae00fa030c057015a02dc0938131009f162c064403f806a12cc03383ad04ee00fc16681bb03d500fe0ab803f075a09dc16681bb087a0eb413b80d30ac60f740f8403f875a09dc16681bb0216013c029815d007e012c030824505960aa4064807500f2004c0adc0f10ac2072409a83330a55019e03380c6816f066c1c7819480cf010c13b80b700cd034e11782370595019e1d6810b059a058c19c811f02421584016815f0ad207ac242833902b603dc2a5801300ea0274069806700ae012c064415f8376121205bc485016e010c063c18b08ad02de1d6827707b6057c05b833906a6031c07b8120818f098419c8383049a09dc063829b041e0674113420f83ee083a0cec38103f200bc10d831f023d031e063820f045902de1178237033a02dc167419d82be11f40dd81f0817f013405f855b033908e604382908447012c088420581f20bf41874035831600d411184ed08e213240b18204846b06040bf80890ab9081622784f50a2a142c084851d011a00e41024225838a0702111c0350a2e00d40c582ad0a2a06bc1a283b708561084201827b09ea113c238850b099201b4046809d00720424102c5310305044e01580290a75038e0e781cd00ad031e0fb81f9044900d601a818b025e0eb406380e30226117422d843508c2074410283c5074e147c16181c103d9081616c81ef02f705842a2411382f607442b981ef02c6054410282eb05d2044a102c3c7078a095c1c7833b02fe04241b6417b89c2139c14e82d7011a04240bac291072a060a0a9c03d007214c409f818102fe02142a9413f83c2078c02b40fd84c60be2071c3d505de116c06fc44109b2138427381090af1031e01a80c707aa12ca063c0e3006a062c063845709660bac176812f075a037c09783ad096603f409f8051007a164209fc24504a209b42b1804303da0294062813e81bf0bb406f8161007a15cc0f880a5039603140e040df848a094406f826d02a2010c29d802b0116015a063c18b08ae038c01a812f0966031c0b0815102260ba421e84b9025e0eb42b181ed078e04fc16182b902a60db419d83c482a70f1c1b48147896a090209fc1c1074e0f12089c2f904aa0b6402b80fd805600a405140c7875a07bc0f881cb0382031c08884b901bd038e01a818b025e0eb41e884b302c603f422b81ef03e2072c0e082c3018e044406f8257047213bc1bf80e306b9044601e806081fb058c1e883ad04a2099c22b80df83de07c40e581d303aa070402b80c50221024611a8526806b062c13b83ad059a042c01a809101be116c259844109ba044c19a844109ba03f40f081e302f6015c03c8075007a158400940fd8882137407e84e6822705940a9805703c602240c28181021e14c403c809c81bf0eb413b810b059a037c071c3d302c607c406280c701c6044601580290139038e1e98163066a038c0f781d503a2074c02b85250b3a00f417e858f014a0184111821681c7095c128838081bf0f4c0714091806a0ab40c580df07a60244071c16308ae07440f74091875a0f4c156812f0122112427c859b098102460d7809081bf06bc272809181da0d1c1db842b0842104c1834035875a)) (q (ReplayFast.packedGroup 6 0x7f411a416783fa059a072c1fd01c9015e0fe805684330abc10d411d865e0bf4079803b0239085e0b4818283fb13f40fe84dd04aa095c10b84fb097208640e883c8843708041a0827907ca0eba10cc25304ae0e2c194421789f6042425c41fd8312127a073c10301cd07d61c0824706f907ce16382bd028d031e0638494808f011c067416f8696051a087c2d704ea08e2078c10f07f9039e0b7830301e2039a07ac03d013901260178048800307cc000403b807603d20acc29f0acd03ce19780f282570f3c095404582b201120e2c3d303f9064e17e858282770d440fa40fd8602064a065c02f019501ce03982b1027605da024c0fd009105c60848118806f058401b4151838a05a40bf404581ee00da014c33302120854014832502c20544022402982120ccc014853e80770cdc01d402987260424199802882330cbc0b840458726048a00cc3eb020a054402280190231013e017804e808b014c02283ea8247038c0918056823b016c022811c8427062c24a407180e215ea107c4050611083612e820284170a0c14081ff055a0c1420a83b680f30a0c140824900f10816015802d0305080e06d82b305ce14e41db41a58232006408f410182d60402020c041095a06942484041834e06a42414029805205fc08f804101c5076603882b503b209ea014c029005a047a0fec1d306ce0f0a0b9c16b026d016e08c805b023903ee0b6857e81e70bf407d80f3026e0c92098c011001e00240af8173026100ce0c484cb0316116401984b083f705840a880e300ae02240c24083811a0a6429b403389a6134426b8109011a020a000c00107f600ca0fcc36b03a60f0a0fbc10902fd07d619581e185fa0e6418541df85ae0f441e041db86ca0f0406b83c283af03b424b4197832e0c12048c0d50121073e00b8021023902861088031043d006e03e8283003602820ccc16103e105c617e8324815f05c4057819882cb05942b641cd82d2157a0e3c38707220a0a0dcc3b10a6a0dca0cec39906a20eea0cdc3cd0796143a098c131024a0e5a0cbc54307fd065624f8194828f12e40a341958022003c004815283270da4190418f82ae07aa0c3c17102de04e2058c0b1075603820bec389072a0a12095c32f025503960dc80e4802710d4009415d887a05720adc44102b5054e21d8152829f111c0a7414d889605320a0c44f028103361d080cc8197094c065415f888a057a09bc02f026d013e129804e8093094c0244027849e07d4013415f88860902008c011048100260048240801f003c120401388ba004a0aec4b50025056e26c801282a7126c009414f89e2004a0a6c4f30025050627a8012827308ec009413783f2004a098c1fb002504b61188012824f07dc009412583fa004a087c3f507d1042e210840081f3107c20e40f58012092a072c169024903860e282de81b30cbc10240cd84e20aaa065c1f90a4500ce0f98202804b00940194027804e084a060c1f7041501160148044816b094413640a784a209aa04bc25104d102560158094812300ac04b408184aa0b8203cc1f70419019e12b836e809f07e410b404983f20862003c067000e013c024406583a20f4c0f740498092019415a807301a501960c5845108ea120423e847b03a2054c23f8109022e05fc07b853080c30f5416b82f4809f019c0da81eb009707140e584c8806b0854114400780ce007413b81bb006a062c06381eb08c2013c0dd81cd039e038c02580cd019e019404080b5000e008411f812d026900de01b8116809f06ec04881c6806b019c0dd801d03d600d425c81d109f900d60dd81eb03e20eb401a804f01c607340e7804b07c2033403a8079016a08cc11f823b01c2004c03083db06b203d409a80e50191018602581d1075a0f741bc8110809f0eb401a81bb03d6070c0f884b1009e018425f404f834e0abc2c68425085610cc21083f308060644053858900da032a01ac1bb03d607140e384b500960f84027803500ea01e406040c9807a0722061c43307e50306088859301f207c41bc8247002608f41ac406780ce042a05fc38b064502460258035019e033401080af010101562c6843107f20fc402a842280cf12cc05f8067099612cc22084dd09b2138c157858d08620fe41f8809100da13b42708153011a0272048c2af034e0b442114067896605a40618181011a1382027c1b900960f8409c807500f2024201ac1b9019a064c09a401d84ee0eb401a801d009e121c24484370916019c16680c10192062c229810f05de05840a880d900ae14c404480a38072028a087c035003a013c2438067018203241d681ed038205a401a801d009e121c06080c901b3121c245843702c208d2064c48b086e058407140c180ce0eb413b82cd01b2019c1d681ef044a07c2033c1270182019c2458437091205840a880c900ae01d403c8089085d0306093810f018203661ea84928183043c03383ad04ee07ac062848b086e122409883dd02a6030424680d9014a0424046811f06660a8a098c3d30925043e08781278316114a087c06703de07b40628489086e122c064c16102a2015c044809d0072043c298817c80cf0744249404f803a013c064815700cd048e0498180822700ac0168186821b0e3c0bf4067875a09dc16682ad021a07ac0f781b507aa04c40f783d503d6067c033410d838a01240e882ad0262) (ReplayFast.packedGroup 6 0x2cc2be402f83460684239401b8016000c006801a804f06242394025816e054a00cc249003100760408296803706240a9401982760d4406080230325005625780078316001c282851508d6130c00c850d005e0f5400a4019800e1414261818b08d6023428a801503a207340c0802d09a60e241c7839502da05ac0a6801b09fe151c01a8039079e0274289806d055e015200ac0070312139a003c18b0246001c00a84bd08ae10f416b829d004a043c013801903ce0f5403082f9048a02d402981610ae6022c0f881cb006212ec00e84c707720342018c0c5057e01f40e0815d02060322013c29d05ae0d9419883d103fa02fc29083c7071a05141a780568033006400ac0070246042400a82d7004e023414e8174804f048c003801505ae011c1ea80f6802b001c091818b08ca00ac0e883d50b2a15cc01680890255001e091818b000e12f422b843d004a009c0188015098a0f4c1b28163066200fc0fa83810262051c0f780a700ba0e8c180834d03a604842a081ad0042022a00ac007024612f40c58457004a12dc01884c1004e12fc00a84c7039e0d0412e829904de01241d881b90b0a10ac216835f0292042c29e80f9060a0c1c0ff80e901da1214026805906320c5c0e3811701320a4a02cc05900c60ca4050811680c709bc14c843d020e0c74149808b010e01f40ae4059820607240508328809b0a6421e811b0242040c083803902ba01dc0454049809a0472018c027000e12f4091832f006213141e9836502c600fc0fa81310692051a018c123000e062c22b8015098e009c02c84bf097a009425b825d009212ec157803080b3069c02c81cb096100c619782fd004a12dc21e83b301a610ac036810b04fa07cc13c81ff00620c841af81b9067e0d1406c848480630844145821f0062027202cc19f035e063c2424049800e048c25e818b08ae009425b84bf04ba10f419782fd0b3e0054263829904de08241ce808b00f601dc23a815d0362040c18880490a65009e0038019831212ca003c027002a048c0c5810900b207440c2802d02fe023400c802907260e3c233846f08d2117c116800708da0d0412e81b906be077a02cc109004e00540918047011a165407d818303c60e241ca816b0076056400d818909c613ac0ad84e509b6137c00180390432069427440478316062422d4027802a048c0c584650a12042401581d102a21654080802d02fe01fc0428089025607ec1c9838f0076053c01b80cb040e140c00f835f0682044412c81b8802b005409184bd0316115c01284b7097e009c262825d087a0e7c1d6818909660f3c0fc8035038607540e5822302f612c401e81f1033e06f40df848508ea011c260834301da0c1c2078419082e030c296840b032205dc05d80b905cd011e09184bd065e01a409084bb01d201ca01ac573040a0f12013c43d073e0d9419883cb03b605940fa813102de0df2012c29f042a010c199803501fa08ac121814705b609ca00ac123004e00541e781d1005a07ec0f74015804e048c0c5802b011a011c0f1810901f6060c1c4839502d6056401d801b0312137c271815b09b6139400180150072080409f81a500b20114274848704ba0d0c0cb80248037023414c8083003604da01dc3890726042401d8172808f009c2cb802b83121382013c123031611940c4802b08b5009610e8221004e03c4012400783a2079c0cf81a7036206bc22c845108a60e9c0b480b101c2039c03180af0226027c056801301ca0894003804708c5027e0048011013d08261ce82088247062c238850b0992023422783e3021207ec2ca80fb0306038c0b5803d01ea048c0a04119821204a408c80b303050826104856a83f704240fd420585ba015a08fc10903f6047a0f9c2fd065e167c04541df86520a341e440af874e02ba0e7c4c1096e086425d41cd811a07320d6c3c1050e0c82098c3a505b60f0204fc00f0025022e04f80a5011600f402b40d1873e0b5c06882b705820da409841a582ca1472095c1090256015c1c9818786d6032a017c08d053a0b5c14a8291071a00ba09ac37b00bf017c1be412b840a04fc10d4129807204240e7809c80770cbc01d41238042045a08ec1b108e9006608480fb00520cbc08e80f30032016c1c4812281ef04240e8810d078903461cf83cd078102fe1b28331017d032e19480cb064502fe05f81de819f06b40d0847680ff14240d384d0809b067c0d381af01a212c4242807f02ae03dc0268135025207cc06740d1833e069c0d784b1090a0e9c0e580e7015e0572015c10903a20614015809302f60f3c0f740cd8726042419281a5016501a6137832f05fa0e742b880d1098e10f41e7839f044e04ac1148397028e0b6c066818700d1034608481d102e605fa034c3c501a201a208dc37706e60c1c0a4835f01d20c9c050811a82e7042408c80b382da05ca023c07f058e011a034c069016508be004800f0022053a103c4bd045a141a0afc209040e057c0078011024d08b61e983650a9908a61ce82c506ae1552113c3cf059107f61b281de805b00ac016818480930d7c19f81b8805f00bc16b8565009204fa014c1fd005105ee0fe817a83f707f40fd413183fa04c2091c1fd024505960fe8164801307f4004400f83fa003a112c1fd0aa100460fe801081c707f4071413f83fa04fa0eec1fd03b9088e0fe85628437))) (q (q (ReplayFast.packedGroup 6 0x62004c3d9003615bc04d808d01a6022402b800b01c2002402a800f00a6006604c802c80170d5412f837e800b02641ec856f0036026c021808d01a6022402b805900160034050838100ba021c090800500420214063400b803e15bc00c8351001600e4055802e814f058c03e4027836e009a052c1bf004d028e0568026802b0f2400a40a18782005204ec3c50029026e1e18014812f0f1c00a4091823a0052045c08b002902360ea80148113074c00a407f85b60052033c0af0029006e00d801480cb0f4c00a4063879e0052030c3a50029017e1d18014807b0e9c00a40398732018a01ac119002900ae0158003098100be01c837a803f0054044801f00ce047408d80d300ca018200fc07f011200d402f80ff003e00bc0898003028d00be07f8089011a00bc08e80d300ae0dfc1df8572806b02241cf803d01fe01fc04b802f012204740698034812f01e403f80ff003e017c089818b032901fe044812701b20e7c07f807f023a0422048c02f025a0464152408d82aa037a023c189008d022602f80670232046c06b8355045d01fe1cf83c480cf0e7c07f810280bf0e7c07f8363078203fc1b1839f023a0d2c02f807f070e0cf41e1814300cd017e1a580ff023a047c02f4085814a027414480908107001c24a407b8102010c0f8406b80d6009a019c033092d016619c807a80030c1c18280ef01d6000201ec0bb00b1009e01e802708f1004e0b180848023004400780090106004a020c12f008100960c78024810f04bc2a0408182ae0092035c1bb004900ee25580d1098a000c01d84e880cf015c07b80bc80bf03dc1bf4047831a115400e8494803302c41cc8123008e006202ac0110012003c09b4053814203ca028c1b303b101261a28374803315bc00c4045836a0092021c1bd004900f623a8473000604e201dc189095500e602f80a68057062c2344025890a120c012802a806b043c0544031813e00ec0bf402f87a604ca015c4870312120a012c18b0006114a00fc11b025604ca00ec025031212bc00f808d00620a7c01a809f0a9e03ec09b80bf01320074012802b038600bc14c81890956127425080e5008a02dc239848301ba0ac40244035804a062400f808d006a0a5c01584af077e027c04383930aed00d600f8395006900c600f808d014600c2017c01f025200bc018c031006b027c2bb402f803e04a4066402b803e0234060401d803a00960018076803b02342a7802b034200bc00e8024805702342a7802b092e033c00e80b7099900ae046809f042d007e2518003005500760b6857704ea041402a4003813e03140018117007200f4040816d02d6001c0a94003818a000c01e811501860202001c003019600360e88014800701ac028839502da05ac001808d018202740e88021016603c400e400382d605b41c9806b00a60314006809f0172000c0e8817900ce027401080ec80070e4c04f80b902da05ac001806b00a600d4062800d008603042b981eb003e044404480a5004203b40738067012e022a044c09b024a04d404b824502f901ae04080e307260304044808d00ae01ac00a4085821e07ba03ac09f02a10156042807501ea015402b40598736042c1dd403580b2021401a413d83520ec209dc131048a041a091c56f033902f6093837e81530ce4091406f815201bc05e40c98192027c07d804e8273062c228412382460e0a09ac2e30545029e17180a6812f0b8c04b410785f2041a099c2f7020d04c617a8106825b0bec083412b856e041a094c29d020d049e1338106824b0bcc083412384c2041a08fc2eb020d047616c810682370b54083411985ae041a089c2c1020d043e1ed810682170afc08340ff87ae041a05dc3cd020d022e1ea8106801b03fc00640438116010c05d4109838a015a083c0070949040e00d83c081c302641ec8163069602ac1be40d786e2066c1cf801b01320f0c1e0837d026a035c070813d01ca079207fc07d007a038a011c0fd03d5000e0018022818b000c06240bb800602ea014c003005103f6001817a8103000c04040f780060592079c003024903c6001813881db000c28c40e7800604b2071c00301c50396001813e81c3000c0ee40d98006088a069c00302cd015e001805681a3062c23640cd811a028a041c18b02a500762be808d053a0072035c06b010501f603e808280c7018c04140cb83ee020a064c1710105006600c8082806b00d404140c583f6020a01dc03b0105030e06680828183165404140bf8252020a05dc11f0105016602c80828173032c04140298052020a05ac0f3010502c609d8082815f0dac04140ab86c2020a050c3030105027e084808281330cc4041408f865e020a045c3330105021e1948082805b0c84041401b86ca020a006c51d0105002e1958082800710f400680030016006c0a081d10059006e006800b0006006c0ad401f8266007c07f4083800e12a2040c0e3043501fe1e5855480e3083c038407d866203340fb4073800e128a026c073031a013203dc265070101e6003845480ef001c24c407388b6062c24c406d868e0c1a035c107030d01a624e83410419018e2ac835703c1008e011812680c30d540b74059865e046202ac16d011e02ac035404d8312115200cc19d003204ea024c14b0b020fdc0f440478576057a01fc07900460a0a01ac109065e03cc2ab4031872a) (ReplayFast.packedGroup 4 0x9c256802b068e003c00484ab0032031c006809f0046032c080810d030a125c1c4839502da054c020813d085601cc29e83070052024c074849d01fa045c01b8219002e015c250820b00ce0a2400a4009801e019400d809902c607d4004804f0105009e017800e8047009c025803d0aea028c011402f80c602940f6805303e1004600780110ade020c045800b008600ba01ac00f00f2006600180828027019c04d4011801e022c02384c70022003c00c801300750066008800f00560d0404581ef0292020407e8091012e01541af80490836150c294813d03ae01b2008c00f007200d40078019001a022c015803b068212f40cc819f002204a40634011826204ec08382ad04b20edc21680f906e60d7c00880a0806b003c01a800d09790156045803d013901160228024808f00340f780fd012202741c780ca8073058c04c808b007100ae015804709c900ae01584a68073006c1c081f5024e00e2029c1610031013e006809a8073006c00c80090071010e04880fc8073006c032809a805f003404581ee805b062c237401f8006131a008c38d00c2017c02a8035051e04a40084019811a022402b400f808e01da005c00d013900261c5806100be01540164005800a0f6400d856f01360234069808900ae01640508009054e01fc1de804f070e)) (q (ReplayFast.packedGroup 3 0x60018011000a001c01a8001001e00ac00484ab0426003401981ab001601a2006c00d0089002e01480728013003c0008081006a084c006807c800b003c000803500d6084c00680248007003c00184ad003e00b2001c001001e018c03d40018012001c21c802b001e004400184ad068e06cc15983b7086210ac1f3853d000a1154063820301b6003403a80a7006612ac037820d04b6014400040058032003a001c009000e003c008802b00c615bc00284ab0686000c22a80c7001a027c06581010016004c0c28389072a05b40a980d500ae025401b8289005203a4010803f093a01c4250400380061252004c011000e) (ReplayFast.packedGroup 1 0x41801d009a00240418001000e027c00280e30006016a004c04d0016020a000c0310001001e0648000800b023c0004003816a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2368220 : (runProg 5 (evenMask 217) (s2368220,get4 s2368220 0) p2368220).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h28 h58 h59 h60 h64 h80 h84 h90
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u27 := (R u60 (R u59 (R u57 Z3003 57) 59) 60)
  have u124 := (R u60 Z3052 60)
  have u52 := (R u60 (R u59 (R u28 Z3061 28) 59) 60)
  have u44 := (R u60 (R u59 (R u28 Z3062 28) 59) 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2368220 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1726,Z3654,(R (R u1 Z18 1) u5 5)⟩,⟨(R Z490 u90 90),Z2166,(R Z3979 u63 63),(R Z490 u90 90)⟩,⟨(R u84 Z945 84),(R u121 Z2525 121),(R Z4140 u43 43),(R u84 Z945 84)⟩,⟨(R (R Z1390 u92 92) u123 123),Z2910,(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1844 u44 44) u52 52),Z3861,(R u65 Z69 65)⟩,⟨(R Z596 u92 92),Z2267,(R Z4025 u90 90),(R Z596 u92 92)⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z2641 u123 123),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z1501,(R u121 Z3137 121),Z1501,Z1501⟩⟩,⟨⟨(R u84 Z186 84),(R u101 (R Z1904 u69 69) 101),Z3910,(R u84 Z186 84)⟩,⟨Z688,Z2369,(R Z4044 u27 27),Z688⟩,⟨(R u71 Z1167 71),Z2764,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z1551 u90 90),(R Z3258 u123 123),(R Z1551 u90 90),(R Z1551 u90 90)⟩⟩,⟨⟨(R Z386 u80 80),Z2054,Z3950,(R Z386 u80 80)⟩,⟨(R u65 Z843 65),Z2432,(R Z4071 u43 43),(R u65 Z843 65)⟩,⟨(R u84 Z1225 84),Z2833,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1597,Z3317,Z1597,Z1597⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1758,Z3759,(R u65 Z23 65)⟩,⟨Z525,Z2203,Z4004,Z525⟩,⟨(R u84 Z952 84),(R (R Z2567 u52 52) u58 58),(R Z4145 u43 43),(R u84 Z952 84)⟩,⟨(R u60 (R u28 Z1407 28) 60),(R u121 Z2934 121),(R u60 (R u28 Z1407 28) 60),(R u60 (R u28 Z1407 28) 60)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1868,Z3875,(R u71 (R u65 Z115 65) 71)⟩,⟨Z605,(R u101 Z2311 101),(R (R Z4029 u51 51) u90 90),Z605⟩,⟨Z1058,(R Z2646 u123 123),Z1058,Z1058⟩,⟨Z1509,(R u121 Z3149 121),Z1509,Z1509⟩⟩,⟨⟨Z285,(R u101 Z1936 101),Z3928,Z285⟩,⟨(R Z699 u80 80),Z2374,(R (R Z4049 u27 27) u63 63),(R Z699 u80 80)⟩,⟨Z1182,Z2780,Z1182,Z1182⟩,⟨Z1582,(R Z3263 u123 123),Z1582,Z1582⟩⟩,⟨⟨(R u65 Z430 65),Z2058,Z3954,(R u65 Z430 65)⟩,⟨Z864,Z2462,Z4075,Z864⟩,⟨(R u121 Z1274 121),Z2843,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z1630 u64 64),Z3359,(R Z1630 u64 64),(R Z1630 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1765,Z3776,(R u65 Z33 65)⟩,⟨Z535,(R Z2219 u123 123),Z4015,Z535⟩,⟨(R u84 Z1003 84),Z2591,Z4154,(R u84 Z1003 84)⟩,⟨(R (R Z1470 u25 25) u61 61),(R u121 Z2942 121),(R (R Z1470 u25 25) u61 61),(R (R Z1470 u25 25) u61 61)⟩⟩,⟨⟨Z141,(R u101 Z1890 101),Z3879,Z141⟩,⟨Z635,Z2342,(R Z4034 u27 27),Z635⟩,⟨Z1105,(R u84 Z2680 84),Z1105,Z1105⟩,⟨Z1519,(R (R (R Z3180 u58 58) u61 61) u64 64),Z1519,Z1519⟩⟩,⟨⟨(R u71 Z320 71),(R u101 (R u71 Z1988 71) 101),Z3939,(R u71 Z320 71)⟩,⟨(R u71 Z745 71),Z2381,(R Z4057 u43 43),(R u71 Z745 71)⟩,⟨(R u84 Z1213 84),Z2790,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1586,Z3298,Z1586,Z1586⟩⟩,⟨⟨Z453,(R u121 Z2096 121),(R Z3959 u63 63),Z453⟩,⟨(R u84 Z891 84),Z2475,(R Z4088 u43 43),(R u84 Z891 84)⟩,⟨(R u121 Z1280 121),Z2859,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z1658 u80 80) u92 92),Z3570,(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1814,Z3783,(R u65 Z64 65)⟩,⟨Z574,Z2253,(R Z4019 u90 90),Z574⟩,⟨(R (R u84 Z1018 84) u92 92),Z2624,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z1496,(R u121 Z2977 121),Z1496,Z1496⟩⟩,⟨⟨(R u84 Z181 84),(R u101 Z1896 101),(R Z3903 u90 90),(R u84 Z181 84)⟩,⟨Z653,Z2359,(R Z4040 u27 27),Z653⟩,⟨Z1126,(R u84 Z2692 84),Z1126,Z1126⟩,⟨Z1534,Z3203,Z1534,Z1534⟩⟩,⟨⟨Z334,Z2011,Z3944,Z334⟩,⟨(R Z754 u80 80),Z2418,Z4066,(R Z754 u80 80)⟩,⟨(R u84 Z1220 84),Z2800,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1591,Z3305,Z1591,Z1591⟩⟩,⟨⟨Z477,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3965,Z477⟩,⟨(R u84 Z903 84),(R Z2486 u80 80),Z4121,(R u84 Z903 84)⟩,⟨Z1379,Z2899,Z1379,Z1379⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3620,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1734,Z3710,(R u65 Z19 65)⟩,⟨(R Z491 u90 90),Z2167,(R Z3999 u90 90),(R Z491 u90 90)⟩,⟨(R u84 Z947 84),(R u121 Z2529 121),(R Z4141 u43 43),(R u84 Z947 84)⟩,⟨(R (R Z1391 u92 92) u123 123),Z2911,(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩⟩,⟨⟨(R u65 Z71 65),Z1849,Z3866,(R u65 Z71 65)⟩,⟨(R (R Z597 u80 80) u92 92),(R Z2270 u124 124),(R (R Z4026 u43 43) u90 90),(R (R Z597 u80 80) u92 92)⟩,⟨Z1023,(R Z2642 u123 123),Z1023,Z1023⟩,⟨Z1503,(R u121 Z3142 121),Z1503,Z1503⟩⟩,⟨⟨(R u84 Z187 84),(R u101 Z1932 101),Z3914,(R u84 Z187 84)⟩,⟨Z696,Z2370,(R (R Z4045 u27 27) u51 51),Z696⟩,⟨(R u71 Z1169 71),Z2766,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1553,(R Z3259 u123 123),Z1553,Z1553⟩⟩,⟨⟨(R u65 Z415 65),Z2055,Z3951,(R u65 Z415 65)⟩,⟨(R u65 Z845 65),Z2435,Z4072,(R u65 Z845 65)⟩,⟨(R u84 Z1226 84),Z2834,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z1598,Z3333,Z1598,Z1598⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1760,Z3762,(R u65 Z25 65)⟩,⟨Z526,Z2205,Z4007,Z526⟩,⟨Z958,Z2588,(R (R Z4146 u43 43) u63 63),Z958⟩,⟨(R u60 (R u28 Z1410 28) 60),(R u121 Z2939 121),(R u60 (R u28 Z1410 28) 60),(R u60 (R u28 Z1410 28) 60)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1869,Z3876,(R u71 (R u65 Z125 65) 71)⟩,⟨Z626,Z2325,(R Z4030 u90 90),Z626⟩,⟨(R Z1070 u69 69),Z2674,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1510,(R u121 Z3150 121),Z1510,Z1510⟩⟩,⟨⟨Z287,(R u101 Z1937 101),(R Z3930 u51 51),Z287⟩,⟨(R Z701 u80 80),Z2376,Z4050,(R Z701 u80 80)⟩,⟨Z1197,Z2781,Z1197,Z1197⟩,⟨Z1583,Z3292,Z1583,Z1583⟩⟩,⟨⟨Z436,Z2059,(R Z3955 u51 51),Z436⟩,⟨Z871,Z2463,Z4077,Z871⟩,⟨(R u121 Z1276 121),Z2850,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z1653 u80 80) u92 92),Z3458,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1791 u43 43) u51 51),Z3778,(R (R u65 Z34 65) u69 69)⟩,⟨Z538,(R Z2220 u123 123),(R Z4016 u63 63),Z538⟩,⟨(R u84 Z1006 84),Z2592,(R Z4160 u51 51),(R u84 Z1006 84)⟩,⟨Z1487,(R u121 Z2943 121),Z1487,Z1487⟩⟩,⟨⟨(R Z162 u20 20),(R u101 Z1891 101),Z3881,(R Z162 u20 20)⟩,⟨(R Z646 u69 69),Z2345,(R Z4035 u27 27),(R Z646 u69 69)⟩,⟨Z1119,(R u84 Z2683 84),Z1119,Z1119⟩,⟨Z1520,(R (R (R Z3181 u58 58) u61 61) u64 64),Z1520,Z1520⟩⟩,⟨⟨(R u71 Z321 71),(R u101 (R u71 Z1997 71) 101),Z3941,(R u71 Z321 71)⟩,⟨(R u71 Z748 71),Z2382,(R Z4060 u51 51),(R u71 Z748 71)⟩,⟨(R u84 Z1215 84),Z2792,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1588,Z3299,Z1588,Z1588⟩⟩,⟨⟨Z459,(R u121 Z2102 121),(R Z3962 u90 90),Z459⟩,⟨(R u84 Z894 84),Z2478,(R Z4094 u51 51),(R u84 Z894 84)⟩,⟨(R Z1282 u90 90),(R (R Z2880 u52 52) u64 64),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3589,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1817,Z3827,(R u65 Z65 65)⟩,⟨Z576,Z2254,(R Z4021 u90 90),Z576⟩,⟨(R u84 Z1019 84),Z2627,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1497,(R u121 Z2978 121),Z1497,Z1497⟩⟩,⟨⟨(R u84 Z183 84),(R u101 Z1898 101),(R Z3904 u90 90),(R u84 Z183 84)⟩,⟨Z659,Z2361,(R Z4041 u27 27),Z659⟩,⟨Z1128,(R u101 Z2740 101),Z1128,Z1128⟩,⟨Z1540,Z3205,Z1540,Z1540⟩⟩,⟨⟨(R u71 Z366 71),Z2025,Z3945,(R u71 Z366 71)⟩,⟨Z771,Z2420,Z4067,Z771⟩,⟨(R u84 Z1221 84),Z2803,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z1592,Z3310,Z1592,Z1592⟩⟩,⟨⟨Z479,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3967,Z479⟩,⟨(R u84 Z906 84),(R Z2487 u80 80),(R Z4123 u51 51),(R u84 Z906 84)⟩,⟨Z1384,Z2906,Z1384,Z1384⟩,⟨(R u101 (R u65 Z1703 65) 101),Z3632,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1754,Z3712,(R u65 Z21 65)⟩,⟨Z522,Z2168,(R Z4000 u27 27),Z522⟩,⟨(R u84 Z948 84),(R (R (R Z2562 u49 49) u52 52) u58 58),(R (R Z4142 u43 43) u51 51),(R u84 Z948 84)⟩,⟨(R (R Z1392 u92 92) u123 123),(R u121 Z2931 121),(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1865,Z3873,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z598 u80 80) u92 92),(R Z2273 u124 124),(R Z4027 u90 90),(R (R Z598 u80 80) u92 92)⟩,⟨Z1051,(R Z2644 u123 123),Z1051,Z1051⟩,⟨Z1505,(R u121 Z3143 121),Z1505,Z1505⟩⟩,⟨⟨Z189,(R u101 Z1933 101),Z3920,Z189⟩,⟨Z697,Z2372,(R Z4046 u27 27),Z697⟩,⟨(R u71 Z1172 71),Z2768,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1580,(R Z3260 u123 123),Z1580,Z1580⟩⟩,⟨⟨(R u65 Z418 65),Z2056,(R Z3952 u43 43),(R u65 Z418 65)⟩,⟨(R u65 Z849 65),(R (R Z2456 u44 44) u64 64),Z4073,(R u65 Z849 65)⟩,⟨(R u84 Z1227 84),Z2837,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z1600,Z3337,Z1600,Z1600⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1761,Z3763,(R u65 Z26 65)⟩,⟨Z529,Z2214,(R Z4012 u51 51),Z529⟩,⟨Z969,Z2589,(R Z4148 u51 51),Z969⟩,⟨(R u60 (R u28 Z1413 28) 60),(R u121 Z2940 121),(R u60 (R u28 Z1413 28) 60),(R u60 (R u28 Z1413 28) 60)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1870,Z3877,(R u71 (R u65 Z126 65) 71)⟩,⟨Z628,Z2329,(R Z4032 u90 90),Z628⟩,⟨(R Z1075 u69 69),Z2676,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1512,Z3158,Z1512,Z1512⟩⟩,⟨⟨Z290,(R u101 Z1939 101),Z3932,Z290⟩,⟨(R Z702 u80 80),Z2378,Z4052,(R Z702 u80 80)⟩,⟨(R u84 Z1209 84),Z2783,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1584,Z3293,Z1584,Z1584⟩⟩,⟨⟨Z440,Z2060,Z3956,Z440⟩,⟨Z882,Z2472,(R Z4078 u63 63),Z882⟩,⟨(R u121 Z1277 121),Z2855,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z1655 u80 80) u92 92),Z3566,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩⟩⟩,⟨⟨⟨Z35,Z1799,Z3780,Z35⟩,⟨Z541,(R Z2221 u123 123),(R (R Z4017 u27 27) u90 90),Z541⟩,⟨(R u84 Z1012 84),Z2593,(R (R Z4161 u51 51) u63 63),(R u84 Z1012 84)⟩,⟨Z1494,(R u121 Z2944 121),Z1494,Z1494⟩⟩,⟨⟨Z178,(R u101 Z1892 101),Z3896,Z178⟩,⟨(R Z651 u69 69),Z2348,(R Z4037 u27 27),(R Z651 u69 69)⟩,⟨Z1123,(R u84 Z2686 84),Z1123,Z1123⟩,⟨Z1528,(R (R Z3183 u58 58) u61 61),Z1528,Z1528⟩⟩,⟨⟨(R u71 Z328 71),(R u101 (R u71 Z1999 71) 101),(R Z3942 u90 90),(R u71 Z328 71)⟩,⟨(R u71 Z749 71),Z2411,Z4061,(R u71 Z749 71)⟩,⟨Z1217,Z2793,Z1217,Z1217⟩,⟨Z1589,Z3300,Z1589,Z1589⟩⟩,⟨⟨Z467,(R u121 Z2106 121),(R Z3963 u27 27),Z467⟩,⟨Z897,(R Z2484 u80 80),(R Z4102 u63 63),Z897⟩,⟨(R u28 Z1302 28),(R (R Z2881 u52 52) u64 64),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3613,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z1839 u44 44) u52 52),Z3829,(R u65 Z66 65)⟩,⟨(R (R Z593 u80 80) u92 92),Z2256,(R Z4022 u90 90),(R (R Z593 u80 80) u92 92)⟩,⟨(R (R u84 Z1020 84) u92 92),Z2630,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z1498,(R u121 Z2980 121),Z1498,Z1498⟩⟩,⟨⟨(R u84 Z184 84),(R u101 Z1899 101),(R Z3906 u27 27),(R u84 Z184 84)⟩,⟨Z675,Z2362,(R (R Z4042 u27 27) u43 43),Z675⟩,⟨(R u71 Z1163 71),Z2748,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1541,Z3207,Z1541,Z1541⟩⟩,⟨⟨(R u71 Z367 71),Z2028,Z3947,(R u71 Z367 71)⟩,⟨Z774,Z2427,Z4069,Z774⟩,⟨Z1222,Z2804,Z1222,Z1222⟩,⟨Z1594,(R Z3311 u124 124),Z1594,Z1594⟩⟩,⟨⟨Z481,(R (R Z2142 u41 41) u58 58),Z3970,Z481⟩,⟨Z909,(R u121 Z2516 121),(R Z4131 u63 63),Z909⟩,⟨(R Z1388 u92 92),Z2907,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z3651,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1755,Z3713,(R u65 Z22 65)⟩,⟨Z523,Z2201,Z4002,Z523⟩,⟨(R u84 Z950 84),(R (R (R Z2563 u49 49) u52 52) u58 58),(R Z4143 u43 43),(R u84 Z950 84)⟩,⟨(R Z1393 u123 123),(R u121 Z2932 121),(R Z1393 u123 123),(R Z1393 u123 123)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1867,Z3874,(R u7 (R u1 Z101 1) 7)⟩,⟨Z599,(R u101 Z2304 101),(R Z4028 u90 90),Z599⟩,⟨Z1054,(R Z2645 u123 123),Z1054,Z1054⟩,⟨Z1507,(R u121 Z3144 121),Z1507,Z1507⟩⟩,⟨⟨Z284,(R u101 Z1934 101),(R Z3924 u43 43),Z284⟩,⟨Z698,Z2373,(R Z4048 u27 27),Z698⟩,⟨(R u71 Z1174 71),Z2771,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1581,(R Z3262 u123 123),Z1581,Z1581⟩⟩,⟨⟨(R u65 Z424 65),Z2057,Z3953,(R u65 Z424 65)⟩,⟨Z859,(R (R Z2461 u44 44) u64 64),(R Z4074 u51 51),Z859⟩,⟨Z1228,Z2841,Z1228,Z1228⟩,⟨Z1606,Z3339,Z1606,Z1606⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1763,Z3775,(R u65 Z32 65)⟩,⟨Z531,(R Z2217 u123 123),Z4013,Z531⟩,⟨(R u84 Z1002 84),Z2590,Z4149,(R u84 Z1002 84)⟩,⟨(R (R Z1469 u25 25) u61 61),(R u121 Z2941 121),(R (R Z1469 u25 25) u61 61),(R (R Z1469 u25 25) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u101 Z1889 101),Z3878,(R u71 (R u65 Z127 65) 71)⟩,⟨Z631,Z2341,(R (R Z4033 u63 63) u90 90),Z631⟩,⟨Z1076,(R u84 Z2677 84),Z1076,Z1076⟩,⟨Z1518,(R (R (R Z3179 u58 58) u61 61) u64 64),Z1518,Z1518⟩⟩,⟨⟨(R u71 Z319 71),(R u37 (R u7 Z1971 7) 37),(R Z3938 u63 63),(R u71 Z319 71)⟩,⟨(R Z704 u80 80),Z2380,Z4055,(R Z704 u80 80)⟩,⟨Z1210,Z2784,Z1210,Z1210⟩,⟨Z1585,Z3294,Z1585,Z1585⟩⟩,⟨⟨Z441,(R u121 Z2093 121),Z3958,Z441⟩,⟨Z883,Z2473,Z4084,Z883⟩,⟨(R u121 Z1279 121),Z2856,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z1657 u80 80) u92 92),Z3569,(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1813,Z3782,(R u65 Z63 65)⟩,⟨Z545,(R Z2222 u123 123),(R Z4018 u90 90),Z545⟩,⟨(R (R u84 Z1017 84) u92 92),Z2623,(R Z4164 u63 63),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1495,(R (R u121 Z2945 121) u123 123),Z1495,Z1495⟩⟩,⟨⟨(R u84 Z179 84),(R u101 Z1895 101),Z3902,(R u84 Z179 84)⟩,⟨Z652,Z2358,(R Z4038 u27 27),Z652⟩,⟨Z1125,(R u84 Z2689 84),Z1125,Z1125⟩,⟨Z1529,(R (R Z3184 u58 58) u64 64),Z1529,Z1529⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u101 (R u71 Z2000 71) 101),(R Z3943 u27 27),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z751 71),Z2414,(R Z4064 u63 63),(R u71 Z751 71)⟩,⟨(R u84 Z1219 84),Z2796,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1590,Z3304,Z1590,Z1590⟩⟩,⟨⟨Z470,Z2117,Z3964,Z470⟩,⟨(R u84 Z902 84),(R Z2485 u80 80),(R Z4117 u43 43),(R u84 Z902 84)⟩,⟨(R (R Z1313 u25 25) u58 58),(R (R Z2885 u52 52) u64 64),(R (R Z1313 u25 25) u58 58),(R (R Z1313 u25 25) u58 58)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3618,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z1843 u44 44) u52 52),Z3830,(R u65 Z67 65)⟩,⟨(R (R Z595 u80 80) u92 92),Z2258,(R Z4024 u90 90),(R (R Z595 u80 80) u92 92)⟩,⟨(R (R u84 Z1021 84) u92 92),Z2639,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1500,(R u121 Z3132 121),Z1500,Z1500⟩⟩,⟨⟨Z185,(R u101 Z1901 101),Z3908,Z185⟩,⟨Z687,Z2367,(R Z4043 u27 27),Z687⟩,⟨(R u71 Z1165 71),Z2753,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1542,Z3257,Z1542,Z1542⟩⟩,⟨⟨(R u71 Z370 71),Z2053,Z3948,(R u71 Z370 71)⟩,⟨(R u65 Z840 65),Z2430,Z4070,(R u65 Z840 65)⟩,⟨Z1223,Z2806,Z1223,Z1223⟩,⟨Z1595,(R Z3316 u124 124),Z1595,Z1595⟩⟩,⟨⟨Z484,(R (R Z2143 u44 44) u58 58),(R Z3975 u51 51),Z484⟩,⟨(R Z915 u90 90),(R u121 Z2523 121),(R Z4135 u51 51),(R Z915 u90 90)⟩,⟨(R (R Z1389 u92 92) u123 123),Z2909,(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,⟨Z1712,Z3653,Z1712,Z1712⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2368220 ok2368220)
