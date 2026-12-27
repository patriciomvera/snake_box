import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3457393) (lf 286739) (lf 286739)) (lf 1351717) (lf 12027736546106338197510) (lf 68726792429645)) (node (node (lf 385031) (lf 16912539772) (lf 385031) (lf 385031)) (lf 1044931881915957384) (lf 16175079633) (lf 679987)) (node (node (lf 99516339658901) (lf 116559775957036) (lf 99516339658901) (lf 99516339658901)) (lf 62125695688749) (lf 68725987057749) (lf 3326223)) (node (node (lf 85837127663781805736230924) (lf 1695939) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 67624193466427) (lf 7181475939) (lf 3195205))) (node (node (node (lf 4630814725) (lf 3441021) (lf 4630814725) (lf 4630814725)) (lf 88255274378863047984037892) (lf 876623) (lf 139104127590605)) (node (node (lf 1140957193) (lf 123155503644696) (lf 1140957193) (lf 1140957193)) (lf 1053937981860438178) (lf 12544182333624451366932) (lf 14020102025499227553884)) (node (node (lf 30238247673875) (lf 12080300084) (lf 30238247673875) (lf 30238247673875)) (lf 132503030833321) (lf 139103322218709) (lf 3473693)) (node (node (lf 6375612447) (lf 1597566) (lf 6375612447) (lf 6375612447)) (lf 33538661785629) (lf 129757943210180) (lf 3342673))) (node (node (node (lf 1122439) (lf 11274616839) (lf 1122439) (lf 1122439)) (lf 125906229436549) (lf 7315497029) (lf 69826438324327)) (node (node (lf 7674638256168252833928) (lf 116558702215196) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318390243469) (lf 12617969311018801217558) (lf 14093889002893577404478)) (node (node (lf 84626873552489231146975240) (lf 15301640246) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 3959840803) (lf 53332690034775) (lf 3326251)) (node (node (lf 53328528793629) (lf 1695870) (lf 53328528793629) (lf 53328528793629)) (lf 106115691405471) (lf 62129454227497) (lf 3211615))) (node (node (node (lf 11342651529) (lf 1695751) (lf 11342651529) (lf 11342651529)) (lf 88859811120685952352403462) (lf 647239) (lf 111225898279995991999184944)) (node (node (lf 46731190542357) (lf 13892911144) (lf 46731190542357) (lf 46731190542357)) (lf 4228243495) (lf 15101272217) (lf 3326211)) (node (node (lf 50029725442067) (lf 138550948364346) (lf 50029725442067) (lf 50029725442067)) (lf 12148048020) (lf 53332555800657) (lf 3424567)) (node (node (lf 123708011454621) (lf 131956428636256) (lf 123708011454621) (lf 123708011454621)) (lf 1613893) (lf 16040960235) (lf 3408231)))) (node (node (node (node (lf 1335429) (lf 3359091) (lf 1335429) (lf 1335429)) (lf 29140078338083) (lf 14564237449) (lf 132507057873125)) (node (node (lf 9961593105864873607174) (lf 92369177608216) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 32438613270563) (lf 8855446076609906966672) (lf 8523849851)) (node (node (lf 117110136316053) (lf 11543560236) (lf 117110136316053) (lf 117110136316053)) (lf 62125695672337) (lf 68725718556749) (lf 3227927)) (node (node (lf 86322065875085) (lf 1597526) (lf 86322065875085) (lf 86322065875085)) (lf 105015911211163) (lf 1876069) (lf 3227975))) (node (node (node (lf 10000375941) (lf 3359103) (lf 10000375941) (lf 10000375941)) (lf 99517413499043) (lf 1794253) (lf 9298240007368016167116)) (node (node (lf 3288473609) (lf 138548666662936) (lf 3288473609) (lf 3288473609)) (lf 26941055131661) (lf 119311307415701) (lf 14020088513050138345532)) (node (node (lf 47832447000599) (lf 131953475846196) (lf 47832447000599) (lf 47832447000599)) (lf 106114751733905) (lf 139103322218653) (lf 3211553)) (node (node (lf 4228112407) (lf 1695830) (lf 4228112407) (lf 4228112407)) (lf 11658900734477227884572) (lf 57731273482311) (lf 3473749))) (node (node (node (lf 1122313) (lf 12080021511) (lf 1122313) (lf 1122313)) (lf 8412526040113556504708) (lf 14832771277) (lf 132507192090799)) (node (node (lf 1812127763) (lf 10469818396) (lf 1812127763) (lf 1812127763)) (lf 1062946280693907620) (lf 53332287348821) (lf 70927023841393)) (node (node (lf 84628054252200188107210760) (lf 1032246) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 33538930286613) (lf 69825498701855) (lf 3178801)) (node (node (lf 53328528777233) (lf 14227914836) (lf 53328528777233) (lf 53328528777233)) (lf 12953567408) (lf 1908965) (lf 3408225))) (node (node (node (lf 42334217707533) (lf 14228185172) (lf 42334217707533) (lf 42334217707533)) (lf 1384489) (lf 1695943) (lf 111225898279994892218925104)) (node (node (lf 29139004465157) (lf 125355600674856) (lf 29139004465157) (lf 29139004465157)) (lf 11879702695) (lf 6241869851) (lf 3514795)) (node (node (lf 102815008792731) (lf 1572943) (lf 102815008792731) (lf 102815008792731)) (lf 34638307581975) (lf 106390194929471083827036192) (lf 3277113)) (node (node (lf 123708011454609) (lf 131956697071716) (lf 123708011454609) (lf 123708011454609)) (lf 11953940561512599404548) (lf 1941613) (lf 3539303)))) (node (node (node (node (lf 1335443) (lf 3539315) (lf 1335443) (lf 1335443)) (lf 24741763391493) (lf 1044953874766020804) (lf 130307900350637)) (node (node (lf 1695889) (lf 102264782405656) (lf 1695889) (lf 1695889)) (lf 10994736874783114616866) (lf 6107619411) (lf 8523833451)) (node (node (lf 117110136283269) (lf 12080037940) (lf 117110136283269) (lf 117110136283269)) (lf 97318524526761) (lf 105181121531399715726917660) (lf 3473689)) (node (node (lf 720662262378037388) (lf 15302418532) (lf 720662262378037388) (lf 720662262378037388)) (lf 104466155389082) (lf 13134568226422340206660) (lf 3195211))) (node (node (node (lf 13221666949) (lf 3473791) (lf 13221666949) (lf 13221666949)) (lf 95119098552453) (lf 1794243) (lf 9298226494919463764140)) (node (node (lf 9731940489) (lf 98966515908636) (lf 9731940489) (lf 9731940489)) (lf 59927477723173) (lf 118761551593620) (lf 2072796)) (node (node (lf 83573018345606) (lf 1572918) (lf 83573018345606) (lf 83573018345606)) (lf 8855234388183685070992) (lf 139103053652125) (lf 3309863)) (node (node (lf 10671579287) (lf 15302516836) (lf 10671579287) (lf 10671579287)) (lf 69823216705591) (lf 13208364209916567371814) (lf 3408215))) (node (node (node (lf 9739988966106397196292) (lf 12482723847) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 56627600613411) (lf 15906480325) (lf 1974385)) (node (node (lf 10403111059) (lf 94569274638376) (lf 10403111059) (lf 10403111059)) (lf 1062946280693858444) (lf 15101272277) (lf 1729453183866896480)) (node (node (lf 720660063086346376) (lf 12482895930) (lf 720660063086346376) (lf 720660063086346376)) (lf 11363464596172608782356) (lf 105785658228184424664121374) (lf 3375413)) (node (node (lf 88521357631641) (lf 15033172054) (lf 88521357631641) (lf 88521357631641)) (lf 12953452704) (lf 16175145129) (lf 3539297))) (node (node (node (lf 95117487743109) (lf 15033491552) (lf 95117487743109) (lf 95117487743109)) (lf 89464347826474012186542088) (lf 62128917192781) (lf 1085498367919390896)) (node (node (lf 83418980732527781374738436) (lf 11275321384) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12819226795) (lf 14832853147) (lf 3211529)) (node (node (lf 837756402579759250) (lf 15033958496) (lf 837756402579759250) (lf 837756402579759250)) (lf 11437260579666835849238) (lf 123709890896033) (lf 3195197)) (node (node (lf 2885984291) (lf 16912449638) (lf 2885984291) (lf 2885984291)) (lf 14295801989) (lf 59930565189677) (lf 3195245)))) (node (node (node (node (lf 1409359877) (lf 3219847) (lf 1409359877) (lf 1409359877)) (lf 55528088969221) (lf 1044953874766020744) (lf 132507057823917)) (node (node (lf 1695903) (lf 10201194520) (lf 1695903) (lf 1695903)) (lf 129205167038635) (lf 46734814781461) (lf 2072701)) (node (node (lf 7822230218758660702340) (lf 13087703092) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 132503030849705) (lf 139103053766869) (lf 3244315)) (node (node (lf 990879889489035404) (lf 16107724912) (lf 990879889489035404) (lf 990879889489035404)) (lf 68723570860085) (lf 13134568226422339960868) (lf 3342667))) (node (node (node (lf 73735) (lf 10200743943) (lf 73735) (lf 73735)) (lf 125905424130181) (lf 5436448837) (lf 69826572574827)) (node (node (lf 14026940553) (lf 10469531676) (lf 14026940553) (lf 14026940553)) (lf 97318390292621) (lf 47834326425623) (lf 70927023595583)) (node (node (lf 13745439023113) (lf 1695798) (lf 13745439023113) (lf 13745439023113)) (lf 3557187603) (lf 9298167940976811278492) (lf 3522857)) (node (node (lf 14966841503) (lf 16107823216) (lf 14966841503) (lf 14966841503)) (lf 69823216672799) (lf 1908841) (lf 3539287))) (node (node (node (lf 11342520453) (lf 1597447) (lf 11342520453) (lf 11342520453)) (lf 56628540137507) (lf 15906480269) (lf 62129856716849)) (node (node (lf 29139004465171) (lf 12886278184) (lf 29139004465171) (lf 29139004465171)) (lf 7449485359) (lf 14564368537) (lf 3227907)) (node (node (lf 972865490711117960) (lf 123157785346106) (lf 972865490711117960) (lf 972865490711117960)) (lf 1482916) (lf 53332690051153) (lf 3506485)) (node (node (lf 88521223381137) (lf 16912449622) (lf 88521223381137) (lf 88521223381137)) (lf 680003) (lf 7315742763) (lf 3457381))) (node (node (node (lf 774704907479523460) (lf 1106022) (lf 774704907479523460) (lf 774704907479523460)) (lf 792726454291169416) (lf 12396644407632502292496) (lf 1007699)) (node (node (lf 99516339626131) (lf 12886310956) (lf 99516339626131) (lf 99516339626131)) (lf 16040583343) (lf 68725987057755) (lf 3211535)) (node (node (lf 18143888236557) (lf 16913006716) (lf 18143888236557) (lf 18143888236557)) (lf 31339772715033) (lf 1013431976714698912) (lf 3326271)) (node (node (lf 11208532131) (lf 16912466044) (lf 11208532131) (lf 11208532131)) (lf 125908377182341) (lf 62129722662957) (lf 3342703))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3482023) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 24741763391523) (lf 113263053914246) (lf 68726792429613)) (node (node (lf 385055) (lf 1032199) (lf 385055) (lf 385055)) (lf 1044931881915941000) (lf 15101206673) (lf 1666398938913718322)) (node (node (lf 117108525703317) (lf 11543429164) (lf 117108525703317) (lf 117108525703317)) (lf 62125695688745) (lf 53332555767837) (lf 3358995)) (node (node (lf 88521223397525) (lf 14227767363) (lf 88521223397525) (lf 88521223397525)) (lf 94905178124558541550665770) (lf 6778806307) (lf 3227973))) (node (node (node (lf 10000343173) (lf 3473789) (lf 10000343173) (lf 10000343173)) (lf 95119098552483) (lf 12175328519692063703106) (lf 139104127590573)) (node (node (lf 3288473613) (lf 125354526933016) (lf 3288473613) (lf 3288473613)) (lf 1053944579064422562) (lf 12544200348022960848916) (lf 14020102025499227553852)) (node (node (lf 47830433718291) (lf 123157382692916) (lf 47830433718291) (lf 47830433718291)) (lf 106114751766673) (lf 123709890928797) (lf 3490077)) (node (node (lf 2080595991) (lf 14227767375) (lf 2080595991) (lf 2080595991)) (lf 68723570810925) (lf 129757943210148) (lf 3375445))) (node (node (node (lf 1237127) (lf 11275395112) (lf 1237127) (lf 1237127)) (lf 8412526040113757855906) (lf 5167947789) (lf 69826438291503)) (node (node (lf 1204243) (lf 10469687324) (lf 1204243) (lf 1204243)) (lf 130304007577765) (lf 12617996333166656798742) (lf 14093889002893577273406)) (node (node (lf 84628054144109948558278664) (lf 835638) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 1482805) (lf 69825498701915) (lf 3391789)) (node (node (lf 53328528793625) (lf 14227783764) (lf 53328528793625) (lf 53328528793625)) (lf 105565935485086) (lf 16175145189) (lf 3277151))) (node (node (node (lf 6198790635083801870468) (lf 1105999) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 96218610196643) (lf 778319) (lf 111225344864161882050265136)) (node (node (lf 29138736029701) (lf 116559507521576) (lf 29138736029701) (lf 29138736029701)) (lf 7449468967) (lf 1777817) (lf 3350935)) (node (node (lf 50031738724379) (lf 12483280954) (lf 50031738724379) (lf 50031738724379)) (lf 34638441930791) (lf 53332555735073) (lf 3473719)) (node (node (lf 106113677861009) (lf 138553498501216) (lf 106113677861009) (lf 106113677861009)) (lf 55531042086981) (lf 15906726059) (lf 3424615)))) (node (node (node (node (lf 1597573) (lf 3391859) (lf 1597573) (lf 1597573)) (lf 55528357404707) (lf 15637979273) (lf 139104396091627)) (node (node (lf 1187975) (lf 94568200896536) (lf 1187975) (lf 1187975)) (lf 58826892337187) (lf 5839167571) (lf 8389615723)) (node (node (lf 99516339626117) (lf 131952938975276) (lf 99516339626117) (lf 99516339626117)) (lf 62125695639569) (lf 68725718556701) (lf 3375385)) (node (node (lf 121506572230805) (lf 15033172035) (lf 121506572230805) (lf 121506572230805)) (lf 104466155389082) (lf 55531981545509) (lf 3260743))) (node (node (node (lf 11074117765) (lf 3383707) (lf 11074117765) (lf 11074117765)) (lf 125905692565667) (lf 1925325) (lf 9298240007368016167084)) (node (node (lf 5435957257) (lf 10201579544) (lf 5435957257) (lf 5435957257)) (lf 59926403964965) (lf 121510330671253) (lf 14020102025498287898684)) (node (node (lf 47832446984211) (lf 138550545711156) (lf 47832446984211) (lf 47832446984211)) (lf 132504104607913) (lf 139103053717709) (lf 3178789)) (node (node (lf 6375858207) (lf 15033172047) (lf 6375858207) (lf 6375858207)) (lf 1564735) (lf 57731273252903) (lf 3490133))) (node (node (node (lf 22541129293829) (lf 12080701492) (lf 22541129293829) (lf 22541129293829)) (lf 8412526040113757855876) (lf 15906513101) (lf 131957436268750)) (node (node (lf 82814444134824463330082835) (lf 131951865233436) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8707655931444491223180) (lf 48934106603545) (lf 70927023841377)) (node (node (lf 84628054252200188107194376) (lf 12886425658) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 31339638464533) (lf 69825364451415) (lf 3211569)) (node (node (lf 53328528744465) (lf 131955623329876) (lf 53328528744465) (lf 53328528744465)) (lf 12953567392) (lf 15638241449) (lf 3440993))) (node (node (node (lf 24740957888517) (lf 704519) (lf 24740957888517) (lf 24740957888517)) (lf 22542605918217) (lf 1827023) (lf 132506789224625)) (node (node (lf 46731190509573) (lf 11275124776) (lf 46731190509573) (lf 46731190509573)) (lf 12819243183) (lf 6376087579) (lf 3547567)) (node (node (lf 102814874558611) (lf 1695936) (lf 102814874558611) (lf 102814874558611)) (lf 11437260579666835947558) (lf 106390194929469984315408416) (lf 3359035)) (node (node (lf 8264866511433774596240) (lf 138553766936676) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 14295867589) (lf 62129722712165) (lf 3359083)))) (node (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (lf 55528357437477) (lf 972891882010476680) (lf 139104127639725)) (node (node (lf 1302663) (lf 12886147096) (lf 1302663) (lf 1302663)) (lf 10994736881380318601250) (lf 5839151123) (lf 8523833435)) (node (node (lf 6641530511650192507012) (lf 102266661453876) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106114751783085) (lf 123709890978005) (lf 3490073)) (node (node (lf 990879889489084564) (lf 835651) (lf 990879889489084564) (lf 990879889489084564)) (lf 12550750362) (lf 13134568226422340206628) (lf 3244363))) (node (node (node (lf 13221798021) (lf 3506559) (lf 13221798021) (lf 13221798021)) (lf 125905692598437) (lf 1925315) (lf 9298240007367613317292)) (node (node (lf 10805715085) (lf 10469425180) (lf 10805715085) (lf 10805715085)) (lf 90673421238059478307651620) (lf 120960574849172) (lf 16980476124)) (node (node (lf 86871553228934) (lf 548918) (lf 86871553228934) (lf 86871553228934)) (lf 3691421747) (lf 9298167940976811344076) (lf 3375401)) (node (node (lf 12819095707) (lf 835663) (lf 12819095707) (lf 12819095707)) (lf 69823216705583) (lf 13208337187768711561254) (lf 3424599))) (node (node (node (lf 9740061023700435124228) (lf 12483354682) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 30239724216359) (lf 13758931085) (lf 62129856946257)) (node (node (lf 1220629) (lf 98967321215016) (lf 1220629) (lf 1220629)) (lf 1433647) (lf 15101272277) (lf 3162371)) (node (node (lf 972865490711134356) (lf 13893058618) (lf 972865490711134356) (lf 972865490711134356)) (lf 11363446580124630417428) (lf 122610177917086) (lf 3391797)) (node (node (lf 106113677910173) (lf 15301640278) (lf 106113677910173) (lf 106113677910173)) (lf 1597507) (lf 16175145129) (lf 3375461))) (node (node (node (lf 95118293082253) (lf 15301640199) (lf 95118293082253) (lf 95118293082253)) (lf 89464347826477860678582280) (lf 53331750395921) (lf 1085498367650955440)) (node (node (lf 86321931657363) (lf 98967589650476) (lf 86321931657363) (lf 86321931657363)) (lf 16040452267) (lf 122060556427418) (lf 3227913)) (node (node (lf 981871590655615122) (lf 15302393956) (lf 981871590655615122) (lf 981871590655615122)) (lf 11437260579116744491030) (lf 1013431976714764496) (lf 3277117)) (node (node (lf 2886000675) (lf 1032294) (lf 2886000675) (lf 2886000675)) (lf 15369543813) (lf 68726792478765) (lf 3211631)))) (node (node (node (node (lf 2483101701) (lf 3375485) (lf 2483101701) (lf 2483101701)) (lf 29140078338053) (lf 1044953874766004360) (lf 139104396091597)) (node (node (lf 1695919) (lf 13892780056) (lf 1695919) (lf 1695919)) (lf 102816082649251) (lf 51132995510293) (lf 68727732019261)) (node (node (lf 7822230220957885309060) (lf 12080242740) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 132504104607919) (lf 121510733455517) (lf 3277083)) (node (node (lf 1302559) (lf 16912449603) (lf 1302559) (lf 1302559)) (lf 33539064438813) (lf 130307766132901) (lf 3178833))) (node (node (node (lf 188423) (lf 10201653272) (lf 188423) (lf 188423)) (lf 99517413499013) (lf 6241787981) (lf 69826572574823)) (node (node (lf 11879587985) (lf 13087506460) (lf 11879587985) (lf 11879587985)) (lf 130304007577771) (lf 52232641372183) (lf 69827243663423)) (node (node (lf 31337759301653) (lf 14227767350) (lf 31337759301653) (lf 31337759301653)) (lf 3959873587) (lf 9298154428528259072156) (lf 3195179)) (node (node (lf 8191210140627843104918) (lf 16912449615) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11732412989545260630046) (lf 62129454243941) (lf 3359067))) (node (node (node (lf 92919001391241) (lf 1105987) (lf 92919001391241) (lf 92919001391241)) (lf 56628540203047) (lf 8707854109071898083468) (lf 70926084186161)) (node (node (lf 46732801122323) (lf 11274838056) (lf 46732801122323) (lf 46732801122323)) (lf 3154468903) (lf 14564368537) (lf 3252619)) (node (node (lf 1269787) (lf 125356808634426) (lf 1269787) (lf 1269787)) (lf 1482900) (lf 53332690051105) (lf 3522869)) (node (node (lf 106113677893785) (lf 1032278) (lf 106113677893785) (lf 106113677893785)) (lf 811075) (lf 7449960491) (lf 3506533))) (node (node (node (lf 918820095555379332) (lf 16107044871) (lf 918820095555379332) (lf 918820095555379332)) (lf 1044931881915957412) (lf 12396716465226540220432) (lf 1007667)) (node (node (lf 117108525670547) (lf 11543273516) (lf 117108525670547) (lf 117108525670547)) (lf 8781505959783715651750) (lf 68725718605909) (lf 3244303)) (node (node (lf 51129237069845) (lf 1572990) (lf 51129237069845) (lf 51129237069845)) (lf 31339638497305) (lf 1013431976446263456) (lf 3350935)) (node (lf 11476967587) (lf 8412670172895966150788) (lf 68727060930637) (lf 3375473))))) (node (node (node (node (node (lf 1106053) (lf 3506545) (lf 1106053) (lf 1106053)) (lf 29139809902627) (lf 15638077637) (lf 59930162339885)) (node (node (lf 647199) (lf 1106046) (lf 647199) (lf 647199)) (lf 1400875) (lf 16174948497) (lf 1908953)) (node (node (lf 99516071190661) (lf 123156845821996) (lf 99516071190661) (lf 99516071190661)) (lf 26941055115281) (lf 68725987057741) (lf 3490067)) (node (node (lf 88521223397517) (lf 14228676692) (lf 88521223397517) (lf 88521223397517)) (lf 94905178124558541550665754) (lf 7181492323) (lf 3342661))) (node (node (node (lf 11074084997) (lf 3506557) (lf 11074084997) (lf 11074084997)) (lf 99517145063587) (lf 1695949) (lf 130307497500845)) (node (node (lf 5435957261) (lf 10201382936) (lf 5435957261) (lf 5435957261)) (lf 1417261) (lf 12544200349672429617172) (lf 14020102025499227422780)) (node (node (lf 30238650343447) (lf 125356405981236) (lf 30238650343447) (lf 30238650343447)) (lf 132504104607917) (lf 139103322218701) (lf 3522845)) (node (node (lf 4228112411) (lf 14228774996) (lf 4228112411) (lf 4228112411)) (lf 68723570810909) (lf 127558718357668) (lf 3391829))) (node (node (node (lf 1368199) (lf 11543085063) (lf 1368199) (lf 1368199)) (lf 8412490009117514285188) (lf 7315628109) (lf 110620845065368920025317422)) (node (node (lf 1543675923) (lf 123155772080156) (lf 1543675923) (lf 1543675923)) (lf 130303739076749) (lf 12617996332616565440534) (lf 14093889002892771967038)) (node (node (lf 84628054252200188107210772) (lf 16107044918) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 33538661834789) (lf 69825498701911) (lf 3457325)) (node (node (lf 18143888220177) (lf 123159530176596) (lf 18143888220177) (lf 18143888220177)) (lf 105015844126878) (lf 16175145189) (lf 3318163))) (node (node (node (lf 1155085) (lf 1695879) (lf 1155085) (lf 1155085)) (lf 92370185240710) (lf 909391) (lf 111225898279995991998988336)) (node (node (lf 46730922074117) (lf 11274993704) (lf 46730922074117) (lf 46730922074117)) (lf 7449600047) (lf 1794139) (lf 3449251)) (node (node (lf 10404368998033204142098) (lf 1572931) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638441930775) (lf 106390194929471084095537232) (lf 3506487)) (node (node (lf 123705863905425) (lf 15033417824) (lf 123705863905425) (lf 123705863905425)) (lf 55531042021381) (lf 16040943787) (lf 3457383)))) (node (node (node (node (lf 1204359) (lf 3424627) (lf 1204359) (lf 1204359)) (lf 55528894275619) (lf 14564335753) (lf 132507057873069)) (node (node (lf 1302673) (lf 98966247473176) (lf 1302673) (lf 1302673)) (lf 58827831877675) (lf 6107603027) (lf 8389615707)) (node (node (lf 117108525670533) (lf 138550008840236) (lf 117108525670533) (lf 117108525670533)) (lf 11215841098488869093392) (lf 68725718491165) (lf 3408153)) (node (node (lf 121506840682645) (lf 15033983072) (lf 121506840682645) (lf 121506840682645)) (lf 12752216234) (lf 57731139018789) (lf 3342663))) (node (node (node (lf 13221601413) (lf 3408255) (lf 13221601413) (lf 13221601413)) (lf 125906229436579) (lf 1794255) (lf 8855504637150434525356)) (node (node (lf 5436088337) (lf 92369446043676) (lf 5436088337) (lf 5436088337)) (lf 33538393350181) (lf 120960776315076) (lf 16980476124)) (node (node (lf 47832447049751) (lf 12080627764) (lf 47832447049751) (lf 47832447049751)) (lf 132503030800529) (lf 121510330736797) (lf 3211559)) (node (node (lf 10805829787) (lf 15034081376) (lf 10805829787) (lf 10805829787)) (lf 34638576148527) (lf 61029808365639) (lf 3539285))) (node (node (node (lf 22541666164741) (lf 442375) (lf 22541666164741) (lf 22541666164741)) (lf 1368103) (lf 14027432077) (lf 131957436039342)) (node (node (lf 10134659219) (lf 138548935098396) (lf 10134659219) (lf 10134659219)) (lf 1062946280693907596) (lf 53332287348761) (lf 70927023743073)) (node (node (lf 88520954912905) (lf 12482797626) (lf 88520954912905) (lf 88520954912905)) (lf 33538661720085) (lf 69825364418591) (lf 3309873)) (node (node (lf 10625473221738958618640) (lf 138552693194836) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 106115624206496) (lf 15638241449) (lf 3490145))) (node (node (node (lf 42334217805837) (lf 1106006) (lf 42334217805837) (lf 42334217805837)) (lf 89464347826477860678582308) (lf 1958095) (lf 1085498367919587536)) (node (node (lf 46732801187861) (lf 131952670539816) (lf 46732801187861) (lf 46732801187861)) (lf 16040468655) (lf 104576584825608357357961242) (lf 3383707)) (node (node (lf 120409073885339) (lf 14228652116) (lf 120409073885339) (lf 120409073885339)) (lf 11437260579666835947542) (lf 123710025212065) (lf 3391803)) (node (node (lf 1335331) (lf 15301853284) (lf 1335331) (lf 1335331)) (lf 15369609413) (lf 68727060930667) (lf 3391851)))) (node (node (node (node (lf 1597603) (lf 3449251) (lf 1597603) (lf 1597603)) (lf 29139809902597) (lf 1044949476048404616) (lf 139104396091621)) (node (node (lf 1433735) (lf 10201096216) (lf 1433735) (lf 1433735)) (lf 102816082665643) (lf 1744981) (lf 8523833403)) (node (node (lf 7822122132367603810436) (lf 12886376500) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 132503030849709) (lf 139103322218715) (lf 3522841)) (node (node (lf 990879889489084556) (lf 1597542) (lf 990879889489084556) (lf 990879889489084556)) (lf 33539064504365) (lf 13134550210374361710628) (lf 3260747))) (node (node (node (lf 7231862348606289805445) (lf 3539327) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 99517145063557) (lf 1925339) (lf 1957999)) (node (node (lf 10805715081) (lf 102265050841116) (lf 10805715081) (lf 10805715081)) (lf 90673421238059478307602444) (lf 990910679573102740) (lf 16980476124)) (node (node (lf 1253401) (lf 1597494) (lf 1253401) (lf 1253401)) (lf 3959857203) (lf 8265136760400524181660) (lf 3408169)) (node (node (lf 12819095703) (lf 1695846) (lf 12819095703) (lf 12819095703)) (lf 69823216705567) (lf 13208364209916567142438) (lf 3473751))) (node (node (node (lf 92919001325701) (lf 1572871) (lf 92919001325701) (lf 92919001325701)) (lf 56628003282983) (lf 15906611405) (lf 62129856946225)) (node (node (lf 29138736029715) (lf 11274731560) (lf 29138736029715) (lf 29138736029715)) (lf 3288719399) (lf 123709622493337) (lf 3187075)) (node (node (lf 972861642219094152) (lf 116560715481146) (lf 972861642219094152) (lf 972861642219094152)) (lf 11363464594523139899412) (lf 1843297) (lf 3424565)) (node (node (lf 106113677910169) (lf 835670) (lf 106113677910169) (lf 106113677910169)) (lf 565315) (lf 1908905) (lf 3391845))) (node (node (node (lf 95118293049477) (lf 15301927012) (lf 95118293049477) (lf 95118293049477)) (lf 89464347826477860678565896) (lf 62127843418129) (lf 1085497268139327664)) (node (node (lf 99516071190675) (lf 11543167020) (lf 99516071190675) (lf 99516071190675)) (lf 12819226791) (lf 1810525) (lf 3326217)) (node (node (lf 981886983952621714) (lf 1572966) (lf 981886983952621714) (lf 981886983952621714)) (lf 31339772813353) (lf 8302034753247350751392) (lf 3244351)) (node (node (lf 6644097059) (lf 138554572243056) (lf 6644097059) (lf 6644097059)) (lf 125908377247941) (lf 68727060930661) (lf 3285391)))) (node (node (node (node (lf 4630585349) (lf 3391869) (lf 4630585349) (lf 4630585349)) (lf 55528894341157) (lf 647245) (lf 139104396091565)) (node (node (lf 927837191354318982) (lf 116558433779736) (lf 927837191354318982) (lf 927837191354318982)) (lf 129205167055019) (lf 12544200349672429731908) (lf 68727731888189)) (node (node (lf 1237015) (lf 13893009460) (lf 1237015) (lf 1237015)) (lf 106114751766697) (lf 139103053766813) (lf 3326235)) (node (node (lf 2214846491) (lf 16913031292) (lf 2214846491) (lf 2214846491)) (lf 68723570860077) (lf 128108474179749) (lf 3211601))) (node (node (node (lf 319495) (lf 10469212167) (lf 319495) (lf 319495)) (lf 125906229502117) (lf 5436448781) (lf 62129856897071)) (node (node (lf 14027071633) (lf 10469629980) (lf 14027071633) (lf 14027071633)) (lf 130303739125925) (lf 12617996333166656897094) (lf 69826438225983)) (node (node (lf 31338296188951) (lf 704566) (lf 31338296188951) (lf 31338296188951)) (lf 3691405347) (lf 9298167940976408625308) (lf 3244331)) (node (node (lf 1318945) (lf 16913129596) (lf 1318945) (lf 1318945)) (lf 11732696719070832476190) (lf 57731273498665) (lf 3490139))) (node (node (node (lf 10268844169) (lf 1597575) (lf 10268844169) (lf 10268844169)) (lf 88858040197222780681601030) (lf 1695823) (lf 62129722499121)) (node (node (lf 15944596496389) (lf 13087604776) (lf 15944596496389) (lf 15944596496389)) (lf 4228243499) (lf 1843417) (lf 3285391)) (node (node (lf 32437673631771) (lf 12483084346) (lf 32437673631771) (lf 32437673631771)) (lf 12148048020) (lf 53332690018385) (lf 3359031)) (node (node (lf 123705863938201) (lf 125359358771296) (lf 123705863938201) (lf 123705863938201)) (lf 1614019) (lf 7181459499) (lf 3539301))) (node (node (node (lf 918828891648401540) (lf 16107233392) (lf 918828891648401540) (lf 918828891648401540)) (lf 8560081976655523119240) (lf 15101206733) (lf 811091)) (node (node (lf 117110136283283) (lf 13087637548) (lf 117110136283283) (lf 117110136283283)) (lf 1450033) (lf 68725718605853) (lf 3260687)) (node (node (lf 51129237069837) (lf 647235) (lf 51129237069837) (lf 51129237069837)) (lf 1405154423310975000) (lf 1013430876934635680) (lf 3547567)) (node (lf 11476983971) (lf 1630279) (lf 68727060930605) (lf 3408241))))) (node (node (node (node (node (lf 1204357) (lf 3539313) (lf 1204357) (lf 1204357)) (lf 55528088969251) (lf 14027366537) (lf 110016824881924623630434348)) (node (node (lf 647215) (lf 85772107743256) (lf 647215) (lf 647215)) (lf 32438747504683) (lf 132506252353681) (lf 1900760)) (node (node (lf 117108257235077) (lf 125355869110316) (lf 117108257235077) (lf 117108257235077)) (lf 62125695672361) (lf 68725987057693) (lf 3178773)) (node (node (lf 121506840682651) (lf 704579) (lf 121506840682651) (lf 121506840682651)) (lf 94905178115550791936065562) (lf 6913024035) (lf 3211591))) (node (node (node (lf 13221568645) (lf 3539325) (lf 13221568645) (lf 13221568645)) (lf 125905424130211) (lf 1679555) (lf 139104127393965)) (node (node (lf 2214731785) (lf 131951596797976) (lf 2214731785) (lf 2214731785)) (lf 26941055131685) (lf 121510599237781) (lf 114852675792889672121417788)) (node (node (lf 47830836387863) (lf 12080431156) (lf 47830836387863) (lf 47830836387863)) (lf 132503030833297) (lf 123709890863261) (lf 3178785)) (node (node (lf 6375596059) (lf 704591) (lf 6375596059) (lf 6375596059)) (lf 68723570745373) (lf 1062977070777794724) (lf 3424597))) (node (node (node (lf 1630343) (lf 11543830572) (lf 1630343) (lf 1630343)) (lf 8412526037914533249156) (lf 14027432133) (lf 110621361578709332567638062)) (node (node (lf 1812111379) (lf 125354795368476) (lf 1812111379) (lf 1812111379)) (lf 792728653582860428) (lf 1777753) (lf 14093884496544365527102)) (node (node (lf 84628054252196339615170568) (lf 16912449590) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 29140480991253) (lf 53332690001951) (lf 3522861)) (node (node (lf 53328528777241) (lf 125358553464916) (lf 53328528777241) (lf 53328528777241)) (lf 106115624206496) (lf 132506789388457) (lf 3375457))) (node (node (node (lf 24740957921293) (lf 14227767303) (lf 24740957921293) (lf 24740957921293)) (lf 95668720124038) (lf 1712335) (lf 111225898279995991730552880)) (node (node (lf 46732801155093) (lf 123156577386536) (lf 46732801155093) (lf 46732801155093)) (lf 11879702699) (lf 6376104027) (lf 3482023)) (node (node (lf 10404369013426501148690) (lf 1597632) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 34638307680279) (lf 106390194929471084095537184) (lf 3522871)) (node (node (lf 123708011454617) (lf 15301656676) (lf 123708011454617) (lf 123708011454617)) (lf 11953868503918561476612) (lf 130857723322538) (lf 3506535)))) (node (node (node (node (lf 1335431) (lf 3473779) (lf 1335431) (lf 1335431)) (lf 29140078370853) (lf 15638077577) (lf 139104127639781)) (node (node (lf 1433745) (lf 10200989720) (lf 1433745) (lf 1433745)) (lf 10994520702001000833058) (lf 5704933395) (lf 8389615675)) (node (node (lf 117110136348821) (lf 11543756844) (lf 117110136348821) (lf 117110136348821)) (lf 11216124826914795126800) (lf 105180088500219139439820828) (lf 3424537)) (node (node (lf 121506840682637) (lf 15301640259) (lf 121506840682637) (lf 121506840682637)) (lf 12752216218) (lf 59930162274341) (lf 3162443))) (node (node (node (lf 11074183301) (lf 3441023) (lf 11074183301) (lf 11074183301)) (lf 99517413531813) (lf 1925327) (lf 9298240007368015970476)) (node (node (lf 5436219409) (lf 94568469331996) (lf 5436219409) (lf 5436219409)) (lf 59927477755949) (lf 120960776315028) (lf 2072812)) (node (node (lf 84023517546408279781031942) (lf 12482723894) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 132504104607889) (lf 139103053717661) (lf 3227943)) (node (node (lf 12819112095) (lf 15301640271) (lf 12819112095) (lf 12819112095)) (lf 34638576148511) (lf 13208364209916567371846) (lf 3359063))) (node (node (node (lf 22541666230281) (lf 1105974) (lf 22541666230281) (lf 22541666230281)) (lf 30239321546787) (lf 14832738501) (lf 131407344681134)) (node (node (lf 10403094675) (lf 10470015004) (lf 10403094675) (lf 10403094675)) (lf 1062944631225090188) (lf 53332287332377) (lf 70926889525345)) (node (node (lf 119307280490633) (lf 13087752250) (lf 119307280490633) (lf 119307280490633)) (lf 11363464596172608782372) (lf 105784551419033653416149022) (lf 3326257)) (node (node (lf 10625756950164884652048) (lf 14228111444) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 106115624206496) (lf 1974505) (lf 3514795))) (node (node (node (lf 86321394720901) (lf 15033171975) (lf 86321394720901) (lf 86321394720901)) (lf 89464347790445215167578120) (lf 1712209) (lf 1085498367919587504)) (node (node (lf 46732801122309) (lf 138549740404776) (lf 46732801122309) (lf 46732801122309)) (lf 11745452199) (lf 14967087323) (lf 3178761)) (node (node (lf 120409073868947) (lf 1572950) (lf 120409073868947) (lf 120409073868947)) (lf 11437233557518980268054) (lf 123709890961569) (lf 3522875)) (node (node (lf 2617548835) (lf 16107044966) (lf 2617548835) (lf 2617548835)) (lf 15369674949) (lf 68726792478821) (lf 3457387)))) (node (node (node (node (lf 873787397950718084) (lf 3187075) (lf 873787397950718084) (lf 873787397950718084)) (lf 55528894308389) (lf 1044953874094915720) (lf 132507057823949)) (node (node (lf 1433759) (lf 13087473688) (lf 1433759) (lf 1433759)) (lf 102815948431523) (lf 51132995625029) (lf 8255135803)) (node (node (lf 7822230220957885309074) (lf 12080144436) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 106114751783081) (lf 123709890977949) (lf 3195163)) (node (node (lf 990878240020267148) (lf 16107044931) (lf 990878240020267148) (lf 990878240020267148)) (lf 33539064504349) (lf 13134568224772871192612) (lf 3293515))) (node (node (node (lf 1105927) (lf 3342721) (lf 1105927) (lf 1105927)) (lf 125906229469349) (lf 1053962173398220994) (lf 62129856929895)) (node (node (lf 11879456905) (lf 12886179868) (lf 11879456905) (lf 11879456905)) (lf 97318390292645) (lf 48934106488855) (lf 70927023726655)) (node (node (lf 18143619768341) (lf 647222) (lf 18143619768341) (lf 18143619768341)) (lf 3557187619) (lf 9298167940976811344028) (lf 3457321)) (node (node (lf 14966579351) (lf 16107044943) (lf 14966579351) (lf 14966579351)) (lf 69823216672815) (lf 13208364209366475784230) (lf 3490135))) (node (node (node (lf 10268778629) (lf 1572999) (lf 10268778629) (lf 10268778629)) (lf 56628540153895) (lf 14832738445) (lf 70926084202545)) (node (node (lf 46730922074131) (lf 102265856147496) (lf 46730922074131) (lf 46730922074131)) (lf 4228259887) (lf 1777877) (lf 3195139)) (node (node (lf 972865490711134344) (lf 12482953274) (lf 972865490711134344) (lf 972865490711134344)) (lf 11363464596172608667668) (lf 53332690051161) (lf 3473717)) (node (node (lf 123708011454623) (lf 16107044950) (lf 123708011454623) (lf 123708011454623)) (lf 581699) (lf 7449976939) (lf 3424613))) (node (node (node (lf 112711552966797) (lf 835591) (lf 112711552966797) (lf 112711552966797)) (lf 128104984289445) (lf 62128917192721) (lf 1007715)) (node (node (lf 117108257235091) (lf 102266124582956) (lf 117108257235091) (lf 117108257235091)) (lf 16040452263) (lf 53332555817045) (lf 3162383)) (node (node (lf 1286173) (lf 16107700336) (lf 1286173) (lf 1286173)) (lf 31339772813337) (lf 1013431976714764448) (lf 3277119)) (node (node (lf 6644129827) (lf 16107159664) (lf 6644129827) (lf 6644129827)) (lf 117111747289221) (lf 62129722662989) (lf 3309935)))) (node (node (node (node (lf 2483200005) (lf 3416479) (lf 2483200005) (lf 2483200005)) (lf 55528894275589) (lf 745551) (lf 132507057627309)) (node (node (lf 1187857) (lf 10201251864) (lf 1187857) (lf 1187857)) (lf 129205167022243) (lf 12544200349672429731860) (lf 70926889361469)) (node (node (lf 17044108140563) (lf 116560312827956) (lf 17044108140563) (lf 17044108140563)) (lf 97318390276241) (lf 123709890928845) (lf 3440925)) (node (node (lf 4228128799) (lf 1032259) (lf 4228128799) (lf 4228128799)) (lf 68723570860061) (lf 130307497435301) (lf 3244369))) (node (node (node (lf 581639) (lf 10470088732) (lf 581639) (lf 581639)) (lf 125905692565637) (lf 6241755205) (lf 69826572574767)) (node (node (lf 14027202705) (lf 13892812828) (lf 14027202705) (lf 14027202705)) (lf 130303739125901) (lf 12617996333166656897046) (lf 14093889002893577404510)) (node (node (lf 31338296188949) (lf 15033172022) (lf 31338296188949) (lf 31338296188949)) (lf 3691405331) (lf 1826911) (lf 3309867)) (node (node (lf 18144022470681) (lf 1032271) (lf 18144022470681) (lf 18144022470681)) (lf 106115691405487) (lf 62129454243881) (lf 3277149))) (node (node (node (lf 11342585993) (lf 647175) (lf 11342585993) (lf 11342585993)) (lf 88859811084653856798556166) (lf 663631) (lf 111225898279995991999184976)) (node (node (lf 29139004497941) (lf 11274936360) (lf 29139004497941) (lf 29139004497941)) (lf 7449468971) (lf 15101272217) (lf 3293443)) (node (node (lf 32437539397651) (lf 131953878499386) (lf 32437539397651) (lf 32437539397651)) (lf 12148048020) (lf 53332689952801) (lf 3408183)) (node (node (lf 106113677893777) (lf 15033221216) (lf 106113677893777) (lf 106113677893777)) (lf 1630403) (lf 109412288176133265261609002) (lf 3359079))) (node (node (node (lf 647185) (lf 16912449543) (lf 647185) (lf 647185)) (lf 1044928033423917192) (lf 16174948557) (lf 811059)) (node (node (lf 86321931657349) (lf 13892943916) (lf 86321931657349) (lf 86321931657349)) (lf 26941189365801) (lf 53332555767885) (lf 3293455)) (node (node (lf 85837127663781805736280084) (lf 1597519) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1531963) (lf 6913040483) (lf 3178821)) (node (lf 93469629776035) (lf 12027664488512300269574) (lf 62129722466349) (lf 3441009))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe641aa44918922150425e41d980e607640cc46d3902e1b4c001478390261e0a379c8130de5106e27185d500c2106a5d3c129038e12fc55cc5670f672ae43d94ba58c361ab25d1c0b5004605340314ba1863a0f225cfc351173b293c24f4b9b8ba21a1a5ccc68f172f141c35247998f32108a528c35114a605023a9c4cf01ce14040a58a510ea52d5e2bf85bd16762d5c2c94b9582962e4e529835097230ccc1b74b8f8a5e12ba5c6cb83163e1a92577c39915dd2e2e33d867f0d522e263ec8592970f138c2ea8061082d2e162c2858714192e0e280849e9703173c5744b7f8cf2127a5bec3330fe92dee092812114312de610b8a2986660d4a3d2c39914511d4e3a987a516ef0d4c564c681093d1cde564873696eb1aa45b9cb1f093d2dc63518a6d0cd12dbe094836c96db0f041c5c16907152dae2e585a496d30c8c189809c8e930c343a4808896cf071c2b54ae78d421f6657387d88e2b17d4351470f902a1c3a375c6eb0e291be637c808896cb15fc2d74a05821e0d6a376c6ed02522812373c6e70e6d2d8e044879b102e1bda5b0c2f907912d7e1d583ca96bb08dc1ac47938f26108a5adc73710061c425acca510f492d5e3ea873496ab156c0a24b4981a22d225a9c57f0bf2164a5a8c5950cfa12825a7c0e709412d3631386b48423084413a47958f7e1b7621186dd0f292d2e03b82d08547094c1d6836a83fb0bbc0fe82a2969306c40ba47138f9e1c4a5a3c3f30b491b963aa87570dca1b9c41087d90d5219dc2c94b4585320b3a5a1c25706d52c1634786c907622c143514b41807600f41b74b3f8d12151428086c316061a9259ec5930cee1a8a59dc5bd04ae09b23d7c0e706ad092e41587ae8487090c004824a8feb0e8c1a74777819e13c40b946fd8dfa1fd43bb4b398b9608e413f470781760272078c00301e21b4c40b8706966f287c40d43198632027259ac10709611e3e197831b01391b5636a878f08452cce31d85450d892cc62bf8592965f1a243514b2d866a0e641aa8b2b945a1a8a594c81510412c9e24584be964b1a541c14b238cf61b0a590ca15069d07760ed81dd12e12c7e41087a7902a1e9a587c31d161d2c761d8836c963719ec3524b1986560a0a58bc63b0cbd1c8e3c884228dd31ba43914b15925e0e5447a4b138eb60d52588c9730c2a25da587c22304f12c3614b83928dc71b8c3cc4ad3877e2b4a585c5450d852c260d68afb871e0e4c0d78afa960f0c4404e4b058d862c0e414881a96030a040fc828295071b3c280856a8fbf2a0c3ef4aff949e128257eca4f06a92bee178809c95f3188c2d14af784520d6257ac4e10d0d2bce563841708320fb4244478b8fea1e2a578c6890c061a8a577c68f0d492b7656e8aba95db2b9444e4aeb91422ba626e8686958b0ad456286a295cf200c4114ae589ae1a1a571c3ef0b492b86229807a95bf098c13c4add8832105c1f5848895b7005c56cc3dd07be105a56bca150b292b5616382c908b201ea569c3c101392b463ec88030f512b3e3918acd8f9e2092565c2eb035e0272564c6e70ead2b1e233846908311c963758724958b208c3a2c8030e892b0e18b809c95831ff43eac81f0fa92afe11283588e430e9c301850b0e420ad255ec61d0d5d2aee20c8417088e0fea55cc6e50f952ade24584a0956b138c54b472183021d14401872095670e9428586a88e2f206438b4743903e1d0a558c5d5154929be53787a4955f03d41ad4aad955a0c741908976955b23e4195890a95570c7411782789553188c3574aa789b203dc0aa473b90321cea552c4e30d0d2a8e26b8aa18baa1a1a4c2c985002d2a7e26d8a96953b136c5464a9b87de168254cc869134a02723ebc8150fad253e4a78853002d2a5e2e4868689bf137c0f38156952b0cac3374a9386560a02548c10909b20552547c32b0ce52a362e5868695171afc544c8290f8d2a1e50f8732950b04241ad4a8390561fea540c3b10d8529fe0a2875d8eba20ac3854a7d8c7a18dc53dc08908461be440c879094f310d429c4a7787c212c2539c4d314e529d629786b094e7148425747cd8f9e1f322cec59d096129c62b3881d903a29be40f87c894db289c3fe4a6b8cc21afc534c8290ff5299e07e835a8fc720543f147678dd61d9a532c5cb0b45298e3e98829905620a2530c5450acd297e4178761902a1d8252ec82f14b720543d94a598bd211bc331475b8dd61d6a52bc36f0b56130252ac14714a71d4c528c81f0e19293e5158758949b03dc2574a4b8a161a92404c8090d051bbe04480530dee205c3774a49821e0d7a523c5b10cfe0dba522c78d0e03022437187009487141c2b34a41841e0d3a51fc3a3147b08741a74a3b83fa099a51cc1d703d2027251bc3e1094128d630c823d0b4528ce069835a9463085c1a74a2f866a1aa41a88a2d94162082515c6e90f5528a619a8350944f207c40e4a258afe084c12b85930b62288e3e98a2190561f7a50fc82b0eb9287600380110489286e0c0817f00d6057c0ae8a198006022436b88190df11b6e00186d98db61b6250bc593142b1d5c509c8030fb128461998350941f207c3d24a0d8006108c36c88130f25282e372875494131a3c3514a0782da0e4a502c75d06d9280e40f87528e931bdc40b8748940308bc1ac44338866005a4ffc129099a13024fec25b0c7a16c24fdc3ef0959) (ReplayFast.packedGroup 6 0x2c3c5aa849e9857170c3374c1b93f225841d88695067630ac4f18c1b0ec220bc361854513b1306e1bc8c1a98570ec434a84dd0aee14fc4ec86c314ba2c3a56ec3d115ba0f2a5edc00b17b530a623e8352984f150c2a48a7a984b013c0e5814a984711dc53d4c21809a09c260fc48f0242032a182c30500ce0ad260ec8ff1216186c6004c1b96862dbc4ea4c018016300260cc0131001305e247849e982b0054009800b101d304e00a801300162042608c6c3181f15144b74c0d84a618fc1b58a5f0d81302e0738350981303e41ad4c0788e229ea602c5db1807000c39f82909803004c00a87ec97ff08041ac4bf996862a1c1364bb587620cec1bc8bb514752f6e00a8013129d2f2e00a801310052ed6596836a90d300544344b2d84a62cb25a9c28714312cb61278b7a961317e45124af384262d4a56ec2eb15b30f144d0c08d066106c646f88db143103460d880d10265267603982c69333262c4d5886f1431265618e83c693230fe4019862905a126365fc801293130c8c24180c0930b0ccc45d898186a211f6501875e88b70fac23e851f08b525fe19b83390db5259e22a8451096524d6438838e92330c4c191838b95a60e2c04e48fd89e20e4a46ec13302a122ee199836c912f0ccc1b5487182de10c2434c013103d21961ee84b28e5700b403d42218da61b6c39587930c02088242ec2cd058e183430c80150016091a42cc96b0532002c4b582970532004c408484795e62b6241fc68f165920ae0498b08802f21f400b481990e2206240bc881102d205641d88149027213c409481190ae2042407c84b101d207e4348984901b21b4406480b90f2202a401c83f1005200643a88008fe322143f847ef90861fba3f6c8470fd910de43284368f8b218c3e2477b806e1dea1e9c85b07a50bbe02282ee87bf11a41ef47cf90ca1f3a200c46108010ffe23083fe88030f5c20043ff87ae0ffa21bc85d086d005600a84368017002c21b4013802610da00bc999002d20664c68016902f267400b4815912e005a409c935002d20464b38016901f246400b480d9312005a405c995002d200e45d80169003264400b47f19342005a3f7c8dd002d1fb647e80168f9f260400b47c592fe005a3bdc859002d10c6218801687a70f4c00b4427884e005a1eec3dd002d1b863bd86e08ef31dec3bc474f8ef61d3a38ec77b0e391bd63bd86f488471f1421140898f8a0222001c7c500051cbe409872e8e13204c384478990261e22391c8190e451b5e40c86d68f0320643f8477d90321e023b8c8190ee11bde40b86f68e731df439c47478efa1d1a3ddc8150f751e5e40f87968e07207c381476d903e1db237fc7cf0dfd1bee3e786fa8f6f1f3c3db470590061c123f5c80310011f9640187e48bbf20ac2ef44ed905613b2065c82b01951a0e40786828f7b204434147bb901a1a0a3cbc80b0d05177e3f585de8e0b1fbc2ef47038fda177a276c7bb09d91bfe3de84ec88471e5c21140cb8e06032a37dc7050195022637f80888def1bdc04446df8df60222001c6df00051b86370800294370e6c50d4ad995b22b72566cacd17692dee01d8b7a97530c8c5e5474188ca1d025c2c3db17092c2604c8b0895772b6455d4a258b7a2892377c0390ddd2c3e2658b0e96671b345994b3f8d962cfa5a2c5d317512c763098b4494770cec58e4261807a098212ec03d04b9097e01e825e8c8f1194323447b88be11ea1f4c3d507d1191623286448a9f118c2a7455188c615421f3c3d507cd014e01c805280a300e40284401807e10021ffc03f07fd11e622f8478825f00ec097464d88ce2f6a031c04100c5122623384888267010c09942ef85de28ea133c04504cd192e236864a8aa711b4326440388d6154a1efc3df0805193e236864e84cb01141324131808604c25d1c04117451dde0c5877697fb18ec5fdc57f0b612ca65bf86a4961f122c09484be9597142c59448098d82198418186bf0cc206ac18586fd8dfa0eea36bc6d700051fce02d8b0e8edf1df43b7476b90561daa3c8c0bb15950c9e4158808862b0c9c18a809c8e330a5c1c646d982ca000c36c87188e83108c322879110321fca1c4c389058d1b8e21186e30e812b26564835088af115422b82cc96e72dcc3524bf985320e325fbc889042e228a5fac21713d1121e19784870ce12fce1d2839911692fc60b9838e97df2f641644bed863a0f425f5c54d0a9629ea393c7270111073604481cd0e4f1bdc40b872697d308cc2d34be7811e02341e24b29874a03b45944be588d6119c2bd4be384ae18ec2da4be18d121a925efc30306162f761de86fd8dfa02225edc44909112f662f486a097af11542994bd586662d0a5e9c4f1071d2f464ac8bcf92c615144ab4bcd8d120ccc5944bcb83d20f425e1c6890d852ed65da8bc287f70f741fd4bc9837a0f325e3c3530e6f1cdc13644998cfa12642ca4bc58916127a5ddc3fd17751d563448754978719cc33a84550bc210da5e0c1db03ce14da5dfc44f089210425dec0ff02b12eee1f084109773087410788e8976f0ccc5204bb587ba0f7c2084ac386522b0a5d9c0d306a12b3623684670ce51eae3d58acd0d55130624584c09763180c2fe89e8975f0124138453d8b8a168229bc53d085214da594c3510eab1d5459486a4975b08e42d14bab84460a5c1634ba9865a017c1404541866a)) (q (ReplayFast.packedGroup 6 0x2f6c47b8d0912b624bc4b1895d0baa2e0446b895f0c762c225edc9530d62149428a8bdb0d5d35de199825706ea2f1a6bac52109a6079c2be8687080a12b26b9ca2b0ec935c607389849adf1644568849c97b7184c5ed4c6581ce31926b6c5d112bd35ae24f8d6996b205126b3c5c912b51a9e35786b10c261a9a6b2c22d06b1358e26d86869ac312fc62681449abf16fc12b863b06de34d42d84d5d898e1a1a6adc22d15c51a9e4a985190d4d35660e381449aaf18543574d55889e169a6a9ca5f1865354629086b09a9f09d45ad81489a9b31a46904d4b845608fc2194d4987de351e26b84b08d4f14ac5ed46658d4e29b43324d45925e1a3c4a34d438f0e0ffa6a0c21f06a52bfe00d801d15fd34e60b5838e9a0f2dbc196cd07161d0c66196831898f331e469c4d37805e045263ccd3718f134fe36b8cb49a6f34dc4f84c6586f6085c632867f0cfa2bfe57f83529a6f173c4fa8d3701c216e42bf84dd128e095c69f85b10c7627e269fcd3d0fd21f843f386eb141e1edc4ec84cb025233f4587814509ea14fc0de85769a7b0de44a34d3b87fe1e243c94c65842e3192522c5b10b5e09545224cbf84ae1e8c3d68a210dd627f42d98145197e04a40928a45948a0ffa69bc9e3128e34e41bc850301c234dc26787ad0dd6071c0a2812913b134e62ea88ee9a6f33f44ec4d358fca1d8a06ec04d01ba052a676c5f119d934ce10983070bf22d5a698c33d067e1b5a3bec3e70efa1bc255cc4cf15722c3a534c6bf14d2197a697cb2f1a5b29b43304d2b8e1e1f2a694ccb106b5349e19283cc9a4b34543018d239426208c3514d218a8a1afa68fc6a314da197a68ec5f5042e1a8c516834e9a370de467d4cf9873233e468cca2d15dd345e19283d09a2b180c6294d1390421e9c2808d11946633f2687c4a11a1b2d640a34d0b890213742be471d870a03241c183850bb2059438e87989a1317245744d078f6e1d92545ca8b0ac9341624584cb0a021a8440d8821104a092c3d387cd093e04dc073892c9a0722bc60487ec99df23240858cee9a0322cc0858812956f132c55b4cf1899e140467886a099ff0de44984cfd89962f12541c4cf08ee072c5414a7d8cd2198423b847114f904de280848b0a8a2e0c25f81370acd33ee1d8833b1886297c5b74cf986f632da67bc7a70fae16642c882010cfa0d8406984a099eb133c5c14cf386760ec45a18a5f187d13b60b184ec99e320843d384a499bb26ac66e4cef919203e44054ced8b02314a4c4c073131133ae08580f9103d33a617182d904d9292e347839f14950a8e19d82a2875f0cec09283ae99cf1e4c2c186da990f1c8c65a8c8714f515363c9878914f615341ff4ce5847a0d625a8c7d5141e0f9410c8b5099930984137474d8df2022436b874d061e3322671c399122933861d886c099bf1d341874cdd90de262c53d47958c721b02287c7950a1d336e0d1838499b3231407c810b1031335e2848cd58bf61a82669c45f08c61592668c45f08ca197a659c5831965333e62e8c9514f533364d7898f10e629ea108c6370b5d080e10186db009a0842101c203049e09b2596c36b165a0db2665c3ff0b65332613a81ef04e50ebe1d7836c990b31cc64285f70e45331e2fb85eb0b1e1e64370848f01ae12825b1cb6308f1331631a85e6998726f400a800b0026205a434c9a510d1330630a86ac983332ec60c461b9826186c4bb4cbf809e07140a54cbd8c3a189c65c4cbb8c2a188465cc9b9002a002c0098016983327a44d8861b002a002c60c4cb7866a302a65ac3b9076e1be2659c2070b2532c607c810b129d32be0e4856a986b19a461a84770df114463df8510995b03e408588149957241411e89dc9953322c19d8932994f13dc2b34ca588be11943334ca3887610e42524ca186060b84172826d0b1e198264fc45f08c615a264ec7bf0e45326e23884ff0ac91efe24f843f0941144636e87bf0a21326636b872c992f0eac6194c9587b20f542504c938c461aca648c48d09ce127a276c48d09ee150c2764c8f8dee1be43bf86d7091e127c250843f07d106860cf81a10d851c9e39381ce991b119423186be99170f641ed832698db1a542a48c6c986b19a433084711869322634a83b3190f18fc3604c8598e616641f1872298ff238463f4c8384760d82640c5f70f2531fe005801500261fba63ec2fd07a1306e60d8c7b8d62251a63cc5c913d531de31d86be98eb15a432c86c498e717ac2c0859298e3123427b849e98df18e42f5866098db0ed43614c6b87da14f2535c5bf0c7629aa634ca690cc1319e30786b290d3002c4344c658b2a1f743ed875b14560d4c3408b4e98c7164c2bf895c98bf277c62f89d4982725ac6094c618b9e257a62fc48b188d2f2e0058bca98bb00ec01c814698b71f943ab4c598afe16f42c946d588f61b543cd4c578c42183c60a4c558bd2314a60ac91d1829314e109859298a324e400a800b0026204a627ca0f188d3136125870a98972b043304c4981f22042623c4cf01c2140c24f4c45860e23e2621c695161531060088009022930fe34a8c32987b2c2c49e4c3b87c2165261cc6bf14ba12f261bc4f709fe1e6261ac6390e4530ce31d86c098371ac44e68c1b115130c636f8789080130b612b85bd18592d56094848b099e1d443ac824b0e2628ac5aa4c2f84ae30b62bf85b296ab) (ReplayFast.packedGroup 6 0x25840e188d712962fbc02483c907a206bc1e282f5155609e447b8225074e34a445a4cb183de0d3a5f7cbef129531862ea8ae897df318435389610386235c6b3832b12be214c4a989630d9224bc344831d11ee17f41948317013a2fbc6e283cb075606cc6ec8687098e255c0948dab165e1a841d383a309ea22d4489819306b208946584dab9b8a24bc40d8827143e1bac45d81471466244a630c6a712c2070c46b8d670656257c429895312c61b24344831d11ee0ca418b809d037a075c0e98959116a318428383a717a229c26b3cdab1ace0f2258bcb170501359e1d589590d4e25844b186cb1ace255a6ecc6a712c21a240e18de111ad36ae6ec8bef1b8a1a9c4b08dd507920f4445a83ab037a258c6d5895501c2142c0a5870d141e33f44ab4dab8d4e258434481c311ae134c6d586871bc325742dc85d11b36371c4af4dd98386235c686c4c7154131866e284cd12ad2fbe6e286a712c20bf46308dd9129634344898bf31baa256426786a712c2318417e8dd90386235c4a58d0d12262fcc6ea89590a020e8c47b8dc501ce254c42983c907a235f40de81d302961d4c04e89630e1a080417886890d96289c5f74d0d9a1a255a6efc1bd07a13436630894b14660bf46e2892f0252132c6864ddd91ee180c4ad4ddb8fb22cba6ecc95718c20bf46e2892f0252132c4a58a55122628cc686cd0d1baf28cc2458dc50d4e258467e8cf50a16256445a8dd583c20f4252ac4cb02520ccc0738a55181531866308954962f070c58b4dab8386235c6e089629b330eac1e44c6183862a8c46b471194261c420e1c1c312b92866129824f143109ae13581468387371449783790d4e258412b81c3098e137426b895912aa255c2458501025231844898dab0f46092c6cc4dab9466127a6cccbd1097d318609483331b4a35cc1b741c3838616e434341c38386244c4b1868718c217244ad857f0d4e2584344892f04ae252c6cf863b0d9236620e1cdd512be24bc19982571b8a0de4353896110a6255c1ef812906de1d7c50787d51662256c2e481c312aa122c07384cb0942360c1f08049082d070e497833304ae37141bc836f0ebe289c6ea895f0d4e25840e189631abe1b246d5857f17e6256c29189fa9bab24bc19982571b8a0de413481350d4e258442985cf12ae0f7c0948acd06de25643af84cd141e36940e189549ba70d641168d289ba335ec67e4dcf899e14042b34d0b9a621be2566c4dd0902104420c802700c602d405b8d0b0af613bc5664d678d4e2584344892f1b8a04a44ac8bd1161620d441987670f6e359a544c6c31512159a634cc690d8137360a38dcb81ae039436b4dc99a620dba6e3cc330c7631a26e2c94b12c6371446b892f0d4e25843448dc70b72173c2e4895f12b6257436485f504ae18ec2bf8d998b6228843f187fb105e198417e8d989b8f2a944484dc5956222426e1c8291865366e3538d9b12c135b66cf8d6c9b3717442e58d9b12bd370635389610d9235b66b686869b7f1a9c4b089630d121b043438dbd8ba2257431d895e82a7076c08181529b771a343524bc987562f226dcc5c30d0d36de37c86df0dae25fc06a8350966317d410b8b309b6b19dc3504b9d81ce2e7441388210eb61e9c5644b9d81ce2c6c3528c0b0cf22e726d9c6c9165d36c62e0821704d936be14785de9b5b0ce436b4dab965e17a42fa8a9b12b536a62f6868b0d45369e31f863914f52e3624585011719369624580e7170529c653886a49b4701241404da18b9608cc13d4d9f8d4e25842fe85f511ee33944ad481d8d4220742b24b658b7618ec5b24bfd8b762ff26cec109047a0d726cdc5f512b535e61bc8d789b330f241d586c09b2f170c2d24d9587c21642353c6a7129529fe53f88ba92a31d943b087b7105e2542537ca6f0acd364e0ab8159019a04ca6c6c6911b19364624584bc990317ac6404d8f8c7630cc3628691184d36363498a7a9b1704041ad4d898a3212ba6c3c6930d7d2cd61f88b34980f11dc6034d858252359e2668b6f0d0212fa62cc67d0b2d308e33a866d05da193a5edc21718b1254625f86791615253e19980e716aa302a4a6c33314611f7e28c86b08e9b1f7c2d746a78e9a2c5c4ae894d11222f6c497837912c62f44353494d8e9a2f6c497896317a225744a78b170d4f1d343538d6690a319e469046a78e9a31842bf825712ae1d342dc8bdb12b221444a689510d9a18ec69985b111ee1f9c51087e30d4e1f343fd882f0d5e25545998d210bd213241db83b90d221a4c08d8c9b1845253e5ed892f0e9a175446b837512260d6c1ac86b10d5e0414080810901ea166c22a894f0a6a08a421a85cf0c592c5e2ea88d682371b3458b4117822e001c08d4d7d83be0ca41e8474d925e35f4489833317b62564552889106ee255c26681290d0e135c4aa8bd101ce122c6838d610c870eac0de83ca8387095c1bb833312b2214c428894d12a2135c1ef896317a2255c266812906de1d7c3b187650faa1f943db84bf0cfa124c6af85b10c86070c024841707c20fbc4ad82170b29070e1bb833306de1d9438987630dce360c138814901c6083c0e181cb0e99360e1b7875d028d36062818d7f8916127c6bd84bc9afb24bc5ed8687098e1ac427a835b12ae2f4406984a712aa122c24f87a304962c3c27188909af7283c3d84d7981ce2d545bc4bdb95d2))) (q (q (ReplayFast.packedGroup 6 0x213c2638e070d620f241e881c31c1213d41d581bd0d2a25143668a888f67049c1a485d50d0e135c26e82fd1c2a0ddc62486b107a206341ad8921025224b42ea868709ae1ac41e8818d06b6247c490848b09ba248c2638545097e1ecc70b4c499be6089411a8c4906b5385e2ea8687098e1ac41e483d11afa13d40de818d0ace0d6c366884b125237dc5698e089c2b27e44ec89cd13c6251c245854506ee2c3c49587b1044a08d45078817188e30244664349869222aa709c5f51c19384665a86f91c1f15243614e0d8afe16ec2c943498baa1a1c26e88a1113620ec17e83490d9a224c4538e0b9c0e38261e483d117ce06bc04e82f505f20a04701c40d0ce50d262ea888f0d0e131c26b889d09ba228444f83491152226c41d82fd1c061a540e188931c0f0f2456983bf00be38161408b019602099a701c5451a1a1f1c4498e018d620f4427a81bd0acd34362a28d0c8693151417e85010d121b2c40e88a7069234361258829164e0d9458543498f8e206c2b286a108de17a433a42f797060d24352412785fa175413d8283049a343409382f7114e1a1c20484dd1142227c455888f0d9a22942d2863b114637a442887e306ca20bc599481d8d9e1a242a28e011a42196432a881c9c0320b44198a270f9a1a8432e85649bf317d43448df885ef175417e828304f61754343840d05ed37fe34485450a022c2c544882d027e283c67e4dfd82520ec46f58a5f161537ee49e8377124137e66f786a09bef24741bb89389beb04a41b98b0f05ae06ac5ee4df39bca24c2093c12712920ddc1ac892c824f175417e828304f6049c343840d06b20bdc63ac94506ee24a217bc6750ce60bdc2f0864e824f34342ea82fd050609ec1268aa10812135c26e85a506b237cc4888937109a24cc4a1893d127e250449d80e70c76151436688511bd204f409387e10fce1f8c50787cd105e31c463a85691a420b5c3488c069be70ddc6f986cd1242249c492812910a137ce1ac8922974f140c5d34df1927a24fc4a3893b0d1214046828d139a261a826f7c63b103628846f448518a8a18ec6f487e70fc61edc4178851097d37b64ea84cd13bd37ae19d83b106e537a62bf85bb0b61379e6f38de9138a13344e14de9899e132c4e84de7913a2284264889e9bcb24541bb88929bc7175403082829bc3017c1414ddd980e19642ef4dd990461fac40d88290b7618ec08d855d0d7d375e46c837b1125374e46c8dc586ea24c26e0c759141628ac4108b289b7f142c67e4dbd93ca278c36489e09b77001c00882469b5709ec05b827e9b3f03b406f889c9b37141c5384d6d874a25e25cbc689172d290e344882d1066289c3e68a4315e21a9428389049487228c4ee89d3038e15145214bcb917e2f2a383c1ad0e0d07fe17882f503fd359e47a820f11a909ae135836e9a532dfc3504cc7842e0ce406a83528d171a2c2f786a28b1f163c663848d0941339e2c08ce698c718ec2d84bef97122bc23bfc4fd1b751b4e22083e78da61dfc1f34bd18a422b5e25784ad01a60f8456b8356979f0b5c2b58567015e06ac36f42d985b20b542d840d981b20d425d2c34f0cfe16525a5c20d0db52c6610b8598962f14c45d2496383be258a555c3211695258e0e9809c92c302a4055866891af076c1e848538156029c2b446a79686095c33f85b08387070c3538962838724bc6e2885306ee244c0e188d712c2280447b4961925e3714429837712262fbc1ac46a7925e371442983771226252c58b86a707560f244a546a79a521a9c4b086890386235c6318aab1a521a9c4b08bcf17a22c645974d298386235c35389611b821b2c26e8958955736f45558b030d812f464978dc510a60ddc48981c311ae1a9c4b08bcf165e17a46cf8d6d12be103433a4bcf925e1a9c4b08dc510a60ddc489894b0386235c40d882110521e9c5e18dbf179e2f42631c92f1b8a214c1bb8913162e252a5e8c95909a6255c6eb8954963324bc6e2885306ee244c4a581c311ae367c5e88b1912bd2fbe0e188d70d4e25841d383a3116a244c1128d2897a3070c46b86a712c208dc1178ddc90a7214c4a54aab8d4e258434481c311ae17446cd895f0d921a8a429c1c311ae17544b18aab10a6244c58b81c311ae2fbc024828116022df613382f507912c5e0e188d712ba1a9c4b0868905fa0cac4af86c91b3e18ec5978d2f103616e441486870d7e13745e84853955624bc4b18bef0092070c46b8dc50d4e2584199885306560c744af88f70d9217f45be8b2f1036209c50f875b06a20d3c09c820106de093413f4853962e23dc42983d0962f2aac5f780490386235c5be8281049a2c5a5bec92f06661a9c4b089630d12070c46b85d10b96366c4af895b0d922cac51f4b17925e0ccc5f780490386235c6e286a712c20a0c1008b7d0ea2287c6314853925e0ccc5558bef0092371442988b501be0d443a88757143e284c58b824d18c70dbc0948956962f070c46b82811b4209e42dc8d9b12b60804631485397de01240e188d712a6214c0ef81d3013a0f2417a8b169557257435389610386235c4a58bef0092254c4298aab12260e8c5f988f71afa0c741e483d103a6027417a85d505012aae35389610386235c4a589630d12254c4298aab05fa0cac18e83170652257c47b809d0d92367c1d388b51ba6074c4ad83cb0b760eac6e34aab8d4e) (ReplayFast.packedGroup 6 0x151424584c91a1a1e8c3e3881b05ee38044544769913620ec2ea86951c0e070a17bc6890a020bda390c44b09110df645585d50d0e226c41d86cd114e224c09fc32b1c1504ee09d889f027e17544558ae9114215141ad8b5d11462afc656888701a6228444f834304d228041ac888b040208d42fc881501fa22746f3848b0a06127c6bf837d0f521da4509878b1c1a1002145c4c90a02151434488210f9620bc35085650ca6348209dc13f0ca2175409d868709ae137414586cd13a227144ef8ad11b790a2e32889e50d9e27e43588a0106b62d743578359005e11541128e1b0fe104ee09f86510baa04ec1458c6113f21ac434386af08aa2d7426b8a0106b218b41128235086a1fc46048534851704ec09f85d51546357463089cf13ca14041ac835b16ba27cc10080d3189227b209dc5d502760a2c49e8c611aba24fc09e8ae512750a2e09d813f05160d641178237046a0894100835b0e4233ac533810f10060e9c3f64ceb920233ac643c3a711811c8639080fd13922cfc4e3472190022cfc405428b827617546ae813f01422ba4344828b13a2122c39088c5148730246fa8abf10311c866ed83a714022412145c6890a0204f44c3886b134e387446180e1038e28041ac8b5d12060804112823513a617f41d38721101a2cbc5ba8a71148601b4033806b0186206c33e848d0a92369c64386c10bbe0a2c69f4e1d981237d455f880c9beb042c2f0413d8a8a04f25d3c48b174d04ee09f86510baa04ec6fa868709ba387270fcae512d938762ea86b10d0e0d6c5ae83590d5e135c112822f08aa33ac70ace090c5937d62ea8ae5139904ee2ea813b1bea2ba44f14df5892a155470a83589a230ec4621413b8baa357409f813b0d0e125432884dd1c3a34444ef8ad18d620d6c27a83590d5e034c2f48df515a233f2688cb7d1a213876358835b16ba0d64357802f044a08bc22a880d1c3718b46048e09886a14d2688c1290916151425f87b1141e344209dc5d5127a251c343840d09ae137449d893f038e04ea6ffc5f51a5d1eae070850b0f56127a6fac201046e38344ee4ddb81c2142c5b94b4587c22ada3cec80101f2231a2f0c23506c110364598c0906b20d6c1128d00827715142658b7d027504fe2ea868709ba135c09f879d0bc210344b7897112f225b45a2893096fb13d4358440d8baa1a1c26e84d7081a275c4fa89e1128a272c5a2c5450d620d6c58784f501a637423cec8a7081a224a2f0c13f0baa1a1c26e84d70f3a10344b789710bc225b2206c5d5081a1a1a3cec5d50d0e137426b89d713c2272c2f0c6cb0f3904fe2ea813f0d0d10361958359044a2df4140840d0ce619d42f08b610c9d1e762ea8687098e04f42a2813f92f627dc4e0888506560d641e48e09044a2b4c1df8267168904f62458ddb027e04f43ce8b829bb71334280813a9b830124141413b8ace1f1c3e4824b141e2c9c09d8cfc9af711441fd4c498bea384c3ed87d7145620846944b3f8bea376c70947b3899e15146d2879d9af62c9a1a4c94906ee24b2154c3c705f6258a0a1c4af095a03f41ee412785e20a82050c5d505fa050c1a4812704021a1c26384d709ba1ecc05081770552070c62483c907561e741128235045e340c1ad839d01f233ac66c880d167e1fc23cec2fd098e050c6fb8dfb189e382468985010f3a0e64496881d1251344e49d8377123d313e4918377127d1e76280879d1222252407386cb1b8215023cec377125a0ec459f42a998920aa46be83c9134a2b4a154cd7d07920eac56989c1135226b43658dfe82870104022828081431ecc2ea868709ba135c2638349024e028449d893d127e22cc280848b01c2050c11b822f1292250462788f48287175434384dd127e1ecc26b893b069224f42458c470f4e20843d6875b01c21404093820112220e941aa8b1b01471b2c4a440a18f66175434384dd09ae0d2409383770142247c49089231162122c62387a304962c3c2a2892c8143175434384dd09ae131c1008237045e02844f289d1138a23144ee89050d12122c070850b0c060e9c5ba40a18d0e131c17e81430a02028433c83d90cfa122c24689a713aa276c46189d312061b2c70d80e1038e180c1d386a1094a209c4108823104a0f8c39287d70f9a0604709856b01460aa44eb846f08f619cc3ce86350e0a1c8a0a1c9cf1386230448086890d9615140e38507074e29c2050c5010142233c46388c3115e1a2436586031a25028628080e1038e311c3d187ad0f521e9c50f824b0dd61c9450988211c3626fc44189db13e627b4487812913fe15fc30183a70286164c0c086a9014216ac33d868f1be9386e3d388210f46140434486cb1a1a1a9435082af1205313e30183a70d122dd23d9c5d50d0e137426b84c706921ecc70e8e1b12de25c44b6897b116e122c0948545097e313c3d84e1b9c3a1ecc09383490baa1a1c26b84dd05fa38546d18225046a08bc1e4835b1c36045435780cf077e0e4c2f182a09b470ddc2ea868709ba135c263884b123e24846fb8923125a22c424581290a8a381c07081c7097e070c3dc83b106761bac3b38373028609346d14e1d8f66175434384dd05fa213c49c89311c0e386e1e48be707a206bc0f547b3824e0d242ea868709ae137417e8e150f66252470c8df3044a08d41ad80f9102538662ea868709ba24fc49e85451272)) (q (ReplayFast.packedGroup 6 0x2604069827d13ca0d5c3ac8713080e2a9e45585ab89b62a8213ec71104fa0d2445584db125a2604553890f043a16aa553c71104fa0d24455897b0402260418e8de28b572a344f644a98c261aba13ec20101a626044a48711125a0ccc467851f061e279444283df13b60d443ac8713095227b410e890f04fa101c5c388aa880f04a42668d5884fb27cc467830f13ca147c4c080d312921c44496833306a212a44f6857f0eae284c3a88a1f13b60f842558407154e09f42f485910b560dbc0948320954f27cc2bf8aa6880f0f844f9857f12920ccc1a887571426276c2038aa78b7616442f485f50d5a27e2203c33306a2282c41087510496233c4fb827d0bd218744fc85070d5219e44ff8321956222aa13ec9f70642175433a8321080e121413e8ae105de0b2a254c5cb0b4a12a4343498192921c444968333119e147c4788375154e1d7c5018bb313012a9e4a489f313b61c4449688f109ae0dd4199825706de04a44558897075622144e0897b0d0e2a9c48783c9079607545b44aa7954e2c6e2e489ec954f0dd469985cf13ed2606388892d11e225244ed8375066627cc12b89810ea2287c1b781291156047426b84b102aa102c5524981919e147c388892d11e225241ba84d7066625341a889ed01a6377241bc5c315c91d3e3ec86a88e231c444878a6706b208a43f847118e9e27e418789e5119e276c4f9894914ce0d6c1ac87f101a60424100822d044a22ac4f688f1025213340e383790afe180c2de81450e22164a3a7c8cf061e27944ed89f312921ac435784550a3235a430786130c1627b448789f71ae60d6c55f835901a60424478820111560c1c09484cd038e0de40a28b5b16751b46122835e8a3f147c49684811ae5147e1d283a113f2243c35886af0c2614642958d6889030d6c1ac822903f6243c1d3839b13f225ec0e186b107260e341e08776861f0c3c240892d0a3e17246ad451f89a6147c55088f08a3f27b426989f31382252436888ab021212c42578a7306ba0fac28f8b8113f208a40fd89f70bea243c3198cc514491b464f9894906f22e044fb8d3315ee243a32dcd95095912066848343061e004446789ed0cb6044c53989f9074a120463088f08cb725ec6308d7511e227e41d2848080b7023402d859d8266055a28fc5130a3e0052187c8cf0b3a318471189ed0fe2134c2aa89db13e622144a488f1090224b40a180fd09ea148425889f907c20bdc4c082570b7a15fc2ca87d30fba1f5c50f8a210e7220842d88b3b04e233a402480a9154e0dbc58d8b8b0cb6180c18786d10e9e20da553c11d02522a9c455448193e6252412b85bd0afe134c44283df06660dd410b8bd1069e27e43ab86e7142609c47098595009227dc1f084810825388e7128d7394ce1fc22cec7f1119e35cc2ce8e2301fa389649683a51aa227e24c0c37514ce24b22cec8f10fe2134c4a4898106ea1a1c49680fd0b3a0d724c0c9f3129223c412b89db1c46034c07e80f7125a22ac199812913020dba711c4d31bbb0fbc2584d738b96134c3434d699382005400987f08cbb19746ee4bed929204d40508bed129e276a5f6c97b12920ccc44289c101ce04d40508d69038e233c5f689f90d6235344ed84f5075633f46b5cd7316dd2fb66b481bd12f60e8c5f6890e9ad3252426780e7026a02846b589f913b6133c0738da5025235a26b5c13501421ac44ed84f5091604a46b54e2198122afc6fa87f09c3b0efc1c981fb054105be2a28d06824f05bc0088007086a24d409383929c370e3c1c983bf054137861948de09a7715142a18d3a9c3317e418086609c2f183c3574a378cfa28dc2d2458f841a163a560c5f91be62b0408d4e0b96162482704c3ab1b85381e29886b498af147462b4e018d2a070a6fdc135014137ce10e85f91c19379609a8da3814234fa6a6c3c907960c5c4b14d3f9a7e24441bc88d29a7f0ddc1bd88d49a4723a4492837512812c0e5818c3e9a1b34344544d138d121b2c35f4d0d86ee251a675ca230b5d1e76463810b0f392bb6367897095d7122c28580e116e91da62158e088e9b1d3432f42f784020d7209fc5f51a46384a050c13f014204ee09d8348827f04ec2ea813f0d2a070c3b4884b123a0bdc6f94a078542281a3b4c0a106ee04fc34a81c3014204ec2ea8df31bee213c17bc2f71c0d04fe050813b0baa1da46f98aeb06ee357449e8377109e37dc2ea8aa31a2604f407389470d0e2bb467586cd027e31d2675c13d128e250c690863b18ea0cac70c4aed891620b45078b7d093d2bae050813b1be61da42ea8dfb15d62b9448f4aeb8a8a2444587824b0f8e04f44958aeb0d9a31d41958e171b452bae09e8927125624442a28b0f14b620bc12587c7099a2e9c69088b10c76385c1958c74827b1334365813c95d30f8441dc46f009210523b4c0a1027617545748c4e814317540508aea8b5317d4280866114da1a821bec5bb0c76353217bc329062e2b4c576809c8143223c17b889f115604ec446837d113620ec05085d51bca0cac18e8329062e229c445809d0ed222a434384c709ae229444e85a90d2a070c5698aed90560f2a2d4c48b0c760ccc2a28d0d1a4230e43fd882d0f2e16a43308ad18bd21aba3b4c8ab113e151409d888d06fa1a242fe83a3165e206c41486bf0c76229217bc89f115604ec446837d0baa223c6f2876915da) (ReplayFast.packedGroup 6 0x1e6c31d847a8c5718ac215863296f30de465f4809991a20225adcc95191d197622f865c968b1b3461a4b3f8d9a363a53ecca514f909ae1bc826a8a9b118c2a6420386f2080a596c379165916a636785a896731b346ec4b35993e2f3a09bc4c9026d26462e08ca0805b00b44c842e980720ba21bec6cd06f92cc62678ba6963711946d34aff88be301a53fc37714fd286601e8a1895c303bc57f4acd88c62faa55dc6c91a5d2aae2318c26908f2b1c423429386ee0a4a53bc4631a7529563648dfe94931a546fe49f989922e324f6c5bf16610f9e1ea83e6836321040d8499f86f6331a4c4c6c9167d24d61cf8b9891070ddc52a482b8c3e2aaa3dec4cf1b491cae2e78acc8ddf0dd45bc469783d22622276c69709d91bb619f8c1e8d3b185c63546598c6e307232bc08d1055190e0808cac8c6f184c65e43df8c1e32ea1c0c8ff180109f6229872a84df011c1ef42119382002c6b4413b891a123c370878d0f320ffc108402184fa273c137802101ce28cc4964021870223c4137813502760e04478802104fa273c4ed826f1292190c31b892c8c870ccc1a98b5518c2279231bc48b1c42233c63089e5080e12065ac8c468703008413e89cf13b609bc4a4812913e6095c1bc8293125a28cc1c0835906b600bc24088cf18121fc4116822913da34cc48744819292220c4df89db04fa273c137802113e6095c0948379052624b451983810b7e120467e84f50a161ac44fc448186f204a43d187ad143e092c39c836f06e22c3c136833b03562f7a1c0c27d139e25ec4a4826f13b60de44f9825713ee173c44283df04d204d456689e50996122c1c08b8319fa2df44fc438182521e8c3d68a1f0dd60dc4321814485d3013c0268d0a85270ccc0738c2906dd01665b787670f7900860108bff125900860108293042e2c6a010c26f04fa273c073894906ee0ccc10089db099604a444283df13e626fc17488f10c6e0f8401085a513da087448780591b06012420b84dd17da279202cc9f30b4a27b42bf88f104de09f44e780e712920ddc19989db099604a4245824d04b609fc0248059028e295438583270dda09bc13e89cf01ce276c44289bf12920eac2408cfd09ea0e0434e81c313f20e343598613052e189c49a8d688903039c1bb84cb02521e8c3d6824b0dd62c3c0a28481028d18de07383770666132c094848b1a1e2d3c00d87a30f5a287c12586eb16de0dbc587814504b612060d58321814e1bba174c26f04fa273c073894906ee0ccc10089db025227cc12b821706de27b43af85a5141e2d12137c8ab154a173c45584e304dd0a0e277840284df27dc13e89cf13b612044f284c913e60c8447885bf1292095c137892d06660a0c4df8883133e1a1c2e489ed0afe085c174875f0fc21cd43e4836f1bd216cc4fe826d025a18dc25d8657061619642b28701186d12064f9832111e216fc4a4825704de24b4199828311561a1c2e489ed042e0ba43af873506de09c408e804909be25ea174c32111e209bc496821713e615fc2df87d50b262cc42f486af13f10a4e2ea88f084df0a4c17485d504de23c2174c2930d0d055608e804901a60552149c4e311550a0e45584e30525015602a8b3905060ba413342939156252455888f106ea24b4137c26f152e27b2137c6870b9e27dc1ac89f30b7a15fc13e89cf1292095c45589db091626fc441899f04020d6c017810101ea233c3f8848103da08a448783070bf2383451287d30fba18f431b87470e720c1415a82b304de01ac03680510de21cec698872305261a5c193498195760d2608285e084fb135c1a488f104fa22141ef89810062008c2ea841693031b4c13e434984fa135c1a48b3511551b4e1f884b0869325244f989db069224b41ba84d704ae1b4c4f6833304fa04a41b7875f07e2280c25880d316f10d261a4827d0e2304441ae434984fa00cc1a446d384fa0fe428f8349805e351a13ec34904fa27b428fc5c915c509f61a48aa311e209f44ed89f3137e220c4a4851f1156136c08184b1095e0f8429789f90da60d7449646d38b7a15fc12b833306ea085c2ca87d30fba287c510875b0e720dbc44b85b1069e09b4138812d05ca0e640548bdc8a3f27cc55188f10b7a15fc4a4825713b604a41bc84d70a3e24b4199821706de1d7c50187d516f216540698a768a3f0d24524827c869327cc4a48aa311e2095c13e849513b60d2428f89ed0afe16f438888ab025226043694aa785320e4a369c8f106f227b41008883133e24b4123833303da0dbc3af8a030faa2de466385950b26038c369471193e62a8c478851f13da16f42bf83490402252412b827d02ee125409a84db020612c41f085950fa61f7450f875b0e72260449683750e2209c24c0c22918121fc2388c9ed11e2220c4cf892d048e0ccc5bc81ed06de031400c80f08a3f0d2413e822b0fe203ec6a44349954622141ef83490a3e135c2e483ef0822105c05c80628a3f0d2413e84db020637721a4caa304fa2814121430f8b9e1a1a13ec8cf061e279428f8711130209f44fb85d11ac62524496833313b622ac0508aa684fb2524388892d0666233c28f830f13ca276c13e88ab06922a9e06f8b93154d09f6328827d13020c3c44283df1382136c2ea806102b2211c05e8418954f0d24203427d93021c4413e8349154d09f64a489db119e0c3c28f8711125a)))) (q (q (q (ReplayFast.packedGroup 6 0x2b741c98169063e1c641d58b07180e2d8464f88e911b2246416388f111d6080434486c91a4e384a64fcaf7058a0a5c0078add180e327c10082c7123225cc10b8914993f2d8456e871907562c1c14b82c5180e34bc4ba8c1d193d34be00782970e322464694cd0f15a5349e6e187d29a1f077c1e84b61801e2b7400a860d0bd20b1414b839302d20c7c38c83ab180e27a44bb88ed12320b1c5ba89ef128a0804114857f1252164c1ba8b609a17279c10b89269a03170410c83e516a133a63ab8a0b1426208459e4cc798e61b7265fc0e70a02133c350882710421d6c3d38b7696db2db465f89f694a7294c0a24cbf8d321b3c6de4cbd9b8a245260ec6c912f52c1e56e8297058a301c58385e9183a27ac65e8bab058e23bc114892b128e0dd41c689f107562d845ed4cbd801e2b7414b8b07183a24644bc4cbb88aa0652583c00f052e0b1416689190d5e25e2543cb3b150e2f52162c2c50e310c7e0078bab063e2c1a656c2cd058e17a4100859297eb23b45fa8928993f25ec3448c33105a1f547098972992b25d448a897312622d844f64c7b84de104a603c22b180e0b3a4cec1b30f220bac04e80b702b1217614b838d072606cc162800f15ba0c544ce885c98871a245854c078c22301a61ec33316dd0b1614b800f15ba01dc039801515a60e4c0d983c303fe0be416285e6933b0a5c0078223133a0e4c0ff81b301393076313861300292176166861f10b9301e312801497db16643e987dd10521d6c5f686ef1c16248a5f6cc3d127d2dd65ba8beb13ce16fc4f44beb8b7a17044f74b7591d223b42dd88ea96db1b2c6de4b6186662f445a14b518bea166258ac6af08aa1ac21b5c3b106d529e62158a78961b14642958c5081d303a44bf4add82da2c32329c4d713f5163e0738d410b1e0d4a2bcc0e7093d14f60728b5081af035c60b440d8d26150c35f86530ac9028e0518a051275028e014894502ee30241ac835b081a042c68088d5193e07ec6b288f512820c1c2fc80a312922db40148945071a0e4c1d587770d62251c34486c9129217046e3894287170efc1c840a382ee30241ad8d011aca250420688d5005225141ac810b193e23d4080888f01a624bc1c581e1031a24fc26780a318f5116631d8c4a871700a40bb835906b610340858c9f15b9028e1ce85c10bf21a3c36785011a4a19f45ba4029909e24e401481bd03b607840ef888f127e0e2c1d58ad3125e252434a8c1d128e1b2c051893b099e140454485451279028e5028911127200a40ef884f07162b4c49789490d2a258c17c83ab03c224fc0e9878f0146121c2f486b1128e1b2c1cc86a3103620a461e444d8a0233e21c5c029109e24e40e9878f079100a668b8b15005101f614f83928053213c49c8029125e2b4c1e5402987a224e442789490d2a0e2c47a80a305fa0cac3c788d5079606cc0dc819500ca00a403e845308b211347038579128e24fc1ce86cb16c214f44a04b618c06084c562438b8146064c1c581b307950e2e42789390f1e0f42051c0a312220e2c1ad47f78d860b9435f44ab8396013c0a4429d81121fda051c29d197e028c25583d1064a331c4a444ab885632fc34c8435170214ca14ec0a3197e148c656893f053a2524365868909560cac192894317da25042e1860915352c5619783d08957028c1e8429d909e24e41cc83a3125e23d41928d270c1a0a645f58ad2814732fc427893912c6074c3c781e1127e028c0c381df09ea12ac14e892f15de206c41483c907562524621893c853b2b4c14e8390895732fc427893912c6074c3c781e1127e028c0ed888f037a13d4656893b099e039c25585e90bca1f242b5846f0b9e2d8433945e5941e289c69444ab909e24e44b181d30f1e2d84243c5cf0cdd0e2e58a8911192a301c4a38949198e10d42158947162a24441c58c9511ea034c27a84870a66043407d84ab102607ec14f8d97125e32ec4a04487871617942f18487162a244464a88f507460634427893907a20f2c1958ad3197a24ba663ccad1276331c49f85170a4e3142663c8f5074618cc49e4cc5941e2dda661c32b07a12c5664a8b1511e90e2e64a88f507162c56085810f020203e44478813180e251c6b289410c0625245c0893f0d9637c21c5cc95109e24e44888c8f06560c6c197838b125e2c5465e8cbf980e251a65ec9111ace23d406984f51976150465089410eb217a45158cbd0b86168449d80d309ea0f84251848b127932f6255853c99770e8c301821d194132b6296851b18a1329625585a099431a3c2a08a2d0d51327e07c8229102532561928c8f831a0f42635c295058d30d60b6838e9853178c1c64c2783be01bc0cc4c1f8a3a1ac260ec6b1180f1abc58b851d0c163142600c60b0d5d2fb62bf88d511ea16f46924beb80e60b32102c215040a1b6a30bc6170c12330a5efc2290476205a5e7c5bd179d2f463b387dc979f15fc12b86ef18b616ca5d9c16d032d2e9e28180ed091613245cf4b9989c22e6a5bcc16d09e521462df8b788a9b0f5c2a643f78d9a214209bc6cb026d00b61fb802c97270ddc6b84a7787ae29da5c6c6c91bf1253e1bb894e929b0dd44a646ed81ae1bb2093c00d024d18ce28086cb0d121a9440d88291a421324125848b0a8a12f441087a7093a20943e68b0b05ca2c9c0d484650076159c2b280ad0dbe1e2420084390dee) (ReplayFast.packedGroup 6 0x24e45ae89a9076224741ca87b3113626c44288761134a20bc26984688133099c04d80990789099e09b89bd012226d44e08023013210bc35786b112722b1c48e8333081229943af876114061f54417826716f2172c31189a9117e169447f8e1b071a0e843bb83ab166626b457a8a73113626946fb8c0a94cb102409b89bd0d5e2b1c04d842f14ca1f4c4d482670c460a841c683ab13621ecc44d49b1927224741998adc84cf02440118137137a109435782670bd226d4328842f136218b4706831d040210b2532c409105224e409b89bd0d5e2b1c48e8333136a270401185a5071a0eac53289a9166626b457a889b15bb37dc5b74a658baa02422d2c137137a024413386af013610bc15082bd057610b62ea827a881304dc4de809104ce109435780230ca210b404c842f00220c7c532817307260a5c31685cb0b4a1a1c204827e84cf04dc0488023085a026c04c826705de004418f817307252b1e0118651012210bc212841a93731ddc1c94469966626b2233c477195d106e5ae8a010c5904de04889c1026e31844d6413780461b3c4da809108d2119c344863b1352348441685d50faa04dc4d284d708220f841f789b10bea15fc2dd8590826f1a2401189b50c761b3c4d48d2110661f343db882d141e0244233848b0992140409b849d11360f8420d48e18a022e72430c2330b4521460948b928123024447047b381222ac4470411f8bf6143435540cb8e02047c06547718bfa1a8a336ce1d071d18c612b8bfc81d303a41ab446d9aa62c82235c67918ed09866d88cb304c111761028792829f04141b0409192d6053c48e826900461944216809b012210bc212866d08ba2f2c6ea8c09066218c41ac445d88da226c3b889a501c219b44d484cb1272008c430845d08ce11ac26e8d090af615cc4da89b1037a13d42bf885119f91dc633689390046119c23584d30ae6008427a8521136a26f412b8b8d1a1226c2336c9ad08da226c49c814f123a19b426b89a51352270413480230ca210b404d8091085e1094366854516622c3c5e58a5b06b23024145835b0c6226f41988c8f0d6119b6236889b1272008c34385c9004226d44d889a904ae04a426683f688db24e40a7891d08da008c55285b90b9200844da89b10c76095c6f487e906b21ce4557820104da18c418388fe88db19b44d6893906f211b44b5466d829e2474011809912720de444d89a9154a17244d889b5004218ec12b8de90a8a1f8c4178b331a260eac1d889bd03861ac41ad8777071d0fce58f86a0829f053c1ba8938829f27044b583f31136008c0a783ab12722a942dc85c9136226d42bf863b04ae16c43f483c90e720bf46d843f3829e27041f9866d09ba26b2336c9390762008c430845d0d9a19b40278cb50ee2135c4d489a5025215140738b3116aa253c3d98a29041e0ea2336c939135226d40948333098e135c12b89a501ce360a1f9c135138209a401184690122119c49c8333136a26a40948d5f0afe26c42e48411158e0fcc031414f9352053c4d689391382008c4da8b2114be2cca0a7c9a912d610b4217846708d610940a7889b0cda24e45b781290ebe1d94501871309ba15ec0de81e11796037c3778141136201242e48ac68cdb0ccc49c446d9136053e270814e804726e423684670046173c3364a8f841e0d5a379c0510de61b7a3e7c25706e10dae19d836a8c6308a411d87ce8c2f15145858bc90acd053e0f38be480472a3c2f489b9085a10bc01189b11832186430b88ff12722704344814f123a083c1d1837506660d3c50588210d461b2c56e414f8b861a1c4d484d7134a053c3198adc829f10b42178425074e053c1ad8359179600bc60487ce80472a3c4dc8b070b9e162421784250c6223fc10982690bd211a4048846708da19cc17e8939136a1a1c625891d0d620d6c1ac84a7005e008c6bd841498970dd45ab4b07960e26e25dbc21706ea09c2583c46708da25ac1928b0696430dd45ea4b078b9e19ca547c8e113721744233846d151e25aa56ecb81135921761ba8bb6829f0e8c6b2891c8047053c01180628aa70cfc090836e8787085c5908bda863f154c0ffc85d157e003c0108b7903f211644b8897511f224544b78add07562ccc41687d51be625cc113831f03fe188430783c3160e304a5bcc02110ba1094217842d123a26b449c89a90a8a29d4358886909ea1754552889b01ce2d866e88b0e960f06e428e8b7895bb0e3c1c6816d053e2c5400a4a65844e088c316485d8a521ac230fc5f90c3d154e2a989788c3f37cc2dd8c4a8aa726f400784599afa2b4c6a6431f844e299218ac1a902890b3e60e8976858b116470642a9938e039c45141f98aa610ac0078297058a0b3c48c82cd0c3e192c6948297058a003c48c82c703f20aa2167c553001e0a5c162831510ba2b743c88b0704460c7c167816919752c1e18a88d895bb2eac46c485d862a0a5c162839102d2327a18ac297001e2c1c56e885d072205a418a897695bb2c1c2a98297058a2d84166485d960e154c14b82c510ba2d84167485d85fa0eac5838add052e0b146038201045232f442e8a86992b095c5e34b618c3e25da583caf715ba0a5c1628c07160e1c641d58cbd1929154e0078add052e0b1400a8719072605a45b082cd0bce0c541758552950f27bc4a289e9150e24a264fc31f11b12d861628297001e)) (q (ReplayFast.packedGroup 6 0x12e44bc86cb040a236449884e312ea1a9c48a8109095e12c422783e1162225cc2de857f12de2d14621882d0faa0bdc2ca4b4587560ec44a58d8b17a614e2588c1091bb91a9e46c893112ea095c25c8979040a138c6e9833312de1a9c5a289790d96040c5888507116d2c4606981030b4a2f3235dca2d14211a9e3658c4314be2f5225cc20509722a1448a44b99262138c10286a70666374c4b788d912ea09bc12b8bbb01a62c443778bcf0ea2287c35d84b906dd2c464b98baf12ee2c442e18ca519812ebe4ba85450d9a16fc6b883ef0b92147c399841704022eba5ddc8d9126225d412b84e3040a1a9c1998dd312de2d1625883e11bba25cc10b85bd0afe16543e98a1f14421aec1b784b9185d1a9e6e988d9126225bc4ba86a71c151aee2de857f14420c9c35d8bfa8ff31464322474193361a246454645871a37f41c945ad8b922a6a239caff0c8a1d043fc84730e01081649888d91776081436686cb0d6e25dc4bc8975157a355c35788f912e617a4512420592622eec1d8894b07562d144b6820512f21404344893117760edc1dc885512d204d41998dd3159625bc2a284c9091634b43e3824b10520c9c6718d130b5a25d25a2cd81122908164988bbb0762252c1d588d91b02245465e8333040a25dc4ba8abd1aae1ac435788f912e617a430d83c3093714741d088b6840b25b44b78bbb075624c41d8894b1b02245446c8cbd076e0ee409a89750992151442a896512d2095c2df8d710ea21f1c3e987fb040a326c27a84f7093625cc3598c930bd231145a242058f8e1e8c3a885651a5a11dc10286de9ae318ec6b84bbb92da138c5dd89790d9614046e2897712de1514264848b188620b44198a0f0f6e1f342e78df69b8b25b45dd89790a021a2436584e312de1514264848b18860a2c41688330f4e296c51387cd093a338c350856507c20ff42fa846f12e617242084bbb89c62eec3668e0a977725b446c84e31b8a382c6078bba9c170c3c4bb4bbb926225bc264850310aa25944ba8b33106620c43db87cd0fca2c9c2b38631025a07244b985c917751a9e31d8b330b7e20d441887670fca1a9a6e2c8b71b8a362c48a4dc5981e3714703c6b10d5e147430d4dc59262374c46c8dc512e937fe04c88ba9777122c64d856508de37fc4168833141e1edc24e8bbb19c537fe36286c30d262c6a60bc0db182d37f60d981729bf304146414df78aca1274671846f177537c658b86b10d5e14743058c149bb305ac55380129b8b37145ea4dd1992614742988075047e2c740054dc58c761d8441786c484c317042fc8df304c1370e2478b9e97f7095c5fd449b842e1bbc06d80ef0936339c2ca4da784ae0daa6bac2191ae9369611682411015365e055856a95bb146456e4d959aae27826c7c35906b623e46c1c23b01ea08a44084d8186b60d641c680f5020a07ec408420581da2ddc24f848f040935f60768a109a5b159c6968564961703fc5854d7b8d622c54357851d0c1631fa6bac3e50b2935ce120822d0fdd35c651088290b6219dc63b42818ba20a02235c46b097d0c660c5839285030c641404b8f82062e3a45fc67b0cee22fa6b4ca2b106526a628c89a883a306a425f40e982d2074206cc0e90672036268ac57f0b7a34526b3c5451511356e29786b28137026c4604ca78a86329a341c7e50d05354e0768d809a9b089411a88189a931b5c396825c9a8f089411a88109a77089411a881e991f142c6474d2f81da2e9c33d89f89593280c5078ac89a5b02b40e64d2987ae0f644c38545097907460e8819096f301045bc417582ea06cc0c84d27874e18ca68ec23b10312f1628180ed178903a610280e899c715146c84c3188c230c266dc03b007e130443540e981d20d3a657c103195d32ee472863311c52e9641a882d0eb61f545d24caf81e603fc40f4c9f8d12366a647c0ed0d122b2c3408b728e3b336c38e4c078a562f260058015179117fe2ff806d05692e265c486a297cb078c0ea809c95f308cc57c4bc9802620525c9c00b0026005440043f58a360fd24d6c8ad135a23425bcc05d01392da669686a2963f289c5f04b0b81e62042583c32b0791226e1a1889a95f727341cc895495bb14ac53242118a5614641084ad389a212b2563c39711992b0e0058013002a2032532c0130016005440c4a3988f615921fac3f907ea285e21b8013002a0f724e0c013002a002c40549bd99d20d3a4dacc9311f1186e4bb860b0c3511a628086cf08d126c635886130a3a21a24d6c51d0c2631fa22cc0d307c211624d4c52b1825116627a84b48047008c22c41f9804607e24d2c02315852676011899c931b008c603470780461c1a4b5c0231a99258e01189628633008c18c400b8046002a009c0230025254e011898c92a3008c5b449198046246200ac02300291e4601187908f1f008c3c74939804628e248ec02315f523fe0118ad2813b008c04e48bf942e0d3a44dc1c319c625e23d9c51d182505d60c8819909e205d23aac979074623e22d2cd6d116d15a645b8397038500c62568031095d11a61f98cf4887702e405f8280885f1d541a7442587323472204ca4f06a5099e2e08592826f159c21d8568813714bc28c852b179502662a28950804725ac01181370d5e26f2048c7d51be5008e1338953012226d44e080230ca210bc2128099174223fc31685cb0d0e) (ReplayFast.packedGroup 6 0x25cc10b820d043e2364556882b015617a41648c3510b102ae28086890d96133c67886a10bca162c1f1881b10421c343e483270f4e02ac24d848d091e072c36b86e10df21e6417282dd0bbd0886102889312e225b4000826112f21b2c10086890686088446c828f12e617d437e428f92da25c444985cb0e0617a42d142218a021b2c42a896512d20d0c38185ed0bf608843d3828b12dd088626780e70751030e26789790d9614045ce82010b4a226c3aa81f9074621544b2896906860a3c4bb84ff11b22ab4415840d12e6083410f87030bd217bc16482d110b201d4272881101860882381c6890d961bf6682896e881b174420644ff84021d5410b897308bb170c206c6190b450a3e10085010d121b2c26780e7051e17a42f685fb081a17d446c89730b96169c4ba83e1186635a4252440d899e039c42a896512d225d46ee83a998e2035c22e428f8a021a2436586a110421e9c6624261840a25c430d8893099e25e43658501173a1d541cc868901ce21544b28969197e2f542f487c9105a0a3c46c83a912ee098424d840d12e617bc30086f509fe0edc49846f581ce133c2808bd50f92072c6cb875289ff29ec37e8d2d18e110362e888608753081444980e712e2133c30d89790a022f5441687c90d121b2c65f885512ca25a42f685fb150610343b98723196a24c2147c2051126039c4b884cf0c3625e42808bd50f921a243658b9d07320a3c24d83a8892f1c0455587a114710ea644980e7099e186c5ea882d0752125a24dc6cb0a92067c6e743a985ca0ea224bc89301ce133c5ea870d184a21544b486fd14522d544b743a99a4225ba147c0e7099e14045ea882d04c31a243658c10800308144b8896d1126000437a41a585c216c2000c0010752081424b89710c36224c4b684cf01ce21544b2896906fe069445b81c70a06098424d8973041a087c10e84ff14062b241a284cf01ce283c638849f094a035c2c786790cfa0f8c36d873d0f2618e438182dd051d126e46c8503038e133c07384ff09362b2227fc6cd0f92303a24dc5cb07422be447c42618402085c107897311f2188c5e641a587561a6469c81a511b2281c18f8973163a087435988f90c26189c6e241a590ae085c1078df712e623e43d981f91a3904de3138c128003000410289710c3625b444981a5026e22da0d2c0e70a06126c58f41379c0e00061d483ab040a25c430d896d192613d428188b70002236424b8a0704c10006102889312da25c430d81370f5e1d5c3f58a130dce1d643e68a2b0e261b346498503116e13dc27f84f507521a6426780e710aa25944b48c25034a252c60d833507620ecc1da81bd0e021be436f8b95028a1e14384804d0002170464241a5840a224c0738971099e186c3898c2514561b3442a896512d21acc63385e912e617041338c6518e632cc33f867d07ca264466787930db606940d486fa826f25b410289710c36324c28188b709ea0ea41d5813711b22c44130c26112e5125e4a583b11261098644980e70d6617a455b87571426331a09bc96d12e2324c27b84ff0752081430d8893099e039c4b489b512e617046328497026e252c34a833507660ed41a987510eb20c9c3898a2b0b0230946674137840a224c4b884cf0b8231941f2861b0d9a13dc27f84f50756039c42a896512d20dfc3598ce30bd21c3439a87fd105a30944c88dd10eae284c09b8c85060e1cb465a82609ba30d4c514867b12fe202431c8792936b25b44b88c930a0622dc27a83a918ce252c1ca89b498cf319c1d586b30c42371661a8c12992708146e24b1f8f5e37443ac4b11940e252c1ca88f90466324c58887b2940f172c34c8d39063e204458f87b3140e1aca6e2c61b1b89303e60785669b8b25b444980e71b8a1eb43ad8ab69bfb18843594dc5998a224a37ac49b1b8902ae267856b029602ac651847b00a61bd43d043a9840a186c1d44df7842e083c4da8972940f183c3108c1302da324c1c98a0705e20e3a58ec2010a6214743d98b1112e6087447c8b1d1bb201d44084b118b962c423d9c5310f65377631d85bf0d9a1e8c3d68a2110521bac5998c330d8a309433b85491489186e0508dd6893725dc3588abd0d5e23e424d861a9ba328ac6624dc59262253c4b74cc79c1a25d2662ccfd12dd2ade5148930940f319c3108a071825214e5be8cfc87530ea44b647738d82331436143a9840a224c4b88931066605bc4b7413791f21a644b2896909ea140c27f8c93075225cc3b985c1198d04be42981488003133c5ad8001025e151455b813707d1370e026814a9b0304a46ff4d2d8f5a1d6c5144d1d9ba210ca671ca0f18e2280c5ea835309ea13fc33d867f12fe1acc1c687930bd20a1431c8702998b152458d4cc18a6214745e44ca5962e1ac4357851d0c162f22617c53116992f565018cc4968b0ce45a2443f887e11142cc4205840a25ea5e6c5c90b452eee0828baf84820d82200c4c10f0e100202ac00900a92eb6557881880ab172c02a4b879802278258fc60f1759111e58f882c887701842ea8b8708320fac21d420589c608145cd826f00c217545c38419088e10ee244808f017e2c0421d4b118c1e168a527c0ef07ca2c4452784a4968b036c6e14b1181de35020a7cabf155e207c69d814e8d4f18ec30f44b9862231aa102c20512e1113e46282f799b2302468e8360840b))) (q (q (ReplayFast.packedGroup 6 0x4a452341c58072245401785a50eaa03ec115881082f3236401c897302f224520bfc67f04cd05e6069806d0ea22884065c02112ea18c4498406d8dde24c201cc02f01a6080408480fd021e351c4498811116e23640f6822d045207ec4b988f902fe311406584f514f200e429080210fa225d44988cff0e722cea01cc8f912960e6c46c8c4512e617e42e08651112621544b4896512f21a3c38f82ff0d5206fc0e2881b104e20844118a1f0e8e1ce43eb87eb12f60b3c15982b51c1a19a4143806b00da02245da80390e623322065cd47005e03f44088229040208b40fd88f902fe19444b9810f0196252c0bc89790d66191427ec429086a18b20bcc17d116e0e9c0bc849b12f505f632886b1059e25e2065c201005e351c07e8811045a07ec11488f902fe07b408788b70212034c35880ca82f317e441087d7198d032e47c839b06fe236462289730bf21704449885512d225944bc868f0e3e25c4269897b183a2aec5f780cb185e2dc456286390c7e19f417f882508de10f403381bd037e05e42ba8a7b0a7e1bfa065c9790a1a13f4347897311f20e6c1bf85f910aa25a44b28abb0d922fbc31c863f185e2b1433f867d0f261e6440d806700d605f406586da8e3f071c38f417f92e603f440881ed11b2043c45b81091126034c42a896912ca36d44b881c7135205fc4a586b112f21c7e28382fe82ff224c4b888d902fe1ac44bc417f916e071c3018507074e0e4c0ad817f0e3e1f5c27f8974935320440f680d31352252c53cc8fd0c8926a627a8893116e25c40e388d910aa25a44b28a7905fe26a44bc42ff8736180c34786a9104e1c943a3830514360a1c17f82b294f325dc6008a789b6b20ac4bb4d4781fa351a682c3071a09291e5108a1f0c7616fc12b8a4695970ccc5654dab8d7e1b1416b8d8c9b2f03ec40847d192e2081444981c70fa21b3427a8a1712dd214626b84b4839f122c265833301ce338c4288883173e067c053850b039d30be4b9897911f2252c3018a08967b180c59e4bb381a20542323c10909aa056214ec465053a191a4d8cc2f13621aba01ac51b176500b603a8035005a0a6416343f589620fd42574d858c22168a6bdc5f5138d35ce2ec81f305b6300a529ca5314210c466d5831104f535a65778a2d0f4916de3dc87b50ece1f941b7867f0b6d354e28d8cb89a5f14b428d8a6499a730241ac8a051a7532766698a109697087c5a54c2d821603e43f84659832e02cc0c946378c6e1964305890a983304a453f4af39b6a164a3e0c6a10cee099a2eec0e11b7d15461998335125d0f7e1ef8c190c1627a2275c5bf15e507de5a18d351859016634784cb091604a419d836d1a0e01643af876508c60f6c3b68a0f0f6e0e0c1c28cdb09d6069c2ee81f70aa21f046e58c9c9a5b1374241857c9a3b123424f4d058b82084c1364ce78a0605fa626c4cb19b6313462e4315833e0c520facdcb1a6207d43cb4ce381ce26042658cd38252294a667c48b1ac132362308d91134d07d60fa836e98b3290c47344a398b2128a5b6c68d09f62db2381c68d0e050d06646868913750a261a08289164933160098114994307e447a4c9f83f2202a530c00d000a205250bc4cd14c1026609484cd0a8a0262031c4d70b92018a1f5c031095a0fac50b4ae3921207e46ec880a8173005c114890a80c70fbc20b84110172018c0128ae2992730ec20b47b3956e037c3d9449b8d121c5211bc2370a3d026604c8b6f09363612647c5e30725319e3078868989713ec2468b72988708745f74c31822203f440c4c25821a066260dc0fb021a20625efcbdf1219050e01881429823044407e801697df180c5f74c0f90521fda606c94d08fa2c825fdc4e104092f3607d810d10292f16296851b1bb12ef611b835c973b044407e8814972f00fc01e85b2972b13d467e4b6d891a1bfa09dc48b027500e622f80388b170c1c2c54b638d962d8a02ac23900a91e862648bc4892f334c24b43458d120d12239c46508e500e601c87a0858b16ec162458b8b7a162a5b1c3a5193d153601f854c96470edc606473d89c61cf258fc3a5191d2c761d28d2e96230f6c6734af98992354a560c5bb15812b762de8bfa956f1b2c5cb49ad88aa26b2541c217189529761cc8ca085171b241454a55807e30c251cc6cb1885281e2908adc936b1a645b649918cfa128a19cc33906a10c46188809c868b1a443498679068926061998c0a8da318b42f183930c8a001c00880cf0da10e06310838090c314945a648578c4e3142415c26f0e55113e46680f9089d1fb61ea83db0b211e160b5878503251ece51683568b6319f42d847a1809e2d8a3c2c5170a4e37623b9cc0909ca0d623a9c35906b630246b2802f002d015e02b8bbc8e7b1754030826f13011cb61168241002d1c261eb83db0b5d1c0e27d86a48dfb18ec2dd8a548c3710d45f845fb8bfa17b631d8aba8b17084c2fc82c48a2308dc6b944ff8afe16f462944e589ca08bc11282350fd91396468823b04521fba227c44f1199126e52e8b2288bb03946e1444f8216205a1d4c5311bf90d162888b7e85e72bdc227428f846a089400b426191da35ec456422181f2042c00b40c385e6193a055c643110d0006102889312d2259442a897112da039c267861b000225e43658501173a16943aa889b07460984100834501860eac110897708ba) (ReplayFast.packedGroup 6 0xf2c18d893895770444405471f84261c7a55cc63313a92a9e1b0810510152a1e11d8229101529e66048af719de320c405478593e20e8c1d2839912ea2424464895d03c2148c0fc8a73101603ec3c24a7380ea30923aac29f032910063448be1181e206a19cca270faa084c59e432181aa0ce2135c89b0eaa07e458581f90332064c03a816b1021048e0918400803704a407383330f461eb450f875b0dd630f41b78353028e051418a82e104d6006c1904a5d866a1a5419345b384ae16fc2d946b38a0e1b3c359443b88763452528c3d10792078c47f49bd8d2a0e14592815d02be2d4a4d4cb21166e2bba02ecab10e4201723a7c5e909fd1c862e78aa48bb7136c187443b8c061d3a02ec9cb11da10ec2aa89ef09b609bc54285db01a626a41f785c90b42105c208805d0e4126a649488ed17ea25141ba8b2108fa28a2323ca39074a20b45138ab68bb72a1449488ed13de176c59089448bb72a144f784db0ebe1f5434385b90b9227a45fa84b10afe30ea21dc4db13c234240f38af5087624a408486470817102c258443b93d225141a1821706ea31f454342df89b610ea0f8c2df003e2c941c286c10bb607c40638c0283df0b7c00f83b114760dac59286c1018a07bc6024131819a04c24a9c95317e62b1a4a9c92b073e22c209bc13711f1238621b80150016004c1ee84ac8887181415a84430b31216600f834d1b6d11ae125882908d520fe4de88bf0cfe2e2231ec63d04aa16d23ecc30b04e51f4634a8ce08f07083c13647378a161a8441280e11456129238dc0df080d05560aa87e8800325dc2e78000826f184c09b415586661d6c3b3873914520dbc0aa827081cb1b2c0724481891612040e2447f88fe308a361c4d709ba1da2000c001122a1b0c1ad40018d0e135c26e80008dff15fc2de8ceb17b51b0e4bb85cf0d861a1a36ec7cb142d1b0e4b784e3112624c426b896d09ba25c426380d30d861e8c1258b0f0a8a25ea361c48b170633f42cbcb7d12f113ae6cb88b6800300044bd4175835e05d2072c5010d121514245809902522ae458783b9076e072c3dc87b10df21d9c5078cf501ca07d21aecdfb19fe2362064c35b01920d62167c7d91a2908160e38b62819708140658b8112ed032e06582cf12e5032e4bd835d12f21b2434486c3019625b40848d9d177a23e446c89750bfa0c1c2df863b16d10b3e102835d12f2032c4b685f5059d0d76065896d021229cc10240cb840a34244ba84950e7a23642718973061e25dc06587e10faa13ac6c742cf92ea138416788210fae04241ae84b104020f841f789730afe165a167c6dd12f61b2c1678b8112e11b763618b2f12f51b0e36188f9074e362c45b46c386b6360c1ac46b38bfa0e9c355469d8f061e7a345ca0f144e2ca2304c1f9111515a62a284c28a83083c199837504ae1cdc3fa450d83f201dc039807511fe2194222cc3512a5069e1da8385034e1b0a1c5c519180d0e1e47f8c28863f0a6448c82cc853f258c14a838a8493133c47042438b962fa20e2c0e1080d05e614f838c82cb09bc03140c9819205e44bb8039197a236418f80a0819300e448a81c512e605e44bb802f01a608044b489650492236412182471b7600842b48979019222dc2d283570ea21d5c5058a210dce20840b2877f17c21a2c286872310aa25a44988975181a16f459d8257196a02a45db4165926225d460686b715b903264bc81ed054a2364069885512d225940bb810303f2224c4a5889b0a821d44505876b105220840b286cb17c21a2c41f844501910596415897081931a2419a82df18da13e436e84230f321c6c39f82910e020e1c02781cb02ca032452842df87660e0c16f86c08ad335441028a75022509260bc897704920c7e5cc8204849305e44bb824912e2134c5cd424982f20714010889312ee00e448a802f04020c7c00880fb049222dc2b487b3157a25e218fc021112600e448a802f040220440fd80d3126228a43a88a1f12de04a461e8a3b07560e344a541c58072245401780d304020714119822711f2204406780f701f6224c45b83a101420d5c3a88a1f004224c44b78129187a28ec1d5838f1295071601c88d9197a05e44bb8d57038a00e448a80d304020d5c505882102f225dc6ab8979038a0c7c415865312e213d44bd86cb17c10c7e18f817912ee00e448a802f01a6080407b84d910221a7454d81fb0bd218543048979182627ec27a88fd14ba252a18fc1790b8625da0ffcadd0caa2cea0bec6c9004105e601c8915005e08040bc831f02fa08cc111881101ee25cc06980a109ae00841ab89750eb615fc2dd898915ae25e463087d082fb05e40be85cb15c905f647c817d02f200e4017824900222ac4089417d863e05e401c8915005e034c100810301f62044113897302fa252c19a83550eae284c6f9897482fb07fc4bc86b315da148c0be46b38bf21acc67480a106ad1ace2dd8974863f05e401c8915005e15a447c839507460e844a588b701f60c7c40845698072245401782231022033c07d85a50ad20e4c15e86b30a3214ac42c4575819e2a9a0bcc5750dfe05e23e8c52f0fa222da37fc6b10d5e129c2cd86868aeb05e401c8915005e25e40e28575102208ac47c85fd0ca2034c01082cf165e24c46e986ba8aeb071446c8039122a034c10080f71126375c1ab8751045b00844ba893112de)) (q (ReplayFast.packedGroup 6 0xc7a142c33507320d3a061c079124e030c2e988eb042e0a144ae833509e623241cb831b069e1d643898721114a275438d894289e716a44f88b1709e61ac22d4c64d139201e4493828512ba0cd406185d311d6085c1cc850106360d3c50588210b522bba18dc5d3063623aa326c5d311d601e44938a7513e2193403c8927050a257419a80c30ba623ac10b8399069e1d4450f8721114a27540108943076230f20b8c4c103be258c47f817089830f2c26083d0850b25d443c82850dc623fc0b88975050a21e437188ff12c60f2a371c32f1a1d130619788fe863701e4493837b09810a1646486e300f2249c4ba832512120e8443c878f07820c6c17e80c30ba623ac10b83cb0e0e2f941c888a5050a037c4a186ef0eae1d1415985e90c061abc4f846e3919201e449380c30ba623ac10b897510f20f24528894307562294199837501be0d4c3a88a1f187a2752336c3a50f65174e4ba8879050113ce357851d09e502362e9832b01190a0619585d10d0e023666183c9011a06bc04e82f505f2380c140408d811e023405a8b01050116065e281928187279c06185808c9b0dd44a1460b95622292061c0c31aae27c2061c97500f2249c43c83a507460e64464890912ba07e406185e780e601d447f85c59a72202a061c87912ea1864192831f059a030c615459d92c60a7c14a8185059916064f385810b3a27222d4c6cb13e516766ab89f10b072ae44f94581906e279a03cc07912e90ce62e28a9a85ff1a3427c86a085db009406042d38d2a2a020f1c39d0ee106fe047809703d5057e0af86ec817704940df814480f3250c05d813500f20de40b0c0a111d501e603c89e703c627242d480bb1286058416941e39aca299c6d281e282c301e468489e680f30bfc17689df02c202ec03c835906b60ce4630802f0b1204d450e8245022a07ec6ea81e105d60cc40468d2d13722f9a19cc3590402008417f89ef05da27544ef81611212162405d80790756250c59b8a051aa223ac5ba88c913e20de41d386c917de0ce433f875f16dd0bfe1768b8113bd0bb60b08589017604d44a182ed13e20bfc4f7835906b61ac43578b15005e182c4e0851d0a3223244e4811501ae028450e44f38c16270217fc0bb00f20eac4a182ff11d60de44ea89f308b71b3404c42ff817604d44a18b3713920bfc46480a101ad0bfe6048b2885db02ec03c83ab13e604d44a186cb05fe23ac05082ec85ff1b2c1bc82ed813227520b0c45b13920bfc27989f10a1601e40b082a501760eac4a189b3132621e417689d513e62ea4094848b0bba23fc3d187a712ba287c3b5824b10420cec1cf8deb161e0c9c1c186a90a96160c2c082db0522180437144f38176116c4e482ff09e60bb64ef894313aa317c3d1824b05da2c3a279c8610d621abc28a8613138111761ad835907821ddc647866c88b7299c5438af703c72aec1b041618d1227ca05dc87900f22294557845d03c6116c4ef88eb121202ec2c48943098227bc1838d8b150a008446489c90d9a05844f886b10d5e2c5470a44c18e42229222dc1e715ea13841e882eb0692027419881b90cd615ea1a4c08d016e16720f1cabf0692202a05dc1e313cd01e605d89e700f222940f1caaf161501e605d89e700f234244ef407980f2272405d845b0b5203844f383cb037a250c4ea8129091600845ae854511d605361bc8d60817701e44e483cb10f202ec0a688a507920cac4d2896b13de075c46489df13e61b34563414d81760f2c43c8be5062e053411a8225155e202a0a6c361020a03d40a68adf101502ee05d890903c6229422ecaaf15ee2a1c55341e3817624240f182fe88b7132c4ea42ff94f223220f1c8eb12860de405d890900f227241e5887903c624e4169c0d713bd078e18983c8817723ac03c89c90b120f2c0de894310f2084c0f188a506f202ec4ef893903c20b4c46480e113aa0f2456281290996122c17e8b751a9e05146b0804f0e161c341258a0f0faa13043df8c9119da15344f940bb91d6078c45280bb00f227244a18379079621e41e4831b12c6232406bc55513aa317c5ac81c481771554475894303c622941bc8213054a01e44e48589079606f44d9887713de2dd42fc83c901760cc404b81eb13e61b3406b89f10d6206341ad40d78a02133c34486a1104e208441286eb0f4e1f5c67b87cd08ba035c13383e3194e2c420f1c07913920f2c0f389df03c613244ea41e3879621e45f2817100f227244ea848b04de0f2c47581db1192079c4ef84e30a06078c109858913de2dd42fc835b01a62e8c24f87a90f4e284c41085990d660f844f884130c9a1ac2176c54513e505c618d83c880f30d6c59b88eb14ce0f2c0de89431366264c43c887701a6044408781091016232445281ed1aca2bdc1ac89e7121208040fd838d12ba0e6c1e480bb00f22cf44f886030e3e0bfc4ef84f5158a24e40eb89ef0c560bb40b885e708b62704279853f160a27ca59ec0bb1aa21ac43578b1503d6146404b89c10c160cc259bca67157e202c11a87108b53279c4648359181236920b0c5f50a161a2435088230fd620843eb881b105220944d9899310ee2fac6808cb30b5231bc334863f08ee11c47088aab0dae1c8c0b08b6c965337d455f880a961736946b28aa695db140c5b34ad783aa0f2a563c9d513be317c0e385030dbb1e9c36e4ac58792) (q (ReplayFast.packedGroup 6 0x214a02dc05b0162016c03c892712860dd455888ea80b7250c4ba8079124e0ccc16f80d7114a016c43c80c30d5e294422a80c11392146426d89c11852323c1e087771339030606b88a500f2249c19980c305be1abc02d845513aa21e452880c109ea13242458ba7173e2324069851d03b627041c38c8f01d302dc5d940c38182016c27a80c313de27c436780e9141620845f089f281d3030c4f789f10d9e0a6c060838913ce01e449388eb14820d3c1a889090402034c28f82df01ae229402d855510f214dc5e084b9032203a4278895117ae0b4216fc29b11d6030402d84f5018627bc03c8927132621dc4ae833505be27c43678aef0d1e35a440d8827143e1dac414875b14820d3c4a181ef13e50b7e4a180d7114a01e4493895d12ea275419a829b0182016c06182df13922e9c46481db0a3a14c41e583d113820bac2548ad885bf035c4528079124e275419a80c100b614ac28c8d63138227cc23984a90a8a242416988350eb628f42e489e68537035c305426384de0b7a060c0d7114a01e4493829b12ea27c4131805b074a23240ed839912ba0e8c48484b9032213c407481f902d6202c060887912a211544e08299058e009446e40c190f2254425c805b0aaa0c6c16682d10a660a5401284490182027214dc0d7114a25d403c892700b621e43578b15053627042548909072a0e844ae88c914a2323c1c381db01a2062c05b8150853701e449388790a3a23241d08397121225742798a510f222f4a06bc0c313de0dcc06b41d988ee0c2c3344197904a1f6c3e0418794562dfa0bcc60f0b59035e4ea84cd02f223240e38079124e037c06b86ec82f3035c0bc89f100b613d403c89270a5e147429889c91382039c35786130c1e24244f3821d06ae1d645158cfd13a9035e4ba8079124e061c46483a1121205e44f8805b0d5e2c5430989c10a32272406b8942830f05e44f8805b00f2249c43c852f0a3a14c44e489c1030e24241ca895d004623ac357860f13ce27546bc8942830f016c298851d095227020bcc05b00f2249c43c817912ea0e941cc83a31192257448484f3030e0a7a0bcc079124e09244e480c309ae1a1c2ea85c90b51016e06189ef00f2249c0ec88a501621ac44f886cf0b0609244e4805b154623aa02dc6b113e2016c4ae868f00f2249c19a81d9114a030c4f786cf0162160c12489c904de09a4212806313cd016e4ba81d9114a01e449380b10b062754248805b1192037c0e3871e80b7065c0ec88a5018627bc35889f10d9e01e449380b10b0609244e4805b0ba605e41f885c4832f076445280c313de1ac44f886cf00f2249c05889d509220eac4a18d8113e505e62e98c3508a605e44e0405b8d6227c406189ef00b6076405886cf0b06229403c89270492272443c8197033205ac0ef896311fe174c1f8880b05360e322e9c1d9114a030c4f786b113e21b3c03c89270162160c12489c900b621422d4c38913cd160e35889f100b601e4493887912ea0e941cc83a31192257448484b90eaa06640d681df12a223fc1e444b983f221e42f3438993de17d41c441d983b2272402d84db095d0766326897500b6160c03c892710f20e941cc83a31192257448481db03b2064c47f816912a20f1a248c4c700b6275426484af13910e262c48079124e23ac5ba8d0b107d062611884b882331b7c53d8b4b18e5045e58d8dab0cc1016e326805b139212444528975016201e408b80c313de249c43c86cf04920e641d1895d1212060c3aa807300ea23fc69c81188307045c0c180cf02d2062408c8951005e0e241e6418383060a7a279c3d107960c8c47f449180b6272435889f10b06098e03c892707320e8c1d2895d1212232407980ff193d05863468c4a80b711cc0b084c700b6257413180c300f2249c248894313aa2ac44758375004212b44fd854505a60f844f38b751a162e92248c1610aaa37b44524473818627bc200c6cd0041058602d895d04c6030c4f7816106e71b344f9426380f2249c1cc864c82c3275402d895d02c22294058894319f627ca0b0c4d704de016c4ae80d3018627bc2aa8079124e264c43b810311920b7c4f988eb0d2a05844f88aa50b7217244f38d0b095a250c35683e1076217a45f641618a8a1a5428389350c8e2d8c200881b104a0ed40e4824b10521f3452a8d210aca124431c84728163229403c892706f6058202dc94300f2249c05889090d6227c41d180c313de17f402d88a501a60ddc5088a0b104203de6d989f280b702c448480d3018627bc03c89270206232402d89430c9a0e8435d86b280b7041c07b81031286202c03c892710f20dd44ba88eb00b6030c43c811315ae2692089c3c717ca0754131829b0c36192c17d405b89b60efc47f8be500b502c603c892709e623242e986e31016044c14b85a90d6227c41d284db12860ccc1ba897511d60c741118bab13e62b5405980b1156e1fcc4ca8157103609341d5811d143e0dca2d4c0c313de1ac44f886cf09e6232403c89270ba61b8c08986b113e2141c1d284db01a6030c4f785a913f6279a2d4c079124e17d42d486aa8ba713cc46480d3020e174c452471f80f2249c376cc9d12851b8e27988c901ee229406985d393e6174c326c6b113e1174e03c8de5124e0e9455b85a9904e1d6c508894289e7043407d8c9e863707e443c8bc50a5a146c40589c100ea) (ReplayFast.packedGroup 6 0x12544fa81a1001224a463a803502d601be46580df074a0a8201ac5e3092a30a41d581a1086a002463a892913ea0e1c04f894513ee17a44db887b132e005c32281ed03f2242c31583a3006a34244da403586661a24597881b104e287c414875b1176225c360834f1422049417188588013299c5028644800f035c1c9897701ae002421a8007006a01bc0b981ad03660aea1afcd5113c10aee1e5897680df14bc08682ba806b17a44fa803513ee1a24003806f057613d429189e1136a1a8440d882913ea30a41d58a3913ad0aee613838680df10d43224035886a001c08686448013035c4bb8107071a002449483ab00660aec465810d00de309c01a845519710026004800718220d7c396823b0c550aee4a289f5092a0d0c1d281a118ea037c150c9850252275a0d0c05d114d035e2f180d7020f1ac429585191971035e2f180d7020e11546a94107821a178c25983f908a218a206bc8cb13ea178c004800712ee251408380d70c5e0a84214809705e22fc206bc3f9128a27dc34485e30bd20af415d862506b232e449483a50342206c413882510521d6c3e680d7096612c427a8513098e27844da861713ad06863448b2f0d5226d427a8ad2820f27d42f189f70bd218ac3148295057a1154225835912520e940838a0b10422cbc4da84d3034215f2083c96701af034c0838a1106ee229a002c00501ad124600284f2822700140894171800a05c223fc00509810236002808c850300141404473800a1672229c0050ea90c7e002831e870f00141c3429f800a0a7a21bc0050a1910ce0028a50862300141884143800a050a218c00510c9109e0028be4804700140114415800a2692209c0050e0d0fc6002896a87bb00144b143bd800a352a1c4c00510e10dce0028950867f00141ee4329800a10c218dc00515b50be600284328537001448c427f800a109a0f1c0050f21073e002878e8343001449c409d800a2472019c00511fd00b6002809c804f001408683f90066009c3158951005902564b38cb8812711545e98cb881170e6c4de404787422a3a022c10b01f202e41ac40439af6272a020c92f194222ca014c931116600a44a240378a9206842b3400f81be3562006c0df074a2842002c0430baa2a940078005001a0ca440c80430fe20114020827f0636022c17c8489109e0254049804710b6218c01b8815101a028420c841509ae0fec2cf8a990d5e039440b4043808600920aac7e517f9010e002800f001a1fbc427825703c6073c26b880d065220640238041008605544078a910d0e205403185cf0252133440083f7002d0556002800f001a1fbc427825703c6073c26b83750536358c39085b90b92005c4008631042e055214dc84f06660014007800d0fde0dd412b81e3039e135c40683291032011c020881500c604a4266880106de15fc2de83f7042e1d7c00b87d50b9e324a0f1c00f000a00343f841cf801e001400681cf102a0c6c00284e3154a0dcc2e483fa839f0014007800d101a003c002800d109e022c04a809315321fbc1bc83291032216c4318037039e008424080e51006205c35786b10c1e0a6a0e7c00f000a0034045809501262a6442787ef06f20ca440c831b008e010442d8863006e20041fd8d79101e073c20a80210912039440b8abd048a0d620e7c00d000a003c1948819109e35e4407848b0252133c1bc85b90b9e009400b82570afe0fdc1ad80d303c61e8c3d68a1f14421bac1b7837113fa0cf419f833b062a073a1b9c3290636022c02380410d0e104c2e78488865331840078005001a0ca45c0801686530014007800d0fde1fc46848801004a213c007800d000a0dcc31885e90fc21f545ed880f06b20804706431b8636112c22880470082104c34284148637003c002800d077a206419488430636213c04580470082216c431803710da175442384d709c6207c53080a1110a03941c443bd865231844214329863621f41948879110a0dcc2e4887487131abc440432986360094442887d065221d41b9c84f04ae2ff43f087d50d5e220470989ed04020d64425432987da168218dc42b0b9e11fa17cc00f000a003440885d1008a010454942df947a28546f9429b8a3a14c421b428389f634720f8c3971af9078e24f8b8309ea1ac4440412f839604ba0e7c85b10c600dc5ee83bd03961dd40a2814900321b6a0c1c0e31a8103de27a80bf89ae12ba02cc37900b1016e3b588290eb61e940f8834e804b00944ba80f700b6277c0f3887907a20f2c1758183013a02fc2be82830af5060e0f383cb15ea06e40da857b081e137a07bc4e30049035e52883cb065223fa061c68f03c502c617c864e80f30e942858ac8804b016c4ef802518c223aa012c0c313e2016c4ef8079124e21e40588785074a0e641d189751192257448481e10972035c293851713822b8c14c8919079a0b1c47f80250d2d035e0cc81830ea902c602d89df01622e044f740b181ee27240588079124e030c4f880d7128628445058821114a016c4d9899313e61a243648cd70e0636a43918729039e275207bc0b100f2249c06189f101ae250c5088a0b104209a414d816513de279c2fa80f6853709a402d882b13bd035e4528079124e039c4e480d300b6277c06f88c90a46134c25740c380b6277c0618d511391030e4ea8943114a01e449380e7016226cc26580c18036)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3142e580030e6225c4010827b0d120cac6de89e10bfa2cbc40d88290d8230cc31f825e818f25c406389590666030448283a30ebe280c52088e7144e05241998351004623146be80df00ba22820a4c0c1074617f4078cdb30041031e060890507460ccc3af8a0306a2034c52088e70fea082410d8201147a27743b28713144e1db44d5898b10de1a3c1c1838505560a3406386a30d521b8427a84e902f61e6436c85090336068c0ce89c501e225c420a814902fa27820a4c5c7095e131c6e0814888270a6c1b982b902d2114a1fcc0611bc2211a17bc39914110bce3728354837f0d640df88a1155e030410083f91032362c6b28af7118a277448283a7004a0bdc17943f9837e2284082835a85ef262401042f3837e228439089e085631a242df85fd060e18ec3648c68837f00944f283f9056227842df81bf13ba3594060835906b632ac66c85fd060e0e9c2f642b187f224fc1bc81bf13ba0bcc4e28d65026a03042e1802113a2379c51a835b0d12122c094890519b20e9c2ee8ddb0f46287c12582b10f9d06fe1ac82f3138a030401289e50d12104c48282f7118a142c10081bf13c226d42fa8ae71c2506fe4b88413120a08ec1ad8af71032033c17b81351a2e0c940df83c9035e00b405e83c50aea02c433882bd07250bde57b817705ed104e17989c512e20fe401280c113ca1a2434c8d150fa61f5c50f88210826142c462844115e236f40b881c3127e112e1bc8da68883030434484130d3e0e742c581c302e22782209c0c11a2a1f5c41086030d3210ec35083a7073a36f4462817103850fe601288e707f22d744ee43f991ce030417989c5148623144e885dd0f52284c4b880c106b20804709828113c10fce28583f30bb90bce26b802501820bcc4ee89e508261b241fc858b120a0d6c57b8c3087f3239c55f83f888270c3c4f042f3826a08de137823700c503064b884990882030449189e308960bcc542835b0d5e2c543b4841315ee1c84316449988960bcc060892313c6228424c868713ca00941ac86af162a08042f4859b13ba12e44738b9b157e28041fc8e14897324fc4e8812906f20c3c4f08a4709631f4c70644999142112c17980c11246278c26b876913a2106c4738499004a36542df893f13ca2aa4094837904ae24141ac8a47060e0804399826c8933278c060892308960bcc45084d70ed2106c47389d1138a277422584f505e623140708cfd0f4628841258a1f127e2794012812906f22c3c56e86bd0f9d106e04686af162a106a228c1b90795112e35889e285e7278c35880c11246278c0bb82f3120a3164298851d14ca2e1c35785e90c1e277449f8025144a18ec4f244418182248c5578d6510322ebc209c0c1124604145d643f994ce20646a6871087130c5c209434f8c9200b2090c36b1476097c0908c98857f0cd41cb834e85631ae458742af80660e3a156c3070f050a8615882ad0cc1089e1008a368183089c4f189e5138a0a844b882af1142039c1a189ab13a2379c49f8c4f01810abe4e8848b13ba0abc482803503860cd434a8721156200944f088e7127e15fc341863085770e5c1aa42af8e422ac401289e111ce24fc1ba8d328543271435884f50d5e2aa458a860f120a299428e88c505422ad445042a1927e0e840768343189e35f43ac8a2b19fa2742113c9e3044e281c358429d86ea24fa115c1291475089e254890509ae009449f817913ba089c55088e6844f0dd46998b86812302443f041d583aa2282102ca0b104236cc4f241d586f6028447340b993ae251409485ab114d02a61d28ab680df0e64037895e80a30d0c2c48bf511da26dc43d8beb012623b45f5857f06ea0d0c2c48bf5136e21ec0288a290ea21d5c50f86e7142635d4089405191da01444a6875101721d5a028c0ef11da095c5f5857f06ea0ccc1a1858917ea26dc43d81d50dce284c3f28b3b176e044c5ed859509322b7415780a90ebe175c220879700a21a6c37887810c0d075607788ed17d615fc19983430b122fd44db887b0ec6044c39987350faa2f6c24c85e9064e1a6c0b9c6af13e9044e12b837506660dbc59081a916762edc16b80a90de502e64768a1f1642288456e82e504ae0dd4199836f03522fac2bf83430b122fd44db887b132e1b9c5098b3b176e2f6c2ca84990152175c22083271b1a0a72049c2570afe0dd419980e7052628a45e78bc7025204943a8875707fe2884373878d05b22edc0278700806b124421981d506e500460828aaf002d001e4af8095000d0026008829703f21912003c977000e002401a8017012618a4317822b052e1c640198323058e02cc248409389ae114422a84ac80df0e941d188cb03f2242a01ac0b91252024c00489f7002200d44fa8495071e0eac0d08945022632e43178393057e01bc28d8513119627841d280df0d762ada037c45300dd044e22a845112ce12b406980fb13ae131c26988cb1832071c4f040d78a8a0812049c009017224a424a894518ea0dd445381a111da136c1d58093149a005c06b862f0c5611441138b6a81af07e418e811281730d64533872d01720a94315409592be25dc0038009020d00d600b8389019e0252004c495086a178c61483ab006a0f7c31b81a101ae002463a40d7928a002449480d7074229d446540d7866628f43a88a1f187a275a01acc290756323c2f18945086a) (ReplayFast.packedGroup 6 0x95c49b4149937e26ec0a48d5100061b344db84d7040908261258a21097a19f407742059736237c10289af0c2a0ce2102c46508c2080e56886fe829326ec0a481fd9aa2000a0a4c9bb0d6205243e3824b09ea0084231846508c2117c5458679097a269a0eacb7d0ac90526231845f0aca13d435889ba81e30e8c59540ef88c211942d740c19be6009204fc3151c1d01e636086bf076e2b32001c00313c201e404ec5cf15c9000e06080030d3219446de405b87860092001c00301e1009e27a8bd8800725c4328807900b6000c0608699068605241d28399118a25640fc8c1b013a07540138247103203bc04f81ee804f104c53981d308e6009c25941d593ca03040a4839912b20e944628971127e13d402d88e7013a27742fa86890d42206c51086310049027603c8003013a34bc5e282990c220ef414d82c8837f17d42e08217107d05260a48024813b01e400181f9183610dc0cc809d047e027a0a4c9e5037e075402d88e70b7e0304344863b03fa277410185b50fc2289c35284f50291080e03c805b07fa018a0dfc05b11ce03044f281bf13ba07f610b898883ab016c4738257127d06fe54f80788293194c03cc07913c9027e0e983dd06e631aa03cc09f12b2000c4b88079033a231203cc1bf1246271403c89e101821b243448149159624fa077c00300ee03ba0cec49103a60f741b983bf0791027e03c89e113ca030434c8dbd00b6239c0a4802519e624fa03cc079033a25c44628003064a027a0cec02500f227144508971118a06fc49180e7127e06740b88958833b06fc491805b11ce095c0a480c10f4a1d4450f836b13c903be00181f900ea01cc40c8033088901e603c80f0818b09443c38cca80f31c842e78de7004a03144e2814901da030403c87e1074a1c84450800312e20c9402d88e7033a186449f866f0666095c31a85b101dd06764e280ed01820e940a4805b11ce277410b83570eb228ac2ee89d0818b27140a480ed018201e43d8875f0e4222840128149127e274419980c483132e2c179414980b6239c0df829d1245027e0ee83d080b703c402d8ab103a9016e02d809f13ba000c119840c813f06fc491805b13ca062446280c1033a25641cf868f00060a944c5886f127e0cec1d885d10d0e027c26389c501de142c6be848f149e1d445058a1f0ed6208444b83831ae62aca04fcd631142037c4c2812913a1016e4f28189118a03040ce8959073e000c1528699131621bc4f08dbd037e248c04f805b076224fa04fc0c1031223140ce8959073e000c4b8831d15de0bdc3bf811f1b52126c2f489dd046600940fe83b50766337404f82430b96368413e8d85029107f619a839f0d1e30fc41a875b0ede1e940bd838480b70cd4347881b00b6209a0cec0f10182062446283a512e2000c18e893f0666067445080df14221d4450f83c907562dbc4e8419d92e2000c18e84328313000c4b8831d033a25641e8800303f20f7414f816b030a062440c41ef82d616020cec97107e225c400180c1037e248c1cc819d040208cc14289dd141620844f2828113c2068e2fa8db2833b25c4001831d07a20f7417a842c83370cd41cc868f15de35a4217881b143e1dac41481ee813b000c0fc881902d62f1432c809d032505260fe82ca8007000c078c1bf1245036e1018273009e1b7a034c5cd168d015618385ec800724fc482800300d20152062c48b0252295a034c0c10746036c473885d0eae284c06285c300d1031655280c481df03b42858b9e81b72ac4062c3ab01820e8c4508377018a170c06d802112e20ec419589590d0e0f3c0b884c713a206f446280df1939036e2c488a106ee0ccc06083a3135621bc473820f10ba1d643898a2b02ca271407389d11bce04a42458883062a0a4c570804f05c2093c5ad40c593ba0ccc4508377018228fc3ab8a1307460eac0ce83770ba225c41958687079e06f426b89c519c6274202ac333018224144f085fd00aa22841bb80c513ba087451f87571426031e7068024818b22841bb80c10bfa0ccc1d180c50fea282c41080f0818b22841bb80c10bfa0ccc1d18201004236cc413875b1816147c4e24055818224144f085fd07460154473820510b901a60cd89dc80ab030448289e10bfa000c1d5833307461a644d5886f018e277401085cb07621a246d986c907720edc4e889591036209c41088290eb6009431d8c770a9601543fa83510402086c10480d300d2271424580db0f762e144cc8509061211d433240698b46259c614862e80ab25c406389dd00422744060868913c21b241d185fd1b66206c414802518ee152c41387470eb620841db83b9066601541aa8149018217f41d189ab10de122c07780db0f762e142c38999061201a415a405584020d2c4e880c100421a242e5833300aa09bc062814984c62712062c7a709161eec51b84c707f1000e0628002818f087406089e1074600944c489e4818b0dd4473837715622282001c0c712e2000c55881488007030448280c7018a2774199836d112e000c3ab8a13033b239c0cdcd15004905264508c3d13a1031606288e706662d0c01240c586660db444b8003141620843a8882901821a642e58021018a36f44e88b6f0e422282062c0c10d120e8c3608b2f0c6a17a42fe8a9513c1000e12680c107461a644c5886f147a1fd4520835113ba080410d820911ce)) (q (ReplayFast.packedGroup 6 0x189c309886913622304358835709ea18744e581ad12aa148428f889d15ee11ca290c6cd139d147e0e3893b1386147c3e38a17139d147e4148d11139d145e6728af70a2e207c11d83588a2f073c4e589c7035a25546048359118208041cf89cf0a2b262401244739bf22abc40f41cf80ba25b20d6c96d00ba272c4b68035113a25b40d683ab07820dcc0e789cf0d9225b449d8a0111c60ebc1bc8099138506b64b6835909220f2415b8373035a0e420e7c9cd039e1abc35884f107260af41ac432f83ae07a401641cf939a1abc58a861310d102f6365847280bb173c28a81cf00ba2554019847f065e02f4339405d8d0e017404688e2839f073c4aa805d160e238a02ec9c3127619444e783b100ba22740948687004a095c12383790f9e29243af86cb0faa273455e8d570d5e24043a789c68a2b270c49d8687004a273c32886350a2e2c1c47181cf12aa0ec402e85151139073e23f83c90cae073a28bc635138624ec34389cf004a19441d5805d113a1454471808d0d0d145609484c706f21f3c3b28761048e1edc4178545097e19e436345138d1e28ba287c0a106f6238a286c2f1005911ce1d28507085d0ebe24883c903d200ca1d6c35705e6304a1a8c78b0f85014e3be805281b7184c42b40a7866a0d443a88a1f075e2d545b7847311060eb405384b280f301e406d411380f2044a049c0790125046603c811881cb01e4072401b80f2006a284c079190113ee03c8daa811701e404544f380f21b52270c07914190d1603c834489bf01e46c644dd80f22c420e6c079039904ee03c813a89ab01e42c742e980f20ba2269c0790e91134603c8c36898b01e470844c380f22cfa260c079143112f603c871c897301e452244b380f21c9a232c0791659118e03c8cb488c301e453d445f80f2143a228c0791909108e03c8422884301e4391441f80f21e6220ec0790e010d0603c86f8811301e4044427780f21bda121c0790f2508de03c86de845b01e45bd420980f2286a101c33b0762095c1bc8bf8812f025c4d041d58ea220a468841498a8a31da077c0f9021623e457b8810810f08b4000407f865607a40014079810e269c03c85b90b9e172401289b7029226ba03cc07f1346122c04380791376118c23284610d0e008426386891871021e03c89bb00421b2436589b7010b091c187407f8486246c10482431236108420f841d010e021403f813501de08dc66640ef804a07544d384cd09ae118c23089370252130c3da87e50d0e16e407741d580f226ec0ea89af04fa1a1c2e785b9136e17d403c89bb04060082077c57f01dd075613b81d5136d09de13e8db883ab075403c846508c209f45468025126e237c12b85b50fc620bc13b8341137d09de03c89bb0d9226fa0eac1d5135e086e2dd802483ab00942df88df04fa2a320a4c07913761194230845f0bea086a09ec2f30d6901e601281491236118c23089a7027a09dc0ea89af0afe03bc3f387b708a2268c03c8679097a1334104ca85113101e64d38025027a09dc0ea89af0afe03bc3f1882f096626dc4be8421083a01fc42f8465137e24dc366807883ab172401289a704ee04f45528899099a08243e384b3136e118c22f89bf0d9a0752259cd570b9e357449b89a7004a04f413b89af0afe03bc3f387b708a2268c2318461098604a42ed889888a3118c23084c91b2109de0128277136e11444d785bd11be2e6c046896888a309dc6ab89b684ef00940a4891b0842107c20e8087010a01fc2dd85bf199a2d7446f413d934e11444b480250292246c259889905362abc0f3868700060f441e5834905d619ac1ac86af027a09dc3098330896700940a4891b08c611841ad86b101a613d414e89a3099635fa228c96908071ac418ac357062a1144201420988c61184104425f85fa377a09ec6b1162a0d5c12f411799a2045a049c5bd0125039609e80e480370ddc00d41978bea065a0d3c695034d1096347842489370ddc5294499807a3522244c3a31885120e1bb871a88eb16fc31e447386ee338a229c377187911161bb898088830dfc4a941eb8aaa07aa21bc5550a7110b62aa8534881b155429943fd8aaa12221fcc5550a6d000e2bd800287bb15dc00143c38ae6000a1dec57d000507960f2800283d307a400141d783ae000a1d9c51700050d5e28a8002869715bc00141e783ce000a19cc57100050cae2418002862b15b400142f58a4e000a179c52500050b2e2918002855714a4001429f89aa000a14ec52100050a6e270800283c30784001427d89a2000a131c4551aa9097e00a801300161f12123c4dd0005090e0a480248407118c232845f0d121b2453441498292080c44c8377126d080e0a48ab111be0dd449b41498292237c5588202847f253462d8adc8293080c0a482431549080e0a48899040608fa121c46508c2173c2e489b7135e17d437f423f8006118c23284610042269c49b8d13099a04a441987b70ad1086e2bf874c840b008c0e14203926e0ccc6308899134e04a4137846308ca118446f82570b6e0dbc26287630e5619f43f285b3136d05260a484c713761a1c23284610baa172446f8203135d05264dd846308c205244d1820511be2ac444c896918c224dc00189a70666341c57c83ab07e222f2102c463191a1ed43f287b1141e269c245820511322df42bc420588ca118455285b90b6a) (ReplayFast.packedGroup 6 0x11ce34384d712020ace48182b3121a07940aa88fb108a23d4072890e8703095c5c842b391f20e044798473056623442ea868708361b0c358453d82221b4a159c26908e60e0447982b303ca055448186af0d622c5429e84d70a32243c18786d10c6e23d447b86cd1a3514f60aa84730d6213d448188af03ca24040708cfd0f5a1bac47a8379038911ce1c088f30a7a11cc468453d82ee2afc6fa8d0288e7055448188f50252079426682b3120e009401086af183e095c1fb8636870323d40aa837706660e04457853d12060fc448783ab03ca05540b784728a7b0e0445781550566241c0f288d1120635e4239ca75120110161d8845a87030554159890703ca037c1c088d10dde1d64389848312050e06481815501be07940e384cd0906306438783ab0f960f243588aad09ea243c3668a16856707940aa8381115e071c20285cb00421a1c47a84c716ba240c479812901be29fc1d583b103861ac43578bd3056510161c088af03ca055446888f506f21ac435782b30a322404240890287031abc358851d05650796012824702aa23ec42288f50042240c0948381120e15fc0f2890109960c3c3438535121616e4468863106f2095c52387e90fc2357c39987670a7a34c413a846306e107960f281fd12190e060f2890d07020acc1ab86b087030794357890c8567183c1c041e583ca091c34385d50b9200944688575120d0796042890a82ab0794202815511162ac447c8ab505661c8422ec6b10d5e115423942b3920e23d446881db07960f4417e82eb0d621abc28e85e90c6e194404b83c508ba23cc541802483cb222c2b4888b0536101455888f91116079c328840307a20f2c0f282b2880b00942b98907080a24344458ab111a215bc14d857591ea243c1e1c2570bea170434486c90c622e3451087e309ea1fec41783c28ae7222c2b7857185362a5a2b7c56f120e1724552888a8adf00944458405121a05544808501121a2ac446888f504ae2e34010440592161c8444541559116358c0aa85cf121505564458155121a358c47a8ab111a2243c0128a8511e607f412b89030b721b3429385c90fa6241c5688bda82ab222c6b188f51562234447c890f004a240c34486c90c76095c2028d210b9220c40aa8906880b009448784db03ce17244838b8d09ea1014256456d8d121c5440d8829144218ec2bf86fd1a4231b418584b88ad31c8448540c38d92030a045c33b011515966f781a281af133406b40c39606030a2aac7a101da2bf22a5c6210c1e004a29dccaf118114e61ab8012853f079c14f8158886f140462442bb866a0aea144c2f9065209fc21b88e081170a24045453780c20a6c0ab45278a8a35c2292c9d713b630fc4ab452193ae276c5fe89d28a3f142c34541678e2e059a25fc2f306ae32e20f2c1e50656000a249c57f13d1104e446839911510736465890b0826257a095c493025612fa056c0ad039a159a26cc891110e18245e64427915a28144714317862e109a11cc4d913f501a611c8068815b02b42b343678d020d9c25f451780c213640ac40ad815a1592278c0fd022209fa221c911082b028c459427b8c06105210ac21501c628a213cc31d0b9608cc16482ef04f503ae07583e5132235d2059c491063a2e8401980b3016a0b1c1778278887b0fe40eb81e906e600cc016829508ae0e44278853a830f1b3c0c34409899e14040738cbf0cf610245bf418786f6133c28080e7042e17d40cb8187197d10d61d18248842312a410886b0843308646104415843a20fa13ac04f0fb1073e0e789ca80970c2c0258274880b10141de43c38c7631dc32f81ad8a7e11bc1e1406780ce10540d6889d155e2eec40f41ad839e272c012843511c616fc49d8257035a2404183837906b208041368733139e291c09489c2886b2d7403344159aca019a146cab111c50a1e019838c829f0d5c179886880cf073c0d6896d0a4e2734033814f051a0d641ad8a1d005e0a1c5f383d105670bac198428d8a4e27344b681ad00ce0f2c1ac835b143a00bc143c6b10d5e2c540c6862d022a10d421681e6829f25b429389cd035a1abc2928b15185218b2033c96d0a4e019c4aa85250829019e4e7896d029e272c4e38bff06fe148403382fd07920f440d7851f0a69019e34a80250c7606b4480852111820e6c2dd85f910ce260c21e86630ff6201c3fe88290e8e1f5415982b508860a3414380670a2d10f6012863b0b7606b448085f9087a201c33086cd0a6b1754258c2470d0d10f634a80250c7606b4480852111820e6c2fc886713061d1c15982b5051a0a1c21e80a5096220a428bc5170d9a2aac63b451790ce260c28b89c307562b3436344b18bf212c2293c9cb139e1b244e381ad12020d64100852711c614ce2c580248a4f06b4480802519a6321c4c44525835a2734357845d0d6110561e483cb0cae1052290c359181234ea28bc3c90796075c20a44738c5a10d421641ad8a2e06b44b6805d1396273c3648526835b06b44b6851708e6238c1178ba1063a14841e8447395ee11cc44e8379127506b60d68955139e25b402e89cb0a4a0c74471893b0a5333cc0124525939e25b457b805d1396145c0d6895507920f442908201047608f440f8c0911821494293c6af139914964e38695073e148e09f80248a430b4416480b30a1b06bc286451f97ce07aa28bc517139a))) (q (q (ReplayFast.packedGroup 6 0x6cc10183f903ae0cbc19c834b06e60f24178835919ca0d6c22b822f04762e8c1fd8c7a84072bdc0f08c09031a0d8411d81748367281402c81b30792299c57b835b0222129c278828905f21a1c0f4850d00f6339416685cf0c5106ce5338af706e6075c0e9841e80b32bdc15283d109220f2c17e8373038606cc02c8a8514ce0b0424e827d0d0e009401085b906b20d6c29e820109ca2e741018812893b299c57b841f86b60a2608884a705110b0608782c080b30f2c1e8837303662bdc02c83f918120b04085817584fe0ca4206405982ea019c57b83d1063a0f2c1b981b3075612440e18d1706860a9427a841f00b205dc3b98c0906f208841608c2d0912113a160c36105820642110c2211906005a02cc1c3067613d402c89f5119623b44eb83791ad6177202cc1c300b222b446688cf06f21226364852880b301641cfcc79096101660e1839f09121b24478805913b512260e180e11496206c41088290f4e33f42928024883f25144a38443127a25246a2839f01c2122c26586c916e505d61e583d106e606e4248844102ea0fe421e841f111d05d61b98af71812190c0ba82c106c1107e1e583d106e606e4248844115ee10f420f83b305ea30243218175179201d417c441f892211041e8831d07960dcc0dc843d1152345c45388ab0d92070c44488870a52019c1e583d106e606e4248844102ee0fe421e841f1a7a22a220fc49108820f441e58373037210f41d581c309ea107c347839f11561b245f0881b105230cc012443d8536055c001840f0d0d107e24a84f501c20de449e8cfd0f4e208421e8491083d10f60bb84f5087a107e4a481c30d920e7c5f041d18a8e07421ddc5451052288431d857f166611ac63b8543034a06a434a841f0ef20eea230c50519a9112e19d83b1164909462c3825118c509e613c8154870f140435041f58772118c2608dc8823b24b448b8849023a0e1c26b8247111a247c490854503ea249448880e5161e24ac3dc86eb1b46071445886b118ae1aba0fac911125a112c49581f5023a135c48f824716fa1a443498921091615141c3888d098e245c4248129161e1ee43d8824b0dd6283c3e38c47093a22c41f18df1084224a43668de508b604bc23141f5889624ac08e84d7123e24842458247125a15141c3888d098e245c424891102522c3c3dc87b10496296c3758767141e1f1c4178c47116237c449486cd1bca116c64d8509025e1fdc1dc84630c72107423084d109ee34741f281f48897047449084d7123e0e1c4468247125a245c42480e512210e1e271811c864b0c940aa436f86d209d410c822c835b1a2441087ff105e1a8432f86bf09ea06b208ec915061e04721b3c7b905631bac3b384ab05610cf62de8545099a04a412b836f0f9e0d9c3dc86eb0e7212ac10c8d3108c50ac612b836f0f9e0cf41db83b908c60ba46e642398f1208da03cc63b0b7e095c2fe8307056219841db83b90ff6201c50f87390aa601e2013c239004e2a6a08ec91112521a1c49385d50b92234c4928921004218c43f087e70faa1f34244892b15a2047434a84ff038605543588387092200d427a86cd037a285c446411d8d0e175446985c9124a24840108489125618c43f1882f0fd21d9c31d82570a120e1c48983b1089637ac363888d023a14fc0f38157081e000a1c3c6af0d622c542018357182a01fc1c345098d9a3482244c6310fc620bc31d868907861b24690444187960f445f381b505d600b212ec1e70795030649d8103062e356c6c480da815f17d4347869904d215fc2dd80af0182110438a881b1046288441487eb004218ec3608c89172e0ed412140c184d202bc0aa831d0bea1a3c0bb80c109320cd417b881b104628844148c8b0fd600842dd8508818309a405780c102aa0c7424c85bb0afe17d4347825d0fa6206c2c886a107c213d4280891f09ae12b212ec92d0c7620a449687d1088502be2dd857f0bea1a3c1ce80210d9218ec24480c317de1bf42b28d1f10920b841d883b5041602bc138825c8afb18ec121440591862ac429a88870142008420288b281830304458413b8afe0f8c09d40c18af6086c060457b8d92233a060c5f505ee20843eb857b018205522bdc8cf054a17d417b88230fd6206c414876b07320cd441e8269034e3224121863b004914262bf8b9718da1a5431d8c8916ca150c690824307fe1e2428445798be2181421045438a86361a27bc4f70939069617281a48aef0b8412e43eb89ae0faa18bca75062d15d655888d8862f0c5c033891f0a1e2ac447183751275143e287889c862f25b418b83a980ba272a18bc155004a0c5c4e383a911c634cc49d43a992da01740338023004a272c49d891f12aa0ccc1ca82df138e0c5e35883a90d5e14746334005862e00122acc5590cbd15ce14d81e702b115be2838b668ad30aac35842718e5e08da00fc6370d69006600c801f04e1090e33082430cbd12660f083d0866f198432f82d7048702bc269411f85ee202206cc11f01b1060e2fa818281b30e943bf80d91b52090a190c32109320cdc65844738b7e2f8a1fbc25713da288c5fe4183933e17043ea82670b3232cc1f3867f03050ace26783f682ab0acc4808155013a242a1fbc01b0f7905560aa89070b9211ca0f2c689103a0df20aac56911a207940aa8903099a009447a80210252095c1fb45698baa) (ReplayFast.packedGroup 6 0x464fb89f50022232c1478d8b114d0a3e00888cb128a1d4c4f486af0bd20d2c01188ed10f6265c1bc802513ae0cf45e884fe8023251424a8177002212744af833b07620a3c453845d02a90a3e01188ed06f20a3a008c011114e008c476894513ae0de4240415587e20552135c26b02a9016602c8154854b0a9427e445d854a117218bc2a5062d036e06d81548a432d340aa43af875e0552108c21102a902ce0598154812f0a9404b419d833a055201ac03502a90026004815483df07bc0aa44a989520552248c49102a90c7e18f815489e30a9450e43118622055226acabd02a907e60fc815489a332b40aa44c1931a0552093c2a5024d12fe5d08154897333940aa4457854a3112229c99502a90dce1b98154888b115c0aa437197560552039c07302a901c60388154856f0adc0aa42b985720552189c31302a90a6614c815485870b0c0aa436d8c260552198c61102a90af615e815486470a94316407580ea055214bc29702a90c7618e8154848b0a9412242e9854a0cc2166c2cd02a901de03b815485a318940aa42cf8c4e0552164c2c902a9094e1688154847718340aa423184620552111c22302a908a61148154845f08ec0aa4221845e0552067c32302a902ee4e5899710f627d402289f70176251400880ce817725144f486cb0d12140401188ed0176265c43d815507e2033e45380e513ad02ee5d886a1059e0092022c9450002275c4e5802311da265c22288a7099604a41bc822103860d641ad80d3005e011446581150bba033c3d187ad071e287c37583ab06da0dc40a380bb04a60ba2022c35904020d6c01188ed06f21d4c24c804513d22ec417e8b570049088601188ed06f2275c09489f706fe28ec3af8a0f0bba232c0f08c0909320f2c1758be706622bdc110444593ee1a2401188ed05360fc434381551b160094465850b074e10ec27843f1955e37e457b80168697307c31b86ae804725dc01184d48173275c07289448047008c49480b9026a1344465834b0f5a1bac29a80a113ae07144a2434b804624a405c84d1119614d4070850319fa275a011c0b9004614d41a589f506c312fc25c434b8172008c2608023074a111405c4023919614d409a80a10046070c19a80b907e227dc1d58945051f05bc4eb40b989aa008405c81c30046232c1d4828f1252275c00386af13ea035c29a40b9928a008405c88cb07520ec40d089d7051e24a4229875d06950a3e55f8a6718220a3c1b0434b890614d205cc3a90172134426a892906ee00841d88a3b0ebe1d84501882f069629d44fa434b8f4a034c4eb8a390695135655888a689a3302455f8df5002d05664a284d5004214840ac84d08a4303b43d687a70eb6208405489f5156223b41ba86ef008e27a427bcaa902a9134626889e889ab0a6c34384d509e317244f444d5928a13460128ab100a10566268815913e9134655a88a7098317744eb44bf8f5a1d6c4bb80df068612f44f4844507420e5c0aa81c3128a31d43778a2911da080405944bd955205541d08159088b1eb43ad84451289056625c8699048e00945468159128912e63d089d682e717a43018172812302445fe4339800a25ba14ac29502a90b96281854506710016002843285c70b8c1728896858f0b1c0aa44ab8d221e52037c06f002d0d7e4438129118505661af89f4819b055c0668158894f345c0aa401984ae2b7410b87e90eb61d9c39c80190ddd0d7e1af89cb00a227a43588e17097d044e033891e8033006408944a18bd2188c25086608113022466f40d9944e0362250c30702a912761ac845d0d5e1ac431382bd11fa10b223ac0d301da0d6c446445b86760c9a1d9c0250d62116c451888f010a229c1d984a915a20554455863b144a14d4444445b8d62385c1d9441f853a12ba1d9c35705e62f2211ec23d02a9095657b815480ff0a6c03f41d18b7e18ec23b84710d9a092c51088290a860c0c6b886c50d7e095433b86790d22137c2d7842103a2350a181c5bf0c7611dc23885450a9212e42c28aab14ee11d217ac357172500465578d650e5a00441b041478252132c0a3419b817a066a135c1dd113609ac0fc83b305ea376440842859982221a0cdc285033613e418143418d121b2c0e38545099a366a05ec33301790c0e50588210ea21dac50f83330d961a241d8839915de0bdc51d8505097903c62fe80f10fe908de1d08ba68433346414242078b8204a44c3812500760de412b841f0e6609d410c8303068208dc1168d310f12081c59d82fd12de0ffc6cc81f6860704a420f873306f2095c2e083031b6209b45ff8920883f095c2c481290ca2288429043fb84ae28845fe802087f3251c26b89d9026a23bc0948165004a27ac1fc830f13e90fe612b8a470e6634121a5c27d059612ba102c9470baa2ac434388a90142131c26b8129139a00842a28b270f721bac3b381c514760814466412f81320edc1dc81290a8a18ec2648b0f08d6296c38587c7105e326c09784df0a110ce653787a085831d6c65b428b81ce151424584cf0d9a116c0948b0f0666006c5aa83b91ac21ed452d835309421efc26a8c7103961fac417858d022d0a2618385fa846708cc0aa41e58bea0792101c2030502229a101c89f0992122c14587a704062e0c519888c8407224c1018887113e18cc1cc820484070e94319889e8367032c449405980b2)) (q (ReplayFast.packedGroup 6 0x1b344438171117220f40b288c1025e230a0c1ca030faa289c1a98b1908b21a820b8c8b70a6a175402e88cb080a22d445c883d0d0e0014461802109ae009444380a111661b3409788c0824f1abc093854a80f318ec34485bf04ae0de43308dc700f21fec40383b700722884523875b0e720474128821504ea08b20b7c3a3006a2fca0b0c37b042e060a082c3b11819029e2548b0c811b0ccc014408581ce0ddc053405d804201743288001061e135c1d480850a02131c39086cb011a04140738161038605bc1d28b1f01420dec65d416f82e2230c07b81bd08fd058607386cb0a021c840a68cf91ad2028465d410586861944000830f09ae0ea4042805d0d321c8444f863308260e940e18171110d02363288001061e135c1d484c7010a0174390811d007200940468105113e349c443410582c20394221408d8ca200040128039010a01743658689061e135c1d4850102e230240e1808d06b6053465d80d3021627e421d81051aca2032072c8c3107a22e407241618d961a2428081c7074e038407b8ab714e22dcc28f816110d6261c40d88271042152433e87c9105a1c943d3856f0302129421c80a508f613cc3cd86410be6177c13b82dd0d8103be1d38a250fa6349450f86b70f9d017602e8084813b080410e83590239017632880010e42008402e809d075203bc6ab88a3099e055446381c701c205bc47480a11282274c0948545199d05be02e809d01de355c3288001075204140104155983e0f7c35741058e42228c267898f10e600944e989410a8a04a41bc8367161d03be3288001013a0ea401080250e4222a443f899b099e251c4ec81290a8a081459388ef0f720de4158405d8ca20004077809d00b903be077865100020414477820513b10416328800105021944077810500421ac427a826101c22354472854516c10416077865100021c84140888881df1c8407788a9004a16f42bf8721194a221c26a830f098e135c44f889d091611d4281816f093d03be082811d06f6085c0108651000200942bf830f09ae0ea401f80ef127a1ebc24587510eb2297451581c30f4205c44594105813a05540bb803904d21624390810482df1ea43578a1318a905563288001004a00e41a18021013a017422185bd0afe0de40aa817103861a546d383b106761d7c0fb816f0f2e1f541eb83ff091a314c2bc878682ab0de441e88b911860cf42a2832c829b0e641ce810780720472082c35906b613c469b40198b7a006207ec8e511120acc47740ef8ca203bc014894707421352049c5bd007e20e400c403f81ce2f3c01f8217012503d64e9894f114503be1d2802881631b2c01040a3804600940b2849280b3008c476403981fa00e41ad80d300ce095402c864301461624058810501ea203440184c90916140c24f87a314421cf4012872100421fbc0aa8631102502c602c80ef04aa0d641108889040200e403380fd06b6190c44385030146034c44f84c90916127c3d187a91442284c0108025111e15fc2de8add0c62164c31a88a70bd20c9424340a380b209541ad8359097208bc45180f51001016605880a300b212e44a040598162028c01082550072019c1ad80d301fa0d6425c80590f3a274c1bc8503078502c6077802101fa00e403384cf06b6034c36586cd0022129c18781bd09aa02344ec894711de151424581290299028e2c4802101de00e407e80a3032e02c434a81c3033a1272058c19701fa00e401080a30162041c10842299c1a0b143e982fd1052325c1e4421181de009435783590afe16ec10082c30b260f2470487d2832f03f401c8021014602c40838067099e0d6c069802506b215fc2dd82010442164c21b87d3128e0fec47740b18422019a051c0ef004204d412a80fd064a129c2e78197079208ec0d780b106b219cc1178485006607ac0e18c0901461dcc68d880c820f008401c806701fa17a4083819704230a3c05d419781de0c9425385cf079219d433781af090a0d3c05841078bd217d408386af128d050e0e380f6820f17d42f4803900ce008412a835b01a603f4083854516622c3c22787b10d6a283c5ca41078bea17a435789d881df00e403380fd000206cc1ad80ef116e071c28180d300421b344b780f78dba33f202cc23d044223a201cc03904222a1424a80fd0952095453384d5020e1b3402c84f50a5e1464295809b0716002c56181c70a8a133450b87c710260094094846a80b31ac401cc0fd06b2080411e822f045200e402c8a8514ce10c40a18bdf09ca20043f8832904fe0be440a8a05098e1a243658bcb101a071c2838545142e2a243e683ab032e304419283c880730d6411e80fd12f606cc4bc803912e625bc07b84cd0002079401243c3838e285c695840681fb0f0c24080fd03ce00d41e5844107a206e61b981b90879120612383c304aa07f402c814281fb091c187835b06b200bc343802104aa03f4033848101760fc44548c79089d120625486b1162a15a41ab8cc487e317d436486870b7200941ac863b040206b43eb8e12878724c407e897b069625e40008535048e00941e188d881fb03f425c897284bf14d446c40fd86b609540698535048e009418786870b721724010894113a623a44f4835904ae0804017880101fa03d403388a309960de40948a470e161ccc0a2825f04d90eb636485f507e50d2e35884a90759) (ReplayFast.packedGroup 6 0x150c330812d854e152432e40d18d9a125401c85890e7a00942c588ee8197138c0658ab512e5032e02e802101962a9429a85c9006e27ac04a807f83ce0f2c1e8840305d6025c03f802c812b12a409682f50d6100de04a8aa5004a172429a88e90b72079c068811d006e2502068c039060e17f46c585ed074e009a065c0210006032c08e8ab5004a00e404a849500ba1cf4439898f11d203444f581039b161172068c3070d9a1a242fe838703ee29aa065c0210006025455a898f10e600944a089d301a2070c081802703b6032a081c545099218ec36687a105ca07243d187a7038220a43e585091666326c1db84de81a3250401280210d9a1a541d8846d156223a2065c0cb07820efc5bc8d92819734e41e38349055e0a1c0b482e70059025602e8ab513d100de364868916be11b2001c0cb03c2032c26d8037000602540688a9713d5034626d805d0d0e00942dc85c9068609a44f489411a46034425486b1162a14645c940d184ae067415687351406217204ac095004903060688392812b032c01b8003004204d404a80d90c76030206cc05d128903060108003026a00dc0658095126200dc06580030042251c10b84db018224f456880271c1a1f4c3ee88290eb603640e1869505761424069841e81b307f401a86cd0b1502562bf83750666025431d8d5f0076006204ac05d12ee06844fa83b1012a1aba065c0370042017409a88671396044c55280250b9218ec4e3893b00330dd400c4037806e0a3202ac31d07a100de00181e1006e009c02181fd162a1ac435785191562009402e80590042236c42088d518fe0ccc0bc836d11d20e846f9809105be2b043e9825b06c611dc23888290985010e55888ee806f000c01b897912da2fec5c74037806e136c0218b8f11dd010e08181db0a2d00de4e688e3062e0c7446b400389c6008401b8055000625b402182cb0421010e01080cb122a1b2434486990b4a010c4b985f50346206c4108823144220a43eb87eb01b204264f6802481b3032c48a8855004a18ec2bf85bb18ee30cc6f981a5012706ac121404380862a7446c4043819632f401080cb122a009c42a89650d921a2406c875f0fc220b401280cb122a31dc4b78931070212ec2394003804200dc02a809300060a3401b80930d0e008402a800300421b24344805d004a17244e38043042e08a2001c6870b72079c01086c90d12009431d8109081e0ef400184f5059614fc0b7844718ed04260f386c90ae603340ab8103026605bc0db81b507ba000c1e784f508de0bf45f08a6d0ccd024e343811d02260424205829e80ab017409a8059139625dc0d08d6303ce0eac4a280250b720f3c1d882fd038600d45428541023900de010805d026a02c402a803700b225dc0d0894504420ec40e18035150a047419983750746083c2174037804a008405880370d0e17244b9809313a5015602e80b10042019c4e5896d00aa070c0f788e3151a009405789c683df044c34c802100aa2bec0e18687004a16e402e89cb10ce02c42b685c9138d01564b686870b72044c02e89cb006a17f41d18db310421f5c0f788e300aa00920f7c05d1396044c54680251be6271a0a9c3b108d9024e110815300421a24049820482a700842fe8039023a024c0548153004d024e05880930041054e2fe82210bd2040c0ed8153095e14b428d81ef00ea002c0c8831f169107be11381f903de0be41fa8800844f00e408e80b103862bbc049c81b1052024c012422189ea141c0138211820612ba102c0b10d4107de2df863b1036208c51087eb0606199a0f0ca85023900de31d86890bea15fc2dd80370b221f4c3eb882910421ffc35f85590d4100de2dd857f0bea18ec34483e107aa07843508b8d1036208c4128b39007a288441487eb0f9a079401b85af0d7e30cc2a1865f14fa0ffc2af87891669078627a8507096a040c01341cb839625840a5419d87420c5c01341978596009a0c4c3a50a1603b40c440d9874a280c06c4171860e083c2ff414983c2009a096c2f30a4103960e18217057d02b6171866105aa0b5c44b40938d120522013c05d1196233c04986cd004a18ec0b888ad0b7e009c46688b31186095c0568527118e1fec25086ae8127009c46688cf00ba232c012863b02e222b4049829b0d0e22cc05685c9118d02b612b8de915a21f8451287d500722f6c08e4093919e00940b888ad00ba232c44388b306f20d7c12b82470126291c343811d0e66172401c8d05118d009e012805d119615ec0568027004102b605680e5118d009e02e88cb004e047401c85fd02e222b4183868914d6151446140ad80ba232c0b888ad004e047401c80250042026e364858a804f009402e88cb119e009c4638171115a0fdc4594027918601744658025119e18ec3648689013604d40b888ad0b7e20f445983750666095c59185710a8a348429385c9106a20c43e3881b0ece1f94013838108e6230425b812d0a0202b204dc09b01cb1724258409b82e2026c0b288c08137233c44380e51165024e02e88cb02e222b404988cd07ee231c2e482570666221c0b288c306be2304265801b1abe0a4c0738226812705c4456825700ba232c31d88870136024c463816509ee23041af820f0525024e0b888ad012607f4460409b80ba232c31d8171115a1abc35885e9032e231c0498a250952026a0cbc05d1196)))) (q (q (q (ReplayFast.packedGroup 6 0x5920b8c3a102e105ce2fc817283571b3c230405386f6085200ec01d00a506a619281cc834f0e8c13d4051804601420d0c4cf15d9058e1bd8162833f0dd41c0419980ba008a0c9c05d10f505e602e88a682df01744cb41678a5614820b2c0e1038e060201dc03b007a2e44426416381be011a0abc199004d05560e384cf01c21cdc2f283e10e1a1f240a5883b0add053e1b5847d03e104ee0c98026826f01742c48155097a009a099c16708c504ae1fc88a881e31a2410780f0824f1474013410f8a36009a021c383070a0a440b180428207270c094893a81a3256c4e9822b1281033614e814e8197115c4bb40c3928e2a0c477409d8d92024602e80588103043c013400591b2008402e8059007202740e180c31aca0d644748201000a23bc1ce8514800b000c061800506b6310402e805901021b342b44081818635944748359040202740e186950072020402e809100b1030e04e81c30d2a000c444800511c6017402c80c311de0d6406584cf0d9a033428886b1181213d401388d5038e23941d88d66819b017402c80c311de0d6406586cd040202740e186950072020404888e88197032c28886b11c2e2c5429c40cb80720914017835a81870d6402e8059007202740e1839d0402030c120851511d1030e00288e3007202740e1805d00b21b2434a8003111202043f78c090186009a04ec0031112001447180390102017402c835b06b200bc04e87ef048a3024093802711de1a2436480c387e6239204ec35906b6000c0028c4103f6027447783190d6102761ac82011aca23a401c808100ba016434486c9012308a40124005800a299c1ad8a0506b204443f781fb012223bc3fc86b0812302444748495084e2a14444803900ba01641d380cb11ca0d040104005950a222402e80590072070c00282fd06020c2446c8a67012223a41e483d106b6043c01380c311de032c3598acf0139032e13e83f10041030e0d780c303d607f2061c08f0789027642088db01a6043c08880270fde071c28381ed041102465338d650a221c443f74005804202444778039073a2a14002409180422a140b288e911ca00e434a808100ba01640fe837d0049020602e80590bd217f435788ee800b017402c86c9004a1a3c420826f00c623a409f85650dfa082c00280c30aee0b8418483b504e100161d880c30049000e00180cb000a01fc08e805d00462514028802480ff017400289770046000c24a803901761a64008807e800b0014012404388461cfa002c05d026a02040028043023a00e40d9825d03ce0f4422082eb17ce14dc1744043800a070c02180810196008404e82ab004e0e5c04881e7062a110421e409d8d62010a048c63b126208fc2ba40838ad2009a002c0430102032c568808301221f743ad86b10196027408e821d00060174155802701da0e841aa8333000a24c204ec05d026a06cc002c00500fd024604e8e0c81071ac43578357006a04da040c0210c76032c2dd857f0086000c2c484950d9a01843488693019a047456880910d6213d40688217043e083408187e114421f8c50787d50ff620bc3f68591023619841f1847708421d2c18680810106138427d855d182d040e0658021000612542c4804300c21a540e180cd023a1a443498ad10d6213d406882170cf2040c19c88e4820716ec31d87090afe2e5c068820d043e1b342a284c91ade0f8c2708c170f46092c09583ba81a31b3431d85bb0afe383416287d30fb61f5c51088290f9a1ffc5cb8b650e120b6408d8aff08ee11c42a484c30842067c3c3856709920ffa048c6cd0c7616ec6f980910c3e2b043e9803d06020c24238824b144220a45b287090a9a108457f84c30f0e06a41ff84c9164d033602e810300710186366813500c2047401c81b30bf2027411440618c7615fc030882d106220bc50787d50fca033424584c90f761ac456884f51c1a0d1c24f40cd927a2b7455888e480c318ec284886b15a21b3431d86bf0a921b0428480cd17b60182066c5bb0afe1f4c3eb8a210ffe2d940d2811b07fe11dc11c40618c7616ec2bf8df31c1a1fb42c8821f041a01843fd8336815f0b5c33040618b7615fc5108b6502760ffc1938dad0f0d010e06580030042034408e80430d9a018434485f5070e206c4108823144220a43eb87eb004a15fc2dd863b1be627b45cb8c771866046c3308549034a11dc26940619562008400180cb11de21fc068811d026a006600c80248087008400180cb01a204740218535004a23bc43f8135003318ec00c894680af176460140438086008400180cb01a204743648057006a070c03080af0049018601a81c3029a0cd401086c9019617d417b881b0ed620a40d38c8910461fac14d868703ce000c030802709320f2c22081b880c316e42fa86c90312085c01288410af9015e01080030196010c14d80d1023a015c49880cb0042068c413875b0536000c199894d11b2175403081330402088c1188355063603b40ab80cc8267378c17e86fd0049015e2d281dd00ae09aa021c0cb0042010c00180d1026604720abc1dd004d04ce10e83a30a29010e0128021019617e431d804281a300e42fc80d10536009431d83f10087251c512804281a300e42fc8589092a017436680d10d120e1c40d88211046288441487d70fd61cf40128b750afe18ec706811b18ee30cc5cb8709034a) (ReplayFast.packedGroup 6 0x1b44f58149128200dc001827d032e228c1ee811f0a7e008436482d314be034201bc9c7128201b44f58079124a0e644398021006e228c04289d2806f01b401b89ea80fb25cc03dc149092101b64b9894100da256c03c8925016601f44518095138e274c26686b103de037c0e38c1907620082036c0b300fa228c0368095138e274c26686af00ba01ec1528079124a1ac40a3845501be071c5c98c190bc60eac1e583c907120e4204ac941016601f403c8925012a03d2059c53500d9025603d807d114601e4492819d0d6213d44a089d30037039c00d407b80fa01b43578079124a0db41678b930fbe025403d86b1138e02cc4ad839702a102ce05982bd11f901f6558806d9282062c05b800300da01f402e8b7480fb23a445180c1138e051c02e89e900f224941bd81630eae1b9c03e80248317250447480b700ba27a4183800300f224945dc81fd00f22494199805d11d2228c1bd82a9004a2dd464a41519282030603c80f5124902de03c806d1a4601e4492894106661abc1b682cf17261f7c4e3809500f62e9c4e9406d80f2348c036407d84ae0ab2036c05d0d5e01e449289d3031a01b40ce82a507421ac424a84f503ce2e4c2f180c1128201f445182a90037006c67e407d80ba076c21983cb05d60ba405b815101fe03cc0c5807d05f106363578079124a12a41678b930fbe025403d89c701da0e5c3d081c30f5a1d6c37589411452071401a8bf682fb2ac4451411f80f224941bb80031145044613e8092819307b403b8156815b077c016409787920f2c189832e80f3017401c89e9012e27ac5d880ad11d20c1c00188a300ba27a44c7887300420094364807912810206040835a815b14d402e8039012e27ac5d88003157e032445188010bc2044408589c7074e02b2064c05d0006228c01c809713d62ec4533835b138e03e41d389d3036e1a2401040ad8162133c3d5848b13a5025e0648abf012e299c05687111001025e04b811f024700e402e86b10d5e2c541528190819323a4358835b09ea274c03f88a3012e047c06480d3004225041bc83c2812f25cc02e803906b60d6407c879d015a1ac409381e7031606345c983cb07a201f404b82eb0789047e041803903fa000c29a802e81931ac408a80c9000600e40f8811f0d0e1754017411f848e045602e840113d1032602e89e9080207f2056c235044a200203dc6af0d622c541b68127172500ae16682c9005601ea038c07108aa11241768252812702040cb84ae80db070c1ca811c805f0d641ad84f1005e045202fc19505720e42000c02500da00042e48972800300040104031882e104402f83fc803b17d435186a103560bfc17b85bb034e15fc32f84770ac2158c018870b0fa6384c2c8834d003a052a018c5bb0cc215fc50f8a21015a37a418682590e961cec6d78420800300042dd80c9122a048c4bc811f02fa2ac405081a7126209a42fa857f10aa1a2402382f70062252a023c63b1036208c51088290fd627f463b8093186500c609189790d12011c4b6800102fa032448a81c1165e1a846b684f5001200c427584ae823f000409189790bea16ec064891510aa23645ed87d30fae20a441087ff00421b2434483f70c76047a004c297001205b41c94123808e25b426b8025152e032448a8973024623642ea806c8193011c064896c8383011c26b896c8247085c2bf800102461f545688266828f07bc35841238002048c31d802082471f8456e8930810f11ac385406d808e387a024c0b10491011e02389730b9200940248087122a00044b28855156a00844b786871126375c498812f048d011e02380031125011e00080470bea2b444bc4047810e245402488d9042e01b44bc804701972f6c012404786f6039c3ee87db0eb628ac35884f516ee133c1a5804703e101b64b7804911b20004043891501ce17044b28855099631941f283e300da132c07382170b821d443ac8757049628ac509828317b6099c228812309b901260108049019625cc04389150002259442a8ab1112625bc0ee89308093032c4b98003112624c40248087122a039c000802112de006c67e81c10b2d01260438915048e24c419980031126039c05085d5019625cc4b2896f0916132c00d8b4f07c200942bf826f082e01240a3870b064e0d1401041b39b4604ba065c5cb01962a9444940cb92620094000802112de259442a835d025e14d2043c0250042021c00081b312ca2154498835d025e25ba043c25f000216fc01c805d0196008431d8247036624c41ae8257161225cc2e4826f010e1ccc3fd826d04e6080402485a314b210620bbc17703d506460bb842c822b05dc08a407b82ee01ea013c191004d06560ca802683e30aac01341d383a6009a039c073004d063e0c7802680eb01d4013418b8316009a07fc0ff004d043608680268217042c013418d831a009a0efc1df004d076e0ed802683df14bc01340f381e6009a07dc0fb004d03e607c802682030404013407780ee009a0f6c52d004d079e298802682db05b4013416982d2009a0c2c185004d05ae0b580268307085c0c141ad8d9206b20f0c36506dd05860c38160825f1b3409741dd86ee0a2a045c39b011503c636480f08147017405141cd8b7e0a220e4c4c905c9070634483ac83730e6428941b789962baa00dc4cb003506d619a8424801b0ddc00641658a06)) (q (ReplayFast.packedGroup 6 0x1b342c58036807b00bc01e853503fa23ba01ec02f004a135c01e8aa1000900f601080230d9a00dc2dd857f0c76000c01e85f9023a08741d08df315821a9c3e9847708e20c045108829172e2d943848543008a0ffc28488bf0142022e6f28888805f00bc03fc02500421a240118037007a0e9c364871510461fac41087d7103620a451085f90c7615fc2dd8d15027e1bf463b8b971be6347c3848e190b220c24153811d08721c140028aab0a6900be012807f0042008c01b808b0b820c1c109803d0bf218ec2bf84ff144a1f4c3ee87d714421d6c3a387ff172e1c24331802f012624ea017c08b04d200f408e8003005d024e18383a101da05c418282b506aa11e4035897f0f3d022e01e8023006e01fc29a800511c6009408e821d074237cc07688d50fba0ccc589407f804a008401186cd007a022c049811d00fe048c4e688a913b2140c07081428127008401b80230b7615fc31d86cd1be62b0435387d30fb611dc2388301144220a45158b9716ca1c242a1804507fe1e8449d408b807a022c08e8123133600dc01e808b023a008401185bb0afe18ec36685f906b208041628e0d06020c243e987d7144220a43ff8b9716ca150c08d8471098601141dc83ff0a8a045a045c021006e008c2dd857f0c760e846f987d314422e5c384802100461b34199803715821a9c6f982df08ee11c418087d3144220a45fe83630985020601b857f004218ec19d86950ed6288441480d1070a2d94363848d02ba0ffc1a8854e80a3133c0e3850301c21c2c3d187c70296129457481a0807b0084011803700a21a24364803d0a6a022c00280c2807b008c01080510d921a2401b803d0156020408e403d804600840288037007a022e04d8024807b014406e807f000a2afc0498025004600843648689006e17e431d85bb007a270c284882d10621f5451387eb1c260a846d9403d806e008c01086c90d1217e42808387099e2e340f2803d130e022c49e40dd804600843648689006e030e08e80ab843a0e8c291408b8042208c3f588210fae206c4148a2100461b2434480370bf218ec2bf85bb1c2631dc4fe86610cbe150c09640518002014401180370a6a020c477808b023a0404012806d02b6110a045c535004a008c01b88ef060e17e406140518042008c366805101160014299803681172afc0ac808a812702ac1ad408b889e0d6a028c08b00a20092045c0370436008a028c037023a087401080230d9a00042fc8ac10c7615fc70686a708ee11c43e982fd060228844148b65172e1c242a1804507fe142434a805b0385011636687870f1a108420e86910a9231da011c03700ba0164109805101ba022c022802300421a24301800304fa05e44eb89450d0e00940948379014616e404980ef01e10376045805102ea0174011800303fa00bc045808281a31a5422d408b804200dc02e805902c6022c34483a70a0e0672045c00302f2058c0e3803700ba0164109802100a2064c0b7834302ea004435781130bd2001c4eb84cd01b20e6c02c837906760ec4068875f0eca1d0c3b68713060a0374045416380a201740b18699010202ea0b1c34302ea00440a3811280b70f441e481df006501460288037023a017404881730006016a082c021020a00da02dc17902c61d5c50984ff0049014608e805101220e8c01b860301b202341ba805a833b10ec012405181b2024401b811d033a01740288024833b0ccc1ba8175006e125402e819d02e6016a0d3c1850721066636785f50b820dec10b87fb100e1ff450f875b032200ec2828160832b086c01b410f821e32e20c8ca270faa2bca084c8210fae04220c6c57f0ebe1d8c3ea86e70fca07fc133418b84ae15fc19985c1042e1bbc5e387510eae28845098add0caa099a028c9cb00a224a20c4c12710d105f66bc89d882f712a43578b150d62049c06d8bc9007e21a2080c10106b505d602e89f4815b074c056415b86f234ca0accb150d5e01741918abf06b603e408582f882a302c417b411f8402378a03cc2cf00f1045635789ad0d610146028894481eb1abc35881270c6d03c601b857f16ea164a074c3990d1e280c3b68a270f4a0e1435480d302b605ec27a813a81a325145b789d6818302cc0ac81788167085c2e085f5031102160738c4d010902562fa8399037e0bdc47182c1104d01e61b68c7e80db0ecc4544037806e01b44f58079124a025401083a50006228c1a089d2812b14d44a088e9006e01e4492806d13d6000c451800d0ea2287c012819f0252274a01bc079124a250405980d100da27ac0108689128200dc04a805d0332030440d8829004a18ec28489d2812b01e404a892481a300844a080370006228c068819700ba01e4492837700da27ac1d180c1104e1d6c50880d304fa12ba068c079124a000c4518037004225041bb833300da27ac1d189c71816282c410805d018301e4492806d13d60e8c4f48bb11b650256199806d13d623a407880948167348c1bb817c812b01744f4407d80e601c40748026806f01e401b80031bca228a01bc03712e6025403e803792b6000c4518021006e04544a08cfb13a501c60398157004e05b40b5840d088a01c405940b783b60f1c1b9816907220a5c15c8027032a03fc079817481670a5c0ba409583be074c0198373079101f6248897280bf05a402f403780fa25cc4ad805d13d2) (ReplayFast.packedGroup 6 0x1fdc2a289d6807f00dc00d80230072047402e800d00421b2c34480c1007e05e42fa8109070d00fe0118039023a006c01f8375126600dc00d80230072047410b8021001a1404365868901b221342fa85c1032200943f087fd105a046c1818c76807f008424a800103b600dc00d80230072047410b805d001a140436586990432070c05b803300fa034c07f80f3009601bc046842e803f003401086cb0d1200dc30083e319e1006e24a803d001b008c006801b003e273435884a90199007e00d800d003e14d4471401f801a006c0e780210d92000c44e802300720474000803704d20dec04a81bf03860e9403d401b8046007c001801b00da14d401c8d3e803714d401f80230002007c001804d0a16006a026c03902920154045403f8006008c01c811d003e0dd4055401f80060004011801f00f600fa00dc0230072047446a88890036239201fc02300420034000801f0292015401c811d00ba00fc01b81c30aa205340268a31141620840d1817901b202144eb404d804600e408e8021006e0244444809d0129012e0108689006e1b242fa86a1104e20843ad87d702fe0d4a020c05f06e500fe00f803f0106251a01fc06d00460004083801f029200dc02a8041007e0092020c11511dd007e0118001003e0ebc04b81e30921007e01b80210386007c025850b0056047407680b301ca06e40b7819302f21d443ac87570bde18045108a2b1426177412386870b720094075857f14ba123424780408097070c00f8037004601b408380e50ea21d643ab8a2b1426032c0118107006e09a42f4839f00ba1ad409e8b7509ea0d5c075804b09523142025c33500421a54645876b143e0e5c011814f1682057c151844b049e015a00fc037003e142c015811d01da06e42fa80908057008c01c401f80421a5401b8001004601b40708107072e0cd465b87510eb21d5c50f876b191628ac509802b0096017402c86b109ea33f4027814f08962d0416d81f3003e0134090821f07ca128a00fc0370bee17ac00f404f80aa235200fc335072e008434a80230762053c22582db003d00ae0118001020e0e5c65b875714261d6437480e1006e06f40eb832f03d20dcc025805d00b2013c27a82f30302019403c802b058e17a410080c680f3000401182f1012d013e358804a809b00841d88080809714d44774043804200dc27086d7095631bc18584628083138421080c4801b0004001800c803f07cc021400d80f2008c00f827d001a065c0a48111023a01041de80250656036402581c3029a0412025c37f006606a41e64041801a044408e81490046065c13e801f00f200dc2e080af0732070c03a80d3021a136407d807906f6008436480370bea170410b86890d321254011804106661bbc0c18b230ea21d643ab8a0b0ebe1c3439a882d0e82284c410803b18e62d441338cb30d4219f421f845f09d2139c5e183b903c21bec1f3804b009a12cc0a0400d8046041c0118079016a05e406c83790042064c01b801f042e00343a88757004a028c50f8a210dce16f45908257167606941dc8bb7009e022205ac023020e01e401b85c1003e0e9405740418082204a057c03700f2085c00f80210bea1b2467481bf129a02ae1bd888e803f008c083802300ba007c055806d00f200dc10b837b004a0634103819e803f007c4fa40ab928e0a744a3809f8d6a1f7c06d401f853a1f7c00f4079800601e203ac00900e901e604880370a6a008c03c88ef0bea0084444827d0072047401288d5032a15fc31d809b035a065c3eb865a80f30a743ef80790d69026e01b8021074a003451681a280eb055c25a813b00ea05ac19f4093852a0bea01ec021006e00f403886890d96024c048800511b6210447188890bea04741c384cf1bca039c40d882710461024678846910521bac3f5821f041a16341f1848d091e027c0e584e1036212ac16b8c6e812701c401e8001004600e4048811d012624ec0488023007200f40008071023a024c44e80250122008401180391bca260c43380370bea1b2c344857f0b7618ec023801d0ff620a428489c2812700dc2fa802300720084365868904060e1c2678de501ce206c413882110461024678846910521bac3eb87eb0b1a0f541f1848d091e317404f81cb1636046405786c0811f133c28086cb0d121bd45ea870d0f9220b404f849680e300f4010802300e2024400288ef11c62224366811d022a071c0e488e480e30094048803d00e227344548947004600e408e8021133621fc01b81dd13b101fe0f3818880e3000401184bf00aa06bc03881770046015405a808f063a175470240718046015425f83ab006e16ec2bf80210d9a0c7402d81df0386143461f882d0faa13440c786b0808b00b414a8390807b008401180370072047401e86890d96011404888db1082238c2fa8501070e206c4108823104a086c01288290f4e1f5c3f587cd023618ec59c8c3318ee384c330855f182e2d2c59a4045804a00f401b80910bea00840008023063a1b2c3448699007204742bf85bb008a219c49d8047015236cc0ed8afb08a600cc039807106e214ea022c0370bea0004011831d00421b2c344838710421f5c08f8e12807b00840008023006e024455888ef11c6009403080351c0100be284893c804701fc0178021000600f41348025004601b40fe894706f204aa011c0210046))) (q (q (ReplayFast.packedGroup 6 0x251c09789d88033047400d80ad001a015402e801d0066009c0e1802d008a0a54011816d030a010c325826500310076012800d006e18ec0e983730d12002c0508053008e0c442f4824d05de0b1c0c280450386054440d8a1f10520dac017401b803a003402a811d00360eac0128689006e11b4619888f127624f44168a0f0f79006e08e801b0039009e012802706ea0ec44d484890a02073a00dc0250d12003402a800b006e0f1c00d81c302a6009e447844d1275006e1b9804102d2009c1c88131056e06ec277801a806f01740e7817910f6265c05c401d823a01540068091003a00ce47180fd11a9009e013803700ee103200ec0250d12002c0508053008e114c6f085e9075600cc61981c30aa203a4416400d8016017400b84d704de00d400680308033077c0e980ad00660dcc049400d80a6003400e801880b7223c44f8333046d01660e381c880af03e41ad400988f61a74004404d874235f2020c0cf0066010201bc16d071e0134013401b806e103200cc019003501160ef81d30066011202ac0b10d9a05d2003c137000d014e1198006809f1284003404b89ee001a023c279000d010e2608006807f385c003403d80d2001a01bc263000d00d6031800680573594003402996ba001a011c331000d007e3078006801300241f4401d85a2001a00dc5a7000d00661f68006802f0fbc003400d8b9a001a005c5c9000d00262c48007804600640038983001200a43ef84a9002a002c00b4009800e000c00440078032006c49d8007003a2272003c019000e00840118039023a003401e8375006e073c3668001006a270c07281d50385007600c801b000e00840118039023a24ec006803d06ea00dc10b80bd139a1ac427a81cf0d9a037c1e189c280370084003800d006e00ac08e80250036007c06c8de50d9a00fc4a383a5037e007201fc023014e027a00ec037000e003401083a50152010c336401b804a00ac08e802300ba000c00d803f00521f7c25480151792002c009801d197100fe003802106ea003401b8217017a05d445480df0315006e00180230122006c3ef84a9005200545e4800b0026007600e880c8053008c0b3401b806e02442dd8021001a1b342bf8007004600a400d803f0d1202a42fa804680530244003809b13b20076010800d0d9a001c2668545090604a40434007800200640108037000e0f5c4c1816f028e266c2fa80250b762d9451187ec802f004c1e94009804600e408e893306662254010800d07b60f641eb899b0d121e5c3d889ff130d001e0278055026a00340118021000e00e408e801d128e05d44778d0d0d9a005c00481c2803b00dc0118055000e00e408e8021001a007401488d50bea37940128017125e0e640a889890087159437e8827043e0b543ad8320803b008c02a8007007204740128091006e15fc1bb85bb003a00ec69a8b96803b008431d80370b7617d42bf8377001a1b2c34480190046011c0d186a1003a1fec40387fd144220a437587d517fa30cc63b8e1306d2155c2ad834d0289005e011831d00b5001e02a8023004200dc003894702ea0de401c811d066600942bf82071abd002667d89d8800f01540218023004a041c01b85bd004215fc00686cb0d1201541bd8217000e00a442685f5033206d431d826714c62022003c037042e01541bd800d00421b2c01183f70326066c0e1805d000e043407d8009002d001e011800d00421b2c01b821700aa0dec0cd83f700ba001c016804b13ae008c14c837b001a0084365809907560e32016c1d303be0dcc019802d052a069c166404b80ba008c02580c9021d012e01184d700e9010e00c800d0046008401b8867127627340e7803d06f21a243658039023a17d410b85c10666066459181d9009613e4282805702c2014c377899f0ebe1cd4416804308ca07d41278139176d015e0068021006e1d443ab88291426131463984208097003401086cb06f21a241998b23006e170410b85f500961a840c880d501c620843af87350fae11940fa8cb303c10156027802500aa000c454888f001a00843658689006e20e42bf8023007204740bc83f70bea16ec02386a102a213d426c80be80ab006449d89cd003200340118021006e00e408e81cf07ee00f2027c1470032008c35884a900fd01360398032807f000c41c401f8006223a00dc0031151006600d800d0046017401c811d003227d407a800306c205e200cc037001a125400d8071004600e408e821700421b342e080190a0603b400f84cf06f631940e38bd507aa1f8438687c918ba06842b383030049007e0118039023a0064076800d092a006c03880370b82085c010801f0386154434a8397057615543a88757144213b45098ca908a21e1c1ff8b650049007e24a8001004600e408e801901da003401b801b00e200d444786ef0eb2227c51587a08033003424a801b00e2006409a801f004600e408e803702f6009200fc037001a125400d8071004600e408e817d128d006601f80210046000400c801f0d2a003401b888f00c2009201fc0230072047401084950002006400f800d0d9a006c03883750a51007e25481c30d6200d41424019804600e408e800d092a006c0388021006e21fc00c401b8042003401180370d121b2c280801b00ba00e408e8217007e133c0c380e706f610245ea816f0326007c2f7882d011e) (ReplayFast.packedGroup 4 0x1514366846b0e16003c35786b1003e01fa003c00b00062a9402e81cf000e229a004c0250a06071c26783330d9a18ec1d0804d15922d145cf849b0eb21f244168679091a049437484670fa2006461940038006002c25840038006003400488a9003627340708503038e00844ec805501ed0026012800b00ba00340588507003a0474083826f0042005c34480bb0c761acc2fe881b105234844e1889f02aa00240508004803b00341d2801b003a008c01083a501ae18cc44e40239386227c1bd8048803b003400d83a5003a00cc00d80b10142008458e80d7113900764e1889f11ca0284024401b84de005e01a84d7002e002c02e8031177e12b2004c02501c2133c1d385070d96073455b851f104e20843e487250f4e15bc0b284a5194601ac0528008803304cc673400d80162a9400584b1004a0174006826f003202ec0108029082a006c002887f133622a403389d906f204ba00dc0b1004200ac02b80390052001401283070bfa1a24535835b0a8a042c406400d80420094006887f133605d44548de504de276400c89cd025e251a006c00d023a09bc00c802507461a2402a80370c7617f40e686a30066206c05088290a12227c21a89c28033002c02e801709ae00d40188429085607b41f5400d804a00640ba88a91bca00344e6899b10fe)) (q (ReplayFast.packedGroup 3 0x336c6948b7f03a214242b5889f1586071c0934007801612c40108025023a0034001826f00162a9400b8007009618ec3668009001e083c18385bf0026367c00a888f00b224f200acd770049004e012800304de002c5528017000e16fc025820f001a1abc358803f162a013c27a812718a22f243fe8375099e039c5ea400f804a222446a884111b606cc4724009800609bc0058aa5002e001c366800d00960284007805b1b3e01440e38a1f039200ec004893c801f0094001803d00162a9405086b1007e2c540938015002631445618bc907a61dec097400d804200940058003154a09bc00b889d13861334081850f000e) (q (ReplayFast.packedGroup 1 0x1a6402e800b154a001c35786b10d0e008401f8b1509ea131c26b82470836019c1ad80050022034c2df863b0d9a013c3fd87fd100a092c4148a0f0f9a) (ReplayFast.packedGroup 0 0x80250006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478474 : (runProg 6 (evenMask 217) (s2478474,get4 s2478474 0) p2478474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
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
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3892 := (m.bitC 63 5 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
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
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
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
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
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
  intro h32 h58 h60 h92 h94 h100 h122 h123 h124 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3829,(R u1 Z15 1),(R u1 Z15 1)⟩,Z864,(R Z1788 u36 36),Z2770⟩,⟨⟨(R u7 Z312 7),Z3936,(R u7 Z312 7),(R u7 Z312 7)⟩,(R Z1021 u92 92),(R u100 Z2054 100),(R u57 Z2928 57)⟩,⟨⟨Z478,Z4008,Z478,Z478⟩,Z1186,Z2341,Z3390⟩,⟨⟨Z678,Z4084,Z678,Z678⟩,Z1451,(R u57 Z2493 57),Z3633⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3876,(R u1 Z45 1),(R u1 Z45 1)⟩,Z887,(R u37 Z1880 37),Z2796⟩,⟨⟨(R u7 Z335 7),Z3953,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1072 u69 69),(R Z2141 u58 58),(R Z3179 u58 58)⟩,⟨⟨Z496,(R Z4026 u107 107),Z496,Z496⟩,Z1221,Z2367,Z3455⟩,⟨⟨(R u7 Z714 7),(R Z4102 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1517,(R (R Z2588 u113 113) u122 122),Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3899,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z910,(R u37 Z1911 37),Z2817⟩,⟨⟨Z386,Z3971,Z386,Z386⟩,Z1114,(R Z2194 u59 59),(R Z3233 u59 59)⟩,⟨⟨Z567,(R Z4044 u91 91),Z567,Z567⟩,(R u57 Z1253 57),Z2383,Z3525⟩,⟨⟨Z762,(R Z4131 u127 127),Z762,Z762⟩,Z1582,Z2660,Z3752⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3918,(R u100 Z187 100),(R u100 Z187 100)⟩,Z943,(R u37 (R u7 Z1971 7) 37),Z2881⟩,⟨⟨Z453,Z3989,Z453,Z453⟩,(R u7 Z1146 7),(R u124 Z2268 124),Z3327⟩,⟨⟨Z606,Z4063,Z606,Z606⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2446,Z3575⟩,⟨⟨Z800,Z4149,Z800,Z800⟩,Z1712,(R u101 Z2729 101),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3833,(R u65 Z22 65),(R u65 Z22 65)⟩,Z869,(R u100 Z1859 100),Z2780⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3940,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1028,Z2061,(R u57 Z3106 57)⟩,⟨⟨Z482,(R Z4012 u115 115),Z482,Z482⟩,Z1198,Z2346,Z3425⟩,⟨⟨Z683,(R Z4088 u107 107),Z683,Z683⟩,Z1487,Z2541,Z3645⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3880,(R u65 Z66 65),(R u65 Z66 65)⟩,Z895,(R u101 Z1891 101),Z2800⟩,⟨⟨(R u7 Z340 7),Z3958,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1079,Z2158,(R Z3183 u58 58)⟩,⟨⟨Z503,Z4030,Z503,Z503⟩,Z1225,Z2371,Z3470⟩,⟨⟨(R u7 Z722 7),(R Z4117 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1524 u32 32),Z2597,Z3712⟩⟩,⟨⟨⟨Z141,Z3903,Z141,Z141⟩,Z915,(R u101 Z1933 101),Z2836⟩,⟨⟨(R u1 Z398 1),(R Z3975 u115 115),(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1124 u94 94),Z2224,Z3266⟩,⟨⟨Z571,(R (R Z4049 u91 91) u127 127),Z571,Z571⟩,Z1300,Z2392,Z3545⟩,⟨⟨Z773,(R Z4135 u115 115),Z773,Z773⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),(R u124 (R u100 Z2687 100) 124),Z3759⟩⟩,⟨⟨⟨Z263,Z3922,Z263,Z263⟩,Z970,(R u101 (R u71 Z1997 71) 101),Z2885⟩,⟨⟨Z457,Z3993,Z457,Z457⟩,(R u71 Z1161 71),(R u37 Z2285 37),Z3337⟩,⟨⟨Z628,(R Z4068 u32 32),Z628,Z628⟩,Z1358,Z2460,Z3585⟩,⟨⟨Z804,Z4154,Z804,Z804⟩,(R Z1735 u36 36),Z2753,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3841,(R u65 Z31 65),(R u65 Z31 65)⟩,Z876,(R u100 Z1865 100),Z2786⟩,⟨⟨(R u71 Z322 71),Z3944,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1046 u5 5),(R u57 Z2076 57),(R u57 Z3116 57)⟩,⟨⟨Z486,(R Z4017 u91 91),Z486,Z486⟩,Z1209,Z2353,Z3436⟩,⟨⟨(R Z699 u94 94),Z4092,(R Z699 u94 94),(R Z699 u94 94)⟩,(R (R Z1497 u94 94) u125 125),(R Z2562 u58 58),Z3663⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3884,(R u65 Z70 65),(R u65 Z70 65)⟩,Z902,(R u101 Z1898 101),Z2804⟩,⟨⟨(R u71 Z361 71),Z3962,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1094,(R (R Z2167 u105 105) u122 122),(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128)⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R (R Z4035 u32 32) u91 91),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,Z1231,Z2375,Z3505⟩,⟨⟨(R u71 Z742 71),Z4121,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1566,(R Z2616 u59 59),Z3718⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3907,(R Z163 u36 36),(R Z163 u36 36)⟩,Z921,(R u101 Z1937 101),Z2859⟩,⟨⟨(R u65 Z424 65),Z3980,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1128 u94 94),(R u100 Z2260 100),(R (R Z3289 u32 32) u60 60)⟩,⟨⟨(R Z593 u92 92),Z4054,(R Z593 u92 92),(R Z593 u92 92)⟩,(R Z1311 u58 58),Z2406,Z3563⟩,⟨⟨Z785,(R Z4140 u107 107),Z785,Z785⟩,(R (R (R Z1658 u92 92) u94 94) u128 128),(R u124 Z2691 124),Z3764⟩⟩,⟨⟨⟨Z285,Z3926,Z285,Z285⟩,Z994,Z2025,(R Z2909 u128 128)⟩,⟨⟨Z462,(R Z3998 u127 127),Z462,Z462⟩,(R u71 Z1169 71),(R u101 Z2311 101),Z3352⟩,⟨⟨(R Z646 u69 69),(R Z4072 u32 32),(R Z646 u69 69),(R Z646 u69 69)⟩,(R Z1366 u59 59),Z2476,Z3599⟩,⟨⟨(R u1 Z817 1),(R Z4160 u115 115),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u100 Z1753 100),Z2760,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3868,(R u1 Z37 1),(R u1 Z37 1)⟩,Z880,(R u100 Z1869 100),Z2792⟩,⟨⟨(R u71 Z331 71),Z3949,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1058,Z2126,Z3158⟩,⟨⟨Z490,Z4021,Z490,Z490⟩,Z1215,Z2361,Z3445⟩,⟨⟨(R Z704 u94 94),Z4096,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1507,(R Z2567 u58 58),Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3895,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z906,(R u37 Z1906 37),Z2808⟩,⟨⟨(R u71 Z367 71),Z3966,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1105,Z2185,Z3221⟩,⟨⟨Z548,(R Z4040 u91 91),Z548,Z548⟩,(R u57 Z1245 57),Z2379,Z3515⟩,⟨⟨(R u71 Z751 71),Z4125,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1572,Z2647,Z3724⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3912,(R u100 Z183 100),(R u100 Z183 100)⟩,Z932,(R u101 Z1941 101),Z2869⟩,⟨⟨Z446,(R Z3984 u32 32),Z446,Z446⟩,(R u7 Z1139 7),(R u100 Z2264 100),Z3321⟩,⟨⟨(R Z598 u92 92),Z4058,(R Z598 u92 92),(R Z598 u92 92)⟩,(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),Z2437,Z3569⟩,⟨⟨Z795,(R Z4145 u107 107),Z795,Z795⟩,(R u37 (R u1 Z1677 1) 37),(R u37 Z2710 37),Z3780⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z3930 u115 115),(R Z294 u69 69),(R Z294 u69 69)⟩,(R Z1017 u92 92),(R Z2033 u36 36),(R u57 Z2924 57)⟩,⟨⟨Z472,(R Z4002 u32 32),Z472,Z472⟩,(R u71 Z1175 71),Z2332,Z3384⟩,⟨⟨Z654,(R Z4077 u32 32),Z654,Z654⟩,Z1402,(R Z2485 u128 128),Z3612⟩,⟨⟨(R u65 Z840 65),(R Z4167 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1758,Z2766,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3830,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z865,(R (R Z1817 u107 107) u115 115),Z2771⟩,⟨⟨(R u7 Z314 7),(R Z3937 u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1022 u92 92),(R u100 Z2055 100),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z479,(R Z4009 u107 107),Z479,Z479⟩,Z1189,Z2342,Z3401⟩,⟨⟨Z679,Z4085,Z679,Z679⟩,Z1469,(R u57 Z2497 57),Z3635⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3877,(R u65 Z63 65),(R u65 Z63 65)⟩,Z891,(R u37 (R Z1888 u5 5) 37),Z2797⟩,⟨⟨(R u7 Z337 7),Z3954,(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1075 u69 69),(R Z2142 u58 58),(R Z3180 u58 58)⟩,⟨⟨Z497,Z4027,Z497,Z497⟩,Z1222,Z2368,Z3456⟩,⟨⟨(R u7 Z716 7),Z4114,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1518,(R (R Z2589 u113 113) u122 122),Z3707⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3900,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z912,(R u37 Z1912 37),Z2824⟩,⟨⟨Z387,(R Z3972 u107 107),Z387,Z387⟩,Z1115,(R Z2195 u59 59),(R Z3234 u59 59)⟩,⟨⟨Z568,(R (R Z4045 u91 91) u115 115),Z568,Z568⟩,Z1288,Z2385,Z3528⟩,⟨⟨Z765,(R Z4132 u107 107),Z765,Z765⟩,(R (R Z1604 u91 91) u127 127),(R u124 Z2684 124),Z3754⟩⟩,⟨⟨⟨Z188,Z3919,Z188,Z188⟩,Z944,(R u37 (R u7 Z1973 7) 37),Z2882⟩,⟨⟨Z454,Z3990,Z454,Z454⟩,(R u7 Z1148 7),(R u124 (R u100 Z2269 100) 124),Z3328⟩,⟨⟨Z609,(R Z4064 u127 127),Z609,Z609⟩,Z1346,Z2450,Z3577⟩,⟨⟨Z801,Z4151,Z801,Z801⟩,Z1729,(R u101 Z2736 101),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3835,(R u65 Z23 65),(R u65 Z23 65)⟩,Z871,(R u100 Z1860 100),Z2781⟩,⟨⟨(R u71 Z319 71),Z3941,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1030,(R u57 Z2067 57),(R u57 Z3110 57)⟩,⟨⟨Z483,Z4013,Z483,Z483⟩,Z1201,Z2348,Z3432⟩,⟨⟨Z685,Z4089,Z685,Z685⟩,(R (R Z1494 u89 89) u94 94),Z2551,Z3647⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,(R u65 Z67 65),(R u65 Z67 65)⟩,Z897,(R u101 Z1892 101),Z2801⟩,⟨⟨(R u7 Z341 7),(R Z3959 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1083,Z2161,(R Z3184 u58 58)⟩,⟨⟨Z509,Z4032,Z509,Z509⟩,Z1226,Z2372,Z3488⟩,⟨⟨(R u7 Z725 7),Z4118,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1553,Z2604,Z3713⟩⟩,⟨⟨⟨Z153,Z3904,Z153,Z153⟩,Z916,(R u101 Z1934 101),(R (R Z2853 u115 115) u127 127)⟩,⟨⟨Z410,Z3976,Z410,Z410⟩,Z1125,Z2227,Z3267⟩,⟨⟨Z572,(R Z4050 u32 32),Z572,Z572⟩,Z1302,Z2394,Z3546⟩,⟨⟨Z776,Z4136,Z776,Z776⟩,(R (R (R Z1655 u92 92) u94 94) u128 128),(R u124 Z2688 124),Z3760⟩⟩,⟨⟨⟨Z264,(R Z3923 u107 107),Z264,Z264⟩,Z973,(R u101 (R u71 Z1999 71) 101),Z2904⟩,⟨⟨Z458,(R Z3994 u115 115),Z458,Z458⟩,(R u71 Z1163 71),(R u37 Z2291 37),Z3339⟩,⟨⟨Z631,(R Z4069 u32 32),Z631,Z631⟩,(R Z1363 u59 59),Z2461,Z3589⟩,⟨⟨Z806,Z4156,Z806,Z806⟩,(R u100 Z1749 100),Z2754,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3854,(R u65 Z32 65),(R u65 Z32 65)⟩,Z877,(R u100 Z1866 100),Z2788⟩,⟨⟨(R u71 Z327 71),(R Z3945 u32 32),(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1049 u5 5),(R u57 Z2080 57),(R u57 Z3117 57)⟩,⟨⟨Z487,Z4018,Z487,Z487⟩,Z1210,Z2356,Z3437⟩,⟨⟨(R Z701 u94 94),(R Z4093 u115 115),(R Z701 u94 94),(R Z701 u94 94)⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),(R Z2563 u58 58),Z3665⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3885,(R u65 Z71 65),(R u65 Z71 65)⟩,Z903,(R u101 Z1899 101),Z2805⟩,⟨⟨(R u71 Z362 71),(R Z3963 u91 91),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1098,(R (R Z2168 u105 105) u122 122),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4036 u91 91),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,(R u57 Z1239 57),Z2376,Z3508⟩,⟨⟨(R u71 Z745 71),(R Z4122 u115 115),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1568,(R Z2618 u59 59),Z3719⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3908,(R Z164 u36 36),(R Z164 u36 36)⟩,Z922,(R u101 Z1938 101),Z2862⟩,⟨⟨Z440,Z3981,Z440,Z440⟩,Z1129,(R u124 Z2261 124),Z3317⟩,⟨⟨(R Z595 u92 92),Z4055,(R Z595 u92 92),(R Z595 u92 92)⟩,(R Z1312 u58 58),(R (R Z2434 u107 107) u127 127),Z3564⟩,⟨⟨Z787,(R Z4141 u107 107),Z787,Z787⟩,Z1659,(R u100 Z2692 100),Z3775⟩⟩,⟨⟨⟨Z287,Z3927,Z287,Z287⟩,Z995,Z2026,(R Z2910 u128 128)⟩,⟨⟨Z467,Z3999,Z467,Z467⟩,(R u71 Z1171 71),(R (R Z2325 u105 105) u125 125),Z3353⟩,⟨⟨(R Z647 u69 69),(R Z4073 u32 32),(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1367 u59 59),(R Z2482 u128 128),Z3602⟩,⟨⟨(R u1 Z823 1),(R (R Z4161 u115 115) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u100 Z1754 100),Z2762,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3873,(R u1 Z38 1),(R u1 Z38 1)⟩,Z881,(R u100 Z1870 100),Z2793⟩,⟨⟨(R u71 Z332 71),Z3950,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1060,Z2135,Z3167⟩,⟨⟨Z492,Z4023,Z492,Z492⟩,Z1217,Z2362,Z3446⟩,⟨⟨Z705,Z4099,Z705,Z705⟩,Z1508,Z2580,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3896,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z907,(R u37 Z1907 37),Z2811⟩,⟨⟨(R u71 Z368 71),Z3967,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1106,Z2188,Z3226⟩,⟨⟨Z549,(R Z4041 u91 91),Z549,Z549⟩,(R u57 Z1248 57),Z2380,Z3519⟩,⟨⟨Z754,Z4128,Z754,Z754⟩,(R Z1574 u32 32),Z2648,Z3733⟩⟩,⟨⟨⟨Z184,Z3913,Z184,Z184⟩,Z935,Z1957,Z2874⟩,⟨⟨Z450,Z3985,Z450,Z450⟩,(R u7 Z1141 7),(R u124 Z2265 124),Z3322⟩,⟨⟨Z599,Z4059,Z599,Z599⟩,(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),Z2439,Z3570⟩,⟨⟨Z796,(R (R Z4146 u107 107) u127 127),Z796,Z796⟩,(R u37 (R u1 Z1678 1) 37),(R u37 Z2716 37),Z3782⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3931,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1018 u92 92),(R Z2034 u36 36),(R u57 Z2925 57)⟩,⟨⟨Z473,Z4003,Z473,Z473⟩,Z1177,Z2335,Z3385⟩,⟨⟨Z659,(R (R Z4078 u32 32) u127 127),Z659,Z659⟩,Z1408,(R Z2486 u128 128),Z3613⟩,⟨(R u65 Z843 65),Z1763,Z2767,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3831,(R u65 Z19 65),(R u65 Z19 65)⟩,Z866,(R u100 Z1856 100),Z2772⟩,⟨⟨(R u7 Z315 7),(R Z3938 u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1023,(R u100 Z2056 100),(R u124 (R u123 Z3086 123) 124)⟩,⟨⟨Z480,Z4010,Z480,Z480⟩,Z1194,Z2343,Z3408⟩,⟨⟨Z680,Z4086,Z680,Z680⟩,Z1470,(R u57 Z2499 57),Z3641⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3878,(R u65 Z64 65),(R u65 Z64 65)⟩,Z892,(R u101 Z1889 101),Z2798⟩,⟨⟨(R u7 Z338 7),(R Z3955 u115 115),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1076,(R Z2143 u58 58),(R Z3181 u58 58)⟩,⟨⟨Z499,Z4028,Z499,Z499⟩,Z1223,Z2369,Z3458⟩,⟨⟨(R u7 Z719 7),Z4115,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1519,(R (R Z2591 u113 113) u122 122),Z3708⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3901,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z913,(R u37 Z1913 37),Z2829⟩,⟨⟨(R u1 Z389 1),Z3973,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1121,(R Z2196 u59 59),(R Z3236 u59 59)⟩,⟨⟨Z569,(R Z4046 u91 91),Z569,Z569⟩,Z1293,Z2388,Z3531⟩,⟨⟨Z769,Z4133,Z769,Z769⟩,(R (R Z1605 u91 91) u127 127),(R u100 Z2685 100),Z3756⟩⟩,⟨⟨⟨Z247,Z3920,Z247,Z247⟩,(R (R Z967 u91 91) u115 115),(R u37 (R u7 Z1974 7) 37),Z2883⟩,⟨⟨Z455,(R Z3991 u107 107),Z455,Z455⟩,(R u7 Z1149 7),Z2276,Z3333⟩,⟨⟨(R Z621 u5 5),(R Z4065 u32 32),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1347,Z2456,Z3578⟩,⟨⟨Z802,(R Z4152 u127 127),Z802,Z802⟩,Z1732,(R u101 Z2742 101),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3837,(R u65 Z25 65),(R u65 Z25 65)⟩,Z873,(R u100 Z1862 100),Z2783⟩,⟨⟨(R u71 Z320 71),Z3942,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1032,(R u57 Z2070 57),(R u57 Z3111 57)⟩,⟨⟨Z484,Z4015,Z484,Z484⟩,(R Z1203 u32 32),Z2349,Z3433⟩,⟨⟨Z691,Z4090,Z691,Z691⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2557,Z3651⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3882,(R u65 Z68 65),(R u65 Z68 65)⟩,Z899,(R u101 Z1895 101),Z2802⟩,⟨⟨(R u7 Z343 7),Z3960,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1087,(R (R Z2164 u105 105) u122 122),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z512,(R Z4033 u127 127),Z512,Z512⟩,Z1227,Z2373,Z3500⟩,⟨⟨(R u71 Z733 71),Z4119,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1564,Z2606,Z3715⟩⟩,⟨⟨⟨Z155,(R Z3905 u91 91),Z155,Z155⟩,Z917,(R u101 Z1935 101),(R (R Z2857 u115 115) u127 127)⟩,⟨⟨(R u65 Z415 65),Z3978,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1126 u94 94),Z2230,Z3272⟩,⟨⟨Z583,Z4051,Z583,Z583⟩,Z1305,Z2401,Z3550⟩,⟨⟨(R Z779 u32 32),Z4138,(R Z779 u32 32),(R Z779 u32 32)⟩,(R (R Z1656 u94 94) u128 128),(R u100 Z2689 100),Z3762⟩⟩,⟨⟨⟨Z267,(R Z3924 u107 107),Z267,Z267⟩,Z992,(R u101 (R u71 Z2000 71) 101),(R Z2906 u128 128)⟩,⟨⟨Z459,Z3995,Z459,Z459⟩,(R u71 Z1165 71),Z2299,Z3341⟩,⟨⟨Z635,(R Z4070 u32 32),Z635,Z635⟩,(R Z1364 u59 59),Z2465,Z3591⟩,⟨⟨Z811,(R Z4157 u127 127),Z811,Z811⟩,(R u100 Z1750 100),Z2755,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3861,(R u65 Z33 65),(R u65 Z33 65)⟩,Z878,(R u100 Z1867 100),Z2790⟩,⟨⟨(R u71 Z328 71),Z3946,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1051,Z2117,(R u57 Z3118 57)⟩,⟨⟨Z488,(R Z4019 u32 32),Z488,Z488⟩,Z1212,Z2358,Z3439⟩,⟨⟨(R Z702 u94 94),(R Z4094 u115 115),(R Z702 u94 94),(R Z702 u94 94)⟩,Z1505,(R Z2565 u58 58),Z3666⟩⟩,⟨⟨⟨Z87,Z3886,Z87,Z87⟩,Z904,(R u101 Z1901 101),Z2806⟩,⟨⟨(R u71 Z365 71),Z3964,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1102,(R Z2169 u122 122),(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨⟨Z546,(R Z4037 u91 91),Z546,Z546⟩,(R u57 Z1242 57),Z2377,Z3509⟩,⟨⟨(R u71 Z748 71),(R Z4123 u115 115),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1569,(R Z2619 u59 59),Z3721⟩⟩,⟨⟨⟨Z181,(R Z3909 u32 32),Z181,Z181⟩,Z924,(R u101 Z1939 101),Z2863⟩,⟨⟨Z443,(R Z3982 u91 91),Z443,Z443⟩,(R u7 Z1135 7),Z2262,Z3318⟩,⟨⟨(R Z596 u92 92),Z4056,(R Z596 u92 92),(R Z596 u92 92)⟩,(R Z1313 u58 58),Z2435,Z3566⟩,⟨⟨Z790,(R (R Z4142 u107 107) u115 115),Z790,Z790⟩,(R u37 (R u1 Z1666 1) 37),(R u124 (R u100 Z2693 100) 124),Z3776⟩⟩,⟨⟨⟨Z290,Z3928,Z290,Z290⟩,Z996,Z2027,(R Z2911 u128 128)⟩,⟨⟨Z469,(R Z4000 u91 91),Z469,Z469⟩,(R u71 Z1172 71),Z2329,Z3359⟩,⟨⟨(R Z651 u69 69),(R (R Z4074 u32 32) u115 115),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1396,Z2483,Z3609⟩,⟨⟨(R u1 Z827 1),Z4163,(R u1 Z827 1),(R u1 Z827 1)⟩,Z1755,Z2764,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3874,(R u1 Z39 1),(R u1 Z39 1)⟩,Z882,(R u37 Z1873 37),Z2794⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3951,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1064,(R Z2138 u58 58),Z3168⟩,⟨⟨Z493,Z4024,Z493,Z493⟩,Z1219,Z2365,Z3449⟩,⟨⟨(R u7 Z707 7),Z4100,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1509,Z2583,Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3897,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z908,(R u37 Z1909 37),Z2813⟩,⟨⟨(R u71 Z369 71),Z3969,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1109,(R Z2191 u59 59),Z3231⟩,⟨⟨Z552,(R (R Z4042 u91 91) u107 107),Z552,Z552⟩,(R u57 Z1250 57),Z2381,Z3521⟩,⟨⟨Z758,Z4129,Z758,Z758⟩,(R Z1577 u32 32),Z2651,Z3739⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3914,(R u100 Z185 100),(R u100 Z185 100)⟩,Z938,Z1958,Z2875⟩,⟨⟨Z451,Z3986,Z451,Z451⟩,(R u7 Z1143 7),(R u124 (R u100 Z2266 100) 124),Z3324⟩,⟨⟨Z602,(R Z4060 u115 115),Z602,Z602⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2440,Z3572⟩,⟨⟨Z797,Z4147,Z797,Z797⟩,(R u101 (R u65 Z1692 65) 101),(R u37 Z2719 37),Z3783⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3932,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1019,(R u100 Z2048 100),(R u57 Z2926 57)⟩,⟨⟨Z476,Z4004,Z476,Z476⟩,Z1182,Z2339,Z3386⟩,⟨⟨Z661,Z4081,Z661,Z661⟩,(R (R Z1420 u32 32) u60 60),(R Z2487 u128 128),Z3620⟩,⟨(R u65 Z849 65),Z1765,Z2768,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3832,(R u65 Z21 65),(R u65 Z21 65)⟩,Z868,(R u100 Z1857 100),Z2777⟩,⟨⟨(R u7 Z316 7),Z3939,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1025,Z2057,(R (R u124 (R (R Z3104 u92 92) u122 122) 124) u128 128)⟩,⟨⟨Z481,Z4011,Z481,Z481⟩,Z1195,Z2345,Z3412⟩,⟨⟨Z682,(R Z4087 u107 107),Z682,Z682⟩,Z1472,(R u57 Z2503 57),Z3644⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3879,(R u65 Z65 65),(R u65 Z65 65)⟩,Z894,(R u101 Z1890 101),Z2799⟩,⟨⟨(R u7 Z339 7),Z3956,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1077,Z2156,Z3182⟩,⟨⟨Z500,(R Z4029 u115 115),Z500,Z500⟩,Z1224,Z2370,Z3469⟩,⟨⟨(R u7 Z720 7),(R Z4116 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1520,(R Z2593 u122 122),Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3902,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z914,(R u101 Z1932 101),Z2830⟩,⟨⟨(R u1 Z392 1),Z3974,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1123 u94 94),Z2223,(R Z3237 u59 59)⟩,⟨⟨Z570,(R Z4048 u91 91),Z570,Z570⟩,Z1296,Z2389,Z3534⟩,⟨⟨Z771,Z4134,Z771,Z771⟩,(R (R Z1653 u92 92) u94 94),Z2686,Z3758⟩⟩,⟨⟨⟨Z261,Z3921,Z261,Z261⟩,(R (R Z969 u91 91) u115 115),(R u101 (R u71 Z1988 71) 101),Z2884⟩,⟨⟨Z456,Z3992,Z456,Z456⟩,(R u71 Z1158 71),(R u37 Z2278 37),Z3335⟩,⟨⟨(R Z625 u5 5),(R Z4066 u32 32),(R Z625 u5 5),(R Z625 u5 5)⟩,Z1353,Z2458,Z3579⟩,⟨⟨Z803,(R Z4153 u115 115),Z803,Z803⟩,(R Z1734 u36 36),(R (R Z2748 u113 113) u125 125),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3839,(R u65 Z26 65),(R u65 Z26 65)⟩,Z875,(R u100 Z1863 100),Z2784⟩,⟨⟨(R u71 Z321 71),(R Z3943 u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1044 u5 5),(R u57 Z2074 57),(R u57 Z3112 57)⟩,⟨⟨Z485,(R Z4016 u127 127),Z485,Z485⟩,(R Z1206 u32 32),Z2351,Z3434⟩,⟨⟨Z693,Z4091,Z693,Z693⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2560,Z3661⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3883,(R u65 Z69 65),(R u65 Z69 65)⟩,Z901,(R u101 Z1896 101),Z2803⟩,⟨⟨(R u7 Z344 7),Z3961,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1091,(R (R Z2166 u105 105) u122 122),(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128)⟩,⟨⟨Z519,(R Z4034 u91 91),Z519,Z519⟩,Z1228,Z2374,Z3501⟩,⟨⟨(R u71 Z739 71),Z4120,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1565,(R Z2615 u59 59),Z3716⟩⟩,⟨⟨⟨Z158,(R Z3906 u91 91),Z158,Z158⟩,Z919,(R u101 Z1936 101),(R (R Z2858 u115 115) u127 127)⟩,⟨⟨(R u65 Z418 65),(R Z3979 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1127 u94 94),Z2236,Z3278⟩,⟨⟨Z587,Z4052,Z587,Z587⟩,(R Z1310 u58 58),Z2404,Z3551⟩,⟨⟨(R Z782 u32 32),(R Z4139 u127 127),(R Z782 u32 32),(R Z782 u32 32)⟩,(R (R Z1657 u92 92) u128 128),(R u124 (R u100 Z2690 100) 124),Z3763⟩⟩,⟨⟨⟨Z284,Z3925,Z284,Z284⟩,Z993,Z2011,(R Z2907 u128 128)⟩,⟨⟨Z460,Z3997,Z460,Z460⟩,(R u71 Z1167 71),(R u101 Z2304 101),Z3351⟩,⟨⟨Z644,(R (R Z4071 u32 32) u107 107),Z644,Z644⟩,(R Z1365 u59 59),Z2474,Z3596⟩,⟨⟨(R u1 Z814 1),(R Z4158 u115 115),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u100 Z1752 100),Z2758,Z3806⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3866,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z879,(R u100 Z1868 100),Z2791⟩,⟨⟨(R u71 Z330 71),Z3947,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1054,Z2122,(R u57 Z3124 57)⟩,⟨⟨Z489,Z4020,Z489,Z489⟩,Z1213,Z2359,Z3443⟩,⟨⟨(R Z703 u94 94),Z4095,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1506,(R Z2566 u58 58),Z3668⟩⟩,⟨⟨⟨Z88,Z3892,Z88,Z88⟩,Z905,(R u101 (R Z1904 u69 69) 101),Z2807⟩,⟨⟨(R u71 Z366 71),(R Z3965 u32 32),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1103,Z2179,Z3220⟩,⟨⟨Z547,(R Z4039 u91 91),Z547,Z547⟩,(R u57 Z1244 57),Z2378,Z3512⟩,⟨⟨(R u71 Z749 71),Z4124,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1571,(R Z2620 u59 59),Z3722⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z3910 u32 32),(R u100 Z182 100),(R u100 Z182 100)⟩,Z926,(R u101 Z1940 101),Z2868⟩,⟨⟨Z444,Z3983,Z444,Z444⟩,(R u7 Z1137 7),(R u124 (R u100 Z2263 100) 124),Z3319⟩,⟨⟨(R Z597 u92 92),(R Z4057 u107 107),(R Z597 u92 92),(R Z597 u92 92)⟩,(R Z1314 u58 58),Z2436,Z3568⟩,⟨⟨Z794,(R Z4143 u107 107),Z794,Z794⟩,(R u37 (R u1 Z1672 1) 37),(R u37 Z2703 37),Z3778⟩⟩,⟨⟨⟨Z293,(R Z3929 u115 115),Z293,Z293⟩,Z1009,Z2031,(R u57 Z2923 57)⟩,⟨⟨Z470,Z4001,Z470,Z470⟩,(R u71 Z1174 71),Z2330,Z3382⟩,⟨⟨Z652,(R Z4075 u32 32),Z652,Z652⟩,Z1397,(R Z2484 u128 128),Z3610⟩,⟨⟨(R u1 Z830 1),(R Z4164 u127 127),(R u1 Z830 1),(R u1 Z830 1)⟩,Z1756,Z2765,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3875,(R u1 Z43 1),(R u1 Z43 1)⟩,Z884,(R u37 Z1879 37),Z2795⟩,⟨⟨Z334,(R Z3952 u107 107),Z334,Z334⟩,Z1067,(R Z2140 u58 58),Z3174⟩,⟨⟨Z494,Z4025,Z494,Z494⟩,Z1220,Z2366,Z3454⟩,⟨⟨(R u7 Z713 7),(R Z4101 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1510,Z2586,Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3898,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z909,(R u37 Z1910 37),Z2815⟩,⟨⟨(R u71 Z370 71),Z3970,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1112,(R Z2193 u59 59),(R Z3232 u59 59)⟩,⟨⟨Z558,(R Z4043 u91 91),Z558,Z558⟩,(R u57 Z1251 57),Z2382,Z3524⟩,⟨⟨Z759,(R Z4130 u127 127),Z759,Z759⟩,Z1581,Z2654,Z3746⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3917,(R u100 Z186 100),(R u100 Z186 100)⟩,Z940,(R u37 (R u7 Z1962 7) 37),Z2880⟩,⟨⟨Z452,Z3988,Z452,Z452⟩,(R u7 Z1145 7),(R u100 Z2267 100),Z3325⟩,⟨⟨Z605,Z4061,Z605,Z605⟩,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2444,Z3574⟩,⟨⟨Z798,(R Z4148 u115 115),Z798,Z798⟩,(R u101 (R u65 Z1698 65) 101),Z2722,Z3784⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3935,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1020 u92 92),(R u100 Z2049 100),(R u57 Z2927 57)⟩,⟨⟨Z477,Z4007,Z477,Z477⟩,Z1183,Z2340,Z3388⟩,⟨⟨Z675,Z4083,Z675,Z675⟩,Z1447,(R u57 Z2490 57),Z3632⟩,⟨(R (R Z859 u89 89) u113 113),(R Z1787 u36 36),Z2769,Z3828⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
