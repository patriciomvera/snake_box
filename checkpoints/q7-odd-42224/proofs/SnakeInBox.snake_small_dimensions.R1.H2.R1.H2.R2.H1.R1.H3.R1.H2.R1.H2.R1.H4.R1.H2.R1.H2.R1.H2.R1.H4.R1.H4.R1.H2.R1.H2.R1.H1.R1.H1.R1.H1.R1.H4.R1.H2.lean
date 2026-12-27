import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2482636 : Store4 := (node (node (node (node (node (lf 1204357) (lf 16980074669) (lf 141304224686305) (lf 1204357)) (node (lf 100615582834835) (lf 1925325) (lf 116559507521576) (lf 100615582834835)) (node (lf 88521223381137) (lf 139103322218653) (lf 123158724870216) (lf 88521223381137)) (node (lf 11745452199) (lf 139104127639781) (lf 11745452199) (lf 11745452199))) (node (node (lf 110511187370117) (lf 35738356244511) (lf 3195173) (lf 110511187370117)) (node (lf 119307280507017) (lf 1080987069898653840) (lf 100067638165556) (lf 119307280507017)) (node (lf 95119098552483) (lf 1144037465621446814) (lf 126459138850916) (lf 95119098552483)) (node (lf 132503030849705) (lf 140203907735783) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 3288604689) (lf 4362584112) (lf 3219847) (lf 3288604689)) (node (lf 51129505521685) (lf 123709622509781) (lf 123157516910646) (lf 51129505521685)) (node (lf 100616656707747) (lf 9445746397715736690848) (lf 100616656707747) (lf 100616656707747)) (node (lf 29140413874196) (lf 1007667) (lf 29140413874196) (lf 29140413874196))) (node (node (lf 117108257235091) (lf 1026937276964839556) (lf 1277980) (lf 117108257235091)) (node (lf 1318945) (lf 1810525) (lf 125357211287616) (lf 1318945)) (node (lf 828759099802157192) (lf 7584145481) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 101717107875993) (lf 17249050861) (lf 101717107875993) (lf 101717107875993)))) (node (node (node (lf 10000343173) (lf 16980123829) (lf 1157564759124345056) (lf 10000343173)) (node (lf 100615985488019) (lf 14832738501) (lf 126455112319016) (lf 100615985488019)) (node (lf 106113677861009) (lf 9298167940976811278492) (lf 138551887888456) (lf 106113677861009)) (node (lf 16040583343) (lf 132507057823917) (lf 16040583343) (lf 16040583343))) (node (node (lf 110512261177481) (lf 69823350956087) (lf 3260721) (lf 110512261177481)) (node (lf 119307280490633) (lf 696340) (lf 109963242962996) (lf 119307280490633)) (node (lf 99517413531813) (lf 53332622934048) (lf 131956831289446) (lf 99517413531813)) (node (lf 132504104607917) (lf 1974385) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 14027202705) (lf 17248559295) (lf 98966247473176) (lf 14027202705)) (node (lf 2214846487) (lf 119311441666201) (lf 1523770) (lf 2214846487)) (node (lf 127005875314855) (lf 15839568036) (lf 127005875314855) (lf 127005875314855)) (node (lf 101167217803412) (lf 2089143) (lf 101167217803412) (lf 101167217803412))) (node (node (lf 99516071190661) (lf 15436792007) (lf 125354795368476) (lf 99516071190661)) (node (lf 35736342732825) (lf 68725718556701) (lf 139650862661696) (lf 35736342732825)) (node (lf 1417261) (lf 827465) (lf 1417261) (lf 1417261)) (node (lf 549473243359494186) (lf 69827176546398) (lf 549473243359494186) (lf 549473243359494186)))) (node (node (node (lf 13221601413) (lf 12148121757) (lf 3162383) (lf 13221601413)) (node (lf 18143619768341) (lf 14832738445) (lf 102266124582956) (lf 18143619768341)) (node (lf 7084274890716363292816) (lf 1576312652513853470) (lf 131955623329876) (lf 7084274890716363292816)) (node (lf 62126769446959) (lf 139104127590573) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 918820095555379332) (lf 106115691405495) (lf 3195229) (lf 918820095555379332)) (node (lf 7969822190145161576584) (lf 120960776315028) (lf 126455917625396) (lf 7969822190145161576584)) (node (lf 125905424130181) (lf 123710025179345) (lf 139654889193596) (lf 125905424130181)) (node (lf 132504104607889) (lf 132507192107217) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 84672462880915) (lf 117111747322053) (lf 125354526933016) (lf 84672462880915)) (node (lf 6375858207) (lf 123709622395033) (lf 125356808634426) (lf 6375858207)) (node (lf 97318121824421) (lf 1892455) (lf 97318121824421) (lf 97318121824421)) (node (lf 34088551858198) (lf 8523849851) (lf 34088551858198) (lf 34088551858198))) (node (node (lf 117110136283269) (lf 119311039013063) (lf 139648446742556) (lf 117110136283269)) (node (lf 35736342700049) (lf 123709890977949) (lf 1835104) (lf 35736342700049)) (node (lf 8707655931444491223180) (lf 598057) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12953542837) (lf 17114718399) (lf 12953542837) (lf 12953542837)))) (node (node (node (lf 1122313) (lf 1135009372759752860) (lf 3326223) (lf 1122313)) (node (lf 17593863929864) (lf 132506252353737) (lf 126455380754476) (lf 17593863929864)) (node (lf 29140078370853) (lf 123710025195679) (lf 131955757547606) (lf 29140078370853)) (node (lf 62126769446953) (lf 69826572574767) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 1433745) (lf 140200686117039) (lf 3342703) (lf 1433745)) (node (lf 102815008776339) (lf 770135) (lf 1490998) (lf 102815008776339)) (node (lf 1368103) (lf 9445746397716005191888) (lf 1368103) (lf 1368103)) (node (lf 29140480991253) (lf 1153054011731837104) (lf 29140480991253) (lf 29140480991253))) (node (node (lf 46732801155093) (lf 125907571875973) (lf 98966515908636) (lf 46732801155093)) (node (lf 14966595743) (lf 1008925627905540248) (lf 1572928) (lf 14966595743)) (node (lf 828759099802173604) (lf 7584145509) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 101717107974313) (lf 2072701) (lf 101717107974313) (lf 101717107974313))) (node (node (lf 47830836387863) (lf 972888033719779464) (lf 102265856147496) (lf 47830836387863)) (node (lf 123705863954589) (lf 139103322218709) (lf 2064508) (lf 123705863954589)) (node (lf 7449485359) (lf 68727060930605) (lf 7449485359) (lf 7449485359)) (node (lf 12550840493) (lf 141304359002305) (lf 12550840493) (lf 12550840493))))) (node (node (node (node (lf 1335429) (lf 16980074653) (lf 141304224686273) (lf 1335429)) (node (lf 118207768879251) (lf 15705260236) (lf 117659019165736) (lf 118207768879251)) (node (lf 123705863938201) (lf 139103053717709) (lf 125357748158536) (lf 123705863938201)) (node (lf 12819226795) (lf 139104127639725) (lf 12819226795) (lf 12819226795))) (node (node (lf 110512261111941) (lf 69823350956091) (lf 3227943) (lf 110512261111941)) (node (lf 88520954912905) (lf 1744981) (lf 102266661453876) (lf 88520954912905)) (node (lf 99517145063587) (lf 1144036915530088606) (lf 131956697071716) (lf 99517145063587)) (node (lf 132504104607919) (lf 132507192058031) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 5436219409) (lf 4362584096) (lf 3342715) (lf 5436219409)) (node (lf 414348759850450956) (lf 119311441764553) (lf 125356540198966) (lf 414348759850450956)) (node (lf 127004935774371) (lf 9445746396616225063072) (lf 127004935774371) (lf 127004935774371)) (node (lf 3557064724) (lf 999474) (lf 3557064724) (lf 3557064724))) (node (node (lf 117110136283283) (lf 127008023060679) (lf 109961632350236) (lf 117110136283283)) (node (lf 35736342749213) (lf 68725987057749) (lf 126456722931776) (lf 35736342749213)) (node (lf 1400875) (lf 843849) (lf 1400875) (lf 1400875)) (node (lf 101716973658265) (lf 140754468831452) (lf 101716973658265) (lf 101716973658265)))) (node (node (node (lf 11074084997) (lf 12953428125) (lf 3187075) (lf 11074084997)) (node (lf 963857191877664914) (lf 15906480325) (lf 138549740404776) (lf 963857191877664914)) (node (lf 123705863905425) (lf 1826911) (lf 139651399532616) (lf 123705863905425)) (node (lf 1450033) (lf 139104396091597) (lf 1450033) (lf 1450033))) (node (node (lf 110512261243017) (lf 69823216705591) (lf 3277119) (lf 110512261243017)) (node (lf 6789122479188201341064) (lf 6174711828) (lf 116560312827956) (lf 6789122479188201341064)) (node (lf 125905692598437) (lf 53332488618016) (lf 138553901154406) (lf 125905692598437)) (node (lf 106114751733905) (lf 7584210993) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 7674638256168252833928) (lf 141300197744817) (lf 100065759117336) (lf 7674638256168252833928)) (node (lf 4228128799) (lf 123709622493385) (lf 109963645616186) (lf 4228128799)) (node (lf 1035927981531652258) (lf 15369535652) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1499191) (lf 1892567) (lf 1499191) (lf 1499191))) (node (node (lf 117108257235077) (lf 1646665) (lf 126454307012636) (lf 117108257235077)) (node (lf 53328528777241) (lf 1567320846489067548) (lf 1638472) (lf 53328528777241)) (node (lf 59926672416811) (lf 827433) (lf 59926672416811) (lf 59926672416811)) (node (lf 549473243359494170) (lf 69827176546366) (lf 549473243359494170) (lf 549473243359494170)))) (node (node (node (lf 11074183301) (lf 16980025517) (lf 3211535) (lf 11074183301)) (node (lf 13745439023113) (lf 1712209) (lf 1409068) (lf 13745439023113)) (node (lf 11208532131) (lf 1576329145188270110) (lf 138552693194836) (lf 11208532131)) (node (lf 35737416605737) (lf 139104127393965) (lf 35737416605737) (lf 35737416605737))) (node (node (lf 918828892453707908) (lf 106115691372719) (lf 3277151) (lf 918828892453707908)) (node (lf 7969822190145161560200) (lf 118761551593620) (lf 131953475846196) (lf 7969822190145161560200)) (node (lf 125906229502117) (lf 123709890961617) (lf 125906229502117) (lf 125906229502117)) (node (lf 3691421747) (lf 132507192107185) (lf 3691421747) (lf 3691421747))) (node (node (lf 1220629) (lf 125907840344261) (lf 138548666662936) (lf 1220629)) (node (lf 10805829787) (lf 1008925627905638600) (lf 131953878499386) (lf 10805829787)) (node (lf 92919941079177) (lf 7382818854) (lf 92919941079177) (lf 92919941079177)) (node (lf 34088551759894) (lf 8389615675) (lf 34088551759894) (lf 34088551759894))) (node (node (lf 6641530511650192507012) (lf 972891882211819716) (lf 94569274638376) (lf 6641530511650192507012)) (node (lf 53330676293657) (lf 139103053766869) (lf 1867876) (lf 53330676293657)) (node (lf 3288719403) (lf 16040960235) (lf 3288719403) (lf 3288719403)) (node (lf 12953542829) (lf 1153061708313116862) (lf 12953542829) (lf 12953542829)))) (node (node (node (lf 1188989886728896521) (lf 1564735) (lf 3227927) (lf 1188989886728896521)) (node (lf 84122774184073) (lf 132505178546321) (lf 131952938975276) (lf 84122774184073)) (node (lf 55528894308389) (lf 140202833862871) (lf 138552827412566) (lf 55528894308389)) (node (lf 62126769446929) (lf 1648379043718676526) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 1433759) (lf 140200686117023) (lf 3252619) (lf 1433759)) (node (lf 120407194820755) (lf 6308945942) (lf 109963377180726) (lf 120407194820755)) (node (lf 56628540153895) (lf 8302034753247350751392) (lf 56628540153895) (lf 56628540153895)) (node (lf 3557179428) (lf 9445818464107209818288) (lf 3557179428) (lf 3557179428))) (node (node (lf 46732801187861) (lf 125908377247941) (lf 100066027552796) (lf 46732801187861)) (node (lf 12819095707) (lf 14967087323) (lf 109964048269376) (lf 12819095707)) (node (lf 792726454291169416) (lf 843877) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 101717107974297) (lf 8389607532) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 47832447000599) (lf 972891882211819656) (lf 105564391079976) (lf 47832447000599)) (node (lf 106113677910169) (lf 123709890928797) (lf 2080894) (lf 106113677910169)) (node (lf 7449468967) (lf 68726792429613) (lf 7449468967) (lf 7449468967)) (node (lf 12550840477) (lf 141304358904033) (lf 12550840477) (lf 12550840477))))) (node (node (node (node (lf 1335443) (lf 12953493677) (lf 141304224555201) (lf 1335443)) (node (lf 100615985504407) (lf 14027432133) (lf 123156577386536) (lf 100615985504407)) (node (lf 123705863938193) (lf 121510330736797) (lf 126457259802696) (lf 123705863938193)) (node (lf 12819226791) (lf 139104396091621) (lf 12819226791) (lf 12819226791))) (node (node (lf 92919001391241) (lf 35738356211759) (lf 3326247) (lf 92919001391241)) (node (lf 101715631349909) (lf 753749) (lf 105565196386356) (lf 101715631349909)) (node (lf 125905424130211) (lf 1843297) (lf 138553766936676) (lf 125905424130211)) (node (lf 106114751766697) (lf 140203907735727) (lf 106114751766697) (lf 106114751766697))) (node (node (lf 10805715081) (lf 4362469408) (lf 92369177608216) (lf 10805715081)) (node (lf 14832378013) (lf 119311441764505) (lf 131953610063926) (lf 14832378013)) (node (lf 100617059377319) (lf 1876069) (lf 100617059377319) (lf 100617059377319)) (node (lf 12416622741) (lf 2089191) (lf 12416622741) (lf 12416622741))) (node (node (lf 86321931657349) (lf 14362935495) (lf 116558702215196) (lf 86321931657349)) (node (lf 35736342749209) (lf 53332555767837) (lf 131954281152576) (lf 35736342749209)) (node (lf 129205167038635) (lf 843817) (lf 129205167038635) (lf 129205167038635)) (node (lf 106115288604825) (lf 2089087) (lf 106115288604825) (lf 106115288604825)))) (node (node (node (lf 13221568645) (lf 16980123821) (lf 3350935) (lf 13221568645)) (node (lf 963870386419851410) (lf 13758931085) (lf 139649252048936) (lf 963870386419851410)) (node (lf 123708011454617) (lf 69825498701911) (lf 117661971955796) (lf 123708011454617)) (node (lf 35737416622125) (lf 139104396091565) (lf 35737416622125) (lf 35737416622125))) (node (node (lf 756688309946753156) (lf 69823216705583) (lf 3350935) (lf 756688309946753156)) (node (lf 7969822190145161576596) (lf 120960776315076) (lf 117659824472116) (lf 7969822190145161576596)) (node (lf 99517145063557) (lf 123710025212121) (lf 138554572243056) (lf 99517145063557)) (node (lf 132504104607913) (lf 7584194609) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 10134659219) (lf 17248559281) (lf 1245208) (lf 10134659219)) (node (lf 6375612447) (lf 123709622493337) (lf 116560715481146) (lf 6375612447)) (node (lf 1384489) (lf 129757741613220) (lf 1384489) (lf 1384489)) (node (lf 30239992635415) (lf 1892535) (lf 30239992635415) (lf 30239992635415))) (node (node (lf 117110136316053) (lf 5369307144) (lf 131951865233436) (lf 117110136316053)) (node (lf 35736342732817) (lf 123709890978005) (lf 1736788) (lf 35736342732817)) (node (lf 26941055082509) (lf 925769) (lf 26941055082509) (lf 26941055082509)) (node (lf 12819325099) (lf 69827176415294) (lf 12819325099) (lf 12819325099)))) (node (node (node (lf 13221666949) (lf 16980025501) (lf 3244303) (lf 13221666949)) (node (lf 17593863946260) (lf 1513271053890756624) (lf 109962706092076) (lf 17593863946260)) (node (lf 11476983971) (lf 123710025195735) (lf 139652204838996) (lf 11476983971)) (node (lf 35737416605713) (lf 1957999) (lf 35737416605713) (lf 35737416605713))) (node (node (lf 148437157003280) (lf 106115691372703) (lf 3342687) (lf 148437157003280)) (node (lf 1269787) (lf 120960574849172) (lf 139650057355316) (lf 1269787)) (node (lf 125906229436549) (lf 123709890961569) (lf 125906229436549) (lf 125906229436549)) (node (lf 3959857203) (lf 141303419347121) (lf 3959857203) (lf 3959857203))) (node (node (lf 29139004497941) (lf 125908377215173) (lf 92369446043676) (lf 29139004497941)) (node (lf 10805829783) (lf 1008925627905638552) (lf 138550948364346) (lf 10805829783)) (node (lf 97318121824393) (lf 16040911047) (lf 97318121824393) (lf 97318121824393)) (node (lf 105015642742935) (lf 8523833403) (lf 105015642742935) (lf 105015642742935))) (node (node (lf 7822230220957683957892) (lf 7969930299079227113608) (lf 98967321215016) (lf 7822230220957683957892)) (node (lf 53330676293649) (lf 121510733455517) (lf 1884262) (lf 53330676293649)) (node (lf 3288719399) (lf 130857723322538) (lf 3288719399) (lf 3288719399)) (node (lf 12953542813) (lf 141304359002353) (lf 12953542813) (lf 12953542813)))) (node (node (node (lf 92918464454789) (lf 35738356244535) (lf 3178785) (lf 92918464454789)) (node (lf 88520954929289) (lf 132506252353681) (lf 138550008840236) (lf 88520954929289)) (node (lf 55528894341157) (lf 140202833862815) (lf 125359358771296) (lf 55528894341157)) (node (lf 91882494582086001678942224) (lf 132507192090855) (lf 91882494582086001678942224) (lf 91882494582086001678942224))) (node (node (lf 11678236816) (lf 7084410014100092207262) (lf 3187075) (lf 11678236816)) (node (lf 837756402579759250) (lf 712726) (lf 116560447045686) (lf 837756402579759250)) (node (lf 56628540203047) (lf 9445746397716005191840) (lf 56628540203047) (lf 56628540203047)) (node (lf 3557179412) (lf 1153054011731607728) (lf 3557179412) (lf 3557179412))) (node (node (lf 86321931657363) (lf 954875284611965060) (lf 102265050841116) (lf 86321931657363)) (node (lf 14966579355) (lf 14967070875) (lf 116561118134336) (lf 14966579355)) (node (lf 828755251310133384) (lf 6913040457) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 106115288719529) (lf 8389607516) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 1252030385236410391) (lf 972891882211803272) (lf 1376296) (lf 1252030385236410391)) (node (lf 123705863954585) (lf 139103322218701) (lf 116561655005256) (lf 123705863954585)) (node (lf 12819243183) (lf 132507057873125) (lf 12819243183) (lf 12819243183)) (node (lf 16980074677) (lf 141304358904001) (lf 16980074677) (lf 16980074677))))) (node (node (node (node (lf 10872832132) (lf 12953493661) (lf 141303419248833) (lf 10872832132)) (node (lf 118209782161559) (lf 14832771277) (lf 125355600674856) (lf 118209782161559)) (node (lf 123708011454621) (lf 139103053717661) (lf 131954818023496) (lf 123708011454621)) (node (lf 16040452263) (lf 132507057823949) (lf 16040452263) (lf 16040452263))) (node (node (lf 110511187435657) (lf 35738356211743) (lf 3178801) (lf 110511187435657)) (node (lf 101715094446217) (lf 6174711828) (lf 1474612) (lf 101715094446217)) (node (lf 125906229436579) (lf 53332690051105) (lf 139653278580836) (lf 125906229436579)) (node (lf 132503030833321) (lf 1144045712696983726) (lf 132503030833321) (lf 132503030833321))) (node (node (lf 11879587985) (lf 12953575601) (lf 94568200896536) (lf 11879587985)) (node (lf 2214846491) (lf 123709622509769) (lf 138550679928886) (lf 2214846491)) (node (lf 127005338443943) (lf 15839568068) (lf 127005338443943) (lf 127005338443943)) (node (lf 12148056213) (lf 2089175) (lf 12148056213) (lf 12148056213))) (node (node (lf 117108525703317) (lf 15436677319) (lf 123155772080156) (lf 117108525703317)) (node (lf 53330676293663) (lf 68725987057693) (lf 138551351017536) (lf 53330676293663)) (node (lf 1053944579064422562) (lf 925797) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 864792845495992472) (lf 69826438225983) (lf 864792845495992472) (lf 864792845495992472)))) (node (node (node (lf 11074117765) (lf 16980123805) (lf 3178761) (lf 11074117765)) (node (lf 1253401) (lf 15906611405) (lf 98967589650476) (lf 1253401)) (node (lf 123708011454609) (lf 53332690001951) (lf 125358553464916) (lf 123708011454609)) (node (lf 35737416622121) (lf 139104127590605) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 900803498022609028) (lf 96114251522628260181950494) (lf 3178833) (lf 900803498022609028)) (node (lf 7969822186296669536392) (lf 990910679573102740) (lf 125356405981236) (lf 7969822186296669536392)) (node (lf 125906229469349) (lf 123710025212113) (lf 139654083887216) (lf 125906229469349)) (node (lf 132503030800529) (lf 508967238280806448) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 10403094675) (lf 9445602264933327044768) (lf 116558433779736) (lf 10403094675)) (node (lf 4228112407) (lf 119311307448473) (lf 117660227125306) (lf 4228112407)) (node (lf 26940786663461) (lf 129757741613220) (lf 26940786663461) (lf 26940786663461)) (node (lf 34088551858214) (lf 1761463) (lf 34088551858214) (lf 34088551858214))) (node (node (lf 117110136348821) (lf 114912455614661) (lf 138548935098396) (lf 117110136348821)) (node (lf 53330676293661) (lf 139103322218715) (lf 1753174) (lf 53330676293661)) (node (lf 59926672416805) (lf 925737) (lf 59926672416805) (lf 59926672416805)) (node (lf 104466155389082) (lf 69826371108926) (lf 104466155389082) (lf 104466155389082)))) (node (node (node (lf 13221798021) (lf 16979959965) (lf 3260687) (lf 13221798021)) (node (lf 17593863946248) (lf 132506252353741) (lf 125355869110316) (lf 17593863946248)) (node (lf 1351717) (lf 140202833862875) (lf 125358687682646) (lf 1351717)) (node (lf 62126769446957) (lf 69826572574823) (lf 62126769446957) (lf 62126769446957))) (node (node (lf 1302673) (lf 140200686117047) (lf 3285391) (lf 1302673)) (node (lf 87421711769747) (lf 1761367) (lf 102266795671606) (lf 87421711769747)) (node (lf 8412526040113556504708) (lf 141302345441489) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 3959873587) (lf 1153054011731837136) (lf 3959873587) (lf 3959873587))) (node (node (lf 46731190542357) (lf 117111478853765) (lf 94568469331996) (lf 46731190542357)) (node (lf 12819112095) (lf 977398781112287384) (lf 139650460008506) (lf 12819112095)) (node (lf 6789194545579406164104) (lf 130857387475110) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 855785096552431766) (lf 1702429936701104186) (lf 855785096552431766) (lf 855785096552431766))) (node (node (lf 1237015) (lf 936859236700815496) (lf 100066832859176) (lf 1237015)) (node (lf 87046200935750735069642768) (lf 123709890928845) (lf 1966192) (lf 87046200935750735069642768)) (node (lf 4228259887) (lf 1941613) (lf 4228259887) (lf 4228259887)) (node (lf 16980123835) (lf 141304359002337) (lf 16980123835) (lf 16980123835)))) (node (node (node (lf 92919001325701) (lf 35738356244527) (lf 3277089) (lf 92919001325701)) (node (lf 119307817394327) (lf 1008921229187940496) (lf 139649520484396) (lf 119307817394327)) (node (lf 1315106069726691365) (lf 1008928926708973726) (lf 138553498501216) (lf 1315106069726691365)) (node (lf 106114751783081) (lf 140203907735787) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 3288473609) (lf 1581121) (lf 3195259) (lf 3288473609)) (node (lf 1286173) (lf 999917878962077846) (lf 117659958689846) (lf 1286173)) (node (lf 1324114368627277863) (lf 9445746397716005126304) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 29140413874196) (lf 1153054011597390000) (lf 29140413874196) (lf 29140413874196))) (node (node (lf 99516071190675) (lf 1026932878649892996) (lf 105563585773596) (lf 99516071190675)) (node (lf 14966841503) (lf 122060556427418) (lf 123158187999296) (lf 14966841503)) (node (lf 828759099802173576) (lf 925799) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 106115288719513) (lf 8389492828) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 87421443301523) (lf 1794253) (lf 109962437656616) (lf 87421443301523)) (node (lf 123708011454623) (lf 123709890863261) (lf 117661166649416) (lf 123708011454623)) (node (lf 16040468655) (lf 139104396091627) (lf 16040468655) (lf 16040468655)) (node (lf 12550774941) (lf 141304358772929) (lf 12550774941) (lf 12550774941))))))
set_option maxRecDepth 524288 in
private def p2482636 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x45c0e1454981d6152226fc4df068d154617982b082ff0efc1db817f074d137e00b825c81b3036419144db80d6157224bc0eb0129089e113846981ce090a233c1af0b4d103e1ea84d4880f0a6413e43f9802a097a1f4c05503790f162f3824e851f06642aa4133826613220c7c38706fa0a0a099c13309da1804226413389da11341fc83d306de0d941b886090266081c207846708da118c23584070532125c1e283db061611c41bb83e9072a0eda099c3f906de18241e984f7031e04cc14784db07b50c4617485d8831f0dac1b8836506de13dc30483d309c2063c20783db08d20ddc10883110c1d0b8e17185d889b70ddc1e983710c1a183c26d84e909be0a6424b8551076d183e249843509f518361b2860b878a13d20c7c18f09c118261e9860785c60f72188c5030a420c4414c83a187420eda063c221018e090a302c20708c1103e1e9840e818f031c0f54603892608442304601886e129a2ffc40709e116c611583ea851f13640c7c3d3031e0f7417182a909e213dc1fd84fb0446090c04882bd051d0fe61fc847c8b13064c24e43f989f20fe42764441833209021fcc44d07f211041b784d3087e0dac268454f8a9e1684291444186de0dac22083e3086e12cc1c284ae892f0a6419f444187c60824109821506d616c42c4836b01d209140c98441092d16c6236838508d1160e10a846087f313241fc844c88bf03bc12143f98b060aa402b83f90b62115c22f8435844610d2202c40509e116c610a846707ee11c21fcc05707f216c422f45f1878606dc25c45b1844614fa1c6c38d09250fe62d883f888bf082410a845e87f313641fc84fa8b63015c07982450326115e109821508ad160e2c185b10a8212d41fa836f0965063e0c7821f048113962f884e907ea13922f8c3f9080614ba2d8c059094d160e25383d5036a0f0a1ccc0cb019a0fb2116c3d5045a0e641f5451d84460fb206fc22301bd126e1298346816b02d418582de8887088c2df4119823217c2220c49b087f0e141f1443d80ae0aaa06fc3d501bd0e5e2c184be81bf0e5c1f540db81b6037c16f43938b42126a1c1c39307060a0a21dc059037910d60c98240862314741b58484851f17541218241019a0c44020840d0869009e013829b009502e6147828b0569007600e804a80ff01fc05c8050885b06cc0e74425885a1092211c43b0845106e21d841a882311042084431888210c201ac43d00690f5e22183d6882310fc1eb4035882200d220ac4150069025e0f2809680430b3c010459387ea16c22b2c1b70b25150e0ee8564830306042a145f7846e0ff412745f58bee0ba42fa45f78bee11822fec07b0575105e20b8034886f01642a0442985c60a920bec04702f90cee16882990675107e2148437083d17ee1b684ca8bf300ac05945f7841613622fac05b0b21107601a8411087a10722f9c05b0a8110862208420882f10dc20b45f18236125a2f7c2e10bb117b618682b88bd70ef41df828f06e60a0a2f4c01300e915461ca85508bcf08d4119803c898b11dc1b784c48913047408c848681f703ec1b88363091103ee07d847e8ac706ac2b145e5810e02c22f1c11d08a1178602d81bc8bbf0df41a445dd85c20a922edc37907bd17661e883dc8b2316440de45d78052057a2eac3d107d905d60ba81ce8ba705242e8c02b02bd159e1c583e2852307742b34031852200c22e7c3d30b9b0b9c1ee45cb85860ac22e4c1d702a60722032c06500ba001a2e3c2e3054d17160d981ba8b8701ec0e845c181d60caa209c413006916fe07482428b7b016c155409d813a055a08ac181022a059a2ddc2590695151e0da85468a730de429c45b980b2070a2dbc1090356079412745b5806a08bc20b8437085516ce12d82828b630e7c2d7c37f076d16b6042803c8b57045c0dd45a9845209022d3c1a1007916961be83468043008412b827883630dac22a41a38362068c01e45a386fe16861c582828b3f06d40dd459d87a20f6a2cdc059055116661ea81e88b2f0f041f64595830e05fc0af4593845607422c8c3c107b9163e0d68160830b06140af458d84aa0d1a2c5c12f03911626270838509c9161e0338585860e0ac22c1c30d07d9160618081030aff0a641688342847708e411d803c8afb057c08981608af7051401e4579824a05722bbc391069115d61c283488ae704a40d381608ae30a2c14483e28adf0f441bd83da8adb001c03082b28ad709541a54567828a159a2b4c14103ad05f60be80d70079159e11981d68acb067c0a2815e8ac7067c01e456182c2057c0898136850b09ec13c828504c10aae17282aa8abf0a6413d455d80c2001a2adc1ad077915661c0854e8aaf08ac1f6455380c6001a15fc5530391099e15f83cb04cd155607482448aa7049c09a800680e3018c03880068aa30c2c1f4454f871e0a0a2a6c37707b5106603082b088170d2c2058348881f0ba41ee440b8516097207dc3650a09025e0d680fb049d006600c8096803700d4208840b081e006a206c035081a10622a5c0fb021200f22a4c2e70651151e08c81ba8a8b04740dd4543822a052a099c38902660d222a0c1b5037914fe07982428a7b06cc0de453b85e60c0c141453987a60f6a213c035033a104421e84268a6f01ec15e453584aa0ab2294c5290a420d7c291452986ce0d6c2944533832e0902091c123000d) (ReplayFast.packedGroup 6 0xfb21c8c1430752161c1d64143889a050c1d483ad0abe08fc120818b032e09e61af836d0aaa0d2c24c41438752050c2af824107520eb41d48199032e11e423982130be61302066c243048201040664259805609e412c4133829a04ca146c1090c11004614680108287157c1d6823f0722050c299824106da0d7c10084988aab078429485d30cb112660c581e10932174c24a42bb8482065c15d414386ce11441a5814287230dbc1b3848703fa11d402d853308e60e442aa42bb83fa0aea22dc4b70406116a2c3c36f040611521d6c3ad09f104fe09f8624875b13dc1e883ad0abf08a425c852186be19ea0fcc1f909250eb61d683da89bb0fac1d58240891f11840ffc49303fe1322223c461087707fc249415b81ca056a203c1b308750336066841c872f0ef41df837f074d02de23382e5028a0562044c089016e0142172c4670c2e00f2162c2d10056157c057808704d10a26134855e84bb0094059421183fa132a00ac013000d00260048015080d056e0788412824f049c1a4412389e20f9411f82a3024610a427c412389e2048c0ad821503fa1a44079863908b9048e09184a682b7020c2264143888e0902096c43f04ba0622091c083024313b42cd844c8107020c27d40ed8242050c0ad4083810613c2062c05f0391020e26c82e501da19c410884dd0106031424784f8818b131c1e885cd08b607ec3468396810701b416282b3056204b414480c506120b6c041812289bb129c3388211093b12e4246c1b30a01048e0f18122825b078c036812d0165084624e848d05ca161c108449d893a0b9633882e50a4212f426e848f0a25148633282e589da136424682a505ca08a412183270c260f54230826784061322041c1e300be020c057802b04cd03b627880ed09b1140627c848b87a20f0a076c0ed0ccd10d618384608707005c00340ed88fa03b41c1843506ca122c1b583cb0a41122e1b28371091601b4159825507961412245c3cb0961103e17985b2870719c41c1840f08ee122c247c3d1045217642808612881f194425c4383886a03b4338858709720846114868083270dfc1c140ed89b213b4348846103261234247822903f608440768243064e08a42ea840f0c25123e10a8193832619a424082e30915064e23e848d0452085c0a782410326123a21ac4f1086a1362348c2e505491a3e02d853c881b039c2064435886a1184246822908bd19a624684a70ca308a40a7448d8ce212e221ac48d059e10d4246849d858a199a008c01104bd1236278847d09b212343388622891b12343348651042a0b8c24e448d89b213b424686648d1b08a411184b68d0f065c1224285823a070a13cc1e1025a1a1c091412d8056007c03681c9025e186a091c06d039204b4091425983c21a1c13c828503c20962345c35f0a0d1a261af85188d0b0d6c342468780be0204057468586c6140a341c35b09c115e6015825504f109662bc82588577080424740cf819e0aea340c45f08c119fe10b84928cfb0f34258467b879a13d233cc3cf09dd19de1b2847c8ceb0804249467386b613ca338c4fb0b1213c2337c243048201040c6841c8cdb0b8c237466b83fa13222c4c3cf0ccd04060128101015515ee2bd81d68a3b0f5428e4501864e090a24ec24104221622242c223099110d6280848481db176424584d5086a1272071c0e301da1052334c2c90ccf17b427744d781de18e4264425d8512097224fc2b909dd123610b82030cce12d4246849f0a8e135a333c4c907aa088c31c83ed064e0a92332c2e309f109760c4838504ba005c1a44663832609122bbc00b002e09da1a5c12b0aed094e129834a8cc308940c88240809301241dc4579828215e232fc36d09f91976279865b86d213aa25dc36d0975196632c852306d2141a32cc36d06ce140a182c2a30a760c121f4c3e9099114061b885008caf0dbc288465586060e3c1f1465384aa06242c685190ab20bcc31d465186e213f2327c36b09c119361b884ea855f095c157464b86e20dac281464986e20dbc283464787ea10fa322c1970ab9190e0c58293077d0466244811908e5190629b83128c7f0e242c6463d855a005415843f9855a0ac42b883f88c770b0c29a425984b2001a182c513060a11ba31cc223048518de0cb8635843a0902319c0f50337066c12243ad875a0902318c12f0ae918be0c9855c881b03d42064625836e18922d4c1930b51073e0d98229039d18b6257836b08e918ae06780948c531774240462789020dac287433f867e13c2260c4b3033211d21cbc3970981189611581ce8c4708a425c441d883a03da310c2f307c518260f2802501550fa60da83e887270e1c24d438387060e4a0c4c385068d01fe030807e8307060c0c48374843f0904122821f01ea1052096c069025a0722046c6090119187e12a82b2892f01ec24b41ab8356185a30ec01506950c1618282f50505186e15982b10512097a011c02304b209da1bcc3790b39138e0988160875f0e541d7449989c6065c24c45538aa60ac21b9c373074d111e0cb84468c3300ac0b0461780520582130c0ad001202c2006c00d04c118561e885cc8c2708a41f6404f809e0b7a308c2e700aa16421bdc11d06f606ec1e083da8c1f078404280b08c1302cc06a80ae8b4f00ac13d455d81e609120a7c1b30482073c0a781ba86a704e41a945558692)) (q (ReplayFast.packedGroup 6 0xbec2784105820a13c2180c30109e10cb619684f0859b0b3427842f985f213c21f3c40109e10f761fb84f087b70ffc2784107820e13c2165c2cb09e10f361c885ae81070fd4200808287970e3c24d43ad835a0eb2041c083089a13c426c853f09f6199c12ec229030f0f3c25c409d8a96051404e829082e3061c0a54115822a05c2084c10904b9076e0ed8291051a152c2f385c901550eee12a856b024a04c42b643ad83ca1742034c1db00d10eae1c0858c874f100c0d6837f07220ee21d1c38107c5092e0f2824b0ac60e8604281d6873b01ec2b2435185ce0f7a014c29b005108e61d2823907e506c61a881b085d70d44175439786a20e5a076c0ed09e90e6e1d084f482ff0d440bf40fb86a203ea0a3c14709e9098e13184f487330e8c27a4391873a13d20a4c14909e906061a8818082970d440a5435786ae13d21b9c3510a510d561aa84f484d30d44134435386a20e9a19dc37d076d0b26015808705920a442a5409f8a96027c1484329859e15e2189c02b03ca0582164c2c90bc906660cc855c83630a6c01c83bd06e606c217fc01f09c5056e0a0815a85d7100c0d6838507720204148854b0bee093c1d385e705020a340d8806101c50b161fa83e285770f542ab42af8522152c0554295815e117a03bc0e500ed0a2e1c48218851306740dd427987aa16c212cc3d3078508f602a8496845f0a6c1de422d836a151210bc0ef0489084e0ec858a81a303cc19480d1082e10cc189841708560f741e98537045d02be07982e70bb215740bb85cf0a920cac0688043082e16d42198640811b0234057416b832a05aa045c0d501150846044800682d70f4c0f480c704820f6c0b9816b084d080610e824282b704940ac40e581ca056c27d41b185360efa0cec1b3036a12da0cdc5590a9e0dfc29140d781ae08f2014c02904ed056e1e4810382b6040a0c5c571071e0d1a0bcc21d098d056e29b84b881e303c40cd412388de0bfc28f40cb819618aa08cc3d30be1012e233804a82070f1c27740e5820604640ad824301ca038412080410246037c151808f07a217642ce83eb05c20ddc0bc8133084e15bc279847d025e0d220adc485024704640a1813e820713e406f81030246050c30084d308ba128c10b85b90922045c08e857509a1048e081814304f209040918243064a115c0c683d902b610c417582a482070a8c04781fd020505d61018460809700a40254121807e109a08cc2a3011e040e09084a681c7137c1a44077855e002403b8201070a10042ee83e280ef13e4071807701ef193423e40e3875a113415780e30bb20b842ea82430616038419d40e3862208a403b85d905c203dc07184ef07960d9427a40e381c611da07bc3ad089a0abc23082b902060c2c19d40e3879e120a066c4ef01930f2c27a407789f201dc15783250622033203bc44d045212e40f083cf0cf601dc27740c183c60a22004c4ed09e60304004811906d60abc19280e301be0904121804101ee03241e081750839038e060800902320abc1928243019219ba060c2010182002408c836b089a0abc1b4835b0316038a0c9c4b104c612b20c5c2990802062a071c0e304221a3c25440e381be0f54071418b8482090c0c580e1042615fa060c119055e030427c8325019903de02083eb073205e407b40cd87a217541f581b10481002625c84f3089a067408c82af04020024116836901be03340c98258819b0904192811d031a06ec0668596845b037c1168369023a064c275425988c6085c24a422d80b6070a004c36b0182002422c828b09520d7433e400983b6085422a83cf079a11ac13483630012118a060c0c10485084e17785ea81830aa406082a48393084c249419385320b4420082410486062c070857f06820bbc18583ef072a064c1dd419d833a13ca0d8c179019906760d88119055e0c941b5819d06b608b20cec0df07a215bc1f58241048605e4020839901ef067420f80f683630c4427c411989da08a425c8223099213cc1578295089a096408c8201039206c4145c4010b01080606f84f68233037c145805b09ee07240e1820102310a2e111866b01be0a2c25942af87ca08fc0418123089d0a5627984ed052a13e411184c90622111a14ac56f09f10a2e0e4862c851300ac2b9425986b60da41e68504845b0f342954035806a10bc14a41fb8c7a154a008c01104be0a2c0b841d188ce15f2035c06b055d0726168802b079e0f34144407784360af415c807707ce0d4c0eb41358056007c30d406980d204d40e4417b86b6140a09fc1fb08c1002616282d100120962071c62507d605ec09f839b084a10e206fc0df011e0a8c09084a7045a038c0e8827905750d2e26483d50be10aee299845684f3088c10a845c845b07f407141d181be050e02b82a881c70ea41d640df81c6037c09183250752157c1d681430a66085c12081910721050e22e83d507da08b406640e387520eb410180df08c1032606483990782074206fc36f02860aec1d4855f075a09041218661032e037c23c82790921037e1b7814301c6108c06f813e82870aec0a1855f096e0f5426e42bb8abe0aec120805b0abe0eac1f583c1037909e61b3834b09a1050e1d4855f0a6611340a183ad047e09040c58278872311cc24842bb87520eb42af82ba82870e440a18123064a157c1208441032211e4239c0cd07aa) (ReplayFast.packedGroup 6 0x4dc0ab80b7005d00560ee82350bce158c2eb401380560b4422b401185be0a0a007c0770a19002e33d8011001e00ac00581250d09002e008800f004a02040058006801f003c0f0809f0ac6057a007c00f0022051400981410102005403f400f8026075404380850102003c0f082a3002205440a08383028a00f433d8269002e001c0988372802f07ec01482d28027005c11b85e7002201440a8867b0492071c009835f096606c41b184a88027005c028800f0cf6004400e8013025608341ad85248027014400881c7001e0a8c0a081e1002e01942f482310026054433d856104320bac00fc35f09ed007600881c7046205041ec83bb00ca086200bc3c900a2003c00b81e1028a152c0088151049e050433d801d00ca007c1af840308d9007e3368470803b00440f081450a96004c0a080a10982001c02e8462802f07840088051028a152c0a8824f00a6003c15580a1080a130428483110a15003e0f085430a96026c010800f000e017c04084ab00a202c4029805d08ca007400b81d6803b004408b82310062133200bc01102a207841e4867b049e007c28a835f0a22100c30a8512801f00842a1854b002219ec0f08131002e004c007805100fe02140438563007a09a40af801d03aa16dc19b82d300520272010c09b002219ec010808902621a1204dc01103c2044c04d857c813f08d41d040898112001a010c67b079e09a404485430a96078416780210c1e001c2b1857c813b09a400b8013013a14441ac850e813b0b3c035809d021209d414382a0813b043416680b281130204030805183c20aba018c1b50381009600881e102a600942f381d6802300c433d84c10022077c34540118cf600c400886888063078404e858e8023014404481e1013a02ac05880110cf6027c05082cd0062091c0b04031849e06b4018835f0a0e0d74291409d813a014400881e1004a05541e240a180560b44058409f811202740a0801100a20f240f08521013e00ac05880ab059e028412781ad0a5e1444171852d00ca082423685bd096502860d585e6813f0adc044805103c2027c05085e7004a0b4c05840a181120274028801103c216dc127857b02aa0b4c307409f813e022604e81450022022204fc09d0282014400881e1013e093c2f384db0519027e0aa84db0155027600881e109a6026e2b182470741022604281d50b6e00f2028c19f013900460088051028a01fc044809b03c202142b18160811319ec0088051028a01fc2a5814103c202c4130802b0982001c030840b02f501fe2a581e1021216b4056405183c2092c0ac40318c3a102a008c24d0626078412483cf049a19ec00882a305a607ec260868a80230784126801101420582008c15b03c209241e7824d0cf602a400882d3003f07ec202832480230784124856909b60b3412481e103ae15a4148824d0cf6027c0ed80ab051a007c003801108060dca008c03d00fe0784044821900620ad412f80110502059a018c1e1011200f4028803105020452054c24903c215a4148815b079e093433d83e1064a07ec1698161003e0094054803d0172097c15a800700a30784044805101760c220adc24d0cf607840ac815b02c20bfc0a28025014202a401e81db08160d241f0800704220c9403f828a864b0f2419282cd06be1442269c1e102ae027401283c489830d8c33d410b821603f401e44b5854601da258c1b30b850b5e19f833d05320b5a24dc2cb05320d0a24cc2cd05f2106224ac2d10bf1067e0cf854a892304c42dd447b841211ea194c4ab089211d42548329095d05c62be817088e7100c21f41fb8bfe043412740638002001403181fb056a0b2c12f446b843a05760db85c2820304bc2ef4069853209f2001c12f03c6000c00f82ff00d205740d0814a80bf017c04081da8113020402e8101011200f2062c1e3018911a617c83e2820b041401e41af835e06c222ec1ad0bd5076617e83e2825304a40ec8149034e0562110c22108d11166163833881ff03fc087803c88af0a6413d4455853a0d02220c2ef05fa0a0a21cc3e7025910ce1e6843185de0a0a215c255085510be14c83f78bfe043c07f83f688570e4c2d28283084b0bb429a40598a5e039427280e509d2016410484b480b301641b58527087e0b84153433b87220cea211c317050510760dd81c3036a107220fc36d09ed1076266805b08b9105e03b84ec881301dc26c4073817e01ca200c0e50899031609780c485ef0a5c17b833887ff0a7411d43fb85320efa1fbc03d03460e641de43ef85a204341a142eb83ca0baa1ddc23f0be902760f2809c85930b3c1dd404b806e012a084c1e50211077e0ef82c884730ff411c406b859e01aa041c40301050c96192840885a70c9416942d5864a0b52184c32506110b6619282d8853f0c9414f42a1864a0a8218fc325063d0c86192832086830d04278433d867a13c219cc33909e10d0e1a184f08217042c278410f821e13c207cc0f909e103f607e84f081ff03fc2784315862a13c2178c2f109e10bbe17784f085db0bb42784335866a13c2086c10d09e10b0616084f0858f0b1c27842d185a213c2198c33109e10cce19984f0853b0a742784337866e13c214cc29909e10cbe19784f0863b0c742784319863213c218bc31709e10c6e18d84f0852f0a5c27842f785ee13c217ec2fd09e10fb61fd84f085f7))) (q (q (ReplayFast.packedGroup 6 0x83c025c3e908c1002600484a709b2011c1f3804b08d20e34177843f01161134166841900520ac431e80070936029405180e101fa198c0e8847c8117004427d84d9008e012c05884b905de06cc11485bf096206f423080530406026c04584ce81630f9c02382ef087e018e339867a80730dac23e4009801200e427682150286118201cc009011e0f9c02382ef042a11840fe81c9002210fc031829909360b2c070833905620c640e281c7022200e4172847d0cc6193a031c4fb00c6138422184d080c713ec26c844306d2132a004c3e7008e0bbc21f8011089a002416680b102820362004c04707ce0bbc00884fb087e0022021c04309d9012e1f3804705de10fc025404780c60f9c023801109f610fc17c80a1881213b2042c1a709d9018e042837f07ce011c0314085808e0f9c141838b00c711a4025c01109f6012c0d484ec80971384021850e808f08fc00883e70752011c042804b06b60d9407d8063033611ec2408475053205fc0fb820f0bbe11e42308117036a016c0df404b808e02141f380a1031610e402582828143011c05082fd017a0dac1b48283009611fa05ec3e701ba121c14c864a8143011c1f380bd090e028432540bd808e0f9c1b5836908fe02860258567050502161f382f9087e018c042864b0399018e1ad8365090d011e1f383a900c60be421f80a106c60d6c0cd80470a0502861f381ad074e168405040638b46018c1d381ad07ce02861df82970505018e0d683e707520d8c1ad819b008e0efc281829700c60a0a025c3e70095018e1bf828101c5012e14c83cc808f06b41fd401181ae018c1c58423014200441f3804b07fe011a031c0d700c5028606b844080c71104162401187ce004417e85668023004406b80a105060bbc03140a181ae108c22080d48023035c00883170b420f9c008832d087e0cc40aa80a101ea0d6c1cd40a18c160f9c1688011065a10fc342401180220a64199806389d60f9c21f860b06ba13ca023c3f3008b0ec41f1401181ae0f9c09583f3074a011401e8047066a034c2b38010808f0f9c06b8164808b0f9c06b8165006e04ac1f383f3021e0e941e4860b01ae0cd4050810b008e011421f8567089a0a0c07282df09da0b2c03181e701ce0d940e6406383fa018c05e410f8c16043c341416588820cfa095c0d708820f9c19f817d07e20ef2087c0d707ce04ac0b2843081af0f9c1bf83e301ae0ccc2c940d7873e0f9c0ea83f301ae043c11d40d787ce0754305839f06fe0fcc1ba81ed03060f2406b83410532075e1b184ea83ab0e7c1bf82c506fe0f9c19783b68013002426c41cd88fe0da4243406f80de11820e0c0c9090506c6161861e82d714e410e81b702d618d20d7c60b09f506ae08e81c0835313ec1a282a3034f010c26c41a580b60a12033c06708c1067e0a58460832f0bec230417b8cfe1182083c10708c1043e087845482e70d8c305416984aa0b3c03682b282cf0b842c8830482ab0f74234411382aa044a00bc317002d057e2ff810882730e5409c40d9855a18f412f827f052e0bdc06c834281cf039c0af4165871e076207ac50f01ea1382089c113092500060b48000825304a424940ed81da124a0b0c63f09250306060849282b715cc249415982d21582019c1690065055e0b2849282ab0694249415382d208620a8c1a70925052e1058492816706dc2f040b180da0202026c0b1009a02ca0a4c2050925050614c82d107ce0be4036849b0672154407e8322827304e41ab413b8c66088410f81910829005e0cb86870a66038410d833f07e60a4c1d74015802e0052098c173084d04b6097825282570f9c21f41258712124a05dc2990175044e095831280b30dac02c84f281bb0bf421940598276182c02c84fb02260af41e881cd0785016609d8113056e0dc409c80590c921424132860b06ae142c1c885ed07ce048a02cc36f09ee04ec089860b025a016409285310bda17fc07c84ed01ca139a02cc12d0276182c08980590a6217b407c82990a260cec07284e707ee04c417082a700ae11bc17880dc8263023c15b82d7020b0c2c2fe40598276182c089836f0312041412a80590a2904b609d860b022604c409684fb020b062412a843f070a17b40828440825b114c29885ed01f20a64289833b07260a0c096813785320b441fb810905b60d02098c13b0c16044c09285310bda17fc07c84ed025b01dc27341258276182c08983e70bda13ea091c189087e103c096411586d613ca089c13b0199042614c83ee820b0a0419d829901c503e6165842a81eb039422840e78afa052a06ec28305fa048a067c30f019d035614c83ed067102ee0858340817312bc1b484a8816f06a424940b583e6124a056c20d092502ae0558245044e065420940ab81ce03d420940a9890a13ea050c0f902090126024829e813f17b4286409d8bda12b204dc2c10b09022e0db822b07aa07ac05a82ba81130b9c2e0408785ba037418f408588060be4217849a81030b04158407f85961092032c1e30c31010e0728008806b010c01a403187a61534018405f87ba195202ec083087d00560a4801480a317fc1fd404b87fa08e407f833e8063167c08b834c805f0f7418083e280530bcc1fc402585e60ab2010c403072d007613e82c304d1005e2f38249035d001614d804a800307740eb824f0116043c06a8001000a) (ReplayFast.packedGroup 6 0x2b40fb80cb0002100c03582cf0a9600cc1418551004e19ec01e80db049e029c13d80c900b6067404040d5801a032c1aa80d3059e169a069c0c90cf602f42398209013602b40fb805580b606740de828900aa178a02dc09d00010036104809b03ee032c000867b001a098c059400d8196016c06783b3071602f42398209015a000400680d306260794015857702b1016e05e820908e6026c05681f709e618b4264836b036a016c24040d381920b52067c0bd08060f8a05ec0cf05e60c0c14183a7000217b405e40cf8192082404d81f70cf60004059c5ed0a1a12fc26780b309590036139800d04f5020604084890375032e20180210c96196c20180210196121a010c00102460e140c583910041032e20183a7024613ca061c5bd013502fe00484a6817b003c0e040bb85da0ac2014c029056102e604c803c816302fc0a94075817e01d2019c0bf006502be178846081570f9419040a987ca0d4a052c3f309f5026618e84fa812b0f6c27d4093874a13ea048c3fd09f501961fa84fa80bf0f1c27d4051879213ea025c2d1017500fe1e883ea805f04bc032401b835a0142007c60d001d005e1c083748023000427b4009802213e400b84f7007e0394276823f0012012c02e80f305c20c1c122846100aa030c0b681c2802f005c00885330131005e04a80e908c2024c04881750152006c07284ed05f600fc1ee805f005e0e8c1418377002d026602584f8812b1a1c049c04b0123004427c401b81e203cc2ae853f03320644048853d0132032c25c809300350246322801100aa0252024c31709f500fe04884f3009200fc230822d04ce13e2048c03f08c213cc33f8090812b118433f84f8807f13cc074824501d201542df81bd02ee06cc0e182850132032c08d803f0036109c25c809386c219ea048c04909f1012e33f8675009501f620084ec80ef13b404884a7012601f41f28077012a029408e82a9054a12e427981b905c20f0c32384f70d0e198431b840d07ad0296253809309da16f40bd409580ee129c2e284b880ef01dc15c86788127024427c4077812213e4276807d0792129c04884ed00ee16f422d8095085a0894049409580fa182c09e809383660f0c03e83e50b7a118433f8411015501f625a84fa80ef13b403b807d054a12e4193820080fb088407281cb0cf204ec20d807d057901de276807709f613dc27c81b50b7a118433f854509e617743234091885213b203cc44f0c2212aa02cc15706e900d61f684fa8023012407284ed09e6016405284f701f213ac04a801109de0af403c809101260914121826d02ee00d204ac04909e606f40e183c1022e0252052c04901e2029423080e900aa0a3c2df82450d0e070c0658177023e108420940a5814a0de427d85210205016629f80af08c2016427b8645014b07fc0da825880b314fc079824502ee02bc230804909e60394276805909de199c0678537014a095401884c90b6a065421d40a589f605cc27540598a7e02bc02484f301ca13b405284eb00b2097427d40a584aa18ec0d885a500a6059a02cc3630cf6040a024c37b06ce01240da84c900b2070c08d844701d216fc1228099019605dc0904059836a132402a844680930dec0de83c300aa0f4c2474047863613ea010c049076d007600e8276801f003c1b8836506d60dbc08a802109b2016405286490a12011c2018189070a048c12d839100920cea052c58d014a02c412a818909f102c603f84fb0a5a17b432940a58336063c296405980b2193204ac54d0691016627d811500b2008600784d906de13dc27d837106ca0dbc01080950bba13ac2ff842f05320d0c19f82c70616127a04ac4fd0a2217fc14c842f012a0d0c19f82c706160ae42864095800217bc289402180420d9408a84fb06de025405880a50a2614442ba81f7041e045c20e40b181920272052c0950b7a118410785bd08c2052c2a381f509a9028e0fa84608137083c230409589f6022e1e8860709d902062f68192804313ec010808109f6081c30a8460810308241b280c90bda146a010c64d06de13dc08a820906ca13e427d8021085e07c42f78132804317fc14c833b072604dc141400f8042003a02cc58d06ee1672007c00f0971011e1b88649002b0004284400f89f608a40078059022a005422685ed06de0dc420b84f7059a10ac275401580f6074a007c4fb06ca008400a80c906de0dac1b884ff0a2e003c28c85a902c100a617a846080430d9433d401586ca032425f401180a601540cb80808003000405184610116113402383e705de0024104843f03ee0fa405c4001808e0bbc1f3829900020c5422c4001813600a414c808b008e0f9c1778009041202b421f8011035a19ec00a8021028a0002014c009041200a4045844d0146118402b8095095614f425e409580120a6402383e705de0824014808b089a028c2308057015a10fc052809509420694261409580f602540708105067d0296004820901461184256868f097d015e02b80550955026e045844d07ce011c177843f00120824014862703ee026a051c20f0011026e279862d06d610dc23c408b8012083c23080090412129c1f3804705de00240848029015a022c0fb84c9036a0da427e805b80b606aa045c04705de0f9c21f84f2805300241f3804705de10fc0458109059a00a2045c00904121134253800903ee)) (q (ReplayFast.packedGroup 6 0xa4c03d80190039009e01384f8807307c401285cf0991005e00b84a6804f009430a805e804b0094013800f007200f602084f6807303940af82990bfe02bc22e8628804f181427c801106ca0094253803908fa00440838051004e007a01cc03d008213dc01c8445080e11da020c35f002100e62ee810700360a642ff8377007100f6008803d0902029c00f403d8022041c00f801b053217fc1bb8037007302a4046833f0506167402440278022077400d85ff035a02a4013824e80630b3c03380d8804b13e421484ed0c0a13e401f84a7006201fa010c03f0569004633d8010802f16f403c8512802306bc02d8011004200941048016802306bc010802500b60004008803c802f000401e4011804a016c0268011008211340868001018e0b44262809b080a0004010803903ee005c34784a2802f06dc11583d504f20aec0f483950616058c19e801708610106000804109890136012805b0136000427b808b021a07dc0f2804d0976026c03a85fb036e178404940758042197a026c02101a60b440158495009a01d2045c05b0042026c2268057008212842a081f7096d0106010809b00ae14f40fb84a3073a010203fc0a30991016e0d784f90042016c18884ec80b7016c0108605014101562ff8299016e01541df405b835e12742534041819212b2012c025035d00e632b8480804b00940208038807b13b427b80df09b100e6010803900ee136201cc0250412009401c80c3094d00e601084ec804b008404584f8804300f401c8025004203c201ec07f0071009601c805b007e0b3c06380d5004a0a0a008c001002100e60d7867b0972025c26c8229007211f401e814f094d00f602d803d0c9900e602d8039091a129a04bc4b9069614040d981f1094d016e33d805a80ff025c000807f01e1025e2f680cc80430194010407f815601fc0638097050503c620f84ea80b712e422685370199001e02d80068043008400340ed88e6001a072c0f9000d005e00b800681c7177c00340e1857e001a06ec113000d036e096800681b3187c003405d80ba001a017c02f000d00c601880068007000c003407f80fe001a06bc101000d03160628006801b003419440d58756001a069c491000d033e16480068197169400340c78796001a060c161000d02fe1098006817b049c00340bb8816001a05ac5b3000d02ce31d80068047008c00340ad8c62001a055c58d000d02a61be8006812f0e04003408d870e001a042c25b000d01a61a3800680c70d240034061869e001a02ac125000d013e1c28006808704bc003403f84aa001a01ec169000d00e6003806d03c6162a008c64908f900361a2800789e6001c26c8011001a11340058038801b001c00684d9029202a42534011812e12e4006834b007a129c0d986750a01001e0038097002218540214011800e025c00884d9008600fc253848b0366162425c404183fa0d2a003c041000e0046006819e800f001c27680110622025a008c04f0021010604b8085000f0454003403f801a180a01ec00d03f1005600a8506800f013c23e84f7001a025c2798151011a0154166803d005601a4128825706b603b40038061007e010405d8282807f015401e84f7001a0304253403d80c60154166800d09ee0044059803f03c600f40ad403f812e02ac1328673094e12e411481cf027200fa055c6730191015604b808d001a113405584d900aa07e405686028167023426c40ad8d1a16fa055c4f7011a02ac339800d0252113405f84a48013002425340ab889a002600484d8811b0044055800d016a002c046819d0916025a055c0ab011b003404640ab889a02a600680b507d2067a006c04f0019029e2ff8107032e126a01ec06d02690036006803d012d003627b80a70ce6025c00684f8814f025c02184d8814b017c16c4099830a039a04bc09709e5024e1b684a8805b024c016409786b606ba046c149094d021e165819700de0ac2040c07d09b101ce0fc81190991004600884f8807700ec04c804a80d705c41dc4059814a017c043404189b2010c279859d06ee0e442b7805906d60ea402084c880b706b4017404582f21352021c04309f101060da83d5044618e412080c70a8a16640208130808719740218044809f0d9c2794045809e13ca021c0450086015605f844c8087010c0ba80ef0cce061c11482428087010c02a8679061a1474264405580aa17b402d80670b9613ba02dc68d08bd0156346845f0869011627c858300aa011427c845f0002196202ac4f9044619aa022c4f9008a01540fe84d70b050156000804f06e619ec02180c90a2e130c02a844d03fa11ac26840558596078c036802b09320232027c00106ce13da022c11508f900f62b784f2806f0ddc170800107be13e2016c2990bfe156a013c5e70466091c14e80a90779003620180bd001a168c1f1400d801a02f42398209013602b40fb80cb080600b40d1822f077a00f433d8037008a0d5c0a380c9004d00de00080c9016500b605e80db006e00b2022c26f04e2009201bc403012e034a016c0c9017a11cc10480ad03ee19ec013c05b09120a22006c0bd080601141c880bd08e6082404d80ad03ee032c00080cf0716003406a8027005a0b0c33d8054805b0a0c2a8802504ae01cc02780c9015600dc016835504f5009e06a800d019e0ecc1c58399072202f423982090136) (q (ReplayFast.packedGroup 5 0xfea006c001002200d414c82d100260ce40238268801313b4003c01106be00440048041001a13dc00a8007009e017404182e101de0914321832a801b00441af84f7000e10d402e400789f200441b28001000e01b423e800b800203140f180e0800f00441af8015000e002c25385cd042e0f040dd816f06a1002e00080110062075a003c00b09ee03042754001802a01f42268011000e003400a80e900021a1c004c4f701ca075a000c0090392006c000805f0a36005402881f9002d006e000800900a201ca006c0090b06003427c401789aa131c022815c801b0024003808701ee0024006813f00de02fc25c814d002a05ac2644007889a0024000800f008213dc23e804301ae005c032804f0c42001a00bc015002e0a5427c4017889a00440048583002e002c284801b06be14b200dc06f007e032c18282b4802f0044004801501e6003403780010a7e19141b2824509ee06340ca80d105c2008415a847d00020214004806f01ae0a0c0528028801b180c0044001807a0004040801b01ca03dc008801b01ca0ea40068009002a11342ce8377017a01c405f80170c4616fa00dc0110012006c33b80ad09f1006e2268009002a0a5400d86030c5e11f200dc06f017e005e09f834a802b000426c4009889a0004004400d86c60052005c3630021001e05a806080030004002c1d700210006008800700020012003c01d0082003400d80070016129c0118016800f001c27b401b801a006c020801709ee007c02440238b7a003c240401f80220014027840303ca00ac0d6806b075900360088005001a0006000801e801b003400ec20900090036226800d00a20014006809b0036015c02084f701da017c170801d00460a9c11e84bc8047015c24b84a0803b0a9c286401b8022001c00f400d801a113400b843d09d9005e04d8004800f00fc0038004801b001433380d50a7602ca003c04f00d1001627c800d00220d7c0088365002213dc02f826908fa001c00d8037000e0a6402a8095004a00b400d802301fe0234019833f000a02e2006c5d9001a009417484ec801b001c072803c800f13e401282e7002e003400380198cee0042003c00700320372006c025003a003c0138017004a003401c84b90022009400b80dd005607941738027009a176c27b83ad035a02440c0809901ce02c42ca805903dd013604e868f013d00360088269011e09ac151803f019e003423b81b306a20ddc2d580608093003c01cc4750b7a120200cc5db09ed005e27c803909f2009400b8025004e006400ec61500a1006601f82e70032112c22481b303760f7c08b837700c10066008803f01d6184404484ad0942) (ReplayFast.packedGroup 2 0x82003c23e84f7000a010c07180030016014c056800700c613e400680db076a00240d0846705060c64000400580820012000c04b000100360178000800700040018010800f001c05d40098b8e0022002c007002a01dc00c8007082e13dc0028001006a00ec0068467006e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2482636 : (runProg 5 (evenMask 217) (s2482636,get4 s2482636 0) p2482636).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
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
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h33 h44 h52 h58 h64 h94 h123 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u45 := (R u37 (R u33 Z1882 33) 37)
  have u53 := (R u37 (R u33 Z1883 33) 37)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u33 Z3911 33)
  have u67 := (R u33 Z3913 33)
  have u39 := (R u33 Z4081 33)
  have u103 := (R u33 Z4082 33)
  have u60 := (R (R u33 Z4097 33) u124 124)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2482636 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R u94 Z1535 94),Z3304,(R u65 Z21 65)⟩,⟨Z522,(R u101 Z1892 101),Z3990,Z522⟩,⟨Z795,Z2371,Z4107,Z795⟩,⟨(R u71 Z1167 71),Z2784,(R u71 Z1167 71),(R u71 Z1167 71)⟩⟩,⟨⟨Z182,Z1556,Z3489,Z182⟩,⟨Z581,(R Z2061 u103 103),Z4017,Z581⟩,⟨Z891,(R Z2433 u103 103),Z4153,Z891⟩,⟨Z1215,Z2837,Z1215,Z1215⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z3868,(R u7 Z342 7)⟩,⟨Z665,Z2250,Z4043,Z665⟩,⟨Z945,Z2486,Z945,Z945⟩,⟨(R (R (R Z1313 u30 30) u58 58) u154 154),(R u57 Z2925 57),(R (R (R Z1313 u30 30) u58 58) u154 154),(R (R (R Z1313 u30 30) u58 58) u154 154)⟩⟩,⟨⟨Z470,(R Z1763 u97 97),(R u33 Z3966 33),Z470⟩,⟨Z758,Z2329,Z4073,Z758⟩,⟨(R Z1022 u116 116),(R u52 Z2653 52),(R Z1022 u116 116),(R Z1022 u116 116)⟩,⟨Z1428,(R u94 Z3199 94),Z1428,Z1428⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u94 Z1539 94),(R Z3311 u124 124),(R u65 Z63 65)⟩,⟨Z531,(R u101 Z1936 101),Z3994,Z531⟩,⟨Z801,Z2379,Z4112,Z801⟩,⟨(R u71 Z1175 71),Z2792,(R u71 Z1175 71),(R u71 Z1175 71)⟩⟩,⟨⟨Z186,Z1560,Z3548,Z186⟩,⟨Z587,(R (R (R (R (R Z2141 u34 34) u41 41) u44 44) u58 58) u170 170),Z4022,Z587⟩,⟨Z901,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4158,Z901⟩,⟨Z1223,Z2859,Z1223,Z1223⟩⟩,⟨⟨(R u71 Z370 71),(R u94 Z1636 94),Z3942,(R u71 Z370 71)⟩,⟨(R u7 Z710 7),Z2258,(R u33 Z4051 33),(R u7 Z710 7)⟩,⟨Z952,(R (R (R Z2589 u113 113) u116 116) u122 122),Z952,Z952⟩,⟨(R (R Z1338 u89 89) u122 122),(R u123 (R u121 Z3038 121) 123),(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩⟩,⟨⟨Z480,(R (R (R Z1817 u67 67) u97 97) u103 103),Z3974,Z480⟩,⟨Z770,Z2348,Z4078,Z770⟩,⟨Z1076,(R u60 (R u52 Z2661 52) 60),Z1076,Z1076⟩,⟨(R (R Z1469 u30 30) u157 157),(R (R (R Z3232 u59 59) u64 64) u191 191),(R (R Z1469 u30 30) u157 157),(R (R Z1469 u30 30) u157 157)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u94 Z1543 94),Z3382,(R u65 Z68 65)⟩,⟨Z547,(R u101 Z1940 101),Z4001,Z547⟩,⟨Z805,(R (R Z2404 u39 39) u45 45),Z4136,Z805⟩,⟨Z1191,Z2797,Z1191,Z1191⟩⟩,⟨⟨(R Z295 u69 69),Z1580,Z3743,(R Z295 u69 69)⟩,⟨Z597,(R (R Z2166 u105 105) u122 122),Z4029,Z597⟩,⟨Z906,Z2466,Z4167,Z906⟩,⟨Z1228,Z2888,Z1228,Z1228⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z1749,Z3954,(R (R Z436 u89 89) u105 105)⟩,⟨(R u7 Z725 7),Z2267,Z4059,(R u7 Z725 7)⟩,⟨Z997,Z2594,Z997,Z997⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R u57 Z3106 57),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z486,Z1849,Z3979,Z486⟩,⟨Z775,Z2359,(R u33 Z4089 33),Z775⟩,⟨Z1125,(R u60 (R u52 Z2667 52) 60),Z1125,Z1125⟩,⟨(R u94 Z1527 94),(R u123 Z3255 123),(R u94 Z1527 94),(R u94 Z1527 94)⟩⟩⟩,⟨⟨⟨Z141,(R u94 Z1551 94),Z3390,Z141⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z2054,Z4012,(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨Z875,Z2412,Z4143,Z875⟩,⟨Z1200,Z2815,Z1200,Z1200⟩⟩,⟨⟨(R u71 Z321 71),Z1588,Z3825,(R u71 Z321 71)⟩,⟨Z637,(R (R (R (R (R Z2191 u35 35) u41 41) u44 44) u59 59) u171 171),(R u33 Z4036 33),Z637⟩,⟨Z917,Z2482,Z917,Z917⟩,⟨Z1296,(R Z2907 u116 116),Z1296,Z1296⟩⟩,⟨⟨Z456,Z1754,Z3962,Z456⟩,⟨(R u71 Z740 71),(R Z2274 u124 124),(R u33 Z4065 33),(R u71 Z740 71)⟩,⟨(R Z1018 u116 116),(R u52 Z2648 52),(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨Z1422,Z3158,Z1422,Z1422⟩⟩,⟨⟨Z500,(R Z1868 u116 116),Z3983,Z500⟩,⟨Z788,Z2367,(R u33 Z4099 33),Z788⟩,⟨(R u7 Z1139 7),Z2768,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u94 Z1531 94),Z3294,(R u94 Z1531 94),(R u94 Z1531 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u94 Z1536 94),Z3305,(R u65 Z22 65)⟩,⟨Z523,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3991,Z523⟩,⟨Z797,Z2372,Z4108,Z797⟩,⟨(R u71 Z1169 71),Z2788,(R u71 Z1169 71),(R u71 Z1169 71)⟩⟩,⟨⟨Z183,Z1557,Z3501,Z183⟩,⟨Z583,Z2117,Z4018,Z583⟩,⟨Z892,(R Z2434 u103 103),Z4154,Z892⟩,⟨Z1217,Z2839,Z1217,Z1217⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z3872,(R u7 Z344 7)⟩,⟨(R (R Z678 u30 30) u142 142),Z2251,Z4044,(R (R Z678 u30 30) u142 142)⟩,⟨Z947,Z2487,Z947,Z947⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59) u185 185),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨Z476,Z1799,Z3968,Z476⟩,⟨Z761,Z2341,Z4074,Z761⟩,⟨Z1023,(R u60 (R u52 Z2655 52) 60),Z1023,Z1023⟩,⟨Z1434,(R (R Z3205 u122 122) u125 125),Z1434,Z1434⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u94 Z1540 94),Z3318,(R u65 Z64 65)⟩,⟨(R Z541 u67 67),(R u101 Z1937 101),Z3997,(R Z541 u67 67)⟩,⟨Z802,Z2382,Z4113,Z802⟩,⟨Z1182,Z2793,Z1182,Z1182⟩⟩,⟨⟨Z187,Z1566,Z3610,Z187⟩,⟨Z593,(R (R (R (R Z2143 u34 34) u44 44) u58 58) u170 170),Z4025,Z593⟩,⟨Z903,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4160,Z903⟩,⟨Z1225,(R u52 Z2866 52),Z1225,Z1225⟩⟩,⟨⟨Z386,Z1641,Z3943,Z386⟩,⟨(R u7 Z713 7),Z2260,Z4053,(R u7 Z713 7)⟩,⟨(R Z969 u67 67),(R (R (R Z2591 u113 113) u116 116) u122 122),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1341,(R u123 (R u121 Z3039 121) 123),Z1341,Z1341⟩⟩,⟨⟨Z481,Z1818,Z3975,Z481⟩,⟨Z771,(R (R Z2353 u38 38) u45 45),(R u33 Z4079 33),Z771⟩,⟨Z1080,(R u60 (R u52 Z2662 52) 60),Z1080,Z1080⟩,⟨(R (R Z1470 u30 30) u157 157),(R (R (R Z3233 u59 59) u64 64) u191 191),(R (R Z1470 u30 30) u157 157),(R (R Z1470 u30 30) u157 157)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u94 Z1544 94),Z3384,(R u65 Z69 65)⟩,⟨Z548,Z2011,(R u33 Z4003 33),Z548⟩,⟨(R u65 Z840 65),(R (R Z2408 u39 39) u45 45),Z4138,(R u65 Z840 65)⟩,⟨Z1193,Z2799,Z1193,Z1193⟩⟩,⟨⟨(R Z298 u69 69),Z1584,Z3754,(R Z298 u69 69)⟩,⟨Z598,(R (R Z2167 u105 105) u122 122),Z4030,Z598⟩,⟨Z908,Z2472,Z908,Z908⟩,⟨(R u57 Z1239 57),Z2889,(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨Z440,Z1750,Z3958,Z440⟩,⟨(R u71 Z733 71),(R Z2270 u124 124),Z4061,(R u71 Z733 71)⟩,⟨Z999,(R (R (R (R Z2620 u35 35) u49 49) u59 59) u179 179),Z999,Z999⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),(R u57 Z3112 57),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z487,(R Z1865 u116 116),Z3980,Z487⟩,⟨Z777,Z2361,(R u33 Z4091 33),Z777⟩,⟨(R u7 Z1132 7),(R u101 Z2729 101),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u94 Z1528 94),(R Z3261 u125 125),(R u94 Z1528 94),(R u94 Z1528 94)⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z1553,Z3425,(R (R Z164 u2 2) u3 3)⟩,⟨Z574,Z2056,Z4013,Z574⟩,⟨Z879,Z2414,Z4145,Z879⟩,⟨Z1202,(R (R Z2829 u39 39) u53 53),Z1202,Z1202⟩⟩,⟨⟨(R u71 Z330 71),Z1589,Z3854,(R u71 Z330 71)⟩,⟨Z638,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z4038,Z638⟩,⟨Z926,Z2483,Z926,Z926⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2909,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨Z459,Z1755,Z3963,Z459⟩,⟨(R u71 Z745 71),(R u101 Z2304 101),Z4067,(R u71 Z745 71)⟩,⟨(R Z1019 u116 116),(R u60 (R u52 Z2649 52) 60),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨Z1423,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z1423,Z1423⟩⟩,⟨⟨Z503,(R Z1869 u116 116),Z3984,Z503⟩,⟨Z790,Z2368,(R u33 Z4101 33),Z790⟩,⟨(R u7 Z1148 7),Z2771,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u94 Z1532 94),Z3298,(R u94 Z1532 94),(R u94 Z1532 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u94 Z1537 94),Z3306,(R u65 Z31 65)⟩,⟨Z525,(R u101 Z1932 101),Z3992,Z525⟩,⟨Z799,Z2373,Z4109,Z799⟩,⟨(R u71 Z1172 71),Z2790,(R u71 Z1172 71),(R u71 Z1172 71)⟩⟩,⟨⟨Z184,Z1558,Z3506,Z184⟩,⟨Z584,(R (R (R (R (R Z2138 u34 34) u41 41) u44 44) u58 58) u170 170),Z4019,Z584⟩,⟨Z894,Z2435,Z4156,Z894⟩,⟨Z1219,Z2841,Z1219,Z1219⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z3940,(R u71 Z365 71)⟩,⟨(R u94 Z694 94),Z2253,Z4046,(R u94 Z694 94)⟩,⟨Z948,Z2541,Z948,Z948⟩,⟨(R u94 Z1326 94),(R u123 (R u121 Z3036 121) 123),(R u94 Z1326 94),(R u94 Z1326 94)⟩⟩,⟨⟨Z477,(R (R (R Z1813 u67 67) u97 97) u103 103),Z3971,Z477⟩,⟨Z764,Z2342,Z4075,Z764⟩,⟨Z1058,(R u60 (R u52 Z2656 52) 60),Z1058,Z1058⟩,⟨Z1437,Z3211,Z1437,Z1437⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u94 Z1541 94),Z3328,(R u65 Z65 65)⟩,⟨(R Z545 u67 67),(R u101 Z1938 101),Z3998,(R Z545 u67 67)⟩,⟨Z803,Z2388,Z4132,Z803⟩,⟨Z1184,Z2794,Z1184,Z1184⟩⟩,⟨⟨(R Z188 u67 67),Z1568,Z3613,(R Z188 u67 67)⟩,⟨Z595,(R (R Z2164 u105 105) u122 122),Z4026,Z595⟩,⟨Z904,Z2462,Z4163,Z904⟩,⟨Z1226,(R u52 Z2872 52),Z1226,Z1226⟩⟩,⟨⟨(R u65 Z415 65),(R u94 Z1647 94),(R u33 Z3946 33),(R u65 Z415 65)⟩,⟨(R u7 Z714 7),Z2262,Z4056,(R u7 Z714 7)⟩,⟨Z970,(R (R Z2592 u113 113) u122 122),Z970,Z970⟩,⟨Z1355,(R u123 (R u121 Z3040 121) 123),Z1355,Z1355⟩⟩,⟨⟨Z482,(R (R (R (R Z1840 u34 34) u35 35) u44 44) u164 164),Z3976,Z482⟩,⟨Z772,Z2356,(R u33 Z4085 33),Z772⟩,⟨Z1088,(R u60 (R u52 Z2664 52) 60),Z1088,Z1088⟩,⟨(R u94 Z1475 94),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u94 Z1475 94),(R u94 Z1475 94)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u94 Z1545 94),Z3385,(R u65 Z70 65)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R Z2035 u38 38) u39 39),Z4005,(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨(R u65 Z849 65),Z2409,Z4139,(R u65 Z849 65)⟩,⟨Z1196,Z2806,Z1196,Z1196⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1585,Z3757,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z599,(R (R Z2168 u105 105) u122 122),Z4033,Z599⟩,⟨Z910,Z2474,Z910,Z910⟩,⟨(R u57 Z1242 57),Z2900,(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨Z452,Z1752,Z3960,Z452⟩,⟨(R u71 Z736 71),(R Z2272 u124 124),Z4063,(R u71 Z736 71)⟩,⟨Z1002,(R u123 Z2637 123),Z1002,Z1002⟩,⟨Z1384,(R u57 Z3118 57),Z1384,Z1384⟩⟩,⟨⟨Z491,Z1866,Z3981,Z491⟩,⟨Z778,Z2362,(R u33 Z4093 33),Z778⟩,⟨(R u7 Z1135 7),(R (R Z2748 u113 113) u125 125),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u94 Z1529 94),Z3292,(R u94 Z1529 94),(R u94 Z1529 94)⟩⟩⟩,⟨⟨⟨Z179,Z1554,Z3469,Z179⟩,⟨Z577,Z2057,Z4015,Z577⟩,⟨Z882,Z2418,Z4147,Z882⟩,⟨Z1205,Z2833,Z1205,Z1205⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1600,Z3866,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R Z646 u69 69),(R (R (R (R (R Z2194 u35 35) u41 41) u44 44) u59 59) u171 171),Z4041,(R Z646 u69 69)⟩,⟨Z935,Z2484,Z935,Z935⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z2910 u116 116),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨Z467,(R Z1760 u97 97),Z3964,Z467⟩,⟨(R u71 Z746 71),(R u101 Z2317 101),Z4070,(R u71 Z746 71)⟩,⟨(R Z1020 u116 116),(R u52 Z2650 52),(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨Z1425,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z1425,Z1425⟩⟩,⟨⟨(R (R Z514 u3 3) u9 9),(R Z1870 u116 116),(R u33 Z3985 33),(R (R Z514 u3 3) u9 9)⟩,⟨Z791,Z2369,Z4105,Z791⟩,⟨(R u71 Z1163 71),Z2780,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u94 Z1533 94),Z3299,(R u94 Z1533 94),(R u94 Z1533 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u94 Z1538 94),Z3310,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z529,(R u101 Z1933 101),Z3993,Z529⟩,⟨Z800,Z2374,Z4110,Z800⟩,⟨(R u71 Z1174 71),Z2791,(R u71 Z1174 71),(R u71 Z1174 71)⟩⟩,⟨⟨Z185,Z1559,Z3545,Z185⟩,⟨Z586,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),(R u33 Z4020 33),Z586⟩,⟨Z899,Z2439,Z4157,Z899⟩,⟨Z1221,(R Z2858 u103 103),Z1221,Z1221⟩⟩,⟨⟨(R u71 Z368 71),(R u94 Z1634 94),Z3941,(R u71 Z368 71)⟩,⟨(R u7 Z707 7),Z2254,Z4048,(R u7 Z707 7)⟩,⟨Z950,(R (R (R Z2588 u113 113) u116 116) u122 122),Z950,Z950⟩,⟨(R u94 Z1331 94),(R u123 (R u121 Z3037 121) 123),(R u94 Z1331 94),(R u94 Z1331 94)⟩⟩,⟨⟨Z479,(R (R (R Z1814 u67 67) u97 97) u103 103),Z3973,Z479⟩,⟨Z768,Z2345,Z4077,Z768⟩,⟨(R Z1075 u69 69),(R u60 (R u52 Z2658 52) 60),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R Z1443 u124 124),Z3231,(R Z1443 u124 124),(R Z1443 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u94 Z1542 94),Z3351,(R u65 Z67 65)⟩,⟨Z546,(R u101 Z1939 101),Z3999,Z546⟩,⟨Z804,Z2389,Z4134,Z804⟩,⟨Z1187,Z2796,Z1187,Z1187⟩⟩,⟨⟨(R Z189 u67 67),Z1579,Z3689,(R Z189 u67 67)⟩,⟨Z596,(R Z2165 u105 105),Z4028,Z596⟩,⟨Z905,Z2463,Z4164,Z905⟩,⟨Z1227,(R (R Z2883 u64 64) u184 184),Z1227,Z1227⟩⟩,⟨⟨(R u65 Z418 65),Z1657,Z3951,(R u65 Z418 65)⟩,⟨(R u7 Z722 7),Z2264,Z4057,(R u7 Z722 7)⟩,⟨Z971,(R (R Z2593 u116 116) u122 122),Z971,Z971⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R u123 (R u121 Z3041 121) 123),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z485,Z1845,Z3978,Z485⟩,⟨Z774,Z2358,(R u33 Z4087 33),Z774⟩,⟨Z1089,(R u60 (R u52 Z2665 52) 60),Z1089,Z1089⟩,⟨(R (R Z1499 u89 89) u125 125),(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u94 Z1546 94),Z3386,(R u65 Z71 65)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z2051,Z4011,(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨Z864,Z2411,Z4141,Z864⟩,⟨Z1197,Z2811,Z1197,Z1197⟩⟩,⟨⟨(R u71 Z320 71),Z1586,Z3823,(R u71 Z320 71)⟩,⟨Z626,Z2170,Z4034,Z626⟩,⟨Z915,Z2478,Z915,Z915⟩,⟨(R u57 Z1248 57),(R Z2906 u116 116),(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨Z453,Z1753,Z3961,Z453⟩,⟨(R u71 Z739 71),(R Z2273 u124 124),Z4064,(R u71 Z739 71)⟩,⟨Z1017,(R (R Z2643 u113 113) u116 116),Z1017,Z1017⟩,⟨(R Z1388 u89 89),(R (R Z3129 u45 45) u53 53),(R Z1388 u89 89),(R Z1388 u89 89)⟩⟩,⟨⟨Z493,(R Z1867 u116 116),Z3982,Z493⟩,⟨Z780,Z2366,(R u33 Z4095 33),Z780⟩,⟨(R u7 Z1137 7),Z2753,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u94 Z1530 94),Z3293,(R u94 Z1530 94),(R u94 Z1530 94)⟩⟩⟩,⟨⟨⟨Z181,Z1555,Z3472,Z181⟩,⟨Z579,(R Z2059 u103 103),Z4016,Z579⟩,⟨(R (R Z887 u2 2) u17 17),(R Z2430 u103 103),Z4151,(R (R Z887 u2 2) u17 17)⟩,⟨Z1213,Z2834,Z1213,Z1213⟩⟩,⟨⟨(R u7 Z340 7),Z1606,Z3867,(R u7 Z340 7)⟩,⟨Z652,(R Z2218 u105 105),Z4042,Z652⟩,⟨(R (R Z940 u3 3) u17 17),Z2485,(R (R Z940 u3 3) u17 17),(R (R Z940 u3 3) u17 17)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2911 u116 116),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z469,(R Z1761 u97 97),Z3965,Z469⟩,⟨(R u71 Z751 71),(R (R Z2325 u105 105) u125 125),Z4072,(R u71 Z751 71)⟩,⟨(R Z1021 u116 116),(R u60 (R u52 Z2652 52) 60),(R Z1021 u116 116),(R Z1021 u116 116)⟩,⟨Z1426,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z1426,Z1426⟩⟩,⟨⟨Z520,(R u101 Z1891 101),Z3987,Z520⟩,⟨Z794,Z2370,Z4106,Z794⟩,⟨(R u71 Z1165 71),Z2781,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u94 Z1534 94),Z3300,(R u94 Z1534 94),(R u94 Z1534 94)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2482636 ok2482636)
