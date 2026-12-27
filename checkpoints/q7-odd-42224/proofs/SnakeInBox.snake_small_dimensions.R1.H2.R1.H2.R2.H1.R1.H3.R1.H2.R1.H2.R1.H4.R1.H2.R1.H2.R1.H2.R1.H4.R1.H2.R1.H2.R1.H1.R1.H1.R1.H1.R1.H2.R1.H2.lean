import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2478430 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 15301927012) (lf 286725) (lf 286725)) (lf 100617059377319) (lf 663631) (lf 15906726117)) (node (node (lf 1302663) (lf 12886310976) (lf 1302663) (lf 1302663)) (lf 16040452263) (lf 1777753) (lf 7852564565)) (node (node (lf 18143619768341) (lf 2031683) (lf 18143619768341) (lf 18143619768341)) (lf 138001528610987) (lf 139103053652125) (lf 3244303)) (node (lf 53328528777241) (lf 117111747322053) (lf 130307766132963) (lf 3473751))) (node (node (node (lf 4630618117) (lf 109961363914776) (lf 4630618117) (lf 4630618117)) (lf 89464347826477860678582308) (lf 123709085524113) (lf 1957999)) (node (node (lf 11879587985) (lf 12214460470) (lf 11879587985) (lf 11879587985)) (lf 11879686289) (lf 123709622509721) (lf 8255266875)) (node (node (lf 32437539397651) (lf 14227767375) (lf 32437539397651) (lf 32437539397651)) (lf 35738356211743) (lf 123710025195735) (lf 3522845)) (node (lf 123708011454617) (lf 8486430125394151096454) (lf 108203214782563297027211302) (lf 3359079))) (node (node (node (lf 1237127) (lf 10469531676) (lf 1237127) (lf 1237127)) (lf 102816082665643) (lf 46734814781461) (lf 16040927409)) (node (node (lf 15944596496403) (lf 116560715481146) (lf 15944596496403) (lf 15944596496403)) (lf 12282388643) (lf 14967087323) (lf 16980590812)) (node (node (lf 88521223397525) (lf 117661971955796) (lf 88521223397525) (lf 88521223397525)) (lf 140200551866527) (lf 123710025212113) (lf 3473719)) (node (lf 11476983971) (lf 8560226109437932765320) (lf 128108608659657) (lf 3187075))) (node (node (node (lf 7379454317793297612932) (lf 105564391079976) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 792728653582860428) (lf 990910679573102740) (lf 974931)) (node (node (lf 30238247673875) (lf 126456722931776) (lf 30238247673875) (lf 30238247673875)) (lf 93696104730988573316399126) (lf 68725718556749) (lf 8523849793)) (node (node (lf 6375596059) (lf 138553498501216) (lf 6375596059) (lf 6375596059)) (lf 12953567392) (lf 6778806307) (lf 3490121)) (node (lf 11342749829) (lf 1053962173398220994) (lf 9150634525732254580904) (lf 12214919222)))) (node (node (node (node (lf 1106053) (lf 2031751) (lf 1106053) (lf 1106053)) (lf 6715398561535624495238) (lf 1712335) (lf 130307900350637)) (node (node (lf 1695919) (lf 14228488276) (lf 1695919) (lf 1695919)) (lf 35737416572945) (lf 53332287348809) (lf 7986798679)) (node (node (lf 84628054252196339615170568) (lf 17046683715) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1126004372998013082) (lf 9298167940976811278492) (lf 3227927)) (node (lf 87046201075363972919820304) (lf 125908377247941) (lf 128108474179749) (lf 3162463))) (node (node (node (lf 10000375941) (lf 117657945423896) (lf 10000375941) (lf 10000375941)) (lf 92919941079177) (lf 1728595) (lf 17114718443)) (node (node (lf 1204243) (lf 123157516910646) (lf 1204243) (lf 1204243)) (lf 12953460881) (lf 136904298930389) (lf 16980599003)) (node (node (lf 102815008792731) (lf 15033172047) (lf 102815008792731) (lf 102815008792731)) (lf 69823216705591) (lf 140202833862815) (lf 3408169)) (node (lf 8265006124671624773784) (lf 99135754527527676485877828) (lf 1071984270166999238) (lf 3506535))) (node (node (node (lf 22541666164741) (lf 13892812828) (lf 22541666164741) (lf 22541666164741)) (lf 129205167038635) (lf 102762974726248130400632852) (lf 130857723297968)) (node (node (lf 46730922074117) (lf 126456320278586) (lf 46730922074117) (lf 46730922074117)) (lf 12013838485) (lf 16846151899) (lf 8523735135)) (node (node (lf 88521223348365) (lf 16644735060) (lf 88521223348365) (lf 88521223348365)) (lf 9371810785588751483038) (lf 123710025113761) (lf 3391803)) (node (lf 8338730055520019054755) (lf 745551) (lf 136904835915977) (lf 3416479))) (node (node (node (lf 112710479126669) (lf 11274936360) (lf 112710479126669) (lf 112710479126669)) (lf 1062944631225090188) (lf 103367511432038939215151126) (lf 811059)) (node (node (lf 47832447000599) (lf 13423370312) (lf 47832447000599) (lf 47832447000599)) (lf 104465887019158) (lf 139103322218715) (lf 3227907)) (node (node (lf 14966595743) (lf 138553766936676) (lf 14966595743) (lf 14966595743)) (lf 581699) (lf 15772459235) (lf 3260747)) (node (lf 15369347237) (lf 6241755205) (lf 7181459499) (lf 12886007872)))) (node (node (node (node (lf 1204359) (lf 17046757502) (lf 1204359) (lf 1204359)) (lf 26940786663461) (lf 1712209) (lf 15906676909)) (node (node (lf 3288473613) (lf 15436447846) (lf 3288473613) (lf 3288473613)) (lf 11879702701) (lf 53332287332377) (lf 2040040)) (node (node (lf 119307280507029) (lf 116561655005256) (lf 119307280507029) (lf 119307280507029)) (lf 68723570860061) (lf 53332690034775) (lf 3424537)) (node (lf 106113677910169) (lf 8412670170696942895236) (lf 1062975421309026468) (lf 3440993))) (node (node (node (lf 13221666949) (lf 16644243480) (lf 13221666949) (lf 13221666949)) (lf 1044931881915957412) (lf 14430150867) (lf 17114718383)) (node (node (lf 10403094675) (lf 138550679928886) (lf 10403094675) (lf 10403094675)) (lf 3691405347) (lf 123709622395033) (lf 17114816699)) (node (node (lf 120409073868947) (lf 15435874383) (lf 120409073868947) (lf 120409073868947)) (lf 140200686117051) (lf 9371954918371161129118) (lf 3309867)) (node (lf 1335331) (lf 114912455614661) (lf 1071983720075411622) (lf 3309935))) (node (node (node (lf 40134926082057) (lf 125354795368476) (lf 40134926082057) (lf 40134926082057)) (lf 1053937981860438178) (lf 119311307530389) (lf 129757943038128)) (node (node (lf 10537345173) (lf 13087801408) (lf 10537345173) (lf 10537345173)) (lf 11946721428) (lf 9224371956933029675162) (lf 140204578693311)) (node (node (lf 8117288054694580748428) (lf 125358687682646) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 4362592317) (lf 1013431976714764496) (lf 3440961)) (node (lf 95119098552483) (lf 1679555) (lf 15638241449) (lf 3383707))) (node (node (node (lf 647185) (lf 123156577386536) (lf 647185) (lf 647185)) (lf 7449468971) (lf 119311441748119) (lf 2056403)) (node (node (lf 100615985488019) (lf 14362001475) (lf 100615985488019) (lf 100615985488019)) (lf 35737953558569) (lf 123709890928845) (lf 3482023)) (node (node (lf 12819095703) (lf 139653412798566) (lf 12819095703) (lf 12819095703)) (lf 1630403) (lf 15772442787) (lf 3375445)) (node (lf 1368103) (lf 15906513101) (lf 16040943843) (lf 1695879)))) (node (node (node (node (lf 1597603) (lf 100065759117336) (lf 1597603) (lf 1597603)) (lf 57727112241161) (lf 14027432137) (lf 139104127590605)) (node (node (lf 14026940557) (lf 102266795671606) (lf 14026940557) (lf 14026940557)) (lf 106114751766697) (lf 119311441764553) (lf 2056315)) (node (node (lf 720660063086346376) (lf 126457259802696) (lf 720660063086346376) (lf 720660063086346376)) (lf 35738356244527) (lf 69825364451415) (lf 3277083)) (node (lf 106113677893777) (lf 98530627489893313900199942) (lf 108203214782563847118798886) (lf 3424613))) (node (node (node (lf 188423) (lf 11544002588) (lf 188423) (lf 188423)) (lf 1400875) (lf 14430134419) (lf 16040960233)) (node (node (lf 12013723795) (lf 13087752250) (lf 12013723795) (lf 12013723795)) (lf 1532083) (lf 9150562459341049888920) (lf 114852565098911132447113276)) (node (node (lf 1286173) (lf 16912449615) (lf 1286173) (lf 1286173)) (lf 140200686117039) (lf 6510338141) (lf 3309873)) (node (lf 11208532131) (lf 128106595147913) (lf 57731273269289) (lf 3473779))) (node (node (node (lf 110512261177481) (lf 139648446742556) (lf 110512261177481) (lf 110512261177481)) (lf 130303739125925) (lf 990910679573217476) (lf 958547)) (node (node (lf 14295474325) (lf 116561118134336) (lf 14295474325) (lf 14295474325)) (lf 93696104730989123407855654) (lf 53332555767885) (lf 140204511576254)) (node (node (lf 990879889489035404) (lf 139652339056726) (lf 990879889489035404) (lf 990879889489035404)) (lf 4362477601) (lf 1013430876934635680) (lf 3227975)) (node (lf 125905692565667) (lf 1925327) (lf 16712016073) (lf 11274616839))) (node (node (node (lf 1187975) (lf 138549740404776) (lf 1187975) (lf 1187975)) (lf 11745452199) (lf 999917878962176150) (lf 1728691)) (node (node (lf 6715326495144419672198) (lf 15301640259) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1531963) (lf 123709890863261) (lf 3195149)) (node (lf 18144022470681) (lf 55531042054213) (lf 107598678076773038304280612) (lf 3490133)) (node (lf 56628540137507) (lf 15906611405) (lf 1941613) (lf 14362402902))))) (node (node (node (node (node (lf 286727) (lf 15435874311) (lf 286727) (lf 286727)) (lf 127005338443943) (lf 647239) (lf 16980484331)) (node (node (lf 1433735) (lf 1597612) (lf 1433735) (lf 1433735)) (lf 16040583343) (lf 53332287348821) (lf 8523800679)) (node (node (lf 31337759301653) (lf 2031811) (lf 31337759301653) (lf 31337759301653)) (lf 855786745484361882) (lf 9298167940976811344076) (lf 3260687)) (node (lf 35736342700049) (lf 125907840344261) (lf 128108474425509) (lf 3490135))) (node (node (node (lf 10000343173) (lf 10201194520) (lf 10000343173) (lf 10000343173)) (lf 89464347826474012186542088) (lf 14027399313) (lf 61030076833839)) (node (node (lf 14027071633) (lf 13893025846) (lf 14027071633) (lf 14027071633)) (lf 106114751733905) (lf 136903762043081) (lf 8255135803)) (node (node (lf 50031738724379) (lf 14228774996) (lf 50031738724379) (lf 50031738724379)) (lf 69823350956087) (lf 140202833862875) (lf 3178785)) (node (lf 123708011454609) (lf 8486466157489704943750) (lf 131407277777123) (lf 3408231))) (node (node (node (lf 1368199) (lf 13087506460) (lf 1368199) (lf 1368199)) (lf 129204361732267) (lf 51132995510293) (lf 16040730801)) (node (node (lf 46730922074131) (lf 117660227125306) (lf 46730922074131) (lf 46730922074131)) (lf 12282388627) (lf 14832853203) (lf 139105000063196)) (node (node (lf 86322065875085) (lf 123159530176596) (lf 86322065875085) (lf 86322065875085)) (lf 140200551833775) (lf 123710025212065) (lf 3506487)) (node (lf 12013854883) (lf 8560262142083443769480) (lf 16712016103) (lf 3219847))) (node (node (node (lf 1155085) (lf 11274838056) (lf 1155085) (lf 1155085)) (lf 1062946280693907620) (lf 1761367) (lf 974899)) (node (node (lf 47830433718291) (lf 16644571200) (lf 47830433718291) (lf 47830433718291)) (lf 105015642841239) (lf 68725718556701) (lf 8523620417)) (node (node (lf 4228112407) (lf 139653010145376) (lf 4228112407) (lf 4228112407)) (lf 106115624206496) (lf 7181492323) (lf 3539273)) (node (lf 15369314469) (lf 1679437) (lf 7449976939) (lf 12482723847)))) (node (node (node (node (lf 1204357) (lf 16912449543) (lf 1204357) (lf 1204357)) (lf 8486285992611741450374) (lf 1695943) (lf 139104127639725)) (node (node (lf 927837191354318982) (lf 14362706006) (lf 927837191354318982) (lf 927837191354318982)) (lf 1369121227842846736) (lf 53332287348761) (lf 7986798647)) (node (node (lf 84628054252200188107210760) (lf 17047249022) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1126002723126591642) (lf 9298154428528259072156) (lf 3277079)) (node (lf 88521357631641) (lf 125908377182341) (lf 1062977070778040516) (lf 3211615))) (node (node (node (lf 11074117765) (lf 123155503644696) (lf 11074117765) (lf 11074117765)) (lf 128104447402149) (lf 5839167571) (lf 16040943791)) (node (node (lf 1812127763) (lf 125356540198966) (lf 1812127763) (lf 1812127763)) (lf 7084346957107568115856) (lf 136903762026697) (lf 16980598971)) (node (node (lf 102814874558611) (lf 15034081376) (lf 102814874558611) (lf 102814874558611)) (lf 106115691405495) (lf 140202699612375) (lf 3424553)) (node (lf 8265006124671624773776) (lf 99135754527523827993837576) (lf 1071984270166999206) (lf 3539303))) (node (node (node (lf 40133852209157) (lf 116558702215196) (lf 40133852209157) (lf 40133852209157)) (lf 102816082649251) (lf 102762974708232082422267924) (lf 1071986469257216176)) (node (node (lf 10268876947) (lf 16644522042) (lf 10268876947) (lf 10268876947)) (lf 1458340) (lf 14967070875) (lf 115457101795695841518534718)) (node (node (lf 121506840682645) (lf 138552693194836) (lf 121506840682645) (lf 121506840682645)) (lf 9371810785588483047582) (lf 123709890961569) (lf 3440955)) (node (lf 1351717) (lf 876623) (lf 136904835915945) (lf 3441021))) (node (node (node (lf 95118293049477) (lf 13892911144) (lf 95118293049477) (lf 95118293049477)) (lf 1062946280693858444) (lf 103367511405016791359471638) (lf 679987)) (node (node (lf 84023517546408279781031942) (lf 1695939) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 100617260679318) (lf 123709890977949) (lf 3252619)) (node (node (lf 10671579287) (lf 139653278580836) (lf 10671579287) (lf 10671579287)) (lf 680003) (lf 15369789603) (lf 3293515)) (node (lf 125905692565637) (lf 7315496973) (lf 16040960235) (lf 1597575)))) (node (node (node (node (lf 1335431) (lf 85772107743256) (lf 1335431) (lf 1335431)) (lf 22542605918217) (lf 12396576851988690042896) (lf 16980484301)) (node (node (lf 3288473609) (lf 2031788) (lf 3288473609) (lf 3288473609)) (lf 106114751783081) (lf 48933972287513) (lf 2040024)) (node (node (lf 119307280507017) (lf 117661166649416) (lf 119307280507017) (lf 119307280507017)) (lf 68723839311901) (lf 69825498701915) (lf 3473689)) (node (lf 123708011454623) (lf 8412670172895966150788) (lf 1062977070777794724) (lf 3514795))) (node (node (node (lf 13221798021) (lf 138548666662936) (lf 13221798021) (lf 13221798021)) (lf 8560081976655523119240) (lf 14698586323) (lf 140203773485287)) (node (node (lf 12013707411) (lf 139650191573046) (lf 12013707411) (lf 12013707411)) (lf 3691405331) (lf 136904298930329) (lf 16846250171)) (node (node (lf 837756402579759250) (lf 15436734566) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115691372719) (lf 9371950412022486253726) (lf 3326251)) (node (lf 2885984291) (lf 119310502125765) (lf 1908841) (lf 3482023))) (node (node (node (lf 92919001325701) (lf 126454307012636) (lf 92919001325701) (lf 92919001325701)) (lf 1053944579064422562) (lf 121510330785941) (lf 974965)) (node (node (lf 10268876933) (lf 109964048269376) (lf 10268876933) (lf 10268876933)) (lf 1343636) (lf 1810525) (lf 140203773386943)) (node (node (lf 990879889489084564) (lf 126458199326806) (lf 990879889489084564) (lf 990879889489084564)) (lf 4362592313) (lf 1013431976714764448) (lf 3522881)) (node (lf 11342749859) (lf 1794253) (lf 136904835899593) (lf 3441023))) (node (node (node (lf 647199) (lf 125355600674856) (lf 647199) (lf 647199)) (lf 11879702695) (lf 122610110881991) (lf 2056371)) (node (node (lf 118208171532435) (lf 14362894422) (lf 118208171532435) (lf 118208171532435)) (lf 35737953558553) (lf 139103322218709) (lf 3514795)) (node (node (lf 14966579351) (lf 16913465468) (lf 14966579351) (lf 14966579351)) (lf 1728707) (lf 8634112179769926238370) (lf 3391829)) (node (lf 30239321546787) (lf 14832738501) (lf 16040943787) (lf 14227767303)))) (node (node (node (node (lf 873787397950718084) (lf 102264782405656) (lf 873787397950718084) (lf 873787397950718084)) (lf 26940786647049) (lf 15101206733) (lf 139104127590573)) (node (node (lf 10805715081) (lf 105565330604086) (lf 10805715081) (lf 10805715081)) (lf 11879686313) (lf 136903762043093) (lf 8523849851)) (node (node (lf 972865490711134344) (lf 16644636744) (lf 972865490711134344) (lf 972865490711134344)) (lf 35738356244511) (lf 105784551419033653416149022) (lf 3375389)) (node (lf 123705863938193) (lf 98531217785703672605851654) (lf 108202919607636519910162470) (lf 3457381))) (node (node (node (lf 319495) (lf 100066027552796) (lf 319495) (lf 319495)) (lf 58827831894059) (lf 14698569875) (lf 16040960209)) (node (node (lf 14161240211) (lf 109963645616186) (lf 14161240211) (lf 14161240211)) (lf 1466531) (lf 6376104027) (lf 139105067180253)) (node (node (lf 18143888236565) (lf 16913129596) (lf 18143888236565) (lf 18143888236565)) (lf 140200686117023) (lf 6510338129) (lf 3359031)) (node (lf 11476967587) (lf 128107668906181) (lf 57731139051561) (lf 3539315))) (node (node (node (lf 6198790635083801870468) (lf 11544100904) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 97318390243469) (lf 990910679573217428) (lf 958515)) (node (node (lf 14295408773) (lf 117660629778496) (lf 14295408773) (lf 14295408773)) (lf 93696104730989123407855638) (lf 68725987057749) (lf 140203706269886)) (node (node (lf 6375612447) (lf 125359358771296) (lf 6375612447) (lf 6375612447)) (lf 96716463925156082222497824) (lf 1859683) (lf 3375433)) (node (lf 15369281699) (lf 1794243) (lf 16712016041) (lf 11275395112))) (node (node (node (lf 1302673) (lf 139649252048936) (lf 1302673) (lf 1302673)) (lf 12819226795) (lf 972895731106496662) (lf 137454121795762)) (node (node (lf 7895918115861830975622) (lf 15302418532) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 94905178124558541550665770) (lf 139103322218653) (lf 3244301)) (node (lf 35736342749209) (lf 46734143692805) (lf 107598678058756990325784612) (lf 3539285)) (node (lf 56628540203047) (lf 14832738445) (lf 68726792478821) (lf 15033171975))))) (node (node (node (node (node (lf 286739) (lf 15436144742) (lf 286739) (lf 286739)) (lf 127005875298467) (lf 778319) (lf 15906726061)) (node (node (lf 1433759) (lf 13423181896) (lf 1433759) (lf 1433759)) (lf 1450033) (lf 48934106603593) (lf 8523800663)) (node (node (lf 84628054144109948558278664) (lf 16912449603) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 1126004372998078634) (lf 8265136760400524181660) (lf 3293455)) (node (lf 53328528744465) (lf 125908377215173) (lf 130307497681093) (lf 3539287))) (node (node (node (lf 11074084997) (lf 13892780056) (lf 11074084997) (lf 11074084997)) (lf 89464347826477860678582280) (lf 15101206673) (lf 13503584176538449985582)) (node (node (lf 14027202705) (lf 116560447045686) (lf 14027202705) (lf 14027202705)) (lf 12953460905) (lf 136903762043033) (lf 17114833147)) (node (node (lf 10404368998033204142098) (lf 14362001487) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638576148527) (lf 140202833862871) (lf 3457315)) (node (lf 7084274890716363292816) (lf 1646665) (lf 128108608643239) (lf 3424615))) (node (node (node (lf 1630343) (lf 109961632350236) (lf 1630343) (lf 1630343)) (lf 102815948431523) (lf 102762974726248130400632900) (lf 15906709681)) (node (node (lf 15944596496389) (lf 123157785346106) (lf 15944596496389) (lf 15944596496389)) (lf 12550824099) (lf 16846135515) (lf 16980476124)) (node (node (lf 121506572230805) (lf 125358553464916) (lf 121506572230805) (lf 121506572230805)) (lf 140200551833759) (lf 123710025179345) (lf 3522871)) (node (lf 15235080355) (lf 8560262142083443753096) (lf 15638257865) (lf 3375485))) (node (node (node (lf 1207006482650996740) (lf 13087604776) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 8707655931444491223180) (lf 103367511432038939215151174) (lf 1007715)) (node (node (lf 30238650343447) (lf 138551351017536) (lf 30238650343447) (lf 30238650343447)) (lf 855784546461073558) (lf 68725718491165) (lf 8389402689)) (node (node (lf 10805829783) (lf 126459138850916) (lf 10805829783) (lf 10805829783)) (lf 106115624206496) (lf 6913024035) (lf 3195211)) (node (lf 125905424130181) (lf 7315529805) (lf 7315742763) (lf 12483354682)))) (node (node (node (node (lf 1335429) (lf 16912539772) (lf 1335429) (lf 1335429)) (lf 8486322024707295297670) (lf 1827023) (lf 16980484325)) (node (node (lf 1187857) (lf 15033794656) (lf 1187857) (lf 1187857)) (lf 1369129474381430800) (lf 48934106505241) (lf 7986667575)) (node (node (lf 84628054252200188107194376) (lf 13422420040) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 35738222026781) (lf 9298167940976408625308) (lf 3375385)) (node (lf 106113677910173) (lf 7822338331541218279556) (lf 1062977070778040484) (lf 3277151))) (node (node (node (lf 13221601413) (lf 125354526933016) (lf 13221601413) (lf 13221601413)) (lf 128104447402121) (lf 6107603027) (lf 17114718439)) (node (node (lf 82814444134824463330082835) (lf 126456051843126) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1466419) (lf 136903762026649) (lf 17114816747)) (node (node (lf 120409073885339) (lf 15301640271) (lf 120409073885339) (lf 120409073885339)) (lf 106115691405487) (lf 140202699579551) (lf 3457321)) (node (lf 8265006124671624741008) (lf 99135754527527676485877768) (lf 1044962122311188646) (lf 3309933))) (node (node (node (lf 22541666230281) (lf 117658213859356) (lf 22541666230281) (lf 22541666230281)) (lf 129205167022243) (lf 102762974726246480931749908) (lf 130857723101360)) (node (node (lf 10537312403) (lf 138550948364346) (lf 10537312403) (lf 10537312403)) (lf 1458324) (lf 14698569883) (lf 140204578824415)) (node (node (lf 121506840682637) (lf 139652204838996) (lf 121506840682637) (lf 121506840682637)) (lf 9371806279240076607646) (lf 123709890896033) (lf 3375425)) (node (lf 55528088969251) (lf 12175328519692063703106) (lf 16712016101) (lf 3539325))) (node (node (node (lf 112711552966797) (lf 116559507521576) (lf 112711552966797) (lf 112711552966797)) (lf 3288719403) (lf 103367511432038939215052822) (lf 111830139851395718072385586)) (node (node (lf 100615582834835) (lf 14227767363) (lf 100615582834835) (lf 100615582834835)) (lf 104465886920854) (lf 139103053766869) (lf 3285391)) (node (node (lf 12819095707) (lf 16644882534) (lf 12819095707) (lf 12819095707)) (lf 811075) (lf 15772475619) (lf 3342667)) (node (lf 15369281669) (lf 14027432133) (lf 15906726115) (lf 13422878792)))) (node (node (node (node (lf 1335443) (lf 92369177608216) (lf 1335443) (lf 1335443)) (lf 26940786663433) (lf 12396644407632502292496) (lf 16980484269)) (node (node (lf 10805715085) (lf 16912842876) (lf 10805715085) (lf 10805715085)) (lf 11879702697) (lf 53332287234073) (lf 16712007896)) (node (node (lf 88520954912905) (lf 123158724870216) (lf 88520954912905) (lf 88520954912905)) (lf 1564735) (lf 69825498701911) (lf 3490073)) (node (lf 88521223381137) (lf 1630279) (lf 1892455) (lf 3375461))) (node (node (node (lf 1105927) (lf 139648178307096) (lf 1105927) (lf 1105927)) (lf 1044928033423917192) (lf 14295916691) (lf 140203773452463)) (node (node (lf 14161191059) (lf 105565599039546) (lf 14161191059) (lf 14161191059)) (lf 3959840803) (lf 136903761928345) (lf 16846119099)) (node (node (lf 981871590655615122) (lf 2031695) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115691372703) (lf 1843297) (lf 3178801)) (node (lf 6644129827) (lf 119311039013063) (lf 57731273498697) (lf 3359091))) (node (node (node (lf 110512261111941) (lf 16644276252) (lf 110512261111941) (lf 110512261111941)) (lf 97318390292645) (lf 121510599237829) (lf 1007733)) (node (node (lf 14295441557) (lf 12885549120) (lf 14295441557) (lf 14295441557)) (lf 1499191) (lf 53332555817045) (lf 140204511707358)) (node (node (lf 990879889489084556) (lf 16644751446) (lf 990879889489084556) (lf 990879889489084556)) (lf 4362592305) (lf 1013431976714698912) (lf 3547567)) (node (lf 125905424130211) (lf 1925325) (lf 136904835899561) (lf 10201653272))) (node (node (node (lf 647215) (lf 126455112319016) (lf 647215) (lf 647215)) (lf 12819243183) (lf 122610110881943) (lf 1859795)) (node (node (lf 118209782145171) (lf 15033172035) (lf 118209782145171) (lf 118209782145171)) (lf 31339772715033) (lf 123709890928797) (lf 3547567)) (node (node (lf 14966841503) (lf 17047683198) (lf 14966841503) (lf 14966841503)) (lf 1859779) (lf 1876069) (lf 3424597)) (node (lf 30239724216359) (lf 15906480325) (lf 15772442795) (lf 14228185172)))) (node (node (node (node (lf 1089541) (lf 105563317338136) (lf 1089541) (lf 1089541)) (lf 57727649128457) (lf 14027432081) (lf 130307497500845)) (node (node (lf 11879456905) (lf 13087719478) (lf 11879456905) (lf 11879456905)) (lf 106114751766673) (lf 123709622509769) (lf 8389615675)) (node (node (lf 1269787) (lf 138551887888456) (lf 1269787) (lf 1269787)) (lf 69823350956091) (lf 105785658228184424664121374) (lf 3391773)) (node (lf 123708011454621) (lf 127008023060679) (lf 108203214755541699262988326) (lf 3506533))) (node (node (node (lf 581639) (lf 102265050841116) (lf 581639) (lf 581639)) (lf 1342130966160039970) (lf 8043744303020015894674) (lf 16040960177)) (node (node (lf 7748434236364146507923) (lf 12482895930) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1466515) (lf 6376087579) (lf 139105000063196)) (node (node (lf 85837127663781805736280084) (lf 17046683727) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 140200551866551) (lf 6510223393) (lf 3408183)) (node (lf 12013838499) (lf 8560262142083443769540) (lf 15638257893) (lf 3252619))) (node (node (node (lf 7379382255801213173892) (lf 100066832859176) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 130304007577765) (lf 972894631594852500) (lf 1007735)) (node (node (lf 7822122132367603810436) (lf 123158187999296) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 93696104703966975552176150) (lf 53332555767837) (lf 1148555359906676926)) (node (node (lf 2080595991) (lf 126458870415456) (lf 2080595991) (lf 2080595991)) (lf 106115624206496) (lf 6913040483) (lf 3408201)) (node (lf 11611218085) (lf 1925315) (lf 15638012073) (lf 1409159))) (node (node (node (lf 1433745) (lf 12215222326) (lf 1433745) (lf 1433745)) (lf 16040452267) (lf 999917878962077846) (lf 8389566565)) (node (node (lf 7896026205551489900678) (lf 15435874371) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 94905178124558541550665754) (lf 139103053717709) (lf 3162383)) (node (lf 18143888220177) (lf 55531042086981) (lf 107598678076771388835266596) (lf 3359063)) (node (lf 100616656707747) (lf 15906480269) (lf 68726792429645) (lf 15033491552))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 2031623) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875364007) (lf 909391) (lf 139104127639781)) (node (node (lf 1695903) (lf 1695916) (lf 1695903) (lf 1695903)) (lf 35737416622121) (lf 48934106603545) (lf 8523800631)) (node (node (lf 84628054252200188107210772) (lf 16913031292) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1126004372998078618) (lf 9298167940976811344028) (lf 3358995)) (node (lf 53330676293657) (lf 117111478853765) (lf 130307766132901) (lf 3359067))) (node (node (node (lf 13221568645) (lf 116558433779736) (lf 13221568645) (lf 13221568645)) (lf 89464347826477860678565896) (lf 8265082710607389065360) (lf 16040943847)) (node (node (lf 7674638256168252833928) (lf 117659958689846) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879653521) (lf 123709622493385) (lf 16980599019)) (node (node (lf 87421711769747) (lf 14362992726) (lf 87421711769747) (lf 87421711769747)) (lf 34638576148511) (lf 123710025162911) (lf 3375401)) (node (lf 8264866511433774596240) (lf 57729259986953) (lf 131407277777063) (lf 3457383))) (node (node (node (lf 1122313) (lf 10469629980) (lf 1122313) (lf 1122313)) (lf 129204227498147) (lf 102762089264516544363790356) (lf 130857723298000)) (node (node (lf 46731190542357) (lf 125356808634426) (lf 46731190542357) (lf 46731190542357)) (lf 12550824083) (lf 14832853147) (lf 2089087)) (node (node (lf 121506572230797) (lf 126458065109076) (lf 121506572230797) (lf 121506572230797)) (lf 7084410014100092207262) (lf 123710025179297) (lf 3359035)) (node (lf 15235113123) (lf 647245) (lf 15638257833) (lf 3391869))) (node (node (node (lf 95118293082253) (lf 109962437656616) (lf 95118293082253) (lf 95118293082253)) (lf 1062946280693907596) (lf 103366625961301253300994070) (lf 811091)) (node (node (lf 47830836387863) (lf 139650862661696) (lf 47830836387863) (lf 47830836387863)) (lf 104465887019174) (lf 123709890978005) (lf 3195139)) (node (node (lf 12819112095) (lf 16644866148) (lf 12819112095) (lf 12819112095)) (lf 12953452704) (lf 15504023779) (lf 3244363)) (node (lf 11611185285) (lf 5436448781) (lf 7449960491) (lf 12885426183)))) (node (node (node (node (lf 1597573) (lf 17046683655) (lf 1597573) (lf 1597573)) (lf 1384489) (lf 1958095) (lf 15906676941)) (node (node (lf 1140957193) (lf 15302230116) (lf 1140957193) (lf 1140957193)) (lf 106114751783085) (lf 53332287332425) (lf 16712007896)) (node (node (lf 88520954929301) (lf 13893173320) (lf 88520954929301) (lf 88520954929301)) (lf 68723839311931) (lf 1826911) (lf 3408153)) (node (lf 123705863954589) (lf 8412634141899923931268) (lf 1044961022799544484) (lf 3318163))) (node (node (node (lf 11074183301) (lf 126454038577176) (lf 11074183301) (lf 11074183301)) (lf 792726454291169416) (lf 5704933395) (lf 16040911023)) (node (node (lf 10134659219) (lf 16644489270) (lf 10134659219) (lf 10134659219)) (lf 3959873587) (lf 136904298930377) (lf 17114816731)) (node (node (lf 102815008776339) (lf 15302516836) (lf 102815008776339) (lf 102815008776339)) (lf 106115691405471) (lf 8265145767599913156766) (lf 3522857)) (node (lf 8265006124671490523280) (lf 99135754527527676485861384) (lf 1071984270166769830) (lf 3285391))) (node (node (node (lf 40133852274697) (lf 123155772080156) (lf 40133852274697) (lf 40133852274697)) (lf 837765199746654370) (lf 102762974726248130400518164) (lf 130857454665904)) (node (node (lf 14295408787) (lf 139650460008506) (lf 14295408787) (lf 14295408787)) (lf 11946721428) (lf 16846119067) (lf 140204578824383)) (node (node (lf 720662262378037388) (lf 123159664394326) (lf 720662262378037388) (lf 720662262378037388)) (lf 1581121) (lf 123709622460577) (lf 3408193)) (node (lf 55528088969221) (lf 1695949) (lf 15638241481) (lf 3359103))) (node (node (node (lf 918820095555379332) (lf 117659019165736) (lf 918820095555379332) (lf 918820095555379332)) (lf 3154468903) (lf 122610110882003) (lf 2056419)) (node (node (lf 100615985504407) (lf 14228676692) (lf 100615985504407) (lf 100615985504407)) (lf 855784546461073558) (lf 139103053766813) (lf 3350935)) (node (node (lf 14966579355) (lf 138553901154406) (lf 14966579355) (lf 14966579355)) (lf 1614019) (lf 15504007331) (lf 3178833)) (node (lf 8412490009117514285188) (lf 14832771277) (lf 15906726059) (lf 1105999)))) (node (node (node (node (lf 1597587) (lf 11543969816) (lf 1597587) (lf 1597587)) (lf 57728185999399) (lf 123709085556937) (lf 15906480301)) (node (node (lf 11879456909) (lf 17047060606) (lf 11879456909) (lf 11879456909)) (lf 12953460911) (lf 123709622509781) (lf 16712007896)) (node (node (lf 119307817394325) (lf 125357748158536) (lf 119307817394325) (lf 119307817394325)) (lf 35738356244535) (lf 53332690001951) (lf 3522841)) (node (lf 106113677893785) (lf 56630687899719) (lf 108203214782563847118798918) (lf 3391845))) (node (node (node (lf 73735) (lf 92369446043676) (lf 73735) (lf 73735)) (lf 1044931881915941000) (lf 14698602707) (lf 9372022478413690945710)) (node (node (lf 10403111059) (lf 12482797626) (lf 10403111059) (lf 10403111059)) (lf 1499315) (lf 8265118743802991411352) (lf 2072701)) (node (node (lf 981886983952621714) (lf 2031823) (lf 981886983952621714) (lf 981886983952621714)) (lf 140200686117047) (lf 53332690051153) (lf 3244337)) (node (lf 87650737709102135901454371) (lf 128107668906183) (lf 57731273498665) (lf 3391859))) (node (node (node (lf 92919001391241) (lf 138548935098396) (lf 92919001391241) (lf 92919001391241)) (lf 95119232770189) (lf 121510599237781) (lf 958563)) (node (node (lf 10537312389) (lf 13893107776) (lf 10537312389) (lf 10537312389)) (lf 93694038668630720082395158) (lf 68725718605909) (lf 140204511707326)) (node (node (lf 990878240020267148) (lf 138552827412566) (lf 990878240020267148) (lf 990878240020267148)) (lf 4362592289) (lf 1013431976446263456) (lf 3211591)) (node (lf 11611185315) (lf 1794255) (lf 128108474212521) (lf 10470088732))) (node (node (node (lf 9961593105864873607174) (lf 16644374568) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040468655) (lf 999917878962176198) (lf 1859763)) (node (node (lf 118209782210711) (lf 15033983072) (lf 118209782210711) (lf 118209782210711)) (lf 35737953443865) (lf 139103322218701) (lf 3178765)) (node (node (lf 1318945) (lf 139654889193596) (lf 1318945) (lf 1318945)) (lf 1613893) (lf 107598678076773038304280644) (lf 3473749)) (node (lf 56628540153895) (lf 13758931085) (lf 9224444023324234498218) (lf 14362001415)))) (node (node (node (node (lf 872488965) (lf 13087473688) (lf 872488965) (lf 872488965)) (lf 89462576903014139050622984) (lf 15101206729) (lf 139104127393965)) (node (node (lf 14026940553) (lf 109963377180726) (lf 14026940553) (lf 14026940553)) (lf 12953460909) (lf 136904298930391) (lf 8523833403)) (node (node (lf 32437673631771) (lf 139651399532616) (lf 32437673631771) (lf 32437673631771)) (lf 35738356211759) (lf 105785658228184424395685918) (lf 3440925)) (node (lf 106113677861009) (lf 7896134315035445444742) (lf 108203214782563847118569510) (lf 3539301))) (node (node (node (lf 1122439) (lf 105563585773596) (lf 1122439) (lf 1122439)) (lf 96218878664867) (lf 1744981) (lf 16040927441)) (node (node (lf 1220629) (lf 13893058618) (lf 1220629) (lf 1220629)) (lf 12550856883) (lf 104576584825608357357961242) (lf 16980590828)) (node (node (lf 85837127663781805736230924) (lf 17047347326) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 140200551866543) (lf 106389051217826615441096736) (lf 3424567)) (node (lf 15235063971) (lf 7969930299079227113608) (lf 136904835916005) (lf 3449251))) (node (node (node (lf 7379454313395251101828) (lf 102265856147496) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 130304007577741) (lf 990909030104334484) (lf 974947)) (node (node (lf 1237015) (lf 125357211287616) (lf 1237015) (lf 1237015)) (lf 93696104730989123407757334) (lf 68725987057693) (lf 8523849825)) (node (node (lf 4228112411) (lf 16644833376) (lf 4228112411) (lf 4228112411)) (lf 12953567408) (lf 7181475939) (lf 3457353)) (node (lf 95119098552453) (lf 1925339) (lf 136904835670185) (lf 12214255623))) (node (node (node (lf 1695889) (lf 12483657786) (lf 1695889) (lf 1695889)) (lf 12819226791) (lf 999917328870719638) (lf 8389566549)) (node (node (lf 1253401) (lf 15436636262) (lf 1253401) (lf 1253401)) (lf 105015911211163) (lf 139103053717661) (lf 3211535)) (node (lf 35736342732825) (lf 55531042021381) (lf 107598678076773038304034852) (lf 3408215)) (node (lf 127004935774371) (lf 8707854109071898083468) (lf 1639378441399517260) (lf 15301640199))))))
set_option maxRecDepth 524288 in
private def p2478430 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x290c5554303861219cc1814ad7898a131c1834ad5918a233c28a88c295a7185c3264ac983460d9a55fcabf15910e4e1b7839295a31714316864e8f431f443d0450b8272142a567c6290c0a19323b6c525093a1db436c4acd850a1932220c667088215ea565c42b08912b26327865107f217ac1f04ac7832e06842834ac587e60fbc1de4ac3866a0ccc0454ac1862a293255fc36f06e20ef2149c2a305252af61a18345011525fe1ea897e9577103c204864e957310ac2354ab787be140a286c5cf0b15141e28683d30a0d2ad62b38aaa956717cc12841c9848a0722558c5c50b552abe06f846a955b03840844aab8c5a16a2554c56f0cf52a9e1d484650efa1d6a552c9710d1622ca551c9590d1a22ca08ac5cb0d21017604d8023022a0172550c2b905a1280617582e904fe280254fc2cf0cf2117254ec42b090a0de42258a050aed158e2b18565130126861798317055e0d6c4d08a769537176434bc4af0d2d2a6607280e10df52a5e0f882ea93d70de44f54a958cd6112251ac67f0d7228d42244a93893e1a4a53bc0e90d1a0b6a530c3970b39287e14e828f01151cd639a80768f7f12a43494717892a2982388c7bf0e211bd637a87168dff1bfc03b498b8d4a24fc4858a1f14ee1a94485893f0f36262c4a64a918b921a3a547c06d04d11cb625a86928de31bc43964a8d89461a4a3cdc6a512ea1a943cd891f151717643484a898bbe1a42543c1dd112d26763398015015e2674175827f05d12a1633982ca8e571efc3954a8383d20b423cdc6a50f3625d2540c0c714c11e6e352879b14ff27544b54a7d855e0c5c0fb8a4d13c6089253dc975132a21ea4c9c9930e551e6e35289750f361a4253cc0f505d51e6e352879b12e91d9e3b383cc93731cb43d987128ee726e43b94a778c3e225a53ac9ff0e5129ce22384d30d89293e0e582ca93d715742bb479b8b660de434086a5121624fc50f8673059a0b2c05f81cb0c26293c362896309a629a43bb86f10f3615ec2ae85c312e11ed62ae842b0d12112c4f587710fa21ed2538c491030e041a52bc0b714ad29be26e8a6894db15ec333844a94d3123c5344a6b86f227d2534c379088d299e252869294c306045304a6586ee111a34ac4af0d29298e2498a6180a2043252fc4b30d2529760fe82e68ed30e242c846ed879a1bb43b44a5b80da09aa192c1f5064a0b6252cc2790382094a52bc16b026d1c563c98714930f19bc2b489870d7929564c9871094a70adc1754a5189d21b02527c6c50d7e1a9c4c341af8b9206ba526c68b03ee0b62110c5b703ee0882525c1f70b72088a50eca1d0d7e0fcc50f4a4789da291a3bec7d10ef9292615c82ca948f10cc22f45c18ace0e142e0858e948b267c3e24295852a022a521c66f0dad282e3528a0a94830aa414b808a947f108c0454a3d814209dc0454a1d8d8a1b043018613143906be1ce8a090cea16b20d4c1a900f606ba51dc42b08d128e634f82fa946f18c414a864e946b1f2c3bac7bf0ee928ce343832905b528c61c2858a945f15ac2c647658eca0f32516c2b7059928ae19f8341011528a630688de944f149436c476d8ce211e2377c6ab0d6225da197c6ef0ed90cb6196832e942f0c1c1858167142d2896372897294470cf41744a218bb21a3a50fc6a7143b1aa41f04a1b86720cec0454a19848a098a50bc27b011507560ea8234942b075c1684a1383ae0b2a38ec7c90e3928462a8855902d20692507c3f507e61af2506c6a50d79282e31686d694130e7423d4a0783fa0b04175432f865e022a502c79b0f661dda501c2751403059c04547218dea1c82149c293011527fe3e4879693fb074c16549fb86620c1a4fcc2bb059527de30a86be93171afc36286a7131527d6215844a93e7149423c49f1857a032c16649ef8532077411749ed8c361afa34ac5d30d2923be477801a93d710ac340866c93d31fd4491808a8f331efc3cc48b991721f9400d49e7854a193a4f2c5bf0d1d278e4cf872693c305bc09a49df89361a4a39dc73b0fa21c324eec077079a1bfc3e1876493b70b9c175817101f527662e6868e93a712a44e949d78d4a1afa4eac5cd0d21274e279845a93a316fc34849cf886211ea4e6c2bd019e0b323d2c7bf0f491d1637a87448f9f1f443e749cb81b60b4a4e4c2b705d1271e355867a8f431e842cc49c582d602dc07c49c38fa61cfe3df873e938310cc33d49bf8cae194c0fb8598937b16cc34849bb886211da4dcc7c90e1d26de3da866c936b0364168409f813e08ca4d9c1930346022a4d8c61103d216324d7c2850ca11de605f82cc8de71bcc3bc49ad8856244a4d5c26b04ce06ec12947c78f921f1a4d4c4ad0d25269e2128554931f263c35f49a58f2a268e3e887a093431d344cfc7d10e75267600d820b015e0baa4cdc641014d2666005801503dd265e0df8572932b176c34849938f7e1d4237dc00700ee1b9c3e186fe8dd704fc09e806502421bec374c0070dd61ba24c8c7b30f35263e30a8884931b10dc23f47538dea1d4a4c5c4ed09fa0f824c4c7c90ee5261e27484f707c1261603d807d068d260e05f82d09303001c1e686e90f7a1d9a4bfc3df0a1525f621282a70c9d1cd637e87c10e69066e0ee82ca831f066c0c7808a92f722ec46388c106f211121eec3dd0035113e34680e9091611aa223c4470cb2113a4bcc38508b1) (q (ReplayFast.packedGroup 6 0x24ec00c800f002e1f225bcc6a90fd7248c3f54b0b8d521a9c412800f16152dde30686bc964718345914b758c262c7a5b9c41b0aa92dc6026817d02192c8e49786130032003c5914b6f839a15e25b6c0cd16d7035c45c4b0b904a1a9c3548b0a96d3033406b87c296cf0dcc1ba867a96cb1d941f4c44907d2112a289c42d09aa144c25f4b5d90d62d725b1c1e705a52d86240844b088e10ac437849f09ba21c25afc6910b9a0adc36284bb0d820b3430a86030c261aa4017801903dd2d760078019002e1e3a5adc2110af50cd619a8a4096b30adc18684bb059a225442b81e703ae03343e4450d839612ea1c1c3830a192d5e58688928fd7003c3f54b5392ba2d4c4a94b1f91ae2c7a5aac49316612d4e2158754960b003c5824b4d88361942540c0c709ba2d345404b5193fe1d725a7c777132215ea5a6c70f131229a25a5c72f0dea0adc1138225039607c416782eb017e037c0844b4985ce0bac0b88b47815e03ea5a2c379075d2d0e0c3817f109d2d064518019001e005c3de4b3f8efa1c3259ec2e905d609fc59dc1b904152ce657f887e966f03343dd47558922031c26e84488e4709fc10544bb856e0b2a0c4c1e90595056e074842b090e0bd439e874313121c543b584490212041c3ea84bb009a056c0c4851d0eaa1c8a3acc7010eb20e6a59ac68b03ee16dc599c55d0b392cc62dd837914d92cbe0df867a960f003c5834b2d8c2a1b1257cc00f15f12c3649b8b1716192cae026818502192ca60248222815b10bc07080ac964f23dc4ae4b0392462c5c5814b25910e184c588c00f16212c8e00b87a6964310bc2244b1f8032005c00787ba963b035c06687c0961322fc584425f80ce01b4213864f04be191a58dc66f0da92c2658b8b0896330af406682cc95eb16ec57a4b178d821b1435386a90c3e003a58ac15902aa033409b4b138b861a42588c01700321e22587c99f1499260e0e58982961b1b0436286a70d52187c57c4b0b8032005c3e14b098d821b1435386a90c3e2c1e00c801711712c1600c80170f652c0e36086c50d4e1aa430f87eb80321faa4fdc1f513f52be600c80170f8127ee0f98a98933b042439d8a3292171d0c3b5846a920f0bc4179881491f723ec41c49038b7e159c47fc58f0b1a0fd41c648fb861a21fa47bc5c30d1d23ce36286910c8a0d9a477c68705b123ae43488630df523a6338845a91a31094328489d8ad219ea441c2c7058a0f6a432c2bf067a210e3588304903f1ac44fd4131898e1ad409882c506151fd6338845c8fe319e422f41318d6a0f6c09882c7061504c609883da8fd7005c3e847d7802226723eac68d15f1006e3fe801a8f9320343e447c38faa1f0a3e0c8090f811ef63f087bc8f771fa43dd47d18fea23ba3dcc7f90f711ede40287b68f671f5c3d947a790021e9a3c9c8110f251e3e3ed878e8f131f743c447878fda1e1a1f0c7f107c10dc602283708747102c1d1439f88160e7a1d0c40b07411e0e3f887828737100c1cd439988060e621cdc36907350e661b4839887c31fac1f0401980320f82007c00f07c1005e00b83e0803723dc00d47c9920e006a3e1c81f00351f06481801a8f7b227400d47bb91a2006a3dcc8f300351ede47f801a8f67210c00d47a791f6006a3c9c90b00351e3e432801a8f13220c00d478791d2006a3c1c8eb00350f6e1ed801a86e30dc400d437386e6006a1e8c3d100350dbe1b7801a86eb0dd400d43cd8f1e0f3203bc78f00ed1c263de87088eb31ef43ac47658f861d92003c7c3000d1be63e186f88dfb1f0437e47558f821e22397c7550e5d1c163e487048e931f243a4476b8f261e0a3b0c7930ec106de3d981b68ebf1ecc3d347258f661d7a25fc7d1097d02b63e880ac8cdb1ee433647078f7619b2382c7b70cd912fe3c384be879b1dac1e641b78e4a06da056c707015901de38280768dfb1bf403b47018e0201da55fcabb157d267600b899c953300e454c47b58d021ed2536c68114d92b2614e8ac88ac70db42b14a81891e2a0254ec681153929f61788a7c943b0dbc50e4af9890e2be2220c6590881261e1ba898696030afc17441af894606ba50ac2bb142928ce1578a328c4b101c31244138802104a28dc4050a351476202851c873700f41cd4399807a0e6220ac4010829147e202851e81d700e40754a3d881e28f257fc2bb14250e361b7838c80bf00fc02f405b807e016a213c409084d03ee02080fa81f3010407c40fd808203f2105c043041508260218208841b010c1064531881a14c221ec37308790e3e1b7838e87230dbc1c8499786ea265a2b9c3750ae514ce20685328a5f103429743a386e20e8a1cfc371073d18de207863687430dc41d04061807e0182559c27d1565017601f805c938b01044e24afd8aba166257dc39d0b512be6215870381d211a2373c70300ed001e373800695ef094c1304af586f20eaa579c1f704452bc612382628e8f1f443a34a038142280a577c525083e12742a849b78fa226da148c2a10522022a576c24506092bae35983048e6710ec05e432f879a0cbc3994ae98ce61b62573c4c509821b62572c3f907f6099a172c04100860b92571c6750ce217da570c6290dad2b7e1f783f90c992b7630885928387070c33d47978f921e5c2bf4adb8882111256cc6210c911ebe03e807b069918ce31986d68e071ebc38143098c5a) (ReplayFast.packedGroup 6 0x15d44ca885f0afe230c21584810d2216cc27f8689072e15742c184650f2f1dfc3c089ff0e4a1d7c2bd83ab042616722c1c693096a1a442bf88c311760e5c34484ad118210ac24085b3161213fc2878ad50d4a1b5431086390b2e1af43d184d3131225ea2bfc57f14ce206a2bfc79713be15fc2fc858310fe0774303ca850d7d160e07f869110be0bd444c84bb145a1afc5eb802f01ba170c3eb457f8f2e1a4c25188bb13be230407f86910c0e15fc46385d510be0bd444c88b90b0619c435f457f8afe1a42303c7970d26128c45d89df11821a4430388c70aff176c58488c5117e217c17a889916da12ec0e5857f09a62d7a303c5d50c0e160442f86a9086e0bd433d82b711311e5e34887970bb6217a5ebc8bf0d8a1afc2778501182d0a8e151836696db02fc51648f3907a2f5c43f48b9897630340ed8b6c8f2f1a4458488c50d26277c25188c111761e5c41e8a810b9a231a3cbc8b90d2216cc27f8a6d0396309c47986c502ee17e42c38a63118e1c3c1bc8796984f072c3488b09118a22fc26984ef0a022c1c35386bf0bf2161c2bf88c6917302fc16682d3057a0aec45c81e710fd3096215844908ca308e4c4877e98431bcc3a14c19940a1112584cc19161221fa60ccc19117e13dc2748b070c1621fa60fc17f089230763b98106983710ac21f84ff117612144bd4c19917e1afc36286a90d4e13dc5834c178d4e2c1a27fc8cb09fe23043408b3993aa231a27fcb3909fe302e06780db11712cfe43f8b3f1612182c6054b3f8d7e1b143538c0a88d311a459f8106981722fc2768c0a982b1a9433d4c138302041a5f1c39717c5287630686bf143a19bc2c54bb78ed61ea227fc4ff11821a0460688c68e471c8c4e44a478baa1a424e9c4f70d891f962dd80510c67089c4dc810a89ff13fc30cc679059913fe60688c709fe217c33e88cd0c32117c45f8a4709fa2c1c3f28633057a0aec1ee870383c20b4a319c4ff10be0b3c0ee887e89ff13fc516889889ff232c30c845d095a206c25588bb00a23034463867d119a22fc523845f09fa2c1c35389d3118a13fc41e81810936230c240865b01d20bd45db810b11921c344cf877d14ee1c0c18a8632982312ac349461991961a4c60688c70cfa233422a8619141f1aa4360461988aa3034463867d119a22fc30c8b070d4e1b0230ccc0d118e19f44668a0f0ce60b32303c8bf0c0e18645834bb78cb6196432981f7072e2eda4c9c9930449303660682d2981f159c2d64c0d83d221fa605c4fd160d1c0e32c865311862b543814bdb861e2f6a604cb371101301e13f82810dad3016330842b085e16740038757073115fe34083790b7629a4502857e97ff09e45ff4c0398021f24576c2c515d93006163812b060d2ed653b8bb50fa92ffe0e08250852b0a9c14a4bfd8d1e170c2ec83a097f705c407c4bf983ba2922566c02f01b91be615b82e682bf04f409f815f00ca1be437f450d97f2031c2d985c30bb617642e6896f10f224744b4849300a20de42ae850d11621a2c0fb82f5159a04240748b459526255a566c55d0d021c343878713134627fc37887250b3215dc1128b450c4217e4566450d86f2031c3408a930a1a255c2bd8a0513e92fe64b084dd018e16cc4ca85c30bb2173443c896f123a25a42ae8a6906f21a04540877705ea26444588bf78a1a15ea5faca8112d12ee65dc8bf382ca03e25f8c41f07892fbe0fb8a4d0b3e2fb63af874097d7116c018838e97d3106c2ac48e989ce148c2a947f58fea0fcc4744be7809203140864be585620acc0034be38d1616e45f186690cce29345da846497c71a2c0fb82f10b3a1eac3d487450ed62934335846495a70a8420e8ad297c30e145ee858e97bf14944dd4ae18d660cf45704bdd8cea11725edc31310fe20f453681e703ae22e45b68bd9857a0b325ebc2b709760b340eb8b6c97ab16e41cb868907560eb41bb84110b16191c2ad86210b2d2f4e15b82cd0976075c5ca4bd1853e0d9a5e7c5ad0b520a041044bcd893e1a3a5e5c44b17931dcc0844bc783d22b725e2c3790b762f0e2bb866708892f062b589b0977f0adc44684bb059a075c5c64bbd883e12bc2ac4bbb85ee031c0bf8a62977311fc07c817106c12ede48582dc976b1dac3a14bb3859a0b4c15e82bb03d207b43c44bb192ba2a4c4a94583856e16fc25d8a2d03da160c06e87d70cf52ebe4458a9311192eb641c8b190f112e6e42980d717352eae41d80d70f7927d624389f4975303341684ba7856e0b3a5d2c7250eed2e8e17a82f711352e8615e82bb0f812b2e2438aca973f047c0bc813c966f0adc25d82cd005e075c59b45138246144a5cec7cb0eea111a5cdc853019a1eda5ccc567136118ae315864c972f0d841b3829d14352e5606b80cd0fa11c1615a85610e090c961578324864f0abc07283269727199c2ce4b918c521ab436a4b6b8ece15843744a6d85960b4c15e82bb16d51ce64ff898906fe073c536428d8e720a323d6c3cd0f592e3e2168444971b213c06680d700352e2e15b8a2d059607b40f481db0f12033441c4b6f857a1ef247cc56116dd1ffe49688f90ffe27725c4c4370cf52e1e36286130c061aa45ae4b858efa11aa19ac367066a0d825c1c2d913f60b6a5c0c1830e012dfe2b58590968b104420f891d00a22d125bec049039e089a1ffc06d07fd0c9e19382da96f7))) (q (ReplayFast.packedGroup 6 0x14dc2224ca184920c2a64fc60b0d7d304e074848b182532760eb8792993707dc2dc88bc993324fc00c80170f25325e4a4843112a932562ae85b50af1324e28a8bb4967f1df44d18b3f08d50ede23f83b708f1041606f810493b731b44ed439f808a0e7a648c45908b600c40578374988b31142224c8f818e29ba599c5b5166532363e386b8991710e407a847e991304ac0ab4a618b6a15745304c878aba16d41bc8681183631dc2bd4c8586f227d6340857a82070e5c1bc86810b6a15742ce87a30f5226243b589f502062ae2641c17508fd320642880d718c131fe1b3835f06722ad23eec03f008627bc3ee4c7d8856138c0638a3498f722a417988dc98cb0f546324c79887a19ea63bc76b0f3931d6020804305d92f0e35c87cb0eea1e645e14c7388e61b52638c4eb09a127ae34089ea98df117422d83f3071d31b6020804305d52ea615e8ba898d708041a182e6972717c433d4a5d858229720b5cb9308d502de05b816a98d32c6438189fd0035319e58c87030f7227f615d89fc8e07035c3814c6587be141236ecab30db9318e15c8bf9059a0b2c01781d317592a1e54384ba98c31e9c066885098bf1aac5824c5d90762c6462e82bb0f7a2eac3814c5d90762c6416582cd03a62eaa62dc4d30d810e4e1fa839298b3116c22c80cf06dd0cae195835e8ecf0ce431886d68e33103c20686d485c30abc19482e08d431244243894e824b1b9c38c89dd024a1a8417e416b82d603ea11dc76704761c0262bc5230d5e1b62013c027072531562718aca94f30b0c53c4b0585720c1a424c8491609314e49b86130c062be2627c051092a04325c4c6af171112861f0801700320dcc1b887b90a4a11fc23b84a101f12bc63028af098730e1c54f4c2f866e0d7a5b5c55f16d518d631a83390dad309e2928476973316f45cc4bbd8a02184c3614ab583322ad257dc6270ada2bea584c6270ada16aa55ac18d011528fe56888cb147d29b62de8ab492f7149436a48cb8c5a1b540ba86d69177110446548b5949a07dc33485989133199435c45df8d22177c08a8299172e077416582d306be0aec02e8339041a08ba220c441185d20f60ce83669037120434944418882309a37dc1f503e61bea220ca8b0d2622d444c881b05ea07dc45d85b9117a230c24d849f118a230440d8051116a226417a89d51612110441e87290446072c53648c786f6112a45ec68b01d212341cb88bd08d619ac33382dd17da167245ec68b0f0a1e043a2875f05ba19a42ce48b78b8615fa23ec52508ee11f4338843901f205c436c47e397ca1bfa04ec4af083e0ef41e1802700b6026c04e8bbd0aae130455f457f8c5a0c2455585af0ade09fc10444ff8cd611aa220c57f119a230426d88c70b76206c24983a509fe1f8c45b88bd131227fc534897b178a0324061842d088217f4614c5fb039a260260dc68b01d20e5c55c4c0b844a278c16f4ba5818603240034ad586420c7c17a87450e5e088c11281cf039a0a2454c86ff17ca0b7240dc81b18522b546174b518aee2d441d44b398f4626242224ad590362b5453388c295ab2b546134aa786f22a9a56ac6930966231425688c10afe23342dc83a5116a226434681f7072e136c59c85750aba306c2ce88f38ebe1dda45ac4ff0d221a4c24089950bb227542e1885f1176231c46488f3116a2e9440d89a9094a12cc61c88c1118610ac1cb86890f2e2ae423280df15a92e9634885c31192275446385d91176265442f8693090216cc0288c0b118a2a4c25488c311820e5c1bc8b6d07562e946274c0b93aa231c34885c3119215742ec88bb0b661a4c2bf88cd09fe302c461849b11820de45b684db14d22fde3bb899117ed302e29a80ff08c6302c25b48f38d2615fc46688f3118212a462948f38afe233434988f3103612cc629c6e5118923ce4ea88c70d22176445d83790b8623242ae85b30d2613fc479877b0f3e313c2bd80bf03962e9a479c99510be1a442ec88bb0dea2eec4794c0b90fe28b425d81d71815314636d86af0a5d2ba60b2816915d1313e240857f119a13fc4fa84471186136c24f88c4989b077c0358c4b84d609842f782529893172c2d74c47817e2e9a622cba5075d310e1bb84d308b130e64ea88c7135230e256ac50f15aa0cdc574cae905d1290e3168a430b6131065db846c987f11ec23b8173015e03e261ec3f3072530ee1d184a30741305e60b858a952f0ab454b4c3986f2230261bc42b08c930d61d485971867268c3ad4c3188621162606c0d105992f5e06f847c967f199c2cb457f8afe21fa584c691132a1734619457f8c2a2cfc460857f116a303440d8c311612231435f8bd70ce620f416589950d2207a4619c85f0bb2231c54088ba98630bdc617c99510bd30b62ae89a30b2d30ae2e6858b07da194432382770c6d30366068c298e5a22ea606cc0d184f2c4c4644c0d981a26a44604c0d981a2ce260bc033071930361bc85b50aba15d458488c5091e0e9427f86910d262654252885f11861a241cb842b0f2e11942878ad50d4a1b5431086390b2e1af44d184d30ee2306a3cbc5b50aba1e5a5afc3970b2d22e63b98a708c6703a417a8633044e05dc393872906c2267c4ff83150af219a453b4583874a22e22bfc57f1612160c34885d9167e22e625b86928b072ce434885830b8623222c1c693095a230425a88bb06f2) (q (ReplayFast.packedGroup 6 0x341e007801700321ee2682c017001e006400d4d0387160e241f08d01802e00641b74cff802e006400787b699fb0e2430e859299f71b0466984ed15f133e6316897a94470afc5114cf7877a194432380451479081610289da99eb037c0854461870e1182678c6b119e133ce00c878699e30afc33d4b758c062dd2677c43315f133b650086d90dae14b4675c631011533a64ad89eb12b9339e35f86c10c72180c59284c10da9263e4c7891c99cb25c43448958931b14ac4c64ce392ba337e34588a899b706e41044cd9850a0d6a58bc4a3095e2c5a65ec62d0b552c364b7868b11612b0e5618b0c98ff21343448852987f2464246895297872f0c43385b510e92f0e2dd85b712312e5e43a868910dd2c5e4ae8689129d2b0e3458ac2961b22b43468952959b222c344889095871a24453447b886230fc23d48878862221a03fc07f19bd0b7e03f82de852701fc1494abd80fe336a55dc07f19b12ad603f8c7e94eb01fc65e44a180fe12822efc07f0bbd28fe03f8a3e948301fc55a4a2b80fe2e5a50ec07f14390a5603f8294866b01fc19a400f80fe003a00bc07f002d287e03f8b16943701fc50f401980fe006250bc07f1585280e03f8a02940301fc55e49b380fe28aa4c3c07f14350a4603f8290927f01fc500493b80fe290249bc07f130d24ce03f89b2925f01fc50b432d80fe0cb2045c07f0115063e03f818e925713bc3058c98826f053c0ac84c7026d249e458868d12ad248e03f8ad7002e003c1f08b66904b2094449490f88b200c422d48ef89da13f457c48d78922124c48a48bf95f617141ce89bb158a130457c48a38ada1acc5e14887893225e2435c6a70d522be2412cb0d09ee13a457c86a7193d1e0e2e68bcc8e3329d42bd47098926246a10ac215021503ae38480ea8c970afc17545898bb625b2044c1e1011115e61cb8464881f00ec16e440981a228b2044c0d305a5021e0e0820880ff103c204808700fe235c326829f110d01fe49b80870812103c03f85db0af101fe1a78937010e1024207807f1276191c2e180890b12228a044c937081e102404386470b8624cc2ec890f10d6022403f893b19c61b8c49f407f80fe228c4358937010e102420786470b861764499890f0dca02264958a5f152620945ca892680ff24dc0438409081e01fc2e1864680ff1024043840f0c9a01fc370893e80ff01fc044834f05561e0c38c4589810e022403f8409081e193415587830d7d15e6325829b110d10360f48aa08777117c22d858900660eec1c7440b83ee0b5a1ecc1dd05a50f5e15788ee879f12ec5668a2c810f24dc043892f0c22221a043c88715760f5c30a8c2b010e2c4c49940878bf2021c672855d0b6e021c1eb83d908120f3c207829f0c9e1a4c2ec890f0dbe24ac41e8a5f152612a44248825124e248c0638a9c810f19f420580871265102e49f87190cde102c20785c30b51021e49f83cf0e3222fc3588673081a103c36d8315041e022404385950b6e15743c188a3068e07dc34582af05962f4434981cb059a15e408b8795104a267c17a82d88f0719cc25d81e703ae0b343eb878299cb1b8446b4abb90d6221c14d89370bb62aea671c6a50e3133860bf89a099bf1404277801899bb13ec3604a13895e127c1cf42df8522185c133422193c6088216bc2df0cc60b5a334c051092608944dc8108858b0b1450941ff8cd2197c16c41c983fe07223b4c1d90c3a1da266cc60919b1336e30f860b0031336630e801899af129425a839e99ab1a94669c6bf07f21b02477c32911dd334600480130f0d2ade1ea8ab6999f0ae4166473981921ce2590c0c31641210e1988842999b13ec3cd86c0999701b413343ed87da1182664c64f07e21922663c3a108fd331613d8260998704b40aa4cc189b6111a5b7c2bb16dd06160c28cbf809a042a3d8c0770f6132f61b383610552286a65dc6010b1932e635a812d060d2bae2f78aea996f1afc5de84ef0c062d0265ac6030d7d32ce15d82cc8e171b9c38580ea9963183c3008b7a995f1cec16d4703963227f438187c8995b1a4428688571957225425d8b191937075c0f387c899230c5418b86d903a31ac445d41c9858a15bc0e881c898df042c39d82de95ab07dc345805115aa324261fc431137630fc0b98c6f001603e2648c1f70d1601443a2872f149a0b7c52582250562073c14482871531260e340877b0f3e112c4c1857a9857185c3028b7a9787092430286270bed0dae1b58bc28fc7031c3f14c1f8c1e30aa5f1c2f117c5040e3448102815b030c05648bf8d621ab435788be980b010c02285ae9787199c6024b8385ea2e0a3f1c67f183d1bee33f8bc2806f00dc3f14103891a040a01dc03b0df522d634588b497df1a2c5f74bc58d022f1259fc689167d321e2468c86989b19d46484c1b801a3132475c7d911d528066368a0097fb121460d4ae9868a2ba204ec5d901391a8e0228bfc8a271a8c28940ad856602b23ebc00b0fad2e5617a8c9a93d716d44f542e18d0e0b821c1c60f07052d661878b58964b18545924afb8b8a2bea5b4c0d917292c460688b68960f221c58848bf917e2c1a57cc93715f130ee0228c3a874701141d143a1808a0e8264cc93f001e3262654c1c104151f8e02680490fc5329e53b8ca58e8a1c1a60fc4e3183d23ce2ae868108560e5c24283790b3a23cc2254ca38752) (ReplayFast.packedGroup 6 0x16ec6a44a7984fa18da391c0af0e4629e26aeca7901b9355601286e31055354e30f8b1e9a7f1aac3604d17808e08ca024c04902191c4e3af871299d31b046698cd795ae141239ac735051500960128cb793e232dc0698d690f2532de4f882d3059a0aec63ac79303ce225a1cdc0bf03962a82044c089157108861108a4c81131d5c1cd402598ea00944fe808913e2006a336c55d0cd930c60b4853097d72fac6184c758dc600944fe89f101121eea50ac9fd1a8e0b4c16682bd1a89095e4468a1505a627346a94025804a095a620c9ff0af530ce4278be3971a2c64529cd5305a5095e529895e8263053c0a9806d04ae04c4281458b860a2f8c18543e587ca162a529ca53004b009434945ff95fe17fc1654be382da04d25dbc0d316c52e164fb889094d70e7c1614a1d858e04ac6508016943332dc360434b84f60d2a503c1f715f9271e0fb83d69207075c50c47ad83d2224a11bc1cf046d17fe0f387b68b171eb42ff4025804a12b42c5895e89fb13b427e459d83ee29822c5c9c7004b1204012858b115221c446e89430b3a129425a894f122a0bc419186e112c22c4c4ae8be303ee0e5c2dc86c917de167c15787a3118a27fc35586bf0cae17e467446578b9a28722cec95f0b17240c24080250dc6226c43088d9107e238c25284b519ae236c469858b0cae1a0446f82c311c207dc1cb85b91aa22edc2ce458b8856137436f88e5162623840fb83970b7235443bf87810f2e26243af88df145211142ce85cd06ee156c2c549c7895a294a1c7c02d071d240e48180d105a62c6416682bb003624fe0f3888c92071b8c0688b19059a0b4c15d87bb03ce22022dfcccf17b50b0e2df82c291ff21dc47182f1115d192e16382288697059c1a5437f8b72246a1a4c1cb0af50bb615c89c68587159c5e785ad001a06e4481429583ce0b4211bc37f0af508d64478379110908b66ae894883db07b40ed87c0845310e469f420181be2e12093c75d075500960128693024e25d20f2c68114d5077e36086bf15d6345a077c5dd01dd075605a867a832b01040218081010631d432583488317003c1c641279ace0094349411394c212241cb8c4081df108c1e140ed899a10f202fc3850b9e0ef202bc2bf1aa9014e2ae8966804b017c0128d6b12c625c46b689591ade014c06580d30222015a029c4ad129a10ac25a891f09022e9c0e581e312d61a042da8c1900a6137442c4057940e1e4a029c4b5123e0e5c256894d0902014c06f811315721dfc3c089ff0ebe176c02b896b0aba16d41bc8a610af607c411a405781de03b440881d50f26079414a823680a7281c25a891f072e12b44a688110902015c0c5804700a61e4c16182eb03e20804114822d0116049c05e867511fe25ac2da837914c230cc1d5418b80ae281c4088119127e06540c582c304020bb43c98a03045e077c44b4d6f9ad625d26b6c4a512e919b63af866c9ad7359c4ca80249acf294c4af4d6583a6078400d4d0f8196034c00d419580ae0652529c6e311c506560c5808a80af015c0ca8118846b072c11a42ed98ea343c176402580be294c4b188e712e2359401284098dca25da012c4ad129a102442c84dd095a25343cd84b510220adc6b3868112d635ac15b8025174d359e256894d0f3612944ac842b096a204415b84811ace35ae06580d316ce35a657f88969acf1e6c43d891f0b72204415b8ba7039630644b5802583da076c0128b669acb25d4529c05f0902294c43088dd11c2238c25284b5095a236c46988d90a2a10ac1cb84650f2e358e4ea88de8f2f1a043cb4d5f8dc22582529c6e31abd009607689c914a609fc0124c198aba0de460c857a9abf12ec51680cb01a604446af801a9ac31b8c4af4d5f8372294a6aec68112cd356e4fb86150d4e1aa436285011a091e5e1bc87969aaf1aac35f4ca9857e0c141738279195135566ab8d549ab3214c1cb88449aaf0bbc0e08304826f04dc0b6814e9aab0bbc18282790415354e0f3801a804b0adc1748d53069200941674d53856e31b43558a2d0196034c5b34d518a2a30da3acc4030eb1353e00487b89a9b00e401e8ab90fed352e0e686e89a930de44ff898915b629a202fcb1312be238c3718974804b01ec0b38119004a017a6a3c0cb01a61f0249fc195127d35160e981e10f8134e64fe82cd1a720b2a102c0150409350e06780db16cd350646d82f710dd34fe09580bc9a57003c00c8d2a9a7b1ab435780189a7718242c84d39805e1f0269bc6b1180107ae1c581eb0b2134866908a6719c934d64b18685129d34ce4bb868512ad34c644986171a5f181457c4d2d8d5e14ac36a40218042057a30ec61d0c122be2695c0170f8534a6007801700321e9a250c00f0941198635286d68ca7198432f86530aee281422640a58c8e029432441fd89e22be20eac1fd03a9227644e8d029a4f19843298379091e1112552caa50d061a1c4564aa395461a1c34288a69a4b1d1c51c4d238d82334c35f8859125724ac44b4ce599ca1a0c34289529a4320d4341882e9a1312746844d1f98ae2be268ec6a50da9346e00880090f6d346627785011681345e277850115f134563078af89a272554344896c8767116c1d9845e89fb13f46824d11867a0afc1774d0f8402022a0abc15302ae059404a81ac9a1b13f42768c9887db0fb42ac4d0b893a155a684c39d08f9)))) (q (q (ReplayFast.packedGroup 6 0x2e9a30dc5f913d50846215868103ca1dc4100c3970efa2abc54b4025932a00920d7ca0513d5062e0bd81ae813b12140f24025813a08445c08025087e1a540c5885a813b1a4c108802517021f5c41b8d5b01fe027443388730402127c30d886e8faf13ec5c38cdc8c370de4249868102fe031c5b0877b0dea041c06f80e910ba0adc58982eb10ea07c44794211804a2a6c4ea82108317186c0f48d9f13da24dc2c886a70d52062a108cd5b004a2e0410886b7131e221435386a91b3e005c0078cf284470adc5898a2d09762a4c5a4802f037207bc06e87d713ed08460128b81040203fc21f8da1088208441868a731b31084621f80ff1b42110411182111b3a1a9c3548b2313a634a2108c211109229ce27d8d9b19b921264248838844703fc11188ab056e2c4c5498d9d145a12ec3eb8b49005e06e43d3422380a203fc34085bb06f229cc6b682b7145a12ec5898a931692072c0f881b904462e6c394855d188129ce1bc8493018e2eec6d1870f0c2a26245394da38926031c5dd870f13120794549888a9b431aac15c8d3f13ee1b0435f8cd309d2180c00b800f003207bc06e82d09b3323ec424cd9f10921b046cc86be90931a9c35488489b3f13dc30f86c49b371b1435386a916490846191817f018e2eec386870f0e22267c4c489ff0ea20f5c5aa821106b5356e6ad8d9a9b3b1afc3608cd30c0613a46944d9b804a2e0440b861513ee1b1427b8b0a9b33182c6a7c4e91091352e535849f13c934fe27d8d3e983f2e544b74b81804a1b845a2842b08c6356c4198939120a202c43c8201087e027448e849300a20e7c65688b106462e54074896f0b8629ac4b486810b760de45e580c30192087c637810b03e21bd42d6855b0cee260a10fc17b030600ec6058287043e352c5c0421f80761bfc10f822287ab0f5460f409d895e1a8c04e439b8e7a1d0c4ff87150af60e6c0844cd1910a07a46aa8ba919a12f06426888b03d235545e08ba91a9d365e0f4838c9b2b079c5504d1b8572214c68d88909b271c3c0844d918856214c42288511ab2364402883790756037c54b875a9b2310ac42988451ab21e5c2354b8182f62e02113c857019a089a6c7cd791541287615c8851111e0b146408aa103ce28743d34c61897628b40f381d718c135be0958d6702a528760088a1c9a370b1468d8b9b1542079c3db8a1d8256359c6448153125f01b4033892f0d6a28726b3c4eb09f2287650e86b3002d2eae41d8ba917562a826a0c83716672c6469282cb05a60aec6b74a2f8572062247fc4f902b1080647f8201142b0bdc43b82f31ace22ba3bcc6e112e508064ca8025069e23fc17b82f31aea1a4c257848115260adc3bc8d4110ce10ac58989d510ea21cc1cb810303ca07c43b8820105d523fe5998a2f11fe28544184d8d98a62be4623c4f70d7928be5998a2f10612cce0128c471666356e52f8024966726545994c4794be2a6c4ca8b1313aa2a4c4108815105e20b44148d5b056e037c62348ff869e23fa599c90710312a5e4d1855d16662a5c4db4d8b8b1613341854d899126361e0f381d70f81074e0e987c88af310ac24285789afb00bc05780dc9abf0bb45248ccf016a00bc1b94c4793920bac13f81f1041623cc0dc8c469ab72a6c549869313aa20844148481105a0e5c3cb8ab891e716d44794d459a8a21da517ca2f0975349669281dd03a607843c44d2590b6079c0eb878e945f224c0eb8d4714590096371895f0dc6009418ec99510e106be0c186fe804b1b8c4af86e30d8e0d3c21f81af039612ec454831d004a20ac17b888d0dc225846ad861513ee213c5a18d7d1aae1b1435484410a0a0abc18683fb06b609a43a682391a49076e0ed8a2e835f1b1c1a7843f0dc606bc6af41578256055c64480bd00da19c421d8a1c8453037c0748229129d231625185d90789085639e870f042a0b5a18ec6e3063a231415c832311520c546c2c4bb139228b4173802f015e06e400d4a5b855e22ea113c22710ad0e3630885cd0b26296c135802d0719360e58e88549ae7224c5c188548e1700e43854bdb862616fc6b98bda9b03223c1628c609a931a046a44d7f950619dc4d84d55858a10344d880d7019a0dd2024c0c9009131ee4498bf910ed2e0e1628b1c964f1c74387422781ae1f220d7c0251aaa1b8c6b08227164e06bc63d82f7056e21c40cd888c835f26540d74b27862a0c8c18e88a90882088615b86ab18be065418241af970622a4446887102fe04e46be865713ee256c35588c5061a0abc0d78221164d35f614289f70c2a1aac35486a70d8a14146bdcae507f62b7c13e89aa970704e415b888d05962bfc516802f01ba02bc4e482eb04fe2c4c10542278dc630ca0d7c48106b626843a8894f0e221cac25181af00a2245210fc7270e52267c39c8b82835f042c113821f01be03a40f881f7129e25740d789150b76195c4ad4c33986622326bbc2b713fa2e341664c3395fe30ca6bac99510b9317662e885b10ba20dc57f8d77145931766ba8c5c832b28b405884bb032a00bc0dd8b669ae735e44fe8bf91ae60b2a6bcc83710b60b146bbc0cd1adf035c3c74d6d9ada1aa43538b251add35d66b889fd097635ac6b9c02f175935c64fe82d3059a07840ee82bd0f1135be41d8d190d8935b64fb887c97072f945c14d6b856e066a6b4c8771acf0adc0cd88929a93) (q (ReplayFast.packedGroup 6 0x1b6436b8391056e2724348824b02e60b9c2d38b4701f6301c5d3801503810e4636c850f0dae228445487e10fbe339c62b8529090e265454d862d0c6218a442e889f115a022c5a080510b720e5c2bc808d07c61e0420a872507590936457895f056e289c62b8d350db21b5c21584870a5218c43148af900d20ba20a8c015038a31e2034c809011603fc06f80b7168e1f8c42a818f09f201a40a8424b93921b6423a8692838308ac10541458db21b5c62b8529101218c4314818f01162be40a1c4f900d22c5205dc29516cd01b633f80250dca01b43588a7b12c625d454d891f0926050c01286e500da29ec358897512c62a6c35a86b31932083c33782b9062a10fc09c84f91a9e0b5405d8897052a0e441ff40bb8f0629ac1ea406d8dca19fc18a8025087e01b44b189751536247c4ca849310f602ec0a1c859018e138c5dd870f13122b2c223895906f2328205dc811057232e46008307060a02ec3c98295112d02ee094824b049a071c00c808b031e19ec27c89a717d211bc076406d86ae0d4c372831500da02ea0a0cce5108904d626589e081770ae418383050db21b5c265816f04fa17cc09a801504a202c405d8a8305a219ec316899680db0ae418a8025069e03fc09c8cb918020c1c094814115da06546a886d9052a1ee4297806d0f79050666782b9060e04a41828c01197210fc07f80bf01ae05140a1814103821b6436b8d3f04fa17cc5598a271a0a004c0e389fd011619ec20e8a8d08de01844cd868e838303fc4af87c11012289c69a81c10496022c4d380b70856121c2878d11191222ba2d1c0df0d6203fc61489751a9e0b5407e87e5118a247a14ac0d7052901b615c8315060a0924576843f060e118c076868d01d2121c2158025185201b433d8c910dae143c3ea84690f0a02fc37a8a8305a2042c2b981e700a2168c1ba86970fd91fde47887f713b929865ca8786832b0ae4182830705aa29840ca8a27016e27226a8caed0572289c42787fd171a300414a8b6680db0ae4036895e9a9f0ae435888b310b20b9c58c84bb059a00bc0dc87929a7f1ac465c8c010dae0c1421e8ab3038e19ea658c2f3196222ba69aca2712a9339e51388a699431e0c4b54195832a22ca530ca61115129ee3588a7a98d331a44384863920226544314c6392aa26544374c2998c630a25d5c2c51755287650e895a991303a43468468985320dc43d8d37182f34946c74a7394e615ea45fc6ab0d7e1b046698d3f117d2f863548016946328c4539857b185215da5c7c6b3194124be15c8011019a32244978d6e969b005c06e458d969a305c2c6485f8fb620dc42f8d5510b52dde35484e916ed28c626b8b8e8c33186436248bf8c06353a443c2d905b607ec0fc8a988baf185444945c1890212745c080e912a907b645f896c80bf1704253841f0b9e017c51881ed0c0207f22e0c4a70cea15a40fe897883db221c4bc83a3086a07b42e0458f870a175c0f1858f17c219bc6734d33857227346c382ca9a531b944af4cf3856e2c644ed4ce78ad6350a5bcc60316491c8e00a8722967727dc4444091812204fa508cb4916761b8e15b8b49010a09fc5a389c88dc3174c34840ef883e03bc5084025804a358401288250dc1196622b86c089fb1964232402589fa277c5bc86e3128600943418b1312b92de654984fd8dc22de467386e3111a2cb44fb86a709f9339e3df8b7899cb213441d8b9510a52de63638b790dc634d4012894296f31b1c61580251112367c4fb86a716f1316635386a90d8a184c3f549c5938a13423bcc0db019e1f02370c6e10ef101b644988551ae601b220ac6fd0ede1052036ccb915f22a8427c806d1912361a370c6e118b21b8467287bf129533963638025152634ca670c0db019e006a65dc915129e22a45ca895c89ff03a44cf877d09fd32c61a782f3140932be3868106994f185c3284c598dc6258227fc4ff14ed243e4878c58994b1b944384c4d8dca257223dc49b08f50ffe20d861707fd310637288a896d30b4c16582bb16d130ae5898a9319c90dbe2b48cba83fb139c0fe403380660dba60ec55d194a293230cc6131615116e30c845a9833326c44a41e181b6033c3e141d383c2074a385cd6f1b0d05762fe857680a716cc2e780530b2d02ae0ae80ab0e152e1e0ee8aa097030bcc65788fe963b21dc4fe8b19163a35141694b6f893a0e825b5c1cb05a51d662438ab902160144026875881db02ec0764b61801e00645b34ad585ea2b5254bc5b5152d2c8e3528ce6917f126445f4a078d16281a2cec4830b392b562dd8ad4955f1a346534195856e0652114c2c704512a5e3408c1883bf1aac0ef43e588020f92539c36d16d5044e344811294c30adc6c242378d0208da503c5b7140d16763428d5085831a342ce4205858208121f6c4f107d9284e1868ce0940b2e8c6ba45798d1215e23acc03d0eb103be02c80ee93db1a2453049d38d4a1b023b4c56b0ed11a8e0208c4c89fb13cc27e460d8c2a30aa1fbc60d19610e3e50986a284f30fdc1c7408784f2021a4c7c2b716dd1136333844c926f010407b808a91ff05fc063810691e70b144048cb9060a300412082490f82063c57c806b11fd0f664498d7307b121261898893117635cc20647d78c2a355a0f2c49302fe031c60e81e4869317b42b9420188560de42ae86810422080405f87950692) (ReplayFast.packedGroup 6 0x1a444e4847105ce19ec2d281c5083a16041a4441d806e0094010897708271e6c35f40ab861a348a047c0c70dea0434063817f0dea1c8447f813d027e023c05543ff804a00dc4598317119e00844bb879b062a10fc1ff83e18572317c674812d19a60f8435f43ff804a00dc4598317119e00844bb879b062a0f9e15c86c119a61afc27483e195d6326201bc025004200dc17b83210f3632c418a82b7057d0c864b9831f932a21e218cc82512bd01fe15c83051a6e0c1c65c807f087a04a433d852f038e1b720efc5730cf500de1a8803680ff0ae40ef403780fe00dc1ff42bf8dae1b045738cd30d7e17ac0b14173830e031c47f8b27057d058e1f0841c80732eec44f4037804a1e6c231831501fe05cc01c831508c60c64012816307ce2d0c012879b090e10ac18a8a0b0db2143c51d84690f0a031c37a874510762154423884110a6042c18f8321132a20dc0fb803705b90f9e3cd831513a61b5c35f84ef0c522c920b1c31508c60c64012879b090e10ac36c8ccd0a1e058c0bf80c708d10c665058ac282c720ec18b88bf117500e6012879b08c60c5401c816301d222844578d750cc2282c36c8629115a2b0c287846f1152316c50c883b06321a044ea88aa8633031c0c3848708560c543aa8c250ef61dd41cb86f50e421e4459582bf027e14fc08e83e70826317c3b788bb06321bf2237c4871536315c44f8b4100a203ec2bc44678c4218b457e896e87ff01fc1ff802112e6008465643ff804222c40108317119a0ae41d380e9090e118c18a843f0db2143c3ea87850dea23fc42b8d3f03bf0a54601407f80fe0c5c18a802501fe077c3cd83ff114e05ce4e486d902e62d1c51643ff83be01fc18a831707fd107600b8b6087ff00943cd83ff04961b642958c530d7d0ffe012879b0cc21b64314852b19aa2d020efc07f062e00844ab88b112e60c5415b82e7132a169a03fc31500420ffc03f81de857f137409e407f80420e9c18a851f1176092c15f8021074e0c5421f807f08cd077e18a802107fe0e9c21f851f03be110425f86d90dae14ac31482b9083a02fc063846f19a6180a237c2b90dae18a431886d90d26215c2378d370cf60c1416881c71936094220ec6d70c5218b431086d90a560ae420e8995030e168466a86038d82006449145a1951a1a4c48e8b0d12de21e42378c4f03ee16e433d870d0ab61e8203fc6d90dae1b04669807e8a3f0e9c4ab88c30572274c66986bf15ae180c68341df862a00841ff83a703be22ea25fc8b10db21b5c4e98cd30a5618a468c850483bf008418a843f057212fc4b98b5703be335a25fccd312e501fe2958629124601fc2824467804225ca20ec9610db21b5c669852b0c5234121ffc3a7144e255c66986bf13a6180c2748d06874f1a9435888cc854310741508ca6809b1ab4357895510aa013457c43558b862aaa1a9c5a10b320e9c1cc41c1924a1fda036c901100e24d457c83e313b90086012806d03821a6401088cf062e22cc4ba802506a61b944b14353804a093654d8c2b1626275448f89710d222a4c4b584930b660932172c5290d9a0a44326404d8a4a1b6c0af862d008203c2010c1c10ce601b418a843f01fe22ec18b86e506a60d54010804d11521a4434989950bb21f94173404d8d5a1abc34c86730cfe0134107838305ca272434886931526037c52b82e70b66120425781f10fbe031c3f1866913590e0e107867f01fe2d043f08a9b071e227c45b849300a222b403488a7158603ec2bc850f02be20ec06384e317760d5e3b98aca82bf106c27c83fe81f70e5c3c087970e4a1d7c455860f01eb17345ea4069893e11f2026cd750d262a4c24084af132a1db2010c35506ae0d4c372806d11760c5c18d8319061e070435686af0cfe0c54403893515f222bc4af83e300d221dc0108955090e013442a80c709c62b2c3bd86f50e4201245b8815e809b2554243842b10ee1abc3568af90836202449a8807120222ec34c86730cde19fc07f84f907fe143c29486cd01ea0bbc06f80fb08ce02a43c2877f0dea0124085804d00a21c0448d86e90706259c3828ab11a2503d64048a591126185c1488cca8043257c35786ad15f2106c1f18317115e202449a880712020c6c18c830f0d3219bc33f8315004a118c29286db0c6218b407880df126e02341ea86e710aa1e3406384e30a3e008424084930aae154448d80a1157e0e0c2d9896701ea1ae42fd89dd085a048c25f871b027903d63e687210e5e2df40af402189c6031c47f870f0e3a262409f8021088d01a635686af0ce6083c52e80f518d60ba44aa80df0856121c3f180688fcb12dc2d3c9c90d221a4c23a86db0502169c10581b909751f7e34984af09021a442d9867305ce272435686af01fe2c4c4ea87df0fca34f400b820b010a03ea3f2c41b09f20ffc2948547168e054a3efc699109a31fc6c8476d8d2216cc4378867162627545cb8875040221ca233c42b1476119c689839514851a5e142864d082b185c44943ff8db61554318818e87ab063c27c89a681e31494338876d198d01a657c89551b0610ac167806901e2351207ac67305d203d469c43918db21b5c2948cea838301b401288bb0d3a0c5c0e0897511661b94348869313aa258c54d8c2b162616cc240849f12d6247c4b8824d840225620e0c06d11760c5c18d8319062a03fc3728353049a))) (q (ReplayFast.packedGroup 6 0x31b421f8a9300ae22ec0a1869d0d2216cc34984af0902083c07f8b1313aa05040bd4143841e03fc589888b028312ec5168cf303ae0406371820a80af0cf402b4097816e01340808463012e1b9442780bb841e0e3c54d88b70281025e08080b7009a02ec6208463041e0094010843f01fe1b9407d87fd08821ac40a188f70b8618b445b88cb096e0ed436a86d70c9e14bc4d98a03012e130466141438d6203a42318021197625742ec840b0e821d0c3af876b0faa143c36a8621140e09144ad40bb820202dc05d804c81f71a3433f81448177121c231820f087e0d3c1c78a9b116e2b0c0a187e1113e22b402883970b7203d405d80fb0d5e1ab45a083830d9e0be430b887c81f7227c3f086d50db218843148631130a063c04581c502da2d0427584d10aaa19d4208863f0c8618ec1d6858d0eb630b445540bb8d620ae405d40f5841e0e3c45b88ad072e118c561850f0a4630dc3c080fb0f2e1c943af8b411156180407a41438a6a19fc010802502be03a401086b10572050c3f6891908161d0c3b587d50a1e02ee36a86d90c6226cc0c780ba82872e5468d4101809a03fc080884d0286060e372884e820302dc02681b502021b944a74101841e00841a78a8d11ae060c45d869d0dca22a447a89290ff624541578051044a338c4ae81f702022934144828706b21cf43a0874318de1d24378871505f6292c02481b31531089647b85c30c5a15fc1278d2d08e619bc35686db0b562964682898504fe082466481b90556185c5474183951a235c10780210d620ae412786e5115223d449487fb0ffa2454671895d00a207dc0808359111a31bc162829516ce2e3411441018b7207dc028867f0042089460587270e521cac070899f134626243a88a4d116a0d6c33582b103060404224844b07d2135c1bd8a990c462602127c8f70b8618b4639857e848b22343fe8d54836b02dc0da804c840329345f68b34836b083c010843f01fe0e3c54d8069116e244c453895300a216e40da869d055e29f452682850e7a1d04445874913fe1bc417d8a4b0472072c1c682630c3625420dac4411116058615c87f9058a0a543dc80cd1ade34dc19f818e816f013405b8995106d057e45d81458d3a058205bc04d01fe051405b846302bd05ee4488885111e2b34100415f897628b458c8cf301ae06e44ca878e816f057c54986e5016d0516026817b02890586243842b08c603a415782db176a2abc39e8743080a0db43a489890ed60bec17e8d4d02c1062e0e58c8682f719fc4ca86e510e235d40748995004a00841c78a9b116e219c43a8bfd0f0a1dfc3a986f50e8a26244ff8a7705ae0ab415982af056207ec2208c290d62265454d88670fb621a43ec8863090e10ac010833f1366063c046842501761b4c0da817b031623ac5d288c6836b0d6c0838285017e193c32682d10b9a17e40e58c9510e505ce4ca8c63028621c20a2c04d02be03fc372814482bf319c437414598d2050e1c78068823b18042b4867b0bee10f400a824e809b01344b940bb86a213ac4d340b79aee21c202bc2b70d6221946008d3f048a02ea026c11d056e10fc07f880910aa2c7410786e512be01342318057016e0d141a18a01031e05cc21286d10a461b4c0a18af9028a0a44567414590aa05142b485ed0ae219346c1809705a204dc00581ee828b19ec21e800b002a033412782d10bee18040f740ed95f2181444940b781fe10fc23180571012315c0a286ad15f2057c449841b0c2e0b92026c6e512be215440489550a4a01341a18173140101360268a2680af2c7410782b70d62219419e83e1060e02dc07682ef00ae33c42b68bfe82e720240c789a707aa13ac57c86ad06a104764b9811d090e10ac01080250cfe1b9449a8901100e22bc0b988bb0d3a0abc5da8a77155e1cf43a4898905fa0bec0b0c4bd02c217a40da851d0f162e945b241738dca257c42a880902e61ac4372895f10aa224c1f0c2b9170623ca0e8c87d10760ae41f04173867e05ca08ec9730dca257c08e86af0d5a074436786d11012215457c841505f3071420d8a030c990746026811d823a0be469a834f101221544aa852512f618a41418347031e05b40e28af9086e31c208ec1d1023a22ea0a8c3f90aa904760a8811c87c30b1414a8b190f790d4636a862902c6071627c8b7282a30cfc1a08973101221544aa89b30dca257c292815112f505ce0c788550572224c6b9870b05a105460c789a709d60f5431484a0823b215415c8c0111262bb414a87c08207255451380379a5225ca010c351038a009401b831507fe008417b8cb110f60adc08a8a8905ce25c448f81f10206291c4b5402182a204e40128021006e25dc3cd8315087e03fc08e896307ce05ca110c71111fd04760a88139006e0c54012843f01fe04740b9c8cf062e22cc4e484bb1afa28b208ec151038a121c0128021006e25dc18a834f18be088408e88b301d205ca0a8c037004a21640a881c508c600844bb879b087e0c5466e86c119a60f8427788cf19320c5c2f688b3056e19ec58c843c82a3009401b802112ee0714231879b10220c5421f80ff0d86140420e84ef119e326418b88b3056e12ec5168cf3163200bc0a883dc883b0ae44bb830515ae140464c8249112d0ffe01b802512e904f60bf80c7027907160128037004225dc3cd831507fe0adc4ac89750d26) (q (ReplayFast.packedGroup 6 0x33e4676833d0c4225b404684251176023c24084930aae154448d8a03013602540298af9086e11e41718b890172087631c824b17e102e632885cf0ae6265c0e382651125014e34e84e30cfe031c0bf802107a60fcc55f83bf0bba173c1ca887712ce014c3d587a30ea61c843e3835b173e04f435c8287024617ec036408f9012012c6768425144e0cf41a18cf90a4a2e444b9804d043a2be421b808f0cd61f8c06f80b908fd023e4b988bb0d3a023423184e30cfe240449a880705aa05fc01080eb06b609a42fc86b90f8a1f343a3808f04da0bea134c22112e503ae34e84e30cfe031c0bf874f01d61c743e3825f827e0fac35c422189c6031c0bf828503fe1944031823b027e037c110871e826710dc67c852515de13441d08c8b026508760258a27067a22ec4048ced011a01344b984e30cfe240440380c702fe0f8c10e866b056a11243bd86f50e42043409f801f0dd508761f189730096289c19e88bb101233b404683430a4a2e44231804d120224d440382d502fe008410e83f907f603ac0ff835a847711fc1db83a081d71a74271867f018e00843a6874f0ea21d1c38e871105f62e7c47f898908922c8421680eb047507fe14281fe843b25cc513833d11761a744048ced19f225b41a185251722138c57789a71236280c04a81ff043717e4307896706f216d437d41ff9356224a0eac0e90d1a2e0447f865b0e1e262462d8aca828b289c2928d1d05062e4467c810302a206cc1a3814502e20e8423f8679086e058a0a8c1030a4a2e4451384630682294425041038c26311a05ccb6f08f1012e29a8319115e01344b9804b12aa10ac24381fe809702e443b8973115e01340bf802101fe040c45d82af00961204249847d12360e541ce841f12da29341008893133e259c3a686110b9e26bc1ad404b915e22ec15785251722118c271867f02fe008407f804b0d5e2be420d81510c5a342434b891b06b629545dd4151818e00844b6821b149a308422441038a4a2e4423180ff017221dc026897309c619fc40488af00421ac469a897b19f226cc310896d084a040c240847d0aae0e54501889302a20ab451782cb059a361c4cb81d482a32fbc10085b312ce1844468410392da031c0bf8021043611243b8877b133e268c3a986f5116a0d6c10e810c817325cc40488af0a6a01340108025069e03fc05c88bb01f6255429281510902124c23e891b073a107c0a28aef0bba28dc0d9810318ae03c436d8abf02ca28f20a8c9550a4a2e4445788bb055e2024010804b0ce21abc57c80e512da086c34587e301be11fc23c85c10741039620d862d0b8e332436d864714060542025c955115e22ec15784e30cfe240449a80c702fe00841a78d3512f633e4318896d04360d1c345844902ce1dc43bd8145133e1bd448d804b021902e640488af009a10fc07f86b101ca120424984871236255469a841f028a342457785dd0a4a0d044d98a0301362afc32883c5098611e412580f901722e22125c585072600341a440e581ca2554112c42b03ff03a43f140e58d62083c271867f120224d44048807018e05fc0108463144e25ec67c89b30c4225b4046868b04361f8c22480e50ee21dec4cf89a30ea61bd4390835b021a04fc39a801f03f6221c0ff835317ca1d5a10dc96d0d16149401084290cd6080c5c083a101be170423c4203804210a4335847f038b037c5c0404d809a0bdc0e289951a81071602682f7036f2c7442a418f8a1e2ed2026c18f10aa01345918690836b1a3427f41b382ce0d1a0c7c04d004a1e6c4e9817b8d7e13bc5bc40bb932a20dc1c780ff00d202ea0b6c5630b32179c0db4145883e1494685414390122be450086ad0721049647b85c30c5a16bc2d58473163503861c788b70bb618b41aa8c05061231244be866f040626cc02bc8cb068d012e027804b110d013602b88571956051402b804d10ae050c4b08491030e22c44828939101600840b688cd055e001c54685d912ae249c07489a1176a29dc1448287042a144428b8743112a1bfc3a489ff0e2a1dac0858a710eb2086c10e80bf01862e946bf81250aca25a41be89f4800f233410789610922061c21f834f01fe001c47b85c30c5a22dc25b8d2d08e6093c36d866f0d5a26142d58a5916f609fc6648209055606e412f860d04d1001e48e805111620abc48289391016008421f896f161a07dc2dc8a4d18de29f444a87410e860394070828505120a1c6cb86f10e2a1bfc4b48a4b00920734003416d809a0514107805710ae050c4b08491030e22c44068025004210fc377816d151a17644ab892700fe0cfc4d9842302f622dc51f8395050a13fc3a6835a82f7255c074842b0922061c010896f074607dc2058c6f0e7a1d043a1899f008e26243af876b0e9a0f043ea835b06ee143c29c821d0daa111431089be82db009402b86ef009a05141078857028625842488187004210fc07f891d02da23dc12784b682db014442b82b9116225bc5868b9503ee255c63780df112a0b1414a82270c961f220afc99306b5051602b831f0099050e3818096816f04ac6b3892e812f21e44588b45071e2a6c45b8c1f1239015e02680b7012e015c0c1805715261a4c25788450d2216cc4268487085619fc58989d510a631fc6ac88511b221e5c235869d01be288c220405780ae1b945df41418d620cf41254057856e) (ReplayFast.packedGroup 6 0x26545498871151a2c4c34889d510ce21d42d988730d021574537837917ed00de01c8037003e023e21f80ff00c3023c3494037803e2c4c01c801f151a235c01b8995069e013409c80ff03520094063817f004210fc3498691056e00542e68c6d01be11d423888ff17221c3c388871d131227fc3a8835b050a02e426e86e5027e1434031879b182a33b436a85730c7e003403080a68173031c48a887112b6293c5aa4037807202e43508037004a007c026817f004210fc07f88f70c5a265425b88b7072a0ed4568828506b61d3407186e501ce1e6c46586d50a5e130436040e7916206d44ab40e3915206d44a740b9817200dc00f804d069e170c47b81250c5a2a344ca8d2d049e22dc35286b10d5a11cc372891d01e22dec36d8b99199209fc4c282aa8173118c01b8039003e01340bf802101fe170c3168a8d132a05cc6968915049e2eec35687111a0a1d4466c8cc8811f2a2c25b405386ae304a01bc039006e007c0268995011e00943cd89f700721a84026887d004a1e6c4fb80531115023e071808f017222a2047c0c70042023c372895710f203a4609873b0815023e3508961044a253a01bc08f003e2a3401c804d004a00dc3cd89d513ee2214446888f1502216a01bc08f0072007c54688d7009a038c073803701d61b94078cbf510f103ae06388f512521fec4b088a912b621c4271837915aa1dec22340e7922a1b9448e40e392ba024e372896e806f007c2e6808f151a0e8401c88d7009a024c01b80b98dca22c201bc01f0b9a00e454688d7009a031c0bf80210d161b9401b887907ee1c5c02885b903ee1c340af899f13460a1456c88b48127031c4b0887109c62eec387888d131229945e3408f932a007a01bc0210a5610dc01b847f0cb6071201bc52b086e080c23f875501be00da01cc01f103600e2036c70f13120196063867f18a900e600f8b13003e00e434984af15261a440268139087e03fc4ca85cd00ca10ac00a80df0fc6088c2864015856e272417583430416005400681b901ba2e9a032c01f0b9a01340638c63122625445dd83790e1e222c4c4844709a6138c596850c80a700943cd80c70042075201cc039003e01341a780e1004a1e6c0a28ac302062a6c29a80c7087e03fc4ca804b1176014c0328d75113e2eec028870f01ea26245c8809d16822ddc455406580420abc0748b8080a703fc02981728097195c6d04039803e013429a80c7069e03fc070838f1536265403480970cfe138c025806508562b2c3f1877b01d21bd401c4065818e0084453895312262eec386870f133e262454a8a4c80a70084453895312260abc5dd873b1499012e07f8d75044a05ca00fca15003d00de3b988fe803f007c01b85d7004a007c2098036803f007c032804d0272012c012879b00a6255408180b91012031c0bf8021087e314c6c681430d7a18a403e807b084a134c326828505220d6c3a782b7131204741168aca80cb13a42eb8a0c80a7040c05c8525144e2e441a28d8d09d204ca00fc901126a201c02680c702fe00844b9867f09c6014c4aa842b090e2b2c3f187710ef6039c3a387530dea1c841ad810d027e024c00f806d0d321ac451a88bb07d61bac03282b50dee0bec13686fc80db0084026817f12e6138c063867f00a62554565877b0ea60d6c142848708562024025806d0c5a1b5c19e8a011176109434e864d0bf228d2036c04d02fe25cc27180c70cfe014c4aa8acb0ef61c8409f84870dea043400f80210ea60d6c049813d08561f8c0718771120224d4403804b1a2625b403680b911761a740918a3507d6023a05ccae1067a347a036c96d00a6344c026817f12e6138c063867f12aa2b2c3bd8721027e121c37a810d003e00843a9835b012604f421587e301c61dc44808935100e0f8c03688bb0d3a048c047c563136e0ad4375406d80a601344b989550856121c3f180df1446012a029c04b009a04e41a780ff0a4a2e4402986630cba197c04786710d621abc0758af90902124c20d85570aa211e423b891b07f60fe41f980f7073a33dc0d283b9011a01f40508adf0c4201b2047c04b00a60adc32f865d0cc614945c88809009a10fc513897b19f233b40478343067a188404684250902124c2ab85511236280c04d809500da2be45c4821d056e19442e78997059501b645d896d12e6138c33f80c702fe00841e983f907e62afc1df85b3072a07fc1ad874d0e9e1d1c4d1871d0f8e0bec17e859b173e1ae42f2812304de01b2029c04b0a4a2e444b9804d02720d3c07f80b90ce21ac435788bb15f2106c07584810926155c2a8847908ee246c1fc83f301ee0e7467b81a512da0ee404680a115be188402940eb809614945c886af15f2106c35888bb08c601344b984e30cfe240449a8809100e0b54063817f004203c431686db14021a5c04680ea81e3012c35888bb08c601344b984e30cfe240449a8809100e0b54063817f004203c4500808d043603ae1ad874f01d6262454a421b809a012c07886cf068625b42928b910d5e2be420d86b10d3219c4271828504422b7c10d8aef123503c635888bb0d5e1a642928b9108c6138c33f8901126a202440382d5018e05fc01080f10db6037c07b86310fc623fc045866b085a1c34387808d01d61d1c38e87c706b60bec5cf86b904da179403640b9809614945c889731012013421f8a2712f6))))) (q (q (q (ReplayFast.packedGroup 6 0x5fc01c4021804221da047c66f0d5e1ab430e8d030b2100864b98007004234a2023c29b03ba2e6430885d10b26192467e81db0ca20e14318820d013e109a01cc1dd10aa0f644da8673011e2e82010c4631292008401c80470741039602f885a817b03a43be81b508da143c64840b79822126c4ec88f7074211ea055ccb519f5017e4ca889280af18b41848aab0b5e26cc3378c0700ad011e31688090a4a34b45c880e515f100e62928aef172207f2010c94912aa325c24b8c26803f001c4a4805f007225b40f185d106de00840558315003d00e65368cf9073d007e48d8007115e007c4a48595074200e44aa848d072e06d4386874d02160d6c02382850466301c10640ab8576076c2b5860f19de19ea01cc49717bd008640486d718ae0e4431482a71a2a234200fc94901be03a44aa8c97092e27ca003c025000e00e40128007003e0084467830f12ee1e6c0554021800e00940108859003e225c18986ef13ee25da01bc0d7019a1e4a010c025000e00843cd8bbd0d8224ac35f4021800e009409c82b91022007c010843f069e03fc4bb8037112e21ec16282950f2603345d4812b016e055c516840d03962e3c4b1813109a622cc4b58187029a039c33886b5017a32640b283f307de06b407e809b01be124444b897510220b7c18088c50b46247c6a4821481cf04ac600834b0615001e00f800705e60bdc65882b718ba0c3418988bb06420e9c19e82be8177035c5d6409789b213542218a72811f025c04786d6812f01ac6628c1a811f01ac60d827d04c1012e008800900261e22003c04b01ce0094003879b012e007a025c0e7004a001c3cd808f0d82335421f82b9057e0cfc0258a9b0a0a0f7c26184c701d60bb2025c025000e1e6c04782b9057e039c35f86c119aa10fc07f80f10096141425b84c10d1e18e436a404b81fe10fc00380bb0096023a078c33d067e0ae43608cd502a214141ef84c7171203ae18581c713ee0942073c007004a1e6c071c17b0d8103265bc86be81772654047409793ee23ea047c007004a1e6c4fb889280ff2fb4503404986f22f2a01bc20f17b5001e00f843f01fe025c05d8973000e2d6403081411175001e04b80bb12c212440c38973003e00dc43c89051272023c3408021116201fc45d830d055e215c0038a8d12ae249c21580e914ee2ed43a087430a1e145c3af87150ed601240838185089e030c01d8395116e25bc2db8c1d08ce1a6436a407f9162258424888790d0210fc064895701d2039c2ec807f018e1374071407f85721ac4406843f01fe215c03f8341136603f42118895058a0a5414882a1044e1f24567816302561cca073c95701fe247425b8b9511ee25ba064c2b90d6222c44058879120a24e4546824f123a25bc5e1805106f2157456a87630f3e1eac4c183af13d6281c21685e307c902ee04b801f087e03fc18788bb017202ec0a080608177007c01b80b9012e023c05d8a8b019103863108a06819303fc00f80b9061e22ec189843f096e23dc06486e51975032642e8d8f10ce318c0c58874817703fc00f803701720c3c45d82b90d620c4c04b808f0aea10fc1a78a8d049e235c5e180bb0192038445487e11756227c41d818709b6072c0f381d700a235245b3870f019a33d432540e1803e0c4c0c182b9003e0c4c01082950dca0b1446b8681122a25745c6801b00a20de42ae81f704520e6c16b40c98dca223205dc2b9106e216c60b8d79058a055c21c8ab703bd025e00f8037017625cc6568096817714d400f8025069e03fc189830f11761ac405c80bb067a065205dc0ff15360e3c15c81d1017603840348d1b01920b1414a8161016e298460b40c9911622145ca885a81730c3c45d83131ae616fa047c0b9003e023c01b843f069e03fc189830f11761ac415c80c912ce21cc4008851111e0a5463082c50f4e36044558ba902ae04ac6008ab7061604c44d9825904aa028c32686510c5a17644b28997122e19ec5ca843912a1032600f830f11760c4c42485cd0dca0322071c8b915950326122884e811f00dc04780b992e627544b4408f8a6a0d3c189830f1176287442486950f0617345c580e11782217c0e880bb1a362e546684037932a25cc189830f07b222ea00fc025003e00dc01cc2f719622a1c43d4037803e00944ba80370072023a01bc025003e25d405c887b006e0adc012801f0072258c54689d5123e25ac5408859112e12ec14a8b19193902e6012801f014f26544ba4039806e007c0128038809b1324299403996261a441268a9b132a2a4c34989d512e216cc32a8665123e21ec4ac848112d60e5c028837907561d6c3b1875d13462d2c4ff8b5b13d900de012801f006e258c37289770f3627dc44b4037804a007c4598909127a203c010843f0a6a2a6c615838f123e2654249887b00a200dc4ac842b01d22e544b885c31a9625ac34083790b7607945e5885901860324666821f12ee31bc08580fb117607c437a82b90b5a156c4c14037804a2a6c48f805109260e3c4848811127a203c010849f179a1e0c47b85b312d625c41bc8ad503ee1d8c3cf87ab112e0ebc4f58a07082217e4310864d050a0a44605852717ad007e07f804d0272031c00f803705ee32c44ca803910de121c437843f13aa2a2c3b68b1310e6219c32e8875002a0e5c04e80df18462ae201cc01f006e32c417b804d018e) (q (ReplayFast.packedGroup 6 0x3ac5a982f50ee221d43be85df03061f520dfc6910cf608ec15e8bfa837b367c0d586c10d7e13a40d6c60b19fd06ae35486a719fd054619c89331455046e4e6815115fe046c16941a98d3a1a6c464833112e1055e41781571121062e4b6818b13aa25920c5c18b034b0a941af418b9122062c417815793e22bfc0a88156831725b4448818b029906562438491176105360a68852831721d408888ad05ea22440af89470d020d84402818b1266257454080eb151a24620c5c28f06bd03ae29a895316a61dcc07541838a2a25c20bdc29706bd05ce08f82fc82bf057c57f889082bf27343db80db02be0b4a0b0c1170d25046e06d87b6822325b415b82cb02e6251c08888e1000e0584417411182e60adc16582cd005e1a44349811102f604e406e80af05d608ac08d417b856e0b34165880510a62e6c02b8a1703320cd20b9c2b7059627340af4111856e0b2c16689f1005e04443db89fd023505864f8815f82a222420abc2d301a61eda0a8c1e703ae1eda0a6cb1915fe2e6c5b187b6828b1abc3568cfe8283265443a413d95762dfa055cb5701561a9c477413386ce0d7c0cf832c826326544d4813113aa2512098c86d028225345898d2102861a4c52f894302621b7c4a541318e5a24445898947094a25041cb8141129a250c28a848106be0d9c09e8191033e045c09989e9145a0b4c14188a5039619340fb82c10bf21ea4098876b09f9050e14f888882831a4c52f84a5028606440cf89e9067205020a1cbd1111105063b3863118a104f662c86c082670fbc213413193da269464a41258d5a2e4c36b410f821e02bc5f9411d870e0e0468040f7991a1cf205ec55d03ee02f2029c55d06f21a042dd8719149500c64ca8a8b0d26218407b881d023a277c24f88d911ba00c45d18052823b2c4c469886111c203dc40e88db172a226c018c0311459046e15b8b3c820f182c6a940539102014c0838691166e173441f8a8111bd041e3488053113600c43f388d50b9a170c46f88e116d6025e02884911496025c3944101855e0c9c20740978b761ce434089ff1312352459880c3012d03f621580e901d61c34387899f13120b7432d8754817b1c1c3a282dc806300c4029ca8b11a500c601883a500a602f434980fd0d2226542e180f7103a12dc08080fa82072d3c04e40fd817a0314256881d097603ea05ecd6300a603f405e80f700c102f607e80bd0062299c34889950b8604063918c0901b903f64ef88db017a265443089a9103a014c46e80bf0d220adc06c85c3169220fc47081f10e2e1c4c4f640bd817a236c07e899510c103f607b881d11362e5458988e0817b03dc2ba83a501fa02f446c40fd88f6126c47b83a0817b265443080f7103a014c46e80bf01fa29a426984db017a239207ec37900a216ec24a877b0eee1bd43928c4f0a7a0eba029c0f702061efc46c89d511be02fc23180fd1626265425d82b7142100c6017803100a6237c080888080a7265402988dd1526036c46c80f7004600c402988dd020e234c00680bf11b603f458980ee820f12bc2ec8bf082072a4c46d40fd81ee207407d889b09260de4340842b01d202745e5877100a21df44308bfd022a2382029c031005e02fc07e88e5020603dc06d80d7103a236441f868109ba12ec44d80fb020e014c46d410781ee2074546899511a62a04430410391be28a42e6859281fb03f406d88d881fb03f444041018b9a2b7207ec031005e035c41f80fd11be12ec07b881d113603ec4ca88611502234c0368a8d11b501b603680ea81fb17345e340fb932a2e8c43040f781ee220457f89f105a6079c3dd40f78196034c3dd8aff1101027e35882b903762d9c05880b5060e19ec19f85f504a228bc4cb406980d21ac42ca82b9069e297c60689f105960b340e5802f009606ec5b387b30036010401f80790102020c26e81ab0236120425284b50f721fb42158a970f4e07a412883df0ad231e2025c2b9059a0b2c01789f1181a1ac4185858b07a60f7c266867b013e265c5b381e9009501a635882b900d2209c60689f105960b3401787d1037e06ec6c5867a80d301a417b899510d903c6211864e80d3001c4a480691626251a034c0ff01ce001c4a486b1003e083c2ca80f100d2250c3728b3b129501a645280ff15360e3c488806901eb2e544a040f18d620cf465440ef856e04045a440eb818e304a073c025129a001c41a40e58d8a1b043548abc816702c40598b8e818b00bc06787bb03ae220205ec6c50d821aa45ba40b98d26224a04fcd3d165d023e2fb8ae30ae2243a02bc1b9037a0b9a010c4070f62189200fc00701ca007c010886d008f1a9466a86bf0d82182c2768b5c80731a940ee86930cb20b4a00fc02110f2329400f87bf000e21b4010c995003f21dc0728d6b000e2524072801f0d4a327c67d401f92e6039443b801f12ce008469480e510ee001c4a4829b007204e41a780ff008e107c2538acf15a207f41d180ee808f039443b800712920a6c01c817f03ba25544578809069e246c1cf8047011e25b4316897d00ad023e24680e90d1a0e5c2da80bd117a1c340f88d170215011e24680e510ee001c4a4829b007205fc0ee80e90d1a240440385b30b8e162445e839703f607e405e870d020e042c05f80c50182013c55086e911761cdc1458a12803f001c4a480b903ba0a6c023808f003e) (ReplayFast.packedGroup 6 0x5d41b042f980a2250c4af8961145a0b3416988a90ce6072c17a86bf0b0e256c029824e84af039422b825681cb258436086a701ca22320f7c2cb059a00bc4cc81ef079e06e44ef89da85e704e4619429b98ca185414f89d70d7e355c354850507f62b9456f89ab0536082a177c88d15fe343c52942ed837e1b5210dc49904350bae4e6801b1aca272a084c10d021205f454c42e78dae1b5432480a502ea022c13a8097068d03e607c817102ca0d8a172c045060d03960728a1f0d8a1b0400d861f17c10b8e1cb8689157231dc4f54273856e272417380df03e2042c386816b8efa268c0b540a186c209cc0b280a10081027e004813303220a42004c009013d024e0048092811f0024047411d80120472019c009006504ce004813285c300242c742df8012243a16dc0091abd0b5e0048d428527002414942c380122ad215fc00914e90ad600485de8457002411542b380122902158c00914550aae0048334854f002444142918012286a0afc00906e9055e00483da829b00241ee414980120dca0a2c00907a104de0048a1682230024501409780122802045c0091365020e0048986810300241484079801224ea022c00906590106004808a807f09cc1044035893211da009c0250f26004c3e486a513ee1e22009c7c1000e1f4437287bf0035004628786ca8013051401a880900260024008803f18221e1a01fc0110026002401a803f0f7220243c7811100821f0c021cb95049d01060ab8808807f202402280410936273a01ac0130022002401a87c300f2020c04089e9101205243c3803f0086299c3dc40439012004c0088009026e006c247878f00860444346842b012e0e5c4ea87a70d020de416087970f461ea42bc89890ec2328a04bc013001200443dd80250f26044416a8809008a088201fc0130012004401a87c30f1e00fc04b87a6807f004c004801100f2020c04089e902921e1c0a688090026004400484a50f7210ac1bc8681026e006c2478111007e1ecc26e84450ee2268c0a8c2c1049d052640484b502bd00d6004801300221e3c0a887b9006a025e4ea8808806b004c008800900f2020c04089e9000e1eec08882f5026e006c40487ef006a1e9c153878715021ecc127809703962924169878917a20a7c0a48c4a854f2024251815e82a3004c004801102a21e1c40486910bb220220afca211011054623180ff026e160c404413790120444041808100f2004c0048011029a120424f84a9095e12cc3dc89e90f0e1f0c074800708561eec0a8878f02be014417a87a706f21a045e580bf018e1ecc169819d03de0b3441e83610572096c09b41519012004c0088009029a12cc3e1807901060204254815113d102a62ca80a88537165453c40ef8b2a03ba025ccbd009508ee2ca823a802b165400a42978b2a1c8a145c59519750a261aa804a850f2a44025426f94d6012a102c205009509a62ca8b1684cb165456642518b2a2a92127cb1300950936451804a83930724025424b8c6a012a122cb99009508ce2ca8c3a845728fc025422995f6012a112cb090095045608a804a8447232c0254221916e012a10fcbcf00950876554804a84372824025421593ca012a103c207009508361ce804a841718bc02542038c4e012a0ffc56f009507f62e3804a83f7172c02541f98b2a17820f2c5c90095078e2e2804a83bf165410541db8b62012a0eac5af009507462d5804a838f16b402541c58b52012a0dfc62d009506f62d2804a835b16544cb41ab8b2a15ca0d4c567009506562ca83a0831716f402541838b86012a0bdc9d10095057e1d2880902220b54022820f172a0b0c4024157895a05320a8c0070fba1fa20a6c6931011010e2d98045008616e42dd8805181e20020a2c9951011046615c881e807f065c01f804101a204620a0c05115e504860f485691a7504463f08009131e31b2054c2830c6d027e1b38361053a0cb2049c08f03322904196817a811f0d841b382a90659012e04782b9059a02a4470802512e2057c4a38007105e201404782b90596034c04f804a811f25b409089a9119205344b7869d015223841878121004a25c44b68111115a0c5c1578805105e050417988910126257425480b712a629dc074873d0e861d2438a82fb0472304448c8c3f00a2042c084817702fe02fc47483ed10a633fc0a284f50c521814047409381522384049814d912202a4470802512e21a9409086c10d7e335427681ac8243048405488e1004a25c44b786a5170904864a3896d01522384003882f14be3132042c07d010a069a08dc2b9108502b609080ac81d705f465f40a9815225944ea896c8153224408d894712da0534054896f09c6062c0d4868102ae0c5408888ad126223f440280eb0a6a2a4c0a88bb1158625c456480e90856019419687710eea23244cf87470efa1f2c157831105c21f544db82fb0d7214642b0855f04de08f42fe832e81d7031c340896d022222b44ae80eb03021a4434984a31232323c3bd86f50b1221d417a8a62815325b40ab811b128e0654340814d02722bfc2ba80ff031604444568931100606f44ae818101d61a4434985b3094624641bc8c8f0ee21dec3bb86f51322060c33986ab131606ac165819b0bfe23241f181cb10ea02a42898a7305ea2f9a0c1c6c10d7e334c28283490982130c0df40eb92ba0444456880512a6))) (q (ReplayFast.packedGroup 6 0x176c4368183053e02bc1b38c2f06be209c452833101060ce45ca80a3012a250456789ab06020f3a07ac0f512210f3e30b86050fd50f3636d80970daa2e4456986af0fd50f2e13d8040879300241af81a300890f0e1198257073d01ce0ce82aa804f0c7c0f1834b041a05b4039836f07862b14013416d8346064c0b6422988660d5c4bc40358862083401a81e304510f1e0d182a906c50f161d18948877f10ac242844881a32754068410985820e8c585407180e20422002c07100090e76038839c877b01c439a43b980e22b5201dc07100750ede03883cc875301c4376432180e21d9203bc07100ed08ae03889fa83bf01c454c41b98372077a0fdc2ef06dd06ee0d1813681a31eb454240cd819a035c068819f03762bfc3dd41c1899a133c33d41bb81a2067c068800701ae033457f87c2833f205c003888080e301c449a40758642068c00d4073841a0d2c1de4071837624840cf893907960f241e3807500e601c420184010d261a4424085b313aa24b4545890d06f208ac1d481c10eba095c4c484db1a4e07ec0c1422b837624841158689049d06ee49a89a9182226543498823121a21a44ef824f090224940dd893507960f241e3807500e601c434489df038108a618f823b06da0834114811d07790ed62188bea8763095434943a784ae1a4a1d0c2c10d890c0631c8d2c833f067c4ca8934833f21a418089350742067c546890d080610044ea869313be24b424089210aba0de434081fb16a21a0c2fc898b0d7d0c060cf83a10b7224d4546890c833f24d44ea893507620c041d089250d1224b42ae819f0f521dac1da8921074e17642ed890d10d212240dd89a910450ed62028403090630da1d8c5b3074f1a4449a4301926a2494180882307470964349430187421a241e583c9078e01d403980710d2612041198255121a24840dd81fb10d2291c3ff404d87461b04026816906010e8e1ac831d060214ca115c4050806100411543a1849e24d20b6c04100f2082c3274005800a05b21cec67d146109ce344827284231a2410840bd8d1602f21cdc68b183905062dc814081fb1a3407e413181fe04c2059c1670165069e29a81a6872714d428443918a6a14121c7c5350a050e3629a84b6870f14d429843838a6a14ba1c0c5350a0d006e2ab801a86f7155400d43758aa6006a1b9c55100350dbe2ac801a8347068c00d41938326006a1b6c52100350d6e275801a86b313a400d435789ce006a1aac54b003506860d0801a86a7151c00d4351892e006a1a5c49d00350d26258801a8687151400d43358a9a006a197c54f00350cb6212801a864f152400d43218842006a18fc41f00350c762a1801a861f150400d430b8a4e006a184c52900350be6291801a85e7149400d42ef8836006a175c4f100350b6e27c801a858313dc00d429b882e006a14bc4f500350a2e27d801a84d313cc00d42598966006a12bc49f00350956254801a833b067400d423b894e006a11bc20d038d08ce257801a845710ac55341fb880e100c200855d0b6a0de461a41bb880a100c20080510b720eb43ad877d13461194333819f8806101c2cb4165876a0ec422e40e581b63652059c1651601006e00d895e815f0afc1af819f010502b603c822a8153062c0d4804a80c30de43da401b80c220ac00d82cb05a6034c057401b80c220ac4f8893f03f6006a042c42b0cda0b02030c06113aa256a030c0e51286001c46e80ff111a2bfc0dd806114920b2c16980af00522f4414f8085189501860728943000e237418e824f015a22340f380af059a2bfc00d80b103761b1c10780ff17a20a7c042835f02ce01040518061069a02cc0548ad30c9a341412c86b50615018614b806083772bfc09c8be282370bd44e340ad815a03944a1800711ba258c0dd869309020c7412785b70cfe1fec47a89290202110408d8315066e22a466f82f5055e3074526842b085e1cf44a7898913fe1ce4546891506f227ac2fe8a3082370d7c14f888c82032924198811b0d6204020ddc6990d3a22ec5248331023604061af86d70376095455940e581ca0404438421f8e1a042a072c69301ca12ac24d80ff05160adc4e682cd0596276c0dc8ce0820327f417540e58d26039408081fb95fe2232080cce10599039624d84ab073e19dc15b82bb03060392075c2d3039618ca072c115043d02be15d82bd003502b605688dd004a25844c589f7111902b605689f105dd02b64af869312be02bc370896112be0394179882b04ae31940578a8910e22a344a7884f1286031c24084d311ea24a44ad868115961dc43bd87770dea26440fd85b303ca09a42ae8237111a2bfc0d582db088202b445480ef145902b64cf80e905ea02b4075810083f71a444af40af85e6213c41582571286031c24080e509a6257c4b089150d2216cc05785d503f6256c2ae868106f2111c3bb899113d615ec05ac5f90396181a057c95f12c220ac12b84b70d2216cc48a89430902039426982f3109e23d4494887105f202bc1658a49097619cc33c82bd088222a435f8cd301ba17e4282801d098202d44ad817b04662ee411d40b585ea0144063868106f2111c32987710ef61ddc4cf86f513220c9447c8108815f20ac12b891512be258425b869110e20be417980e5005e037405780b506120a6c4cc43098d2205ec2c3823b13ae130461885310603) (q (ReplayFast.packedGroup 6 0xe34349401580be216c449821301fe01cc127802f009a2254248843f151a2754442888f00a202d443e8057027206040638c8f0dbe1dec44b86f5020a005202bc0731126084c07f819f049e017c42d8a8d110a275444780b510fa0adc21f80bb05960aac09b8056816b084c028802f05ea014c54081cb10720b4c5d482cb01ae0aec3c4407391260844444802f009a2254153889300e63044442407380e6224c1278265005e084c445848b00a20e5c2dc8b9510fa275444780b513921be406f81f1022605ac3ad853b075902d6017804d112a0cdc150407393be224a026c893005e084c039888f017220e4026885b022a27f46b880d1111202d45448884816b323c3bb8991045602d44f540d1939a036c3c4404d91262a2c44280b91072224c039888f005e084c127804d0d7e1b042fc8b7909da22240d78c8e809b083c05c889300e6084c07f86730d4a1aac4c582cb009a094443f81cb10fa0ca40a040b9912601cc447802f163202e444280d1017e036406b88890f120aec16581cb049e08ac3ce86f314d2134c071cd9b0d810346166867301c502e6545889280e7195c449402f912609bc0bd802f112602e412a888904ae222c24082150bf201cc44a82d904de0a4c42d8213050e221402880ff111e08d42dd86810d8203ac145887d009b0adc0f7402f912602e412a8257042a0b64039889504de0a4c10980ff0ce61a9406886a70d521aec58383f1059a0b2c026802f13320dec0ce80dc842b01cc44a8285042909be039889504de1afc039889504de0a1635386a907422c1a137c5f9112602e412b888b04aa2224119888504de21f434885b3050a223c2ae8b6d15390a16449826f10fa1a442c384ba84df17e444980b904aa2224119888504ae222c240821301d22e54171885b148e223a10ac0730d7e225205dc839017628b2075c42b05ea03a45e580bf018e20e40ce8367050a03aa039c073175e224a039c89300e60846163885a80e7224c03989d5111d060e1078463074a2e5410a825504dd01ce44982d90426093c15885d90306221443e848d0d2601cc0598255107221fc444869d018e08420c1c2131126060c2ec8b9511090b6610980ff1126067c1d8888884270b94449821305b2222440b805f10b61a440c18a67111610ac34984b5110a1a442d9848104ca0e5c17688970f36275444782350d0215743cb85790a1e1b543108c350b2e14dc59c42ed910a222c1cb82650b3a27543cb888e85cb205c1d1889284270b6444488950cfe205c02f885b112602e42408259094a12d426d888b110a10ac4ea888f046a11143b8877713461c943488183072e27b454b821315e90b6640b89a911250b1e2ed82b18d22224a153c6e511010a8636f889685270454449428784660a1a148c877139a27f46a2877905a509ce0c8836483830704268424b85820d6400b422b8aba16d464241b389820e0a0a4c4350291025e012879a81171b5436c809701160a0c0d941d384760c7c1b741ab82a600a40aa41a78d361a7c41989f110f2074c52488cc82f3033c06d814481830a7c625826104f60d7a01dc1f300e208ac060810b02f200ea097c2c705ca04bc020416f854e0b920b4c98b193e34343604143839e2ca209ac7af034d04ce36c81b306f502ce155832b016601e2098c2f905d902b612580ac8013002444440e186be0d840c98292815f1d7c070864c8013252400480af11b103d60c981a30522020c1af400992920094004894d13ae252c4ca886d0dca1a4434983c5049e2a2c2d9848104ae209c07a891112820bdc4528051072e2f4c425801502fe037c139810b012e0d14386832d0102188459f4119866e2ba4148835e816335ac15a407f84d6098c04a8167079500260048615129501a6158833902222bda004c611079e00244528949015e1a4446c8639004a25341e686e505f100261e78009118201a443682af128a252405788d9004a0c5c178894d0d5e02c417c82ed0daa2934310807e81632524057811880d326544a44009801223640578948801304d415c82cb03d225140eb81e70fa2002435889490db20cf4452808b0daa188408088d917f221b415c87f311da0bb45c880690356281c413867b0f560ee421d89110fd617641504009857202c45c7813100121ac409982f9160a1fac569808a801300240a1413182d204c2040c0810c9905a600481198dca2362004c0b105720464098816f060e1ad416c838702d2002216cc0b1026205bc1818241001206460c981a3008104c64a5813109822c0a0b7c0b1023225340ba82910dbe0f22058c4cb02de02c41c3813511b20a441e4414391b204d6012894c8263252c355813082671b4c35882b9060e02c626582c502de02c404586d305fe0f3c040864d0132099a098c94b0d7e334c30587ea81631ac415c830701620a5469b87d081631b6409a80b1059903d6119825701e902be09988c10d22176448885db10da02bc4a6824f0d06050c1af8367062a059c0988827026e22943d78b95028225040e583a716d2069a09bc333026e12ec51686930566068c01781b91aba0e320a0c1f7055e0bd40a089e305b104ce34885d91222176c43685cd049e292415c8093011e0b340e5802f017e04cc14f80791332064406e413382ee0d7c099832b008a209c45281a305ea313c4dc8140815f1a4444485d91222) (ReplayFast.packedGroup 6 0x1a4a038c3a7009203844ea895110e6245c1d183b102a21a4a030c0e70062095c2408009017e01240a8806100e203840778b33106e21cc08a885d02f621e45fe8c2300c903860d080e103ba0d9c0c8805d04fe08ba038c0bf00e104561328b33013a0d641608b5c813b088c36286c101ba07540f68be080e3093c004809d0eee26444f5822b0bf2072c075810900fe00ba030c04900e220540d381a1022a291c165882d055a01820a8c03b0d0a095c00480bf041e03bc0c1807110662064588867f1026138c1df877113460544416817b0b7207dc0c2418384ae083c077803b090202fc028818305720b2445d816d131e00a406041838596072c0c38009017e1a442d9824f172a22ac2ae810282db0bd4074899c82071a041bc810281df00ec077404981ce029c473887b123e0ec434983a7129a120412c8959007620d413380bf009203be15b82ab01de05b45a4404980a210ac459818305ea03a44b586810091099e01d82cd05a60af463a40e787621a4c12c80e684cb1a9c65a4263940a2062019c1a90065041e1fa83f908b103f617a81f701f900560838014817702ec00a4145828a005207ac0f5002909865c380148233046400a408181020052058c0b1002901a6034801484bb0f2400a41eb83d600520b4c1690029096e3eb80148183030400a407f80fe0052128cbb7002903960728014849b0b1400a41c983920052122c2450029011e0238014807300e400a42499a660052123cb8f0029090e67e801484832a0c00a423f95da005211bc769002908d65788014844b0ad400a4223943e005210fcacf0029086e4f780148433090c00a4217847e0052106c25b0029081e12480148407091c00a41f584ba00520f6c60b002907a6304801480d701ac00a41dd853200520ecc9ab0029075e133801483ab187c00a41d184c600520e3c26b002906ce30280148357185c00a41a983ae00520d0c1dd0029062614e8014830f062400a4185872e1df44d185790d92167a0b7c4db131227fc56d8cc082db081c0c840c381862ab20b2c903002904f65ce86b8825b090400a412184c20052083c9d70d820d64083411d834204265e8801481e704f400a407780ee0a32062c6c119a60e4205dc61f053e35ec596409f93ee0052044cd6b002901c6418805b80e2016c0848cb480e3186436040678c2a005202dc359058234aa025cad3002900ee57f8014805b048400a401d8c220052008c2cb018a0b32006c0e9174a0222005c9bd0176259c0258975004a238c00a829f0b76246c10c82170b6607dc0f882d5041e019c45d800d13e220c40058955046e083421c811d03aa25240138621041612440088363069a03cc64140118d3e0ca401288e30d0e05dc1598855018e267408680df0e1a11fc3e780108017002c4ba88bb0d3e0ca4157802511c60a7c34382d501fe29dc39f87d3003a075431086cb0a1e145418f816d00360d8c1bd823b0f5e30f402d83c0803b0094471829f0d0e0e5403889490156033c21a897302ca0ecc36f865105d60d5c697400d809625d40fb85b3042e086405d89670b76246c03388bb06520abc00a802511c60a7c343890103e607d40f88d87001a19dc15d8ba1046e071c0e8801d176e25541ca820b1062312c0748a7700e201ac014802d0e86252442a8a9f0e2a120411d8185007500366c3897511760ca401288e3001a2bfc3e04071885603a453b84871215003645d82af053e00345db883100e2255410681d505a2082c0148c4a80e329dc3a18715003a0034480829505a2215405f877900e2121c4a44067802a25d401288e3013e20c403386df0fae25ca033c24d053e0c7c0b686510c2a185c4b98af900ce2154096894906ae074a096c9670cfa10fc01384e3018e04b44aa415584062be2096c0e9090e2f24565411d83fe19d424c821b03da1a8a033c6b5033a0d6c09681550356019c0b740bb83ee06a42d98212815b076400a40a98032003c00b8370809707c402581f7015102860f48014809707dc10c82170b6607c411a85bb137a246c02581bf044a19bc33a81d5072a08344aa80bb10621b5c36a8223062a02b40038949030e0be411d811d01422be20c3c0e90916061c0da821e817726f40fb82350b76246c0f885b3037e0754106804b0cde089436b86d50176088c12881b304ca02b605688e284cb1b94360897284a30c7c1a482f90c9e2be408883f906dd08d64de89668453052416f4215800e20b205dc04b0cde02ea109c9b10029079e0f3801484230a3c00a41ef8dca20ca0d7cbc70029007e00f8814833f114c167416b935227343e180130f7505165e8814502d60e041aa869282d72bfc0ce8b1902960b4c0f3816a828b2f4457f843f139a0a7c0a2819d16d20b0c0f38c9b03371b7c3c94145828a115c3494145939a2bfc16981e7028a055c1c983b082d705140ab838e82bb0abc1948a3882831a7c19489c713861b2a082c5bb09260de44c489ff0e720412089c0510b76124c1bc8c45075e1d744c489ff0e72017a082c05f088903ae14f8014810b1a2c04240d783360052068c351137502ee11181bf0c9201e417340b99ad222ba05ac6d50dae0cec1c140a185d61162039c23b0451017e333842f02ba0e7202bc19d06cd00be1b0802f06bd0136050835e805f064c03c4015842603fc039843f005e224c00a82b10bb2)))) (q (q (ReplayFast.packedGroup 6 0x782033c0670d7e01a400480970d4e004447180bb10d501a600880aa80b727fc4c4873901860e7202bc0ad01e5014e1b7837b06da12e2027c04f077901161b3807f06bd010e02281a3011d00de2fe837d09c222642be402184e20082019c5b916bd00c600c80e0802b15c410185f6802300cc0088161021200c2008c043006600ec01b8b110022002405f80151026014c3e182bd0596072c545882114de1ddc4c8822b049d014e01980310076079c0148a490181010e01b804313aa20b2021c0310d2600cc08b8108806f005407f801100621a440048037007600cc08480430dbe014a021c26504b6038c04f80bb02961aa41c84037806e29fc1278015002200c4019800900761a4402b8037057e04640218101117605dc24880bf13aa245c43988ab00a20bd415780eb021a0d7c3868315161d010e54681e50ba632044a8887301fa22aa01bc6910d2603fc0088015006e17641c64037802a00cc0088031007603fc02b8a8d0086093c0758109032a0d7c09b810f006e0b0c4c683390106028c04a821f00d207640f381ab169900de0b380370269015e01880b1014d010e01880110012005404980b3020222cc43d8859123e0bd4540403180620094021898b013d010e0088009000e00cc066804303de0052021c0250066005406980cb00861b9401d87c8808732dc01980cb01a6004400a803b19aa274c0ab839080670b4c0f382cd057a32cc02187c91ae21e3c4c780570f860bd45d987a700221f4400a80330f662a040368787151a1ee2019c03300860514169805b041a01e40c6815880b700cc6598d71059a0af416981e70f1e263c02b87c305ea0dc40ab80110fa219e41568a2d002a0d9c1af82c301f2063418a8267070e324c23f87b88087010c1664057806632cc16981e717660b3415e87a702ae263c6b8878f0ce60ab466788bb0022005402b80c50d7e065c0fa836680af1f4434087c90d3a093c3968a670f0e02143dc4047800e0022019c011001200cc00a86e5000e011c4198097013d011e65989f104a20b343e480438ce6027a019ccb305a6079c5ec87ba8023004404e805b02890046008801f139a00cc169401f8fe2012422f40119352011c349801f002212ac24d80cf01b626a402b80b1057e00ec3c7811903c21ee43c380430f79011e06780db00ae007c00a86730cf20aec15b898f05be011c0f0817902ae1eec0a6822509361e1c3c78d07016a2e540df409d807605ac06d808b83ce0b4a02bc05700b7027c07186930ce6115c1664057802a015c0f381a9139a066c60c4057802a27e44e682d301b61e4c36f87c8803f0054012801f0812007c01281688073036c0f38c38803f007c15d82bd1352018401c89d713a6335427681ed001d00e6349849b003e0adc01c808b0029007e05b803913520274218899501ca304402d801f00ae0052072c431086a19c44d4869313b6114460381b9059d0376072824d0291027604e867b0d5a26a406e80b7007200540738cb3145a0b440f38061002e1fd424d808a81cf26a406d80cf00760182024ccb300920b42070c017001e018206ec6af138102de35289d713a6335427681ed02c5022e4d48c110115027604e89a90cea19bc01c8015048228b416881ad07be04942f886d502ea02dc1c1409d8cde00ec16b408b932a016c00f80578dca22c402b883280b70d3c483826280730d3c01c805b03ce06a40b5405b856e016c5d380db019e01844ef820480e319f42bd406180261f0a01cc0150dca00e202dc0d5059d011e25582df0cf219c40a482d708c100e601c899500c100e601c805b008d018643c805b841e1a4c24d84ab073e088202bc957172a2472024c1e70291005602b804907621a4c348803b0012095c11983c304b216cc00a81cb0142079c03080710f860af416680bf01390056024869304b20ec40048057059619cc045805b000e0052045c049059619cc169869304b20ec402b8009019a0af406e802901ce008c15c84bb011600ec34880ef0daa03844bf82530c820482077c34306120d1c020899b0dad039e07386d704ee09f409040e784f609d409040e18daa18fc1bd408b80921a4c12c83c30466095c34883b100ae0d541a9832f01ce038425d82cb0ce60ae404540e78d260cbc1a98355145a0b3466786730117022c03e813281c3015c0248009014201840e585b3017e01c404ec8291042040c2ad855d051101c6003803080c3085446f4057809203d415f404980921a4a029c8330a1a089a024c2550012096411980ef01ce00ec1d380710d22015c0708049022a0184414886f12ae0bd41278051013a014c3dc80eb00ce072c01481c6822b1a441d380ef0466096402b804900762474132809d0f0e088c1ac82c1001d0276132825904aa2c64125809c80af00ec16982cd03ce0af469287c30f0e010c3dc40498b66012434d8255001208cc24080e7074e01c40758109005e097402b8191065e22ec141864d0bf20454489884d06f2138c18886fa822b03bc07380eb04ba22ec157805700e2093c2ae80490d360954004868104b208cc1d382d5154610ac03089b7104221143b880648093045402440ef8d260e9c12a823304b203bc453889f00c20b3416981e7131d03be07383a7145a022407740e781ce00c2038c0e7006200ec03882cd17660b4c15e81e70f4d01c603881158466) (q (ReplayFast.packedGroup 6 0x1a7400680ef00ba03ac1b181cf065a0394007837a80bb03bc049834b00ea006c1ba81cf053606340cf817a801b21dc17a822d012e024c056895501d210ac05e800d018603ac07280a2801b201c4808093074a003418a836300f205bc0bd8137026a2be40cb829b06f5003617a842b01d202f42438a77155e1d0c09985610ed60032020c1510081013e0bf831301d20044403820f091a017445d8a13055e1a7418b8a770e7a1d0c3a4871501fa0bec085826d009d017624680e9010601741308397017e06d465740ab81560b3204bc0b501c603c407a8061012d03c605a8009000e03b607180f481ab02b434080cb02060de422680708117078c0788cc9011502a60b780788147073c1b1408986c60c9c3264005800a05ea01ec2b90145007e0558089013a007c11d803c80830ae405180a900f201040c38362809b053402640d187fa01ba05bc1a30545017618a832300b902a600281690151028e002816b014502a609483068057075c0e8802b00dd022e0a081cf02ae02a202ec00500b90186003800901fe0aec15e80610026022a056c01112cd02a60a08178814704b4182405d80ba0982044c0ab013a116a02ec23f002500f613c80e0805f03bc068400f821e004401780ad001e005a017c4c5098200bc047400f80ce00444b9805d005e003c05b803d0012072433f887701a622bc08785f909a6130426284c7031a05cc582869b011100fe18e81bf032100f605b8009063e00bc01e85cf0c9e0aa403c8111039e05d400d834b02ce06b201ec0d309a617e401781c9014e010c05b8011045a003c033811d01d6070c0ea815b12e61a6c07a88af1176046c18880f6802f047400b80b70011005e00e8019001e17e4269801101ea259c48d89eb06f21e743798447018e03b2007c1b307f2004457c80b70012042406a818b00ce047400c84d3002201740fe85b30982130c0c6800f12e6005c01e8369072a03d443b8967123611fc063810500a2037c6c9401980221c2407a4017802225cc480880701ea21dc4b3891b020a0de40288126801f019c08e800f016e00240218112801f03540fe802f07f206f4069803f001e1314051400f801e02a400c801702be076a0dec0d50c8a02dc1fc806707be142c0ea4109805e0c7c0f18108810f004404340d5805e0354084c0eb0c9d035619a8108816f06cc1fc8357016d02ce1ab8af8811322ec18880d4805f038c2f583f9005e070c01883570012004405980f4805f0044141814b005e02b202ec05d0c7218f40de81a104620a04044801101c6070c0e2405d81c602240de8011038a0a940848191066a193c02e827f034907560498366839f05840ad80408393177418f89e6838b03ec41841c3832204220dfc14b02e500c60188b1e811302240dec0e3002203d443b82f703770bd447181b981a622ba0b3c04300ce10fc0b3807906ce2b1c089405d8bba35c402e821a82cf00bc0b38108835b024c08441138bf200444b988bb0622044a076c3f900220634076419d80fa01ec0c283c6822725cc4aa80f50d360492043c901100e259c48d8877022603d201fc0670282021c01f8adf0c9e055c0bc808f02b613041878cdb041206741c741578cde04dc09a80a9038900fe0a08079007e05840ff817902e6071409b813502ae02a41cf841907f2191a043c141010e03ac56f40878022021c0d3c137033f04d457c4087837a05040438179011e056c2608209003206cc2fb419d8576067c0ff81c281e3078c078419b88620d44077847883330e5c24683aa820f10c408383b482e304ac123414f82e211e209cc139072501be09c806e810b053c042415382a602120cbc2db010906361ad808480d701ac0424187833202120a3c147010904a60948084825704ac04241858d8e0d320c1c6c70a65023e36a808e82f71b6404741798dae023a0b9c6db011d05be184808e82d70cfc04741698682023a0b0c33b011d056e19c808e82b314ac04741578a5a023a0a8c331011d053619b808e829718c404741458c52023a0a0c1bf011d04de357808e826b1ab404740058d62023a001c00300090036346800c8267001c0ad41138d02044a082c67d020900de33f803682631a0c0a04125890e31f207ec30d01f900d601a802680671a2401940e78342039a08cc011049101fe088807e822f00446b940cd8ad2033208ac359141d043e0088d30821b00446c440fb996203ea071c01101c503ee07d88e28207004448d410189ca097a07ec31b02e503e617c808e81eb0044418404d856e1be402682e881e716cc12281af070a0dfa077c2f3011d039e0ee8120809319e402440c3811e030c69840e580f6023c19680810ca207e40df40e38076351c1668251174103860ac808481b30d2c1b6801a81ab1ae452289c681a70aac0dd802e819b07a40f540cb8022246c2dd89668047079c6b880230052031610d81dd14b2048204fc2fb05fa08f4091809e81871abc09840c18022194432681f9041502ee0c883350c5502de0088af8816b004447140b3800e238a058c011015b009447140ab81b2021202bc38500e6015a053c01110ed028e098808e813f0edc398409d852e021204bc2cd0076004a02fc9ff1312136c0b78445039e017a049c19d0109019e12d8066811f00444ba408580222152021c043005d020e13081c90027035406780db0026) (ReplayFast.packedGroup 6 0x4dc07c835708660702000c01100ce000c36f80008007000c0048011003e02b43408001004a02d434d800b017221dc6b481dd000a35c40d080bf001e31ec27188bb06221ae43e287cd0e8e1c840ae823901ce074403183fd005204fc037817700fa01ec0c2835c801f06dc005c00101c620c400580250375002e0718011001622bc000802501a602d2005c001004a02d40058093001e0ae408b8017032e063457c86b3040e09340b8824700ba04340a38120802f03840a9806b025609343e0400f9062000401280b50016024c45d8329055e005c007810f00320c7c1bd80d90081006600b810f001e006c00f80010006009405a800b0126006402984110045005e45d801b0002009405a80ad01d6008418f80170ca21eac0f18745138d00860008025016a002c04980eb06c6006c10782d5003e006401184110c9a194401081f9032e06340aa402180060004029837b004205d40c140239062246c02880ad06f2032c10788071202021c1d784e10ec61d7437a805a8043000401280b501d60dec060830b0309006e0008025016a002c049887703ba0d9a005c00b0002009402180b4801722ec00f831109c6006c000869f015a1a0401280b5002203b400581250d7200fc4aa87c5123606e44cf80ed0002000c01280b50236009a005c0ed018e004440389010002009405a88bb003e0c44271801b015a17e42fd85fd01d6034c0ce88af0d0e0084386871b0e4e008c3a5873f0f4a0c9451983d7002e012400581f300322df45b881de8047004407683111202000401280b501a622bc010877100ca255427180c70e362e7c3ca82af065203ac34f815d05fa08e409181d100560ea40e582ef0f1a0354326851b006a18840984021855e000419486870d3e267c3a3832507ae07cc04f401f80220c644b9401b80360c4427180010d3e02b43408025016a004407680a7034202e40ee80050d7200fc3e2891b133e1d1c1eb815d03e208e410d80e703a2015402c80d0800b000401280b50bf2001200dc001004a02d4008802312e5005e18f864d0ca2188450381e2800b06840ee81a500fe0d9a001c0010162007c01d80050002005c00880eb00060c7c0ce835705d6003c326802b0be62be200bc03d000a08ec01c801b015a004406e80eb00060c7c1ab82eb001e2afc3268af902ca16cc0f186210be61de42ae8a0703a211743d181cb06ee27fc0384005800200e434d801b041e10fc00880ed003e246c01d88af01d6046445d819d0622012c4aa8c9706a200141ab82eb002e2be401580bb04320d8c0c28021029d012e19482af05ea014424680e902da29dc39e87430e921c5417e813b021500ee0088a2d00761de2024cb9f00ee05f40484039802200e44b9401f8126007a01cc26916ad000e11d8039000603ac0e982290322068c0d48217024203440e8403780261eea010c00102ea0c3c0c282830101006e0088290800b0d4408383b503f60bbc0c9819100f20302001c093013a074a000c097002203ac0568005012a03b4045808500ea00044a4835f0302137c008804d007a0bd407588070cfa1adc18a815102c2073c0ad88bb011a0c4434e8003009200840a080370bf2043c35c81370f8a023c4cf81590036255201bc04b014a020404c81c703b2020c1dd4021855e293439e87410e921d7c17d82fd140e179c08f8020800702340088807120202fc3bc81b1057606a411a80030282012c57c813708660872001c2af0d3a0c4417a867d03ee293439e87410e3a1f1c378810102861baa000c075011603b404b8011009a00f417a808501d6201c4808095000a02b4540891b01120d7c0fb868b05ea01b454084910cfa0c540a888bb06221a741578a4d0736080402f873d0e8210b41cc8001039a27fc3e3875f0eae00dc001832080bf0bd433e81f7149a0e6c39e874100be1ce43af836a80eb01d404b408b812e022c053405f8cfa0de402f407581d601d2042c097015a032c2db808880bb062403c8211025204bc02e8084812b0044033c06712e5022e0d081dd034a0d9c0a881cf00fe025404d80e70bde0312011c2650022029c0d080d71492008c5d04089828203ac045408387be04e203ac35f06ce061c0e7405d80d61f0201ec011115d001601e80048083063c4aa403d931604540644005807a00140d28096807f19f406384e309260de409e403d800a025c05b81ce80370c540a88a5b14ed001601e8097000a0102006c2eb01650016076803d12e621dc00d800d012e02b417a800511760abc02e80830bf201d4075868b03ee00fc16e831f015e1d02041c05d012e001445d869d06220abc43b82f5015a19f403a855d0d1607dc2db803f017a0b7411d84290e7a27fc3e3857718861ae203ac09701d60504061808b01ca073c044817280bb037c074819b12a900fe48d8195172a00bc4aa403d8762006e006801110ee08b44b9894901da03fc2718097015a013445782f5000a22ec157801b0bf203ac01e831f0ca219340f186210296281c0c887ab06c61d14560403d812e03ac04380e50822073c060827280371a74188894901fe138c09286b912aa1f2c07787750f3200f41a5831f00ea006c1b981cf007d00f64a4891b00322f12002c151007a06441b180a90009003604b8093003e025c006801100830134457400d81da025c0498011001225cc02088bb055e))) (q (q (ReplayFast.packedGroup 3 0x19bc00b8159137611fc22a89c4804f00c405a40258476009a002c031007a001401a823b007e00b40128bdd003500de0588031801600f40758044802f19bc33b801702c5000622f87f10cea19c42198149007600040d58162804b036c01b401b804a00c40d5801a806f033c01b4001819a0002020c0f3000100fe02b8000807b0284000403b83d6000201cc243000100b60168000806b01cc000402b848a0002014c89d0001009e1708000804b340c0004023846e0002010c1af0001007e1c48000803b0e2c000401b8b22000200cc56b0001005e2b48000801f084c000400b803a0002004c5d1000100161c280008007) (ReplayFast.packedGroup 2 0x29c0ca802f12aa0144020806106ee007c00e8199034e05243ad80290cf6268c07c855b006618840474007801203b40138061008e00940034009802203b4013804700d22892003c0310056004448d819501da083c6b480fb0172009c0308047015601a44b98007007a00dc004804f0042003c01c8955192e)) (q (ReplayFast.packedGroup 1 0xf400580010032008c00181a70036051400a40018012009c07680470022004c002802d001a0002002c02b006e00440768027008e0024002891b000e) (ReplayFast.packedGroup 0 0x1c600c401b801101da009c023800900c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478430 : (runProg 6 (evenMask 217) (s2478430,get4 s2478430 0) p2478430).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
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
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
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
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h22 h60 h64 h90 h92 h94 h120 h122 h123
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478430 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3928,(R u1 Z6 1),(R u1 Z6 1)⟩,Z948,(R u37 (R u7 Z1962 7) 37),(R u120 Z2780 120)⟩,⟨⟨(R u71 Z327 71),(R Z4002 u22 22),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1174 71),Z2223,(R u57 Z2954 57)⟩,⟨⟨Z547,(R Z4097 u60 60),Z547,Z547⟩,Z1488,Z2375,Z3385⟩,⟨Z771,Z1749,Z2568,Z3721⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3948,(R u1 Z42 1),(R u1 Z42 1)⟩,Z992,Z2055,Z2806⟩,⟨⟨(R u71 Z368 71),Z4039,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u120 Z1224 120),Z2256,(R u57 Z3123 57)⟩,⟨⟨Z605,Z4114,Z605,Z605⟩,Z1559,Z2409,Z3458⟩,⟨Z803,Z1814,Z2620,Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3966,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1051,Z2126,(R u120 Z2892 120)⟩,⟨⟨Z441,Z4056,Z441,Z441⟩,(R u121 Z1276 121),(R u101 Z2304 101),(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨⟨Z679,Z4132,Z679,Z679⟩,Z1595,Z2463,Z3577⟩,⟨(R u65 Z849 65),Z1867,Z2676,Z3866⟩⟩,⟨⟨⟨Z191,Z3984,Z191,Z191⟩,(R Z1123 u94 94),(R Z2169 u122 122),(R u57 Z2921 57)⟩,⟨⟨Z496,Z4074,Z496,Z496⟩,Z1367,Z2346,(R u64 Z3268 64)⟩,⟨⟨(R u7 Z720 7),Z4151,(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R (R Z1655 u92 92) u94 94) u128 128),(R u57 Z2497 57),Z3658⟩,⟨(R u90 Z904 90),(R u101 (R Z1904 u69 69) 101),Z2697,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3934 u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,Z964,(R u101 (R u71 Z1988 71) 101),Z2786⟩,⟨⟨(R u71 Z332 71),(R Z4008 u22 22),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1199,Z2228,(R u57 Z3013 57)⟩,⟨⟨Z570,Z4101,Z570,Z570⟩,(R Z1497 u94 94),Z2379,Z3425⟩,⟨Z782,Z1755,Z2583,Z3750⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3952,(R u65 Z66 65),(R u65 Z66 65)⟩,Z999,Z2064,(R u120 Z2834 120)⟩,⟨⟨Z387,Z4043,Z387,Z387⟩,(R u120 Z1228 120),Z2261,(R u121 Z3137 121)⟩,⟨⟨Z628,Z4118,Z628,Z628⟩,Z1566,Z2418,Z3509⟩,⟨Z807,Z1839,(R Z2641 u123 123),Z3791⟩⟩,⟨⟨⟨Z155,Z3970,Z155,Z155⟩,Z1058,Z2140,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z455,Z4060,Z455,Z455⟩,(R u90 Z1322 90),(R u101 Z2316 101),(R u64 Z3219 64)⟩,⟨⟨Z689,(R Z4137 u60 60),Z689,Z689⟩,Z1603,Z2470,Z3591⟩,⟨Z859,(R u37 Z1879 37),Z2681,Z3875⟩⟩,⟨⟨⟨Z288,Z3988,Z288,Z288⟩,(R Z1127 u94 94),Z2193,(R u57 Z2927 57)⟩,⟨⟨Z503,Z4080,Z503,Z503⟩,(R (R Z1390 u92 92) u123 123),Z2358,Z3321⟩,⟨⟨(R u71 Z740 71),Z4156,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2519 121),Z3666⟩,⟨(R u90 Z908 90),(R u37 Z1910 37),(R u37 Z2719 37),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3938,(R u65 Z25 65),(R u65 Z25 65)⟩,Z971,Z2011,(R u120 Z2792 120)⟩,⟨⟨(R u7 Z337 7),(R Z4012 u22 22),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u120 Z1212 120),Z2236,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z576,Z4105,Z576,Z576⟩,Z1510,Z2383,Z3434⟩,⟨Z790,Z1762,(R Z2592 u122 122),Z3760⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3957 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1018 u92 92),(R u121 Z2093 121),(R u120 Z2841 120)⟩,⟨⟨(R u65 Z418 65),Z4048,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u57 Z1250 57),Z2267,(R u121 Z3144 121)⟩,⟨⟨Z644,Z4122,Z644,Z644⟩,Z1583,Z2432,Z3524⟩,⟨Z811,Z1845,(R Z2646 u123 123),Z3824⟩⟩,⟨⟨⟨Z161,Z3974,Z161,Z161⟩,(R Z1072 u69 69),Z2147,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u90 Z478 90),Z4066,(R u90 Z478 90),(R u90 Z478 90)⟩,(R (R (R u90 Z1339 90) u94 94) u122 122),Z2325,Z3253⟩,⟨⟨Z700,Z4141,Z700,Z700⟩,(R u64 Z1610 64),(R Z2482 u128 128),Z3616⟩,⟨Z891,(R u101 Z1890 101),(R u120 Z2686 120),Z3881⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3992,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1145 7),Z2200,(R u121 Z2940 121)⟩,⟨⟨Z531,Z4087,Z531,Z531⟩,Z1399,Z2366,Z3335⟩,⟨⟨(R u71 Z748 71),Z4161,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u101 (R u65 Z1698 65) 101),(R u121 Z2532 121),Z3707⟩,⟨Z917,(R u101 Z1934 101),(R u101 Z2738 101),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3943,(R u65 Z33 65),(R u65 Z33 65)⟩,Z980,(R u120 Z2049 120),Z2796⟩,⟨⟨(R u71 Z364 71),Z4034,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1219,Z2251,Z3105⟩,⟨⟨(R Z593 u92 92),Z4109,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1555,Z2394,Z3446⟩,⟨Z798,Z1787,Z2616,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3961 u22 22),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1023,(R u121 Z2106 121),(R u120 Z2886 120)⟩,⟨⟨(R u65 Z427 65),Z4052,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u121 (R u90 Z1268 90) 121),Z2273,Z3183⟩,⟨⟨Z652,Z4128,Z652,Z652⟩,Z1588,(R u64 Z2438 64),Z3550⟩,⟨(R u65 Z840 65),Z1854,Z2657,Z3839⟩⟩,⟨⟨⟨Z186,Z3979,Z186,Z186⟩,Z1109,(R Z2164 u122 122),(R u57 Z2917 57)⟩,⟨⟨(R u90 Z485 90),Z4070,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1363,Z2340,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R Z704 u94 94),Z4146,(R Z704 u94 94),(R Z704 u94 94)⟩,(R u64 Z1626 64),(R Z2487 u128 128),Z3645⟩,⟨Z897,(R u101 Z1896 101),(R u120 Z2690 120),Z3899⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3997,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1167 71),(R Z2219 u123 123),(R u121 Z2944 121)⟩,⟨⟨Z540,Z4091,Z540,Z540⟩,Z1447,Z2370,Z3373⟩,⟨Z759,Z1726,Z2563,Z3713⟩,⟨Z932,(R u101 Z1939 101),Z2753,Z3924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3929,(R u1 Z10 1),(R u1 Z10 1)⟩,Z950,(R u37 (R u7 Z1971 7) 37),(R u120 Z2781 120)⟩,⟨⟨(R u71 Z328 71),(R Z4004 u22 22),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1175 71),Z2224,(R u57 Z3010 57)⟩,⟨⟨Z549,(R Z4098 u60 60),Z549,Z549⟩,(R Z1494 u94 94),Z2376,Z3386⟩,⟨Z775,Z1750,Z2571,Z3722⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3949,(R u65 Z63 65),(R u65 Z63 65)⟩,Z994,(R u120 Z2056 120),Z2819⟩,⟨⟨(R u71 Z369 71),Z4040,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1225,Z2257,(R u57 Z3124 57)⟩,⟨⟨Z609,Z4115,Z609,Z609⟩,Z1560,Z2411,Z3469⟩,⟨Z804,Z1817,Z2621,Z3786⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3967,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1053,Z2135,(R u120 Z2895 120)⟩,⟨⟨Z444,Z4057,Z444,Z444⟩,(R u121 Z1277 121),(R u101 Z2307 101),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z683,Z4133,Z683,Z683⟩,Z1597,Z2465,Z3578⟩,⟨(R u65 Z851 65),Z1869,(R u120 Z2678 120),Z3868⟩⟩,⟨⟨⟨Z247,Z3985,Z247,Z247⟩,(R Z1124 u94 94),Z2170,(R u57 Z2922 57)⟩,⟨⟨Z497,(R Z4076 u60 60),Z497,Z497⟩,Z1379,Z2348,(R u64 Z3274 64)⟩,⟨⟨(R u7 Z722 7),Z4152,(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R Z1656 u94 94) u128 128),(R u57 Z2499 57),Z3660⟩,⟨(R u90 Z905 90),Z1905,(R u37 Z2703 37),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3935,(R u65 Z21 65),(R u65 Z21 65)⟩,Z966,(R u101 (R u71 Z1997 71) 101),Z2788⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4009 u22 22),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R Z1205 u22 22) u56 56),Z2230,(R u57 Z3014 57)⟩,⟨⟨Z571,Z4102,Z571,Z571⟩,(R Z1498 u94 94),Z2380,Z3427⟩,⟨Z785,Z1758,(R Z2588 u122 122),Z3752⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3953,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1000,(R u57 Z2067 57),(R u120 Z2836 120)⟩,⟨⟨(R u1 Z398 1),Z4044,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1229,Z2263,(R u121 Z3138 121)⟩,⟨⟨Z631,Z4119,Z631,Z631⟩,Z1580,Z2420,Z3510⟩,⟨Z808,Z1842,(R Z2642 u123 123),Z3792⟩⟩,⟨⟨⟨Z156,Z3971,Z156,Z156⟩,Z1060,Z2141,(R u120 Z2908 120)⟩,⟨⟨(R u90 Z469 90),(R Z4062 u60 60),(R u90 Z469 90),(R u90 Z469 90)⟩,(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),(R u101 Z2317 101),Z3237⟩,⟨⟨Z691,Z4138,Z691,Z691⟩,Z1604,Z2474,Z3593⟩,⟨Z864,(R u37 Z1880 37),Z2682,Z3876⟩⟩,⟨⟨⟨Z290,Z3989,Z290,Z290⟩,(R Z1128 u94 94),Z2194,(R u57 Z2928 57)⟩,⟨⟨Z519,Z4084,Z519,Z519⟩,(R (R Z1391 u92 92) u123 123),Z2359,Z3322⟩,⟨⟨(R u71 Z742 71),Z4157,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u37 (R u1 Z1677 1) 37),(R u121 Z2523 121),Z3668⟩,⟨Z909,(R u37 Z1915 37),(R u101 Z2729 101),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3939,(R u65 Z26 65),(R u65 Z26 65)⟩,Z973,(R Z2034 u56 56),(R u120 Z2793 120)⟩,⟨⟨(R u7 Z340 7),(R (R Z4014 u22 22) u60 60),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1213,Z2238,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z581,Z4106,Z581,Z581⟩,Z1516,Z2385,Z3436⟩,⟨Z794,Z1763,(R Z2593 u122 122),Z3763⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3958,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1019,(R u121 Z2096 121),Z2843⟩,⟨⟨(R u65 Z421 65),Z4049,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u57 Z1251 57),Z2268,(R u121 Z3149 121)⟩,⟨⟨(R Z646 u69 69),Z4123,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1584,Z2434,Z3525⟩,⟨(R u1 Z817 1),Z1846,Z2647,Z3830⟩⟩,⟨⟨⟨Z181,Z3975,Z181,Z181⟩,(R Z1075 u69 69),Z2150,(R u57 Z2914 57)⟩,⟨⟨(R u90 Z480 90),Z4067,(R u90 Z480 90),(R u90 Z480 90)⟩,(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122),Z2329,Z3257⟩,⟨⟨(R Z701 u94 94),Z4142,(R Z701 u94 94),(R Z701 u94 94)⟩,(R u64 Z1613 64),(R Z2484 u128 128),Z3619⟩,⟨(R u90 Z892 90),(R u101 Z1891 101),Z2687,Z3883⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3993,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1161 71),Z2201,(R u121 Z2941 121)⟩,⟨⟨Z532,Z4088,Z532,Z532⟩,Z1400,Z2367,Z3337⟩,⟨⟨(R u71 Z749 71),(R Z4165 u60 60),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u101 (R u65 Z1703 65) 101),Z2537,Z3708⟩,⟨Z919,(R u101 Z1936 101),(R u101 Z2742 101),Z3921⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3944,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z982,(R u120 Z2051 120),Z2797⟩,⟨⟨(R u71 Z365 71),Z4035,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u120 Z1221 120),Z2252,(R u57 Z3106 57)⟩,⟨⟨(R Z597 u92 92),(R Z4111 u60 60),(R Z597 u92 92),(R Z597 u92 92)⟩,Z1556,Z2404,Z3451⟩,⟨Z799,Z1788,Z2617,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3963,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1038,(R u121 Z2109 121),(R u120 Z2888 120)⟩,⟨⟨(R u65 Z431 65),Z4053,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u121 (R u90 Z1270 90) 121),(R u37 Z2278 37),Z3192⟩,⟨⟨Z653,Z4129,Z653,Z653⟩,Z1589,(R u64 Z2443 64),Z3572⟩,⟨(R u65 Z843 65),Z1858,Z2663,Z3841⟩⟩,⟨⟨⟨Z188,(R Z3980 u22 22),Z188,Z188⟩,Z1114,(R Z2166 u122 122),(R u57 Z2918 57)⟩,⟨⟨(R u90 Z486 90),Z4071,(R u90 Z486 90),(R u90 Z486 90)⟩,Z1364,Z2341,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u7 Z714 7),Z4147,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1627,Z2488,Z3652⟩,⟨(R u90 Z899 90),(R u101 Z1898 101),(R u120 Z2691 120),Z3900⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3998,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1169 71),(R Z2220 u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z541,Z4092,Z541,Z541⟩,Z1469,Z2371,Z3375⟩,⟨Z764,Z1727,Z2565,Z3715⟩,⟨Z935,(R u101 Z1940 101),Z2758,Z3925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3930,(R u1 Z15 1),(R u1 Z15 1)⟩,Z958,(R u37 (R u7 Z1973 7) 37),(R u120 Z2783 120)⟩,⟨⟨(R u71 Z330 71),(R Z4005 u22 22),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1182,Z2225,(R u57 Z3011 57)⟩,⟨⟨Z568,Z4099,Z568,Z568⟩,(R Z1495 u94 94),Z2377,Z3388⟩,⟨Z776,Z1752,Z2573,Z3724⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3950,(R u65 Z64 65),(R u65 Z64 65)⟩,Z995,(R u120 Z2057 120),(R Z2830 u56 56)⟩,⟨⟨(R u71 Z370 71),Z4041,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u120 Z1226 120),Z2259,(R u121 Z3132 121)⟩,⟨⟨(R Z621 u5 5),Z4116,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1564,Z2414,Z3483⟩,⟨Z805,Z1818,Z2624,Z3787⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3968,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1054,Z2138,(R u120 Z2898 120)⟩,⟨⟨Z451,Z4058,Z451,Z451⟩,(R u121 Z1279 121),(R u101 Z2310 101),(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨⟨Z685,Z4134,Z685,Z685⟩,Z1598,Z2466,Z3579⟩,⟨(R u65 Z853 65),Z1870,(R u120 Z2679 120),Z3873⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z3986,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,Z1125,Z2191,(R u57 Z2923 57)⟩,⟨⟨Z499,Z4077,Z499,Z499⟩,(R Z1388 u92 92),Z2349,(R u64 Z3280 64)⟩,⟨⟨(R u71 Z736 71),Z4153,(R u71 Z736 71),(R u71 Z736 71)⟩,(R (R Z1657 u92 92) u128 128),(R u57 Z2503 57),Z3663⟩,⟨Z906,(R u37 Z1908 37),(R u37 Z2710 37),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3936,(R u65 Z22 65),(R u65 Z22 65)⟩,Z969,(R u101 (R u71 Z1999 71) 101),(R u120 Z2790 120)⟩,⟨⟨Z334,(R Z4010 u22 22),Z334,Z334⟩,(R (R Z1206 u22 22) u56 56),Z2232,(R u57 Z3015 57)⟩,⟨⟨Z572,Z4103,Z572,Z572⟩,Z1503,Z2381,Z3432⟩,⟨Z787,Z1760,(R Z2589 u122 122),Z3754⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3954,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1006,(R u57 Z2070 57),(R u120 Z2837 120)⟩,⟨⟨Z410,Z4045,Z410,Z410⟩,Z1235,Z2265,(R u121 Z3142 121)⟩,⟨⟨Z635,Z4120,Z635,Z635⟩,Z1581,Z2427,Z3512⟩,⟨Z809,Z1843,(R Z2644 u123 123),Z3816⟩⟩,⟨⟨⟨Z158,Z3972,Z158,Z158⟩,Z1067,Z2142,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u90 Z472 90),Z4063,(R u90 Z472 90),(R u90 Z472 90)⟩,(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122),(R u101 Z2320 101),Z3251⟩,⟨⟨Z693,Z4139,Z693,Z693⟩,Z1605,Z2476,Z3614⟩,⟨Z868,(R u37 (R Z1888 u5 5) 37),(R u120 Z2684 120),Z3879⟩⟩,⟨⟨⟨Z293,Z3990,Z293,Z293⟩,(R u7 Z1132 7),Z2195,(R u57 Z2929 57)⟩,⟨⟨Z522,Z4085,Z522,Z522⟩,(R (R Z1392 u92 92) u123 123),Z2361,Z3324⟩,⟨⟨(R u71 Z745 71),(R Z4159 u60 60),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u37 (R u1 Z1678 1) 37),(R u121 Z2525 121),Z3670⟩,⟨(R u90 Z910 90),(R u101 Z1932 101),(R u101 Z2732 101),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3940,(R u65 Z31 65),(R u65 Z31 65)⟩,Z976,(R Z2035 u56 56),(R u120 Z2794 120)⟩,⟨⟨(R u71 Z362 71),(R Z4015 u22 22),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u120 Z1215 120),Z2241,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z583,Z4107,Z583,Z583⟩,Z1553,Z2388,Z3437⟩,⟨Z795,Z1765,Z2594,Z3775⟩⟩,⟨⟨⟨Z88,Z3959,Z88,Z88⟩,(R Z1020 u92 92),(R u121 Z2100 121),Z2850⟩,⟨⟨(R u65 Z422 65),Z4050,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u57 Z1253 57),Z2269,(R u121 Z3150 121)⟩,⟨⟨(R Z647 u69 69),(R Z4126 u60 60),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1585,Z2435,Z3545⟩,⟨(R u1 Z830 1),Z1849,Z2650,Z3833⟩⟩,⟨⟨⟨Z183,(R Z3977 u60 60),Z183,Z183⟩,Z1103,Z2154,(R u57 Z2915 57)⟩,⟨⟨(R u90 Z482 90),Z4068,(R u90 Z482 90),(R u90 Z482 90)⟩,Z1341,Z2330,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R Z702 u94 94),(R Z4144 u60 60),(R Z702 u94 94),(R Z702 u94 94)⟩,(R u64 Z1615 64),(R Z2485 u128 128),Z3620⟩,⟨Z894,(R u101 Z1892 101),Z2688,Z3896⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3994,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1163 71),Z2203,(R u121 Z2942 121)⟩,⟨⟨Z535,Z4089,Z535,Z535⟩,Z1402,Z2368,Z3339⟩,⟨⟨(R u71 Z751 71),(R Z4166 u60 60),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u101 (R u65 Z1704 65) 101),Z2541,Z3710⟩,⟨Z922,(R u101 Z1937 101),(R u101 Z2745 101),Z3922⟩⟩⟩,⟨⟨⟨⟨Z35,Z3945,Z35,Z35⟩,Z989,(R u120 Z2053 120),Z2798⟩,⟨⟨(R u71 Z366 71),Z4037,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1222,Z2254,(R u57 Z3112 57)⟩,⟨⟨Z599,Z4112,Z599,Z599⟩,Z1557,Z2406,Z3452⟩,⟨Z800,Z1799,Z2618,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3964,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1046 u5 5) u22 22),Z2112,(R u120 Z2889 120)⟩,⟨⟨Z436,Z4054,Z436,Z436⟩,(R u121 (R u90 Z1271 90) 121),(R u37 Z2291 37),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z675,Z4130,Z675,Z675⟩,Z1592,(R u64 Z2455 64),Z3574⟩,⟨(R u65 Z845 65),Z1865,(R u120 Z2674 120),Z3854⟩⟩,⟨⟨⟨Z189,Z3982,Z189,Z189⟩,Z1115,(R Z2167 u122 122),(R u57 Z2919 57)⟩,⟨⟨Z488,Z4072,Z488,Z488⟩,Z1365,Z2342,(R Z3263 u123 123)⟩,⟨⟨(R u7 Z716 7),Z4148,(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R Z1653 u92 92) u94 94),(R u57 Z2490 57),Z3653⟩,⟨(R u90 Z901 90),(R u101 Z1899 101),(R u120 Z2692 120),(R Z3902 u22 22)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4000 u22 22),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1171 71),(R Z2221 u123 123),(R u57 Z2951 57)⟩,⟨⟨Z544,Z4093,Z544,Z544⟩,Z1470,Z2372,Z3382⟩,⟨Z769,Z1729,Z2566,Z3716⟩,⟨Z945,(R u101 Z1941 101),Z2770,Z3926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3933 u60 60),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z961,(R u37 (R u7 Z1974 7) 37),Z2784⟩,⟨⟨(R u71 Z331 71),(R Z4007 u22 22),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1187,Z2227,(R u57 Z3012 57)⟩,⟨⟨Z569,Z4100,Z569,Z569⟩,(R Z1496 u94 94),Z2378,Z3401⟩,⟨Z777,Z1753,Z2580,Z3733⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3951,(R u65 Z65 65),(R u65 Z65 65)⟩,Z996,Z2059,(R u120 Z2833 120)⟩,⟨⟨Z386,Z4042,Z386,Z386⟩,(R u120 Z1227 120),Z2260,(R u121 Z3136 121)⟩,⟨⟨Z626,Z4117,Z626,Z626⟩,Z1565,Z2415,Z3508⟩,⟨Z806,Z1828,Z2627,Z3789⟩⟩,⟨⟨⟨Z141,Z3969,Z141,Z141⟩,Z1056,Z2139,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z453,Z4059,Z453,Z453⟩,(R u121 Z1280 121),(R u101 Z2311 101),Z3211⟩,⟨⟨Z687,Z4135,Z687,Z687⟩,Z1600,Z2468,Z3589⟩,⟨(R u65 Z856 65),(R u37 Z1873 37),(R u120 Z2680 120),Z3874⟩⟩,⟨⟨⟨Z287,Z3987,Z287,Z287⟩,(R Z1126 u94 94),Z2192,(R u57 Z2926 57)⟩,⟨⟨Z500,Z4078,Z500,Z500⟩,(R (R Z1389 u92 92) u123 123),Z2356,Z3319⟩,⟨⟨(R u71 Z739 71),(R Z4155 u60 60),(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R (R Z1658 u92 92) u94 94) u128 128),(R u121 Z2516 121),Z3665⟩,⟨(R u90 Z907 90),(R u37 Z1909 37),(R u37 Z2716 37),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3937,(R u65 Z23 65),(R u65 Z23 65)⟩,Z970,(R u101 (R u71 Z2000 71) 101),(R u120 Z2791 120)⟩,⟨⟨(R u7 Z335 7),(R Z4011 u22 22),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1210,Z2234,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z573,Z4104,Z573,Z573⟩,Z1504,Z2382,Z3433⟩,⟨Z788,Z1761,(R Z2591 u122 122),Z3756⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3955,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1017 u92 92),(R u57 Z2074 57),(R u120 Z2839 120)⟩,⟨⟨(R u65 Z415 65),(R Z4047 u60 60),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u57 Z1248 57),Z2266,(R u121 Z3143 121)⟩,⟨⟨Z637,Z4121,Z637,Z637⟩,Z1582,Z2430,Z3515⟩,⟨Z810,Z1844,(R Z2645 u123 123),Z3823⟩⟩,⟨⟨⟨Z159,Z3973,Z159,Z159⟩,(R Z1070 u69 69),Z2143,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R u90 Z476 90),Z4064,(R u90 Z476 90),(R u90 Z476 90)⟩,(R (R (R u90 Z1338 90) u92 92) u122 122),(R u101 Z2322 101),Z3252⟩,⟨⟨(R Z699 u94 94),Z4140,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1606,Z2479,Z3615⟩,⟨Z880,(R u101 Z1889 101),(R u120 Z2685 120),Z3880⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3991,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u7 Z1141 7),Z2197,(R u121 Z2939 121)⟩,⟨⟨Z525,Z4086,Z525,Z525⟩,(R Z1393 u123 123),Z2365,Z3328⟩,⟨⟨(R u71 Z746 71),Z4160,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u101 (R u65 Z1692 65) 101),(R u121 Z2529 121),Z3689⟩,⟨Z913,(R u101 Z1933 101),(R u101 Z2736 101),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3941 u22 22),(R u65 Z32 65),(R u65 Z32 65)⟩,Z979,Z2048,(R u120 Z2795 120)⟩,⟨⟨(R u71 Z363 71),(R Z4016 u22 22),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u120 Z1217 120),Z2250,(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z585,Z4108,Z585,Z585⟩,Z1554,Z2389,Z3439⟩,⟨Z796,Z1773,Z2615,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3960,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1022 u92 92),(R u121 Z2102 121),Z2858⟩,⟨⟨(R u65 Z424 65),Z4051,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 (R u90 Z1265 90) 121),Z2271,Z3158⟩,⟨⟨(R Z651 u69 69),(R Z4127 u60 60),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1586,Z2437,Z3547⟩,⟨Z833,Z1852,Z2651,Z3835⟩⟩,⟨⟨⟨Z184,Z3978,Z184,Z184⟩,Z1108,Z2156,(R u57 Z2916 57)⟩,⟨⟨(R u90 Z483 90),Z4069,(R u90 Z483 90),(R u90 Z483 90)⟩,Z1362,Z2335,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R Z703 u94 94),Z4145,(R Z703 u94 94),(R Z703 u94 94)⟩,(R u64 Z1616 64),(R Z2486 u128 128),Z3644⟩,⟨(R u90 Z895 90),(R u101 Z1895 101),Z2689,Z3898⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3996 u60 60),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1165 71),(R Z2217 u123 123),(R u121 Z2943 121)⟩,⟨⟨Z538,Z4090,Z538,Z538⟩,Z1411,Z2369,Z3372⟩,⟨⟨Z758,Z4167,Z758,Z758⟩,Z1712,Z2562,Z3712⟩,⟨Z926,(R u101 Z1938 101),Z2748,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3947,(R u1 Z36 1),(R u1 Z36 1)⟩,Z991,(R u120 Z2054 120),Z2799⟩,⟨⟨(R u71 Z367 71),Z4038,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u120 Z1223 120),Z2255,(R u57 Z3118 57)⟩,⟨⟨Z602,Z4113,Z602,Z602⟩,Z1558,Z2407,Z3454⟩,⟨Z801,Z1813,Z2619,Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3965,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1050,Z2117,(R u120 Z2891 120)⟩,⟨⟨Z440,Z4055,Z440,Z440⟩,(R u121 Z1274 121),Z2299,(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨⟨Z678,Z4131,Z678,Z678⟩,Z1594,Z2457,Z3575⟩,⟨(R u65 Z847 65),Z1866,Z2675,Z3861⟩⟩,⟨⟨⟨Z190,Z3983,Z190,Z190⟩,Z1118,(R Z2168 u122 122),(R u57 Z2920 57)⟩,⟨⟨Z493,Z4073,Z493,Z493⟩,Z1366,Z2345,(R u64 Z3267 64)⟩,⟨⟨(R u7 Z719 7),(R Z4150 u60 60),(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),(R u57 Z2493 57),Z3656⟩,⟨Z902,(R u101 Z1901 101),Z2693,Z3905⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z4001 u22 22),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1172 71),(R Z2222 u123 123),(R u57 Z2952 57)⟩,⟨⟨Z546,Z4094,Z546,Z546⟩,Z1487,Z2374,Z3384⟩,⟨Z770,Z1732,Z2567,Z3718⟩,⟨Z947,Z1957,(R (R Z2777 u22 22) u56 56),Z3927⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478430 ok2478430)
