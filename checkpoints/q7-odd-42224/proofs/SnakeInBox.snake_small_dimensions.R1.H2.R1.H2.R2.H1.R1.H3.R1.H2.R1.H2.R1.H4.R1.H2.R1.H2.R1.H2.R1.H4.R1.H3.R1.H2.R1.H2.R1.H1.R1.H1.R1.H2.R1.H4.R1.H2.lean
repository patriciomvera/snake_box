import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2478241 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 13087719478) (lf 155653) (lf 155653)) (lf 102815948431523) (lf 6510272597) (lf 1007707)) (node (node (lf 1695919) (lf 125358553464916) (lf 1695919) (lf 1695919)) (lf 11437512780695877238806) (lf 6376087583) (lf 3326247)) (node (lf 102815008792731) (lf 565315) (lf 7047274597) (lf 3359083)) (node (lf 11476983971) (lf 6241787981) (lf 131407411994799) (lf 85772107743256))) (node (node (node (lf 4630585349) (lf 116560715481146) (lf 4630585349) (lf 4630585349)) (lf 1062946280693907596) (lf 8120967241) (lf 140754468831452)) (node (node (lf 14027202705) (lf 136354877866086) (lf 14027202705) (lf 14027202705)) (lf 101717107875993) (lf 141302345490641) (lf 3522875)) (node (lf 10805813389) (lf 112713432342661) (lf 8121032745) (lf 3424633)) (node (lf 11611218085) (lf 1712335) (lf 1007715) (lf 138548666662936))) (node (node (node (lf 1122313) (lf 15302418532) (lf 1122313) (lf 1122313)) (lf 3288703017) (lf 14698569883) (lf 3326211)) (node (lf 1745049) (lf 483373) (lf 15504007331) (lf 3342663)) (node (lf 14966579355) (lf 8486466157489704943750) (lf 7315742763) (lf 3506559)) (node (lf 56628540137507) (lf 5839167571) (lf 1728691) (lf 138548935098396))) (node (node (node (lf 95118293082253) (lf 14227767375) (lf 95118293082253) (lf 95118293082253)) (lf 1499315) (lf 139103322218709) (lf 3211543)) (node (lf 118209782145171) (lf 34638576148511) (lf 1062977070777794724) (lf 3211615)) (node (lf 87046200935750735069642768) (lf 876623) (lf 130307900350637) (lf 13422878792)) (node (lf 10920940892388331929636) (lf 120960574963908) (lf 16577650871) (lf 100067101294636)))) (node (node (node (node (lf 1106053) (lf 116560447045686) (lf 1106053) (lf 1106053)) (lf 129205167022243) (lf 6510272585) (lf 16980598971)) (node (node (lf 5435957261) (lf 123159664394326) (lf 5435957261) (lf 5435957261)) (lf 101717107859607) (lf 123710025195679) (lf 3457321)) (node (lf 120409073901723) (lf 1630403) (lf 8121032807) (lf 3408241)) (node (lf 55528088969251) (lf 14832771277) (lf 7449976881) (lf 102264782405656))) (node (node (node (lf 1155205) (lf 126456320278586) (lf 1155205) (lf 1155205)) (lf 11879702699) (lf 12691900407449786056728) (lf 1720442135784439870)) (node (lf 1269907) (lf 16711622825) (lf 1153045214564941984) (lf 3350935)) (node (lf 1302559) (lf 125908377247941) (lf 128108608659657) (lf 3187075)) (node (lf 15369314469) (lf 1712209) (lf 811059) (lf 102265050841116))) (node (node (node (lf 22541666230281) (lf 16644595832) (lf 22541666230281) (lf 22541666230281)) (lf 401449) (lf 68725718605909) (lf 3547567)) (node (lf 954848893111255172) (lf 368669) (lf 59930162520133) (lf 3244363)) (node (lf 8191210140627843104918) (lf 4899512329) (lf 15906726059) (lf 10469212167)) (node (lf 96218610196643) (lf 14698586323) (lf 8121147495) (lf 11274838056))) (node (node (node (lf 647185) (lf 15033172047) (lf 647185) (lf 647185)) (lf 12550856883) (lf 139103322218653) (lf 3375385)) (node (lf 1253401) (lf 4228309039) (lf 108203214755541699262988326) (lf 3342687)) (node (lf 123705863938201) (lf 1695949) (lf 130307497500845) (lf 14362001415)) (node (lf 101716705222823) (lf 52232641470487) (lf 141303956299961) (lf 109962706092076)))) (node (node (node (node (lf 1204359) (lf 126456051843126) (lf 1204359) (lf 1204359)) (lf 7315234853) (lf 5839069209) (lf 1711436586065690716)) (node (node (lf 5436088337) (lf 138552827412566) (lf 5436088337) (lf 5436088337)) (lf 9076653869361651925158) (lf 6510338129) (lf 3309867)) (node (lf 981886983952621714) (lf 55530505183301) (lf 66527500754985) (lf 3539313)) (node (lf 55528357404677) (lf 13758931085) (lf 1657385143260479568) (lf 10201194520))) (node (node (node (lf 73735) (lf 1695939) (lf 73735) (lf 73735)) (lf 11745452199) (lf 6376087579) (lf 17249042680)) (node (lf 1253523) (lf 1531963) (lf 1859683) (lf 3473729)) (node (lf 2080595991) (lf 8412670172895966150788) (lf 128108608430249) (lf 3416479)) (node (lf 125905692565637) (lf 6510223433) (lf 2023651) (lf 10469629980))) (node (node (node (lf 92918464454789) (lf 13893173320) (lf 92918464454789) (lf 92918464454789)) (lf 97318390276241) (lf 51132995575837) (lf 3162383)) (node (lf 47832447000599) (lf 1564735) (lf 13134568226422340206628) (lf 3211601)) (node (lf 6509830175) (lf 936859236700815496) (lf 1941613) (lf 11543085063)) (node (lf 127005875314855) (lf 14698569875) (lf 974903) (lf 13892911144))) (node (node (node (lf 1187975) (lf 15435874383) (lf 1187975) (lf 1187975)) (lf 12550824083) (lf 139103053652125) (lf 3391773)) (node (lf 1261025489527685128) (lf 105015844192430) (lf 127008828350631) (lf 3391845)) (node (lf 1008894837821505680) (lf 1794255) (lf 1135037413930401964) (lf 15301640199)) (node (lf 8560118005452542083208) (lf 118211661586583) (lf 140754200477880) (lf 117659287601196)))) (node (node (node (node (lf 1597603) (lf 13087752250) (lf 1597603) (lf 1597603)) (lf 130304007577765) (lf 6510256153) (lf 1153060609606910172)) (node (node (lf 10805715081) (lf 138553498501216) (lf 10805715081) (lf 10805715081)) (lf 9076653868811560468630) (lf 6510223393) (lf 3473719)) (node (lf 10478164982626875817996) (lf 55531042021381) (lf 66527500738633) (lf 3539315)) (node (lf 125905424130211) (lf 663631) (lf 1657384043480219696) (lf 123155503644696))) (node (node (node (lf 1122439) (lf 14362894422) (lf 1122439) (lf 1122439)) (lf 16040452263) (lf 14832853147) (lf 3195139)) (node (lf 10537345157) (lf 1126004372998078618) (lf 15504023779) (lf 3195205)) (node (lf 10805829783) (lf 98531217821735768159698950) (lf 136904835670185) (lf 3383707)) (node (lf 30239321546787) (lf 123709085556937) (lf 2056403) (lf 123155772080156))) (node (node (node (lf 6198790635083801870468) (lf 125357748158536) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3691405347) (lf 123709890977949) (lf 3293455)) (node (lf 118207768879251) (lf 4228309023) (lf 1062977070778040516) (lf 3473749)) (node (lf 2214797329) (lf 1044949476249731208) (lf 7315693613) (lf 12482723847)) (node (lf 8486285992611741450374) (lf 1531274456545771588) (lf 16712130775) (lf 125355600674856))) (node (node (node (lf 1302663) (lf 16912449615) (lf 1302663) (lf 1302663)) (lf 1499191) (lf 6510338139) (lf 3227941)) (node (lf 12416393353) (lf 516145) (lf 9076843046387410583718) (lf 3408231)) (node (lf 2885984291) (lf 1925339) (lf 7449927727) (lf 16643981319)) (node (lf 10994736874783114616866) (lf 1108007568553951382) (lf 1024123) (lf 136350985551916))))) (node (node (node (node (node (lf 286739) (lf 109963377180726) (lf 286739) (lf 286739)) (lf 129204227498147) (lf 5839167561) (lf 1007675)) (node (node (lf 927837191354318982) (lf 126458065109076) (lf 927837191354318982) (lf 927837191354318982)) (lf 11437512784544503480342) (lf 6376054815) (lf 3375401)) (node (lf 102814874558611) (lf 581699) (lf 66527500755045) (lf 3309933)) (node (lf 15235113123) (lf 7315529805) (lf 131407344681134) (lf 92369177608216))) (node (node (node (lf 4630814725) (lf 117660227125306) (lf 4630814725) (lf 4630814725)) (lf 1062944631225090188) (lf 6510157849) (lf 8255299679)) (node (node (lf 1204243) (lf 138553901154406) (lf 1204243) (lf 1204243)) (lf 136901614297257) (lf 141302345490593) (lf 3244349)) (node (lf 14832378013) (lf 125908377215173) (lf 7047028777) (lf 3449251)) (node (lf 95119098552453) (lf 1695943) (lf 1007699) (lf 92369446043676))) (node (node (node (lf 22541129293829) (lf 15435874371) (lf 22541129293829) (lf 22541129293829)) (lf 3288703017) (lf 16846119067) (lf 3350935)) (node (lf 1286277) (lf 483357) (lf 15772442787) (lf 3490121)) (node (lf 12819095703) (lf 1646665) (lf 109412288176133265261609002) (lf 3539327)) (node (lf 56628540203047) (lf 6107603027) (lf 1126035161941164210) (lf 94569274638376))) (node (node (node (lf 112711552966797) (lf 14228774996) (lf 112711552966797) (lf 112711552966797)) (lf 1532083) (lf 123709890928797) (lf 3227927)) (node (lf 118209782210711) (lf 4228341815) (lf 1892455) (lf 3244383)) (node (lf 88521357631641) (lf 745539) (lf 139104127639725) (lf 1695879)) (node (lf 10920940892388331929608) (lf 1761367) (lf 2039929) (lf 102266124582956)))) (node (node (node (node (lf 1204357) (lf 117659958689846) (lf 1204357) (lf 1204357)) (lf 1053937981860438178) (lf 8120967255) (lf 16846250171)) (node (node (lf 2214731785) (lf 125358687682646) (lf 2214731785) (lf 2214731785)) (lf 105015642742935) (lf 123710025162911) (lf 3506473)) (node (lf 120409073868947) (lf 1728707) (lf 7047274569) (lf 3441009)) (node (lf 55528357404707) (lf 15906513101) (lf 7449944145) (lf 10201096216))) (node (node (node (lf 13221601413) (lf 136351925076026) (lf 13221601413) (lf 13221601413)) (lf 11879702695) (lf 1794139) (lf 1720442135247568958)) (node (lf 1466515) (lf 16711622809) (lf 9445746397716005126304) (lf 3375425)) (node (lf 2214846487) (lf 125908377182341) (lf 128108608659625) (lf 3219847)) (node (lf 125905424130181) (lf 5436448841) (lf 679987) (lf 10469531676))) (node (node (node (lf 40134926082057) (lf 16912449603) (lf 40134926082057) (lf 40134926082057)) (lf 3288670225) (lf 51133398294557) (lf 3211529)) (node (lf 1237015) (lf 1024045) (lf 55531981545509) (lf 3260747)) (node (lf 1318945) (lf 99135754491495030974873608) (lf 16040943787) (lf 10470088732)) (node (lf 100616656707747) (lf 14295916691) (lf 8121147447) (lf 13087604776))) (node (node (node (lf 647199) (lf 15034081376) (lf 647199) (lf 647199)) (lf 12282388643) (lf 139103053717709) (lf 3473689)) (node (lf 2214797335) (lf 4228309023) (lf 128108608643271) (lf 3490145)) (node (lf 123705863938193) (lf 1679555) (lf 139104127393965) (lf 14362402902)) (node (lf 128105521160359) (lf 52232641372183) (lf 141303956185273) (lf 11543371820)))) (node (node (node (node (lf 1335431) (lf 136351656640566) (lf 1335431) (lf 1335431)) (lf 130304007577771) (lf 8120885273) (lf 141304224768237)) (node (node (lf 5436219409) (lf 125359358771296) (lf 5436219409) (lf 5436219409)) (lf 9076653869361651925142) (lf 6510338081) (lf 3359031)) (node (lf 1286173) (lf 55531042054213) (lf 8121032805) (lf 3359091)) (node (lf 10773348923200854310916) (lf 15906611405) (lf 1657385143260479536) (lf 13892780056))) (node (node (node (lf 188423) (lf 14227767363) (lf 188423) (lf 188423)) (lf 12819226795) (lf 104576584825608357357961242) (lf 17249042656)) (node (lf 14295441555) (lf 94905178124557991190806554) (lf 6913040483) (lf 3506497)) (node (lf 6375596059) (lf 1630279) (lf 136904835899593) (lf 3441021)) (node (lf 15369281669) (lf 5436416017) (lf 2023635) (lf 13892812828))) (node (node (node (lf 110510650499205) (lf 116561655005256) (lf 110510650499205) (lf 110510650499205)) (lf 97318457376912) (lf 105180088500219139439820828) (lf 3211535)) (node (lf 47832446984211) (lf 4228341815) (lf 13134550210374361710628) (lf 3244369)) (node (lf 2214830105) (lf 8560226109437932765320) (lf 7315742821) (lf 11543830572)) (node (lf 127005875298467) (lf 8043744303020015894674) (lf 7986798647) (lf 116559507521576))) (node (node (node (lf 1302673) (lf 15436734566) (lf 1302673) (lf 1302673)) (lf 1515699) (lf 8265136760400524181660) (lf 3522845)) (node (lf 10805780631) (lf 105015844192414) (lf 9076870068535266394310) (lf 3424613)) (node (lf 1008894837687255184) (lf 1925327) (lf 1957999) (lf 15301927012)) (node (lf 8560118009301034107016) (lf 122609976533143) (lf 136905708339384) (lf 123156845821996)))) (node (node (node (node (lf 873787397950718084) (lf 109963645616186) (lf 873787397950718084) (lf 873787397950718084)) (lf 130303739076749) (lf 8120868937) (lf 140754468946156)) (node (node (lf 11879456905) (lf 126459138850916) (lf 11879456905) (lf 11879456905)) (lf 12416639145) (lf 12986944728738600452128) (lf 3522871)) (node (lf 10805813403) (lf 97926090784102505085681668) (lf 66527500738601) (lf 3252619)) (node (lf 11611185315) (lf 647239) (lf 1007735) (lf 125354526933016))) (node (node (node (lf 1237127) (lf 15033172035) (lf 1237127) (lf 1237127)) (lf 16040583343) (lf 14967070931) (lf 3227907)) (node (lf 1286297) (lf 1126004372998013082) (lf 15772459235) (lf 3227973)) (node (lf 12819112095) (lf 127008023060679) (lf 1117020816129425576) (lf 3408255)) (node (lf 30239724216359) (lf 123709085524113) (lf 2056371) (lf 125354795368476))) (node (node (node (lf 1155085) (lf 126457259802696) (lf 1155085) (lf 1155085)) (lf 3691405331) (lf 139103053766869) (lf 3326223)) (node (lf 100615985504407) (lf 516151) (lf 1062977070778040484) (lf 3227993)) (node (lf 53328528744465) (lf 647245) (lf 8389501005) (lf 12483354682)) (node (lf 8486322024707362447494) (lf 14832804051) (lf 16712130743) (lf 126455112319016))) (node (node (node (lf 1433735) (lf 16913129596) (lf 1433735) (lf 1433735)) (lf 11437260579116744491030) (lf 6510338135) (lf 3211559)) (node (lf 828750302635278472) (lf 516129) (lf 9076870068535266164902) (lf 3424615)) (node (lf 11208532131) (lf 1053962173398220994) (lf 909359) (lf 16644104312)) (node (lf 96218878664867) (lf 1108003719927611542) (lf 8389615723) (lf 138550008840236))))) (node (node (node (node (node (lf 548883) (lf 12214460470) (lf 548883) (lf 548883)) (lf 129205167038635) (lf 8120885333) (lf 16980599019)) (node (node (lf 1187857) (lf 136353669906516) (lf 1187857) (lf 1187857)) (lf 105015777091751) (lf 105784551419033653416149022) (lf 3408169)) (node (lf 120409073885339) (lf 811075) (lf 57731273498697) (lf 3285391)) (node (lf 8338730055520019054755) (lf 5436448781) (lf 131407076245678) (lf 94568200896536))) (node (node (node (lf 1122437) (lf 123157785346106) (lf 1122437) (lf 1122437)) (lf 1062946280693858444) (lf 8120967193) (lf 1720442135784570974)) (node (node (lf 1812127763) (lf 138555109113976) (lf 1812127763) (lf 1812127763)) (lf 136901614297241) (lf 1153045214564942032) (lf 3277117)) (node (lf 14832345229) (lf 117111478853765) (lf 66527500509225) (lf 3473785)) (node (lf 125905692598437) (lf 1827023) (lf 1007667) (lf 94568469331996))) (node (node (node (lf 22541666164741) (lf 15436636262) (lf 22541666164741) (lf 22541666164741)) (lf 401453) (lf 9224371956933029675162) (lf 3449251)) (node (lf 1745053) (lf 1024059) (lf 8634112179769926238370) (lf 3162443)) (node (lf 14966579351) (lf 44535120453641) (lf 16040960235) (lf 10200743943)) (node (lf 88859811084653856798556166) (lf 5704933395) (lf 2023543) (lf 100066832859176))) (node (node (node (lf 918820095555379332) (lf 14362001487) (lf 918820095555379332) (lf 918820095555379332)) (lf 1466531) (lf 139103322218701) (lf 3277079)) (node (lf 6715326495144419672198) (lf 4228341807) (lf 108203214782563847118798918) (lf 3277151)) (node (lf 123705863954589) (lf 876635) (lf 139104127590605) (lf 14227767303)) (node (lf 10920940892388331913224) (lf 5839151175) (lf 206716307161192) (lf 11543273516)))) (node (node (node (node (lf 1335429) (lf 123157516910646) (lf 1335429) (lf 1335429)) (lf 1053944579064422562) (lf 6510272537) (lf 16846119099)) (node (node (lf 3288473609) (lf 126458199326806) (lf 3288473609) (lf 3288473609)) (lf 135802505322663) (lf 1008928926708908190) (lf 3522857)) (node (lf 981871590655615122) (lf 1859779) (lf 7047274537) (lf 3457393)) (node (lf 55528357437477) (lf 14832738501) (lf 7449747505) (lf 13087473688))) (node (node (node (lf 1351813) (lf 138550948364346) (lf 1351813) (lf 1351813)) (lf 12819243183) (lf 6376104027) (lf 1720439936224313406)) (node (lf 1728659) (lf 136901614182553) (lf 1153045214564843680) (lf 3408193)) (node (lf 4228128799) (lf 7822338331541218279556) (lf 136904835915977) (lf 3375485)) (node (lf 11611185285) (lf 6510223437) (lf 13651140118577370775602) (lf 13087506460))) (node (node (node (lf 79791760533807327459983364) (lf 16913031292) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 401425) (lf 53332555767837) (lf 3227913)) (node (lf 30238247673875) (lf 1024029) (lf 59930162274341) (lf 3342667)) (node (lf 2214846493) (lf 128106595147913) (lf 15772442795) (lf 11274616839)) (node (lf 127004935774371) (lf 14698602707) (lf 974951) (lf 109962437656616))) (node (node (node (lf 647215) (lf 15301640271) (lf 647215) (lf 647215)) (lf 12282388627) (lf 121510330736797) (lf 3522841)) (node (lf 1677910025) (lf 105015911309487) (lf 128108608643239) (lf 3514795)) (node (lf 725166411895472272) (lf 1794253) (lf 1135037413930598604) (lf 15033171975)) (node (lf 128105521225897) (lf 122609976631495) (lf 140754200477928) (lf 13892943916)))) (node (node (node (node (lf 1335443) (lf 138550679928886) (lf 1335443) (lf 1335443)) (lf 130303739125925) (lf 6510256201) (lf 141304224768221)) (node (node (lf 82209907429036952849055752) (lf 126458870415456) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 9076626847213796245654) (lf 53332689952801) (lf 3408183)) (node (lf 2214830107) (lf 55530236715013) (lf 7047258185) (lf 3391859)) (node (lf 95119098552483) (lf 14832738445) (lf 1657385143260282928) (lf 116558433779736))) (node (node (node (lf 319495) (lf 14228676692) (lf 319495) (lf 319495)) (lf 16040452267) (lf 14967087323) (lf 17249009888)) (node (lf 1286291) (lf 855786745484361882) (lf 7181475939) (lf 3522881)) (node (lf 6375596055) (lf 56630687899719) (lf 136904835899561) (lf 3539325)) (node (lf 8412490009117514285188) (lf 6510223377) (lf 2023603) (lf 116558702215196))) (node (node (node (lf 110511187370117) (lf 117661166649416) (lf 110511187370117) (lf 110511187370117)) (lf 1466419) (lf 123709890978005) (lf 3244303)) (node (lf 47832447049751) (lf 516155) (lf 13134568226422339960868) (lf 3342673)) (node (lf 2214830097) (lf 1044945627757707400) (lf 8389501029) (lf 12214255623)) (node (lf 127005875364007) (lf 1744981) (lf 7986667575) (lf 117659019165736))) (node (node (node (lf 1433745) (lf 16643981391) (lf 1433745) (lf 1433745)) (lf 1515685) (lf 9298154428528259072156) (lf 3359007)) (node (lf 10805780617) (lf 105015844126878) (lf 9076870068535266394278) (lf 3457381)) (node (lf 1335331) (lf 1794243) (lf 909419) (lf 15435874311)) (node (lf 1400875) (lf 1108007568553951430) (lf 140754200363192) (lf 125355869110316)))) (node (node (node (node (lf 1089541) (lf 12482895930) (lf 1089541) (lf 1089541)) (lf 792728653582860428) (lf 5704851481) (lf 140754468946140)) (node (node (lf 14026940553) (lf 136354743648356) (lf 14026940553) (lf 14026940553)) (lf 12416639129) (lf 123710025212113) (lf 3359035)) (node (lf 10537361549) (lf 117111747322053) (lf 57731139051561) (lf 3375481)) (node (lf 125905692565667) (lf 778319) (lf 974947) (lf 126454038577176))) (node (node (node (lf 1368199) (lf 15033983072) (lf 1368199) (lf 1368199)) (lf 1450033) (lf 16846151899) (lf 3252619)) (node (lf 1253509) (lf 1126002723126591642) (lf 15369789603) (lf 3162439)) (node (lf 10671579287) (lf 7896134315035445444742) (lf 1049465172316979368) (lf 3441023)) (node (lf 56628003282983) (lf 1008921229322190992) (lf 1859795) (lf 126454307012636))) (node (node (node (lf 15944059559941) (lf 136352864600136) (lf 15944059559941) (lf 15944059559941)) (lf 3959840803) (lf 139103053766813) (lf 3457297)) (node (lf 118208171548823) (lf 516143) (lf 1044961022799544484) (lf 3490139)) (node (lf 6509830169) (lf 745549) (lf 110016824868412175078228012) (lf 1105987)) (node (lf 1384489) (lf 14295916741) (lf 16577781975) (lf 136350717116456))) (node (node (node (lf 1433759) (lf 117661971955796) (lf 1433759) (lf 1433759)) (lf 11437512784544503578662) (lf 6510338079) (lf 3227943)) (node (lf 1269787) (lf 175926021586976) (lf 9076870067985174806694) (lf 3457383)) (node (lf 11476967587) (lf 1679437) (lf 7449960551) (lf 16912449543)) (node (lf 102816082665643) (lf 1108007568553853078) (lf 8389615707) (lf 102266795671606))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13893025846) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 102816082649251) (lf 5839167513) (lf 16980599003)) (node (node (lf 1140957193) (lf 138552693194836) (lf 1140957193) (lf 1140957193)) (lf 135802505339063) (lf 123710025195735) (lf 3424553)) (node (lf 102815008776339) (lf 1614019) (lf 57731273498665) (lf 3375473)) (node (lf 1351717) (lf 14027432133) (lf 7449976913) (lf 100065759117336))) (node (node (node (lf 13221568645) (lf 125356808634426) (lf 13221568645) (lf 13221568645)) (lf 7449468967) (lf 8120770585) (lf 1720442135784570942)) (node (lf 1237139) (lf 12416524441) (lf 1013431976714698912) (lf 3326269)) (node (lf 990879889489084556) (lf 125907571875973) (lf 136904835916005) (lf 3539321)) (node (lf 11342749829) (lf 1958095) (lf 811091) (lf 100066027552796))) (node (node (node (lf 40134925950981) (lf 16643981379) (lf 40134925950981) (lf 40134925950981)) (lf 3288670225) (lf 1810525) (lf 3482023)) (node (lf 1745029) (lf 8389091357) (lf 1876069) (lf 3195211)) (node (lf 14966841503) (lf 44535120437257) (lf 15906726115) (lf 10201653272)) (node (lf 88859811120685952352403462) (lf 14430150867) (lf 991351) (lf 102265856147496))) (node (node (node (lf 918828891648401540) (lf 14362992726) (lf 918828891648401540) (lf 918828891648401540)) (lf 1466515) (lf 123709890863261) (lf 3326231)) (node (lf 7895918115861830975622) (lf 4228341791) (lf 108203214782563847118798886) (lf 3318163)) (node (lf 88521223381137) (lf 12175328519692063703106) (lf 139104127590573) (lf 14228185172)) (node (lf 92919941079177) (lf 6376054807) (lf 141303956300009) (lf 13087637548)))) (node (node (node (node (lf 1597573) (lf 125356540198966) (lf 1597573) (lf 1597573)) (lf 1417261) (lf 8120885321) (lf 2072701)) (node (node (lf 5435957257) (lf 136353804124246) (lf 5435957257) (lf 5435957257)) (lf 7010591510958326464662) (lf 1843297) (lf 3195179)) (node (lf 981886983818403986) (lf 1613893) (lf 66527500755017) (lf 3482023)) (node (lf 55528088969221) (lf 15906480325) (lf 7315529777) (lf 109961363914776))) (node (node (node (lf 1613957) (lf 13423370312) (lf 1613957) (lf 1613957)) (lf 16040468655) (lf 6376087635) (lf 141304224751841)) (node (lf 10403111059) (lf 1116994424628641944) (lf 1153045214430625952) (lf 3440961)) (node (lf 6375612447) (lf 8412634141899923931268) (lf 136904835915945) (lf 3391869)) (node (lf 15369347237) (lf 5436448785) (lf 2056439) (lf 109961632350236))) (node (node (node (lf 79791760605864921497911300) (lf 13422420040) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 97318524526761) (lf 68725718556749) (lf 3326217)) (node (lf 30238650343447) (lf 1423205655862673436) (lf 13134568226422340206660) (lf 3178833)) (node (lf 2214846489) (lf 1044949476249747652) (lf 9224444023324234498218) (lf 11275395112)) (node (lf 127005338443943) (lf 14430134419) (lf 974935) (lf 11274936360))) (node (node (node (lf 9961593105864873607174) (lf 15302516836) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12550824099) (lf 139103053717661) (lf 3244315)) (node (lf 2214797321) (lf 105015911309471) (lf 128108608413863) (lf 3375461)) (node (lf 1008894837821505688) (lf 1925325) (lf 1067481769849749676) (lf 15033491552)) (node (lf 8560081976655523119240) (lf 122609976631447) (lf 1153058410315186360) (lf 116559775957036)))) (node (node (node (node (lf 1597587) (lf 12482797626) (lf 1597587) (lf 1597587)) (lf 130303739125901) (lf 8120967253) (lf 141304224653533)) (node (node (lf 9731940489) (lf 136354475212896) (lf 9731940489) (lf 9731940489)) (lf 9076653869361651826838) (lf 53332555735073) (lf 3424567)) (node (lf 6241394717) (lf 55531042086981) (lf 7047258153) (lf 3424627)) (node (lf 11342749859) (lf 15906480269) (lf 1657385142991847472) (lf 117657945423896))) (node (node (node (lf 581639) (lf 14362001475) (lf 581639) (lf 581639)) (lf 12819226791) (lf 14832853203) (lf 3187075)) (node (lf 1745043) (lf 1126004372998078634) (lf 6778806307) (lf 3547567)) (node (lf 86441664369572614550798358) (lf 98530627489893313900199942) (lf 128108474212521) (lf 3359103)) (node (lf 1368103) (lf 101553310987325458780586000) (lf 2056419) (lf 117658213859356))) (node (node (node (lf 110512261243017) (lf 123158724870216) (lf 110512261243017) (lf 110512261243017)) (lf 3959873587) (lf 139103322218715) (lf 3260687)) (node (lf 84023517438318590189256710) (lf 4228309039) (lf 130307766132901) (lf 3391829)) (node (lf 6509830173) (lf 1044949476249747592) (lf 7315693645) (lf 12214919222)) (node (lf 6715398561535624495238) (lf 6241820741) (lf 16712130791) (lf 123156577386536))) (node (node (node (lf 1695889) (lf 16644694136) (lf 1695889) (lf 1695889)) (lf 12349489316) (lf 1826911) (lf 3178785)) (node (lf 12416458905) (lf 105015575691422) (lf 8781695141208057757862) (lf 3359079)) (node (lf 2617548835) (lf 1925315) (lf 909415) (lf 15436144742)) (node (lf 10994520702001000833058) (lf 999917328870719638) (lf 2056315) (lf 126455380754476)))) (node (node (node (node (lf 2483101701) (lf 13893058618) (lf 2483101701) (lf 2483101701)) (lf 1062946280693907620) (lf 8120868889) (lf 139105000063196)) (node (node (lf 11879587985) (lf 138553766936676) (lf 11879587985) (lf 11879587985)) (lf 16711622839) (lf 141302345490653) (lf 3391803)) (node (lf 14832345243) (lf 125907840344261) (lf 8121032777) (lf 3408249)) (node (lf 15369281699) (lf 909391) (lf 974899) (lf 136349643374616))) (node (node (node (lf 1630343) (lf 15301640259) (lf 1630343) (lf 1630343)) (lf 401455) (lf 14967070875) (lf 3285391)) (node (lf 14295441541) (lf 9224227823600260169882) (lf 15772475619) (lf 3211591)) (node (lf 12819095707) (lf 8486430125394151096454) (lf 1925227) (lf 3473791)) (node (lf 56628540153895) (lf 1728595) (lf 1859763) (lf 136349911810076))) (node (node (node (lf 42333143965709) (lf 138551887888456) (lf 42333143965709) (lf 42333143965709)) (lf 3959840787) (lf 123709890928845) (lf 3490065)) (node (lf 118209782161559) (lf 516127) (lf 1062975421309026468) (lf 3277149)) (node (lf 6509830161) (lf 745551) (lf 139104127639781) (lf 1597575)) (node (lf 10920688686960707141640) (lf 14832804037) (lf 16577781943) (lf 138549740404776))) (node (node (node (lf 1695903) (lf 123159530176596) (lf 1695903) (lf 1695903)) (lf 11437512784544503578646) (lf 6376087639) (lf 3309863)) (node (lf 10404368998033204142098) (lf 1597507) (lf 1908841) (lf 3539303)) (node (lf 15235063971) (lf 5436448837) (lf 7449927727) (lf 16912539772)) (node (lf 129204361732267) (lf 9076798001593970114710) (lf 1007723) (lf 12214362166))))))
set_option maxRecDepth 524288 in
private def p2478241 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3fe07f80070c7619ba178c2f300fa0bc2505c8f50e392826202841f0f2d281e2f080e30525281606f83f6940714843624a0184d2182c10282b6917717e436288bb0c2127fe08682b893fb120c23f89028cef19dc03749fb8836105c42b49f98ae613f233bc6510e5219da06ec0dd09160fda1fec3a5074212b21fbc3f70b660ff2382c5dd06760ff232bc7050cad0aee1f584e8856b0aec2dd82b493ef105c20f879893eb105c202888893e7209423d882286630c1c19840d981b20fe24f8c1d113461e6a471c57311c527be29085e493db12e427949eb81960fe24f4c195040208724f3c201030927962fc86288d771c6c35d47218e421c8c385464d8e3619324f1c4c10b8503d61fd83fd079a123204cc099004a03d402c49e189d2232c34149df872a0192366c6cd06cd277615485f293b718cc2f848ef853e23ba4ccc4b30a0e26644dd84d093b3154430f49d788b611124eac5bd09f9274e29c805706a92326464866c93a3033c06688c4939f0c4c4dc466d81a2175413f46498c9219b2329c65300dd273619a89cb896613924e4c52d0bd91a2603182228c8f191c34449c780de1b3c3948650938b074414849c38b7616dc26d85eb04ed1a1e391868693830e4426f49bf83ca0bf4463c8c70d0d26f607082948d931b241b349bb8de21a124dcc4b3099d26de06f83fa936b0c4c28a84d4917f02bc45f49b381be0a4a4d8c5af135f14cc2f646df81be0a8414946cb8652137a31fc6df06ce18fc36549ad80c608924d5c5b9131d22fe09e81108c3316dc25d88bf0c3126a619384dc934f081411149a581be0a524d1c4b90bba0cec29484f89343175c2968984933f174c0df827c933b177c2f08883080a22324cdc3dd0659266628381bf03c1265e054899188720432469c32907c1127625c83230a521372059c6c50166147c3d740b38d8a234c3dc8991016612743db4995890e0f341fa449d8bba0cec27f87b30f5a1d2c28985210f761e8c25c84f9039a073c24e87b5083e1e0402b835706aa0eec19380830036122c1e783f4893b0f1c46a832307c212741a740b3932213fc3d6874b082610143c087b50a2614843dd87a309720c8c05981ab09b9264e1e483e0932314243de48d38d8a147c3d785090f7a105c212840b0f6a1e043db83c709fe1eb43a5833b0bba252406c80550036130427c81cd02f61e8c469851b0f75015602a832506a9263e18e83e0931b106c3d746c58b8e179231bc6370d8a0d9a4c5c57708f618aa4c4c24d076a16624c3c5450b0608ec11a82b6930b0cec4a485bd09f105ce2e882db0aee143445b416f82de01cc0b9462d828210fc246462b8c5a166c31549838b3e169431449818ba20b8c13f497f859a1e8a4bec9710106040417782b892e307f44b8497b8aee16424bcc5b70c3d25de2f0829292eb11a43c04973897a136a363c6c706cd25c617682b692df0b04416496d91320b2c3f9496b8342246a4b4c6350c39259e10082bc92cb0bdc15c496388f618a24abc2b9057a04ec4ab4961849e020a4afc5390be924161dc84ae816714dc05946f7920a1bda4aec2db05f9256e2ed85f292b3080410f49578466020a4a2c03f128925560d789538ace136a338c7310ce125461648784929f0e3c1c68618929b06a413b494b92620d541ab831f07791bd637a85e50c8e1c924a4c33b0bba0fea059c8d3033202ca4a3c1a104ed25162f989438bae17641a0493d927a249a4a0c5af057124fe19184dc8397072c1358294927b0d5c1aa831d077924ee183830906a924e610e821f072e019249bc6f50e1e1b6249ac5b5052d24ce116813b010524c61d083a306ad19ce324867291a70c8c46984dc925f166426a87090de31cc4378492d832e09da495c26504ed24a6132819b04ed249e1ab8355070e0cc2492c2cd0fbd234e25e80b28d6b144c35a46458c8a1c842f246b585fa1ad446985e492471824490c5670c35247e0d2853703dd1a3e395868e923b1224222491b84c609da41ac8350035246631785f4922f14242f249158ece218c04140b38166006a379c7230de5206640c875b0035244e15582a70fb9244614f890f8bb617c2486c5d70a4e17b2485c2a90a6a17d2484c6930d05241e2ec85f0920b1ce4383490380de0d9c32989018e561b1a47fc291052a050c07348fd88de1872375c6ed0dd523ee1e383fa91f323d438348d985fa1cde46c873691ef23c427346fb8e461bea34dc6490d3523d639c873691e7092417e48f18df61c8c39e48ef84c20a4a476c6090b8523ae391872091d312e429584f491cf04f405780e491cb15dc2c948e388ee1892470c3c707f1237e39e86978e461a5a46ec13f0889236e0ae82fc91b31ce435548d78826215246ac3c707e907ce0c381f28e271c4c2d6465b8d82190e03786430cb5234e32487268e5f1cc439748d1854a17c2467c29f0bdd233637788cb8e721bda464c6ab0d271ce434948c78e461aba462c00700de18e439586528c7b001c31dc63d0c75230e38786f49183192435a46d78e621b5a45fc45708ca0dea45ec00706ce18ec38d86c891771cbc398871e82cb05ac0b28082917305f4105837786ee006a45bc1bf09ce16a413e4579838615e427348b5881610943cb48b390fa102c43f48b18a122042457c32307c122b62898509113522ae289880e915320ac453c2c10ff1) (q (ReplayFast.packedGroup 6 0x11dc19983f69193187431085b90b5e17dc30286070aa215ac5078a631191283e1698257074a0e841d184ab049221ac0ae82fd0d561a4c4c0866d0196284a464c2d304ae17b427f8a2f074a0e8c50783f502ba092443388c905f928be2e882d3002e00641248a2f0d321a4c34b86750d561cf42cc82fd0c520ea40ae84770956006a517c2570cda28ba516c753146a207c4108789145a28fc5314a35948a29843178a2b058628d2530c75314c228b4531c61d0c421814303856b001d298616187b28ea71d4c0618a2094bf175c4e447538ea6288252ec127016a0442528c2c10f09241600b80190db91d4e52889050ea60b043ad4a518f0a0b043c44905920a18bc5288a3d1041296e19d84f314b316f41fa4a5185a6295c355869314a20b4c12b899f0cda17444c0827d019606dc16087f113421fda52bc2c10fe629560ae88f294a7012c2918249136a26ec0f24a5185821fa421187f2920b293c30e86210b7216bc2fb86050c0e17b44828a51083a206a482c9af0a5a15bc1c7838b120a0e5c09380b5117e044431683f900e60d0402c835094a30b6c2e8827914a21a4c34b86ab0e7a18a423b84a914a6295423d82c10fe529563f888890482236a529c62107f20fd4473833f024e24341cb856e94a3095c16d866d1302032c52882c10fe1294631083fb07f20cfc486856f07160e5c257862d024d293e4108a4d85821fba519c61d0c421814303856b144d28b65168a33149720ac524c2c30f7d28ce5198a478f12291616187809487187431086050c0e15ac520c019002e1c5a519ca33105a28e451fc62f147b10644124a3b86760d4251cc61d0c421814303856b146f006400b881894670b0c3e08a330c5e28d620c87b89467187431086050c0e15ac518c019002e1bf2517c61d0c4216e430286070ad6260400c801701961c3418483fa945b2084515c2c30f6928a630e86210c0a181c2b5875d80321d72512c1bb1449289e00c80170e2928960dc89d094471664343870a86730e6c32d8338944328643d28a1f85821ea250ec5d70bb2223250dc5270972137426d838f0659286616182c90fc5275e06589809337174413e494b9126146c3eb49458f9e1f24462494384d20a3c14985af0bbe0adc10081d89283080431d8018927b21ac2128792908b2114435493b90a21084435491d8e2e104c38648d78036109438b484d916a222420987989093183422248458816219a420c60d0216121c222483d907a235c3c7483d881e109c3cb483990721e64213885690731094210878e906b0fdc1fc85dd067d20c625d85c2905f09c41378374900318343b382b88fcf040417782b48f970f24306810908aa24723d6c5b512811e3613782bc89ef13dc2d884fa8ecf042c1ba475f90c60804102800f0ebb005c395474b83fa080435480828e73252c49d47318746251200dc76f00351c663bf87188e2f1d1c38b47158ef61c52387c7570e1d1cae3b388348e1b1dac38647018eee1c0237ec74b0df91bb63b986ec8dcf1d3c37346dd8ea61b7236dc7610db51ca630389d68e4700bc4cd437b8ec60dea184c03f06110bfe3ae82fe8e370e8c4a1434187460d0219ec3a306790cfe1d1833e8d531d8c354433987360ce219bc39b066d0ce61818338866f0c0c19b437b8ebe0dea00cc01906f5003e007837a802f005c1bd401b907a006a38cc84d00351c5e3c6801a8e2b212400d470f9002006a386c83900351c06422801a8dfb1eb400d46ed9082006a373c7cb00351b763f3801a8db720bc00d46a99062006a1bac37500350c26184801a85ff0bfc00d430b8616006a1b5c36b00350c1e183801a861b0c3400d40078d52001a353c6a90d4d1a0635486808ccf1aa4333464f8d52193a037c6e700dd1b1e38d86da8cfb1c6c33e46798e3619e2331c71b0cc51af639586c68c731cac31c46b98e561ae2328c7290ca11ade39486bc8d1b1adc346465d8e46197232cc7310cb11a7e398869e88671bb421946558dda1952361c6ed0d85025638780948ceb1c3c386465f8e1e1bf22a1c7390a8504de39c81368b5b1c642d6465d8e2e16b232cc7150b59150e380854288671b7421941378cea04da04ac65d0129195632f809480df196403746518ca201ba320c65500dd001e3208006927724ec49e49d1806627424bec26912f9261e1d38986924f24ec4934619861a18624c2c5dd130925161848944942f172448b45798ba615e24fac5d907f1275e1e489d693370c1c4cd49a78ac6269a4b8c26912e1260612b8980838f00d40e341c5806a0712242c39d09090c6e180831a809f00c4027404d8062013219cc03706710cde01b8336876f0e641db40d78066035a477c5db11dd250e1848942865b0c1c1964059807201621dec3a10779039e01d80e681cb00ec07241db807a076a0ecc03d03b1075e01e81d6916727d4459448d874a12321e9c30b07a50cbe183832e8b070e9c2c14585874e1612262c30d09890d061848340867b0c2419e433f86120cfa04cc0390131265e08f89968c5b0e9431648e78076239a507c3a50742283a50ac5770966139a509c3ff10cd28462ee833b09e5195e32b806e92030cec411436786ce240437046398c72001a507c4a710d51a8635b86a08d3b1ce434e4933813e24ca506c4bd03091c4e39c87128cdf080415b463b8c160ada179c2030309) (ReplayFast.packedGroup 6 0x30c40c4ac9883e1e22563c15115822b1a520c7930c0a181c5204a3f8b3228fc1da8652935b066c4d68018958f0b5430185c70bc6148412486350bca1c7439288f50cea0834314879d08ee106c50484a70f1e0cec2ee83a907ea16642dc89d8958b078400f81e2958702d406187169583107c0a84abf8fe606bc4494abd891e178c31a4abb87320e7c2cb4ab9876e166255bc30b061a170a55ac1e1099a164a559c5dd0a5229aa558c5670c3d2abe370848485cf091c0ac82fc8497123c31a415b82b6092a097c603026a0b9a096c12d025e18a2556c39f073a1892125c04904960ed432a4a3f8b32164c1d68a3e85cb180c172857b0c4d2aae52484d5062e1af24bcc97909bd05460a887c70fa61f7c3ee8aab0c4218743028607154615ac16087c295471f445514aab8c5e1f5c20c8782938706bc2b389c30c3d197632e873c93f306dc4fc4aa78f8624a455382671553030c3734aa784ee06b405a86e6954b0b543144aa3801e006400b86e6841b0b54540415182a208344528815105a2a8616082c314ee1fec3e084d7835a066c05a8718841b054426b820c953b15dc2e686249537217419d84fc9493154c25a84d0917f165c24a862a8ea715d42a9859285cf0b9c314420d905608344da88a6841b204c41588a71056083452446918b9e223a106c20d113a145c124882b0d22187c2a887530bbe2a6c45047538d22083441588bf15391a4634888770c0a181c30989d500c6049c13a80b502221d4c54fc07d00e6094a54ec89d1142145c124861f0aa22a6e16a85771502284e47c8592917f098443b8a130c0a181c4ea8063024e05e405a88bf0222074c09f829894271a4413088770c3e158c2b589d504ea05e426081d3030a170c10b8441024d0836415820d114d2366302855f0c3d083643b81af0ace187c2db86050c0e137c4ea802f0722088c1128229041a094c00a80730222049c06444d782a2236426b88088ebb003c3ae44d790421e5450984d710c61a7a509c29f0bb618bc43f815d05aa092417e86ab11ea2a044418a3714252a66310855111c928c60078a3094af295c1fd4a978ae613ca54ac6ab11ea18aa549c2dd05be190251ec4231035001e00386d491b323640a88a3c89af176c14f85ef04c2188430e8a770c0a181c26b802d0ade06d41cb801502f6032414a88bf024d28f651e89110ff928f64888a3c952306342684a8f85220a540a18a8d814e039a538c15d02a61ee251ec6210c3a18143038a330ad60b043f04a33900e006400780170e1d236631781511466236451e48c785fa231c0f048d982a2236252bc0e3091a0fd246cc62f1466092452b85d70bb62044406815d05aa23645404a579466295c5384a8b846e0762544c60312c52a1e25c852709b5299e29385f294af299c52b4a85802a00340644a838832225252bc2d5049218bc52b86ab083223d444a8a818c0628d253fc5330be5299e5338a7d830e29da533c62f14ce29ec2968a7894cf0924025852303ca191c35882d514af18bc52b82fd058605743dc829f0186299a53dc29f0be5136629384b9146e0cec4d184f3007a0a240ea81d31292160c1e783770a8a0c9c26c4a798832215a53bc29f14eb098413b4a73835e09da538c62f14df10644064a6d89e613e411c858294d70cec25c89a309e608e42c181d70a8a05ec26d492f848615641d8892e94d30ea42554a438de21c244724a338f0e28cc3c44a3f8aea1af2519c261053e28ca4b1c5cf12c528e60c38276946f14b42f94a358b9a15dc3134a3385821e141618277033606b43c080b50e2d28b62e981bf0a0e12cc2744a29801e28da513c52d09e927560078a26936b21dc5318a32920b11e423e89029193012c29181e48ea721dc4d6801902f11a864ea83fe8d3f298c5144279801e24120a8c1511056229c0a8882b04f20abc5248691925205e606180b50e29057e40f815e82a30544416817905821fea2a0c559136905e60bc888689270b0c3e04179841e1e840bc82d304ae267c451866d112217444c0827d019606dc4d081f9883a217a0bcc6970e7a1a4c35586990c8e1a5434f82d30f4221e43be85d10c06189c314817908321e820a8c753145a054440f88210f1228fc0afca6314710546464879501861e4c51782490c061744317879905a6054434986970d561cf417e84930c51054612486030ba218bc3cc87910e8a0b4c12b820f133e260413e879d019606dc0dd81b9146a1d0c39f88c10d4219d417e815f02a201bc32b86910cca1004065879701ae2684052878f0566148c1d881f90a82166251ac5d70c5e1e6431386290ae611dc23d879707ee0fe42de83cf09ea28d41844a2f94c6290a464c8c9018628ba533c929016a006a530c92914ab02d43954a2f8c5e083c51782d30d2a1a6434986970d3e191c355873d14c20b4c2e886030c4e18a452a839f0c060b4c3b68179849215ec2ba82fd029e056403786570d221b940bc8407090905e612b8431056607e40dc817901de077a530ca5510fd28be1698257133e19b431785d10c06260413e80cb036e28bc5308a5504ae0b4c2e8827d036e2604065899f0cda222444a89a1083a215a530c6ab11ea189c314857308ee10645304a65875a240a530ca1d0c5e1dbc444889507f216f41e7830b09ea28d62f58928945f21fc43e88831342284e2118852941f))) (q (ReplayFast.packedGroup 6 0x1bdc2738333036e0a4414b85c104da09ac06f8a5707ea20643c484350832108c410881b064a0f820f9c4ff104a1d6440b881d104627cc2e78401081a10244108789103614cc2968539104e20a43e384b30aee09240f987fd0e6e0b4416f82dd07ca1cfc52e85ff0c0219742cb87071196139c0db829104da09ac05f88188cbb0ed453243e58aee12cc2e7865f0cea139c27285970ea606dc1f283b5075a0a4448182550c02197431247378aee262c3a1873f118219d42f3c2fd0932165a0f9c5770b9e0b6c0df88f713150156412881f0eb6176c2eb85d90e36179c3fe882910460b6c4c587430e761cfc34d86f10cbe05cc3e3840d0f12100420488211036274c02b8055061e0c8c1ab8739104e028428084b303e6134a04bc7370be2025c5a64737812e1f1c39b881b0552257a39bc5d7105212bc41283b10a1612bc41285d91046175c41485db0ffa0b6c4c5873f0cea16bc4bd85510c3517be2eb852f0bdd1bde37b85968beb0bf439b898a82bf15642c94097812e1ff4257882502be20845998b450aa217d44138b390c0e272622d861c8beb1f8c1248517031a2c5c41485d714be206c1d885990e221a344648b410f11057e04b87fd095e209453e8b3f1036057c3d481571392159c41385f50a5a20a425986688beb17d454cc4190f1117d615585f4939328840afcb3f103629f404b87fd095e20945888827168e057c3f18b17080220a450e89c882bf207c0af856b15312d1e04b87fd0ac61f8c58b8a5f10512cfe2578415104929f604b87fd049212bc412861b167e16bc3d482db02ae0bf43558693119605cc41489c9082a206a04bca7d09fe025a53ec5db168e12bc4128a7d0aa22d145a4c419104129f62ed85ed0bb62d1c12484af104a108c40d85330a5a209c41484b311ca1c243788a7d09a123462ed88d0968f23443c446f78dee139259fc81f0c42186c22e8471168d2c46588861d0c42181c59c4b11903e11742388b391452181430d4a9988ba28a2257c4af0c5e17b42d78b4916a61872257cb490c5e207c25785f10b5e2d4430e44af8c5e2cfc5aa8b4b1042209c27f8b490aa218bc40f815f0c3a1f8c303860514520e2c257824502962d5c35686b10de219d45a78a9906262c425abc2fd16770b6c59d4b4f8fc613fc5a74b5596922d4e40f8b5188ca11a422b8a290ac628825a7c4d5031a2d3615487c696972d2431784610c3a207c2dc86070c0a0f841c78a28969318bc40f861b0c42181c302846514512d1e3028a2896672d140af856316652d1630d86210c0a2cca245c62f09152cce40f845b166519a628682490aee19a25a1ca8b11dd2d0615585f0967f207c59f86070c0a2ce451484650c412cfe30e861b08ae2ce259ec4610c5e187259dc29f0ff9232612488c89673207c2af856514512cde25c84f8966b032c23b8834966711ac5144acb858a2b2a598c53913b92cbe2ec88d4965b0aa44b54b2b8d7e0cda593c231164d19be137866e965309c408182b8964f060410546698b9a06fc16d86688cd70984477829505a206dc334c2fd09ce197c3584579849206fc2e986690cd61a4c46586470af2078c02489d105020a0c58a82d90ca5196e34988cb02e506f627384e5037a196c19b413982720392592c3e1164700bc1974b218b4a189a58fc261053a0a5258ec5e101be23ea58dc20903092c66135826d060d2c5e0c682430ab2266258ac25904b618e2325c31b0d72192a2fec18d133117ee30885fb0bfa1b32589c8f90b212b2e16582cd0fc61ea4565819b15992c4640d852d10512c3e53b819b14a929762e7847b0c49233e2eb84f909e608e611c81d6891717642f640978bb6233a013c33b094e0d3c4ca8357091629740138096961b14cc2fa4b0b8a6629ea584c1af0366067c5824b0783661b7253fc5d914fd2c163d280b50db92be63de80c315f12c0e3d380c30e1d29ee2ed8a7a960303841e7894895130b8c12b8a8915ff237c3364afd84ae0b8c4cf88df15012bb64348aec95f7215c19d8888812f025c02c4af98f7a02d43804af7890a18a257ac47713c92bce5798789083e208252ac0c314a9097612e84b70cb1097e12f83c50cb10b8612b80cf05c12bce162815095e307840db829095df1d243d58902959709dc133826515952bb63b6883b12052bae21388528c7f15d431344538c7e114a574c7b90ab702d4061801a889f113c2ad861095cf1b3c1db4acf896e2b3a572c4b90a52136a56cc7eb0ea21f9448141518d3e2b640a84ae391b2181c2b28aa295c30f342e14adf8c0e2a8a56cc7d3083e1e0a512c27d144a09fa34fc1510d3e2b644434add82b2190256dc4bd06192b6620f87a095af01140c781e495ab07940bb81e295a70124568c1c703c50b86170827e9557292455585570d7929462f18630844f164c2cc8227138f271c1db4a2f90f6006400780170e311a7e0a88a2f10422944431869f14992b2647586c494a314845284ac78ae62842560c6070eb929464108a511042293430f86050c0e2084515875d10c6018c09380b501860444395807d00e6094c4d64a518aa229423aec8630eb929462e385e50e3a23d439286750c06178c16a82490c6a18a42cc84770752129a517cac715821e243c98a2f14a1290630386050f26003c5204ac782a22b1c56442eb85d60ba43294acf83121342566c0b51597) (q (ReplayFast.packedGroup 6 0x1e5a073c13d01cd278613581d3052927063e987d708021f524dec26d1379066625c81ab03320c2427c493584c60ae2495c7b3146124062eb852f0be50a3e49a828e918b0f1c2308b24902f21dc2af856513a91d66304860d145d1ade1198237030918961cb89c08b4f067c49543d187a202a422244fb8b4e133a250c5130bc90d4e16d89e485f71adc36741e783ce0d4a046c08d011e1662173c5c90a22179216cc5a50cd901562808a96804f009c3e38055105a0aa45654297837606e446242678bae28da013c2970ffa0b6c013417384ca099c40c402785f6208401382d9103628f414b87fd00aa20b42fc82e702e620a419d8407104505ce51a88f102e50b9e14b87fd0ba2015441685f905f6208401382d9103628f43ac8817103a1a5434986970e5e1aac39e844f05ce189c4f28a350aea15ec41489fd12010bee02a82fb10590a063a1873f0d36197c0b94027850228f4074829709f6208c25088df004d128614b87fd0ba2015441685f90bb21a5439d862713ca15cc23b83f507ee16f406584f3050606fc414402790420a5c3fe85d100aa20b42fc81dd09f6208c2ec8281147a0b6440d85ed0de2009c1fa83fb08ee032c31487430d360a0c13f8419037e16a44128829094229ac1a78827061e155428b84ce804f208414b87fd0ba2015441685f903ba13ec41185d9050228f407482d9103617b431284770c521d0c39f869b0cbe1064412849f0942128c0b982cd1052009c3d4462589f6208c2de8055105a17e414b85d905021ff41fb80cb0ba2189432d874310521a6c27c81b70505242658a865289f70a5c3fe8a3d01a217541408055105a17e4124865b1052175c4848283036e13e427d84b90ae6209c2aa85170af1242614b8a3d00aa20b42fc82810ffa1754068865b1052175c34b873d0c4a0b342608acd0f51196e0df865b1469237e1e385d9012d196e46f828285b30b6451e45799426189a1a2c1e312120a0a17dc0c5059a1ea2140ca3d050220a4296881b05b3015441682cd0f52031420e882085030a5c3fe81bf09fe28f412482811036012c0f1865b0d050a0612482970ffa06fc2e984ff147a01544168759102e20741a18533104e15542598999031e06242bc834505ae0b6454c869913c20a0458a865305f6012407849e1837e174c06680d113a218e402486bf03c60cdc4f043458a66209c2598055105a155412482970ffa06fc2e984ff162216944cf86950d321bc4323865f0cea078c27483450b312c4602a882d0a66209c2aa824909fe2a5a54cc533104e12cc02a882d0aaa092414b87fd037e174c27f86471186197c33a81e3099e13a42cc8041061e0ccc1d48350952f28d42bb8a1294fb1cbc3424a678bb223da532c5350be528f63c482ab147929762aa84d4947b0154565882c942b175c5334a0785ba0b7c48149f38af615d448149d391ea27924e6c50109a1272e47a8a3492bf14bc27d48f78a7217ca3adc3c7115d1cde28085cd0aee272a32ec5011429189651a8627152e20a226cc5cf0aee273214bc055052e20b2257c1ad10310d16199804109fe0ea41a2881b0a66209c1a8830f099d0a5e14f8aca83e7187c2db84da80ab015414b8789095e209420a81f2852f12bc02a84231049025e1fd88f707e9015602a8b4d052e206c04b80550bd217ac0ee850d0a2e20a4413865d0c4a1364535462584920154257882510461d6c3a188c10e6e0574312473780aa12bc412873705f91d6e257805513e62cec315473785b61ff415287368cbb025c14b850d1052145c41384b9103601542f485eb095e20942b984f30676197441142979036025c02a85e9095e209414b82a905560a7c3e387890ffa09240ae85d105b60bf435588cb11ea1d6c5a483c707f62cbc47bc145014e03923adc333067620a42bb8739946a16842724297904612bc4128401081a0a5a39bc40d0f111976206862585561e2207ac3f707f603d42e08147140d0f962ff83e48bcf0b7411f82fc83ef2b3c0fb459b878e0f8224cc577146a18ac2ff890487cb180448140bf81960fda02ac4af012e015441285f3017e1ff42cd882907ca15dc2e884ff0a6614e441387c7096609240df866909ce126446587070b2d166e25785f3104a14b41f2c81b0846105414bc78903e7030441041bd897e170a05fc4af012e01542f981f3037a209414b852d1036108c20a83e50f12208427780df052a09b413580bf06110a5e27f88290aee173414b873707ca11dc40d862b0a721d0c39f87c7118219d412485e6852f20a427f875b06660cfc39c85330a721bfc41387c7118212cc12482fd09321bda0dec82505a20b6c3fe859b105215dc41282d105b61ff42cd88290b9a0b7416f84ff0eb61d6440b881d052e1c1c0de8333067e1ce429985390df6209c3e3873d0966092437b8753092219743008624837b17341f184ff0eb2205c40e873708ee0f9440d85330a72209c3e384b30492165c3a983b50cba06f430086fb0e7a18921f2c423082a1e2458e8820852f209416882db0ffa166c41485cd05ba0b7c27f8759102e207446588f50e721cdc23b86250b4217fc30084e70cba06dc1f282970492037c3e387890a7228f239cc82909fe1d6c199833f09ca14cc25988268e6f0fdc59780df153220822cdc52d1036108c20a87891042037c58e84ef052d0f962d0859b104a) (ReplayFast.packedGroup 6 0x21f401b8a3b008e214a2fdc5d1173a1554124851704fa0a0c01985790cee17ec1cf857b06020d8c32b84cf01761b94377878b11ea034420c8af68bf700cc1248579073e15ec33b89f30ca6190c2248b150bf629f45624677825604d433b82fc8d172e7c5b484c104360314009800d12ce0804031819d04de005441f87711102203c0cd821d0446061411e8551153206dc1158a9f04a6021404d80a10696274c3378941056a17442dc837d01fa09dc05d80e5055e27d413e82830b561a2a4fac5f90d2a1a4c34b872f0d561cf430882fd0c4e112409689f28d171e6c2e885f911021dc441f80cf01a2222c51d831510b215e402589f513e6078c23b844908661a2a5ccc20117310d662968358973f080413784c103a6066c0c245458c1615142e184fd06760f4a595c7d31102146c4424a278bae289a361c20100c60884009800d12ce1b0c4a045d38d860ada10dc20100c62e54006801312ce0804031819d018a2e6c54c821b171e22942a8826f0432174c3ef896102020ad415e89330eb21a8e1c981268ba7227c4438201041e003408981dd14ee205405d87a103f20b6c35185d301360162351ca7703f209bc40a81dd1656228c25981bf0d452cae26081850456094c04d8ba08ba717542e9889111460cec29689268d4709bc53b881503f22cac28b823d03c601045cf818f03ba0ac40ba86a30d2a1a64378865f099e0c3c5d0865d11452e86260852d030a08ac12980a106b11a8e425877d04fa096c31e86a3059d2cae11e8517173e063c1a1884b0efa1a0c34988cb1742228c25981bf0ba6267c2748283162a03445954ba18d0a1bc434186930a2e0774260852d030a06dc1158253013602845ce84cf061e0d625cfc999114613040c281b703c21a0c34286930de213445cec5a90b3a09f25cdc20100c62e660cd8222845f08bc2c14b978bb60a944d248bf8d5e1c2c45f82fc84370804031821b172b066c10e421b847a066c10d4ae7880a224231bc63715cd086e009800d12ce0804031819d04de088c2a88b8f113e144c2e3821b0fbe25845b4810111460ad415e857705a217dc2bc421b8b8e144c42588790efa179438e87270e4a1a4c34686750b32164c2bd8577114613040c281b703a6078c5628815011e0b6c13e82830d6a2c54095865280c7004c006896700c6086c4a04b69839a2da24b0c01313d209444b046f58dea273247ec60911f92e4e3ec80550fb506760ce823b04452e4631988d08d9706742b486ca971b09243eb497d862a14543ec423b8ac22e3210dc201002600344b3826f00c6018400c84c30f1a182c09f897d05ee1adc11d821b0a9d17d612485f4971f15ac2b18018971b15a400c46c3845a0bda2c3c5870a2e143444d45878fb214043ed434b84de1adc17b43158a2e148c42c4047831e011c18a81e50d0a1a2c37886c309aa161c1a545ef855217ba5c5c61b072618724cdc2e313352e2600480130db52e1e22d846b14652e162b386070c3d259e082860d105e259a5c1c537065924be189892e970309dc1328b0296ff08243c64b7d820a049a5bdc4bb127d1e36305878c96f307f410e4b778c1a041415c463b8a9218ea06cc3cf01b111b616d82d50ffa182440a860b0c1a28cc2118419100620244d5846d059a1e9a4e9c2db101d19de4e986aa82c319dc0b04b75882222425b9c0b5162e2dc6061871896df066c0d6871896db12cc2e881bf0a0e13a437f86fb0d361cf45b5c983133d2da613784c1032a279a424c105109119ae14f866a844f00d4113492f831a24ba138c01104e12a862618aa089ef00f401f84f696cf0e8c1d384f68cd7176c33542279576089a471c5dd11c524be291892e808b00c402248bd860222f24f9c39f13e50a5e01a8296916f174c45b4905873a24125a6c5bd16992bbe3d88aee8d3f077434f4a578bc2295a4a2c74d12892506137894092b70a8c4ad41998a56066226cc50109b12d962e585e484e3183413849cf8a0a273a58dc2a3120126de2f089b692bf175c4af4aa184de2c6a19cc2c5154100de01b833890830f3c42049bd8bc226f25a4c5e1169129560628a54958702ec5614b638bb226ba13cc7ed04f128a640f8a2893ab21dc4ea47598c161d620b9c26302e51c6e01f871a868300fc1a0433f807e0cfa415c027105524260c081d8808b012402289088b5b19b434d85ac96c3015c4934b5f817a249a5aec20505792d6e04e805896b3158c30d4b5788aa117c00c401f803e134a5aac8590812222a51bc885078e223a400c5630c410fce1f98350828f051c21d848c84e3042c138801500160de44008a3705792c4e589862a96a727642c94b378a562cda571c62115c618725a8c55f0c3523fe5a288fe867b00fc19e4b4f8c12187a5a6c3e1005e029c1864b4b8982073427a4b49879e03841ff48bd86220c5445e4b478f76030c5884b45807600f414a4b3f83a20a52073c0af01cd2cee2e685770aaa140402a859305a21c1c14888cb036e284a471c33b1422238c1fa4b398b9a0b742bf862680ab17e42aa80549667246c5654b1784ca24b2588c6ed016a1eea566c60912692a661c7833094d709143f74a3d87c202dc1834a378466082a175c5d105d6194c23e8628939b12cc4e64a318b9a1972509c4b30a02139a09ec13d13fb27f443f840d10f927f620c8407111104f63ca87990802)))) (q (q (ReplayFast.packedGroup 6 0x98453b85a703660ff2091c1b50d4221cc28681230c5e21ac0ed82490bc6020403f880705ee0b6c57e882b1486182451d87930c3e05742a886690b422a5a0dac1230c5e21ac0ed87ed049205b40ee886f0a2e15640da880705b617f443987210a5a21441d885990e22230446d8a430f2506d61b983690ade020403f829f04c229dc01681b502fa05ec14882f50c120af44cb861e83b7048c1d183a503b621ec31785d314ee23dc05b8b49016204f22e9c12303b621ec317886b0492178c040807f100e0bdc16d85d10ba621cc28681bf15fa15dc4158609126a17ac4378a130df61cf445f45eb932e270a2e9c12303b621ec317886b02da07741d18081074e1c842f5852d125221440eb84fd0b7e09dc47b80b108461e4a0edc5e303ba02042e987ad0d42076c0d7876306e201fc03b837306d20b34162892b105602d413180c30d521d2c50647ad8246174c403860f049201dc0ee808104a6178c3b1837100fe0dcc1b4886f0ada1554162882b059a29f449585eb0e4221cc4cc8187016a27a22e9c29f14f90ff60ec85d282db176c40385d710e6048c2f485af0b6a178c3b1808100fe01dc17b8afd105609dc3d682b7005a02a43a588b88247178c1b8808100fe0dcc1b481231256244440382f702da16bc2eb887315fa0b34415887b15da1eb20b6c16d10d62a64433840d16821e4a0b6c12300fe01dc5a0816d07f9048e091886b1532219c2068b5581761e4a54cc5d907460e942f883f5053e0aac54c4af795320fd2091c3a1074a0ff409184a495eb06040eb4a99874601fc1d28a9895db265c30e46a18a4e1a8254cc3f7079e039253ec37106e60da41668b33125602d447b4a59866a2142521c37106e60da43f682c9017624aa4d9c5e1136528ee131807f132e0ae23f3c7e7127927d61d183a5074e0fdc065827b036e06fc43985dd13db296427e49e9843e266e061874a92cf06fc13d4961834600a4112494187460e9c2db85af09f924c612b899a9227012c42848f7833606b435446f587460e94209841f0de91f9e1d183a50fcd0a2e14584fc908b118425247e7940a21123c6c6f1139d1c861d18081074e175c2798b670982075a37ac86710c6178446a42b5810201fc15a82f7053625aa361c05712611a8e28186f48d430e8c1d385d713d919de191834e8ba70a5405386a88a7f0fdc43344ab816e031c3544103824e040c06186a8892f1774350435988e2117400c428d881223dc42842198c5e11a430e419d8fe210243f4419596aa224a050c559048a239204dc52d1421018e1548b16806f09bc009800d12ce0804031819d018a086c050837d020213045b48b9f032a178c01b87c90e9a1f4c3e2819b043a088c0c28277047a154454c838b036e244c10c8783010a026c2e882db13ea09ec06887d5147610743e6403783360654137827705560804031821d020213045b480a11736086404d838b001a004c4b3819d018a2a645cf803710120d643c3403782022e6c16d8036832b04045cf8b6904de066c05d82af04ed0406009800d12ce0804031819d018a086c050837d04de04043f389610b0e0654168866f0b6e17dc146823d0336088c53b8219030a154404281b70ba619dc29f84ab0e0e232c24b82e7113a173450946778e4e1c7c392868d0e5e19d40f186110b2600c42bb888310860b7c22489f28ba71f6c3ee859f8aee1b142c2c7210b2514fe2c984ab8aee125e36288a08697290c4e6428d8402018c5ca419580c6080408087e712c2028410d860f018a004c0068967033a161c0cd821d044629dc11e855107260e2c31881948443052c17e41958bf22a5c44d88831142171c2f286b5082e1c740a5889511ea12aa080c0a10436004c00689670402018c0ce834b051a125c4998221032a258411181010d45125e4f48496851b0d2c10d8013001a259c1008063033a0ad408089610f8a0b6c1468b9486970774110c20100c609bc0cd821d153e08840c285b70ba5088611581da8143004c00689670402018c00c89410986182c05082210a9e08b42c280a10402004c006896700321e340808b9f0d850286009800d12ce006403182010f1a04044b089410986067410d80a1092e2e7c0cd834a892f066c1688201043a0a3611e8b928143004c00689670032018c100878d020225844a084c304de167c050819b030a1adc53b81da8143167c009800d12ce006403182010f1a04044b08941043606742c382490aa208043c6810105a2130c307826f033608740c282190d6e027c050808503b60a141468631132e125c44e8b3b1141125e12485c70bca1c74393872511ea230433a82fd0b32164c255853f0bf222ec314857b025a0e0424b842d15d912ae57a84aa8b3f004c006896712820b4401b42838a2e063c18c8a5c84f70a0c2cf827a806f2da42608063040209bc01b819b043308740c2822b04a500de006801312ce0804031819d018a2a6410d868b173e2da4137807500e60bdc33789410bee0df41c9838b172a02142608175002a044c10c809f013606140db803710122e0405d8787055e0d661ac85fb883a200a01bc5550492145c01b86950d321a4c34b872f0cea1aac39e86110b32164c17e84970ea617442bd8629025a11dc21684a715d9011e2bd8656806f1554124851709c617ec41988610ba215e405d82830af61e5433b80d113a2) (q (ReplayFast.packedGroup 6 0x1dc07a45bf80ee26b2007c077001d005e03b8016895701dc531401980ee0062252c0771265125e03b861887fb01dc4ab408380ee020a0b2c07702c90fa625c84da874f11bc04c82050f490e961e68816874700bc1f043a188b611ac4ea437387c2253c591437193b2133a1b4c5650c3d0a2619d809680ff01fc19d8288856b181430389d4851323ec14484f8842f0f3442441e78b3a079a0f4c51709a1079e2ac85171521076e4da846508ae27543028b58836b26ec464416d871e188208ec6091561040e0178b18813311bc22d846b12550206134829480ff13042de833b1292235452b803b086a2d3203bc07700fe21dc2e685d110e6125c403407f8b8e01de040887700ee218c03f841f0f2501fe040887700ee218c03f841b10a101fe040887700ee218c03f80990d8614dc43785fd100e10142e94077810221dc03f807710a20474362407780ee21ec0818461010221dc1d083a5084e103c253879310ce03cc3504103810221dc49e808110ee01fc1d1810310ce2c74403816d03ce17f4437416d810224ec43b4103810221dc205886a810301dc43d83a1074a05b4435862f01022114431408181020aa404c4081810205b4435810300ee246443d410382061e4c04c8539083a2142081c07710f618bc1d083a50206129442884610806218a0b6c08108122144081840d0f25040e04c85390d85020603b887b01320e8c1d28867165e17644318081055a299c2f888510c5e1054435408180ee21ec43380810c5e21ac3c983a3074a06d443340818bb202641d183a5120e0a8c57b407f820621dc0ed881f02da21cc24b807706d21d6443d8099010201fc17b82a9095628ec30f416d820621dc04c82a9020621dc04c83a3074a07a4435816d10ce2cbc5338863082a21420b6c1e910d605b4403871d11ea0b6c4c541e980ee21ec08188770c5e241c433816d100e15dc38e88f505b6189c2d08919020621dc2bb871d1196026427f853914b213920b6c07710f6040c43b85db03d205b44338217051b18bc2f8421781320a3443541e9820621dc2ed807710f61e4c0f4862f10d617cc04c8539084621420f4c103121e21da0edc10310ee1c7447a869301320e8c1d3820d10e6125c4af8669100d040e15a81e9100e040c40f82c10fda1c7434982d304ae09f40db827f019623d404c83a3074e083430188730c52076c433866d07d21e4c38982a70962251c2da84fc820707a403b887b06e2020403f83690eb2098c30f837305ee0adc15c866f042e02a4086811b02050dce2a8826306d21c9433a83730ade1fb4122807706d21d64040807f06e60bdc15b8b2707fa21cc28488e487fb0ff404c44ab84c602641b9836912d612aa0f4c07710f602641b98369053609844a381e9103e1d6430f84ab84ee06a42b741e981320a6c38e88f5056207a215ac4ab103e0ad416087ec83d3207c040807f041a0bd443985df03d10ad6255881f0e3a23d434983a3074e0ad42df82550b6a098440382d304fa06dc27e85ea856b0264255881f056a218c38e88f50d26251c14d82a7100e1e4c20382d304ae219c13f827d019606dc0ed85ea89571c9c46084ab0dbe1fb2255c24509551b7e03b83690eb2098c04c808100fe25ac14d899712c912ae03b887b06d21d6451d82d105fa0b243d9846910d605745aa42b580ee21ec23787b3056a0b0c40f42b580ee21ec23787b3056a0b243f642b5813201fc255899704020ad2354c6350c350476284851310e6047443746a187460e941fb46778bc209a436f41e981320e8c1d381d1052216fc27e41e781320e8c1d085370ced047604c852b16ce0e8c1d0832303ce127203bc1e906e60da4307856d058a0b2c166881f0fda1ecc04c81a10ec601fc03b80b501861d2c15a811d044507a6162881f01321d8c03f807705960b343f687b30352098c4b580b501861d2c35482b5097a04740c281e90439026604c87d08cd306dc49845fd8a262d922f5c20d10e5125e04c87d103a214bc5b343fd8a562d9a091c3af0b31026603b81dd0102094c1248123092e02641b8837306d20b3416282cb125628a43f680bb11ee1e4c1fe85eb043d048e24b812301320dc41b98369059a0b14165892b14521fb413183fd0579174e0b688668a7f0c5c2674497816202dc3c9849710c5048e04c85d30176048c43b879307460e9437a841311ce14fa2f5c12310ee026429086c50e4a19d4393868d0b5e16dc30783a306e60da42a8856d0b2615dc439894114da06dc294891303c5174e1b4837106e60b3449544978246107c43b43fd8ec601fc03b899a83b70e8c1d283a7092d02be2b7861e813321ec091887703b6201c04c86f505a20dcc1b8836905aa28a40ee87930c1209a415b82b906e2020403f8a4307fa0434057829d12850ff6304876300fe01dc59480b90e95026643d81db100e048c43b80990dea1e4a04cc12310ee171c1fe812310ee09240ee83a307420e940b68867081e1014428886308c2129c0a586b510de0c8c04c835087fb048c3f3887683b721ec0ed886b024621dc1fe841710c50ff60918877018224f20edc2db03b61c7434982490e4e230417e814b024621dc1d083a5094e1184431840513ea219a0edc12310ee172c4f741b5965e1064431416d87460e94502412383b61fb409182cb10f5048e0b681dd010206d43508123053e) (ReplayFast.packedGroup 6 0x22143bc884701d2223c20a885d00be1aac349824708ee11f45dc84e91141091e47a86930df218a44c188a10bee180c13f882b0196051a04ac19b12b1017e16d8ba6808706544428401119a03d45d782db032a22140ab8ba70d5623d434986b10ef2211c43a80e9111e105442e8ab311421be44cf896708f211f424885a504b6189c59c80d70afa198433286670d9a2c5432b805f048e010c04a4195919a2ebc16d80f502ae03a420b88b3032a2cac2f28ba50e4d06561f18bbb0329298e05880bd0e1d233605d8b1d0f7d13a62598507037e0f8c4cf896704b6032c06b83f70cc20ccc58a84e9119a063c5314bbd833e06cc38a4bbb88422acc4294bb991ea1a4c5dc4195832a220a4f5c2550b8227ac13f4bb986761c145dbc0cb17612ed60d6870097671f4c20b87dc832b065417349f988ee16f44c1862b13f209f25d8c5dd04f609fc0db85a51306189c23b857313d9051e38289490c5a17040a34baf81ea204c20b88088fa3116c3e84bad82e2283e1318a0e9757091c0aa82fc975314a425c8954974f055c4794ba5918223ca5d1c2cd10292e86019803504f52e7e0588b91817a24a437e4b8f858a20aa015c02b065d2dae0d6872a96b30b144104b4d8bf2113c4f9423989f213cc0bd8238812302440b042bb91961a4c0df85110df2259c5ce82ba96470b04412457f84c623b207dc8cb0d260b6c0df899f0df2259c45b825904b604d42bf80d70cc2199407d863895db158c00b800f0db52b16405840910050a5e160882a81a709f413f80d3052d298e18c84d290e700dc36d47ed8632013237cc69311ea2daa0cac51105b60652350c1b3033e1b9a1a6c2db05aa1ff20cac7270d1a1c7447a88cb0d2606fc4cf8967116e2e74274825b130600cc1cf857f060611f406b86610cca2c5407dc657048e2b1207ac0fb0542098406080f50bb62cc45328b1b14f60cfc5a68195128e21cc44a887f10ae22243f98aed0ab21be437886a081eb030407d82a1016203d42f080bd069a2c5c00d40f581f602c407a834d0fd903d615080df01ea072c5c747ed9166225a2f8c6350c3a186c31d87ec869b22cc5914081807600f403c807b0d86020417a42a5801e0cb207dc0fb1722298a07dc0fb14c602ec06087b915fa05c6161882481f7298c2ed82a50be218cc0608a6301762bf40138b5901f62d5c16184010f6903ee53d82a501be2d34477834d02e203ea5acca6316b22e544394b59867e2d344394b09961229da5abc2c30f6d2bf613085db054a2d5c509860915fa005453b817f02fa2d625aac24916752d362ed82a501eb037c07a4a6394c62d5444a80c116992e6e0cd801a969b2d345454b97859a1ee25a6c29d16ae02c405e8b4d10492e5614e85df01be03d44f08b9381622e3e05e830896ab298c5aa88a101822c8c5b3c29d01be27844f44b57853a09842ef8a130c1209dc00a800d098205f45ab8b598b860af422083d296ab02ec5aa4b578bbe037c07a89e106112d5614e841714b1051e0a382b8963b105c3da4a6394c62c74412829d016202f45a6c01b058224a43f94b1d94c6225c14e80c110fe10142718afd1111298e0608b1d053a298c4f480bb1699298e20b8a62969b24a45104b1d853a138c57e8b1d1647223c2008884963b138c14e88b315fb09a42f080df052602040bd827695ef20ac16288a4813302643da418184d20602576c53509b2224a0b8c13b02e20bd2575c197034e1caa54ec7bd059a228a311c0b1017a1c320b3c71d11ea2a720b1c16302cd139e2d0862309cd2a663018aa4951722641668a7d81761ee2531c0bb14b302c405e80c10e561ed449482c90fdd28ee3db870d059224a43f8429384d202045458292921308c4484408b811605820c0c1811475290e304896883030a640c082b694770a6415b823103b128a637e82cd0e31284e14e8261168a283e30480b1017a2ada502c14d02aa19024f0c5df13c127d6060888493d302c405e87149387182430d49bb8c6a2482354c5630d5126b614f89da86572c5c1958276837b18140de487b898221ea4cdc5a712521e6c49787849333173c43e46f5802a1bd24b2c5cf10a9257e2e787b692af02dc0638ab692a711ac47bc00f003223da4a7c02f09bd250626084fc927b158426f432b805a1c520d8c32b0362137a49dc6210ad6290249bc5d1102924ce2e688a29227173c448490f834a254a47bc0170e2d059e0b3808291cb133c49b83d8917f117c4ea487b83a613e20b8c07502e121de418832890e721cc200841510a921ce43e840910a521be2e685d110210ef603a83bc90d717442e7880a90cf17443c348638a5e14e419f44ef972e13bc4db48518b9e1e5a424c5cd0f39211620f8aea8ba711542e9481f871a1882403c0cb141d1fb622e847113a91f9e2af84de8fa311ac3a547b38a3e144c42c47ad879e170a2e9c45f0ba6003c00b830911a91e4e194859a8ec7003c00b80190e19040e23083c70b86040c2cd474b802e003c00c801a86530cac194872186f6005c00c83068e27005c00c800f0e011c4625e85c2864b0c9418346f583a623fa36fc03b007e0fea361c03b007a0a3a350c893139e2252345c87f08d21ed2334c61d0ac60d6622e875c80ef01dc1ac403780ee00da080c0770201186603b868a8bd701dc5c7423b80ee08ea2e9c07716ad086e03b821a81eb))) (q (ReplayFast.packedGroup 6 0x2eb45c6829f101a0a0444a813d083a101c42b8afb1752224c28b8bb305fa03ac07781e50d061a4c47a8bb097671aac357869311ea1a1c5d880ed03c901160f081e5144a06ec0224baf96fa273444b4bad92522ba25d3c0a917352e961608026974711cc5128b910b4a0baa5cdc5db053e29dc040802d02fa2ada17fc7ab016a030c17f4aa98f461f0c01b80b5155115f6239857c97232c545124b898bc20a622f8c6090be12e06130829b128d1a9e30185ff0c020b3c35386cc842f117410b4b7d88320cc25a1c0a7168626f259ac6150d3d266e13082770f322b0c2d3819b0f361e14124899b0ab2145c3c7834b16692cae58b8ac2919f065c0d387168cd716843144331965610043cc813d082a17643c78b310f062de43cd866b14ee075e3c185d90f0e0a043ce852d0676025c2de88cf09f229b400681d706de0cc25bcc78314fe0a7c3c38ab316d70a043ce4b3980c62b0a335c517049210043cc8275005a099c3ce82810aee12cc1a587870ab21e140cd8ac30e2e1e0405381570cd52cd6133879c86630cc402c809d069d2cae2008b1d8f32105c3cf4af185a20b6c16a87870f1209a43048acd0c3618745c584390c7623da56dc6090c392a56211887e9517158c102821e92b714e44ad4a7d88ba2df250ec609141e041447b4a0f88e227ee2b5861e93d7177c0e888e893af106444b49cd880227da4ddc42513ee1e52270c2d105f22bc2193c53309c2136c1938ada8e7315dc46588f50e7110062008043054e26ea4e0c1b713451f9e25d87e693772c5c05880bd003525be16187b892db158c10289a7043e0944032440181821002386c70d078e17645338b2f11f629940a2848d06da116c592444d8ac61132311c0630c452536031894b817a02c438c48b38cde0af435bc6b7027e0bda431c0bb0f7d1cc63e082cb0f4910060218401124d1c364318730880322cc02182ad0802105403180b1017a1c3453386da9167010c4938043054e105c4594927854e2c5c05880bd0e55249615388b3962e27a240fc2c90db91dbe153894c88e70e7c1ce862a886f068c0f743bf849e2de21dec2a7162e298a173c7a7057602d40cb81a70e1d0aee3d380b51701010e060804281f318d416482c10f7223f44124043808603e415d82ab113225b4162882504c609dc05880bd17350aee02180f90fae03d4406876f05560aec3f9892915d20a0444a85d717590a0616d83bd050103e60218a8b008603a4434883b0eda03d440687d7112e21fc07d889501f20b9c4a588b3112e179438e88f50d260b6c2c589fa85cf12e426382bb05ce1fcc55f86070c0a159c26f874b0c6a207a07cc04301d221a441d876d01ea20343eb889710fe03ec44a83bf0b7202c405d80bd0f72006c49288931296179438f86d705921fcc494896901f2111c21b847307b210141c68389062627ec57d8350924b16e4173c2bb13761fca15dc2c914f903ee16d851105ce1c7439382bb0d1a03ea2e0cb350c510e9e30485c107920f2c37c83a7040a187c2b5892a8df30adc54a82bc8087030402146eb8982199e13788ec8c9f275c1fc458b92920cec5db44e7859625ba24dc2c3105511ee16187fc889b18d44e142398a4e12e42eb823914da157c5434349963a00545074043808603d41a487c509ce24941558113089a11dc23d87d50bb203645958b1d017a004c373444d8fa60aac226815705b6270420a87cd04ce29fc3ed87d90aee18ac3a1873b0e82230437886eb0936055c16182fd004e163c1318277030e27322bec9f307ca189a273c34901761e8a248c62b0c5218044f943498086199c493834909220b34443449185560b34200857d11210d2616d834908ee11ec2488ba710fa1aac35885d901b21a4c33a89eb055617cc2c584ff0492220c2968a1510a622041d885990ab21fbc4948b6b04ed12461a4858b08f6287415585f3082a124442a852d111912460ab82db04920bf435886750d561a4c23d8a1d055617cc27f8477022603644f584910a5a2e2459c44918556216c273889b092216642ac87f712522ed413b458b85b60ef21a4c2db0b162e9c35586ad0d5e23d437c86f10d0e18a444185a10c06175c01382490556098c2f98a1504ee13fc2968881030e214c269834903c9162e22682db02ae03a412482fd0d561ab435786b311ea1b5c34386eb0c5618a424d839f0aea162c2d186030c0210541da83ad004e0aac1318277030e0f640f2830100421b34327804c924f199c02180f5124e202259ccb1d16570b0c0134b1d8c12098c507827702fe05f42e182b7057a0f3454ac13f0219249e07a89271745267e0be870e924f0aac3ab840105860b2440580270fc217644948a0e916f09242bb8a9505f9199e021866701761ed4493847708f61edc2ec80d905b60aac1de87bd142a099c3dd87af125e2e443d243bd877a22dc2d2899e924f02ec3da8667124e010a4edc26304ee02c405e895983361bf2493c2ab05021ef413384150f5d23361628026916f15dc2868a35077a23c445b44e7855629fa1dec6970e7a1a6432f81bf0a1a139c51a41d7924e0d5c1aa800d06420ef40eb428185b615dc140862a8ccf03d4330c0bb0f4d15f62ec89da817f0ccc05f44e9879a0432021c0431765091e590827c832b159c04a805f816202f43734043832a22142008195008622744668baf05b6) (q (ReplayFast.packedGroup 6 0x9fa588c72d0e6a1a4c460868d05fa2b5c0a781591722194a347c10106961a3c16582cd1622155450387f496230b1401382cb059a21ce14f8a7704ce061c0168b9b14a61ebc3f480b510e5281e53b81ad03362c42148c34b059a040416a82db004e0b2c14889db8f4e1f8426bc03709ad1c260d680b50e1d1a3e14f8a1485230b54013826905a2175c14f88ef14ee0a4413380a7005a074c20e86da8a87098c5d3434b86960b2c16282cd004e12d605d87a50556276a1a5c2cb058a0b343c28bb30f0107de16e82df0ca61a3c16a8249140e27cc3a984b50e0e1c242a186f103ed04061a581010fbe228c140829f10292c0e07781e28203040455dc2cd05960b145548026820304041a541fd844a088c0fe8252938f012402589c687af164c38486f10e5e133c1eb861091f32ab447c8aba82030a7c08082cd0f7a0b2c16287f715f2009a080c28105960b343f087a7058a009c08084d78f4e02d4581434b89ae0d2c3ef88a3154f0a0440a434b86960b2c1668aa70f450d2e26b834b059a1ef416587f715962be60808af886970924140850d05961f841a5880f035e2cca514c26314e50d2e2aa8bb10695135e26b87df04c22e9a26bc4d7114625fe16686a194ee2be40cd82cb0fed135e35082490672009c4bf80e907aa135c283889f161607e226bc2690bb61fec26b8a77005a066c06480a7052525fe13482490bb62cec16682cb16121eec3fa8101168d1a8651486a116161e3c42f80bb059a1eba350c97f0b0e09842ed8b55017602f40588b9305220b445df88a3113e092435089cd939a1fea5dfcafb0492015416687ba97272e4c38c817b14ed2e4e1668b3302f61bf24bfc78312fe1f7a514c34314522e4a5ddcba70fbd28a65d280bb017a02c42d38a28974b2c8c3d04b938bb62e4a5aac7a10f3a2d543cd4b5f80ae14c419d8b5e94b7177452d4661859a198227dc4fb07b12d8605881be8e3714e459880570e362d7a532ca650b6a1dba4dbc0bd07aa0d044db853916c11e360af85590f1a1c220afc24502bd2e4e29e85f296fb18242bf86f908820af25bcc1ad03361c524bfc0bb12fd017e06f89e100bd2c765d388a295f702ec16687bc882b246c0588414936f02c458b86da8397178406f89b703962e4a4e5c9cb0e39141e28386a0936f178406f89b70102072c574c0bd01620c2a51cc92913d127fe05d87ae93ef02ec3dd49cd94ee02c45b7497392e61e824e2c57f123602b4016830a934305c44b9c5db051925861bc860b13fd233645289e90c1205f415b474b8f121e843048acd005a0adc054817d0e2d1a860c68559069510663d181a70df910560d486a0872b177c4e241d78776020a0dfc1bf0342065c0d386dc837f1f0c0d6819b0dcd05c60eb840102e20f5420c8899037e061c1ca87d7082a083c154855b1236288220cc2cb02e3075c200841503ae0e543eb806302e22ba21f7c1590ca5047e08f8b7e872b10040eb841503ae10641ca818d1126061c53b880d03ba0b2c44c8281112a175c54385270972157c2b2874b174a181c131857f130e110427a8acd057a08dc57a439587de075c46688990fe60f5420c818714ee20341ca84010f320774013825712de044c5748b8d05022254092869f02960bf43558693130224c4336841d019606dc44489a110ad0fbe0eb88cd11321fcc20c818714ee20340ee8609171a0a0444a83ef0226086c57443ef8bae075c20c818714ee20341ca84010f3229c417e86ab080e1074444885715f62ee40a383ef012d23360eb8b9702262ba40eb8b970fe600dc466441987aa075c0df8899119a075c1ea81bf11320b2c20c463f833e25ca20cc3d503ae06fc44c8b9702261fcc01b8ae8882b27dc44b439583ae0b54412826305b6203416889cd112e0a7c53b85db11de0a4401680a702f6006a10fc5ff0c7d01965c08961044a087c064839500ca07f4054807305ee2b320ebc41908022c7420c81d6824b049422e80770bd6080c11141d7880228e4154829f07aa105409e878f16f2075a5b8c7c1016a2c5c5224a39883228e2522cb710f8128e651c802716fa061c200827704ca2b0c5224a3994722df25dbc10515452ed640a829b0fbd28e61318a3897670cc401345258ff214943df4bb1830e2cca5d7c2c90f81135e26b8276975b066c38c4b7d87aa2df25d3c2cb059a2b2c13b8aa9005a2c164b58b1716092e6e3dd87f5006e2c42591c2cd0f020b2c5658abf86621e1247fc3cf01c20fe2292c03702f10cc601b8ac283bf012c29281e4837f10041988b7d175e077c46381bf059205c63f98b2d02e1231e16882db05aa20341f8c027052b09843048acd174e0ada0dfc295101a1f5c0a98b8d05fa107409e8407037d0a560a9811305920a7c13085db0fae09dc55f802d0192029c14a81b7171a145c46341df975e2df43dc83f103be156e031855a87e30b4416d82d5101a009c130860916522e6c15b41df96fa2ebc1988401175a0fc440687d7048204f420e840710ae06fc17e80eb01de23fc341828103ca225428b8ab3112506fe42b86ab0d5e1a1c47f80cb01da077c0db81bf1342225247fc8f50d26259c44a8afb17610da6238836887e31ee42ed8261053e29dc05a8ae902fa05ec0bf819f052a23fc44987d704822c8c30482bd0afe145c2ac811f07e20d2c30f8895130e13f25d6c7d70fe6) (ReplayFast.packedGroup 6 0x40401981f90066009c15482c315962dc20fcc2630552077416381f904ce2c720fcc1f904c60aa40ee8ba6858f098c59682a903ba0b1c2658a67174e13ca163c2a902262dcc16580c31609040601984d9004e0b1c01982a90202240457d88a28203040401942c780660aa41ea82c709ce13b2163c89f0f360b1c4fb44ed80660aa45d284ed10be0b1c4ff44ed8552083439d8ba50de2273c2aa894c89b30aa41ea84d909cf1c6c5d244d984c62cb41548101017624040ee8a9d0997132c5d3885e89971cc4265889f05961fd2265c577042a12ae16687fa842b142c3c6410185522e92019c10102e200cc10a83d50c5e12ac3c184cb004e0b541528a5f16c62c2c3ed87d50f8a083412b8afe89971824571861b1716115c2af8aa2895718bc1558b0d054908560808171006618bc10a802705860b043d187c308d208641e9880115bd0b6651a88f109b10856304825f042a186c30e8b8b08ae125a10ac60913860f4c2b1861d08ae2a8a080c171006618bc0808215135e26c429985b112aa0b3c10c8a20842b00cc0b8862f0202297c10a80e90b0e0f5416c80270c060b5416182c1031211a410c86210c0a181c2a88249152e1fdc1e984ab0bd6005c38044c78bb60a7c14642d98c5e182412f861d0c362e2c22b84970ac6005c00780c8842b00cc0b8862f0202297c10a89af0bb60b640b84215806605c40808215004e18bc16181890c5e08642d780bb0bda0a34296829f04350856317860904be187430d8b8b08ae098c24b856311ee005c15586f9042a246a24bc56f0a92098c15e80a90df1119e1ea82a58c5e0a94167802714420b04234821911b2188430384598aca09e2167c60904be0b3a152c567035e0f4c490849709be181430382a4820305c4019862f0202116401382c305821ebc3f4846904320f4c25586211002181c2f580170db51166304825f0c3a186c5c587af08ae0b243f485eb15d910e613086f5138a13b4547418994420f4c21c861d0312186a21cc6050c0e24aa1e9c4650ad618821e2c2d1069a18241318acd056e187430d8b8b087215245194007896e001a080c41d02010bfe22b88f68313158c22b892a820305c4019862f0202062448682d9843618bc5a085af04322484167c61b0c3a2e2c2af845712560b2413c421b96d61e1a0c4c171006618bc0c4821b0bae2d0212fc46915b5086e29e82ab123106260b8862f03121e2416182c10f021e14234893b0431062631786090c3618745c5821908ae1e0447b82c90ac61e12080c171006618bc30788d1053e25ca077c69b0196259a075c7bd15f21fda04dc14f15b9011656a8ad080670f540b8810100660bfc263834b008a026c3558693113e205420e885f15661a3c16c88908137227c50a80e90fbe092417e814b02a61f0404d84e702a21fec22c8467035e28bc2b08a86813709d413187c1113e12e429387df0bae2a1c26e838f005e02d43688759143618642e18ab30ae20de41e94045806604043ef82ff098e0d2c40a8249008a026c17e404580661f7c28b810105fe131c1a5881501d2092443c884b0efa0f540a58153029e056402286950d321a5c36b86470e7a2b5c07581890436009c0a8860305ca111c3298639078a097c26583d881d7145c12480ef03c901160228027008f03ac4c040458a2e21e4425877d0562086c02286830d0a23d437887350aae156435382cf0c4e011c35247358a2e07a426a85a906322892022cad70089086e3e0818d0ff6086c368c7c1016a291204dc6b10cea092428b87530d5e1a1c56b86ab0d2621e4425877d083a217c04d85570d1e1694300827f04fa1b2406681b90c791a3e35588f50c5211dc5dc84f3880e224204dc5170d6219d435588f50d26164c2b984071122162c2de809a898f0b6c40a834b853e099c0fc42ff80661e8401982ff004e0b0c196c0bb0f810bfe155826301761f0416487fb016209dc05e8bac806700cc55d4291830e06fc26884d5014612dc18c8944806717e4080824900660e641cf8aad11f21cfc27f85170cea21b4165859509721fac2a881af09b500ce1a5810109c60a4416582c5004e1a3c0198a1505fe154413a8a8685ff0f5425c8527059a175c17f84f3035e2a1c26e85690ac200bc1968a6d156600fc20384c689e7148c3f48ab3080e1fc2263c7b70ec600dc05a837485ff12e426385f9059a09240b8848f0af215cc2ba857b09e613d40db82ff05fa053c0ac86d1089e18442248ad915de186405a80c306111b4639a868d16050bfe2fc85790af615d435586ad0d5e1ac434988f50e5e1a1c33a89e5089e18440f18599089200c4024804b138e0edc09a86d104f61ffc35e4033859a0a0c2aa803285071eec3fa8037168d00ce2fc82cd0492145c2bc85750af61d445c8844f0c22112414182fd029e056457782ff169a00cc0188035068a1d5217fc03705fd0a0e28b86ab0d5a1a4c378830505062e843aa42838492145c35886750b321ab43788acf0d5e1a1c2fc85790af62e443088449089e15d40b8848f083a1b3435e86c90d021b441418ad3076d2e4628b82490e6a1ccc460868d0de60bf4567814f02b203bc0f1803500de19fc0e38b5596220c161808305099d1d4628b82490fc21f943a88b11089e184422486c90d9a0a0c17e814f02b2190a141c5170d561ab434986f105062b3c31e80cd04b6))))) (q (q (q (ReplayFast.packedGroup 6 0x165c1c183b6842309a4150839503ba105448d80bd162e084405886ed030e1c042ac86a2865b09a414d832c82170b54085878904c20a7416487e305ff24a413b80b1095d042e08981cf05a2072c08581d784d21824566829d056e02c4361891b017a05f41ba810d00fa036c4a188b88217182408982d102e20f543c18acd05921e14500897103ae021416e861f0ad623dc08581090192002404142dd88ca0bfa0ebc2d10c1219bc29085e50e4a19d4393868d15e209243c8874502260b7416d8a9303ae193433e879d008a106c504878f009a2c0400e8716865b183c3a5891a83af1e443a282df05ba1944367824904d218241688171091e138c2bb85930b2e15441c1861f076e119422b849f0686100c47b833f0f2e2d241fb80e312c1073e0e580270f3e0b5441582db102609a4168860f053a233413b41cb804e0e24452841f00a9037602b89a306760d5c0e780dd03ad015602a838908ea1e8401388a5039620541f588a3065a0b2416184a910590fae2bb85090bca1c7434988f50e72189c31585a508ee09fc1f580bf1121072e02a83890f420a9c01381cb15ce2292256c62b0e721694300827f07d61212254c7fb16d2252a23ac7a1004e229416882d505b620b440a867715cd0fa629583e8877b1e744f5879a871313641c4415982b2093417e438980aa0b341988389058a0c121c4c1dd054e150a198c331058a1e22198c2cd0f020b2c55f430581761ea2108cb6114e9071e20d879d141227c43c74055804e071c452841f00a907de10881e480ab009c0e388a50fbe015445186310f4207dc1c4889f060a180c416832d04c60b243fd8405083629cc448885f053a2aca182c027114a14842f287271182092417e87250cea1a3438e88f510f21df40b8848f0c4e18a4096857b060a0244045859903ca15440c38ae506610e2601388a50a42179412487250cea1c7c378887910961df41c485a30c020ef4224c4490aae156435344498b422a442cc84cf06fe1a9a1dec5210bca1c9433a82490ea61c9c46082fd0e3e1b5c38e88f502e2123c08b8bab029a0f6420283170d7a2abc2484389804e229429085e50e4e230412482fd0f421c7447a81710c4e18a4096857b060a0cb2198c41b10bd0c1623b814b10f21df424783d502262eac20286430dd2121425484ad08560e2423a41f7804e229429085e50e4e1a3445182db03ee20520e3c4d9038d0b661658524838f071c16c405f880a106c3ea87cd15660a7402f42d985960b141668aa90f8d071e2fc8055004e18c40b8848f0492071c16c89ef0a421c74393872511f223d4460868d0cea0b3416583bd0c4e18a417e857b08ee052c096808b060a07940c38551058a0cc459982af07ae2b94224444f8836206a224c0bb13190f5e0758828877b0b2c16682d505b60cc426b87e0811700c404541c780aa0b6416285f913de1c7c397844f05960b3439286750de21c9c34688c10e3a23d4124852111f2009c3188171038e18a417e847702960c142aa83bc860b22ec2cc844714d1071e12483050ea6071a182c89b0f36274c0fbc2610bbe0a7453a818709c1071e16e82db049217e42aa88bb060a2b3c2cc84490d9a1a040e381e30062023c0fb42d9804e0b2c16282cd05b10156013805507ae136601382cd05960b1420f82d98a4a20aa02ac05505b21f7c3d08281102a098414e8a7301762ebc3fd42d980aa17e401382d909b21f743e284ed8a120b6c4e58b6489b3009c140850d10260b2c2f287e10e3a23d410682cd09af1ff426b87a685b30b643c18261053a0b2c53987c285b3009c28682cb05b2179438e88f5041a0b34198c101053a1e143c483310f010b6619a879e80ab015416c802707af107c45242d989c6161c16582c5059a0ef401382d9083e1f721dec283104d0b662aa84b30aee17e412483d680ab0b6402a8aa70fbd01562718587004e0ef42fc857700aa0be412486270fba191439e40558aaa15dc02a859305b61c2c3228812877b22743ec8771107e21b407d880e85b3138c2c3802705b2229444f87a10bca098414e871d119619740db8405112217844d242d9804e138c2c38577066a1e0c12482d8866b0a7408042d98f3e1e6c2f285550b09040613082cd05962c8c05d80b104ee02f4019c9590f49009e019802702e20404151c62f1215040601980270a6a040412ac5d913b9040601980270202101c12a41018552040212ac89103f30aa40d48b32820329945d24027804e05c4080862f00660aa448382ad1116100c42c402782e20404019802703f218bc15485ef055a216a0fcc171006610740fc421585921fda0fcc62f055217bc3ce8b410b6a251c05d81f905921ef2013c101042a05c43178033004e0aa44834027806605c4151841d05b20f0425982a9055a200c16d85770a0209542d286030cda009c34c8b2d0669095616d85ad0c4e095439f8947066b19d40af87e885b3139c42a42ad8a722462151c0330546268210ac171020218bc01982a9120e05c4019810109ce13641568171006608543178505066a0ef416d82d90e7217dc377861b0aa2273a273c53905522462156c4e30f1e0ab44db43bd877a1e1a26cc6230f2d0856317895b11a21e3c2bb8b81042a1e12265c4cf0b26164418b824d0c6d02fe3498739017e09fa1f7c6bd0cf60712163c14f07dd07e648087f68203) (q (ReplayFast.packedGroup 6 0x1c74202808f08e605a43f287f10fc203ec3fb81bd09220c4c20d87f515661fa20dec7f108ee150c20d87e88253045416481cb0c12044c0b481710f0e1e14094823f0bce15ec0a581bd0f0606840e782dd1562187c3cd85510bfa144c2c2412983960b243c281690f0e0454304808f02e2084c11e824d04921e0c10881a102522a2c16e8ab10c3e1e6c2b585fd0a2623dc38e841b0f1e0c1418bc4050f2d0c164208487079a03944a483f70f3a0ccc29c42138396098c1648785022a18240898169011e05c417e814b029a05540de87830422068412781cf05ba187c2b5821311ee0af415b82ff82120bda0e7c9a7005214f20dec1cb04c618240b4802702e2077410d8521055e1b14202891b12521c943cb802d0cea177438b81cf079e06f416e41158592044c0b48171091e023c0e5802710261e7c3bc884710ea1fe40eb824917560bf408a811701b2227428b83050e861cec3a0873f0d361a3436b86f10cea1d4c18982ff037615ec13e81e10b2616ac26683d885ff053450286c705fe0f9448183c308650c4e18b855709f50bfe18986430dd20bfc4814305804e05c40e581130f3e036444e8517049205a4409808f060a06ec2bd86270b4a168c13e86950d321b5c3238675156a0f62182c02702e2072c089879f01b2227428b814d02d2204c14088a110ea211c3bc8609091e023c502864301a61b1c37486950dae1bc4201830506270f0c23f83d9062610a2182c57d05ff121418b83c107b103661318609156202c44f4845704021be2069c8470ef2034c31484910b42168c18b855711c9034e1318875108e1de4247847701a610ac23f888f0bba036437c818f840227a2069c6430dd2194c2be8485062e155c1e083d90db2230c55584cf031e16a406941958f8606543ec4291848a0a44150c2a7017a25ac0588b170db90a4623981cb048a092411f824d047a18240b8848f0f8a1d343e487c30ca6190c0ca86e90fb217f4289871d0e3e1bc411087db044e061c1488aab0b121804313422784c602c405e86e70402130445942218d2615dc2568a348423009c0e581d70c1205a404781710f0e1d143c587830f0a068454582dd1562187c3cd85510ad617f428988f70e3a1c7c21588f50dae1bc41f5857c83af1f74492879e833314ac20a416983ae066410881690542077405d891b01622c5c20c416982d2075e108819901760c145104169842206640e5802702e209a430481d710c6148428485130a3e0e243d1874f0fb61f643e682ef05da05a423485df0972020c46c83690b860eec551843b094d08460cc8211038f044c1618a21053a098417f419982e2023c0e5802707aa1e7c0cc83bd0f0211a411085e50a12144c0e3839484431e24307872711820884160822684431e0c0a8824904410ef60cc82f985861e220ccc0270f3e072c0b882110f0211a417c84ff0a12144c1ca8199077a1e6c17688d90b050be60e582110f02023c23a82f88893145c2244545897e151203fc5df00fd00c61cc80308ae3090c28341038bc2040a140c5cd050114162ef8504889317e422440bf8b9a02fa069c5d501a515161bc85448873177c21c45438ba22ee22a0c5cd0cb500c601889c68a7f098c5be409187320242167c923059d14f61b7896c8a73173439c450b83ba2bca282c26b0de913ce22e8b8489c312f436544d98bc223fa26bc48f137512be23087d08953177c43d4391868625f2015c391005508c61188af488eb0a6c59541d78422072c04782f903ae0c1605d829d173d075e134860901760a740eb891b01620bbc05e86fd02fa169c15e86f913220db41bc80ae85f309a4304802702e2123c3cf87810f0611a412485e50e3a1c9c38f872511ea2304378867505fa1e043c8878b0e8a183c30f85510b2616642bb857b01221e7409685df089210143cd879706d2236425c8ae111ed0846013821105920be40ee8305044d0be61ca82f90a420c1220ac4b9121d0e563cf85210f0508460e5808f072a08421f5c451062e13ea1cac1cb004e0b2417c83eb0729100e31484910b42155c29f43eb82260a740588929017a284c2f0840514750e561648113053a02c405e84050dba1fc400985e106910be617c87f8860b0a745b0891a85f30a7451c426d8bbe2282108c2110f060b24113cb810f090846013879f0bca1c9433a87271182044c134860902e2092416482fd0f0a052c20287970bc2073c22b82dd0ac608144e186f9093e23fa0e7c61f0aa215ac2b1859911ee0ea4085c487094d023e16d810b011e02e63d380bb0f0d023e08581cf011e084416a87890f5202e415082d1136610144114211811e073c10881ca833309a430487810f3a0ef43cd8469165207442ef8987033207ca047c10b05aa023c1828788817309ac13680b91031023e08581cf05a2072c0b8826907121794393871f0e4a1a34378867505f20b4413482df065a182415c848f0f021e0c2348b770c3e154431d8599143a23dc3c2837d0aca1e6c0c681e103ca150404782268713182429085130f461f6423482b906d223645db432d8176075a085c1cb02160cb206ec75702e2179420284ff0a3e22ac458880b01ba200a196c2db05aa1ff43c382d1065a0b243f0432d8c1219bc5314035806200d43a682490a42078a085c113039e072c085821117022882108c2d505a2084419643578b26) (ReplayFast.packedGroup 6 0xa340268848810f00042e385d10f0e1e7c14f8ba4800b17141ea8081000a02ec04383490c45001641585c50102098405d82c3000902262e280bb010e21ac3ab8348810f0a3457e405f96361e0a026c04d10560b0c3c08a77030e266a026c0810c12246c0c3804d0432266a026c91b005a0f54064801501c226f405689c509e20fea01ac0030d222d9c450400384c217140408003017600162e2895f0f7a037c4f085f315d213ba001c2cd05922732000c001000a000c35586af0d2623ac02680b30bca00d42fe85090176106c3c48a090f361e3c3ce89c11261000e000805f011202ec0e5805f000a009c000808901221e7c3c1878500061424289879d03321e6a001c0050f1205a43c380270f3e072c047805f02e2123c000808901221e143c1874508d21b1438e87250d2623d433a893113020b9410681b7025e1e740cc879b0006093417e80870aa2187c2db85af0115024616080bb0f1102263c080890f45001604880bb00090246000805f0f460014044c2a7017a02c458b86fc800b00140b880270396000402f81d70f0211a404486af11d617942fe841b141213fc284879b0f1e1e7446c833b09721774536408980021e040448abe800723d428987910e8a01bc32186570cfe1ba43328221038a000c20280d681171d1404885970ae613d4298841b0f1d02260e580010f0205c4234805f0e8a0014013808f03ae1824247824505fa098c30f8551130e0224362871d0e4a19d42c988f50af6021a044c4ff0a12144c28f879d0f361e3c25c8a11062d021e362871d0e4a1a4c33a80890122166202fc00102d205c4247808f03960f540ee824900be0bc4002828101721484362871d0e4e1c94349869d11ea034c460868d0cea2e8423982fd0296022404881610116021c2cb8599010a079456a81e30ae615440c381b701aa02ec5d087ab0f7a1e943d4818904ae180c4c08629019611dc06c84650c2a115c49584bf0a9e07d40ff82b304a610c4052822501fe00744ef40d98c3e02c405e85b70b76181c37e810f002606140a481fb010503564ba850a81730004026c0270099017e124800102d205c4247808f0396009c002804d0a421b1438e87270e3e1c9434988f501a6230434686f10cea2e8423982fd011202442cc85510c12123c131805f0c3e11a42328457016202f449586f904121bf2044c12b025a169413f40878122022c0fb859880bf07743c582af0f02246c56181870b4e07943cd808b089204b2026c8630f3d00160008169017100060008005008b0b0c16487890f8e1f8c1538947017a05ca002c04d008a00040b481cb02e2123c04782490a420a04362871d0e4e1a4c47a80d311822e842398bab05fa0b0c50c8117029a2814414864d0cc619f400288271752113a026c00102d211ea022c49b0003072c01380010d5e23ac02284050bca144c284852109fe106c3048263009a28241ca878f0f3a1e6c0d484b915ca261c508404d88360f5402680870ede017a043c7d911162d7c42c404d8fb61dbc45640358bca14840b48034808b009c3cf81691026000435886750d5e1a1c35686710d5623d43498113011e072c0eb828111420b243fc80d3008a053402680d5111e177405889e90402130429f4045804e05c40e5811301b2227428b8a390502228412489250c1201140aa811501fa021c08c84470c3e15442b585630b3227541d4843f01ee129a043c60900b60224043859903ca15440c3861f044a2a7c4cb411584c618240c782bc81a723d4349857b0376091a022c517108e1de4089804501a503762ee84b90f5a2ef206ac48301aa04da026c8f50d2604cc098898304fd011622584510af900d63c380dd0f8900060b481cb004e0b2408a80010e7a23ac2f285210a12144c026879d0f361e140cc8394800304540b4808f025200d417e8155000100d60e582c9047a092409a804d0d8a1c7c378871d0d260a4411f804508a200d209ac2a1032901160e58249009a1b1438f86f10dae1c74349823f062600d630482a10f8a1f243e180350c5218ac2d085770b121f6c2688187044d00d62398481026a09fc13d85a504b2189c51a857507dd00060948115059205a40b8848f011e072c17e8117029a000402686c5080a011438f87250af61b5c33a8034809b1424289804c808b1b14202871f0e4a1b5c33a80350aee0114026c60905421f0c3ed87d9035e089a022c6c50e4a19d438f840505421bc436b831308e61f143a687c90ca6190c24886e90daa0842000c14d011e05c424785210d8a101438f87250dae19d401a857b000100d6239862b0c4e164c2cb85a30bfe18041c183d9090a0c041b3400183ba148436287270d1a00d439286750e3a1a4c202814d011e11cc08981690396183c0b8848f140a01bc321864d0cc619e433e87030dd21b540de8005008a084c4c1827d04fe06e406b841b000201340c981e4842712141ae83650836157455c404584c618244078ab1016202f423284570df21c3c1048a32800b11cc32186d50dd2194c29086c50e4a19d438f86f10dae1c743498405062601141088983092209fc00280d684231bc436b8313090a0d8c1e1860108360f641db83190b322c542648658808b1484362871f0de21b5c18984730e4e1a343ff83e50afa28d41e1841b008a1fb41ec41bd83ba148436287270d1a00d438f86f10dae))) (q (ReplayFast.packedGroup 6 0x20ac10687430e7e230434d865f02b222a44c082e1126202d40e081c313a2190c00e86c10e2a0cdc0328737113901063df84690aee0b6c30485250c3e09144ec80ad0e861cfc460867505fa164c2ca814b0a020ea4020889c815b15dc16d8a350c56169423b8217102e2274280815f017e1c1a032c1a111b2159c27981f300bb07b42df40418216205a00fc49b0002054c089805f011622842bb80a507c6204c2e882db009a1f7443a8779000a03a41ea8609083a01743a1873b0e7e2304324869b0de2197c0ac82fd0bce08f412287f90342007c06786430d820cdc39b889d1562159c032401f90ba211c3bc827f01e209ec2d4825904b601040db81ef123e13fc44e84e5066e1afc31c8021003d0176000841d02a6044c2bb80a507c6017c04588130ba205c424782db009a1f7443a88470ef200140748a350c5616942d085ff0c0202b413f827d019e033407681c10386121437186e10dca18f435e865700ba0ebc12681590caa1aca056c609091e0f5434a86990d261bc433a86ab05fa08f412287f90342076c05680b98c2e0192056c875108e187c5588551113a140426540a580be022c05240918fba2c5c0bc408f8ba21a4c47a8b210cd9022e02680270b8a174443787c50a5e277202fc05f04c201343ee829b011e022c3df408f816a0caa045c05f009a1f745c08088810f0b4416a83f0809b000420f804c80a70b4416d834d159a098c304891b056e00b4054899e809b0134000805302e217445374053809a000400280530ba221bc4358813091614b42fd4053809a000412481dd000a183c07483d5004e204c15782db05022284048888f0bba014c3df8469010e20ac34f860302960bf4355869311ea24c43148627036e02b2043c7bf0bba098c304891b0c3e037429281790aa2261c44e84c102f6036454d4053804e0a0445085dd05b60004124815305fa1aac34988f5083a217419d854313f2162a026c00100be01342e389d700be01342e385cd11421a4400080050c1e03a41ea80531056021c234869f114e1dec0b281d504c2076c25184d916f205e426081fb0309021e02685c70002001402f86910b9a228452580538ef609841ea860900a50136000841f009a05c402f80010492001430780e907aa1dec04585df010e20ac30180a5011e1efc234869f0296059417e81d50d5623d43148627015b11dc2b980ad083a2172056c33b13d9023e24d80878116017c3bd817104c2001400083d50c1202e4029c08705de0bb4041808f0f7e11a40b2861f0a4a15444c380ad00a6217406c80d7113903660c68a5280a7177c3bd83bb06762c04253899509fa15142de84c1061a27544a4832100a60fca056c1d302f1023e17686090bbe044c20e885d06762c044ca86f9011e186c30f8465093e275438284bf0a960a2a047c609130e15244ea856b164e2504105408b809a05c402f80010492001430780e907aa2284045882b041a1d0c16188c10f7e0bf4234814b0d3d022e02f88a10ef601340b880050002182405c83e3011e0bbc1768083015a022c3df84690c3e035e40b8487042d022e304877b0226054c04588b70c3e11dc232845709b227540868bbd16fe0ddc06ac02f0fcd02b6042848f0492227428385250a1a15dc000824902a6107417e86ab0d6214e433a833705f60d5a047c00500be0984124808f0159013600082d5009a107c415404d809a0b440b8805f0002001406a841f010f18242ef826101d20f5406b84b9010e03742bf83cf079a032440b894e81af098430482b7159a177c44e80d70f7e11a45bb861f0aa218ec4c389d5141e1fe4593818d14a6217419d84fd098205e206bc5df0226107442e833b1602265408680e302821c1206ac001083e02e602f80a5911e02462038000809b0b54026809110550136168817100be098400080a5000a0b44026805f0002092420f80ad8c1207742f0818101c2038c56688a1113a141c3fc866f1402131438a857f018613a2026c2d104c205c402f8001009a029620f808e8123107c000408f800a182404387bf0116187c23284570592275450087f88117159c044c2c90ff1021e304846916ee0da446c89d4809b013416881dd000a098430482b7121200040748acd01ce0a641a0805f07aa14ec043899d1141021e00282d100be0004124841f0c122b3444e885d0a0e1fe433780a90e2a00bc012835480bf000400280270b9a176c14f805f051a099c20e8a7880bf176c1468a82809b10740004005800a072c2e885c7102a2e3c0e585d1000a205416682cb13b500160e585c7000a22945c780050396171c01ac8a5059a0b62002c261053e00d40028b1b177500d60e585c7006a0ce44154035800a000414f8267006a02d4061841d10be1b6c16580370fd100d60008005006a0a7c3e082cb0f4a28a4503855510e500d6166834a800b072c2e6897f12650006001804d0002171c2e885c507aa0014437881305560a344808a1504ce20343e28089101e200c415892f05861f843d382bb12521c22002c003009a00042e385c5053a020405d80050d22218c1a481c6800b0004026829d0006171c2e785cd0009000e02680010b8e17442e6800310260a7401a4003809a00042e880030cc22052001c04d055600042e68002809b00042e385d10f0e21243cf805f000217142e887870b8e1e7c14f8851010e) (q (ReplayFast.packedGroup 6 0x55400288870056010c3ef8137102a06242ec8281114612e448680d9018a124c41540d984c603620c4cb7510bd04de0aa8005026e221a0c0c0c7016e006a0bcc5db078e1b7c47d8b2f14ae038421a843d0b360e8c1838b190e2105ce2ed83c70dbe09a419f88fb165e295c05384350c1a166c1d185c3097a0c1a085c10b10ae042c206885482cb183419440d9878e170c30580d9093e174a0abc3c7132a20c43c94155805607e45c781550056055c16582cd025e05940758281155105962eb8527097205940b4c0c50f49059613181af09ba0f741ef80d90b85055e01582cb059a2c220aacb8f000a0b2c16681010fdd052616587ee826300143e940f782aa217a015c0f7008603a40158131026e237c19f81490fbe0aa44804149808603a407b8131005604dc46f833f102a24dc0a4889e82ab108c44c414990be1474021804b05b60f1c3bf80c50f8209240a982fd0d561abc05c86870ff623240f18187036e05044158263018e02dc38c84c113cd050647a86930c0617044c04137818a04d63e082c914ee02dc5b787fa826300ac019c85f16ea010a015c02b058a0b2c1668283105500ae162882b00560b341658263174e0aa4554402b858a20ac16682cb01ee010c019802b026104ce1d18a3c80570f1c2fc812f018a0c5416d85d10e921eac3d287b10aaa09242bc857b16221844223859b074602dc015832f0dfa0e3c5cc410f821e045a098c2cd022e104406287ae825f03143d3403381ee0b341658a77018a02dc0638032821f1034087412b816e031c37e41298bb626b208bc0c50f6d043e06287b88217108c208888881ef03dc08b810f01ef03dc0858042823709dc1328a5482170014429888711021f4c085887f07620e442aa82491446232207bc0f7021e045e2e682a9120204560028882821f009c44382a905961fbc0d08b3281ef010c07b80050217221c44087d3031a1fbc16282cd104204063da80ff806e295207bc48f01ee16740028853110e22043e98555036a07a207bc02710c220cc429888711021f4c1c885f90aaa2324341868511ea1bc43978a4914ba0b2c3088311059a1fbc22987b5085a2c3c4f282db101103d6002899881db115445f40e3800a221206ec281102903662dc860b0c1a033e19483e0817f18bc23082ad051a16cc2d783728087001402180bf110a03043cf40bf85561e5406782ab017e1e841548783053e219c10d85d70a4e12e448680a504ea09cc31f893f09ba159430987230b85033e155879b0556033c3cc80bf0f420aa43c1829f018a0294139878102ae1e1c16d88670492086c17e85d7098203643c280dd0b720f241ed80df8bd6187a06ec8ed05f1036635886750d5e1a1c28b8249031a02e40af81e10f1e15cc06bc1b7144d033e15580bf0f4218bc230861d0c4216e4520838f07c102fe15582cd00bf03143c04043800a017c02189f4817315640c686ad0d5e1ac437886870cea13540f283470b31010e02f80c1000a017c02180b9124e1f4a05cc8090ba2100405c8887051a175c140888281730b2c56582cd096902b6140880880bf010c00287950f3e017c3c18b39148e246c05b88ce80bf1e1c16d8b230f42017c3ce85d7049228542f9828d0f3613fc29687990f1e0ec4062878102ae0bf435886750b3215643c289290149017e43384e30435010e002805f13ea017c00280430182176c443828d01e9010e1308ba7000a017c4fa805f0202077400285db017202b414680430182220c5ca8998815b001408080ad00bd02e62ed85cd08020a34056c0c1110d017e00281010f2a1e7c3d085db00be1e7405683c7018a029449486eb144102b628280a5818e02dc38b405f898e1e6413085db168a29ec052879700be10243cd85330f1d02961e380c50f020b0c3c4891b012323b4304808b82fe255a02fc0870bb609843cb898b0e7e197c51881b7151d01762ed826c809b062c25b84d0800b000420f8004808f0a6c2ef8b3e803f0a6c00f85e104ee2c5c36180e1005a2ada020c54d0306131200ec60904c60adc566829b003a09dc58b86c3005a02a41bb401f853625da00ecb8105362c9c1474005809a001400080e900be022c40987dd0ba205c4052801d0bba007c3df84690122010412287f903b6017430985630ad6275424380ac80830004002805f011601343ee88130ba205c4052801d003e1efc048804110560b6c05c874311821a6c02382fc80bb187c02e86050c0e05e411785be81730004074800500be022c02687dd102617440b880a5003a007c3df8091008220ac30184690bba0b6c31386290ae611dc14b87f903b6017430985630ad62754056c3cd088a239c1fc405d8c3e1814303817900ba2d2a020c7bf08d21dec13186090a4a187c1078987008205ac08d83fc808309d423486090c3e01042ee8179098207342bf84fd15420fb42b7838b094d007e24d800102a6044c00e80a500be022c40985d102e20b6c02687dd000a03a41ea801f05fa1aac34988f5083a217429880658a86162c23b85bd158e18aa020c5dd097214ac0d4857f074a136a00fc23d048a1fe40d081db017206845458b690c1217743bd861f0ad627544208487079a11141ba857f11ce00941ff84f109d607ba00ec0a507c6017c04588130ba205c416d8001009a1f7443a88470ef20014450801f0f7e11a4048841d0082) (ReplayFast.packedGroup 6 0x194062804301d200ac032834100b201f4435804b004a29c404e80bf019e092414088db10e2223442187750206226a067c80b0bea204205fc06500860b4416d834d08da014c3ab87a704c616cc16487e10cde255a04ec86b11121db441d8869118e2e34449880d02060bf202cc53300b1022e44a82811019014e025802500860b4416d8053118e0d3423683c504c60adc2f480410afd019604e804b0056022c0218131000a033c43f88090a5a0b6c2e8824911b61aac34988f500c90276015808b0262010c074829f14ee29fc133802d013a0324002888111062c3c2b887ee813b0a7c00a8b428117010c4fe804b804a00ac3178a5f009604c448880ce8097118459e85b90c0a181c013c3a307c20c743904025804e00ac06e804301d200144438025018a04d40254027813a00ac06e8129004e02fc16282cb059a20ac554802b008603a446f833b06660f1c2ec80c50f761e9c3de808b16da28b423b86ff01de0fe205fc63316c5022e02182d105b60d344068263017e11b433785c3056e081426240278056037404e81290bb2010c07482c51056098c013852d06760a242de85b9079e13e40a380e50462050c15b4027813a04a4437802701161f4a012c5d9078e1b7c296833b1292009446f84a901c20c9204ec02b01ba010c07482c505960b344158263013a03d406287bb0f46092407b812f050203ac19d88de81ef176414f8b3b04ce1a8204ec005059a0b2c3f787b5161e027440440f58bb214cc53f8b630eb6127c2e9827516f502762e880f480b30c8c012c355069e0274012805881bb037407b8043021e22642068890821f010c166810e81ef00ac06e80f704ce045c091c2750939045e08b87df058a0b2c1668aa91055045e01580f7008603a403e886b01ba045c43c884b0efa224444f881504920b6c08182fd02a603143e041038a2e040a08bc86b008600ac24785f9058a0b2c166882b025e0a0c124811705b6145c2aa88f901a215e42b9857b0246184439687330d261bcc5d08b54824714b427b8249088e042c51381b704f60d1434c86930cea1aac2cc82fd0702053c018410b8b7a130409941038d561abc358869311ea023c06986870cea19b42ba8ad704b2260c12d863d08fe120c32086c90aae048a07bc04301d200ac03e80dd009617e402182c505960b34415812f07ae045c16d80d10a822aa206ec08101ba21ac07ac02705961fbc16282cd020220aa06ec02b008603a403ec5db14ee0a7c1308a8f02f601f413381d880fb0a7c2ed8261151e01f411b8a8d11dd033e002808a80ff14b403f40bf859602b616687a48103221c489802680971f7c06e88a2806700143da402b810202b407a80ad0066033c01580810c12036408982c90ff206844b481cf074100ce04080cf008602fc01580e9015a012c01980f590560b0c06c4033878e18241318969074200cc2f082af016e2ef413b404b815a020444e80d9008600ac04080cf015a225c0ae87dd10ba012c28e80f50ff2126c3048969089a0e8207ac0b905820b24168882b0f7e098c2f840cf805602fc1f180810ef6010c0748005110a28dc230813307c203d446c80cf097a0ca408184870e52239c41a40f5810202fc1f1802b000a28dc44280c50f7e11841f088c5071e187c304849a81b303143df40bf810221740218411111d02e6120818d137d02b60718081815a020401582a901721c340158081015a010c05f882b0172036407a82c305520b9c544811681eb0b0c2ad87b881b32e0416080d8817f0aa40ee8b2d00c6031448d80b7034e207c20c40b985520a8c05f40ad810202b441580051456030c05a80630e5502b65968063000a1fbc52a808785921ed2040c081010e00ac05680050fa6010c07480c50172126c3d140ad8102021c01580ad008603a4062810b017203d446f833f0a4e12e44aa8a2081eb0a7c0bc8a15067d02e61e385d901ee15fc46f84b9067d02b6021802b0102021c05c85d90c5e0a344868467053e022e0568882810f010c040802b010e022c41580b9018a0554062842312dd022e30485d901d2098c05c83c70afe1b7c04585d9078e1b7c131860914ee237c4ab86eb067d02e605c80051529021e040802b010e20ac31780f5078e2314230816d07c103d6002862f091e0b0c16087b50d161fbc10c880107a62b0205cc00510a5021e317825f0c122cf430e8b8b0c36001422b875d0ac6125a040c02b00860204043882b01ea02e2085c461167a033e2dc86050c0e033a07ac10b067a0a9426380c5047203d4401828110b502e63e684110fa9021e085862f059d0206043802b0086020441580b9026e03140aac2c30f5d04de05c80c501eb10445ab40b981ea02e408540f592ca009c42940b98c5e123c040860f01d203d401387d311020c5412482c30f6a1a2c10c869f0c421814303814b0eba0bf42b580b90fdd02063048081167a042a040c0e9010221ac013887d0822214a040c2630bb60a5414f8a7705de02045478a8d02f60a4c21c8a7a810f010c01582d5010e20aa07bc3c70bb2182413488ed09720cfc0b9846102ad03660ce87f2810f03a406c82db05a2021c56680f70eae239c317862d000a20d41e3880881ef0b6c04383c481b30b6c04383c50c5e2b1446340338c1620c2015c02b15ee00d4015c04302aa03dc01580d90a6a09540aa803281b3)))) (q (q (ReplayFast.packedGroup 6 0x118406380b704ea2d3c08e87010ad602fc3378201027e0bdc03a822d1271036e16680d10f79036641480d105861ef2069c2e901a5033e05b8929019d035e3078b34819f031c38040bd817a001405b8882817b045413080c70e0202f414d892c817b006c45080c10f3a03443de80c70e021f6c06780bd01ad016e1e483dd00b502f625e826105860b2441487f709c228a410080bd030a0a1415b40d782a6171c44d82cd0a36228c2f2872711820b0c16488290fee182433782d111e5033e067821481a3031408a40cf835a066c38040bf84ca1d645a782bd16fe08042b740bd8c1a182c389405b8b7a0f2c02d830a80af015c29881f0808b01143ce40b981e6029c09c40ab86f600640078017060e0c2c1f040a985c60502032c60b02c9017e35d86d2808b009404880650e8e01142ef804108c2017c3c0810b014a02a41e3866705f102a605284610e8e042c13085df107a02a41f085b90792037c4a840a987ba0c7452085c280bf031404840458122029404880250bc602a43c1805f0f0a03145b480450f01017e02f80908153077415780c5125225443c0405f8592017a04ec5dd078e170c132813280cb027401285e301221d1c03285dd078e0cec4a488d5028a123421e84350266042c13285c2813b20e40124091800a1e52047c45b12a5006e2f1801a809702a4055804a8117145c37988eb03ce1792044c60b0df1021623083e0810312740cf81b306110196426888f00ca1e7a03fc25705a619b203eca0f0cd2186a032c40d112d007e2d086f6803b09a415c801f01ce0072031c2cd058a1ea202dc23b09bd01660c884d080ab2ab42fc887880a707240c2404b8c162d72020c3310f41000e00280030f6a02ec3ca4003800a1e5400187d305920a8402240038226009400288810eca21843ca80030082123c2e3851b0bca1c74393871f0e4a232c47a88c10de219d41648bab0fde0b34443824905fa0b0c0a5814d1042098c52c829d1012012c06988830c861b5402a85510ad6158c02985990eba0ea41db845706fe129c26784770cd50156304861f08ca115c3af875d0df20adc15e84bf0a9e041c2c082f680a720cc3b285510ad6158c2c985990eba0eac21589f2809700942e380fb060628b2021c01100121c5a001c2d105aa0b6c00180050f2a2084404802b853a1b0c05d8acd065a02c458b80bd0ece007406d810c80070b6c0018809110e0cd40154041804a171c20081710f2900ae01285c700aa1e52012c01b006a0094015846b0742118415a805b0d521fe2015c035004a006c01580430082225c206888f0b360c7415a8968808300d4012802b0036016430f804b008603a406287bf05920b0c3fc882b0ac615ac131805313aa010415787cb001a066c100866f05ee01d412789388097009401a801b0056012c191805b0ff2159c0d787e7074225e202dc01b004a0b2406c404b8036009406c804b00b501762f088ec80b700d4012801b0c6a0b243fc89b505860e8441585631385012e00d804b049209143ee8b810ff1012e00d889d009609840158035004a0164230804302a61dec17e86b10cea0b243fc8b810c3e1f742a885630ad6145c4ea8593079215dc09988a100ba278a02cc4610b72263c15a404b804a006c025808880a7098c05b8b7904ed00d600d88a5171e006c01a404b84c200ac00d82d105aa20ac50080ed008219bc2dc860d07c20c744ea40418ef604cc2d985b912ad0096071801b8056006c01285d9166100960158025003607741548063016e031459885b504ee06fc1648418804b010c0748025027a00ac273801a804b020400d81dd00560aa459885b5174d006e015804301d20094025806500b2176400d88df06660cec02087d70f8a0b6c02983c70dbe03143d182c310561824131857f097a255a029c15d0fb61f243a687cf0fb2161c39b85390df61aac383873d02b2179c24c83ad0aae25ea020c02b00b201942ec83c70dbe00940208a7f16c61d6c13a8617016e0c9a020c043009601940158059018a29c400d80e911be0cec045886f06660f1c2ec858700a6092402088db10561aac301869311ea14e4314881108ee193a020c58710de092446d86ab0d5e1ac4359869311ea14e4343867510861dd4408889b15ae034c5d180850092056c4c480b9137e016c2a887f7030e07f200dc06500b200ac012804b0082006c2ec891114ee098405b808f018e1b9a020c07f04cd006e0158b0b004a019402c85d9078e010436f804b0086031414f8a7704c202dc063801b012220ac301807c811f0f1c0bf85c30c0a181c30a89ab003101f6062824911b61aac47a8a350f7a1c0449482148037006c3dc817f0cce126a020c2d105aa20ac304826911da010415b405980560194025804301d201f4435809d00b2175c29685f3017e023c0678123081a092446d86b10cea1abc34386ab01a623d434986b311161da441b824902ba145c56b8ba3010a01240ad8989017226fc02d85510fe2061c11182250452094a067c043081a202a047c04301d200ac032807d0096027402c80bf10d622245c6880d011e0bf40628a70811f0344434883b0eda1aac0818693011e224c13d85730972035a05fc06500960094015804305a20b6c463834d08da1d5c13182b7046202fc5c384bf0a96289a05fc26302162d3c4c38a26813b1f5c20687d480b3) (q (ReplayFast.packedGroup 6 0x30c00f812680cf01d40a08795084a059a006c0550fde0b0441082cb110e182413182bd001a082452a400d80aa1fbc16088210596221c3048263057a08cc1058077001a05f40c18b4f04ee02ec1cb879500ce1d7403982f7050e15fc1e680ea818729f409384710eb9015607f8821058a221c06180bb14aa29840cd812505e20a6c02a81170276048410e81fb05e900b603d802c81db051451a40eb882621f206cc1850c39035e0bf816d001d034e1e4817b115d033e130807b0b8500d606883c70069013e325804e813b042c04e401f823e295200cc01f003218240d78005149d004600882c68137004404d409f8022058204bc0111179020600882ea80df004451f40698022190a030c01100dd00be00889d0805b0364083401f804a001401685650b6e137c00f831f00321f4c4938853084e1e5200fc5b7005a159426f838d063e006400f80b50162029c30485b90c42035c0b78179024620f200fc005005a16dc2b284df071a006401781350c12077431286070b76208416087ef044a007c515402d8c0e181400740198c0e18142db832900c20064016819f016e04a200cc6050c0e00b400b80190155018626f8565001f005c00c800f015501563078150806f110422185c2803f12f401b8a9f00aa018400c86250d12007c093406185e6080c115822300c2094a02ac4430221007e54f809f03f6020a008c15b00220154528801e80ab01a400f85c700220154036ca0b0d8901ae1e38b2480d301a443685130a2a140443a80ed109d01a603485090a1a21d448587ce80d313fc034884f0a46147c3e780f710e901a6040832301d60d541a781a9036603045ad403581c20fd200fc0350023009400885090b92025c069836106be0d6c036806b00d20e741cf8399000a21841e38163018a04cc577801f04921f3c58b829b100a0b6c589855105862d3c40e401f873e0e6c1cc801f11f1025e0128417084a025a008c011109e0094213841b012f1e44060886080f319143854011804a0e7c1cc809709fe033c03c87cf10da0044564870a812f025c069c865000a218401280c108261e4204bc00510c203841e380c10f22031c05b80970206036a015c5d101a50076015801c8313083c1d3418582c61a2a0b7c48f02dd03e625380f88303121c07c417f88ae03e20bdc45501f105e625180f882e7122407c417188be03e20b6c46501f105ae23180f882cf05ac07c416588d203e20b1c46101f100461248010804f16e43028607004d02f60d280bc82b70014430415784a2093c041409781a2038404b40f981f20014062887e81f32e5c07c405f86fe0c6c02f83b681c7038c0c241558a6e26a207ac0cf01e9051e25e8130810302dc04040f9804a03e44128147018a25ba07cc147113203e43f985e304c618240c0814308b6290a07cc5e31132171c0b880f910fd053e11f82d705f9009e2578026829b037403d826b0b85051e002887e828b282c48b405384de081c0294143802a080401b86f880b70f1c06885c28013002402d409d801202720a0c00902c502a600480a8821700240854133801204ca09fc009147904f60048b18827300243b34137801220ba09ac009060d04c6004830c825f0024185412980120daa091c0091069045e00484a4817f00241fe40838012020a055c00901b61c5c1b5837506ee045420080ab017d036e004836b06ea0ddc07480db0e32006c04289d481b7001439580c501b503f607e82d1159902ae24784af015502160048717060e0c2c20f88d7010a1caa08ac5c7004902f61f480bc813b027405e405780ae02f2040c0810179042e08580bc8227296c05e410f969602f2023c0470179043637580bc820f23a405e4103895202f207dcb69017903de2f780bc81eb238c05e40f3942202f2077ca6d017903b652f80bc81d7127405e40e7929202f2072c1cd0179038e0e980bc81c30cec05e40dd898202f206cc1d1017903462ee80bc819f14c405e407b8bbe02f203cc529017901c627c80bc808713ac05e403f89e202f201ec4bf017900ee25c80bc8073138c19f400980120092009c1af097624f2008c5130b2d002601e80390efe03642e5803f0026002401d801100e2010c48e8427078e0fdc3b0894908ee02f42fc80e302ce1792038c0c1007b00e43bf80d90b9600fc009800900760044395840501c21dac2f283f70e3a11dc47a83528073033c01c8761084e03043a3403980e200e43b980e3007900e6230803f00720c8c457835107920ee446c837a807b00f4038871f0de2004c004801101a2118401f803b078e23ec2cd89490b5e0c3c05e84b306e101c606c85cb00260024008840111ad00f6038807b00f203642e585e501c2245401f803d01ba038c3b0850f0a32103c3bb87730ed6177459b40e389fe00fc01c83550646144c3b940e189fe00f401d840508361dac3b089850a1202f206cc75700f601e4038803f00760364070800511f62452070c01300220024012891d007600f458f40dd94061d3a06cc7570bb6178406c40db859a1bf206cc77b0026002400880cf01a3030448e40cf8026002400880bf800a1caa028c051086d02f606c80db114618241318115017a116c235846f0e261ef416487f7040a02dc37c40bd81b6228c06c80bd0c12006c4b440bd81a21ef416487f701a2036406d88a30c1202f40028883019e) (ReplayFast.packedGroup 6 0x23d400282d505fa052c01a80330b320ea42e386030c5211dc24a818501f100d63d4801b0f7e02cc38e88f50b8e0b92019c5530aa2092400d87bf01661c9c46082fd0f520b143e085210e4a19d438e88f50f561d242e386030c5204b401a87af0066015c213809e806b006c3df85c70c5211dc00287b5006a1edc4b180270185008600287b500c6020c01087a2810f030405b80c701b60292010ca1f00361efc00287b50e92098c06080b704ee1e0406380db0176169c0be87bb00420b2c3d387c100f614fa041c005010e1ed2028c1090272049c02880828277001444341358082038426f413387920f6c06f40f78b72031c09580b0813303dc04c40b5871e0e4c1f0402f816a00ba067c0cf005d01f603e802e81ff03fc017413193f600ba031c063005d04be0d8802e8257050c0174129841e29aa093c157005d0146028802e801300240174125925200ba07dc0fb005d012e025802e81bf037c0174121877e00ba08fc1cf005d047608e802e8237248c0174117945200ba08aca8b005d04465c0802e821719bc0174107841e09c2082c20f1441040e500802e8203081401740f78ac600ba079c561005d03be100802e81cb15a401740e18ace00ba04ac1a3005d02460cd802e811f06b40174073834200ba038c095005d01b607080ee808b0384068807101e606dc2b98246808306bc0174013802600ba015c041004a0114284802b0f120b540368a8080bb2ac4017402b8056011401285e301221824040878700ba00ac022802501021e1c0488073048a09240178b810f0501ce30480c30aa214242cf402b804a011428485770bc602442fb85f90c061e843c486c50e4a19d4047879b005601cc01782450b261544061408f81ca1e1c01280450a121b1439286750e3e1bc42fc87a10c061e242d085f70aee178c048815f005e02d402ec24b00ba270c30e8547011d02d60b180c313f615442b1800f099e0c3c05a40e5804a011428486c50e3a23d434985a50aee045416d804f04fe18ac1f38796810313b4012402b804a178c1258091008200ac040808e819f08043378a0d050e07ac15740c382c6187a05fc0c108261e6a00bc171002d02f629080248177037409840af834a00ba056c71d16c9021e58b812a80bb09a426b88b5078e017203ec01902ca2ac2037c01900560da4040835880b71784061404f8a1223d434985770b9603b42d2853904fe201c315402f800a1fbc06287a5095600143f780bd0fc6182401285e3015a00bc060804f0c3e02ec0678271018e1fa405f86dd123601f4157404f804a116c0b1846b04f210843f483230fce02dc05f402f8fde05a405e87e304c61fbc03780e5019e15bc1be8551015a1f8401287f50bfa1c7c37887270c92230438e86930a2618243f280af029e03dc3e182a10f0a04040ac805b09a2133c011804f010e03c40ba802e80b702b43f084b10b5212cc336805b0fe1040605682db0fc103de05687e1004a1fd42fe8727118209244ae40af82a602ba072c06f017a1f8c304836f06f2031424b406f804a039405e87e30bc601bc5a740e5817a1f8c304861b017a1f8c47e860901ca02ec5c5849681cb02f43f18609139102f615880bd1441036625e826f0b85033e0128427015d030e1358710815b00143f780ad015f03043c240ad804a02b421387e8815b00143f780c10f0a02b40578025084a104c0b187f1078e04ca057c0050fde0304056878504c20094212841302c6009c3f8875b0b360f1c2f0831d0b86130c05740bf833e2c1a03ec4bd00f902b63fd80ad017b001406287ee8177157c22c40b588b6264a01ec03d0a9d02c61e5812e811b00042098780800303a406080010f69022e0d58154810f02dc063812880c724a409540338066009408a851f0766093404387c100c60b2c3d28079018e00942f185990b2e15442aa85770f7600ec05e81af1452137c00480c100ca033c15740878766009428f80330686108412683d5004a06140438a210c1227642cc870b11d602ca043c3d5030a009404387a905aa02cc39388c102b203043c040878bc618240c480c700e627ec19783e080fb14dc49f407392460474037c24b02c5015e23e8479120a155c037402b8032187200fc01f0fde01cc03e801f0fde00ac00c8b8b00ad01f6015807d110e020600c8b5080fb007c0a440738596221a02bc75d010e117430e4047807606a4153815500ae02c4072872a80570094440801f0fde01cc41080471012172c53582db00060b2c35a88870592057430480d88043090c0c685130ab201d4362808b0e3a1c9c38f870b0e7a00ac34686f10b32079454884d507620eb41da80210b420c6c35c8080808f220400f87ef008e1f4c001842500e9011e00f8a6b00e6208413188810a261fbc2ac829b0d8a1c9433a85930aee246c02380a715d501de08d80b515d501d628986c501161c9c38f870b0d1a1bc42ac818d0486079426a8599011a00841a3805e80e7293400fc01f00e6221a00fc0750c36188430286070eba11c400f407580e6221c2b585630eba181c03e801f8f6a007c161882080e7007c5ac406786da0de42b6401f804a019c443801f0c0e248430e800302fe03a426b4067859a040202ac11513de009200fc8870c12221c30d8b8b0ac61d72006c10516ee1834006801f017e29f200fc00d00aa1fbc165888700ce))) (q (ReplayFast.packedGroup 6 0xc09480250b8e20cc3b285130ab21ad42f282c90e3a1c7c39280010d261bc433a80770b26028414d857b1012004404d867d001201340e2400984fa2e7402c8b1480070094443804b0006001c3e980571042171c3b2801d0002002400a8927022201cc01588090062047c0a988810eba1ad428985fd0856024c2c6858f0e3a1c7c34988f50de2189c10f85a50b4209f413f84d1099e03340bb8023012e017a004c0571042221c02586090011007602b80ff1041003602b8821110e00340124015910e015c41080070fa6182416882db003a2022001c0150252007c01285e304960054016800300ae208400387d301fe03a454288870222202411e8073022a220430480250012035c28985fd0eba2d3c39285510cea16442bb841310fa03440c083cd0afe0f4422280c911ce00a41ff8083008600fc0284037884a0092016c23d000e1f4c4438057104200942f181290236047405781150496035a00ac025002a00b42898880805b005427f80070fa6221c02b88210c12009401e80e10aca157c3ae85090a3e00ec429808b00b604dc43e802d0816035c0d48047020e261c064872b16ee014c08782f70b660252016c03b005a01ec2c18037046a0bb415f403d910e001c3e98057104200945a7892709ae002a00ac0250bc6005401e824b110e015c4e18820807b00942e3855100f2166200ac025110e001c3e980571042182413189270056005444081a912360a6c40482db00162d3c46c89d9130e15943ae85990e0e211404c85370302013c089400b8352007c06b816d0c2e017425d87e709b6002c5c140318352047407f811f01ad005630485c70bca1c9433a85990aa2156430f807301ae059408f4007910e015c4108609004a171c05e80151102179439286750492012c03a80070b32165c2a885730aee187c06b81010079001e44380571042009405e80151102000c2e385e50e4e19cc38f86f10e4a19d4124804b00ea01843468ad710661d940188187011e02440ef81e501560124051805f076e001c2694031910e015c4108025017a005444080030b8e178c2f287270ce61c9433a8249009601d403082630d1a192446080e903ba246c15780ff0002054c35a85e705a20b7c01881e301e202640db80cb1711018601285c70aae16641c0838501fe00040a986b501fa0462025c01f157a009200ac887004a015c41085e3003e098c125801500ba2d3c46c85650eba003444380571042007c01285e304960054059804a80bb098c06b817f02ca0224104872b03660352025c263023a03fc06b817f0202022200ac01f004a178c125888700ae208400a811d0096035a00ac0b3002a295202bc887004a178c16182c10002015c001801900de017202bc02505820b0c00082b10bc6007c16a8603110e171c3b2806b0fa6044440480571102092c07685fd0e3a1c9c38f869311ea2304170807f12622a94172815900d20184374867f090a0714217825c80d70774074888710420b542e385e3003e0b0c16080010492092c04f807d02a222040a586b480b703440364039807202a442f4039807203a441e8845078e10940b1806b07460f8400c80a71006178409e805b10ee02140c083d0814f109442280e9107a00e40b1806b0032058c04e850905b6013c056403981d220f442283c7084a05c405a81230152217c1d183e1014e0e1c04280f90172178446a8039021a206c1618064816b1094074883d0b8e11dc42283c7014a05c4054885f0f6602d42f2871d11ea2a645a7881a81670b2400040a9908a018e0628062814b05c4469409f82ca05ac09d4099883e03aa04ac17311b9023628185110fb101be0b2846f049601bc0014083812a0482032c0c50001018e166800080af092c03e402f82a60002010c2af024a021a004c16d0261000600487bb0002006c3df802f0042140c3928675014100be00d80b30f7d000601787c100121eec2aa800080830f2407b4001800a1ed400d87bf005e1f0400487bb004202cc38f872f00021e0425985030de2133c18785f90c22111c2cd84130f6d00be00d87bf01661c7447a8021005e020a019c5b9026500be0198609000a1ed438f86f100361efc00487bb004212cc281824b005d002602b800901c21f0400287b501ca03cc49583c90082021c13284bd058a1ea4306811701de036408582bd050e1ada004c01b0f7e00243d380b30e3a015c00287b500421724031808d0f6e01040608087078e137c26d826500ca0c8c05487a88013015c00287b500361efc0108063025e0104060808704c2137c26d800901661c7447a8065010708343d440658082045c03280cf0b85018e00287b5097a021a02bc01b0f7e015c00287b5018210943c0405780ae0b2c3e040578042001400d87bf0032061428482450aee02cc392867516a500ce00289c301322b6a010c0050f6a021c01082cb0f82008401987b7003602343df403384ca037400287b501a20f1c47681048043006c3df802101661c7434980050f6a00cc3d182a705361e043d385cb006a1ea4169825700fe09fc3db80cb078e039c21387ae806b03ec04340338036008400287b503ba00cc063826304ea030405b8087055e02ec07780e280671ea416287c1006a00cc3dd4035800a1ed401d8019026a0f7c02e40338f520b143e0824900361efc29080b30e4a19d439388c10e3a) (q (ReplayFast.packedGroup 4 0x179438f86f10e3a23d401381630186030404380330aa200ac1f082c3061e133c25885a1096603d401a84131045003600580250b8e003400a84a10006009c061855102c6009400680110e3e1bc403282c9010e00cc1f0800f061e053404689b8802b0094008842500550036008802b006e003439286750fb2000c0128163004e030c29085510492164c2bb809d1116009405f8002801b01543ec400b8006030400e885f004a171c00a800d0bca1c9c46087df113e000c3d0803707aa009403a824900ca054c16182fd105a0b4416d8815003e031c49a810b02061c640058139002d007e2dc875902e2263a00ec0250022006e21387a080230304001400d804a171c00a85e50e4e23040ee800300362ed416d801105fa08f4122808700ca0b0c416803500e2020403385f700190046008806480372c5c0434015804a144c44f401182a603043d0400f80360082006c26f0255002e058813e8013098c0204007884e00e2001c005000300942f180010c1e18c400f4001800e1f4c02b8821002a249c0158001110206a448d829b1012000c35586af0d2623d447580250b8e179450b84ff108a026401d80448007221c02b88210002220400387d30096002c46c8b4f0aca003c493802b002a098c001812905fa00340174001800e1f4c493802b002a) (ReplayFast.packedGroup 3 0x280010182003c164800f004a178c0158003000e004c00c800b05861094008882d001a002400b8a2e80270b34007c0650005001e00780b7018e001a007c0150026003c1ef861e8033030442f801b1149001e0a38006802f02940034015826a001a009c0e1000d00460098006801f0064003400d81a6001a005c323000f000c03180250016000c06080070055002e005800d002a000c032800f004e058c01280c1010e00ac0cb8b1705360b2401980df0022104c44540118006060422288e70586238441385b10216014c17f400f80ca0b2401285c70a26))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478241 : (runProg 6 (evenMask 217) (s2478241,get4 s2478241 0) p2478241).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h32 h44 h56 h58 h63 h74 h90 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478241 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4037,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1054,(R u44 Z2224 44),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u71 Z332 71),Z4134,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1365 u28 28),(R u63 Z2398 63),Z3506⟩,⟨Z628,(R u37 (R u1 Z1666 1) 37),(R u56 Z2648 56),Z3801⟩,⟨(R u65 Z849 65),(R u37 Z1907 37),Z2845,Z3939⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4056,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1126 u94 94),(R u44 Z2240 44),(R (R Z3210 u94 94) u122 122)⟩,⟨⟨(R u71 Z370 71),Z4159,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1428,Z2469,Z3596⟩,⟨(R u74 Z689 74),Z1751,(R u56 Z2665 56),Z3860⟩,⟨(R u90 Z901 90),(R u101 (R u71 Z1988 71) 101),(R u57 Z2923 57),Z3958⟩⟩,⟨⟨⟨Z141,Z4092,Z141,Z141⟩,(R u32 Z1193 32),(R u101 Z2320 101),Z3327⟩,⟨(R u90 (R u74 Z482 74) 90),(R u32 (R u30 Z1502 30) 32),(R u121 Z2529 121),Z3651⟩,⟨(R u71 Z746 71),Z1817,(R u37 Z2710 37),Z3885⟩,⟨Z932,(R u57 Z2067 57),(R u121 Z2944 121),Z3978⟩⟩,⟨⟨⟨Z287,Z4114,Z287,Z287⟩,(R u121 (R u90 Z1265 90) 121),Z2367,Z3424⟩,⟨Z535,Z1565,(R Z2593 u122 122),Z3752⟩,⟨Z780,(R u37 Z1880 37),Z2786,Z3916⟩,⟨(R Z992 u28 28),(R (R Z2164 u108 108) u122 122),(R u121 Z3041 121),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4041,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1067,(R u44 Z2228 44),(R u121 Z3138 121)⟩,⟨⟨(R u7 Z338 7),Z4140,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1375,Z2412,Z3512⟩,⟨Z641,(R u101 (R u65 Z1698 65) 101),(R u56 Z2652 56),Z3827⟩,⟨Z868,(R u101 Z1933 101),(R u56 Z2863 56),Z3944⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4060,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R u71 Z1158 71),(R u44 Z2248 44),(R (R u63 Z3234 63) u64 64)⟩,⟨(R u74 (R u65 Z418 65) 74),(R u90 Z1435 90),(R Z2484 u108 108),Z3613⟩,⟨Z705,Z1755,Z2676,Z3866⟩,⟨(R u90 Z905 90),Z2011,(R u57 Z2927 57),Z3964⟩⟩,⟨⟨⟨Z158,Z4098,Z158,Z158⟩,(R u56 (R u32 Z1200 32) 56),Z2335,Z3339⟩,⟨(R u74 Z488 74),(R u32 (R u30 Z1514 30) 32),Z2547,Z3665⟩,⟨Z754,(R u44 Z1833 44),(R u101 Z2736 101),Z3897⟩,⟨Z944,(R u121 Z2096 121),(R u57 Z3001 57),Z3985⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4118,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u121 Z1274 121),Z2371,Z3432⟩,⟨Z546,(R u63 Z1571 63),Z2618,Z3757⟩,⟨Z797,(R u101 Z1889 101),Z2798,Z3923⟩,⟨Z1001,Z2183,Z3085,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4045,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u30 Z1094 30),(R u44 Z2232 44),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u7 Z343 7),Z4145,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1389,(R u44 Z2440 44),Z3524⟩,⟨(R Z651 u69 69),Z1724,Z2656,Z3832⟩,⟨Z883,(R u101 Z1938 101),(R (R u56 Z2880 56) u64 64),Z3949⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4084,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1167 71),(R u37 Z2291 37),(R (R (R Z3312 u96 96) u120 120) u127 127)⟩,⟨(R u90 (R u74 Z469 74) 90),Z1447,Z2488,Z3617⟩,⟨(R u7 Z716 7),Z1763,Z2683,Z3875⟩,⟨Z909,(R u56 Z2028 56),(R u121 Z2936 121),Z3969⟩⟩,⟨⟨⟨Z179,Z4104,Z179,Z179⟩,Z1220,Z2347,Z3382⟩,⟨Z503,Z1553,(R Z2563 u58 58),Z3690⟩,⟨(R u32 Z768 32),(R Z1866 u108 108),Z2753,Z3901⟩,⟨Z952,(R u121 Z2109 121),(R u63 (R u57 Z3012 57) 63),Z3989⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4122,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u121 Z1280 121),Z2375,Z3452⟩,⟨(R (R Z567 u10 10) u28 28),(R (R Z1601 u96 96) u127 127),Z2636,Z3776⟩,⟨(R Z808 u96 96),(R u101 Z1895 101),(R Z2803 u120 120),Z3927⟩,⟨Z1020,Z2211,(R (R Z3101 u108 108) u122 122),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4052,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1115,(R u44 Z2236 44),(R Z3205 u122 122)⟩,⟨⟨(R u71 Z365 71),Z4151,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1393,(R u44 Z2453 44),Z3577⟩,⟨(R Z674 u10 10),Z1732,Z2661,Z3841⟩,⟨Z894,(R u37 (R u7 Z1962 7) 37),(R (R u56 Z2885 56) u64 64),Z3953⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4088,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1174 71),(R u101 Z2311 101),Z3319⟩,⟨(R u74 Z477 74),(R Z1496 u94 94),(R u121 Z2516 121),Z3633⟩,⟨(R u71 Z736 71),Z1791,Z2693,Z3881⟩,⟨Z919,Z2048,(R u121 Z2940 121),Z3973⟩⟩,⟨⟨⟨Z188,Z4108,Z188,Z188⟩,(R u57 Z1250 57),Z2359,Z3388⟩,⟨Z523,(R u32 Z1559 32),(R Z2588 u122 122),Z3712⟩,⟨(R u32 Z775 32),(R Z1870 u108 108),(R u56 Z2766 56),Z3907⟩,⟨Z966,(R (R Z2142 u10 10) u58 58),(R u121 Z3028 121),Z3993⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4128,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1341,(R u63 Z2385 63),Z3491⟩,⟨(R u74 Z586 74),(R u32 (R u30 Z1608 30) 32),Z2644,Z3786⟩,⟨(R u1 Z817 1),(R u101 Z1901 101),(R u56 Z2813 56),Z3933⟩,⟨(R Z1046 u5 5),(R Z2219 u108 108),(R u63 (R u57 Z3106 57) 63),Z4014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4038,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1056,(R u44 Z2225 44),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4135,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1366 u28 28),(R u63 Z2401 63),Z3508⟩,⟨Z631,(R u37 (R u1 Z1672 1) 37),Z2649,Z3816⟩,⟨(R u65 Z856 65),(R u37 Z1908 37),(R (R Z2856 u120 120) u127 127),Z3940⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4057,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1127 u94 94),(R u44 Z2241 44),(R u63 Z3225 63)⟩,⟨⟨Z387,Z4160,Z387,Z387⟩,Z1429,Z2471,Z3601⟩,⟨(R u74 Z691 74),Z1752,(R u56 Z2666 56),Z3861⟩,⟨Z902,(R u101 (R u71 Z1997 71) 101),(R u57 Z2924 57),Z3960⟩⟩,⟨⟨⟨Z153,Z4093,Z153,Z153⟩,(R u56 Z1195 56),(R u101 Z2322 101),Z3328⟩,⟨(R u90 (R u74 Z483 74) 90),(R u32 (R u30 Z1503 30) 32),(R u121 Z2532 121),Z3658⟩,⟨(R u71 Z748 71),Z1818,Z2722,Z3886⟩,⟨Z935,(R u57 Z2070 57),(R (R u121 Z2945 121) u122 122),Z3980⟩⟩,⟨⟨⟨Z293,Z4115,Z293,Z293⟩,(R u121 (R u90 Z1268 90) 121),Z2368,Z3425⟩,⟨Z538,(R u63 Z1566 63),Z2594,Z3753⟩,⟨Z785,(R u37 Z1882 37),Z2788,Z3920⟩,⟨(R Z995 u28 28),Z2170,Z3052,Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4042,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1072 u69 69),(R u44 Z2229 44),(R u121 Z3149 121)⟩,⟨⟨(R u7 Z339 7),Z4141,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1384,Z2415,Z3514⟩,⟨Z644,(R u101 (R u65 Z1703 65) 101),(R u56 Z2653 56),Z3828⟩,⟨Z871,(R u101 Z1934 101),(R u56 Z2865 56),Z3946⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4062,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u71 Z1161 71),Z2276,(R (R u63 Z3235 63) u64 64)⟩,⟨(R u74 (R u65 Z421 65) 74),(R u90 Z1436 90),Z2485,Z3614⟩,⟨(R u7 Z710 7),Z1758,Z2677,Z3868⟩,⟨Z906,(R u56 Z2023 56),(R u57 Z2928 57),Z3966⟩⟩,⟨⟨⟨Z161,Z4099,Z161,Z161⟩,(R u56 Z1201 56),Z2336,Z3352⟩,⟨Z493,(R u32 (R u30 Z1515 30) 32),Z2551,Z3666⟩,⟨Z758,Z1841,(R u101 Z2742 101),Z3898⟩,⟨Z945,(R u121 Z2100 121),(R u57 Z3003 57),Z3986⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4119,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u121 Z1276 121),Z2372,Z3436⟩,⟨(R u44 Z553 44),(R u63 Z1572 63),Z2623,Z3762⟩,⟨Z799,(R u101 Z1890 101),Z2799,Z3924⟩,⟨Z1005,Z2188,Z3096,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4047,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1106,(R u44 Z2233 44),Z3186⟩,⟨⟨(R u7 Z344 7),Z4147,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1390,(R u44 Z2442 44),Z3572⟩,⟨Z652,Z1726,(R u56 Z2658 56),Z3833⟩,⟨(R Z889 u26 26),(R u101 Z1939 101),(R (R u56 Z2881 56) u64 64),Z3950⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4085,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1169 71),Z2299,(R (R (R Z3314 u96 96) u120 120) u127 127)⟩,⟨(R u74 Z470 74),Z1473,(R u57 Z2490 57),Z3618⟩,⟨(R u7 Z720 7),Z1765,Z2687,Z3876⟩,⟨(R u90 Z910 90),(R u56 Z2030 56),(R u121 Z2937 121),Z3970⟩⟩,⟨⟨⟨Z180,Z4105,Z180,Z180⟩,(R (R Z1233 u96 96) u120 120),Z2351,Z3384⟩,⟨Z509,(R u32 Z1554 32),(R Z2565 u58 58),Z3691⟩,⟨(R u32 Z770 32),Z1867,(R u56 Z2754 56),Z3902⟩,⟨Z958,Z2112,(R u57 Z3014 57),Z3990⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4123,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u90 (R u74 Z1317 74) 90),Z2377,Z3458⟩,⟨(R u74 Z573 74),(R (R Z1602 u96 96) u127 127),Z2641,Z3778⟩,⟨(R Z810 u96 96),(R u101 Z1896 101),Z2806,Z3928⟩,⟨Z1022,Z2214,(R (R Z3102 u108 108) u122 122),Z4010⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4053,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1121,(R u44 Z2237 44),(R (R Z3206 u94 94) u122 122)⟩,⟨⟨(R u71 Z366 71),Z4153,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u90 Z1422 90),(R Z2459 u64 64),Z3579⟩,⟨(R u74 Z679 74),Z1734,Z2662,Z3854⟩,⟨(R u90 Z895 90),(R u37 (R u7 Z1971 7) 37),(R u57 Z2919 57),Z3954⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4089,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1175 71),(R u101 Z2313 101),Z3321⟩,⟨(R u90 (R u74 Z478 74) 90),(R Z1497 u94 94),(R u121 Z2519 121),Z3635⟩,⟨(R u71 Z739 71),Z1799,(R Z2695 u120 120),Z3882⟩,⟨Z922,Z2055,(R u121 Z2941 121),Z3974⟩⟩,⟨⟨⟨Z247,Z4109,Z247,Z247⟩,(R u57 Z1251 57),Z2361,Z3390⟩,⟨Z525,(R u63 (R u32 Z1560 32) 63),(R Z2589 u122 122),Z3727⟩,⟨Z776,(R u37 Z1873 37),(R u56 Z2767 56),Z3908⟩,⟨Z968,(R u74 Z2150 74),(R u121 Z3029 121),Z3994⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4129,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1362 u28 28),(R u63 Z2388 63),Z3500⟩,⟨(R Z597 u108 108),(R u32 (R u30 Z1609 30) 32),Z2645,Z3787⟩,⟨(R u65 Z840 65),(R u101 (R Z1904 u69 69) 101),(R u63 (R u56 Z2815 56) 63),Z3934⟩,⟨Z1050,(R Z2220 u108 108),(R u57 Z3110 57),Z4015⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4039,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1058,(R u44 Z2226 44),(R u121 Z3136 121)⟩,⟨⟨Z334,Z4137,Z334,Z334⟩,Z1372,Z2404,Z3509⟩,⟨Z635,(R u37 (R u1 Z1678 1) 37),Z2650,Z3823⟩,⟨Z859,(R u37 Z1909 37),(R (R Z2857 u120 120) u127 127),Z3941⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4058,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R Z1128 u94 94),(R u44 Z2242 44),(R (R u63 Z3232 63) u64 64)⟩,⟨⟨(R u1 Z398 1),Z4165,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1430,(R Z2482 u108 108),Z3602⟩,⟨(R u74 Z696 74),Z1753,Z2667,Z3862⟩,⟨Z903,(R u101 (R u71 Z1999 71) 101),(R u57 Z2925 57),Z3961⟩⟩,⟨⟨⟨Z155,Z4094,Z155,Z155⟩,(R u56 (R u32 Z1197 32) 56),Z2325,Z3333⟩,⟨(R u90 (R u74 Z485 74) 90),(R u32 (R u30 Z1504 30) 32),Z2537,Z3661⟩,⟨(R u71 Z749 71),Z1825,(R u101 Z2729 101),Z3895⟩,⟨Z940,(R u57 Z2074 57),Z2999,Z3982⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4116,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u121 (R u90 Z1270 90) 121),Z2369,Z3427⟩,⟨Z540,(R u63 Z1568 63),Z2615,Z3754⟩,⟨Z788,(R u37 Z1885 37),Z2796,Z3921⟩,⟨(R Z996 u28 28),(R u44 Z2172 44),(R (R (R Z3074 u28 28) u58 58) u64 64),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4043,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1075 u69 69),(R u44 Z2230 44),(R u121 Z3150 121)⟩,⟨⟨(R u7 Z340 7),Z4142,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1385,(R Z2432 u127 127),Z3515⟩,⟨(R Z647 u69 69),(R u101 (R u65 Z1704 65) 101),(R u56 Z2654 56),Z3829⟩,⟨Z877,(R u101 Z1936 101),(R u56 Z2869 56),Z3947⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4063,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u71 Z1163 71),(R u37 Z2278 37),(R (R u63 Z3236 63) u64 64)⟩,⟨(R u74 (R u65 Z422 65) 74),Z1440,(R Z2486 u108 108),Z3615⟩,⟨(R u7 Z713 7),Z1760,Z2681,Z3873⟩,⟨(R u90 Z907 90),(R u56 Z2025 56),(R (R u57 Z2929 57) u58 58),Z3967⟩⟩,⟨⟨⟨Z163,Z4100,Z163,Z163⟩,(R u56 (R u32 Z1202 32) 56),Z2342,Z3353⟩,⟨Z496,(R u32 (R u30 Z1516 30) 32),Z2560,Z3670⟩,⟨(R u32 Z761 32),Z1854,(R u101 Z2745 101),Z3899⟩,⟨Z947,(R u121 Z2102 121),(R u63 (R u57 Z3010 57) 63),Z3987⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4120,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u121 Z1277 121),Z2373,Z3439⟩,⟨(R u44 Z555 44),Z1590,Z2624,Z3763⟩,⟨(R Z805 u96 96),(R u101 Z1891 101),(R Z2800 u120 120),Z3925⟩,⟨Z1014,Z2207,(R (R Z3099 u108 108) u122 122),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4048,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1109,(R u44 Z2234 44),Z3187⟩,⟨⟨Z360,Z4148,Z360,Z360⟩,Z1391,Z2444,Z3574⟩,⟨(R u30 Z655 30),Z1728,(R u56 Z2659 56),Z3835⟩,⟨Z891,(R u101 Z1940 101),(R (R u56 Z2883 56) u64 64),Z3951⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4086,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1171 71),(R u101 Z2304 101),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩,⟨(R u90 (R u74 Z472 74) 90),(R Z1494 u94 94),(R u57 Z2493 57),Z3619⟩,⟨(R u7 Z723 7),Z1773,Z2688,Z3879⟩,⟨Z913,(R u56 Z2031 56),(R u121 Z2938 121),Z3971⟩⟩,⟨⟨⟨Z182,Z4106,Z182,Z182⟩,Z1235,Z2356,Z3385⟩,⟨Z512,(R u63 (R u32 Z1557 32) 63),(R Z2567 u58 58),Z3696⟩,⟨(R u32 Z772 32),(R Z1868 u108 108),(R u56 Z2764 56),Z3905⟩,⟨Z961,Z2117,(R u57 Z3015 57),Z3991⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4126,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u90 (R u74 Z1328 74) 90),Z2380,Z3460⟩,⟨(R u74 Z583 74),(R (R Z1603 u96 96) u127 127),Z2642,Z3780⟩,⟨Z811,(R u101 Z1898 101),(R u63 (R u56 Z2808 56) 63),Z3929⟩,⟨Z1023,(R Z2217 u108 108),(R (R Z3104 u108 108) u122 122),Z4011⟩⟩⟩,⟨⟨⟨⟨Z35,Z4054,Z35,Z35⟩,(R Z1123 u94 94),(R u44 Z2238 44),(R (R Z3207 u94 94) u122 122)⟩,⟨⟨(R u71 Z367 71),Z4155,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u90 Z1423 90),Z2463,Z3589⟩,⟨(R u74 Z683 74),Z1749,Z2663,Z3858⟩,⟨Z897,(R u37 (R u7 Z1973 7) 37),(R u57 Z2920 57),Z3955⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4090,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1182,(R u101 Z2316 101),Z3322⟩,⟨(R u90 (R u74 Z480 74) 90),(R Z1498 u94 94),(R u121 Z2523 121),Z3642⟩,⟨(R u71 Z742 71),Z1813,(R Z2696 u120 120),Z3883⟩,⟨Z924,(R Z2061 u120 120),(R u121 Z2942 121),Z3975⟩⟩,⟨⟨⟨Z258,Z4111,Z258,Z258⟩,(R u57 Z1253 57),Z2365,Z3395⟩,⟨Z526,(R u63 (R u32 Z1562 32) 63),(R Z2591 u122 122),Z3739⟩,⟨(R u32 Z777 32),(R u37 Z1875 37),Z2778,Z3913⟩,⟨Z970,(R u74 Z2152 74),(R u121 Z3039 121),Z3996⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4132,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1363 u28 28),(R u63 Z2392 63),Z3501⟩,⟨Z599,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2646,Z3789⟩,⟨(R u65 Z843 65),Z1905,(R u63 Z2817 63),Z3935⟩,⟨Z1051,(R Z2221 u108 108),(R u57 Z3111 57),Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4040,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1060,(R u44 Z2227 44),(R u121 Z3137 121)⟩,⟨⟨(R u7 Z335 7),Z4138,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1374,Z2409,Z3510⟩,⟨Z637,(R u101 (R u65 Z1692 65) 101),Z2651,Z3826⟩,⟨Z864,(R u101 Z1932 101),(R u56 Z2862 56),Z3943⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4059,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u7 Z1148 7),(R u44 Z2243 44),(R (R u63 Z3233 63) u64 64)⟩,⟨(R u74 (R u65 Z415 65) 74),(R u90 Z1434 90),(R Z2483 u108 108),Z3604⟩,⟨(R Z702 u94 94),Z1754,Z2675,Z3864⟩,⟨(R u90 Z904 90),(R u101 (R u71 Z2000 71) 101),(R u57 Z2926 57),Z3963⟩⟩,⟨⟨⟨Z157,Z4097,Z157,Z157⟩,(R u32 Z1199 32),Z2329,Z3335⟩,⟨(R u90 (R u74 Z486 74) 90),(R u30 Z1510 30),Z2541,Z3663⟩,⟨(R u71 Z751 71),Z1831,(R u101 Z2732 101),Z3896⟩,⟨Z943,(R u121 Z2093 121),(R u63 (R u57 Z3000 57) 63),Z3983⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4117,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u121 (R u90 Z1271 90) 121),Z2370,Z3430⟩,⟨Z541,(R u63 Z1569 63),Z2616,Z3756⟩,⟨Z795,(R u37 (R Z1888 u5 5) 37),Z2797,Z3922⟩,⟨Z999,(R u44 Z2177 44),Z3083,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4044,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1076,(R u44 Z2231 44),Z3158⟩,⟨⟨(R u7 Z341 7),Z4144,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1388,Z2435,Z3519⟩,⟨(R Z650 u69 69),Z1712,Z2655,Z3830⟩,⟨Z880,(R u101 Z1937 101),(R u56 Z2875 56),Z3948⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4080,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u71 Z1165 71),(R u37 Z2287 37),Z3302⟩,⟨(R u65 Z424 65),(R Z1445 u96 96),(R Z2487 u108 108),Z3616⟩,⟨(R u7 Z714 7),Z1761,Z2682,Z3874⟩,⟨(R u90 Z908 90),(R u56 Z2027 56),(R u121 Z2935 121),Z3968⟩⟩,⟨⟨⟨Z164,Z4103,Z164,Z164⟩,Z1209,Z2346,Z3359⟩,⟨Z499,(R u30 (R Z1525 u26 26) 30),(R Z2562 u58 58),Z3689⟩,⟨(R u32 Z764 32),(R Z1865 u108 108),Z2748,Z3900⟩,⟨Z950,(R u121 Z2106 121),(R u63 (R u57 Z3011 57) 63),Z3988⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4121,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u121 Z1279 121),Z2374,Z3445⟩,⟨(R u44 Z564 44),Z1591,Z2630,Z3775⟩,⟨(R Z807 u96 96),(R u101 Z1892 101),(R Z2802 u120 120),Z3926⟩,⟨Z1019,Z2209,(R Z3100 u122 122),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4051,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1112,(R u44 Z2235 44),Z3198⟩,⟨⟨(R u71 Z361 71),Z4150,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1392,Z2450,Z3575⟩,⟨(R u30 Z668 30),Z1729,(R u56 Z2660 56),Z3837⟩,⟨(R u90 Z892 90),(R u101 Z1941 101),(R (R u56 Z2884 56) u64 64),Z3952⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4087,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1172 71),(R u101 Z2307 101),Z3318⟩,⟨(R u90 (R u74 Z476 74) 90),(R Z1495 u94 94),(R u57 Z2497 57),Z3620⟩,⟨Z728,Z1787,Z2689,Z3880⟩,⟨Z917,Z2033,(R u121 Z2939 121),Z3972⟩⟩,⟨⟨⟨Z187,Z4107,Z187,Z187⟩,(R u57 Z1248 57),Z2358,Z3386⟩,⟨Z515,(R u32 Z1558 32),Z2580,Z3708⟩,⟨(R u32 Z774 32),(R Z1869 u108 108),(R u56 Z2765 56),Z3906⟩,⟨Z964,(R u44 Z2128 44),(R u121 Z3027 121),Z3992⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4127,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R (R u90 Z1336 90) u94 94) u122 122),Z2382,Z3469⟩,⟨(R u74 Z584 74),(R (R Z1604 u96 96) u127 127),Z2643,Z3784⟩,⟨(R u1 Z814 1),(R u101 Z1899 101),(R u63 (R u56 Z2811 56) 63),Z3930⟩,⟨(R Z1044 u5 5),(R Z2218 u108 108),Z3105,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4055,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1124 u94 94),(R u44 Z2239 44),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨(R u71 Z368 71),Z4156,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u90 Z1424 90),Z2464,Z3591⟩,⟨(R u74 Z685 74),Z1750,(R u56 Z2664 56),Z3859⟩,⟨(R u90 Z899 90),(R u37 (R u7 Z1974 7) 37),(R u57 Z2922 57),Z3957⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4091,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u56 (R u32 Z1191 32) 56),(R u101 Z2317 101),Z3324⟩,⟨(R u74 Z481 74),Z1499,(R u121 Z2525 121),Z3644⟩,⟨(R u71 Z745 71),Z1814,Z2700,Z3884⟩,⟨Z926,Z2064,(R u121 Z2943 121),Z3977⟩⟩,⟨⟨⟨Z262,Z4112,Z262,Z262⟩,(R u57 Z1254 57),Z2366,Z3397⟩,⟨Z529,(R u63 (R u32 Z1563 32) 63),(R Z2592 u122 122),Z3746⟩,⟨(R u32 Z778 32),(R u37 Z1879 37),Z2784,Z3914⟩,⟨(R Z991 u28 28),(R u74 Z2161 74),(R u121 Z3040 121),Z3997⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4133,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1364 u28 28),(R u63 Z2394 63),Z3505⟩,⟨(R Z621 u5 5),Z1659,Z2647,Z3792⟩,⟨(R u65 Z847 65),(R u37 Z1906 37),(R u63 Z2824 63),Z3936⟩,⟨Z1053,Z2222,(R u63 (R u57 Z3116 57) 63),Z4036⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478241 ok2478241)
