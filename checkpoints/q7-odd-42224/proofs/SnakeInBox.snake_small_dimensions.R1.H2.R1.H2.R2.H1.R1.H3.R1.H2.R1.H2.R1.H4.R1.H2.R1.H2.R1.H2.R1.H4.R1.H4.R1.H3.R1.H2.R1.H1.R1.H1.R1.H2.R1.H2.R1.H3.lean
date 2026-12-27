import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2477558 : Store4 := (node (node (node (node (node (lf 155653) (lf 102815948431523) (lf 6376104027) (lf 3260747)) (node (lf 14027202705) (lf 3959873587) (lf 59930162520101) (lf 131955757547606)) (node (lf 51129505521691) (lf 4228309023) (lf 68727060930667) (lf 51129505521691)) (node (lf 2886000675) (lf 181426532859980) (lf 2072795) (lf 2886000675))) (node (node (lf 11074183301) (lf 8707709976289488486540) (lf 105180088500219139439820828) (lf 3187075)) (node (lf 117108525670533) (lf 106115288719529) (lf 131407277777095) (lf 117108525670533)) (node (lf 6375612447) (lf 141300197744829) (lf 132507057873125) (lf 6375612447)) (node (lf 125905692565667) (lf 13758931085) (lf 141304224686273) (lf 125905692565667))) (node (node (lf 110511187435657) (lf 35737416622125) (lf 8265136760400524181660) (lf 125355600674856)) (node (lf 118209782161559) (lf 68723839311931) (lf 62129454227529) (lf 118209782161559)) (node (lf 1318945) (lf 11953868503918762827780) (lf 1957999) (lf 1318945)) (node (lf 127004935774371) (lf 132505178546321) (lf 3211535) (lf 127004935774371))) (node (node (lf 148437157003280) (lf 97318524526761) (lf 6510338141) (lf 1884262)) (node (lf 720660063086346376) (lf 139100905906333) (lf 128108474212521) (lf 720660063086346376)) (node (lf 123705863954585) (lf 127008023060679) (lf 62129856946225) (lf 123705863954585)) (node (lf 468400752277356552) (lf 14899929238) (lf 3309867) (lf 468400752277356552)))) (node (node (node (lf 1335443) (lf 1053944579064422562) (lf 14967070875) (lf 3211601)) (node (lf 3025491222364862709779) (lf 1499191) (lf 486445941139210276) (lf 131956831289446)) (node (lf 121506572230805) (lf 106115691405471) (lf 68727060930661) (lf 121506572230805)) (node (lf 11476983971) (lf 15705260236) (lf 2072701) (lf 11476983971))) (node (node (lf 1122313) (lf 7449485359) (lf 139103053766869) (lf 116558433779736)) (node (lf 1237015) (lf 105565532897432) (lf 130857454854310) (lf 1237015)) (node (lf 6375596055) (lf 106115557105825) (lf 130307900350637) (lf 6375596055)) (node (lf 125905692565637) (lf 1712209) (lf 141304157569216) (lf 125905692565637))) (node (node (lf 900803498022609028) (lf 35737416605737) (lf 6510338139) (lf 1409068)) (node (lf 819742003801809042) (lf 68723839311917) (lf 7584161865) (lf 819742003801809042)) (node (lf 53328528777241) (lf 125908377215173) (lf 62129856897071) (lf 53328528777241)) (node (lf 100617059360931) (lf 5839167571) (lf 3211543) (lf 100617059360931))) (node (node (lf 11678236816) (lf 132503030849705) (lf 1153045214564942032) (lf 138550679928886)) (node (lf 828750302635262088) (lf 35738356244511) (lf 1080992018976014504) (lf 828750302635262088)) (node (lf 123705863938201) (lf 1646665) (lf 508966138500743216) (lf 123705863938201)) (node (lf 6789194545579406164104) (lf 712789) (lf 3244349) (lf 6789194545579406164104)))) (node (node (node (lf 4630585349) (lf 59927477755949) (lf 68725718605909) (lf 3211615)) (node (lf 84672462880915) (lf 34088551759894) (lf 127558718357668) (lf 84672462880915)) (node (lf 8117288054694580748428) (lf 105015911309471) (lf 68727060930605) (lf 8117288054694580748428)) (node (lf 55528357437477) (lf 6241755205) (lf 68726725247036) (lf 55528357437477))) (node (node (lf 40134926016521) (lf 11879702695) (lf 123709890928797) (lf 1277980)) (node (lf 30238650327059) (lf 279256166205636650) (lf 7047274597) (lf 30238650327059)) (node (lf 14966595743) (lf 9445602264933595480224) (lf 132507057823917) (lf 14966595743)) (node (lf 1368103) (lf 62127843385361) (lf 3187075) (lf 1368103))) (node (node (lf 86321394720901) (lf 62126769446957) (lf 6376054815) (lf 1490998)) (node (lf 18143619768329) (lf 106115557187757) (lf 132506789404901) (lf 18143619768329)) (node (lf 35736342700049) (lf 125907840311429) (lf 13503521126143666995246) (lf 35736342700049)) (node (lf 819750800968704162) (lf 120960574849172) (lf 3178785) (lf 819750800968704162))) (node (node (lf 5435957257) (lf 132503030833321) (lf 1153045214564843680) (lf 117661166649416)) (node (lf 102815008792731) (lf 4362592311) (lf 7449960547) (lf 102815008792731)) (node (lf 106113677861009) (lf 44535120437257) (lf 8892402629997261095088) (lf 106113677861009)) (node (lf 8560118009301034123400) (lf 794709) (lf 3178821) (lf 8560118009301034123400)))) (node (node (node (lf 11074084997) (lf 130303739125901) (lf 68725987057693) (lf 3309933)) (node (lf 117108525670547) (lf 104465954168982) (lf 495453140528414790) (lf 117108525670547)) (node (lf 8117414157133615890572) (lf 35738289143840) (lf 59930162339885) (lf 8117414157133615890572)) (node (lf 88255274378863047984037892) (lf 14832771277) (lf 901182) (lf 88255274378863047984037892))) (node (node (lf 92919001325701) (lf 16040452263) (lf 139103053717709) (lf 100066832859176)) (node (lf 100615582834835) (lf 855787295844155546) (lf 62129454243881) (lf 100615582834835)) (node (lf 12819095703) (lf 55530505183301) (lf 139104127590605) (lf 12819095703)) (node (lf 56628540203047) (lf 132505178579145) (lf 3285391) (lf 56628540203047))) (node (node (lf 774704907479523460) (lf 62125695639569) (lf 123710025162911) (lf 1736788)) (node (lf 101715094462613) (lf 139100906021021) (lf 132506789404841) (lf 101715094462613)) (node (lf 88521357631641) (lf 1026937276964839556) (lf 131957436268774) (lf 88521357631641)) (node (lf 26940786663461) (lf 1761367) (lf 3211559) (lf 26940786663461))) (node (node (lf 10805715081) (lf 106114751733905) (lf 6778806307) (lf 117661971955796)) (node (lf 981871590655615122) (lf 4228341815) (lf 1941739) (lf 981871590655615122)) (node (lf 8265006124671624773776) (lf 8560226109437932765320) (lf 811091) (lf 8265006124671624773776)) (node (lf 10994520702001000833058) (lf 794697) (lf 3342663) (lf 10994520702001000833058))))) (node (node (node (node (lf 141839281831940) (lf 129204227498147) (lf 6241869851) (lf 3293515)) (node (lf 7674638256168252833928) (lf 3691405347) (lf 486445941139456068) (lf 138552827412566)) (node (lf 51131384569883) (lf 96111964126363120197550110) (lf 62129722712109) (lf 51131384569883)) (node (lf 3615787041520735256611) (lf 1794253) (lf 2072763) (lf 3615787041520735256611))) (node (node (lf 13221666949) (lf 8707709974640019669132) (lf 123709890978005) (lf 3219847)) (node (lf 702645114753925252) (lf 106115288719513) (lf 131407277777063) (lf 702645114753925252)) (node (lf 2080595991) (lf 106115691389105) (lf 139104396091627) (lf 2080595991)) (node (lf 95119098552453) (lf 15906611405) (lf 141304224555201) (lf 95119098552453))) (node (node (lf 110512261177481) (lf 35737416622121) (lf 9298167940976811278492) (lf 126455112319016)) (node (lf 100615985488019) (lf 68723570860077) (lf 62129454227497) (lf 100615985488019)) (node (lf 35736342749213) (lf 117111747322053) (lf 7584211051) (lf 35736342749213)) (node (lf 100617059377319) (lf 132506252353681) (lf 3244303) (lf 100617059377319))) (node (node (lf 1302673) (lf 106114751783085) (lf 53332690051105) (lf 1966192)) (node (lf 828750302635278484) (lf 1135011022429847708) (lf 132506789159081) (lf 828750302635278484)) (node (lf 123708011454623) (lf 14362935495) (lf 508967238281003088) (lf 123708011454623)) (node (lf 97318121824393) (lf 14430027926) (lf 3178801) (lf 97318121824393)))) (node (node (node (lf 10872832132) (lf 1417261) (lf 1794203) (lf 3244369)) (node (lf 10134659219) (lf 34088551858214) (lf 129757943210180) (lf 138553901154406)) (node (lf 103914654638229) (lf 106115691372719) (lf 62129722662989) (lf 103914654638229)) (node (lf 93469629776035) (lf 1679437) (lf 8389492828) (lf 93469629776035))) (node (node (lf 22541129293829) (lf 7449468971) (lf 121510733455517) (lf 117657945423896)) (node (lf 30238247673875) (lf 101717040758936) (lf 127558852591782) (lf 30238247673875)) (node (lf 6375858207) (lf 7121298999747529801888) (lf 139104127639725) (lf 6375858207)) (node (lf 774711505958748292) (lf 62127843418185) (lf 141304157438144) (lf 774711505958748292))) (node (node (lf 900812294115631236) (lf 26941055115281) (lf 6510338135) (lf 117659287601196)) (node (lf 963857191877664914) (lf 68723839311901) (lf 7584161833) (lf 963857191877664914)) (node (lf 35736342732817) (lf 117111478853765) (lf 7584210991) (lf 35736342732817)) (node (lf 127005338427555) (lf 5704933395) (lf 3277079) (lf 127005338427555))) (node (node (lf 1187857) (lf 132504104607919) (lf 1013431976714698912) (lf 117660227125306)) (node (lf 50031738724379) (lf 4362592315) (lf 1925227) (lf 50031738724379)) (node (lf 106113677893777) (lf 44535120453701) (lf 132507191877809) (lf 106113677893777)) (node (lf 8560118009301034123428) (lf 794711) (lf 3277117) (lf 8560118009301034123428)))) (node (node (node (lf 4630814725) (lf 59927477723173) (lf 68725718605853) (lf 3318163)) (node (lf 46731190542357) (lf 105015642742935) (lf 129757741613220) (lf 46731190542357)) (node (lf 8117414157133615939732) (lf 864796144299262110) (lf 62129722466349) (lf 8117414157133615939732)) (node (lf 55528088969221) (lf 5167947789) (lf 16980484285) (lf 55528088969221))) (node (node (lf 40134926082057) (lf 12819243183) (lf 139103322218701) (lf 138548935098396)) (node (lf 47832446984211) (lf 279256166205636634) (lf 57731273498697) (lf 47832446984211)) (node (lf 10671579287) (lf 9445602264933327044768) (lf 139104396091597) (lf 10671579287)) (node (lf 30239321546787) (lf 62128917192721) (lf 3195139) (lf 30239321546787))) (node (node (lf 95118293082253) (lf 62125695672337) (lf 12913153249393756520478) (lf 1523770)) (node (lf 144128933447761928) (lf 106115557187741) (lf 128108608659657) (lf 144128933447761928)) (node (lf 53330676293657) (lf 125908377182341) (lf 132507192090855) (lf 53330676293657)) (node (lf 1035923583082487970) (lf 14765695124) (lf 3277089) (lf 1035923583082487970))) (node (node (lf 3288604689) (lf 106114751766673) (lf 1153045214430625952) (lf 123158724870216)) (node (lf 102814874558611) (lf 4362592303) (lf 7449960491) (lf 102814874558611)) (node (lf 123705863905425) (lf 110514274869385) (lf 9445818464107209818288) (lf 123705863905425)) (node (lf 8560118009301034107016) (lf 6510256153) (lf 3195205) (lf 8560118009301034107016)))) (node (node (node (lf 13221568645) (lf 6936768500368374268044) (lf 68725718556749) (lf 3211631)) (node (lf 86321931657349) (lf 101167352037526) (lf 495453140528414758) (lf 86321931657349)) (node (lf 1302559) (lf 35738289045536) (lf 68726792233005) (lf 1302559)) (node (lf 10773348923200854310916) (lf 15906513101) (lf 770110) (lf 10773348923200854310916))) (node (node (lf 110511187370117) (lf 16040583343) (lf 121510330736797) (lf 102265856147496)) (node (lf 118207768879251) (lf 1548349) (lf 7047274537) (lf 118207768879251)) (node (lf 14966579351) (lf 55531042054213) (lf 130307497500845) (lf 14966579351)) (node (lf 10847144907794660253730) (lf 132506252353741) (lf 3350935) (lf 10847144907794660253730))) (node (node (lf 918820095555379332) (lf 62126769446929) (lf 123160269373598) (lf 1753174)) (node (lf 88520954929289) (lf 106115557073053) (lf 128108608430249) (lf 88520954929289)) (node (lf 106113677910173) (lf 1630279) (lf 131957436268718) (lf 106113677910173)) (node (lf 468400752277372964) (lf 52232641372183) (lf 3227943) (lf 468400752277372964))) (node (node (lf 11879456905) (lf 132504104607913) (lf 7181492323) (lf 138552693194836)) (node (lf 981886983952629915) (lf 4228341807) (lf 15906726059) (lf 981886983952629915)) (node (lf 8265006124671624741008) (lf 1044945627757707400) (lf 811059) (lf 8265006124671624741008)) (node (lf 10994736874783114616866) (lf 6510157849) (lf 3162443) (lf 10994736874783114616866))))) (node (node (node (node (lf 1204357) (lf 129205167038635) (lf 14967087323) (lf 3342667)) (node (lf 1204243) (lf 3691405331) (lf 486445941139456036) (lf 126459138850916)) (node (lf 51131384569877) (lf 106115691405495) (lf 68726792478821) (lf 51131384569877)) (node (lf 11208532131) (lf 1925325) (lf 1925307) (lf 11208532131))) (node (node (lf 13221798021) (lf 8707709976289488437388) (lf 139103322218715) (lf 1245208)) (node (lf 954846693886673028) (lf 101717107875993) (lf 131407143297191) (lf 954846693886673028)) (node (lf 6375596059) (lf 141300197744817) (lf 132507057873069) (lf 6375596059)) (node (lf 125905692598437) (lf 14832738445) (lf 141303419248833) (lf 125905692598437))) (node (node (lf 110512261243017) (lf 62125695688745) (lf 9298154428528259072156) (lf 131952670539816)) (node (lf 118209782145171) (lf 68723570860061) (lf 7047258185) (lf 118209782145171)) (node (lf 53330676293663) (lf 125907840344261) (lf 62129856929839) (lf 53330676293663)) (node (lf 127005338443943) (lf 1080978823225868432) (lf 3260687) (lf 127005338443943))) (node (node (lf 1433745) (lf 132503030849709) (lf 53332689952801) (lf 2064508)) (node (lf 828746454143238280) (lf 1564735) (lf 1080992019110461640) (lf 828746454143238280)) (node (lf 88521223381137) (lf 15436677319) (lf 508967238281003056) (lf 88521223381137)) (node (lf 128105521160357) (lf 122060220711062) (lf 3260721) (lf 128105521160357)))) (node (node (node (lf 1089541) (lf 59926672416811) (lf 1810525) (lf 3342673)) (node (lf 10403094675) (lf 34088551858198) (lf 129757943210148) (lf 10403094675)) (node (lf 121508719730837) (lf 106115691372703) (lf 62129722662957) (lf 121508719730837)) (node (lf 1351717) (lf 5436448837) (lf 8389492796) (lf 1351717))) (node (node (lf 22541666164741) (lf 7449468967) (lf 123709890928845) (lf 92369446043676)) (node (lf 30238650343447) (lf 105565532782744) (lf 130857387475110) (lf 30238650343447)) (node (lf 10805829783) (lf 9445602264933595545776) (lf 139104396091621) (lf 10805829783)) (node (lf 1026913085091496068) (lf 62128917192781) (lf 141303352131776) (lf 1026913085091496068))) (node (node (lf 1155085) (lf 62125695672361) (lf 6510338079) (lf 126455380754476)) (node (lf 963870386419851410) (lf 68723570745373) (lf 62129453998121) (lf 963870386419851410)) (node (lf 53328528777233) (lf 125907571875973) (lf 7449960551) (lf 53328528777233)) (node (lf 127005875298467) (lf 1744981) (lf 3195163) (lf 127005875298467))) (node (node (lf 2214731785) (lf 106114751766697) (lf 1153045214564941984) (lf 138551351017536)) (node (lf 10404368998033204142098) (lf 35738356211759) (lf 7449976939) (lf 10404368998033204142098)) (node (lf 123705863938193) (lf 40136939708425) (lf 9445818464107210014928) (lf 123705863938193)) (node (lf 8560081976655523119240) (lf 712777) (lf 3277119) (lf 8560081976655523119240)))) (node (node (node (lf 9463472261) (lf 3984712917445207425036) (lf 68725987057749) (lf 3342687)) (node (lf 86321931657363) (lf 855785096552431766) (lf 1062977070777794724) (lf 86321931657363)) (node (lf 8117414157133615939724) (lf 1581121) (lf 68726792429645) (lf 8117414157133615939724)) (node (lf 55528357404677) (lf 7315628109) (lf 1153060608667254972) (lf 55528357404677))) (node (node (lf 9740205143287027277828) (lf 12819226795) (lf 123709890863261) (lf 94569274638376)) (node (lf 10256777031044749778962) (lf 279255615845777434) (lf 57731273498665) (lf 10256777031044749778962)) (node (lf 12819095707) (lf 9445602263833815416992) (lf 139104396091565) (lf 12819095707)) (node (lf 30239724216359) (lf 12396644407632368042000) (lf 3227907) (lf 30239724216359))) (node (node (lf 95118293049477) (lf 35737416572945) (lf 123710025195735) (lf 1572928)) (node (lf 88520954929301) (lf 139101174472891) (lf 128108608659625) (lf 88520954929301)) (node (lf 53330676293649) (lf 954875284611965060) (lf 132507192058031) (lf 53330676293649)) (node (lf 1035927981531660455) (lf 14295793812) (lf 3178789) (lf 1035927981531660455))) (node (node (lf 5436088337) (lf 132504104607917) (lf 6913040483) (lf 131954818023496)) (node (lf 120409073885339) (lf 4362592287) (lf 495455339820105770) (lf 120409073885339)) (node (lf 123708011454617) (lf 1044949476249747652) (lf 9445818464106941382832) (lf 123708011454617)) (node (lf 1400875) (lf 696393) (lf 3227973) (lf 1400875)))) (node (node (node (lf 10000375941) (lf 8707709976289488486564) (lf 68725718556701) (lf 3285391)) (node (lf 117108525703317) (lf 855785096552431766) (lf 468430992672604198) (lf 117108525703317)) (node (lf 2214846491) (lf 35738154827808) (lf 110016382146554406048989228) (lf 2214846491)) (node (lf 95119098552483) (lf 14832738501) (lf 7382745150) (lf 95119098552483))) (node (node (lf 110512261111941) (lf 8781505959783715651750) (lf 139103053717661) (lf 105564391079976)) (node (lf 100615985504407) (lf 35738222026797) (lf 57731273269289) (lf 100615985504407)) (node (lf 14966841503) (lf 55530236715013) (lf 139104127393965) (lf 14966841503)) (node (lf 10847144912193109418018) (lf 132506252353737) (lf 3326217) (lf 10847144912193109418018))) (node (node (lf 918828892453707908) (lf 91880723694654925561987088) (lf 122610177982622) (lf 1835104)) (node (lf 101715631349911) (lf 139101174472877) (lf 132506789388489) (lf 101715631349911)) (node (lf 123705863954589) (lf 56630687899719) (lf 131407344877742) (lf 123705863954589)) (node (lf 468396903785332744) (lf 14899929286) (lf 3326247) (lf 468396903785332744))) (node (node (lf 11879587985) (lf 132503030800529) (lf 6913024035) (lf 123159664394326)) (node (lf 981886983952621714) (lf 4228341791) (lf 1941613) (lf 981886983952621714)) (node (lf 2617548835) (lf 1044949476249747592) (lf 6577340466) (lf 2617548835)) (node (lf 96218878664867) (lf 794649) (lf 3195211) (lf 96218878664867))))) (node (node (node (node (lf 1335429) (lf 129205167022243) (lf 1827035) (lf 3178833)) (node (lf 1812127763) (lf 3959840787) (lf 468429893160960036) (lf 131956697071716)) (node (lf 88521223397525) (lf 106115691405487) (lf 68726792478765) (lf 88521223397525)) (node (lf 11476967587) (lf 1925339) (lf 1794235) (lf 11476967587))) (node (node (lf 7231862348606289805445) (lf 3288719403) (lf 123709890977949) (lf 109961363914776)) (node (lf 954848892909928580) (lf 106115288604825) (lf 130857454854342) (lf 954848892909928580)) (node (lf 4228112407) (lf 106115557171377) (lf 139104127639781) (lf 4228112407)) (node (lf 125905424130181) (lf 8707854109071898083468) (lf 141304157569248) (lf 125905424130181))) (node (node (lf 756688309946753156) (lf 62126769446959) (lf 1826911) (lf 138549740404776)) (node (lf 118209782210711) (lf 35738221912093) (lf 7047258153) (lf 118209782210711)) (node (lf 35736342732825) (lf 112713432342661) (lf 7584211047) (lf 35736342732825)) (node (lf 127005875314855) (lf 1080987069898653840) (lf 3326223) (lf 127005875314855))) (node (node (lf 1433759) (lf 106114751783081) (lf 436900847076114464) (lf 117659958689846)) (node (lf 828750302635278472) (lf 35738356244535) (lf 1080992019110232232) (lf 828750302635278472)) (node (lf 106113677893785) (lf 15436792007) (lf 508967238012370992) (lf 106113677893785)) (node (lf 128105521225897) (lf 6510272597) (lf 3326257) (lf 128105521225897)))) (node (node (node (lf 2483101701) (lf 33538124898341) (lf 68725987057755) (lf 3277149)) (node (lf 10403111059) (lf 30239925518358) (lf 1062977070777794724) (lf 10403111059)) (node (lf 6936696433977169445004) (lf 105015911309487) (lf 68727060930637) (lf 6936696433977169445004)) (node (lf 55528088969251) (lf 7315529805) (lf 8389361724) (lf 55528088969251))) (node (node (lf 22541666230281) (lf 7449600047) (lf 139103322218709) (lf 94568469331996)) (node (lf 47832447000599) (lf 1531963) (lf 62129454243941) (lf 47832447000599)) (node (lf 12819112095) (lf 9445602264933595545760) (lf 132507057823949) (lf 12819112095)) (node (lf 1026915284114751620) (lf 62128917192777) (lf 3162371) (lf 1026915284114751620))) (node (node (lf 24740957921293) (lf 35737416605713) (lf 6376087639) (lf 131952938975276)) (node (lf 1253401) (lf 11658630518499585654812) (lf 7047028777) (lf 1253401)) (node (lf 53330676293661) (lf 125908377247941) (lf 7449927727) (lf 53330676293661)) (node (lf 127005875364007) (lf 14765695172) (lf 3326235) (lf 127005875364007))) (node (node (lf 3288473609) (lf 97318390276241) (lf 9445746397716005126304) (lf 116561655005256)) (node (lf 87421711769747) (lf 35738356211743) (lf 7315742763) (lf 87421711769747)) (node (lf 123708011454621) (lf 44535120453641) (lf 9445818464107210014896) (lf 123708011454621)) (node (lf 8560118005452542083208) (lf 712729) (lf 3350935) (lf 8560118005452542083208)))) (node (node (node (lf 10000343173) (lf 3984766962290204639244) (lf 68725987057741) (lf 3195245)) (node (lf 117108257235091) (lf 104465954168998) (lf 1892455) (lf 117108257235091)) (node (lf 8117414155484147122316) (lf 35738289143856) (lf 68726792429613) (lf 8117414155484147122316)) (node (lf 10773096719422698307588) (lf 14027432133) (lf 901214) (lf 10773096719422698307588))) (node (node (lf 84122371432581) (lf 12819226791) (lf 139103322218653) (lf 1376296)) (node (lf 87421443301523) (lf 12819325083) (lf 7584161895) (lf 87421443301523)) (node (lf 14966579355) (lf 1613893) (lf 132507057627309) (lf 14966579355)) (node (lf 56628540153895) (lf 123709085556937) (lf 3252619) (lf 56628540153895))) (node (node (lf 112711552966797) (lf 62126769446953) (lf 123710025195679) (lf 1638472)) (node (lf 84122774184073) (lf 103916399599773) (lf 132506789404873) (lf 84122774184073)) (node (lf 87046200935750735069642768) (lf 1026932878649892996) (lf 131407411994799) (lf 87046200935750735069642768)) (node (lf 1384489) (lf 120960574849172) (lf 3227941) (lf 1384489))) (node (node (lf 5436219409) (lf 132503030833297) (lf 7181475939) (lf 138551887888456)) (node (lf 102815008776339) (lf 34638576148511) (lf 16040960235) (lf 102815008776339)) (node (lf 123708011454609) (lf 936859236700815496) (lf 9445818463007429755056) (lf 123708011454609)) (node (lf 58827831877675) (lf 696345) (lf 3227975) (lf 58827831877675)))) (node (node (node (lf 13221601413) (lf 8707655931444491223180) (lf 68725718491165) (lf 3252619)) (node (lf 117108257235077) (lf 104465886920854) (lf 495453140528185382) (lf 117108257235077)) (node (lf 4228128799) (lf 106115691421873) (lf 110016824868412175078228012) (lf 4228128799)) (node (lf 125905424130211) (lf 15906480325) (lf 141304224686305) (lf 125905424130211))) (node (node (lf 92919001391241) (lf 1450033) (lf 139103053652125) (lf 109962437656616)) (node (lf 118208171548823) (lf 35738222026781) (lf 7584161893) (lf 118208171548823)) (node (lf 8191210140627843104918) (lf 55531042021381) (lf 9298240007368016167116) (lf 8191210140627843104918)) (node (lf 100616656707747) (lf 123709085524113) (lf 3162383) (lf 100616656707747))) (node (node (lf 385041) (lf 91882494582086001678942224) (lf 1843297) (lf 1867876)) (node (lf 6789122479188201341064) (lf 139101174472861) (lf 132506789388457) (lf 6789122479188201341064)) (node (lf 106113677910169) (lf 179226167279687) (lf 1974385) (lf 106113677910169)) (node (lf 468400752277372936) (lf 122060220711062) (lf 3260715) (lf 468400752277372936))) (node (node (lf 14027071633) (lf 132504104607889) (lf 1876069) (lf 125358687682646)) (node (lf 1286173) (lf 4228309039) (lf 62129722712165) (lf 1286173)) (node (lf 2885984291) (lf 1044949476249731208) (lf 2072811) (lf 2885984291)) (node (lf 102816082665643) (lf 598041) (lf 3244363) (lf 102816082665643))))))
set_option maxRecDepth 524288 in
private def p2477558 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x152c2cc47e58a8212a2285c50b0bfd1f8e175859a8fc30bac3db47df85ba1f423eec2e506551f6e2a385968fb313fc23b84848faf150c27f85648f070d143c147d5868a134c24547d385d61d5a3e8c335065e0c343b445278a72149c1c447cf85d61be23e6c2390ab51f2e17583168f930ea423747c7836e12d43e2c47509391f0e1d485688f8314d42ca47bf889211343574033806613340f0404f8496013c10b464f8c9e14cc1c4452b8a7a14ac1c447bd8a1a1d423afc0a90e09183e124860e82671244246839f06a90336099808f01991bf612385010d5d1bde2cd8319062e163c090840108a601cc2dd861484df09bc37b46a1840206740df818a8c4f0c1416882a306561da405e829881f309b4153832a818f03e4063813707c1188e2c283888c43188435086268c430fb41ff862a8c3f01041e080828c2f025c3af46138c261ec411083a107ad184e1d1839f07ad17be078831105711756168826304e60c1c03480f1057116be00f805a833316bc2da85d50bfe14540cc45258a4a0e222f3c5ef0bcd17762f785dc8b9f17bc2e745bd8bde16f21c0c6130701176e30f85da8baf187c2eb45f78c3e17da301c6230df9000e31180028be7188c30b45bf8c4617ca030c62100c10e06301838080c316fc03045c38b860182371c2a50dc5123e26a848e8e2312c4388470585021c12370c4df0dc11b1e15086c68f77151c3dcc47509351dbe1b084a68d5b0d843b745c58b8a0182181c5990aca091418145ed879615f2181c5970aca04ac12c85ed060516ce1c086ad0c21000e2d980028f6f151c2cc46cd898e132c343461d882a162a03ec07d0d99186e156829684ef15ec242426584ee099403442038406062a2fec4470b3515461c085510bfa188c30d45e5877a11aa1d2c5e50c3a174a00ec03f0f0e03a41d2801d00b91ed622383dc8f67031c14c47b187460e9411047af81820f7a3d6c04501d11eae29884948f53114422786ae8ba3174403041838366060a2e8c5bf0c4217423d3c5b10be117b62f680608b8b18742e247a587b612723d1c2e50661111607f84448f430a9c19a479f81760f82247c1a5091d1e7606083e08f3715042ba4799881a163a371c299052e02f4371479783860a5a3cac5750aee0e8c27b83888f2715042cc4791880a0f723c7c39d07320dd23c6c5410d491e2e186830b00d11b1613c86c48f1303040734787807e020a3c2c3af0ad11e0e26e848a8e4f00f4393478181521dfe22383e08efb0674100821a8ef708040c54779808607c23bbc05302ca04622d7c6210b5e000a2fac61f0be91dd602281f08d930a8436447738832163a302c60507011dc60d8829e8d970a6c14c82370d951dbe022837a8edb06c40ef476b815e0a323b4c27304c601a20b6c25d02da01822e0c5c100c11d9e1ae876588ea12623b1c24906391d8609b80fc8ebf02ec048475d838e0a5a3adc4d109191d66062829a8eaf0afc3aa45ff8bfe0e023aac14706311d4e06083e28ea30cec26084888e73023c39c474f81820a623a6c2e5052d1d2e270848c8e93030415282988e8f1354246474584f615da06dc0db03d11d0e27185768e830d1c00e83a68e7f06fc14b473d869e124a307c2bd062d180630785b9870216e4300473b8362127239cc13301f91c6e26a871a8e6f1c8c0d381ef091a12441cf801b06a91a6e0b0869a8e6b030414d473386c2134c255473189aa07aa397c4b5036e076a25ec1b7097a0772386c70d0e5b0e74378472b82e209e415383328bdb171430e85ec8e5314242c64727834e07ba392c34f079d1c8e0d3835309211c862a984a68e3f02f4034471d89fa162a38dc19f09191c66178859a84d309a403447178a42122a38ac09f07a917ee01d834b06f509ae13f826b00d116c62d885fb07011c4e06086d68e2311d4242470f86ce136c1b1470d8b2a1c2e29185330ddd1c26037806d063513c627684f109051c1e09b840908b51bee13686fa8e0b0be414647038a8e158a380c36107c91bfe07980908dfb17f41c046fb833a07a2367c09d087a0f4a183c3070d9d1be6225859a8def098403446f583860c3c14a46f3876e11ca378c57f0ddf16041c446ed886e05a4375c3bd08e51ba635c865e8dcf07c40c281f28dcb0c1414c46e3838601a2370c271034a07ca36fc19f03dd1b7613885350aed1b6e0e381ee8db30fa432d46d786c20f8a36ac5170b191b4e1a484908da306fc14d46cf861201a2364c1c30d911b3611986cb825e01a2364c30b05291b1e13381c303e11b1613380688d8714342b4435986fa0dec1cb83588d830d8425545cd8c46173235fc09701c91af615386548d770ef41be46b988ea12c424346b78692122a2efc61d0bbd1ad613d856e8d67197c26e86628d630be42cd46af80c20e042e086ad8c4617f2355c33707a91aa617883168d4f04cc04780c88d4b111c2cb46a3836e126a350c3ef0ce11a7e04b83d28d3b10742c7469b82e601a22e3c49b0af60a3a2ddc0610b76171a34cc1b705151a5e1128221030e08222dbc1530631053e0a783188b6b000c2db85b48d2b10a421c83888d27000c1c085b50c3e17fa348c0730bc7018412f816d8b7e18842f1415d82da0574034468f89b2071c0f8467d836e126c2a4c57b051506e60dc8549093519ce33983eb07f219c2339c67d07da19ca346c349079d) (ReplayFast.packedGroup 6 0x160c332402d8b06199416b85870402223430985250cc60b5c2c38201111a225424d86470c6e184c292802d0066062c0c6822109fa1b342c1820b01fe197c1c8c2e5072216a432a858b04ae0c6c20685690282166c1d48465088e1916237865c87230b9415783150b161634167859b0b3217ac200854311120e442dc46138c8a00b209ac663020f197c068c5090b1500ce01682e50936191c44686370b060b5c2c38201112a06c40c281cb039a086c111823f0baa01f427e888f026a01a4332865f0ca21954263831b0522077c068858b0c4a103404e8776805b126c323888d0c6e160c16b85870402188c15c838b01e200b40c281cb039a086c11180690baa099427e806b0cca194432a86630b160bc438c87ed0b32048420084fa805b160c33282010936062c0c682d70572161c3118647111a18dc1e688950cbe131c08382210a4a184c27e8663013a189442b865504ae00cc0168568820f03c421d82d7047e09940838119013a221c4484107820e0f4a323c1c10ef5126e100858705ae191c31182b900ae03c424d88990c6d19060c68640913309bc3be449b8cc2161c311853b0cbe0b5c32385870c46160c02b8201057203c433284750976222c132866310b6142424d488b8442086c27e818d0909215e10082d7057203c42c3862300ae1da4110839f1115191e446858305ae161c10088950c8a086c292818d0cc2197c331885b0cc91916446807d056e223a321c6610cc6215c32f46418c82191c322885b0c85225e32287b70c8522560d086870445224e331873d84ae18da29dc1a10a761cf2448c6250cc6195c0198636911f161c16b81150b0a10ec1c446878a521a1a446c58700ae188a343c53b07111a1633187b70cc112be257888d0d0a12e4343488d896a130c34444af8c821914257864291170f3c08483d4911314242444887868610ec1e7488585f20a2a292c525044108be2cd822f0b2d220e290848c9103148c1c44861806a16f42fc429985460a622e8c5d102ad1dee0ce877a8fcb06c43f245258a6e1492424c2a7007e037a2a5c25b0a95126e25c849a807b069c01e473789a22122393c7270e6d006615080188ee70b143b94767895e1d9a399c4d30e651e0e27088608c9f14bc3c1452b8a56193a425c4d710952136296884c846b161411a45af874216ba432c40508b9012e03c804a878b0d241ea439b90ca196a1cbc397078900f6270834d007a0e6c24a487f838e012243ec305052d21ee0e386c189b61b02413c44b0892209a393c4e10e4d21e61a4887789c2122a43ac0990015012626a84aa80331b1c0e18267009200640f5404980ca012436347b38f161ecc034487380f601240f7487183860c3c14b486f85ba19223e2c50d10ad12ce0e084a887cb12cc3e2433d818a0f9219cc339067a1a4a09cc29b02720a5a436c43b08560e22435c3d507a60e741ab403d807a0d341bc48698cca0b0c324486786c21dbc3c683dc90cb151c11c486385e6153c2cc4861807a217e0d381f287370e6c1e3485d85921b5242dc50910ad21663f985c1089a166a42bc475095e1212304c04503e517c60e6829a8b63012c073401781c6005c073407b83d601ec0f74237834e067c00542358b0e0e22017c235046e062a016c4bf005a14243ec848903c2162c1c88341005e17c42df85b10c12103c1da48558a0a1632406c47710190a7605e829c90a702e435f46db8826163a069c2a50db500a601480d290a3027c005484f854a02f4073412d81d204b407246dd8b3e1b72426c4d10915212e2a9876e8e671ccc0e8876e909314c40d2848c80df01bc0388568908f09c42b748458a0e1632421c0a906b60f8a37ec2f305ea1aba280c5010b19152e37e858c89f7152c2a186ae841313ec1044841813202840054765895e151c3b247bb895e1eea3b3c5470ecd20fe19b8482907b0b2418b483b839a0a7a064c3e307ba04ec04580c88a170d7424f44ff89fe142a41cc40d079d006e04f83d500360392214c42907a520de2868564906b1c2c418483382621172418c595105f15fc34a482d8a5a1c34245482b828a0c62414c2c10ca509a613e82688e9b06c43a6482786be17dc2ff4825877a0dfa411c3cf07a6008c1ab482185461e2c14b8299039e1c7a103c2070315207e1418285000520760db81de8473112c2cb41d1847207422e7c2b3010e13be15882b309de03b42e78604903710442c748198a22163216dc63105b6192224dc5470aca076424d481785020be434c48158586163a2f6c5410b2d0ba6010800a823b0ba408e8318850f0a1c2f64813845a08a40ed4811858a1a7208ec11d0565203e114855085ef11dc24140ad850202b417b4545848a1512406c5ff08f216d2405c4150b1d090e12182f3062d202626b8807839a12a22d3c45f0b4d201616086548c330be42cc42b585f20ad228ec51d07021862401c23f0ac918062a1859888431804210412382460aca400c41b0a1e162a3f8c4790fe11ffe269848c805b00b40c981e082fb07840be81de8ffb06f40ef47fb80ae0e9a2a2c5450ac90bde17b828c8ff31fbc32c47f78cba0eec23947f58a5619223f9c30105fe17023f8c18f09091fbe1fb8624829f0afc0a7400f83b6003c0ef460f85d6183a3f6c2570635168e2d1865c8fd71844229411f823e04842cd47e98e66198217dc2fb0fcf)) (q (ReplayFast.packedGroup 6 0xde01b80e1061e221445e88070c62027432c430f917a0c3c1b9c09d0c610c3e45e86310136025432c800b005a22d2070c583114e030401b80e10b06224404d80950016198441d82e5061d00de01b88a7006e030432982eb061f1dfc2cd4037917e00da065c3f90cad00de1f5863101c2198432d80c10c82160c33280371016163c45c8658806f0c3c15d888d0196002c02a803700d203c445440e181c2197215fc2bf0ca5053e1a484dd06e901e606080e501c601e436540e18caa0fc445b80e10cb2194c04e82eb0263053c31840e1916e0fc424b86590ca61f3c32d80c107c60d941f083d307aa10141b9845b0262038245bc3f10cb222dc04e8631117f160c45ec8990cc922de45b80c1117522de31b84bb07e2196445b88bb87d6196a45cc40d07a522de24b83e306b60d941f084470b360b9414f81b1093a11d41e2865e916b1994446880a916711d4258849c84df067413781e882f304bc0bc831291630afc31841598072056413081a30f07070c0f4405186320c5c03982410ba100f61a68051007a09a43c141598072026c0b280df02b201a20b2c03f02ca037a37ac6f500d122be04d829b037e002a456c463063122ae18b831904aa1742454c159021d01b603685d0914f196c3e78652914b22540a7c14f0ca5228e32482c70c61227e44f866291430fa432c489f897e197a44ec1430296170a415c2f51055226e33286311133106444bc2cb0b1d225617586529123194c31882eb029d223e079800a911b19941648648910f194c15e8648910b20a4332480790161992117c22f0aa2165a2e7c095100d0c3e0e7830f053d048e09185ce8c83031432080908037030400d800a806f026c01b816501c10a5615281c705291c561a9871490e709fc2bb486d86a606a4249485b82e2057c034485781821b92423c4d9108d204e1768247062d1a3e134868e900f026c00547c3839a12aa36fc1bf0dbd01460d38051004d05e603281788f6300dc074477d808201a23bdc2a5038e0a6a03ec039002e039403e802103d11dde276880e8e1f12b438784a88c370f3434a861a8e4f12441a7c34f07111c2604580a28e0f0d2c1e8467b8a660ee42b646438a621ada320c70707c118e626a86388c7b0f3c01183d28c7308dc39388728c67130c242461b8cf621b431945ef85ce0c5a2eac25b063515662a184f48a4b01c42b344af881a162a239c50f083e164220ac1b70f750e4620c82d9859a163a127c0b9053508f621b82d90b2905560aa85ba82bb06dc14841358a2e1c4206cc2c30b19029612786ae80670a04442402d805a191c16b85870402223444a80330cbe131c31b4033814a157c01680cb0ef6191c16b85870402223444a80330ca2197c31b86550a120bc444987c30269029601680cb0ef6191c16b85870402223444a8033046a0e2c328865f0c6e198c32a853708e61494178822301e208fc0c682b900fa166c2cc81e1022a204c384840d086a162c32e85050f7d00b601982d704020e4444682350bde11cc2c38895014a080416b8587111a22541c885ef113208d423984af005a08fc33182d7031a088c27e86610a8e1592052c6630cbe216c330402d85ae08044468235072217bc239868505ca0e142ac8033005a086c3d88185052e0a7c11e80a502320574100822109fa162c32e84150cb10296003800901b20292239c2650a6e08821c8c23505ae161c100888d112a0e442ea8221043613f429b818d0c850e4611a82d704022234239861b072201f431c819d1132088c07887768c7311cc31b439184021df411085370721186e23982350066162416b85870402223444a82b901e2226431e863905e2186c110821b0a6e190230dc265112d11ce30d8473046a0b5c100888d100e088230dc473046a0b5c100888d0c36088c403c5370cc5186e11f82d70b0e08044468895031a186a379c23103a911ce100888d0de611cc33086510ea30bc43db46f385ae161c100888d112a195412b861b8cbe1984397865088e70b5c0c6821b0baa19521c8c2e5112d0cfe2618193067e222209ac03305ae161c100888d112a04d4206803301ba142412b877b0b1200b432c85a9063618740a082b788e6197206ec2d70b0e080444688950cbd032e06e82d7040217bc0658265005a161c4468895039a062c0c6877b0c8e00cc2c4820b01fe197c33186590c6e142426185a90722162c30e8623052e103432e82ad02d21bca06ec2d7040217bc0658265039a062c0168587111a22540c680330cbe1d4433140cb8402073416b877b0c8e161c44688950a4a032c06e836309d2201c232823b10760a5c06082ac81bb032c100888d05ae161c0e686470a4a225427484aa81970b5c2c38201039a191c44685250ef6032c1b084ad08ca08ec389861a8197215c443820105ae17bc016888d000e0024065830f056e01a408b81650149032e0e6800910760a5c06e80ca910f08042c382d7110d215e10082d70b0e215c443c7b10c45215e16b8007111a00b400481150232029415b87ed839a20ec06c82968ef7191c31b877b0402223416b8587112a00b401985d50436063411084fd062a082c15780ff0cbe1964261858b0b1a104420d82cf0bd61f642dc477b85ae161c10085d5111a149433147518cb214243a886568eef0e8c08a46138eca1f6c24dc35b0f6911962c2855a8067) (ReplayFast.packedGroup 6 0x27c1e8453589a21d6c24587c303df009400540d3808a16f415280d303de0d9a277c4dd00760d3441242e18a6a0b8225ac5850b0e12061a783ce879314cc4404287813e1ec2123c045007221aa120c39509dd05f61fb80758abe16a425a824100ea194c01987050b36166434281b10152111c2a083e10e1d01d631b82470332117c2af85a904ae12d4120875109961f9c18d811f00ea01b42b481e102fa063427e86530cc20a0438282870cbe1ffc2ec428789020a1c2be85c90791091e25a82bf048d06061408181006509061208650824b04942cd425b8b66114a123c2410abe16a418b83190286091c12d81990ca2166c223845f0f6e19842a4844f0cb60a442ecc3f50cad15262dd861507d2114a120c6250482157c2d4855f0b321a142a0851f838e0a9439a870e848312d42af85a90e7a0c6c31b86530c1e132c2af80dd0332090425a86530e7a0a242c4845f0b521edc17d8599023e150c03a806d0ad207840be87810bb217cc143851f0afe16041c58388850f064c2408287000512d62af8548848309042af85a90abe1a140e383f50cae0fa4360865a8483157c2a482bf0b521772052c24101490ce626d86ac814b0b240524179896a0ce2021c04302f11a6615188568c871344321469182e22122320c3a10d39177639e83168bab132c0ef45d18aca159c1c783b48b530bac32985498b0603720a5c14b0639037633280dd0cc511be2cc819908be11bc18b82290ded11be2c784110836166c2cc83170632114411480a50d2105460a885d481bb0fdc06e86250a92221423785988a9306641878599092a11bc15d86310f961922237c6ff0b19037606e82e505e20bcc17a830f03321254328846f0576221431286310c9205a42c386a10b0a173c2a4446f8b1e1044400854b0332117c18e85d100d61b8c31240dd8cca037433142318462166a06ec3f701b906f616b86ba81bb18dc237819904ae16a423f84cb061e12540de831706360aec16081410c4a194c324863101ba1a620dec495061e11fc22f82eb037a0aec31286530c9218c406e87c48a93152435d41bd85ea0bcc1788801061e095c18e858f0a02104403681df02fa06f430185d88b53095c23783150b520664366830f1002197c31286310a121f5c0b485dd0bfa162c2b4840d0f91177617982f104ae14242c587f10ad2104430285dd037a077c038869a88df0fdc23744b985821902237c665062a16a433186370a8e066425c82570fc21f6c1878567088e0ea431286530c6216140b4858708de152621a838888f3106c28a858a8377120c17b84790a92180c2ec81ba806b00d40ae83b485c310dc17085948fcb0aec16588290c621f2e01687c582d21a662e786990d751e060be87fc8dff158418b4181856206040dd46bb805a04640898055111d1a6e12b87d70df91a6621384350c4508c61218319024222aa061c0c301de02420f7c4e3008a07bc0f9823104d21a6c05f80e687570eac3d4460d807e03a2128c251106d017e02f81568b7b138c35d44f186b61cea24ac2c910310fce0c887c48333066432e435580661f942cc401f803e0d520ccc31507e6066213bc2eb05290666006862482bb16f430640a5908a0292098c4490b350036006865c806f06740e081ec804f09443e5400d8caa00dc37f8037100e04c40ae86650ca2125433282f1113218c404e81d7059220a44468699005a002c00680390346015438a80270cbe0cdc1a58657098a1c6422487810b3215ec141828504ee13c40cc8482903f160c15f47c1861e19922a6c54d09e909de32b865f098a09da3dcc5810a4d0a562c1865282bb0a5432e403d85e212ec0ae803c8dbf025c4284295852a195235fc2cb06310a5636f86bf0c6e00dc14a4781851a1b3e3c0859a852b1944067829505e219842cd84470522032a098c037100e194417886cf02610a56178815d05291256178858f115a1c621e5c34d09290f261e483cb016914ae17087c08a470b8432444878a4614aa19cc1b70f7109de2bd8283050a09dc2cc848709da0ce2405c00f00690a461b0870101520a42116c22d0515201e1f8865885230a440d885990a8212b23d2c0950d311bfe35f865082ab09241638316828b05140aa41318b0604c236fc0370ca11afe32d844b0e311a7600f83568d3302ec37f4673900213ea226c2491079074625584a7030a074203ac0750ba105760db84bb0b3605742a487a4807b0bc40db86990b36057433e8283050a04a42a780b50b92172c01e8002852b12ec17881b70d32057433e82850b36153c22680b50b92172c40f803d8b8a095400740378cba195401e88bb006e19cc44d407d8d7e214201ec65500fa00f211bc4d5046e034a03ec0371176071c15280c10eb20a54368807d001519ce1528079012a202a1bdc045069213841bd403d807a22ea0bcc4e30d3900f601b82a501820a6c0d8803d0ea60d6c4598660807b00dc01e867302f20d9c32f807f808a0a9427086df06fa0dec1a6800b0172039c03f86ca82f30a9402280c101ce1d242c181788ce70d943a98672807b00dc403803d0cbd202e15280c1115e01e201ec2a5008a20ec27086df0016202c04d8367025a00f241dc0b9012a0392405c5cf00f1201e1b287530b06229a3bfc583110d1a761e0837c8c83095c3e5430f85961a7201bc65d006e1952070c1f50315))) (q (q (ReplayFast.packedGroup 6 0x12cc330451f8a3e198231fc75d0cc118ee43f8660806f00dc3304237846e19820e8c1d10cc118e638986608be317c43304635908e1982317c68f0cc118b63e1866086730ce433046298ef61982307c70f0cc1182e24b86f28c0b1fb433045fd8c8619822fac6390cc1179643d86608bc71c0433045dd892e1a122e9c6470cc1172643386608093012433045c58e6e19822d9c76f0cc116c639986608b53212c330459d8eb619822c8c84d0cc1158641086608abb1f5433045598ffe19822abc8090cc1123e24786608aab1c6c33045538e6219822a5c6d70cc1072e0e58660839f073c33041c5838a1982252c4a50cc107060e08660839b0734330436186c2198229bc5550cc1128e25186608a5f154c330452d8aae19820e3c1c70cc11286250866089b3136433044d589aa198226dc4db0cc1134e269866089af135c33041d5892e07520e9c49703a512b62568660895312a433044a7894e19821b3c49706cd139624b84e486cb125c1b244d189a21982273c49709cd1486290856c8a5717ac167451d8e22004c241400d87ee003228cc2c50b1913be15382d505160cbc13c830689db08ec2ae44cf808a03043c486c910b5130602282a703e512ae19a832f04e60c1a243c32f066a09fc183447b854e0a2a237c03910bd07ae0df81ea88070b2c16b428d85fe1f9a120c2c310310476162858e81a310740684101866a0cbc18686c4810f0b041738281051a0acc08e83190b1a163c043840302020902094c129051911462c786050b19113e28484c109051136343849280fb011415280c10da201f407243cb89c20f2a0fbc1f70ab10bbe2048760851f091412c85c4817702ec1f1428b866a0cb40b88306802f005c2d840b5851e0a2c09380b485af204c239814b05de0b5a0a5c5010db611cc357854b02950e4e33282c50c61085e28c8217072612221d2c2f90d390e562c284ec86a317d4305430f85d60b0417ec59b0b320c5c2c685610d750b862c6858f072a11ec28e40e185020a2c15881b101c1049617e812505650b5e36d83170632050c2a542c7897e2222148c7bb0e9a1eda137c1bf04dd089e165857d0db617742c6420d8b1a0ac408e8317044e08342f1425f85020b9c3b542518a5e15da124c34f0d5907ae0cf81ea846312ac33041bd897e09420ccc1790cbd055e20d851b0b2101b628a859080a30aec31b888d09be14c40d28271044a1eac00fc3a1003d00360be866300da00f4028852d001a167c2cc83170a8208fc2b983bb0de101b644a858300a31994187806d04620144312800d0b1e10340de889480db01440cc80dd0c4a00f4006845f0c5a18d40b4858f02ae1034175863b05ae00b42c28587071214dc1d083510016025408c4051861e003422f8051001a18940cc825f0c6e092422f82e505e20bd417983e90cb619443b1806d0182195c14f84cf0ed9097e00680dd04be0a42118c00d08be08c2148c58f081a166c18c84470282179212fc2eb0ca60fa418782f10ca20b94312800d007a037427784dd0c62196c3d280c100160a7c2c6818509fa12320ccc66504be06640eb800d08be055e0be830f02ad097e3328199001a117c028c30f00a1066617886250ca20b943a486d8807b196432f817d001a066401e825f01a6198c2cf863105c21922069c20b0efd00f60cc862901a600f40be800d04be0b1c33186370c920fd432b83bd0b91097e37b81990c52034c01e800d04be0fd432b84e305210cee33083610cb50a461de859f0521097e2cf83f50c7e0ef412f4291862e0c6411f81410dd610943ca425f863205042fe8470847b082c44641af84e2192202fc2cb0cc900f62cc859b088e1504006845f007a189402f8651035e05f41fa823d0cc506be26381910492076c18d81e1036a047c036403d801a189402f8651007a16642a083f502aa05f42cd8447047a0fa40d7423d8b3e195c1de847108d20504212831b047e097a0d7c6890cea0a44340405f81ba06bc328866508be08c401e844d07ea195c2cc859b08f21f94223845f0c5e19340b482910bca192c213843500be13ac1c4405f82fa113c22885b9101e15442e9805f063506be1878669007a1a2c1fa86770bfa0a441f4868281a7197c31281990c52003406986f680a30c6408f805081a708f431b82a507ea195c1de84e3008a034c36e85a9104a16cc01281ae847b167c26383a50c6210dc376852b0cae192419d81910c1e122432984fd04790e960be81550bb2207c1de859f062e0c6411f81410dd611c421284470b3a150412fc4870ae5055e2cc8317063208a4039811f04be0e940ab41998f821894314800d08be19940cc817d046211ba314c2eb0ca6160c31446ed8b3e1bb237bc17d0cc518a6312800d0dee1034332858f03331f94446400d862a00340cc86288dff1b5433246f78cbe196436982eb0c4a194c332830f037b19243188169005a173c0de46d390ba1992367c3cf0d9b0d0c1c446c18c620b5c32446758cde05f433a44818afe160424046bb8b1a163c1ca84010eed1816207851b0a0e1812356c52f091513b62c3834e88f713b423d84988d4306c43dd45f38be60f4a34ec6cf0e091a6e32083d08be718f443a45dd8a2a1bf229bc3bb0a6e1fea2e4c4e30db916f627086d28b67138c13486e68b5305844274549813e1c1a1a9c3530a9115f612a814a8a93) (ReplayFast.packedGroup 6 0x138c010865910a6002c27680df05ca177206fc2a50e7d00861b38025004219642a480df04f20ddc1cc83c6853b13b41b287530527195c0f1c3ed0cb5037e0ba80e881b702e404b80d7854a1b2442d80de80ff198c26f865e8087010c152807f01ae039a021c0db00fe010c152803f03c619320d8c04501cd035e06d81c30086035a06dc04300fe0404152837b0d8a0c7c14e40d7817a0a4c395806880ff099c06d404380860fb419281c3075e1a2405c81bf0016027c19281c30d120ebc06b82a5017a1b1403480b909da010c1ec8367037e06c41f4866f001601fc294851e875f0c940e1885b054a039c022865707da010e33c832503861a2442d81bf036213b415283af01ce213c05c80c100d20d9c338800b008601fc28fc02306ee147c1df43af854a011401f83af0ce119e619281c310b60a9433c80e7007e0ebc32d4679864a070c34481bf01720304005809f07ea19e2344c85b054a09e438f80e2864b0a9419281e90d0300fc344451f8a3e1a043dd867e8a3f112c3ed866289db13b417287930a3d0dee15281e901b600fc326423782e60584034407d808a01f41bd8367046d1c360b983bf08e11c1e0e082308e031b7c1ea46f7888e11b2376c3bd056d18362cf860c8dd709e418346dd85e20bf235ac2a704f60caa133c26710b51ab6206871c88f7194c312863708f619522dfc6590c4a18dc32b837b0cbd11ee23d86628b6b167c0ba833284ab095440e43718542168c080837102c61b141964283854209ec141859f06590a0e2cf8370831f167c35a41838b6a20340c7828303050f962528570875f1e2c3cb87b2875b2034241436b866e20e21a8c4e3077a0dfa061c0b9012a059406180688057096401581e0846f18a405c82368683058c22c8470832b138c13d879480f709340c884bf0a1a0af4146856903c212241d783ad076600441a085bf10b101ae23a806b097e143438884830ad206340ca835106d60da41f284e5036201ea1b8c78b02ee040215ec4bf0a1a064412681e1091215a4037801106e20d42013c2bd004d1a7629b83128bdf09c43a144e986c213a22c8c59105961d52132c2650ae516b60b1817700d108361de837c80e717bc18c8073041916a627185ac89570b44255832d02ee0c1a2c8c2cb0aeb21541134425884a10cc1c4406381821fa41b083df039e1a7200bc063002d010606082a302ea039c020878b0e9d14e62cf817702c615d2293c8830e4d1486211868c83a70d24346871703a512061b083dd09ae16a21d0c52f0a410e760bb827f06610d163d383408243166c18b83190802048412a86ae83a710b40d5c423071103be29384810b06074c1a280ef034206aa1a2c1d30a4e12042c181a9035719544438117801a1962077c1d30caa15fc2c083890016160c2408527022e03bc0eb86530cb21ab40d582eb001a0fdc32782bb116218941b2843f00ae173c08c88170b3605a4328844b0dd9045e32c83450c6d03be2bf8581071212042c186530cb21ab400683f70b220aec15f86310c4a0e841ce870d0b9e157408b87cf01de196c22d879e868b00340d2888683a715fc2c08527068a075c1c484810b06194c32c86dd0a72193c33188170ca21fe415186eb03a60c2c3a786d88dd71bac3db41d3830a074a379c3f50cb11bb63a9865a8dd70b9417c865105460a5a1a2c6370de21ee436e834510ed1b7624086d78bb2196235dc63b038e1d641b14527890219642c0857f0712149c24983450bb11ab637b86588c9716042bf8021071210e41eb44818de210e424040a381fe028a0afc15f0c951a7622c80690efa0efc1be45a9877a11541b085a90d9a0dd2345c17501c511a61dd842d08d1197626986b68b930d841ee45ad877a15da2bac06904d614dc2ba45ab82ea0ada106c2c10419060617c818084930e0c12440db854e036a0afc2a302bd09e615385c882e305c413c44cf8546133a080c2a10201117e22f85aa82f7117c0bd444388be110a220c45f0881169622f85ac878f117c1e3445b88be116a238c4710cb911ae235865c88db11b432e446988d219720b9c1730cb905de0bb865c82c3058432e416382c6197222ac4550cb9109e213865c884b109432e4423884619720bac1750cb90f0e1e1865c877f0efc32e43bd877a197222cc4590cb9115e22b865c87770eec32e442d885a197221ac4350cb910ce219865c876f0edc32e4431886219720b4c1690cb910de21b865c8b3f169432e442f885e19722aec59f0cb905be0b7865c8a7314e42ae447b85aa168413d847a8c1b09ec19846098afe1604345423186c208c225ec58f081e105c41580a485170b4414540e185f203821aac2f906a90db635c84bd06da1f1a278c08b053e13c41f145ef858217ba06dc85b0386036c36440c986c20322294c4e30c110816102852904450d461c6834106a20ed22e4c1710c19055e26d85c882470a0416182f910221c142c6881b02ae048a34ac1710ac119a61538774802f02f400b415f8cd2057c135468f86c202ea345c6950d9d1a263c586e28d0b01f433ac3650ea519a6325832d0616216a330c2d508f519363c583328c970a8c197833504fe1e2a192c2a7064a0a7436244ed854a18fa057c0af0e090a2e255828b02be1da213cc2790f0d125e24b84ec8c8f1d1c330435586aa1982321c7210cc114d629a86608967)) (q (ReplayFast.packedGroup 6 0x163427e85730a82126424d8596818f0ff41f7865b07ee19641ff865700d6199424087290cc501ae016865507ee19641f7865b07fe195c1fe80cf057601ac329839310d210c406d816f0d1a198c32f86130a960d841ee845908aa1ce408a811300a6015c42080c900d20e240e6852d095901ae1fb865907fe195c1fe806b0cbe1484346842d0c4501ae15d8665005a19541fb865907de196c1ff865707fa033c063866300d60b34318843102de035c2a581210bca0324353811282430fdc1fe82bd0c6d035e0b784310a8e165c223858708d60edc311406b8cc60ff41f7865b07ee19641ff8657049e00b409081570cc6151c324865504da075c33285090b2e1edc09582e501ae0a84438806a81af035c32841218cca14241fe83ef0cb60fdc32c83ff0cae093c157802d0c6e162c206812106c20f7422a85850d9d04862a384150605031e12782bb0b3e0ef424080db068211d4318826b059a1924255812105560c14198839d0b5a07fc15c888b0816031c2d784f107a9048623a85ef09fa162c1b58482805b04840168884824319941fe83f70cb20ffc32b81470c6210c4346865f02421b54324858d09fa141428a85090cc6163c1de827109c610842b884010bd9093e258826682430fdc32c83ff0cae0ff40a3863108621a3432f86650c6e163428285150486163c09082eb005a194a0a3c66507fe195c1fb865900be051c11d868d0cbe098431b85750d7d08ee02f87990cc900b633283ff0cae0fdc32c823b0c6e093c346865f04c218c40168649111a1b52133c481097e198a016c3f7005a1962130c66507fe195c1f783fd00be051c3948663077a138c2c6831d063213f42828515047e0bd42b886db0a82180c3f58596849f19941fb865907fa093a11dc66507ee19641fe823b049f1034218858f00be18c211dc3ff0cae0fdc32c868d0cbe21742c886490c6200b601685f284671f7c324422d8d76071c2fa420d84ea19220cbc2d10c9105fe0bf819683e3210431841ef88f61992072c4490b2d012e071804b01c900360e68557001907ae2bf85810d9a0f5a0f4c19f0b7907662a3835f0bf20764381856500ee16ec18087b683b3140c28988270b2d070e12686c2837f0ec42b441bd84ce13ba06bc2ff01ad068e0e2866882e70bb4116416d9016175201ec3f7007905962d1859481af159406b856282c709ac3d1416189761a8a0acc5970b320c04229413d84d60cc207bc59f065e03dc196408182ea01041978335061a1e2c040870d10ca0ada07bc16304d500e60e384db0071037e2cf85a881b7167c0b784310dd9035e03b816c813b136c383408383b2159203ec2c30e5101d62cf85ad066501ae195832d0b4e16b2028c63d0e120f4a01cc2a1061a1e2c3628778803b138c106400d86c612b2003c00d019e00f4006815901860f641528007013e025c04e800b0072014405e80d504de01d403e806b01ae197c258847506ce192400e827d0cc61394286883f06ed0076041801d00ba11ac1c1845c81af0efc149406b801a01f403a8039054a001c04f80970016014405e826f0c9206fc1e6865f02b207c411f827d00d6198a03ec039054a001c04f80970016014405e826f0c9206fc006865f01860f64317860f0cc615040de407580a202f4003809f012e002c0df80c307b201a403a86050476183a03ac159001a197c01c82a5000e027c04b800b00a202f41378649013a228c03486d50cca10bc0df86e3046607a40c686e9066e0f3a028c03902b20a9413086cb01cd00e6061804501bd001e0ac82a5000e00fc01c8069017a05840714039800e00e40ac800d054a070c03a8051027a070c0ce81fd031501d601c8045054a05a421880e307a219041ab811103d60e0c39c40518c92003432f815900e9001e0ac800d0cbe0a94072812d01d202e40b48007001609bc03e4007854a0564074816901ca02e4006865f000e035c0f781a307a21924451805081af0a940ac812d01d205cc0348169001a197c06d807d8c9201d645183d300a310bc37f400d801a014438a865880a30fa4061400d88fe003405c80bd00a2198c03f816480a3030c06780750cb201f406f400d88fe030c1ec80cf03ae18a41b3800d00ea0fb42df400d849e030c1ec862906ce11fc0ac82a503ae198c03f80d70016083400680970122038c1e980f702d2058421180fa801b196400682bb04d20142106c045041909a62ae882c849f0564152826082cb0a9413480d708de002a0acc3eb018504f6127800a8187196c09e816502820b940ac80c3063104f60b2865b01820a940738045007e1cd40e181c700d204f41b287ae84c300fc0b980e682cb1d2432d40c381860566010865481870a9406086d102ca0abc45888870186056400541658ca60a9406086d1019e1d24438829b062201a40e3803f0d0a059407f88a30cb200f40be86e10cc5059631885cf02c907ae152887081870a9439a81c3018503de04880f70de9036e130878281af0a940df81eb027209a2010c6810041010e1ae86568043010c15280db004203043ac80d70da20ba2010c6d900410a761e182b685270f0c27240db8086070c06d81bf01720ba434440db8386216c15280e68043008432c84ed0d0a036c14940df87da195a06dc4ed0d0a0d9c06d86c710b60a942fd884f00161b14373402189da010c152829d099e) (ReplayFast.packedGroup 6 0x109c318415b82b618c2029c0530c61015602a863082130424318409b813618c2050c0a10c610436086863082d705ac318416782ce18c21c6c43d0c610b4e1698630812b02543184099813218c202bc0570c610e0e21d863086df10fc31840f581ea18c2078c0f10c6103ce079863086431cb42ca414b8596052a15bc4750a39012e002804a845b0c8415b4019804200620abc59f02ad030e061822c8387130c0e142e3823e0b8a040c2a30101018e269806283ef140c0fb41c9823e0722137c2a104dd037e13d80de864713441d04025804a192a0d3c1a70795095602886628187030c31d83d906c5012e04b804a849f00c412a4249870a0922104c651000e18da0d6c38d071e12220bbc27b0b3e0e4a06ac59f078605dc1ce80e705ca19142cc840d0a82162c27e80d482bb06b40ae8209043506160ce8185049d0c7e21183d28233046431842e985ca0c1c19182e90b310ade3c5831f078615da159c3c110e504862cf848b0a6e14bc2d6834f084604841e1806908ae11b2062c40b012202e4062862a8563198c13fc0510cc9097e2158630846f0a8c143856083f7103421888970c6104be216872481d70ac415981fb01d60dba06ac3c304fe15ca049c0930cb101462c08050807b00f432c40518aba0e0c1e482b7085e014406a8141047e165415d831d0ca903562ae82b7085e1fdc37840518aba0e0c1e482b7085e16542c186f1077603542bb857309b2150425184a10a6e08dc31282ad00a204bc3528644825f04bc14b86510cb6195412f8652825f04bc34e42b7870603bc08540d581de03541c1860902170e6432c40d58aba0d941cf8389084a14cc2ca83a30cb20adc028c3d307c61fdc08580d500a10ade2ae82b687470e0c1e68398873f0e143784399807a19521c1c57f07050e4e0ba87a087070e240ed855d086605d43fb43818c3a19621bdc651014a199215ac337031a0b1a076c28108a618442e6860301da13cc15a414585920512025c0b900950dde13585b486df0e042f0416982d218c21b5c25d10de0cd21abc40d08320dcc1e8432f8be618c2196c4310c6107260e481fd03150c961268511064905be0b78630864b13343c242f3854e18da07bc59f05e603da188c2670b39069612e81a4813b0274347800a860705d413641478b3e051a119c2e510060caa105c2a310de08cc42d830b04160cb217ec69504d90bd640b865284a30c140d04213823e084a03ac3bb04a1006613d84df0542006403a42b7879e18f41ab8383077611a441982b685e70c1c0bb848685db099c24542e987821e6a173c4df11050b8e147848c85bf0e7c1d183ce8333066432441a5834a19220d0c1a10c910996132864885bb21b43244205840a1922145c28b0c910b463e886488587123c3244037806e1922160c5d30c910a962fe8648853718d4324420384061922149c5c50c910a3e343864884eb14ec32440f981f21922139c7690c9109b6313864884c71bec324405380a6192210cc2190c9107f60fe86488417098c324405d8416017202ac0550c910806100864884bb09b4324405984160162122c6970c91088e1118648843f087c32442218442192202bc0570c91089629e8648843b0874324421b844a1922108c20b05c506760ce8648835306a432441ff84e619220dec6c50fb9066e183832a82db07fc32441638d3e18f40054161837a19820aec21b0c91053e347836109b602742fd800a824f151c00040e78b3e111c22c81630b3502d616f863080030974000404381ce022c074400184ea00040bc814f097606dc02181df049a095c09380b50c9207740c683e90caa058432f82dd033219da021c14f04ea076c06781b70976066c24f80430ace0dbc0b6815d0ba1066e0a782570caa053c12686490002058416e866482c3076c13a8175000208fc10882e50662168c33241278d0603bc33f40b5836e12ec2854001829e06dc25d849f000202d41ae865a816b08440db84bb0b8e049c021849f03b6033c13a80b5048a16ec2fc835f07b61f6a05ac0430aca159c287836f076a05740b6404384b21492000c1db097606dc067814f0422171c093816108fa15ec0bc81dd03be093412c828f048a170c2e585d7008602d4000819a808712ec0db814f03be093432481dd031a05e413a83e90cbe010c0ccc65906921484226414f8cb60d9c13a81b7097606643318043077a053c450427d877a13742bb4237846e1fda021c65b0086127a13ac8bb04bb06dc25d85c71086127a109c44d0c91084625d867c83b700b431241d985560cca0e9c4dd03a506e6109821103b5039623a85470eca06e4072835f03b217e42fb85e709fe158c2b283b304b909c63c5832c84df00e431f426984a606fa039c28105ce0b04039414584d212f42288145063909a643182f305f9099e298864884c3001c32841a589c20694260424f895a13a425441a184ea0b441984157877a14e40a3840508e1051e1de85aa8243167c29c85770c8a115c135411f8342192206dc1a50c91035e2888564818f13f428b85110cbe1acc35b40a58caa0b24178858d0b361aa42c78319023e146c20080a480d7197c2628656805b0fdc32c83ff0cae182433283f70cb20ffc32b806b005a197c3cc868c805b01ac332802d0caa0fdc32c83ef0cb60ffc32b83fd049e031c23a87290cc6167c1de834104d6)))) (q (q (q (ReplayFast.packedGroup 6 0xd60c28652804f009400a865f004e199432a8035057a00443288015049a197c0c885a30cae157c44f850d07ee189404082bb016a0b5432982fb042e013c31981c3076a15ec303812500c1004600a824d0cbe06442af889f0a1a01ec1fb81c303c212240d68010806b195c01a86590c12199201ac637004a195405d80250cca009c0ed86370caa168c32b81610ca604b401186d8802301bc0088034804f005432f802707e6199432b83eb02e2196a013c027028a18dc05dc6510042076a04ec0150cbe11dc0fb40278cae0fac1448025002a157c44f865f07e2196431b86650cb6039405d40238d7a0ce404e8023004d05160128654827b1fcc2cd412d85f204b209ac0150e52197a096c7b7002904562d9815f0f9a08c2033c16704fd013635883c10e09005632f804d002a198c0288298802b013432f812d03b6197c01286550cc6199400a804d022a1944010863703221ae419b83f10cb2160403383ce822b033c32f80250caa198c332801509620fac08a8637032206dc3e3872f0d720db40ee835f04960044430411587d6196c067802503ae0e940f740d98b1a036415d80f70ca5013609a82a90cbe145c331858b01b21034329858d10ba0aec32a816f0b3e0514112813d0c1a08fc08a82b90c6e01340fa819104290516331859f081a03fa09ac65f0552145c0a2862501b2194c1f5865b055e04d415680ca826b197c28b858d0b16105c207861d08ea04d415b8483041e15341fd8344855f0fac32d865f09620ab403541458552051432f85170cc6187432c8373055e0644263858b081a122419b83d0855f187432c837302ce18dc06c865305a61bac35a4145828a1952154c663004a199432a80b500a2168441a8806853f0aa414f85c8855b161c154429f84be1024089413985b604e2013c04509b6009c07442998cca04b616686d4804f04b4362802684ff0dcc3d640678872019c1c4407180e2077a13bc7f50b2909c616f8822848b0b3439442398ca60b14394422582de0b4c1984221817a0a6210cc6510cc608340c0421181b2194a0fec42d0fed079e32c81e59022194a09cc2a3027106ae32a81a390ba197a0ccc00706f506261c7839280db107c0364185888e1ac20c0c2a30b6905ee12e82a10655023e04782ef08d502a61968373015105c62c082a880730b943db803882bf13dc2d9415981ea0f1c08a830704320ae20a9c6450d5a15ca09ec0f102de04f20a8c5bb0ce618540ac4141896e151c06b413985a2056c0b5827304e1024e2a086a5012605d40ed40938b3e11c42b585410126014433285410b3e0cc415d85970b1e111c206846c81ff0b9407dc6f70b35034e32c83490332047c38040a183b61be41f683e90cae19642ee83bd00a219942cd8447013219540fd846b02821afc0b4409982ea167c238408d87da0fa42df4067870e0e142bf839e805f015404d8118804f068c42d40258cca00f4013870b00a200942c188a4804b0e341db8625004a034c13b85b6804b160c32986f105d6015c1c6839d062a160c3128153063608fc07d82210436019403381fd004a05ec0058115011a0462013c03d062a198c09d85830ca60bac01387e305f61f843008599073a15040af88310b4a1bc407f83bf0716015c05080990c4a002c0a881390f52196c1d281850ca200bc111415f8b06194c33180270293089437840a981520ec209dc5830cc6194c15f82eb05f61f843e98319062e2274312889304ae176c00381810ca1043615484070b9103fe1c683d281f715fc12240bb829e04ea054c6410231029e0798112802f005c1bb40798596045a02ec21100ba0c1c1e1817080b313f4206858b04fd011e0d586588053167c0af817500a21e2c18683c308e2101422e8079021a11140ba859f0f160c3418283c3050e03ec238845d00821d4c39a861706ca073400540158b42079c26b80150cf61bc200ac01503ce0ee429786ee802b00a42c9852f0dde16840f384d7005221bc05a80a90a5e0acc0f280590aee0ca4193853700d2014407f88bb002a0df402380bb017e029c0714015868e0e9c00a837881ff0d8445d40598b0207ac3668389074e1d0402c40a9905e079c054805109ae00a405a83610f221e3c07f40a991760142014c58103ce168426b85830afe0e241dc853303120acc190856d00520dd2049c2e50b3100a62a081e709ae01441b084a5005208e433383550cd500a60f385a1052e135c028815f0f16189414f8149012602a4014837e8553152c1d185c8852f168441a41e7819601420f2c4d90e89062605a836f0b29061e32c83f100a104e618a80cf055a0aa41fb86590272194c0c3865f09aa067c1ca849082730bac09c41878582160c3694139819e0c540e682af055a0c3c33285990eae150425484d903ca079c2bf86f10cc6062c01381fd073a089402b8244805f061c0c48297027200bc18943c780a604521e0c4470152178a1dfc37307770cb41e943b786e60f4a1d9c25f07a50ec61b9832d07a104ee2a585c9019204ec214845a875f0f8c1d1c13b08b50e86079800a807700ec04d80e887270e4c1c440ff81fe11021cfc0ff0885084607f8210814f03fc053405d81fe017202dc0ff00b5016607f805881f703fc07d410f821e18c208ac1150c61044608886308227044c318439d8a4618c21ccc4370c610e4e21a8630871f) (ReplayFast.packedGroup 6 0xf4a03ec05b0c4a0e3400882db02ce0dcc08c869b06e60e340f5407b8c4a011c0b3801105b6000c02d837307f2195c14f865a80b700e432c404787d6000a01cc3f10005008e31b865b0046195a01ac037071100a632d86990ca500560d980ea802703541834003802a19640148003008e004c331803502de00442cf81a100560b941e1859b088e0262009c0470006004c01c81d70cc600d40b780110b3e094401a816f002208342cf81d900560b941e185990b3615042238152808f004401a816f0006011c01c86530cc608342cf81390ca218643588541088e054c1de85d8808f00543fc4003802a1fe400185d9007b010436c4003802a00f401a80130cbe131c01c84790a121ca43f8858b0822011c041833f0ca2000c38280b30cb601342ec4047802214ac008865f0bbe16e423b854309ea15140fc4039806a004416d8665073205240b24013805200d400882db002600e433182830c6d00e60098637006a05bc00882db02f600e42ec4013806a05bc00882db0026198c106859f066a0bcc0ed40138c6e016c32f80470a1212fc2c5841b08221ca401a816f002a00f400886250ca2004c1fa82a7059e195c3af81b080b7197c02385090b16106c208865f0a1212fc3948035002a00f400886510026016c16740478022005401e80470fdd016e05780ad0e0a1ac430c80ab01d9004e32f80110bd217ac2eb85b908ee1f6417b854309ea004c0bf4035802a19643f7802902ea016c20e8029002200d42c584fd1022198c329859f034200ac172830900db0f0c2cc80618a82099202dc05b0052004433285a304aa082c328812707ea195c1f485a30022082c328865b009a0a5202dc05b0052004417980350cc6167c14581e480b700a400a803d0022011e0ba86370cca1af404040038cbe1a4c00186010fae09643f9403581a2197a014c10b002b00d402380150052197c02d86550b1a01b428282430afa1b6c32f86af044e050c35f405b85961952023c145005300a401ac3bf03b500ae18381a0805300d4015801103b605d414482a30cc608642cf81fd005100d603e802b03b605d41e686510cc6167c0fe8035081a011c08e80378b0a194a01ac59f0022076c0ba80ff08da068401a402b8cbe01f4284807300220184304807d03b60054181865f0a1212bc32f850906d2157c26383cd0a9219442c5841f082600ac0c68193006e1b7c00583d1010a0cdc1d64037806e016a015c65f098e0a3428482c70fb2121430183450af600ac2e087f3025204f201bc385006d016e0088201032e0274111805b04390186030865f002208e403d40738a32194a030c65f002201ec28484af0022076c181865f00f6142400a84c70cae19442c6858b0206107c2098105051a1fc4039806107a20cdc163844f05ee064c2bd85790d5e1a4c058808880c300440ed807b032e1b7c100865f079e0ad4030405b83fe016a04ec5850a7d023e16280e08107197c26385470e22020c3dd407384b206fa030c011079e09c43208222802b005431b404f812e02e434540378b0e1b3a00ac0370cbe013c0ed8015011e142403980610b1901ce32f850900221954130858d0b16100c3a882bb081a0dcc0b482c100e5023e00a814480cb019402d401582ea0a9c3d680450022197c36f80150d42098a030c8050ca5013e01b81db009e051432a80070ca2018404786dc809f00dc0ed865f009e01f428481750022163415d82c501f20184329830705821b7c13c40818b460daa03ec01100f7199443785a3085e160413b40738232044c02a83a080c3195c32f87670c26196a01bc0370c6d00a63c580290539013e00882db010100de0ed80610cc601141a8834b002206bc271865f0562013c00e835b066e195403d80370016025c1a1826100e6194c2c2831f071101ee23a84b10d72063439d81ec80c301f40ed82b100f6023c030809d04c2196c17880a080c3023c030809d8dba0982047c2bb05960202030c36500c102060b480a880fb076c144804f04c2195203dc04f0ca9018632887b50e31013e33182b103b6167c1538011035e05d419982e502ee0aec2c7840d01f500ee3c883af07b9009e034816d057100560e0826280230054013803b0346197c1f9865503b601f432980110cb201ec32882a30d3221f4372865b039a073c05c856107d6002c2d682868023009c01d81db034619541f883f507d2004432b865b0082194201dc63700760ffc312803b07f202041b4804f004e00542af808f059a0182047c175054e0cb41b983b1015209e43458641072e0b4c047811081031bcc01d406787fa189201dc03b03b5018609a80268077013c32b803b00c218da01dc03b0c6d018601380150cbe0914153806680771964027865f002a1434013838102ea0a9c32b8061007601be166858c80c3013c01386570cbe0054286838102ea0fa415381b100c2136c022833b06b101861538027002a157c32d8135017e177415d81bc809f06ac013c0150cbe009c1fc804f0c6e06443de82bc809f009401386550cca0fe400a855f113e197c28683f50cb210bc2c18653009e194401082a106e202d404e82fb00c2196c3b381c70c1e15042b285630b2e094c1d54061802a197c14883d3038e18f43ac80a2809f009c33280250caa160c329804f0c4a0e94057865a809f0fe41fa8659085e168c0ba816108da)) (q (ReplayFast.packedGroup 6 0x196a00ec01d06f600b2021c885022d00b6003865900b6037432a401d803a01f4013c65106aa194a00ec0b9003a076c16981770cc6009c0b780070cb2194433286570a2213242c5840d0822106c134802d06c6010c04a809b001607040244043854e0b4c08980f1019a1b14348819a805b001c32c82a700fa0f64016811b06021b142cd85990102111c2a0879f0966002a016c4fb02a20bfc2cc402785a6009c00f401d817200b4003865900fa19541bd83f70c4a0374056800d008a0ef400e81af07ca07b2016c02d0ca2194c003865907d2013432d402d805a02e416980a902de01f4021808d0db1010e07b860d0b3e0ba2016c0b900a602a433280b901be198c28882d302de01bc02782a7008a010c0058029005901be2c5840d009e01dc00580f30226032436c405380f6009e02982d3071e009a01fc091007d01ae038806f0b6601ac04881cb01661192054c0070cb1007e00380ad04ba007c05440b9800e201a013c0f502b205ac0ad8307004d02360388114803f007c10d407380e20d840e8807280f702b403d4007806a001a002c0050119000e0698002816f074c00140b585ce000a059c311000502c6176800280eb01d400140198032000a057c1a9000502b606d80028157069400140a98586000a04ec27d0005024e17180028123047c001408f878a000a044c1e90005018e0318002810f149c00140858646000a03fc00500fd020e1028002810311bc001407d89aa000a03dc647000501de2aa800280e7156400140498092000a038c4d3000501be2d8800280d71fa4001406989a2000a033c2130005016e149800280a70a3c001404f834e000a025c00505c1011e1a98002807f04cc001403b869e000a01cc879000500de13a8002806b03bc00140338c9e000a016c74b000500a60cf8002804b13740014021869a000a00ac48b000500462468002801f124c001400d84ce000a004c3490005001e332800d000e000c32a84950cc61344124830f0011001e00a800d0cca000c32a81db000e18dc00786630972194c2c3828f0cba0b7432b83f903f61a7c005811f039a09d41038388801f000c06782670622009416e811f07b2030400586df02c60f84062861703f604dc22d400d8cca00540ed8011001e0a8c0108175009e08dc00581cd10fa194c00682410cc50036049800c8043000c00780210c6e00a41a4865d06ae1c72014c0030cb6112c32b83630b2e1504253832509a2198a008c003001e009417e86530546199401481750022013c11b83630016047c0e681c90406156c25640298b4e1dcc09c40258006134412482a504ce0d8c29a8643012e02e4048840b07110086001826f0542030a00ac665005a1894328801506f6000c32a8029010e07ec25a8652802b00540108175077e0b342c6851b0a22141c331858f0db6167c20686f7045d00861c88373076e0ecc20683830712205401b40158ca200a41df80150006047c36f831f025e0f4c206811d006900560018651004a00841df8663002a0c7c21186df079e023c1ca8652802b000c3288637051a0a3c249834f09d61614329807305020b1417c80330a1e0052014c00307d6196c1d286530b0e0e541098700804b000c26a872301b60974153855303e607140e0803f10b601a436f800b016e038a011c51100dd0086001859f09a2099c10681210add006e34680028023000c290828f0cb9002611a8652800b11fc001c0090006001444c8024801300e432c86550012011c00880030036199443782970cc600841cd865f0ea60d6c3b240218006003c45d401b800622ec001800507b21dcc014400f80420a8c31c80c1009617c400d40098caa0024001865107d6196c1d282948013011c00180050cbe199420c83f907d6195c32d8651001e131c2c585050a2a00243e38179036e209c1af854f0b3617e418085bb029a119c03b8070801f004400280030832041c331820d0cae197c17980230c6e14a40c6819d0d721b7c3554009821a000a002c0050006197c01d84750962002431283eb0cb603043a9800f06b60b943b8849c808f019c001403b800a000c0048625008e196c31c80ca801f000c37c859b0cb6111c3ce4005800a003c2c48144801f014c32f800f096211d4002803b000600e432c80090c4a162c41f835680a7197c00784b1000a00ec282851500a6195432888630006197c17887c70b361efc127882680a7001401d865f0a12198c27e800308be004431b8053035e194417885990a8215bc27180ca80a7001432a400f800a00ec0018655001e162c32882f108c2166a007c00500a6195401d86510cbe145428285090006131c17885990262203c2a885ff02e606d41158285001e060a029c05300121894002803b0006197c01c86590c6e195432882f107d6196c0a7806b0b16103c20b83570e320cdc2318599037608a418d4053800a00ec32f84fd0a12198c002800308be004431b829b0a82195432882f10b3100ee012866c800b0014004c3fd0005001603e86250076004416d80030272059c151802104da016c1b985a7041a0cac185878b061a014c08c810f04be03f4002800902b9016e008803b02ce04e415182db0072000c2d3820d06561e2c029861f07f219ba01dc62500b600ec1b981670c6e0bcc12380e88077016c03d865f000619441f587c706b60dcc001865b0076) (ReplayFast.packedGroup 5 0x16643ed86db0a0211cc095825a8027002432d8013000e000c1b287b50fb5004e00380030c6e0d94331807f00a2199400a8013003e0b342c7840d083a19641e9858d0c7a028c27e808b031e1e341ef40138b3e05bc011865900a2199413d80030026194408082a10032036427e822c80270144332859f0246194c16980130449008e196846d065e11540148086802b001c31b866304f601fc00680ad031e076c17985b5016a125a008c16705460b6c013400f81220042004c0cb000700d433281db001205d400a800f0006008c055801b04da079a00dc0070c6e049c3284003879a003c00480150046000a007c0070012006c00783670cc6002400a8147077a00943c78099080a1112007c0090cc6051c1de859f001d006e05b8662801f0d0402c826b0139002633281db002a201c04780090832163c2c586df059a13f4048800e802b199400a81db0036011401f803d000d00fe0a383bd0b3e009404c80590f1a15b200dc007002a076c02284bb007e006c020800705460b6c0b786630cb6151c05082e50fb60cac223823f04e6159c05e83a901c604fc084846a8037194400a803f03b6011400d8006808b012402286630482194c024804502de0b4c00386630a8e144425b87b705e608ca024c0ab0c6d01160a383bd0b3e0e3c0ca8636807f00940224033800e12ec2c781b90b15009e195822104e5006e0938662802b0fc432c80270cca005400386370036031c10885870b0a0e24019803d8cc600e6126814080370024033825f003500b6003865105ea18da013c089004e02240f8801d081a1c7401c402783e2007430d84f90071007600483d6802b07c40474007806a0054003801d0043199403c8654803b00740ed8015000e196433286550172045c06e8043007e05a415d80690b0a06240178021004e002c04a80a68043018c36c4015805a076c00e80070cb200f400e80a90cca18741f384fd00e2196c19d85b30c5a15042cb8447067a002c0108014803b00d400e403f8592045a00fc2a70b3e09ec03a81770b6a020402e401d803a001c32c8665003e17640038659083a162c27e80730db1007e00e8665000e196420e82d9000e01e432a8659083a00fc2c5858f09fa0aec00f403f81561fba00ec01d005b001c36b4027800e00fa00ec0b9003a001c32c86550ca21fbc06e804302d20ef42c28719088e0624235401d805a02e4038801d000e19643328637004e012433184cb049a035c2a085b30db10126038859f028e0ef40ab80850725009e003865900e2007405c82ab004e0fa4169865b01ee023403940458b3e0ef4106800d0aed00b600e8071000e196401383e900d6))) (q (q (ReplayFast.packedGroup 4 0x17c33282d7002900260ed80050006025c04f86630c6e002403f800b001a003a002c035000a000c008823b0659001600180050032157c0eb8017092a199200cc3d30022000c0fd82b0800b00d4002401783b6001c008831f003a1a7c02384e70126002a002c005002a000a002c003000a004433284030775001631b80110cc60c7c03f8005016202b405a803a802b08240ed40118022007a009c065043d00460ed800100220dcc44c8654800b00040ed80050ca9004604780ca801300040ed8005833218da001c6550003002400281db0002001c15881d700060d9432b801b000e0fb43ed865b088e1eba000c00703b600140048001007200040eb80030cae006c181865300220b141f680148023001c0eb801b0f6e0b940084001800e00040ba84bb03ae000c32b86630b3e004c166858d0db621142c7851b0c06103407f846d088e166c00c86510546005a00cc007036e1fcc125803103bd004e00186570026078c00380030ce9004e001865703c6001c32881b703ae00b4169859f02ea039c236840d006500060ba8663041a000400c81808003001c006859f03ae00b432881a100560c240098000803f00d43324019801a167c172830d00da1e2a009c3c300c100160098019019e001c001836500090066009800307b2188200ac0070a8e) (ReplayFast.packedGroup 3 0x400280910086045c01082010576161c2c2822300ae0e22004c009015e002a004c001000a076c00480030086045c010800b057605a402a802f01060622004c005100d001e32c800583b6003c0ed8007000a0024001801104ae0dcc02f8665063a050c431814a8023076c003800506e6000c008866300a2017c05b8365001212ec15886570afa1b6c00986510ea6196c1ae801502aa21142c7841f0df900560ed800706e61b6c025401383b600040038005013e002404b800b03ae0dcc14480a5005a00340488201006e062c0ea860b0025002600481db001f00141b980030022014409d400983b600141b980030012)) (q (ReplayFast.packedGroup 1 0xc4038001000a076c02180210d8203cc2c28169012a06240894009800a198c0c380090006002e002823d022d00260028663030e000c0048663001a) (ReplayFast.packedGroup 0 0x7000605f40028663030e000c00580050012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477558 : (runProg 6 (evenMask 217) (s2477558,get4 s2477558 0) p2477558).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  intro h26 h28 h44 h58 h60 h63 h64 h90 h125 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u59 := (R u63 (R u60 (R u57 Z3000 57) 60) 63)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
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
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2477558 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1054,(R u37 Z2278 37),Z3666⟩,⟨(R u71 Z370 71),(R u57 Z1248 57),Z2548,Z4143⟩,⟨Z656,(R u63 Z1572 63),Z2755,Z656⟩,⟨(R u1 Z823 1),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u125 (R u121 Z3137 121) 125),(R u1 Z823 1)⟩⟩,⟨⟨(R u65 Z69 65),Z1126,Z2351,Z3866⟩,⟨Z484,Z1425,Z2626,Z484⟩,⟨(R u7 Z714 7),Z1636,Z2780,(R u7 Z714 7)⟩,⟨Z897,(R u101 Z1938 101),Z3305,Z897⟩⟩,⟨⟨Z185,Z1184,Z2377,Z3993⟩,⟨Z529,Z1504,Z2659,Z529⟩,⟨Z758,(R Z1734 u33 33),Z2806,Z758⟩,⟨Z947,Z2056,Z3384,Z947⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1209,(R u44 Z2436 44),(R (R Z4029 u26 26) u90 90)⟩,⟨(R Z594 u108 108),Z1546,Z2689,(R Z594 u108 108)⟩,⟨Z791,Z1799,Z2863,Z791⟩,⟨(R (R Z996 u28 28) u148 148),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3524,(R (R Z996 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1075 u69 69),(R u101 Z2317 101),Z3690⟩,⟨(R Z410 u137 137),Z1341,(R (R Z2567 u58 58) u178 178),Z4158⟩,⟨Z685,Z1582,Z2764,Z685⟩,⟨(R u65 Z849 65),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3158,(R u65 Z849 65)⟩⟩,⟨⟨Z141,(R u7 Z1139 7),Z2361,Z3951⟩,⟨Z493,(R (R Z1443 u90 90) u124 124),(R (R Z2642 u113 113) u123 123),Z493⟩,⟨(R u7 Z723 7),Z1646,Z2786,(R u7 Z723 7)⟩,⟨Z909,Z2011,(R (R Z3312 u124 124) u127 127),Z909⟩⟩,⟨⟨(R Z189 u67 67),Z1193,(R u63 Z2385 63),(R (R Z3999 u26 26) u90 90)⟩,⟨(R Z540 u67 67),Z1515,(R u60 Z2664 60),(R Z540 u67 67)⟩,⟨Z771,Z1752,Z2813,Z771⟩,⟨Z954,(R u57 Z2067 57),Z3424,Z954⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1215,(R Z2482 u108 108),Z4048⟩,⟨(R Z598 u108 108),Z1556,(R Z2699 u124 124),(R Z598 u108 108)⟩,⟨Z797,Z1818,(R (R Z2885 u64 64) u184 184),Z797⟩,⟨Z1017,(R u60 (R u44 Z2226 44) 60),Z3601,Z1017⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1091,Z2335,Z3752⟩,⟨(R (R Z436 u89 89) u105 105),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R Z2591 u113 113) u122 122),(R (R Z436 u89 89) u105 105)⟩,⟨Z700,Z1591,Z2768,Z700⟩,⟨Z877,(R u37 Z1910 37),(R (R (R Z3184 u58 58) u64 64) u190 190),Z877⟩⟩,⟨⟨Z160,(R u71 Z1161 71),Z2368,(R (R Z3962 u26 26) u90 90)⟩,⟨Z505,(R (R Z1469 u61 61) u157 157),(R u60 Z2649 60),Z505⟩,⟨(R u71 Z740 71),Z1656,Z2792,(R u71 Z740 71)⟩,⟨Z917,Z2030,Z3318,Z917⟩⟩,⟨⟨Z284,Z1197,(R u63 Z2401 63),(R (R Z4017 u26 26) u90 90)⟩,⟨Z551,Z1528,Z2674,Z551⟩,⟨Z775,Z1757,(R Z2829 u39 39),Z775⟩,⟨(R Z964 u67 67),(R (R Z2165 u105 105) u108 108),Z3469,(R Z964 u67 67)⟩⟩,⟨⟨(R u7 Z341 7),Z1221,(R Z2486 u108 108),Z4106⟩,⟨Z628,(R u63 Z1560 63),(R u37 Z2712 37),Z628⟩,⟨Z801,Z1831,Z2908,Z801⟩,⟨Z1021,(R u60 (R u44 Z2235 44) 60),Z3632,Z1021⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1112,Z2345,Z3816⟩,⟨Z473,(R (R Z1390 u89 89) u123 123),(R (R Z2615 u59 59) u179 179),Z473⟩,⟨Z704,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2772,Z704⟩,⟨Z887,(R u101 Z1933 101),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),Z887⟩⟩,⟨⟨Z181,(R u71 Z1174 71),Z2372,Z3982⟩,⟨Z522,(R Z1494 u89 89),Z2654,Z522⟩,⟨(R u71 Z748 71),Z1724,Z2796,(R u71 Z748 71)⟩,⟨Z935,Z2049,Z3324,Z935⟩⟩,⟨⟨(R Z294 u69 69),Z1201,Z2415,(R (R Z4025 u26 26) u90 90)⟩,⟨Z575,Z1536,Z2680,Z575⟩,⟨Z785,(R Z1763 u97 97),(R (R Z2853 u103 103) u127 127),Z785⟩,⟨Z971,Z2170,Z3500,Z971⟩⟩,⟨⟨(R u71 Z365 71),Z1225,(R u57 Z2497 57),Z4132⟩,⟨(R Z647 u69 69),(R u63 Z1566 63),(R u125 (R u101 Z2734 101) 125),(R Z647 u69 69)⟩,⟨Z808,Z1867,(R u57 Z2926 57),Z808⟩,⟨(R Z1044 u5 5),(R u60 (R u44 Z2240 44) 60),Z3651,(R Z1044 u5 5)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1056,(R u37 Z2285 37),Z3668⟩,⟨Z386,(R u57 Z1250 57),(R (R Z2562 u58 58) u178 178),Z4145⟩,⟨Z662,Z1574,Z2757,Z662⟩,⟨(R Z833 u145 145),(R u101 Z1891 101),(R u125 (R u121 Z3138 121) 125),(R Z833 u145 145)⟩⟩,⟨⟨(R u65 Z70 65),Z1127,Z2356,Z3868⟩,⟨(R Z487 u90 90),Z1426,Z2627,(R Z487 u90 90)⟩,⟨(R u7 Z716 7),Z1637,Z2781,(R u7 Z716 7)⟩,⟨Z902,(R u101 Z1939 101),Z3306,Z902⟩⟩,⟨⟨Z186,Z1187,Z2379,Z3994⟩,⟨Z531,Z1509,Z2660,Z531⟩,⟨Z761,Z1749,(R u63 Z2808 63),Z761⟩,⟨Z948,Z2057,Z3385,Z948⟩⟩,⟨⟨(R u71 Z320 71),Z1210,Z2439,(R (R Z4030 u26 26) u90 90)⟩,⟨(R Z595 u108 108),(R Z1551 u90 90),Z2692,(R Z595 u108 108)⟩,⟨Z794,(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R Z2880 u64 64) u184 184),Z794⟩,⟨Z1002,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3545,Z1002⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1076,(R u125 (R u101 Z2322 101) 125),Z3691⟩,⟨(R u65 Z415 65),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R Z2588 u113 113) u122 122),Z4160⟩,⟨Z690,Z1584,Z2765,Z690⟩,⟨(R (R Z859 u89 89) u113 113),Z1905,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R (R Z859 u89 89) u113 113)⟩⟩,⟨⟨Z153,(R u7 Z1145 7),Z2362,Z3952⟩,⟨Z496,(R (R Z1444 u90 90) u124 124),(R (R Z2644 u113 113) u123 123),Z496⟩,⟨(R u7 Z725 7),Z1653,Z2788,(R u7 Z725 7)⟩,⟨(R Z911 u90 90),Z2023,(R (R Z3313 u124 124) u127 127),(R Z911 u90 90)⟩⟩,⟨⟨(R Z190 u67 67),Z1194,(R u63 Z2388 63),Z4009⟩,⟨(R Z541 u67 67),Z1516,(R u60 Z2665 60),(R Z541 u67 67)⟩,⟨Z772,Z1753,(R u63 Z2815 63),Z772⟩,⟨Z956,(R u57 Z2074 57),Z3427,Z956⟩⟩,⟨⟨Z334,Z1217,(R Z2483 u108 108),Z4057⟩,⟨Z609,(R u63 Z1557 63),Z2700,Z609⟩,⟨Z798,Z1819,Z2895,Z798⟩,⟨Z1018,(R u60 (R u44 Z2229 44) 60),Z3602,Z1018⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1094,Z2339,Z3756⟩,⟨Z453,Z1384,(R (R Z2592 u113 113) u122 122),Z453⟩,⟨Z701,(R Z1603 u127 127),Z2769,Z701⟩,⟨Z880,(R u37 Z1912 37),(R u125 Z3193 125),Z880⟩⟩,⟨⟨Z161,(R u71 Z1163 71),Z2369,Z3978⟩,⟨Z509,(R (R Z1470 u61 61) u157 157),Z2650,Z509⟩,⟨(R u71 Z742 71),Z1657,Z2793,(R u71 Z742 71)⟩,⟨Z919,Z2031,Z3319,Z919⟩⟩,⟨⟨Z287,Z1198,(R Z2404 u39 39),(R (R Z4018 u26 26) u90 90)⟩,⟨(R (R Z567 u28 28) u140 140),Z1529,Z2676,(R (R Z567 u28 28) u140 140)⟩,⟨Z777,Z1758,Z2833,Z777⟩,⟨(R Z966 u67 67),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3472,(R Z966 u67 67)⟩⟩,⟨⟨(R u7 Z342 7),Z1222,(R Z2487 u108 108),Z4107⟩,⟨Z631,(R u63 Z1562 63),(R u37 Z2716 37),Z631⟩,⟨Z802,Z1848,Z2909,Z802⟩,⟨Z1022,(R u44 Z2236 44),Z3633,Z1022⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1123,Z2346,Z3820⟩,⟨Z477,(R (R Z1391 u89 89) u123 123),(R (R Z2616 u59 59) u179 179),Z477⟩,⟨Z705,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2773,Z705⟩,⟨(R Z889 u26 26),(R u101 Z1934 101),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R Z889 u26 26)⟩⟩,⟨⟨Z182,(R u71 Z1175 71),Z2373,Z3983⟩,⟨Z523,Z1500,(R u60 Z2656 60),Z523⟩,⟨(R u71 Z749 71),Z1726,Z2798,(R u71 Z749 71)⟩,⟨(R Z940 u3 3),Z2051,Z3328,(R Z940 u3 3)⟩⟩,⟨⟨(R Z295 u69 69),Z1202,(R (R Z2432 u103 103) u127 127),(R (R Z4026 u26 26) u90 90)⟩,⟨Z577,Z1540,Z2683,Z577⟩,⟨Z787,Z1765,(R (R Z2856 u103 103) u127 127),Z787⟩,⟨(R (R Z992 u28 28) u148 148),Z2188,Z3501,(R (R Z992 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z366 71),Z1226,(R u57 Z2499 57),Z4138⟩,⟨(R Z649 u69 69),(R u63 Z1568 63),(R u101 Z2736 101),(R Z649 u69 69)⟩,⟨Z809,(R Z1868 u108 108),(R u57 Z2927 57),Z809⟩,⟨(R Z1046 u5 5),(R u44 Z2241 44),Z3661,(R Z1046 u5 5)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1058,(R u101 Z2304 101),Z3670⟩,⟨Z387,(R u57 Z1251 57),(R (R Z2563 u58 58) u178 178),Z4153⟩,⟨Z671,Z1580,Z2758,Z671⟩,⟨(R u65 Z840 65),(R u101 Z1892 101),(R u125 (R u121 Z3149 121) 125),(R u65 Z840 65)⟩⟩,⟨⟨(R u65 Z71 65),Z1128,Z2358,(R (R Z3942 u26 26) u90 90)⟩,⟨(R Z490 u90 90),Z1428,Z2639,(R Z490 u90 90)⟩,⟨(R u7 Z720 7),Z1641,Z2783,(R u7 Z720 7)⟩,⟨Z903,(R u101 Z1940 101),Z3310,Z903⟩⟩,⟨⟨Z187,Z1189,Z2380,Z3995⟩,⟨Z535,Z1510,(R u60 Z2661 60),Z535⟩,⟨Z768,Z1750,Z2810,Z768⟩,⟨Z950,(R Z2060 u103 103),Z3386,Z950⟩⟩,⟨⟨(R u71 Z321 71),Z1212,Z2444,(R (R Z4032 u26 26) u90 90)⟩,⟨(R Z596 u108 108),Z1553,(R Z2694 u124 124),(R Z596 u108 108)⟩,⟨Z795,(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R Z2881 u64 64) u184 184),Z795⟩,⟨Z1011,(R (R Z2222 u105 105) u123 123),Z3548,Z1011⟩⟩⟩,⟨⟨⟨Z35,Z1080,Z2329,Z3696⟩,⟨(R u65 Z418 65),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R Z2589 u113 113) u122 122),(R u65 Z418 65)⟩,⟨Z697,Z1585,Z2766,Z697⟩,⟨Z864,(R u37 Z1906 37),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z864⟩⟩,⟨⟨Z155,(R u7 Z1148 7),Z2366,Z3960⟩,⟨Z499,(R (R Z1446 u90 90) u124 124),(R (R Z2646 u113 113) u123 123),Z499⟩,⟨(R u71 Z736 71),Z1654,Z2790,(R u71 Z736 71)⟩,⟨(R Z914 u90 90),Z2025,(R (R Z3315 u124 124) u127 127),(R Z914 u90 90)⟩⟩,⟨⟨Z247,Z1195,(R u63 Z2392 63),Z4012⟩,⟨(R Z545 u67 67),Z1520,Z2666,(R Z545 u67 67)⟩,⟨Z773,Z1754,(R u63 Z2817 63),Z773⟩,⟨Z958,Z2117,Z3443,Z958⟩⟩,⟨⟨(R u7 Z339 7),Z1219,(R Z2484 u108 108),Z4077⟩,⟨(R Z621 u5 5),Z1558,(R u37 Z2703 37),(R Z621 u5 5)⟩,⟨Z799,Z1822,Z2906,Z799⟩,⟨Z1019,(R u60 (R u44 Z2231 44) 60),Z3610,Z1019⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z1099 u150 150),Z2341,Z3757⟩,⟨Z467,(R Z1388 u89 89),(R Z2593 u122 122),Z467⟩,⟨Z702,Z1606,Z2770,Z702⟩,⟨Z883,(R u37 Z1913 37),(R Z3210 u122 122),Z883⟩⟩,⟨⟨(R Z163 u3 3),(R u71 Z1169 71),Z2370,Z3980⟩,⟨(R Z515 u3 3),(R (R Z1473 u61 61) u157 157),Z2651,(R Z515 u3 3)⟩,⟨(R u71 Z745 71),Z1658,Z2794,(R u71 Z745 71)⟩,⟨Z922,(R Z2033 u39 39),Z3321,Z922⟩⟩,⟨⟨Z290,Z1199,Z2409,(R (R Z4019 u26 26) u90 90)⟩,⟨Z573,Z1530,Z2677,Z573⟩,⟨Z778,(R Z1760 u97 97),Z2839,Z778⟩,⟨(R Z968 u67 67),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3488,(R Z968 u67 67)⟩⟩,⟨⟨(R u7 Z343 7),Z1223,(R u57 Z2490 57),Z4110⟩,⟨Z635,(R u63 Z1563 63),(R (R Z2722 u61 61) u181 181),Z635⟩,⟨Z803,(R Z1865 u108 108),Z2910,Z803⟩,⟨Z1023,(R u60 (R u44 Z2237 44) 60),Z3635,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1124,Z2348,Z3823⟩,⟨Z479,(R Z1392 u123 123),(R (R Z2618 u59 59) u179 179),Z479⟩,⟨(R u7 Z707 7),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2776,(R u7 Z707 7)⟩,⟨Z891,(R u101 Z1936 101),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z891⟩⟩,⟨⟨Z183,Z1177,Z2374,Z3984⟩,⟨Z525,Z1502,Z2657,Z525⟩,⟨(R u71 Z751 71),Z1728,Z2799,(R u71 Z751 71)⟩,⟨(R Z943 u3 3),Z2054,Z3359,(R Z943 u3 3)⟩⟩,⟨⟨(R Z298 u69 69),Z1203,(R (R Z2434 u103 103) u127 127),(R (R Z4027 u26 26) u90 90)⟩,⟨Z578,Z1541,Z2685,Z578⟩,⟨Z788,Z1773,(R (R Z2858 u103 103) u127 127),Z788⟩,⟨(R (R Z994 u28 28) u148 148),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3506,(R (R Z994 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z368 71),Z1227,(R u57 Z2503 57),Z4140⟩,⟨(R Z651 u69 69),(R u63 Z1569 63),Z2753,(R Z651 u69 69)⟩,⟨(R u1 Z814 1),(R Z1869 u108 108),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u1 Z814 1)⟩,⟨Z1050,(R u60 (R u44 Z2242 44) 60),Z3663,Z1050⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1067,(R u125 (R u101 Z2316 101) 125),Z3689⟩,⟨(R u1 Z398 1),(R u57 Z1254 57),(R (R Z2565 u58 58) u178 178),Z4154⟩,⟨Z679,Z1581,Z2762,Z679⟩,⟨(R u65 Z843 65),(R u101 Z1901 101),(R u125 (R u121 Z3150 121) 125),(R u65 Z843 65)⟩⟩,⟨⟨Z87,(R u7 Z1132 7),Z2359,Z3948⟩,⟨(R Z491 u90 90),Z1437,(R (R Z2641 u113 113) u123 123),(R Z491 u90 90)⟩,⟨(R u7 Z722 7),Z1643,Z2784,(R u7 Z722 7)⟩,⟨Z906,Z1957,(R (R Z3311 u124 124) u127 127),Z906⟩⟩,⟨⟨(R Z188 u67 67),Z1191,Z2382,Z3997⟩,⟨Z538,Z1514,(R u60 Z2662 60),Z538⟩,⟨Z770,Z1751,(R u63 Z2811 63),Z770⟩,⟨Z952,(R Z2061 u103 103),Z3390,Z952⟩⟩,⟨⟨(R u71 Z330 71),Z1213,(R (R Z2459 u64 64) u176 176),Z4042⟩,⟨(R Z597 u108 108),Z1554,(R Z2698 u124 124),(R Z597 u108 108)⟩,⟨Z796,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R Z2884 u64 64) u184 184),Z796⟩,⟨Z1014,(R u44 Z2224 44),Z3551,Z1014⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1081,Z2332,Z3746⟩,⟨(R u65 Z424 65),(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2590 u113 113),(R u65 Z424 65)⟩,⟨Z699,Z1590,Z2767,Z699⟩,⟨Z868,(R u37 Z1908 37),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z868⟩⟩,⟨⟨Z158,(R u7 Z1149 7),Z2367,Z3961⟩,⟨Z503,Z1447,Z2648,Z503⟩,⟨(R u71 Z739 71),Z1655,Z2791,(R u71 Z739 71)⟩,⟨(R Z915 u90 90),Z2028,Z3317,(R Z915 u90 90)⟩⟩,⟨⟨Z261,Z1196,(R u63 Z2394 63),Z4013⟩,⟨Z546,(R Z1521 u26 26),(R u60 Z2667 60),Z546⟩,⟨Z774,Z1755,(R u63 Z2824 63),Z774⟩,⟨Z961,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3449,Z961⟩⟩,⟨⟨(R u7 Z340 7),Z1220,Z2485,Z4105⟩,⟨Z626,Z1559,(R u37 Z2710 37),Z626⟩,⟨Z800,Z1825,Z2907,Z800⟩,⟨Z1020,(R u60 (R u44 Z2233 44) 60),Z3613,Z1020⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1102 u150 150),Z2343,Z3811⟩,⟨Z470,(R (R Z1389 u89 89) u123 123),Z2594,Z470⟩,⟨Z703,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2771,Z703⟩,⟨(R Z885 u26 26),(R u101 Z1932 101),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R Z885 u26 26)⟩⟩,⟨⟨Z178,(R u71 Z1172 71),Z2371,(R (R Z3981 u26 26) u90 90)⟩,⟨Z520,(R u125 Z1489 125),(R u60 Z2652 60),Z520⟩,⟨(R u71 Z746 71),Z1712,Z2795,(R u71 Z746 71)⟩,⟨Z926,Z2048,Z3322,Z926⟩⟩,⟨⟨Z293,Z1200,Z2412,(R (R Z4022 u26 26) u90 90)⟩,⟨Z574,Z1534,Z2679,Z574⟩,⟨Z780,(R Z1761 u97 97),Z2845,Z780⟩,⟨Z970,(R (R Z2168 u105 105) u122 122),Z3491,Z970⟩⟩,⟨⟨(R u7 Z344 7),Z1224,(R u57 Z2493 57),Z4112⟩,⟨Z637,Z1565,(R u101 Z2729 101),Z637⟩,⟨Z804,(R Z1866 u108 108),Z2911,Z804⟩,⟨Z1032,(R u60 (R u44 Z2239 44) 60),Z3645,Z1032⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1125,Z2349,Z3854⟩,⟨Z481,(R (R Z1393 u89 89) u123 123),(R (R Z2619 u59 59) u179 179),Z481⟩,⟨(R u7 Z713 7),Z1634,Z2778,(R u7 Z713 7)⟩,⟨Z894,(R u101 Z1937 101),Z3304,Z894⟩⟩,⟨⟨Z184,Z1182,Z2375,Z3987⟩,⟨Z526,Z1503,(R u60 Z2658 60),Z526⟩,⟨Z754,Z1732,Z2800,Z754⟩,⟨Z945,Z2055,Z3382,Z945⟩⟩,⟨⟨(R u7 Z305 7),Z1205,Z2435,(R (R Z4028 u26 26) u90 90)⟩,⟨Z593,Z1542,Z2686,Z593⟩,⟨Z790,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2859,Z790⟩,⟨(R (R Z995 u28 28) u148 148),(R (R Z2218 u105 105) u108 108),Z3522,(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z369 71),Z1228,Z2541,Z4141⟩,⟨Z652,(R u63 Z1571 63),Z2754,Z652⟩,⟨(R u1 Z817 1),(R Z1870 u108 108),(R u125 (R u121 Z3136 121) 125),(R u1 Z817 1)⟩,⟨Z1051,(R u60 (R u44 Z2243 44) 60),Z3665,Z1051⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477558 ok2477558)
