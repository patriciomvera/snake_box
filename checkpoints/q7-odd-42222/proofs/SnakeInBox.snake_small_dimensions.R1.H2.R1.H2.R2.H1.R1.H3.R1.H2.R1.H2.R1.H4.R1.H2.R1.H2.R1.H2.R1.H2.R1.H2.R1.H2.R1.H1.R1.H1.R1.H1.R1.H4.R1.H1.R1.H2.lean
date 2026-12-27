import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1597447) (lf 155653) (lf 155653)) (lf 53330676293657) (lf 8388976669) (lf 7181475939)) (node (node (lf 6198790635083801870468) (lf 12080971816) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 30239724216359) (lf 97926681079912863791333380) (lf 59930162339885)) (node (node (lf 1220629) (lf 17047142454) (lf 1220629) (lf 1220629)) (lf 130304007577771) (lf 1695823) (lf 2072701)) (node (node (lf 7969822190145161560200) (lf 16912449615) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3959840803) (lf 123709622395033) (lf 3211569))) (node (node (node (lf 1409359877) (lf 917511) (lf 1409359877) (lf 1409359877)) (lf 123708011454621) (lf 106115691405487) (lf 1062977070777794724)) (node (node (lf 139271) (lf 12081004588) (lf 139271) (lf 139271)) (lf 127005875298467) (lf 44535120453701) (lf 140203773452463)) (node (node (lf 117108525703317) (lf 12885450816) (lf 117108525703317) (lf 117108525703317)) (lf 7449468971) (lf 101553901283135817486237712) (lf 3219847)) (node (node (lf 981871590655615122) (lf 125359358771296) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015642742935) (lf 68725718605909) (lf 3211591))) (node (node (node (lf 13221798021) (lf 13087473688) (lf 13221798021) (lf 13221798021)) (lf 3615787041520735256611) (lf 9371810785588751483038) (lf 128108608659625)) (node (node (lf 927837191354318982) (lf 17047060524) (lf 927837191354318982) (lf 927837191354318982)) (lf 101716168335497) (lf 128107132035209) (lf 1007699)) (node (node (lf 47832447049751) (lf 1695939) (lf 47832447049751) (lf 47832447049751)) (lf 26941189365801) (lf 51132995510293) (lf 3260687)) (node (node (lf 990879889489084556) (lf 138555109113976) (lf 990879889489084556) (lf 990879889489084556)) (lf 136902151184565) (lf 121510733455517) (lf 3162463))) (node (node (node (lf 22541666230281) (lf 105563585773596) (lf 22541666230281) (lf 22541666230281)) (lf 99517145063587) (lf 1597507) (lf 4501501009324950700074)) (node (node (lf 11879587985) (lf 16912908412) (lf 11879587985) (lf 11879587985)) (lf 10994520702001000833058) (lf 1679437) (lf 1135043460841767092)) (node (node (lf 13745439023113) (lf 2080963) (lf 13745439023113) (lf 13745439023113)) (lf 91882494582086001678942224) (lf 118761685827734) (lf 3178785)) (node (lf 10671579287) (lf 3959840811) (lf 1843297) (lf 10200743943)))) (node (node (node (node (lf 9518817198302440767492) (lf 13422878792) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 87046201075363972919820304) (lf 1423205656265326620) (lf 7181459491)) (node (node (lf 1155085) (lf 11274838056) (lf 1155085) (lf 1155085)) (lf 56628540137507) (lf 7822338331541218279556) (lf 139104127393965)) (node (node (lf 15944596496389) (lf 109963645616186) (lf 15944596496389) (lf 15944596496389)) (lf 130304007577765) (lf 909391) (lf 8389501021)) (node (node (lf 50031738707987) (lf 117661971955796) (lf 50031738707987) (lf 50031738707987)) (lf 12416622741) (lf 9150593986187843240088) (lf 3277117))) (node (node (node (lf 2483200005) (lf 16912449543) (lf 2483200005) (lf 2483200005)) (lf 123708011454609) (lf 106115691372703) (lf 531485236082262086)) (node (node (lf 253959) (lf 11543273516) (lf 253959) (lf 253959)) (lf 8486322024707362447494) (lf 43985364631620) (lf 62129856716849)) (node (node (lf 117108525670533) (lf 13893107776) (lf 117108525670533) (lf 117108525670533)) (lf 11879702699) (lf 123709085524113) (lf 3285391)) (node (node (lf 6241394717) (lf 138553498501216) (lf 6241394717) (lf 6241394717)) (lf 101167352037526) (lf 68725987057749) (lf 3162443))) (node (node (node (lf 188423) (lf 116558433779736) (lf 188423) (lf 188423)) (lf 93469629776035) (lf 4362592289) (lf 128108474212521)) (node (node (lf 5435957257) (lf 1474627) (lf 5435957257) (lf 5435957257)) (lf 128105521225897) (lf 8560262138234951729288) (lf 679987)) (node (node (lf 100615582834835) (lf 15033172035) (lf 100615582834835) (lf 100615582834835)) (lf 62125695688745) (lf 414377900465750036) (lf 3195157)) (node (lf 2214846491) (lf 136902151184553) (lf 139103322218701) (lf 3318163))) (node (node (node (lf 79791760533807327459983364) (lf 10469629980) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 95119098552453) (lf 811075) (lf 62129722712109)) (node (node (lf 1204243) (lf 12214362166) (lf 1204243) (lf 1204243)) (lf 102816082665643) (lf 7315497029) (lf 7986798679)) (node (node (lf 13745371906056) (lf 13422690376) (lf 13745371906056) (lf 13745371906056)) (lf 106114751783081) (lf 119311441764505) (lf 3178789)) (node (lf 18144022470681) (lf 12752216218) (lf 53332555735073) (lf 11274616839)))) (node (node (node (node (lf 1597573) (lf 14228185172) (lf 1597573) (lf 1597573)) (lf 106113677910169) (lf 35738356244511) (lf 59930162274341)) (node (node (lf 112710479126669) (lf 116559507521576) (lf 112710479126669) (lf 112710479126669)) (lf 96218610196643) (lf 98530627489893313900199942) (lf 1957999)) (node (node (lf 10182728842672787832836) (lf 117660227125306) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1062946280693907596) (lf 1712209) (lf 2089198)) (node (node (lf 102815008792731) (lf 136353669906516) (lf 102815008792731) (lf 102815008792731)) (lf 30239992635415) (lf 6376104027) (lf 3211583))) (node (node (node (lf 10000343173) (lf 85772107743256) (lf 10000343173) (lf 10000343173)) (lf 2617548835) (lf 105015911309487) (lf 131407277777095)) (node (node (lf 9961593105864873607174) (lf 13892943916) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 22542605918217) (lf 119310502125765) (lf 508967238280806448)) (node (node (lf 1237015) (lf 125357211287616) (lf 1237015) (lf 1237015)) (lf 11745452199) (lf 5704933395) (lf 3178761)) (node (node (lf 88521223397517) (lf 138553766936676) (lf 88521223397517) (lf 88521223397517)) (lf 101717107974313) (lf 68725987057693) (lf 3293515))) (node (node (node (lf 1237127) (lf 136349643374616) (lf 1237127) (lf 1237127)) (lf 55528357404707) (lf 106115691389105) (lf 1117020816129196200)) (node (node (lf 2951695242168969035784) (lf 1695924) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 8560081976655523119240) (lf 876623) (lf 2040021)) (node (node (lf 118209782161559) (lf 15436636262) (lf 118209782161559) (lf 118209782161559)) (lf 62125695672361) (lf 52232641470535) (lf 3211543)) (node (lf 2080595991) (lf 9150449853405433594008) (lf 139103053652125) (lf 3211631))) (node (node (node (lf 110510650499205) (lf 123155772080156) (lf 110510650499205) (lf 110510650499205)) (lf 99517413499013) (lf 46734412161093) (lf 68727060930661)) (node (node (lf 5570207763) (lf 13893025846) (lf 5570207763) (lf 5570207763)) (lf 102266259726498) (lf 15906513101) (lf 16712016089)) (node (node (lf 119307280507017) (lf 14227767375) (lf 119307280507017) (lf 119307280507017)) (lf 106114751733905) (lf 136903762043081) (lf 3211559)) (node (lf 53330676293663) (lf 4362559517) (lf 53332622835744) (lf 1474567)))) (node (node (node (node (lf 1597587) (lf 15033491552) (lf 1597587) (lf 1597587)) (lf 106113677893785) (lf 34638576148511) (lf 486444291670442020)) (node (node (lf 112711552835717) (lf 11275206696) (lf 112711552835717) (lf 112711552835717)) (lf 127005338443943) (lf 7896134315035445444742) (lf 61030076833839)) (node (node (lf 99516071190675) (lf 12483166266) (lf 99516071190675) (lf 99516071190675)) (lf 3288719399) (lf 62128917192777) (lf 17114710206)) (node (node (lf 120409073885339) (lf 14362214486) (lf 120409073885339) (lf 120409073885339)) (lf 531458844581576726) (lf 1810525) (lf 3178821))) (node (node (node (lf 11074117765) (lf 100065759117336) (lf 11074117765) (lf 11074117765)) (lf 2886000675) (lf 140200551866527) (lf 127558852591782)) (node (node (lf 1302663) (lf 125355869110316) (lf 1302663) (lf 1302663)) (lf 216195324652584968) (lf 128106595147913) (lf 974947)) (node (node (lf 30238650343447) (lf 17047224384) (lf 30238650343447) (lf 30238650343447)) (lf 16040452263) (lf 1744981) (lf 3326217)) (node (node (lf 121506572230797) (lf 17047535718) (lf 121506572230797) (lf 121506572230797)) (lf 101717107875993) (lf 105181121531399715726917660) (lf 3244369))) (node (node (node (lf 22541129293829) (lf 94568469331996) (lf 22541129293829) (lf 22541129293829)) (lf 55528357404677) (lf 106115624272032) (lf 7449960547)) (node (node (lf 14026940557) (lf 15302295652) (lf 14026940557) (lf 14026940557)) (lf 1400875) (lf 1679555) (lf 2072757)) (node (node (lf 7895918115861830975622) (lf 16644595832) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 62126769446953) (lf 531472590289027094) (lf 3195163)) (node (lf 6375858207) (lf 4228341811) (lf 53332690001951) (lf 3342703))) (node (node (node (lf 92919001391241) (lf 136349911810076) (lf 92919001391241) (lf 92919001391241)) (lf 1368103) (lf 55530236715013) (lf 68727060930605)) (node (node (lf 10134659219) (lf 125356540198966) (lf 10134659219) (lf 10134659219)) (lf 7315267629) (lf 13758931085) (lf 8389615707)) (node (node (lf 7969714099905612644488) (lf 15302516836) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 864788446778294416) (lf 123709622493337) (lf 3244331)) (node (lf 53328528777233) (lf 8389091357) (lf 123709823778976) (lf 12482723847))))) (node (node (node (node (node (lf 286725) (lf 1105987) (lf 286725) (lf 286725)) (lf 53330676293649) (lf 1423172670513840156) (lf 6778806307)) (node (node (lf 7379382255801213173892) (lf 100066832859176) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 56628003282983) (lf 112713432342661) (lf 68726792233005)) (node (node (lf 15944596496403) (lf 105565599039546) (lf 15944596496403) (lf 15944596496403)) (lf 130303739125925) (lf 663631) (lf 68727732019293)) (node (node (lf 1269787) (lf 16913129596) (lf 1269787) (lf 1269787)) (lf 3959840787) (lf 136904298930329) (lf 3309873))) (node (node (node (lf 2483101701) (lf 1106032) (lf 2483101701) (lf 2483101701)) (lf 106113677861009) (lf 106115691405471) (lf 1892455)) (node (node (lf 253969) (lf 100067101294636) (lf 253969) (lf 253969)) (lf 127005875364007) (lf 40136939708425) (lf 139654017630414)) (node (node (lf 99516071190661) (lf 13087801408) (lf 99516071190661) (lf 99516071190661)) (lf 4228243495) (lf 123709085556937) (lf 3227907)) (node (node (lf 981886983952621714) (lf 126458870415456) (lf 981886983952621714) (lf 981886983952621714)) (lf 855785096552431766) (lf 51133398294557) (lf 3227975))) (node (node (node (lf 7231862348606289805445) (lf 109961363914776) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11208532131) (lf 9371810785588483047582) (lf 136904835915977)) (node (node (lf 1187857) (lf 12215287862) (lf 1187857) (lf 1187857)) (lf 128104447402121) (lf 128107668906121) (lf 1007667)) (node (node (lf 84022336846697872777953286) (lf 14227767363) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 35737416622125) (lf 50583239802948) (lf 3293455)) (node (node (lf 990878240020267148) (lf 17047683192) (lf 990878240020267148) (lf 990878240020267148)) (lf 101716973658265) (lf 139103053766813) (lf 3211615))) (node (node (node (lf 40133852274697) (lf 10469531676) (lf 40133852274697) (lf 40133852274697)) (lf 99517413499043) (lf 565315) (lf 1941613)) (node (node (lf 14027071633) (lf 2080948) (lf 14027071633) (lf 14027071633)) (lf 10994736874783114616866) (lf 5436448837) (lf 8121147495)) (node (node (lf 18143619768329) (lf 116561655005256) (lf 18143619768329) (lf 18143619768329)) (lf 91882494649641645491191824) (lf 14430027926) (lf 3211553)) (node (lf 12819095707) (lf 4501284809600976371738) (lf 53332690051153) (lf 10201653272)))) (node (node (node (node (lf 1106053) (lf 1105999) (lf 1106053) (lf 1106053)) (lf 88521357631641) (lf 1564735) (lf 1876069)) (node (node (lf 86321394720901) (lf 13087604776) (lf 86321394720901) (lf 86321394720901)) (lf 56628540203047) (lf 8412670172895966150788) (lf 138554371768524)) (node (node (lf 46731190542357) (lf 12482895930) (lf 46731190542357) (lf 46731190542357)) (lf 130304007577741) (lf 1712335) (lf 68727664902236)) (node (node (lf 10404224882845128286226) (lf 123159530176596) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12148056213) (lf 9150562459341049888920) (lf 3309885))) (node (node (node (lf 4630683653) (lf 16912539772) (lf 4630683653) (lf 4630683653)) (lf 8265006124671624773776) (lf 140200686117047) (lf 531485236082262054)) (node (node (lf 385055) (lf 13087637548) (lf 385055) (lf 385055)) (lf 8486322024707295297670) (lf 40136872591368) (lf 62129722499121)) (node (node (lf 117110136348821) (lf 116561118134336) (lf 117110136348821) (lf 117110136348821)) (lf 11879702695) (lf 941365585509941392) (lf 3293443)) (node (node (lf 6241361941) (lf 17047486560) (lf 6241361941) (lf 6241361941)) (lf 855785096552431766) (lf 53332555767837) (lf 3195211))) (node (node (node (lf 319495) (lf 123155503644696) (lf 319495) (lf 319495)) (lf 1351717) (lf 35738356162593) (lf 136904835670185)) (node (node (lf 3288604689) (lf 1597620) (lf 3288604689) (lf 3288604689)) (lf 128105521160329) (lf 8560262142083443769480) (lf 549504032302579762)) (node (node (lf 118207768879251) (lf 15033983072) (lf 118207768879251) (lf 118207768879251)) (lf 62126769446959) (lf 50583239688212) (lf 3227925)) (node (lf 2214846487) (lf 136902151184537) (lf 123709890863261) (lf 3178861))) (node (node (node (lf 79791760605864921497911300) (lf 13892812828) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 125905692598437) (lf 1614019) (lf 68726792478821)) (node (node (lf 1543675923) (lf 13087719478) (lf 1543675923) (lf 1543675923)) (lf 102815948431523) (lf 7315628109) (lf 7986798647)) (node (node (lf 17593863946248) (lf 136352864600136) (lf 17593863946248) (lf 17593863946248)) (lf 106114751766697) (lf 123709622509769) (lf 3227941)) (node (lf 53328528793629) (lf 104466155389082) (lf 53332622934096) (lf 11275395112)))) (node (node (node (node (lf 1204359) (lf 14362001415) (lf 1204359) (lf 1204359)) (lf 123705863954585) (lf 35738356211759) (lf 59380406698052)) (node (node (lf 112711552868493) (lf 117659019165736) (lf 112711552868493) (lf 112711552868493)) (lf 100616656707747) (lf 98531217785703672605851654) (lf 62129856929895)) (node (node (lf 10182981046450943836164) (lf 123157785346106) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1062944631225090188) (lf 53331750395977) (lf 17114710206)) (node (node (lf 120407194837147) (lf 138552693194836) (lf 120407194837147) (lf 120407194837147)) (lf 34638307581975) (lf 4501428942933745877018) (lf 3277119))) (node (node (node (lf 11074084997) (lf 92369177608216) (lf 11074084997) (lf 11074084997)) (lf 2885984291) (lf 105015911309471) (lf 131407143297191)) (node (node (lf 1187975) (lf 116559775957036) (lf 1187975) (lf 1187975)) (lf 26940786663433) (lf 114912455614601) (lf 62129789599792)) (node (node (lf 17044108140563) (lf 12885819456) (lf 17044108140563) (lf 17044108140563)) (lf 12819226795) (lf 6107619411) (lf 3211529)) (node (node (lf 121506840682651) (lf 17047519332) (lf 121506840682651) (lf 121506840682651)) (lf 101717107974297) (lf 68725718556749) (lf 3342667))) (node (node (node (lf 1368199) (lf 138548666662936) (lf 1368199) (lf 1368199)) (lf 24741763391493) (lf 106115691389089) (lf 1117020815994978472)) (node (node (lf 9731940489) (lf 14228553812) (lf 9731940489) (lf 9731940489)) (lf 8560118005452542083208) (lf 876611) (lf 2039989)) (node (node (lf 118209782145171) (lf 917571) (lf 118209782145171) (lf 118209782145171)) (lf 62126769446957) (lf 52232641372183) (lf 3227927)) (node (lf 6375596059) (lf 9150418326558640242840) (lf 9298167940976811344076) (lf 3244399))) (node (node (node (lf 92919001325701) (lf 125354795368476) (lf 92919001325701) (lf 92919001325701)) (lf 125906229502117) (lf 55530505183301) (lf 62129722662989)) (node (node (lf 1812127763) (lf 116560447045686) (lf 1812127763) (lf 1812127763)) (lf 1417261) (lf 14027432077) (lf 16712016057)) (node (node (lf 101715094446217) (lf 14228774996) (lf 101715094446217) (lf 101715094446217)) (lf 864788446912544936) (lf 119311441666201) (lf 3227943)) (node (lf 18143888220177) (lf 8389140539) (lf 53332488618016) (lf 1474695)))) (node (node (node (node (lf 1597603) (lf 15301640199) (lf 1597603) (lf 1597603)) (lf 123705863938201) (lf 11732417495893935505438) (lf 59380406452260)) (node (node (lf 112711552966797) (lf 136350717116456) (lf 112711552966797) (lf 112711552966797)) (lf 127005875314855) (lf 8486430125394151096454) (lf 13503521126143666798638)) (node (node (lf 99516339626131) (lf 136351925076026) (lf 99516339626131) (lf 99516339626131)) (lf 4228259887) (lf 53331750363153) (lf 3162371)) (node (node (lf 102815008776339) (lf 136353804124246) (lf 102815008776339) (lf 102815008776339)) (lf 531454995955236886) (lf 53332555817045) (lf 3195205))) (node (node (node (lf 13221601413) (lf 102264782405656) (lf 13221601413) (lf 13221601413)) (lf 6644097059) (lf 140200551833775) (lf 1071984270166769830)) (node (node (lf 1433735) (lf 11543642156) (lf 1433735) (lf 1433735)) (lf 22542538801160) (lf 119311039013061) (lf 974931)) (node (node (lf 47832447000599) (lf 13422362691) (lf 47832447000599) (lf 47832447000599)) (lf 16040583343) (lf 51132995625029) (lf 3162383)) (node (node (lf 88521223348365) (lf 16643981424) (lf 88521223348365) (lf 88521223348365)) (lf 136901614297257) (lf 123709890978005) (lf 3342673))) (node (node (node (lf 22541666164741) (lf 12080873500) (lf 22541666164741) (lf 22541666164741)) (lf 10773096719422698307588) (lf 106115624206496) (lf 8255299691)) (node (node (lf 10805715081) (lf 15436513382) (lf 10805715081) (lf 10805715081)) (lf 58827831877675) (lf 1794253) (lf 1876181)) (node (node (lf 7896026205551422750854) (lf 16912449603) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 62125695639569) (lf 14497276102) (lf 3244315)) (node (lf 10805829787) (lf 4228341803) (lf 12913153249393756454942) (lf 3252619))) (node (node (node (lf 110511187435657) (lf 138548935098396) (lf 110511187435657) (lf 110511187435657)) (lf 25841275035683) (lf 55531042086981) (lf 62129722466349)) (node (node (lf 10403094675) (lf 12214730806) (lf 10403094675) (lf 10403094675)) (lf 7315234853) (lf 15906611405) (lf 8389615675)) (node (node (lf 7969822190145161576596) (lf 917583) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3959873587) (lf 136903762026697) (lf 3309867)) (node (lf 53330676293661) (lf 4362444829) (lf 123709555343520) (lf 12483354682))))) (node (node (node (node (node (lf 286727) (lf 1597575) (lf 286727) (lf 286727)) (lf 87045020344130017658339344) (lf 1423205656265441324) (lf 7181492323)) (node (node (lf 7379454313395251101828) (lf 102265856147496) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 56628540153895) (lf 125907571875973) (lf 110016824868412175078228012)) (node (node (lf 46730922074131) (lf 12482797626) (lf 46730922074131) (lf 46730922074131)) (lf 130303739125901) (lf 647239) (lf 8389615725)) (node (node (lf 50031738724379) (lf 2080847) (lf 50031738724379) (lf 50031738724379)) (lf 101716973625493) (lf 136903761928345) (lf 3178813))) (node (node (node (lf 4630585349) (lf 16643981319) (lf 4630585349) (lf 4630585349)) (lf 123705863905425) (lf 140200686117051) (lf 61029808365607)) (node (node (lf 385041) (lf 102266124582956) (lf 385041) (lf 385041)) (lf 6715398561535624495238) (lf 44535120453641) (lf 131407076245678)) (node (node (lf 117110136316053) (lf 109964048269376) (lf 117110136316053) (lf 117110136316053)) (lf 7449468967) (lf 114912724066449) (lf 3252619)) (node (node (lf 1286173) (lf 15033303136) (lf 1286173) (lf 1286173)) (lf 104465954168998) (lf 68725718605853) (lf 3260743))) (node (node (node (lf 1105927) (lf 10201194520) (lf 1105927) (lf 1105927)) (lf 11476967587) (lf 1581121) (lf 128108608430249)) (node (node (lf 2214731785) (lf 12483723322) (lf 2214731785) (lf 2214731785)) (lf 101716168319113) (lf 7969930299079227113608) (lf 811091)) (node (node (lf 84023517438318590189256710) (lf 14228676692) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 62125695688749) (lf 50583239802900) (lf 3326223)) (node (node (lf 990879889489035404) (lf 17047715964) (lf 990879889489035404) (lf 990879889489035404)) (lf 136901614280857) (lf 123709890928845) (lf 3244383))) (node (node (node (lf 40134926016521) (lf 13087506460) (lf 40134926016521) (lf 40134926016521)) (lf 125905692565667) (lf 581699) (lf 62129722712165)) (node (node (lf 14027202705) (lf 102266795671606) (lf 14027202705) (lf 14027202705)) (lf 10994736881380318609451) (lf 6241787981) (lf 8121147479)) (node (node (lf 18143619751945) (lf 123158724870216) (lf 18143619751945) (lf 18143619751945)) (lf 97318524526761) (lf 123709622509781) (lf 3244321)) (node (lf 12819095703) (lf 105015911211163) (lf 53332690051105) (lf 10469212167)))) (node (node (node (node (lf 1204357) (lf 1695879) (lf 1204357) (lf 1204357)) (lf 106113677910173) (lf 35738356244535) (lf 59930162520133)) (node (node (lf 95117487743109) (lf 109962437656616) (lf 95117487743109) (lf 95117487743109)) (lf 88859811084653856798556166) (lf 1630279) (lf 138554371768492)) (node (node (lf 46730922074117) (lf 13893058618) (lf 46730922074117) (lf 46730922074117)) (lf 792728653582860428) (lf 1695943) (lf 16980484317)) (node (node (lf 10404368998033204142098) (lf 125358553464916) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101167217803412) (lf 9150593986187708924056) (lf 3326269))) (node (node (node (lf 4630814725) (lf 2080775) (lf 4630814725) (lf 4630814725)) (lf 8265006124671624741008) (lf 140200686117039) (lf 531481387455791142)) (node (node (lf 647199) (lf 109962706092076) (lf 647199) (lf 647199)) (lf 1384489) (lf 43985364631560) (lf 62129789829200)) (node (node (lf 7822122132367603810436) (lf 117660629778496) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12819243183) (lf 5839167571) (lf 3326211)) (node (node (lf 3394345040695296950284) (lf 15301738596) (lf 3394345040695296950284) (lf 3394345040695296950284)) (lf 104465886920854) (lf 68725987057741) (lf 3244363))) (node (node (node (lf 581639) (lf 125354526933016) (lf 581639) (lf 581639)) (lf 24741763391523) (lf 4362477601) (lf 1117020816129425608)) (node (node (lf 5436088337) (lf 13423247432) (lf 5436088337) (lf 5436088337)) (lf 6789194545579406164104) (lf 8560262142083443753096) (lf 2072825)) (node (node (lf 100615985504407) (lf 15301640259) (lf 100615985504407) (lf 100615985504407)) (lf 35737416605737) (lf 990910679573102740) (lf 3277077)) (node (lf 4228128799) (lf 136901614182553) (lf 139103322218653) (lf 3260781))) (node (node (node (lf 84122371432581) (lf 116558702215196) (lf 84122371432581) (lf 84122371432581)) (lf 99517145063557) (lf 1630403) (lf 59930565189677)) (node (node (lf 1812111379) (lf 109963377180726) (lf 1812111379) (lf 1812111379)) (lf 102816082649251) (lf 14027432133) (lf 7986667575)) (node (node (lf 17593863929864) (lf 138551887888456) (lf 17593863929864) (lf 17593863929864)) (lf 97318390276241) (lf 136904298930391) (lf 3309861)) (node (lf 35736342749209) (lf 12550750362) (lf 436900847076114464) (lf 11543085063)))) (node (node (node (node (lf 1335431) (lf 14362402902) (lf 1335431) (lf 1335431)) (lf 123708011454623) (lf 35738356211743) (lf 59380406698020)) (node (node (lf 95118293049477) (lf 123156577386536) (lf 95118293049477) (lf 95118293049477)) (lf 127004935774371) (lf 98531217821735768159698950) (lf 62129856929839)) (node (node (lf 10182981046451145187332) (lf 125356808634426) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 1062946280693858444) (lf 62127843418185) (lf 2089150)) (node (node (lf 102814874558611) (lf 17047388244) (lf 102814874558611) (lf 102814874558611)) (lf 279253416822489110) (lf 14832853147) (lf 3309887))) (node (node (node (lf 13221568645) (lf 94568200896536) (lf 13221568645) (lf 13221568645)) (lf 3422855203) (lf 140200551866551) (lf 130857454854342)) (node (node (lf 1302673) (lf 117659287601196) (lf 1302673) (lf 1302673)) (lf 26940786647049) (lf 128107668906183) (lf 62129655382064)) (node (node (lf 30238247673875) (lf 136352327729216) (lf 30238247673875) (lf 30238247673875)) (lf 16040452267) (lf 5839151123) (lf 3227913)) (node (node (lf 86322065875085) (lf 15435956326) (lf 86322065875085) (lf 86322065875085)) (lf 106115288719529) (lf 51132995575837) (lf 3178833))) (node (node (node (lf 1630343) (lf 17046896664) (lf 1630343) (lf 1630343)) (lf 55528357437477) (lf 869299194036617376) (lf 7449976939)) (node (node (lf 10805715085) (lf 14362771542) (lf 10805715085) (lf 10805715085)) (lf 8560118009301034123400) (lf 876635) (lf 2072805)) (node (node (lf 118209782210711) (lf 1597552) (lf 118209782210711) (lf 118209782210711)) (lf 62125695672337) (lf 531476438915366982) (lf 3277079)) (node (lf 4228112407) (lf 9150449853405433495704) (lf 53332690034775) (lf 3285391))) (node (node (node (lf 110511187370117) (lf 126454307012636) (lf 110511187370117) (lf 110511187370117)) (lf 125905692565637) (lf 55531042054213) (lf 62129722662957)) (node (node (lf 5570224147) (lf 117659958689846) (lf 5570224147) (lf 5570224147)) (lf 7315234859) (lf 14832738501) (lf 136904768684216)) (node (node (lf 119309428007061) (lf 15033172047) (lf 119309428007061) (lf 119309428007061)) (lf 797232803100295312) (lf 123709622493385) (lf 3309863)) (node (lf 35736342732825) (lf 3959791645) (lf 123709823844560) (lf 12214255623)))) (node (node (node (node (lf 873787397950718084) (lf 15301927012) (lf 873787397950718084) (lf 873787397950718084)) (lf 106113677893777) (lf 11732417495893667069982) (lf 130307766132933)) (node (node (lf 918828891648401540) (lf 138549740404776) (lf 918828891648401540) (lf 918828891648401540)) (lf 100617059360931) (lf 8486466157489704943750) (lf 13503521126143398363182)) (node (node (lf 86321931657349) (lf 138550948364346) (lf 86321931657349) (lf 86321931657349)) (lf 7449485359) (lf 62128917192721) (lf 3187075)) (node (node (lf 120409073901723) (lf 138552827412566) (lf 120409073901723) (lf 120409073901723)) (lf 531458844581478422) (lf 68725987057755) (lf 3227973))) (node (node (node (lf 11074183301) (lf 105563317338136) (lf 11074183301) (lf 11074183301)) (lf 3422904355) (lf 140200551833759) (lf 130857387475110)) (node (node (lf 1433759) (lf 136350985551916) (lf 1433759) (lf 1433759)) (lf 26391030841352) (lf 114912455598217) (lf 974899)) (node (node (lf 30238650327059) (lf 1695811) (lf 30238650327059) (lf 30238650327059)) (lf 8781505959783715651750) (lf 51132995624981) (lf 3211535)) (node (node (lf 720662262378037388) (lf 16912449648) (lf 720662262378037388) (lf 720662262378037388)) (lf 106115288703145) (lf 139103322218715) (lf 3227987))) (node (node (node (lf 40133852209157) (lf 100066027552796) (lf 40133852209157) (lf 40133852209157)) (lf 10773348923200854310916) (lf 869299194036617376) (lf 7449960491)) (node (node (lf 11879456905) (lf 1474672) (lf 11879456905) (lf 11879456905)) (lf 32438747488291) (lf 1794243) (lf 1876149)) (node (node (lf 1253401) (lf 16913031292) (lf 1253401) (lf 1253401)) (lf 62126769446929) (lf 14497276054) (lf 3277083)) (node (lf 10805829783) (lf 4228341787) (lf 12913153249393488019486) (lf 3187075))) (node (node (node (lf 110512261177481) (lf 17046929436) (lf 110512261177481) (lf 110512261177481)) (lf 30239321546787) (lf 55531042021381) (lf 68726792429645)) (node (node (lf 10403111059) (lf 136351656640566) (lf 10403111059) (lf 10403111059)) (lf 97318390292645) (lf 14832738445) (lf 8255266875)) (node (node (lf 7969822186296669536392) (lf 1695856) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3691405347) (lf 119311307448473) (lf 3326251)) (node (lf 35736342700049) (lf 8389140525) (lf 1013430876934635680) (lf 12885426183))))) (node (node (node (node (node (lf 286739) (lf 13422362631) (lf 286739) (lf 286739)) (lf 87046200935750735069642768) (lf 1423205655862673436) (lf 6913024035)) (node (node (lf 7379454317793767399558) (lf 105564391079976) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 30239724199971) (lf 8412670172896167502018) (lf 130307497500845)) (node (node (lf 46731190509587) (lf 13087752250) (lf 46731190509587) (lf 46731190509587)) (lf 97318390243469) (lf 778319) (lf 8389615709)) (node (node (lf 50031738740763) (lf 2080975) (lf 50031738740763) (lf 50031738740763)) (lf 12416622757) (lf 9150593986187843240136) (lf 3244349))) (node (node (node (lf 4630618117) (lf 16644104312) (lf 4630618117) (lf 4630618117)) (lf 123708011454617) (lf 106115691372719) (lf 61029808136231)) (node (node (lf 647185) (lf 105564659515436) (lf 647185) (lf 647185)) (lf 8486285992611741450374) (lf 44535120437257) (lf 139654017433774)) (node (node (lf 99516339626117) (lf 12885549120) (lf 99516339626117) (lf 99516339626117)) (lf 7449600047) (lf 123709085556881) (lf 3260675)) (node (node (lf 2214830101) (lf 136354475212896) (lf 2214830101) (lf 2214830101)) (lf 104465954168982) (lf 53332555767885) (lf 3342663))) (node (node (node (lf 73735) (lf 13892780056) (lf 73735) (lf 73735)) (lf 11476983971) (lf 4362592305) (lf 136904835899593)) (node (node (lf 3288473609) (lf 12886376512) (lf 3288473609) (lf 3288473609)) (lf 101716705222793) (lf 8560226109437932765320) (lf 811059)) (node (node (lf 84023517546408279781031942) (lf 14362894422) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 35737416622121) (lf 46734747664404) (lf 3178773)) (node (lf 1302559) (lf 106115288604825) (lf 123709890928797) (lf 3277151))) (node (node (node (lf 40134926082057) (lf 109961632350236) (lf 40134926082057) (lf 40134926082057)) (lf 99517413531813) (lf 680003) (lf 68727060930667)) (node (node (lf 7674638256168252833928) (lf 105565330604086) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 96218878664867) (lf 6241755205) (lf 8121147447)) (node (node (lf 17593863946260) (lf 125357748158536) (lf 17593863946260) (lf 17593863946260)) (lf 106114751783085) (lf 119311441764553) (lf 3326241)) (node (lf 1318945) (lf 12752216234) (lf 53332689952801) (lf 10470088732)))) (node (node (node (node (lf 1335429) (lf 14227767303) (lf 1335429) (lf 1335429)) (lf 123705863954589) (lf 35738356244527) (lf 55531981545509)) (node (node (lf 95118293082253) (lf 13892911144) (lf 95118293082253) (lf 95118293082253)) (lf 88859811120685952352403462) (lf 56630687899719) (lf 130307430383788)) (node (node (lf 46731190509573) (lf 116560715481146) (lf 46731190509573) (lf 46731190509573)) (lf 1062946280693907620) (lf 1958095) (lf 16980476124)) (node (node (lf 87421711769747) (lf 14227996756) (lf 87421711769747) (lf 87421711769747)) (lf 1499191) (lf 1794139) (lf 3162431))) (node (node (node (lf 9463472261) (lf 2080903) (lf 9463472261) (lf 9463472261)) (lf 1335331) (lf 140200686117023) (lf 531485236082032678)) (node (node (lf 647215) (lf 11543371820) (lf 647215) (lf 647215)) (lf 26940786663461) (lf 43985364615176) (lf 62129789829168)) (node (node (lf 7822230218758660702340) (lf 123158187999296) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 16040468655) (lf 6107603027) (lf 3350935)) (node (node (lf 88521223397525) (lf 136354743648356) (lf 88521223397525) (lf 88521223397525)) (lf 106115288719541) (lf 53332555702301) (lf 3260747))) (node (node (node (lf 1122439) (lf 10201464856) (lf 1122439) (lf 1122439)) (lf 55528088969251) (lf 35738289045536) (lf 1117020816129425576)) (node (node (lf 5436219409) (lf 1474639) (lf 5436219409) (lf 5436219409)) (lf 8560118009301034123428) (lf 745549) (lf 2040037)) (node (node (lf 118208171548823) (lf 15302418532) (lf 118208171548823) (lf 118208171548823)) (lf 26941055115281) (lf 1761367) (lf 3326229)) (node (lf 6375612447) (lf 9150449853405433594024) (lf 121510330736797) (lf 3162479))) (node (node (node (lf 92918464454789) (lf 117658213859356) (lf 92918464454789) (lf 92918464454789)) (lf 125906229469349) (lf 1613893) (lf 68726792478765)) (node (node (lf 3422724115) (lf 12214460470) (lf 3422724115) (lf 3422724115)) (lf 95669055742114) (lf 14832771277) (lf 2039929)) (node (node (lf 119307280507029) (lf 17047289928) (lf 119307280507029) (lf 119307280507029)) (lf 106114751766673) (lf 123709622509721) (lf 3326245)) (node (lf 53328528793625) (lf 4362559533) (lf 53332622934048) (lf 11543830572)))) (node (node (node (node (lf 1335443) (lf 15033171975) (lf 1335443) (lf 1335443)) (lf 88521223381137) (lf 34638576148527) (lf 55531914428452)) (node (node (lf 112710479093893) (lf 125355600674856) (lf 112710479093893) (lf 112710479093893)) (lf 100617059377319) (lf 127008023060679) (lf 62129856897071)) (node (node (lf 86321931657363) (lf 126456320278586) (lf 86321931657363) (lf 86321931657363)) (lf 1433647) (lf 62128917192781) (lf 17114710206)) (node (node (lf 120407060603027) (lf 125358687682646) (lf 120407060603027) (lf 120407060603027)) (lf 531458844581576742) (lf 14765744282) (lf 3350935))) (node (node (node (lf 10000375941) (lf 12080840728) (lf 10000375941) (lf 10000375941)) (lf 6644080675) (lf 140200551866543) (lf 130857454854310)) (node (node (lf 1433745) (lf 123156845821996) (lf 1433745) (lf 1433745)) (lf 26391030841380) (lf 119310502125705) (lf 1007735)) (node (node (lf 47830433718291) (lf 138551351017536) (lf 47830433718291) (lf 47830433718291)) (lf 12819226791) (lf 102157552558725185994768402) (lf 3293449)) (node (node (lf 121506572230805) (lf 138553901154406) (lf 121506572230805) (lf 121506572230805)) (lf 106115288719513) (lf 68725718556701) (lf 3211601))) (node (node (node (lf 1122313) (lf 92369446043676) (lf 1122313) (lf 1122313)) (lf 55528088969221) (lf 106115624272048) (lf 7315742819)) (node (node (lf 11879456909) (lf 15033860192) (lf 11879456909) (lf 11879456909)) (lf 8560118009301034107016) (lf 12175328519692063703106) (lf 2072789)) (node (node (lf 6715326495144419672198) (lf 16643981379) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35737416572945) (lf 531476438915366934) (lf 3326231)) (node (lf 6375596055) (lf 1531963) (lf 53332690034719) (lf 3309935))) (node (node (node (lf 110512261111941) (lf 10469900316) (lf 110512261111941) (lf 110512261111941)) (lf 8412490009117514285188) (lf 46734143692805) (lf 68727060930637)) (node (node (lf 3025491222364862709779) (lf 123157516910646) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3288703013) (lf 15906480325) (lf 8389615723)) (node (node (lf 6789122479188201341064) (lf 15301640271) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 864788446912512144) (lf 136904298930389) (lf 3326247)) (node (lf 53328528777241) (lf 8389091373) (lf 123709823844512) (lf 12214919222)))) (node (node (node (node (lf 1089541) (lf 15436144742) (lf 1089541) (lf 1089541)) (lf 123705863938193) (lf 106115691405495) (lf 15906676933)) (node (node (lf 918828892453707908) (lf 17047027752) (lf 918828892453707908) (lf 918828892453707908)) (lf 127005338427555) (lf 1646665) (lf 13503516619794991923246)) (node (node (lf 99516339658901) (lf 17047175226) (lf 99516339658901) (lf 99516339658901)) (lf 4228243499) (lf 101553310987325458780586000) (lf 3195139)) (node (node (lf 120409073868947) (lf 17047404630) (lf 120409073868947) (lf 120409073868947)) (lf 4353710854812276670486) (lf 53332555816989) (lf 3342661))) (node (node (node (lf 13221666949) (lf 10201096216) (lf 13221666949) (lf 13221666949)) (lf 6644129827) (lf 7084410014100092207262) (lf 128108608659657)) (node (node (lf 1695903) (lf 138550008840236) (lf 1695903) (lf 1695903)) (lf 26391030824968) (lf 128107668971721) (lf 1007715)) (node (node (lf 47832446984211) (lf 1597519) (lf 47832446984211) (lf 47832446984211)) (lf 1450033) (lf 46734814781461) (lf 3244303)) (node (node (lf 990879889489084564) (lf 2080880) (lf 990879889489084564) (lf 990879889489084564)) (lf 106115288703129) (lf 123709890977949) (lf 3277149))) (node (node (node (lf 40134925950981) (lf 102265050841116) (lf 40134925950981) (lf 40134925950981)) (lf 95119098552483) (lf 106115221553312) (lf 7181459499)) (node (node (lf 14026940553) (lf 16644472952) (lf 14026940553) (lf 14026940553)) (lf 58827831861283) (lf 119860593524930) (lf 1745077)) (node (node (lf 18143619768341) (lf 2080835) (lf 18143619768341) (lf 18143619768341)) (lf 91880723694654925561987088) (lf 118761685827734) (lf 3326235)) (node (lf 12819112095) (lf 8254906427) (lf 12913148743045081579550) (lf 3219847))) (node (node (node (lf 110512261243017) (lf 94569274638376) (lf 110512261243017) (lf 110512261243017)) (lf 56627600613411) (lf 97926090784102505085681668) (lf 68726792429613)) (node (node (lf 84672462880915) (lf 138550679928886) (lf 84672462880915) (lf 84672462880915)) (lf 97318390292621) (lf 8707854109071898083468) (lf 8255135803)) (node (node (lf 7969822190145161576584) (lf 16644694136) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3691405331) (lf 136904298930377) (lf 3178801)) (node (lf 53328528744465) (lf 8389140509) (lf 6913040483) (lf 12886007872))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x271e2cf85d50bdd 0x16be28b85af0be5 0x10542ab86c90731 0x18aa4e4c1410bb2) (w 0x15624e5c28b0d2e 0x150a4e6c6ed0276 0x88422d49cf88ea 0x87c10780c093a3)) (q (w 0x27561f2831093a7 0x1dfe39d87dd0efd 0x1eb24ebc1410731 0x2426b87230fb6) (w 0x2d405b843e93b3 0x2776098839893b7 0x24391c7250e45 0x1c7c3ef873c8e4b))) (q (q (w 0x9da4efc0090162 0x115a4f0c00d002e 0x91417849e3877a 0x39a4f2c3150622) (w 0x11bc2a349e780ae 0x27ae10e80c093d3 0x1d124f6c2470555 0x1e9c397c0b10e5e)) (q (w 0x27be04783148e8b 0xe6a4f8c5990e15 0x27ce375862b0d8e 0x1cc24fac19107d1) (w 0x2c4035873b0fba 0x27e612582d693ef 0x137a4fdc42b0e29 0x18aa4fec5cb0b7e)))) (q (q (q (w 0x3f40ab49ff850a 0x190431b4a0183c2 0x16ac0fd85ee9407 0x281e0a483a6940b) (w 0x562504c40b0e29 0x282e1d283a903ca 0x135c39e87df0f55 0x1a5c3498a0d8162)) (q (w 0xf141e1889a941f 0x1b6436f8992878b 0xefc1e188869423 0x241c3fd801c9427) (w 0x20444b980c0942b 0x25164a2801c942f 0x28661e183c7118d 0xdac13383bd0599))) (q (q (w 0x1d663ef87589437 0x18e250ec5ab0a95 0x14b42a34a1f892e 0x1324276848a9443) (w 0x109438a44cb8996 0x10041fa891c89db 0x289621283e89447 0xea2513c3690181)) (q (w 0x77c0604a298526 0x302516c32d1457 0x11b426444238846 0x28c600e8a2f88d6) (w 0x157a519c5ff0c2d 0x1f543d24a35892e 0x28de38a89aa8f4b 0x30251cc43d074d))))) (q (q (q (q (w 0xbac1874a3b8666 0x161432586f4947b 0x290614b80c0947f 0x302521c5a90be5) (w 0x1164522c42d085e 0xf361e68a3e948f 0x28fe14b84310745 0xe9a524c43707cd)) (q (w 0xd940604a4b886a 0xfb40ef8a3a949b 0x293e0ed8a3b87d2 0x2946174842107cd) (w 0x108a529c36908ad 0x86c0bc44238842 0x295e17583ec94ab 0xc3252cc25f0599))) (q (q (w 0x97c1244a5b8136 0x10dc21c80c094bb 0x197e32f83e294bf 0x84e10981df146d) (w 0x22da51bc2970751 0x2472530c9a907fa 0x10c41f34a6387de 0x299e3d584d694cb)) (q (w 0x158a534c19501fd 0xba45324a6b892e 0x64421983e894cb 0x29be53280c114db) (w 0x2952538c2eb07cd 0x14b42ab4a558b02 0x31c062844e94e7 0xcec19a83e694eb)))) (q (q (q (w 0x191424c4a778d4e 0x147435a4a79893a 0x1c7a53ec35d14f7 0x17fc30a4a7f8fbe) (w 0x2a0e0a88a349503 0x8c417b802d04b5 0x1afc30a8613055e 0x135a542c7690e16)) (q (w 0x2a1438ec71d0f52 0x1ea638586f70df2 0xcbe070832f0181 0x1572542c4970ab5) (w 0x5340604a8782a2 0x2a2e0a7855c9513 0x1e4a546c0e10181 0x972547c7410faa))) (q (q (w 0xf1c22e4235846a 0x3ec2ca81a09523 0x2a5620f83e89527 0xada54bc2850575) (w 0x12c1cd4a99850a 0x10bc4f54a9b8092 0xe5a4f5c45708be 0x18e254ec6eb050a)) (q (w 0xea254fc4970c7e 0x14642564aa182a2 0x1a44246863c9547 0x1852552c6b30952) (w 0x19c0b44aa78d7e 0x2aae0f081a29553 0x2ab6198824705e1 0x2abe1408417072d)))))) (q (q (q (q (q (w 0x1c7c390873d0162 0x4d409c86e70012 0x26c18a472186f6 0x17fc13c862c9563) (w 0x135c39487ae9567 0x2ad612982be8e53 0xe9a55bc2930749 0x1b8c4dc4ab98772)) (q (w 0x2af6033816c9577 0x102c1d24abf83ee 0x2b0e0a883a69583 0x152a562c359137d) (w 0x11d45104ac788ea 0x2b2e36285469593 0x16ac5634acd8c2e 0x2aae07e8aaa959f))) (q (q (w 0x8040b34ad18386 0x2b5602b82be95a7 0x59a56bc4750c35 0x5442af4ad98bca) (w 0x2b762ff861295b7 0x240256fc7ad09ad 0x123431c4ae18dce 0x14642f94ae384f2)) (q (w 0x2b9e28c84ae95cb 0x151255fc10b157d 0x1843904ae98a5a 0xe92575c16d02ce) (w 0x1f7439d4aed8536 0x18a2577c0b10f6a 0x1cf40584af18bfe 0x2bd618a88c095e7)))) (q (q (q (w 0x2c257bc1f70be5 0x2be61af877f8efe 0x2bee1b783670181 0x108a57ec48f0c59) (w 0x1bb41cc4aff843a 0xa4c5054b018276 0x2c1613c82bc9607 0x277a56ec47515b9)) (q (w 0x1512583c139026a 0xef449c4b098d82 0x2c2e1a88353113e 0x1322586c5a90a89) (w 0xe344714b0f80fe 0x2c4e080816c9623 0x2bd6331867f15e9 0x2c564cf813b1201))) (q (q (w 0x21c01982cb1621 0x2c5e41780db0106 0x4c41d4855f1629 0x15c16582c302d6) (w 0xb0e25c84c303ce 0xb2e2e785c109bd 0x26ca585cb0b137d 0xafc12a8b158dba)) (q (w 0x102c1d64b0b9616 0xebc49c844f1633 0x267c51a89b89637 0x2c6c480813b050a) (w 0x79c42a82bd04f2 0x247a58dc131113e 0x24e45378b1d87e6 0x2c7e4178987075e))))) (q (q (q (q (w 0x247c590c6fb0e15 0x3044d582e90b52 0x2c7c1ea820d0442 0xcfc18a830d0cc6) (w 0x261c58588c11636 0x2c2e44f86ef105e 0x2c2c58dc6d91389 0x5b408588e310fa)) (q (w 0x2c2e0f3885502d6 0xb2e4b089870595 0x265458fc6df11c5 0xcc0178b111616) (w 0x2c5c26182c30102 0x20bc06d805710aa 0x79c02b88551626 0x3040ef83a68587))) (q (q (w 0x15c58988549617 0x28dc5854b1183ce 0x12dc2b14a3781b6 0x4ec4cf8b0b8aba) (w 0x215451b8b139202 0x28de41789870262 0x4c451b83b11625 0x20bc041808102d6)) (q (w 0x36c0f3805710aa 0x123431c89b88103 0x11d430984ab0bfe 0xb04163896f15ea) (w 0xbc019805700ee 0x1b744d986d9138a 0xeb2017c6df132a 0xb0621883e70662)))) (q (q (q (w 0x21e06d8b0b010d 0x261c1168a4f1639 0x247a163c939105e 0xb1c4e983f30582) (w 0x4ec48083af1272 0x21f40178087133e 0x1b7c4e289950216 0x215441789870db2)) (q (w 0x5b40b5813101b6 0xb0c0f3805710aa 0x204019838d0102 0xcdc515402f9622) (w 0x12b2040c3a9074e 0x1b6447140878a36 0xb0e36988e28583 0x270a163c6df1329))) (q (q (w 0xbe47182c3005e 0x24e2161c7b309ad 0x82c108887d07fe 0xbe16089c5005e) (w 0x24e23d9c3bd0719 0x1abc515c6910e22 0x1cd251bc9330ce2 0x4d40b447358fb6)) (q (w 0x24c436e88c695eb 0x28ae51586ac9623 0x28aa589c13b02d1 0x28ae4998b110ce2) (w 0x18ac05883190d5d 0x155453984930396 0x231a58bc52d0bde 0x102c1cb4b238da6))))))) (q (q (q (q (q (q (w 0x42c08381430e2a 0x2c5c20185590bb2 0x1d4c39e87890926 0x1f6c3ef87d50f46) (w 0x1eb43d587af0c56 0x135c35487a905ee 0x1bdc51b86151272 0x1b0c35f86fb0df2)) (q (w 0x14b42d48b0d0e16 0x19c449389210ffa 0x1b9428e85170a32 0x2c445158b23126a) (w 0x1e7239ec933125e 0x1c6c004479d8fb6 0x1b7c463471b8fba 0x1cf43d5c92b0f53))) (q (q (w 0x23c10b81c48e7b 0x14cc2ea85548f5b 0x28ae0ca81be8f5f 0xc3251bc2eb0491) (w 0x2b32588c25f05d6 0x10d438a4b1788ea 0x2c9e3fd80c0964b 0x2ca602880550ac5)) (q (w 0x1ad2595c0570575 0x19e44d64b2d8a32 0x14b42ac4b2f8cfe 0x2cce36085429663) (w 0x1c5259ac07901cd 0x5440bf4b37948a 0x2cee29485fa9673 0x10f621d843d0181)))) (q (q (q (w 0x289a59ec14d074d 0x109c0604a2786e2 0x7940604b3f8852 0x2d0e0a481769683) (w 0xe9c1d2814d1481 0x2d1613586209483 0x185a5a3c14b0ab9 0x1b2a5a4c6c50a7e)) (q (w 0x1b043854b4b8c1a 0x2d3e2968542969b 0x116a5a8c1310735 0x2d4e52280c106ce) (w 0x241e48389fd10bd 0x122a5aac40b08b5 0x23c0de448b88d6 0x1b9437388f496af))) (q (q (w 0x2d6e27d85d296b3 0x1aca5aec24b05a1 0x1d025afc51d06b6 0x2a3c05847418faa) (w 0xd241ad8a8f8836 0x2d8e38e879896c3 0x2d961b583d308b1 0x108a5b3c13102f5)) (q (w 0x137a5b4c425130e 0x27f25b5c805101a 0x1582402c805101a 0x1a443594b6d829e) (w 0x13ec3454b6f8a22 0x2dce1e9845e96e3 0x27f647588f113f9 0x1d8639d87dd0ec1))))) (q (q (q (q (w 0x20525bac0b1040a 0x2de65748b778ac2 0x2dee2f584a10aa9 0x1c623b0c7610161) (w 0x2dfe3598b7d8d22 0x2d242a14b818a32 0x241e48689069707 0x1c2a5c2c4250e2d)) (q (w 0x1fc0c04b878ce2 0x2e2e555817a9713 0x2cfa593c90d164d 0x2e36215882f130e) (w 0xe8e02880530745 0x1c5442a4b8f8182 0x13ec27e83109723 0x5560aa83a69727))) (q (q (w 0x63400487230eb5 0x1d6e17483e68e47 0x2c325cac19507d1 0x3025a6c5a9169a) (w 0x3845164b9786da 0x2e662d4870a945b 0x39a5cdc6910c55 0x1bc1664b9d82e6)) (q (w 0x2e86178830c973f 0x1d4238fc71f0011 0x2c253fc00914fe 0x2e8e3aa87418e82) (w 0x155a587c497161d 0x18d25d2c52d0276 0x17fc3154ba7892e 0x1c5c5b785f89753)))) (q (q (q (w 0x28025d5ca4516df 0x6dc5494a0180a2 0x2eb619a82ee9527 0x126224dc46d0935) (w 0x11b424e449988da 0x1a9e28786a6893b 0x121a351c50f0d45 0x14c155448788d6)) (q (w 0xa9602982a48557 0xa9a352c50f0d49 0x14c15442a780a6 0x27b619889ec8553) (w 0x56a0abc05102ad 0x1440ac415b80a2 0x142e285852a82b3 0x212041c04f0105))) (q (q (w 0x11ac2444085809e 0xcbe287832e88d7 0x512244c4350e31 0x1240a341458092) (w 0x14ae28385dc828f 0x124228fc5030a3d 0x1342494491809a 0x125602684948927)) (q (w 0x1aa034c04700d1 0x118c23f406b808e 0x176e28385da88ff 0x1a7a2eec5070bbd) (w 0x118c24045df8a12 0x148628185208903 0x14da34dc5090d35 0x12c146453788ce)))))) (q (q (q (q (q (w 0x50e0248142851b 0x1a72147c04b051d 0x11b453c469d8a12 0x29e63208b448d3f) (w 0x27da4e5c6eb1395 0x28bc26549f7808e 0x2fe05f8a4e8997 0x2722517c50f14ed)) (q (w 0x12458349c98dda 0x29061dc8a40949f 0x2253bc35916c1 0x1c9c004472d8e5a) (w 0x2639580088e4f 0x2c2395c73f0161 0x1d0c058473b8e76 0x135e3d884d68163))) (q (q (w 0x1f0229bc7bd0a6d 0x1f743c7473f8fba 0x1e3e3ee87ce8e87 0x1d2239dc7dd0e75) (w 0x1f7c3cd47498fbe 0x1c7e3ef871e8f37 0x1e8a3d8c7df14cd 0x1f6c3a547a38fb6)) (q (w 0x1d4e3ed87528e97 0x1dca3b5c7db0ed5 0x1f6c29b47738fb6 0x1ef63ea87cc8a6f) (w 0x1cda393c7d50e4d 0x1f2400447378f92 0x2c63e480b08013 0x1ce226bc7c909ad)))) (q (q (q (w 0x1e5c3a747398f2e 0x1d5e3cb87568e9f 0x1d9a3afc7970ebd 0x1e5c3b747678f2e) (w 0x1dde3cb87768edf 0x1e323bec7970ef9 0x1e5c396478d8f2e 0x136626c801c8e5b)) (q (w 0x72230c4610039 0x137400e446d88da 0x1e5e400801c89bb 0x723e0c93f0039) (w 0x22ac00e47c99282 0x1f3e445801c8f9b 0x723eac9610039 0x219400e47db929e))) (q (q (w 0x1f7e4a8801c8fbb 0x72400c9470039 0x248c00e48659196 0x22ae475801c9117) (w 0x72465c9590039 0x257400e48419082 0x248e4a5801c91d7 0x137a00ec9550039)) (q (w 0x4426f40198032 0x6e00d84de8023 0x124a248c4650921 0x119424a449388ca) (w 0x12462828490892b 0x1252249c5050925 0x20343e444958a0a 0x126e286849a89bf))))) (q (q (q (q (w 0x127224cc50d0931 0x14c4f6449d8a1a 0x118640184608f93 0x1e5a236c05508d9) (w 0x202c3e04797808a 0x1436286869e8f83 0x1f3a34fc7ef0f99 0x20bc3ea47cd8fd6)) (q (w 0x1f5640e87da8f9f 0x1f7a3edc7e70fb9 0x205440047dd903e 0x1f9e40889448fbf) (w 0x222a3f7c7f310c9 0x1fdc45548018ffe 0x219641388ca901b 0x23aa420c7e31081))) (q (q (w 0x2064491488b9056 0x76411801c9157 0x2fa465c6ed1749 0x12439040bf8172) (w 0xbac00c88008e43 0x23ae49480111252 0xba417584df0181 0x248e00c87e689bf)) (q (w 0x56a0cfc19f09b9 0x24a60c081770ad2 0x108c060819107d5 0x25063388898927f) (w 0x180c3654945912e 0x252e30086ca928f 0x253e1b3836f127d 0xf9a4a8c06f01cd)))) (q (q (q (w 0xa843e74955886a 0xc0c02149599576 0x14a40734305860a 0x2586345831492bb) (w 0x2bea4f6c36b1521 0x107c1db8455167a 0xdb41b28b8e94cf 0xd2c3338a0c9523)) (q (w 0x2cf6047830c960f 0x2d160f080fd02b5 0x1ad21bac0b506e9 0x1d1424a4b6186a6) (w 0x93415d47458a0a 0xd4435a4b8f84fa 0x2ebe36988e0974b 0x2eba5d8c4770a95))) (q (q (w 0x9f45274baf8d9a 0x6c00c88649767 0x2ede5048b00976b 0x2eca5dcc71511c5) (w 0x6c4914bb38502 0x2eee0338aa29247 0x2ef600d80190fb5 0x2efe00d80191429)) (q (w 0x24725e0c3f110f1 0x2f1643d8bc387e2 0x17ca5e3cbb3072d 0x146455e84af0a82) (w 0x6c34f4bc980ce 0x46c0d14bcb8032 0x15825e6c1c50382 0x145c5064bcf891a)))))))) (q (q (q (q (q (q (q (w 0x2f4e23b84ae97a3 0x2b9a5eac1270389 0x46c4324bd780ce 0x1b6446f4bd9824e) (w 0x2f765d789c117b7 0x6c00c80110fdd 0x2f86298854497bf 0x17da5e5c0111795)) (q (w 0x4d407b4be38ada 0x16c15d4be58a62 0x59c0308a4e97cf 0x19c15f4be982da) (w 0x1840ff816c97d7 0xb8c0c683e297db 0x2c43a0877b0eba 0x2ed60088bb497df))) (q (q (w 0x291e22f836f148d 0x2efa5f8c6cd17b5 0x17fc3164bbf8022 0x124a5f9c6eb050a) (w 0x27025fac72b0f46 0x14442fc4bf7975e 0x2fee34886ae97f3 0x2ff62cd85a70585)) (q (w 0x2cb25ffc4750c2d 0xa9a600c3510cea 0x16ac2a24c03866e 0x644064c058216) (w 0x301e478801b0022 0x302610081f510e1 0x302e35786910e21 0xea40f280f902b1)))) (q (q (q (w 0x95430a4c0d874a 0x2f7e4688bde981f 0x1ed2555caab0381 0x5a2608c5210e3a) (w 0x2ef2609c049008e 0x4c41d64bbd8022 0x10a457d4c1584f2 0x265260bc45f08b2)) (q (w 0x102c5be4c198e2a 0x248e00889229837 0xdda353c33b0d4d 0x13fa60ec0bd016a) (w 0x166c2a24c1f88de 0x180430a4c218a5e 0x3ec0974c238cca 0x309e4fd89c2984b))) (q (q (w 0x1f32614c33f08bd 0x30ae008801b0032 0x1882616c67315bd 0x9c41c64c2f84e6) (w 0x223e4478c2a9863 0x186c615c47b0f61 0x183c2a34c339846 0x1c7c2988c358d96)) (q (w 0x2b3261bc24f04ae 0x30ae61b8c231856 0x30e62a3847d0e3d 0x30ac36483810706) (w 0x180c5a486ca9857 0x34261dc381049e 0x346030835b0a3a 0x30f623384690d95))))) (q (q (q (q (w 0x82261fc6050f61 0x139c2404c418ec2 0x1c7c29885450a8e 0x310e39d8af30f32) (w 0x14b42988a7f028d 0x3116126840894ff 0x30aa068c1ff01a1 0x30ec38f4c479842)) (q (w 0x31266238105021a 0x312e29785910a89 0x31360f681d702cd 0x313e1ab81fd089d) (w 0x11c424a8c3f0d95 0x12bc2568531026e 0x1e8c0338aa90a32 0x2bcc3958c430e3e))) (q (q (w 0x30fe6108c3d1826 0x402d814702d1 0x1d043cc87550902 0xada628cc130e76) (w 0x118c2a34c53867e 0x312c2c94c5588ce 0x61629781850b46 0x16e262bc1a90a89)) (q (w 0x151a62cc7290f7e 0x30fa273c54509ce 0x316e00380010706 0x1abc62ec3510811) (w 0x139c3d886590cae 0x308462a8c050d96 0x145c2d385ea8caf 0x90413e841c98bf)))) (q (q (q (w 0x31160c68c4507c6 0x311455f84811439 0x308462a871f05be 0xaf2622c7591826) (w 0xf8c204839306a2 0x318416d840898c3 0x5b40a381f7031a 0x1ec4622805b02d2)) (q (w 0x1b1429685dd18be 0x311c3ac8c210cae 0xafa32bcc1318aa 0x1c7c016805b18ba) (w 0x1b241c08547180a 0x31546238c5b0cae 0x1e5439d87990f0a 0x1d543e38af30162))) (q (q (w 0x1ec232bcc130e82 0x195c36086fd09ce 0x304c6108c5515e6 0x9ec11b82b68caf) (w 0x16c01682be8f0b 0x311e19286b2988b 0xd240338519057a 0x1ad4274854a98b7)) (q (w 0x2f1a62ec5170b4e 0x14b42988147081a 0x141c2f84bc78d92 0x103c2274c618a06) (w 0xe044a3848098c7 0xb0c38e872d0f32 0x197e32f86ca98cb 0x1ad41928611056d)))))) (q (q (q (q (q (w 0x1aba633c3490d66 0xc8c19382b70c22 0xd6422743238692 0x1d0434a872898d3) (w 0x177a635c5b90f7e 0x2e8c5e34c6d8fae 0x5b4634805b081e 0x152a5d1cc1302ce)) (q (w 0x1ad45e3c4e509c6 0x10440f68c6898df 0x140c28486b298e3 0x31d62eb85ee98e7) (w 0x31de024804702d5 0x17ba63cc6070c59 0xdec4744c7b8b36 0x19c15d4c3d987a))) (q (q (w 0x31fe32e83e298fb 0x320615f8165089d 0x320e45b82731341 0x1c94579869515bd) (w 0x49c4204c858e3e 0x8c15e4c878236 0x139c62c4023856e 0x7e60fc85f298b3)) (q (w 0x322603081fd02d9 0x322e08d81271429 0xaf2646c24f0c29 0x9f41be839b02c2) (w 0xd441ac88a6991f 0x31a420587129923 0x230a649c20111c6 0x2fec6494c958dce)))) (q (q (q (w 0x302c4714bfb86b2 0x116c21583d29817 0x302c19f8c9388be 0x1bbc5fd8c0b918e) (w 0x2fe446b4bfb91c6 0x302c33183590d6a 0x1c3c33188e317f6 0x1ad25fdc6d90dde)) (q (w 0x2fe43564c0b97f2 0x325e19f845a97f3 0x29ca64cc6d911b9 0x15ac2fb4c9b8dca) (w 0x2fee5fd8c98993b 0x6c00880190039 0x7cc0b64c9f92fa 0xd3c15f41f380c2))) (q (q (w 0x2fee5fd8bdc9943 0x2fec651c6d9106d 0x248e4b9892297f7 0x234a652c08f1489) (w 0x644454ca79422 0x32a64c1801b0022 0x2f1c6358be11909 0x2bca635c6af0d6a)) (q (w 0x32ae3578c33064a 0x1edc579851f188d 0x311e65586730f62 0xc94577caef0a3d) (w 0x1c92656c6af0d6a 0x9fc3658caf8706 0x1f5c2ef86e30c4a 0x32c619280b10e56))))) (q (q (q (q (w 0x58c1c1818901ed 0x9ec2278c810e4a 0x1ee43da873b081e 0x18465886b30a3e) (w 0x2fac15b82bf00b6 0x1bfc26a84cf06b2 0x14c408285469967 0x199430882c30e5a)) (q (w 0xc841f14cb58ce6 0xe0c0c4840f196f 0x1ee43da87250e76 0x133c03380610a3e) (w 0x14bc65941898dfe 0xe9a623cc471973 0x32f61d78cbb8856 0x2bac0b388ff0262))) (q (q (w 0x14c408285450bd2 0x1abc35a8517190a 0x14744c0895b1052 0x95c1278cb50d6a) (w 0x32fe4c0895b1052 0x33061d7842b0749 0x1ec4579828111fe 0x9e40308cab0ce6)) (q (w 0x32fc61182b7057e 0x32ae4c0895b1052 0x59a65fca4f0731 0x1ec2661c1050266) (w 0x30ce6118c330ce6 0x4c409c8cbd11fd 0x331e20c8398998b 0x4140868c3b0e49)))) (q (q (q (w 0x33263958af31856 0x1772665c3af11fd 0x18aa39fc7990e7e 0x19ec6374ccd8506) (w 0x31be60a82bc8cf7 0x32b2667c24b057d 0x1afc23d8af31892 0x186c19280610d72)) (q (w 0x2fac15b82bf0c2a 0xd4433a82550d5e 0x334634a86ae9893 0x1cac39082810735) (w 0x30da390c37b0dce 0xeb261bc24f195e 0x904445827901fa 0xb0a657c22f049e))) (q (q (w 0x185c37e86ff08f6 0x1c94301824f1876 0x318a669c72f0e56 0x2c641ea4c638402) (w 0x59a58cc445189e 0xd3445f4cd583ee 0xafc11882bc99af 0x336e36e89b099b3)) (q (w 0x49c66ec0950085 0x51c15080e91116 0x15c3aa824b075a 0x314461981310816) (w 0x31a40b6874115e6 0x2f246318c2115a6 0xfc443d8c710402 0x139c3728c8906b2))))))) (q (q (q (q (q (q (w 0x151c23786e3136e 0x23841f788bf0d76 0x256c4c086e711fe 0x32c415e4bc99052) (w 0x1ad44b6865500ce 0x17dc288856b0d66 0x31145e489a90bf2 0x1aec3728547133a)) (q (w 0x26044ad88290d6e 0x2f26644835918e2 0xb0c6158609187d 0x2bcc1ef805b0d96) (w 0x5b45d183d90e5e 0x8046318c2118d2 0x32241ac8c7118ba 0x332461b8cb887b3))) (q (q (w 0x31c4579872b07b2 0x139c16143df9912 0x2e8e36086fd0dfe 0xf7c29782571965) (w 0x31c43978ba31992 0x31aa1efc3d91912 0x62415e4c37996a 0x319c30886af195a)) (q (w 0x30dc267852f0a8e 0xada0c4c359049e 0x31c40c48c23188e 0x626644835907e2) (w 0x93c2a3828114fd 0x2aa45f58475057a 0xd64638818900ce 0x16c12b82be8313)))) (q (q (q (w 0xd641ef8189186f 0x20a45e48cdb07b2 0x26f4470898112b6 0x1c920c4c853123a) (w 0x31a41ed872b195e 0x20a4068820118c6 0xd64638898112b6 0x17dc2b5850a87b3)) (q (w 0x10f41ec89a90bf2 0x22fc04d808f012a 0x26044ad88291892 0x21ec638882b1306) (w 0x1af404489bd07e2 0x1b944ce89c50d72 0x334a1ecc6e711fe 0x4141ac80d118c6))) (q (q (w 0x78c5b743db821a 0x4c458c838c87bf 0xaf40b5824b04f2 0x334c03081fd057e) (w 0x20a41ef80c1062e 0x20ac4c1898112b6 0x434082810106b2 0xf6c4d489c510a6)) (q (w 0x31241ec88bf011e 0x71404486dd1362 0x404082810d037e 0x256c41486ef0312) (w 0x21ec63888e11302 0x214c48e89bd07e2 0xf660fe872a8313 0x2f745fd81891325))))) (q (q (q (q (w 0xf6e1d784588313 0x10ac37388ff11c2 0x336a1efc6e711fe 0x30844e289371956) (w 0x136c4b04b1991c2 0x23c0e28bcd070a 0x30dc5d94961816a 0x23fc1bd8399072e)) (q (w 0xdbc22d840b0856 0x312445f8bab0186 0x260c4c0895b1052 0x12ac4b64b6f9056) (w 0x2a7c3a2805b188a 0x26dc13c82811766 0x2a741cc8397133a 0x10ac47f837b1602))) (q (q (w 0x30c1b7845b0816 0x26044ad88291756 0x1ec25e4c82b1306 0x120433485470a5e) (w 0x5b428f805b0d6a 0x302a61fc67b157a 0x31040c287b10cd2 0x1e743da8ba3187e)) (q (w 0x1cac579873b0e5e 0x332c22c41858cf6 0xf6a33dc40b082e 0x30c5d543db8856) (w 0xe5a61fc82b1306 0x30fc0c2867b0502 0x22fc1ed88ff06f6 0x256c41489931792)))) (q (q (q (w 0x26a449b88531302 0x214c4c98b6f1362 0x23844d489bd126e 0x26f44e283df1632) (w 0x6164c98853126e 0x17e44b6851117a5 0x26745d985f70ad6 0xe5c58083990566)) (q (w 0x26a447f840b06f6 0x30a432b83af08b6 0x27141ef898112b6 0xd6c1a4833f126e) (w 0x1bbc0c2833f1926 0x26f449b88531326 0xdec1cc4185938a 0x59c47f81cd0caf))) (q (q (w 0x6144708cc507b6 0x214c49b89c507be 0x3445d589a8830b 0x323c39287210186) (w 0x260c4c0895b1052 0x4144de83df1056 0x4040e28089021a 0x42c43d83db11fe)) (q (w 0x329445f467b91c2 0x260c19f835108b6 0x331466349839056 0x23fc1bd89830cf6) (w 0x238443d81c507b6 0xf7c0c281010216 0x24dc4298993138a 0x1da412e4185937a)))))) (q (q (q (q (q (w 0xe5c5d9839887bf 0x93413e82b68cf7 0x1c9402d8ab49307 0x323c3924ab59306) (w 0x105c22d872b067e 0x2c661bd867b0816 0x6125b7c4e713b1 0x2f745fd891d0312)) (q (w 0x6263498628830b 0x2f2644e86d91101 0x206c5064bd3830a 0x27a25fdc977129a) (w 0x315450649e98202 0x1a5439d4c3f9826 0x1ed439287b10266 0x1abc28f87b90f6e))) (q (q (w 0x330c6324c478d6a 0x186c35c86c5141a 0xd2415a86151846 0x5b402d8061188e) (w 0x1ec2624cabd02ce 0x82462087630d2a 0xe0c29880f698a3 0x147c02d87b90e4a)) (q (w 0x72c0e48aa902d2 0x1ad435780cd18a2 0x318e3018c8c98bb 0x318c63b8c551891) (w 0x31ae30089d89893 0x4342a0861308d2 0x318c63b8c49020a 0x140c28486ac9893)))) (q (q (q (w 0x16842d98c4918e3 0x1bec338870b0b52 0x32363da851e9893 0x5b42a5805b0901) (w 0x3dc6324c8f957a 0x186c36386b90d8a 0x16c15a86151846 0x72c0e48aa902d2)) (q (w 0x31741a4835b1882 0x324e6318c1318aa 0x120254dca9b0fe9 0x1b2463f4ca5988a) (w 0x120428f85470d5a 0x74438d87990f6a 0xd246218cc303aa 0x59c55e8c77188e))) (q (q (w 0x311e0b6806100b6 0x7460ea81d107c5 0x1ad415a82b30481 0x74439d87b50a3e) (w 0x182416f86610d2a 0x2af463b8c470702 0x311e0b6806102ce 0x1b14248862d0bbd)) (q (w 0x28841a482b30d76 0x120435686b50a8e 0x1e843db87990a3e 0x135c3d8871d0fae) (w 0x18402d8abd188e 0x32744764c4782da 0x1b9c5ac88f718ff 0x30845b18c8e96b3))))) (q (q (q (q (w 0x118c2a14b6398aa 0xb8c0e84cab88ce 0x2fac1a4835b15e6 0x1c7c3bc876904ba) (w 0x32923bcc7250e36 0x1c741a48c5b0f32 0x141c2f54c5b941a 0x308462d4caf8a06)) (q (w 0x32bc6558c130a96 0x7340e483e298b7 0x314432e83810393 0x31c460986af18ba) (w 0xd6c06686b498a3 0x3294622877898bb 0x1841ad816919b2 0x32c633b870a8ef3))) (q (q (w 0x7bc62d4cb38b66 0x2d8e6578bed16c6 0x316e1c6830708a9 0x19ec20c87250e41) (w 0x324a390c6e706f6 0x19c4624870b0b42 0x1bec65989271262 0x32cc6248c469973)) (q (w 0x1c2c2d08c7118aa 0x31ac3094c478df6 0x24843fe893118c6 0x46c09388aa98d7) (w 0x105c5064cc590e2 0x18402d867b0832 0x4c465e88f29993 0x250c407816715d6)))) (q (q (q (w 0x10741f14cbd92e2 0x5a43ca813501e6 0x321415a80b10706 0x1ab435a8c670cba) (w 0x184c65e81ef0bd2 0x203c611860104ae 0x2fb449589711286 0x16c65e4c6798c6)) (q (w 0xd2435a4cbd82da 0x332e0f785e9141a 0x334e0b482b30735 0x16746648ccb02d9) (w 0x1c2c1bd8bed0b5a 0xaf2664c6e70df6 0x19c2554ccb8502 0xc3c36e868a99bf))) (q (q (w 0x1f9c060826305ce 0x25cc49181970326 0x4e40b54ce19022 0xcfc3574ce383de) (w 0xebc59f8c5a99cb 0x257c5064c5b811e 0x1b746354ce7905a 0x249c082810d0a82)) (q (w 0x33a6297854298d7 0x26b2675c0cb02d9 0x2d2c2a14ced8dba 0x30ec3928adf0a5e) (w 0x316c47d86e706f6 0x208443b88bb038a 0x404655882312fa 0x2d2e62d81c492fb))))))))) (q (q (q (q (q (q (q (q (w 0x20bc4c3887d1182 0x1e0c1b14cef95c2 0x25f64bd897c99e3 0x231a679c37b1539) (w 0xd6c66c4cf587e6 0x1b744264cf780c2 0x2b3267dcc6319f3 0x29fa67ec47d04ae)) (q (w 0x2aa455e85470396 0xa8431b4a7f88ea 0x28540cb8bbe99ff 0x7140df80950136) (w 0x712680c90d1916 0x28566458a15012a 0x32e2681c3930579 0x31ac2d483f90dba))) (q (q (w 0xfcc38585b30b42 0x2f4c1f989330df6 0x32e636e893098d7 0x341e1f98d058ce2) (w 0x1c92684c97b187d 0x1c92685cadf0c06 0x49c3e04d0d821a 0xb741204d0f8236)) (q (w 0x18443928d1184f6 0x33f436486c50a62 0x344e65585450a96 0xe0412786031a21) (w 0x344c082810d0e4a 0x32c15f4d119956 0x1842a5816d0c22 0x341c1f989329a27)))) (q (q (q (w 0x184a635cbd318d6 0x31243008c930a82 0x16cc2d085a907f2 0x312663886fb0e16) (w 0xe7447b8c7f11e9 0x5a464d8b590566 0xebc0e781cb1552 0x116c22f8c410816)) (q (w 0x3174628833f0692 0xfe42228c13188e 0x1c2c2d985a10b52 0x23d62698c710df6) (w 0x1b2c1f186e70839 0x6341c0860905be 0x2c43ac871f0f2a 0x206a3cac4d315e6))) (q (q (w 0xd246684c518dba 0x20745a989b298ff 0x33460e2808f12f2 0x3342683c4190cf5) (w 0x21ca668c1c70dba 0x33466688d158dba 0x334468bc6dd1171 0x1e5622287951a33)) (q (w 0xafc1efc71b07bd 0x346e030835b19b2 0x14f46288c7f0f2a 0x23d40808105021a) (w 0xfdc22284d31892 0x1bec38585a107f2 0x1b14316479598e2 0xacc2a386e311eb))))) (q (q (q (q (w 0x1ab435a84810bbe 0x5a4248851f00b6 0x73c0e58c9b1552 0x1f443cc82090156) (w 0x31743d087630f6e 0x311c3d8871d1926 0x16842d483f918aa 0x31c437d870b0b66)) (q (w 0x1cb41d78a9a988f 0x1ae4234838d0586 0x186c309824b0d8e 0x1b9c4744c4998c6) (w 0x1b745fd4c93987a 0x34660808d1897f7 0x22a44318b4b1925 0xf8a49ec93d1006))) (q (q (w 0xd2416e86af064e 0x1d7468c8a0d031a 0xb0c39683810e52 0xb0c3968cf718e2) (w 0x15046248c51127a 0x311c0808105021a 0xfdc2228c710f2a 0x1c2c2d985a107f2)) (q (w 0xf6c4df47958df6 0xdec638c8fb188f 0x324e6238b590d96 0x1804309853b08ea) (w 0x18b434e866099ef 0x9f430482df0922 0x31c45ac8c431442 0x1e7c3ec805b0902)))) (q (q (q (w 0x1cbc0b68abd0f4e 0x134c26884451882 0x23ea268cc471826 0x72c55e46098dce) (w 0x4e4663469d9552 0x310e638879f86f6 0x2aba68ec4170cf5 0x13446388d1f86f6)) (q (w 0x134662386091886 0x197a304cc470c11 0x14c409a80f3083a 0x1da43a1871b0706) (w 0x2cda20ec4d304ba 0x26d2269c979103a 0x1d0e4b48999153e 0x31c414289bf09a6))) (q (q (w 0x10746228a21095e 0x9e415f8cd9088a 0x3340658609057a 0x30c030816902da) (w 0x33dc26880a50146 0x1804309441d9826 0x10742a08ced09a3 0x1b9c53f8c92883b)) (q (w 0x315460986b90d76 0xdec0578d1c89a7 0x310c6388d0914ff 0x324e67e84d318aa) (w 0xe0c2988c35057d 0x2b7c0b687250196 0x134c64980a700c2 0x31546098c6319fa)))))) (q (q (q (q (q (w 0xdec5578d0889a7 0x18263048c4318e2 0x1b240a3839307c5 0x31140c685471442) (w 0xaf4171825d0002 0x1d740658cd9057e 0x5b43a8877b0eda 0x1ec426b872902d2)) (q (w 0x29c05280a300c2 0x28e62a84d30c12 0x2832053c97b1891 0x134e53f837b1a0e) (w 0x4342a080a719d9 0x10740518101020a 0x16a42d085b30f2a 0x1bec38583f707f2))) (q (q (w 0x120400182e28147 0x824055869d0392 0x1d8c3bd8799191e 0x152c3d884d70e3a) (w 0x107636e8976814f 0x1c7405387990ef1 0x1b242978531083a 0x2d8c2a2854b07f2)) (q (w 0x1bec6098c550e12 0x19e43388667088a 0x337c5ac40a78cee 0x1b8c677849507b6) (w 0xd243c2441d8dca 0x34641c08bfb0d96 0x40449e8adf0e4a 0x1412e82ba8c13)))) (q (q (q (w 0x1a7602380058096 0x1b9c0808cd11631 0x71447c808901a2 0x25e440e881b1696) (w 0x32bc36e88b910e6 0x24f408681050ce2 0x1bec08086790216 0xf6c36e88f88113)) (q (w 0x404068c6e719de 0x19c00286088ef3 0x135c3b6853f0902 0x24f43bc871d0f32) (w 0x42c082810d0202 0xc9c28f86b2800b 0xb740b583e300ce 0x8240c681470692))) (q (q (w 0x346439284d317f6 0x1d8c3a88adf088a 0x1ca43ae87b10f6e 0x1a74080893d0ef2) (w 0x145a785430d92 0x43408284d70eda 0x16080810b127a 0x2bcc1d78cd11145)) (q (w 0x2fac19f834908be 0x1da43cc825d0902 0xf8a16ec71b0e3e 0x1e64205873b030e) (w 0xcfc1a4848108b6 0x8dc15d82b700ce 0xe04365823b047e 0x61c39082dc830f))))) (q (q (q (q (w 0x14bc2a180d118a2 0x24f40868105000a 0x346a002c1010216 0x291458a40d18142) (w 0x71419f808f08b6 0x202c4348c73115e 0x22406880050a02 0x414086893d0e12)) (q (w 0x19dc05381010216 0x1bec33386710cf2 0x14ec5ac8c64800b 0x1c1278acd162e) (w 0x18457a400798aa 0x1c6498c710e4a 0x31546098adf188e 0x16a42d0897b19fa))) (q (q (w 0x28c33e866b0df6 0x34446218c3e800f 0x344c62a8c1315be 0x2262a2852f0d76) (w 0x22405680af1a11 0x1c2a28d130a5e 0x1e051867d0cd6 0x284054820918ed)) (q (w 0x1d8c20e8c3b0e4a 0x11143d88adf0f42 0x40449e810d020a 0x16a42d0854112f6) (w 0x19fc33e866b0df6 0xc9418e82b68113 0x434044897c8143 0x19ac33e8007020a)))) (q (q (q (w 0xfe405186fb0cfe 0x22629886ca800f 0x1c67640a78706 0x2f4c63580a3000a) (w 0x1e1c08946800b 0x28e093811b0fcd 0x145e983f31255 0x2b663389948153)) (q (w 0x3322057c3af182d 0x203c2ce85ad015a 0x1bec38589711286 0x334c09c8c40815b) (w 0x25844f540d18692 0x3445d580b706de 0x262c4ca8cbd18ba 0x25c44078701015a))) (q (q (w 0x1b9c1fc886d088a 0x22cc05788f306f6 0x182c4b9881107ee 0x64c57d40ad98c6) (w 0x20444b9892319c2 0x6fc04780950136 0x1c040568101038a 0xfdc45983f910da)) (q (w 0x3460c6865e815b 0x26320c3c05b02d1 0x2b6056823f8dba 0x263c0568671047d) (w 0x165e980050152 0x2eaa054c3f31079 0x2154056c33f06de 0x211c3f1840b08b6))))))) (q (q (q (q (q (q (w 0xb76079818c847f 0x20fc5798c2b19f1 0x2fe220ec8450fc2 0x134e1bd81d10cba) (w 0x1d7429e80eb01a1 0x21143f08741083a 0xd6c5d5885481a3 0xdec26980d10186)) (q (w 0x1f8c0578839047e 0x74416e40d1908e 0x1d7c3be82e307c6 0x8fc1cc80d10586) (w 0x33ec5cc85a11096 0xfe4422883f0e16 0x1b9c6598d1f06f6 0xfdc41a80af1072))) (q (q (w 0x34637d88470fc6 0x346068867119f1 0x8fe0e581d70bdd 0x2a442480d1109d) (w 0xada002cbd3000a 0x9243b4827904ba 0x63c3f7822f0e36 0xcfc57d82ff060e)) (q (w 0x2540478b3f08b6 0x41408681c5037e 0x199c3388b630202 0x1fc445085a90e16) (w 0x32cc46887f31192 0x10ac05689d081a3 0x228406888d711c6 0x216c46887f307ee)))) (q (q (q (w 0x238a056c6fb07f2 0x116422f836f148a 0x228437780ad07a6 0x237446887f307ee) (w 0x234c5e9800519ea 0x160028837000a 0x19c4056c6dd1229 0xb762fc891281a3)) (q (w 0x14445e9870b0b52 0x243c48183590d6a 0x318c396441d800a 0x138c36e82c3122a) (w 0x15142a18105021a 0x1b0438386f70df2 0xd6406886b5083a 0x243c48589050ff2))) (q (q (w 0x145e989031076 0x1b2a20ec0051232 0x95c29d872506fe 0x2b43008c2309a2) (w 0x168426b8d01045e 0x242c48287f90e16 0x1e2c06886e71966 0xbcc0d284030f0e)) (q (w 0x16dc068870a815b 0x712056c0ad10be 0x2b448c40d1811e 0x24343fd80af11ca) (w 0xb72056c445121e 0x1c2c35a85a90a22 0x303a057c67906a2 0x2bc48c42dd8c02))))) (q (q (q (q (w 0x2b648780ad114a 0x63c392822f1429 0x23c2018b530f0e 0x1fe448687fb05e6) (w 0x2be42f8445120a 0x1ad455a84e315bd 0x2bc452891906a2 0x217c47281c5037e)) (q (w 0x42c082810d07b6 0x15142a1891f0202 0x1c1c37b86f90e0a 0x2f4c20e80ad0d82) (w 0x243c48589050ff2 0x27ba056c0051076 0x2b446240af86de 0x138c2904005800a))) (q (q (w 0x8042d485f30a86 0x63e2d082c2815b 0x107620c84170e55 0x134e466864311b5) (w 0x283a280c6711731 0x1ad4357851d0a2e 0x182632c86ca8a7b 0x196628e81ff1485)) (q (w 0x197e42e81271019 0x1a7630986c50a85 0xce4152472188ea 0x1d7e33f8c0e8673) (w 0x152c61084711419 0x1e1614282bc8ef3 0x140423a86bf0c25 0x1e6c39947958ce2)))) (q (q (q (w 0xdfc38f47fb88fe 0xd4454c481186fa 0xecc1d4484584aa 0xb7633682dc908f) (w 0xe941d382a31511 0x5b2468c3b7167e 0x2b0249ec05b0212 0x91c177494784f2)) (q (w 0x1e8424849618662 0x14c431689718e3e 0x23124b9c6bb0a5a 0x9bc3d9497987e6) (w 0x24364868bbe84df 0x293a4bec3b11605 0x28241cc49d19396 0x1c4419d86a493d7))) (q (q (w 0xdc422f4a0f8e2a 0x2b3a521c21d142b 0x10b43524a7f8216 0x113a544c7150e22) (w 0x19d43574aaf8402 0x2c0e28c86b29583 0x2c6636486bb0cf5 0x4ec58086c90aad)) (q (w 0x2d4e28e8bd09697 0x2d6602b833f0599 0x15525b1c6651859 0x179c3594bab8a5a) (w 0x2f4627a848a977f 0x115a5e9c5190be1 0x1afc3854bfb95f6 0x50e07581429857)))))) (q (q (q (q (q (w 0x2e8613480951741 0x1512616c6970d65 0x30ac3094c358b32 0x83459f8bfa9887) (w 0x17545064b3f843a 0x15c0c04bfb8bb2 0x312636988c4988f 0x5a2628cd0302d5)) (q (w 0x43438f4c5d820a 0x31ae0b48c67820a 0x1bac09d848f1661 0x19ac12789d898e3) (w 0x324e4088af2991f 0x32be10085a90bdd 0x5a265ec131179d 0x9f44ef42b18562))) (q (q (w 0x7fc0b549df8502 0x33463e185da9993 0x2c1e1ae8677160d 0x2a7414286c70c55) (w 0x337e0c9859699a7 0x17c247ac8f50aa9 0x1ad2670c0c9018a 0x11aa677c0c70192)) (q (w 0x33d601d86db09f2 0x2e9a67bc6dd1189 0x27267dca9f0672 0x2760df81bd09fa) (w 0x340610e820d0181 0x340e18e83190c55 0x5f23b9c7730e55 0x1c4a683c18103ba)))) (q (q (q (w 0x34463508d09885a 0x344e38d879908fd 0x17ca5bdc5d516f5 0x342a68cc1a70356) (w 0x1b1c30a4d0b8c02 0x151c36286129a37 0x3486584870a9a3b 0x1c42158c2b10735)) (q (w 0x1442b14d238a1e 0x349626e87df08da 0x349e19983370491 0x2ef2546c1db1519) (w 0xcb45cb486b90d6 0xb3c06e82d2972f 0x24b439e893685a7 0x2ef62db8ae88e7b))) (q (q (w 0x34a60bd803102fd 0x18f2695c2a10751 0x562696c637096a 0x1aa4330415983c2) (w 0x118c2a44d2f96a6 0x1b4c4694d3188ce 0x19c45404d338da2 0x115419e8d009a6b)) (q (w 0x34e668084549a6f 0x1482245c4f70915 0x46c4394d3b8f6a 0x2eb438c4d3d8faa) (w 0x98413687ce9a7f 0x350e33886ae9a83 0xdac1b882ef127d 0xe9414b82931a72))))) (q (q (q (q (w 0x3f40ac4d45883e 0x351e1fb88a082b3 0xa6c1d44d4991c2 0xe7e1bd839e9a97) (w 0xdb4037826905ad 0xa5c21d83a49a9b 0x35461fc88609a9f 0x354e02880530751)) (q (w 0x1c426aac6a50e25 0x10b46804d578d4a 0x19826acc45f08ae 0x34f216dc69305b6) (w 0xe926adc873024e 0x12ba6aec3a903ca 0x17fc57e451b8a36 0x35860ca81c29abf))) (q (q (w 0x115c22c83691a01 0xa5c21883a49ac7 0x126602a84989acb 0x2792505cd531415) (w 0xd143574d678136 0x191450f43458cea 0x158c25a855c943f 0x2e7e1348b9e9ad3)) (q (w 0x6826b5c41f0749 0xfa407384ff0366 0x10401982fd0606 0x34ba181c08d001a) (w 0x643e74d2f8d56 0x33526b6c9870036 0xbc1154d6f8276 0x35c637f86ca805f)))) (q (q (q (w 0x324a5ffc5ff17fd 0x622649c06100b6 0x6263d382c30922 0x622153c247054d) (w 0x62629785310e5a 0x35b64c380111ad9 0x6fc04a81950f9d 0x312448d4d73838a)) (q (w 0x126e02a849a9237 0x143224ec0550939 0x25fc5da450d80aa 0x22c64588bca92ff) (w 0x28a5dac11f190d 0x2d405f40a38256 0x25664ac8ae0817f 0x2e7a3a2c04d0e89))) (q (q (w 0xdfc5f24b9f86da 0x2f9631f8cfa9797 0x30b2624c3f719ed 0x15cc5414c2d8692) (w 0xbe06d802e990f 0x612040cd530101 0x26146734185855a 0x25f600b897c99cf)) (q (w 0x344a5d0c00f1741 0xed46a24cf788c6 0x334e3758cd299f7 0x2c625a5c6ed1695) (w 0x12c4ef4b1988ce 0x141e2838bfa93bf 0x324a5a9c50316a5 0x348c59b4bfb808e)))))))) (q (q (q (q (q (q (q (w 0x14ce2998b7a966f 0x25ca5bdc5091909 0x31cc29e49738d8a 0x32166398cac8a7b) (w 0x34ba3bccd310ef1 0x118c6324c938a06 0xdcc05b837898cb 0x14c02a863a86e7)) (q (w 0x2f2e0828bca86f3 0x25ca4bec01512f9 0x184664446788ce 0x32160258c8492e7) (w 0x28da656c1990b2d 0x9c44454d1384be 0x1d841034d2384c6 0x34be1db83a68ec3))) (q (q (w 0x1102698c5ff181d 0x35741d282490666 0x1d043aa81468883 0xcb406e8b40828f) (w 0x2d06027845f08b2 0xc326a2c19907d1 0x2c43eb4d7585d2 0x35e604a83149aef)) (q (w 0x7026bdc5a90a95 0x11d468e4d7d8332 0x3606199830c9aff 0x17e26c1c2e70619) (w 0x10841f549fd93fa 0x361621283e68843 0x116452280e513f9 0x1fdc47882211ab2)))) (q (q (q (w 0x27f6125838c91e3 0x348430a8d878202 0x362e2d48d899856 0x362c47b88f11201) (w 0x1b7447c88fb0ce2 0x23ca478c6d911fe 0x23c64788d8d8dbe 0x33f25f0c10517c1)) (q (w 0x66452b4d8f821a 0x21e032808694af 0x1f5c01183590d35 0x142457980b10e3e) (w 0x1c941bf867a9b23 0xadc15f827d00c2 0x19c430d4d93986e 0x365e46e88d91b2b))) (q (q (w 0x110a6ccc5cf0035 0x6a6cdc32d129e 0x1a2400d4d9d8d0e 0x368652b801a9b3f) (w 0x2c446d1c09b0035 0x295c6d14da594ae 0x369e10088369b47 0x7026d4cd990389)) (q (w 0x113a6ccca571b32 0x2a6446d4da79b4e 0x22026d5c8c31102 0x36ac6d6c8dd06b2) (w 0x9946ce83129b57 0x36be63489bc9b3b 0x238c21a8dab118d 0xc341258aff1b57))))) (q (q (q (q (w 0x368c36f8a2d1b4a 0x26ca57fc01505d6 0x369638586bf0c2a 0x36944d88a81136d) (w 0xf4c09087ad0b32 0x107c6c2842308be 0x36966d58afb0dae 0x26bc4dd86711381)) (q (w 0x6c2e784fe9b57 0x26dc2ff861708de 0xcb406080e50ce2 0x3664331831103c6) (w 0x295c1758da315fe 0x367436f88d9002a 0x237452b82eb1b46 0xbac6ce86d11b4a))) (q (q (w 0x36640f1801514ae 0x1b7c6d186d715fe 0xe740e58d909b4b 0x272c142837f0d26) (w 0x10d44618a9d19a6 0x1b8c2ff88e3089e 0x232446c88c711b6 0x3646440840b0fe2)) (q (w 0x30406188dd11be 0xc3419f832d129e 0x1b441178da50496 0x5452b82eb1b3a) (w 0x368c57f8d9903c6 0x2e5c5884da58dbe 0x2bfc6cc81e31b4a 0x185257fcda3002a)))) (q (q (q (w 0xc4418686630496 0x2c441b68a4c972f 0x2bfc5384a4d802a 0x369636f888095ff) (w 0x1eb2689c2951a25 0x1c2c41b85990242 0xe7415e86c302c6 0x231c373844f072e)) (q (w 0x30447088df1186 0x28b43318d9903c6 0xc34189833f129e 0x9e4121829f0542) (w 0x1b4436f801505d6 0x344c6d18da50dae 0x36c6538840b15fe 0x1b5c6d9c6df11c1))) (q (q (w 0x13fc2378d969b6b 0x9241258a930036 0x3946da8da903c6 0xcb46cc81e30182) (w 0x295c6ce8309145a 0x29c46d186df002a 0x365e1758db10492 0x14440f38ad501cd)) (q (w 0x231c1ac86b5089e 0x102c4718d8514be 0x92412583110cc6 0x1b7c6cb8a711b62) (w 0x368c57f8d131b4a 0x1b7c46e801505d6 0x2bfe6cf89c495ab 0x368c4a78d978622)))))) (q (q (q (q (q (w 0x366600a8a5705d6 0xbac6d18aff0625 0x1c746464aff94ae 0x4042378acc991b) (w 0x36962e881c509fe 0x36a638f87b70a3d 0xddc0728da50035 0x27141f38a2d065a)) (q (w 0xc2412f824b1b32 0x295c1758da315fe 0x26cc56a8995002a 0x295c1758da31b3a) (w 0x295c1758da31b2e 0xafc28889e695ff 0xc34331824b0d6a 0x9e412449e78622))) (q (q (w 0xe5a6ccc2b71b2f 0x1e1c392837f1b2e 0xc246cc8257080e 0xbac17983d7045e) (w 0x23826cbc95b1052 0x365c1898da584c6 0x1b9c22781e713ce 0x24dc44e88ff06b2)) (q (w 0x15bc2fe4d9785d6 0x326c46b88d50b9a 0x20dc0e781cb03e2 0x1e241408d930e82) (w 0x234c20388c30f0e 0x102c22781a51192 0x31cc15f8047056e 0x39444088c7192a)))) (q (q (q (w 0x92c131833f145a 0x365c6cf83130622 0x295c17983d7034a 0x102c4aa8d8515aa) (w 0x30c6d18439149a 0x2bfc17583e714be 0x98c46c4aff802a 0x2bfc4d88d9f0626)) (q (w 0x295c1758da31b3a 0x364e13188dc95ff 0x2bfc1758da30626 0x365c6cf89bc9b2f) (w 0x2f5a57fca5715fe 0x233446988d708ea 0x174400d4d97906e 0xc4c6d2870f14ae))) (q (q (w 0x29c26d2cda305d6 0x1ae41cb4db18816 0x13ec0e04db78d8e 0x2bfc6cf8bf69b73) (w 0x6a57fca571b4a 0x98c4714bf79726 0x369656b88cc9b3f 0x350a6ddc8d30ce2)) (q (w 0x36ec32186370d22 0xc4419f8ad50496 0x2bfc13182eb1b46 0x18da6ddc26311ba) (w 0x234a6dec643145e 0xbac4aa8dbd1b4a 0xd6415f4da58cc6 0x5fc2fb80570e7a))))) (q (q (q (q (w 0x126431c86f10de6 0x1bc61258701168a 0x235c46985a9158d 0x4043788be3119a) (w 0x365a378c217038a 0x1bc409781c513a6 0xfb421b8a5f17ee 0x369400b88e307ce)) (q (w 0x295c1758dbb0612 0x92c1318015001e 0x1bc66d18ad515fe 0x1c0439e83590d5d) (w 0x274c2bf85fc8de7 0x1a4457f833b0de6 0x5452b801b1726 0x6c2788a7105d6))) (q (q (w 0x190c31b8639092e 0x36ec18486630de2 0x2e7421146f194ae 0x238a379c45b08be) (w 0x253c18682631b0a 0x1cf61758da3002a 0x98c1258da511b1 0xbac18882a10492)) (q (w 0x36746de86e0973b 0x255457f870115aa 0xa8412482631b46 0x33fa5f1ca5705d6) (w 0x2f8c5ce8653145e 0x2b5452b8da31b3a 0x28be17589551a26 0x28bc1848dbb0dc1)))) (q (q (q (w 0x3674150824904c6 0x2b5452b82eb1b46 0x25544d98aff0e02 0xbac52b8da31b3a) (w 0x90c39e86f0945f 0x15fc32184cc8de3 0xc4c1218dba973b 0xe5a5f1cda305d6)) (q (w 0x1b4c4d74bf78dce 0x98c124827917ee 0x33fe17583e70816 0x72c6cbc5a116f5) (w 0x8c3858cb30d5e 0x1b0c1bf839d089e 0xf9c2058cff0d7a 0x263440d894d045e))) (q (q (w 0xc4c331830d067e 0xbac131824904f2 0xcac1bb80c3135a 0x23e4131830d0492) (w 0xbac6d18d9d11b2 0x344c57f8ad514ae 0xaf267fca2f0e7a 0x110c5384da580ce)) (q (w 0x28bc39e80b7016a 0x92419583769b77 0x36ec6cf8dbd861a 0x1cf46898da305d6) (w 0x1ec463f873a9b3f 0x19c28f87b70f6a 0x348415e85a10d6a 0xd64634820103da))))))) (q (q (q (q (q (q (w 0x714080811f1072 0x23bc33884e109f6 0x1fd647488f30fea 0x6a474c1011a41) (w 0x92407082790fea 0x28bc4618263061a 0x368c56a8aff19fe 0xf9c52f80c314ae)) (q (w 0x33da3fac01505d6 0x118c27184a71b2e 0x184c02481cb0e16 0xe7415e86c306fe) (w 0x9e412b8bf71b6e 0x1abc18482491b32 0x113c0f389e70d6a 0x19c41ac822f0dce))) (q (q (w 0x4d41ca43098186 0x1cd4392881100d2 0x23be02387b90f6e 0xe561ce86bd0729) (w 0xe76477851f0d69 0x1af612b847d1b29 0xd6435e839d0579 0xe762d485b30ce2)) (q (w 0x255c4a48b9d1275 0xc3406e80e5073a 0x30c11782790486 0x1bc446f439d8b52) (w 0x369442846f184c6 0x23be1ac88df023e 0x279e09785830bf9 0x71447786d311ae)))) (q (q (q (w 0x5c2cc85a9073a 0x279a1cec279001e 0x23be00780171526 0x279e0e284fb0035) (w 0x2cb446b48ef91de 0x23be338835911de 0x131c549c6330e21 0x188c47788cd09a6)) (q (w 0x3846ce800f0916 0x2b5436980e501ba 0xc3412483ed0872 0x2bfc3fa83090de2) (w 0x297c6d18cff14ae 0x546cf82eb07ce 0xe540b182bc8de3 0x279a5fbc44f173b))) (q (q (w 0xc244c8839d11d2 0x3942458d9f0fea 0xc4c1248dbd01c2 0x368c6ce8263061a) (w 0x2b540078a5705d6 0x33fc338873d1a26 0x255444f430995fe 0xbac1248d270552)) (q (w 0xe741318880873b 0x1fd62d089d8873b 0x2dea4f3c11f0719 0x16cc2d086af005a) (w 0x7b45e58d211a3a 0x1b4c44d4d27889e 0x47c69388329b2f 0x22240c1822f0202))))) (q (q (q (q (w 0x349e44888970fd2 0x231a6ccc6d31375 0x36ee125830d129e 0x2c6439684e7031d) (w 0x47c41e8bcb1a42 0x249c3fe838d0202 0x1b0c1cb418f9242 0x47c0e285990e16)) (q (w 0x239c49a83d50dce 0x236c54c88c29b7b 0x26d454c88fa9b7f 0x231c1ac8dbe9b83) (w 0x1314246862c9b7f 0x237c47788cd0b0a 0x30c06e812f1b22 0xfb45168a5f038a))) (q (q (w 0xd64117801707ce 0x122c156830d183a 0x92c18984f109f6 0xa1456a85ff1b42) (w 0x36ec46c88c30dd6 0x36746df88db15fe 0x3c52b82eb1b46 0x366a245c8e3002a)) (q (w 0x30741f3832d1aae 0x368c2458263061a 0xcb6156801505d6 0x23ec427828517ed) (w 0xcfc2058933136a 0x23be1258dc08917 0x23ba245c32d0915 0x2372477c33f065a)))) (q (q (q (w 0xc4c27d81c5023e 0x368c516848b11de 0xcb46d0801505d6 0x368c6c9830c8917) (w 0x29c2196c32d05d6 0xe72196c32d0916 0xcb41ce448b9622 0x6446dc439d94e2)) (q (w 0xe7412f8a4d0626 0xcb4538848b145a 0x368400a82eb1b46 0x7140b9812e865b) (w 0xcf449f8d0101ce 0x2b5400780171a6e 0x368418884f11726 0x253c18682630486))) (q (q (w 0x5ce1758da3002a 0x8740e286f3025d 0x98c35181730846 0xc441868b9309e2) (w 0x5c196894f1b0a 0x5400782eb1b46 0x5ca097cda115aa 0x2d344d54173883e)) (q (w 0x79c0e285f90202 0x13c449c8995089e 0xc4c19f866309f6 0x5cc4718263061a) (w 0x368457f8ad50d46 0x368c175812f12aa 0x5ce0ea8166825f 0x712097cdb1025d)))))) (q (q (q (q (w 0x4ba196c84f023e 0x349c30a439d9b3e 0x13ec13c81c51b6e 0xc4c124833f145a) (w 0x22044a28263061a 0x221c44b88831132 0x54061840b1b3a 0x31fc52783948917)) (q (w 0x47c12b883d031e 0x9e40e28dbd056e 0x239c19f8a2d09f6 0x92449589271242) (w 0x98c184830d0626 0x30c0c1840b045e 0xf9c1f68a5f0916 0x344c39e8a2f073a))) (q (q (w 0x368c56a8da1025e 0x19c400a8a5705d6 0x367438086e115fe 0x295c1758da315aa) (w 0x33fc498418f95fe 0x295c1758da31b3a 0x63c184c12f0e7a 0xf9c1f68a5f0916)) (q (w 0x344c39e8a2f073a 0x2b5457f8da1025e 0x5452b82eb1b46 0x9e45fb832c831f) (w 0x92419f8a2d09f6 0x2374131830d0626 0x122c0c788fb1266 0xf9c1f6840b14be)))) (q (q (w 0x2b5457f8da1073a 0x5452b82eb1b46 0x4bc517873d1a26 0xcb66d886f0831f) (w 0x231a1cec6d3031d 0x2f8c1ce88dd065a 0x63c097873d0612 0xcb636988808613)) (w 0x4bc689818f0612 0x25f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,544757697216952384430357291049),(3,4501537034272000925731),(4,14942159955973048942596),(8,119860593524869),(12,119860593524883),(13,119860593524899),(14,89070240825456),(17,26391030841349),(23,9371954901324905283721),(52,9740205143287027277828),(53,9740205152083120300036),(64,7600887321315891134608),(65,900803498022609028),(66,900812294115631236),(67,436889300727308305),(68,4501537032622934736915),(78,51989713908682455394680964),(80,61026049794084),(81,815240603533221972),(83,4501537032622934810643),(84,864774699727937560),(86,55830111401494811508129553559924711440),(87,8707732492637753811089),(88,14942214005766452543494),(95,12550676639),(104,8117346603139205333137),(151,927844339186688157),(161,10256632915856673923093),(162,10256777031044749778962),(163,1744480360882367976155257424183302),(170,968378385838825631),(171,819742003801809042),(172,117658147291287),(173,963870386419851410),(185,283744370790965268),(194,66498742336049359281422377),(195,184661330094096389),(196,88308405924919262911138901070064552338829990959300612),(207,8080516166485946712196),(228,4501271293853754990623),(232,4501271293853754974231),(249,184663529318678545),(252,436899746758762513),(265,88521357598816),(282,10773348927049614794756),(287,53332488216599),(311,1031430429688012948),(326,10847144907794660253730),(327,10847144912193109418018),(338,819750800968704162),(339,1035923583283822759),(340,1035927981531660455),(341,1035927981531652258),(344,292170473846228521325665894420),(352,2081021),(353,15053020595190753755202),(355,17047134292),(357,139652809531549),(361,8560118005452542083217),(365,302091525725015562062389534765),(366,58830650449961),(385,296760788041313190439944448717391366594693),(386,71636086715060426458071173),(401,4169419062158102487081),(406,16711483432),(407,1076457628526428294),(412,1076460377775333538),(418,508967237810774061),(441,105564995944616),(442,797232803100295327),(444,130857454854279),(458,34088551759894),(463,4353710857011635470358),(465,104465954168967),(482,833265447134494760),(486,136902687924377),(492,980472087565787576298069237766),(493,1148524020133961888),(495,247607956756579826726766428164),(526,119686534117683002794442758),(528,869297544165146778),(529,7600927858112328761478),(542,9408767324130752200838),(544,628931575259332240216985731235),(560,89070240825411),(563,255041340828938943801141018628),(565,954875284611965060),(566,109412279795844),(575,11953868503918762827780),(576,11953940561512800755716),(579,1026937276964864197),(580,140203705983159),(584,179226167279687),(585,179227241021511),(586,179227241136199),(588,14362935495),(589,15436677319),(590,15436792007),(613,574473094970082794893887996036),(616,59380809375812),(617,1121524412400320584),(619,14942340130748496445506),(620,923326993851793540),(622,986377388634980484),(623,463041867043928677747883294852),(627,46734747738132),(630,17114341563),(640,4612235519711112863829),(643,2150175607069896720337866078683142),(645,114912656949392),(646,128107467563177),(653,436889300592893960),(655,12396644407632368042000),(656,12396716465226405969936),(661,1576312652513853470),(665,35666890761363059643064389),(667,14647120165776485146642),(670,2292179711394543328832672076382214),(727,508960089374457885),(749,1576312652513886238),(750,1576312102422495262),(751,1648378493627318318),(772,4501537039771236974642),(811,531458844850053142),(812,4612194978517299175441),(815,55012803243485373355442204),(829,19607695129203419520865495694713159684),(845,1648379043718709294),(846,486444291267928132),(847,774708206148550700),(850,16040902830),(851,17047609535),(862,4612194980716322562053),(909,14351864145614343290884),(910,14352044320389790793794),(911,14499438098204019703812),(912,486444291267928137),(913,1825580282690812405835944039596036),(914,14647012050793696116740),(915,14794586003383372529668),(916,14794766178158820032578),(917,14610172612439680614406),(918,15089733908562725355524),(919,15089787958356128956422),(922,3252489),(923,3318025),(924,3350793),(925,14351918195407746891782),(927,1463722111738232862),(928,14794640053176776130566),(929,8449356444876615106632),(930,3763523139640452431888),(932,3219733),(933,3252501),(935,3350805),(937,3252503),(939,3350807),(940,3219739),(941,104466155430061),(943,563005485335552041),(944,1947304454500553425822304321011718),(947,3350817),(949,3252517),(951,3350821),(953,10883930309550351187974),(955,3350823),(956,144295842330118957532808900163662967341062),(958,3350827),(959,11252865191024542220294),(962,463901001410486280),(966,3350845),(967,3187055),(970,4612194980717128228937),(971,89070240825351),(973,3219781),(974,3252549),(975,531457195313979417),(977,3252551),(978,3285319),(980,14295760960),(981,12885590080),(982,8117346601489669456017),(983,531478088451285062),(984,14499618272979467206722),(985,869294245227561108),(990,3285357),(992,89070240825423),(996,126456052408487),(998,756693807639068712),(999,139648849559684),(1002,1026909785281298532),(1005,729668911339962396),(1006,1035916984536039526),(1007,963859390498111574),(1011,954852191243370580),(1015,98966919331972),(1018,170158797617887948390144828074001111760900),(1021,9777152703221035737092),(1024,864780198695960640),(1026,123709890470023),(1030,819744202422255670),(1032,14499438109751106387972),(1056,729666712316706840),(1058,4169428086949006385193),(1059,824258248752439446),(1074,1116981777828708472),(1077,119860458913820),(1093,1134996176338190460),(1095,119860459012136),(1109,1008895386771816544),(1112,119860459044908),(1125,423386199433338905),(1128,69823067010598546839830662),(1140,671105071203450965),(1141,65893984305373307922112576),(1144,7121271974851029213238),(1146,4353895523839958892582),(1155,1013431424675954716),(1158,119860459159610),(1165,12483231802),(1169,119860996178004),(1172,4320608862524291282464005604655240),(1182,184665178854596613),(1184,756673464190672936),(1186,1026913082406707240),(1187,101167351193639),(1189,4501537037571811065906),(1191,510089633756252594936701231238),(1192,62870636635070970534658181),(1194,140200283398314),(1196,9371698170855431282807),(1198,68009493737162027396333704),(1200,11544125607),(1208,212947450041573385342862540804),(1209,436871705521209361),(1212,102266662002753),(1214,7896030721796641939608),(1215,136354073247864),(1217,247724370804678691),(1251,436899197472735261),(1252,436896996973273119),(1253,508963389318815791),(1254,391858252256043033),(1255,454914145604223049),(1256,153824745646579196030606498570397433331716),(1257,8301962670360853979270),(1258,71333670855769177309012108),(1259,4353823448651587272735),(1260,2150158270771006118228631549427716),(1261,864796144299327633),(1262,680108419080183858),(1263,1582191373794258791636246970105860),(1264,1026915284316102803),(1265,869299193835290793),(1266,8707700969090300878988),(1267,828761848245624985),(1268,108311895253074),(1269,1148482779856912406),(1270,7121298991500185829529),(1271,8707655931444088512657),(1272,121504424476780),(1273,495452587550883862),(1274,104466155298973),(1275,193140408490553001469529890820),(1276,8560118009301033877541),(1277,17114341559),(1278,101167217672229),(1279,4353927053985890885673),(1280,100065961246871),(1281,1071983720276500646),(1282,436900846606229533),(1283,855785096552325267),(1284,2089023),(1285,7896035226495579521170),(1286,2150158270771006118235229424582662),(1287,2089190),(1288,12147720276),(1289,833265447134036008),(1290,869295894494970001),(1291,954858789118541908),(1292,101716168220736),(1293,7121258459103539544200),(1294,436895897662758932),(1295,1040449724912836774),(1296,47834460618772),(1297,138550947717149),(1298,140200686084250),(1299,7600927850414539522182),(1300,828762948092846230),(1301,8117409653533988520083),(1302,927846538478362758),(1304,574469467638996418572978274436),(1305,56631627382820),(1306,1040450275608436886),(1307,842268249215500451),(1308,1148519072331456662),(1309,7600900820019675529350),(1310,8707705472689861066915),(1311,6899911046515867852950),(1312,62266690297153062937165958),(1313,869295894494945425),(1314,9408767325230800699526),(1315,77076621928286872986189958),(1316,140200283332778),(1317,1148520721666203798),(1319,1582191373794443236556237485244420),(1320,106115422871725),(1321,869299194036609193),(1322,68009493651589786521206920),(1324,55617081735402543207702664),(1325,7563957798874499023005),(1326,779216205366214819),(1327,9408767324131020636294),(1328,1135030262943187009),(1329,1135009369000779821),(1330,102816619552941),(1331,510089633756279616533794332806),(1332,842259452048605331),(1333,127008023060630),(1334,102816619421853),(1335,62266579616690819971547270),(1336,104466155413667),(1337,531476438915391510),(1338,35738288791561),(1339,279798025256529416402686427142),(1340,8707903660212067082409),(1341,508966138030718993),(1342,508966138030858257),(1343,3726679198787327729689),(1344,59380540940324),(1345,8523368657784315240601),(1346,127008090284233),(1347,118761685704857),(1348,17114644673),(1349,118761685508249),(1350,7600855791170697257094),(1351,193137991266184144307630505990),(1352,510088726951234443319551795358),(1353,140203236319399),(1354,106115422937242),(1355,463901000940683272),(1356,463901001410486308),(1357,100063477383175),(1358,463904850171019305),(1359,1040457422434017446),(1360,968375087236694169),(1361,508960089106333704),(1362,69821590910728049667899440),(1363,67627213692964),(1364,328785314464317460),(1365,66498963696978244131807372),(1366,12483649703),(1367,436884902143983641),(1368,8707786537483153735837),(1369,752166015869952070),(1370,8052280037359399938320097612021766),(1371,855785096552456355),(1372,855784545856987286),(1373,139653412757623),(1374,328785314934104084),(1375,3579051196402905620505),(1376,508967237810782253),(1377,968378385838825625),(1378,139642339205161),(1379,454914145604149268),(1380,454911396825079828),(1381,54431530385428),(1382,454910296172298260),(1383,3726679198787327729684),(1384,66498963696976594461687948),(1385,436884899660742676),(1387,486444290798067748),(1388,3579096243393221804052),(1389,972895730301067417),(1390,486445391383535689),(1391,14610298737421724516418),(1392,139650191532151),(1393,127558851551271),(1394,508960090381426720),(1395,508960089106317320),(1396,50583374045204),(1397,1349301263576909796441479993949771851439849476),(1398,1040435979876753577),(1399,1947311891813782304172406491709446),(1400,531485236082286662),(1401,14462598659850004201478),(1402,247711724743057416),(1403,436899746758762521),(1404,1582186420220897410657437207363590),(1405,7600927850414807957638),(1406,4353895526038982172710),(1408,391847256133091353),(1409,508967237542551600),(1410,91812442480648),(1411,20771479616322655426023469252228661254),(1412,67626139820052),(1413,118210990096521),(1414,563003285440184340),(1415,574474001664461016664517189785),(1417,391843405828882440),(1418,17047134308),(1419,454910296507842580),(1420,205521622862499596563317391364),(1421,17047134332),(1422,139650460000321),(1423,2080981),(1424,68726725247035),(1425,16711680064),(1426,17114292407),(1427,837765198806908986),(1428,1761415),(1429,75319298277412),(1430,508966138030923824),(1431,125352715067437),(1432,531472590490353686),(1433,67626139820100),(1434,62870636635070971071570060),(1435,140200685731974),(1436,65289927187904618030112904),(1437,1013428676904353937),(1438,6494033130150792765585),(1439,510089633645599152091604164742),(1440,7600927854262226182281),(1441,55617339931263982684496008),(1442,117659959255191),(1443,118761685459091),(1444,454910297178931221),(1445,423386197889835033),(1446,563009333559468052),(1447,50583374045252),(1448,680108418610380838),(1449,2292174757820739162940200003551238),(1450,106114684551231),(1451,6383294111765882896529),(1452,6789163018732611969033),(1453,9298226489421435977940),(1454,8560081976655522889765),(1455,508967237542289425),(1456,508966136890007597),(1457,119687825596956837415600194),(1458,5030515483991470279207996773105816),(1459,7969822190145161560087),(1460,869299743993495686),(1461,14631403655),(1462,972895730300870809),(1463,144294679113638350865364395617479913684996),(1464,138554371768541),(1465,614076596871770609739147509912),(1466,1582186419313723367543556622385158),(1467,972886381230612566),(1468,65289299845457331731734548),(1469,153826074712310752356334116195437035700228),(1470,17114316911),(1471,1148522366168072240),(1472,9408695223649988845616),(1473,3726656680788855390229),(1474,140203706032315),(1475,563017031214735452),(1476,65289410679062857581273236),(1477,539807145985702535554175017108),(1478,106115691372688),(1479,247722721268752392),(1480,12751929368),(1481,995408229403304106),(1482,104466155282579),(1483,6494033130149181694050),(1484,563017030879158357),(1485,1076425189040603174),(1486,18740379562070184911183897),(1487,6789181034780523896965),(1488,56221544649715656646959237),(1489,123314971882583162079371284),(1490,508966136889843753),(1491,1071984270166909129),(1492,531485236082286630),(1493,531476438915391558),(1494,131403183644834),(1495,2039932),(1496,414377899861377029),(1497,1582191373794258791633498526580740),(1498,815240603533221912),(1499,1148465737426681881),(1500,1556660),(1501,4169401049959085973529),(1502,562997787881611284),(1503,4169459609950059102241),(1504,1116978477548445755),(1505,1135009369000779805),(1506,1135009371148746817),(1507,46734680629268),(1508,11275305000),(1509,382836206641291283),(1510,544759510605740353169678114956),(1511,118761685434439),(1512,1026942225304035460),(1513,508960090515644448),(1514,8117382631936224231557),(1515,4169401049958951755801),(1516,9150400301163470823544),(1517,16980574328),(1518,1015928),(1519,14631403700),(1520,50583239335955),(1522,69823915659915026832359586),(1523,184668477859241989),(1524,12961311734124079252163651856108781572),(1525,328789163828871193),(1526,436871705521192977),(1527,747937150781231509090952775926875795875586614177655029766),(1528,2072696),(1529,463926291654434857),(1530,252563344724350988826827685894),(1532,8302025713055834161260),(1533,1582191373794627758048966672064521),(1534,123314344747336099095494722),(1535,463926292661215268),(1536,4169419077551936348201),(1537,1035932928931324066),(1538,436895898602283033),(1539,119860459126838),(1540,1008892082800304153),(1541,8302025713055834144816),(1542,7896035226495579521173),(1543,486444291670253609),(1544,2271892346101135253292025345753104),(1545,1677885447),(1546,104465885880343),(1547,62266800982128802745548934),(1548,14228635732),(1549,17113669695),(1551,8707854109071897624645),(1552,53332421550100),(1553,62129588445220),(1554,7822230220408129495172),(1555,136352395354232),(1556,106115221422129),(1557,68726725304412),(1558,508963388110790697),(1559,8707908163811694518445),(1560,828761848849531013),(1561,973055026759360682935169073188),(1562,121501739794452),(1563,454889953395154949),(1564,7971237063815741353522026153918470),(1565,302093036623936559932040830997),(1566,819722210310119483),(1567,17614096571487847502423012084151386128),(1568,1947304459941199242945950717706246),(1569,563009333827960900),(1570,310774765319299077),(1571,7969822190145161560073),(1572,125906564653101),(1573,52232909922324),(1574,427877700808679444),(1575,292768063391211537),(1576,19042611016973841802141704),(1577,97309530832932),(1578,5704802324),(1579,382851050518061076),(1580,168797668211071234014984479319514989953044),(1581,34231535849655853154745707970432180358),(1582,382819713698390024),(1583,508960090515742797),(1584,6510207008),(1585,59380406231075),(1586,11145265872909527110849665386693454350641667293188),(1587,118780098020886115820675078),(1588,508942496181854240),(1589,973046562987099060803037364230),(1590,1819515279467397166),(1591,7010586933132469133320),(1592,3800421139085892444185),(1593,7583948848),(1594,436899747496984607),(1595,2147688455),(1596,531481385576480803),(1597,436900847009046560),(1598,328785315336847385),(1599,508966138701799465),(1600,19647332181198188591652885),(1601,8264956587270854148140),(1602,2292179709278148300181285718179856),(1603,1040449724912951449),(1604,292756517445337105),(1605,6863004036023486423098),(1606,2150173129678439523142843855552528),(1607,1393944954803470532306562123364968728857985028),(1608,864785694038827049),(1609,1360499281025226840769628169463433708523732998),(1610,100067638714487),(1611,106115624075313),(1612,2072688),(1613,544987237797502998),(1614,1013430876867469472),(1615,14631403632),(1616,202684525636100104),(1617,16979787800),(1618,802215371406646180177395392537),(1619,14228095060),(1620,138553096503420),(1621,6174711875),(1622,120960977428637),(1623,4612122919273994133529),(1624,563017031214661709),(1625,563017031214604365),(1626,1260140483612286810789112826616193675690033156),(1627,36876332954686169194815514),(1628,105565263790144),(1629,1148524020201087126),(1630,118761684787223),(1631,160626238498434412714930163254036747386884),(1632,1148524020133961894),(1633,382823562593116179),(1634,8264956585624875040796),(1635,4353697344013394501654),(1636,436862909226819592),(1637,247724370938896392),(1638,4353927053985890820137),(1639,90712930852872),(1640,1765463836863447070),(1641,495452588020785193),(1642,436865108451442708),(1643,9297933700459605139497),(1644,26391030816776),(1645,138550612820068),(1646,59243748473242993550229637),(1647,120960977199261),(1648,53332622319625),(1649,436879402505281544),(1650,97314363261036),(1651,76770700660638330011238416),(1652,50583642480708),(1653,220690126978818056),(1654,12147621988),(1655,62129654865929),(1656,122105640140007374858846224),(1657,463904850439495721),(1658,125907504767117),(1659,207996898847158477818741964804),(1660,99516003680280),(1661,62266800995639601359200390),(1662,454910294360227845),(1664,7600927848764735201414),(1665,531481387455619119),(1666,7084364944564082810944),(1667,7969822189595405746312),(1668,140203706032303),(1669,2048768509300306193827614299308036),(1670,982950083301382103002163331078),(1671,815240603533221967),(1672,140203236270255),(1673,1040434329870999715),(1674,99516272115740),(1675,99517345857580),(1676,53331682893845),(1677,59380406312996),(1678,486444290798026772),(1679,531457195314110505),(1680,563009333223923732),(1681,9297974259800998035580),(1682,986377388634964054),(1684,7969822190145161576581),(1685,1040432681274597526),(1686,1071983719471456422),(1687,869299193969320086),(1688,486445391383207977),(1689,2039892),(1690,563012082741321764),(1692,510089633866964586225886011526),(1693,14315177848892199338000),(1694,68915450169053607925415964),(1695,1148522370128240802),(1696,1144013822497169554),(1697,563012083211083824),(1698,120409275457693),(1699,98967590248507),(1700,138550546104379),(1701,1040432681274646678),(1702,8560118007651766509701),(1703,1148519072331587753),(1704,864776898751234107),(1705,12349530247),(1706,140203169136814),(1707,17114644654),(1708,77076621928286873187491974),(1709,8412530538214551486492),(1710,101167352037535),(1711,4353895527688249614374),(1712,8117409651884117090444),(1713,62266801009150949997125766),(1714,842274297670394025),(1715,71334187360099641616343197),(1716,128107534688406),(1717,869297544769233062),(1718,17047437516),(1719,3579060193705750372372),(1720,4353873004192218964018),(1721,628940037776913479627451900052),(1722,6899875013320668119180),(1723,13540261456164526620678),(1724,8707655931444088512645),(1725,563003285440069652),(1726,8117553783565672751244),(1727,486444290798067732),(1728,7047448965910344532108),(1729,6494042138999314997388),(1730,140200686084266),(1731,101167216762901),(1732,55617265986636958722130005),(1733,55617265986636958722170965),(1734,100067705520182),(1735,454910294360268805),(1738,563012082606833700),(1739,99517077585960),(1740,12147687536),(1746,328789163828887577),(1747,6641512467009475428400),(1748,15952379012785535331404239574199746564),(1749,1135043460841013357),(1750,98967321321521),(1751,9297717495241696944160),(1753,16913178748),(1754,1745020),(1755,54429986775078)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c06081910139 0x1ab204ec12f002a 0x3594060418f8a32 0x108c6b143099aba) (w 0x1c444c3439d9486 0x324c35644238a1e 0x4d41cd448b8d5e 0x3ac1cd450f86fe)) (q (w 0x15a62b4855a8d47 0xc52378c2670f65 0x35e201bc269006e 0x92c3d946f384d2) (w 0xa141ca473d8202 0x24fe101872e91df 0x1c3a4c3c267061d 0x5241d449b58b9a))) (q (q (w 0x29363018240945f 0x315a52bc73500d1 0x1dcc1474ad5834e 0x2bfe10c84548ee7) (w 0x70a588c9df0735 0x96a5f1c127012a 0x1e9a3b6c0090eda 0x14740fc4bf78e5a)) (q (w 0x307606486b283f3 0x17c262bc46f098d 0x5aa272c5ef09ca 0x12342554cff8566) (w 0x349e33a8c0e8957 0x133269bc5bf1959 0x133603884830a4a 0xc345c9803d0389)))) (q (q (q (w 0xba42214d658136 0x27ba221c1df061a 0x274a6bcc36d0d16 0x108c06049d38846) (w 0x29be2118a6e8183 0x20251dc4231475 0x108c52040818846 0x29162118a449483)) (q (w 0x10f252fc42314bd 0x108c516443d8846 0x299e2118a66945b 0x253a00dc4230035) (w 0x108c548494f8846 0x2bee2118afa9523 0x4200cc4230031 0x108c60b40118846))) (q (q (w 0x316e2118c5a982f 0x291a468c42311a1 0x108c6804a478846 0x2cfe2118b3e9a03) (w 0x358a67dc42319f5 0x108c5464d638846 0x34e62118d38951b 0x289a6acc4231ab1)) (q (w 0x108c5a04a278846 0x4be211812e9683 0xc2204ec4230139 0x108c1ce43098846) (w 0x17cc2c885dc873b 0x3646117801c8847 0x268a6c9c1d502d5 0x157a4d1c9a115ba))))) (q (q (q (q (w 0x59a6cdc05100aa 0xa845054d9d8262 0x367e36d89b29417 0x70c0ee80d50459) (w 0x14c6b54da1837e 0x270a67dc3b519f6 0x2aec4e14da395c2 0x18f428686369577)) (q (w 0x36c63d68a6e8a1b 0x21ca6dcc07b0181 0x10f45204dbb8ce2 0x306c3594dbd9aa6) (w 0x30421e81549b7f 0xdb452c886482ab 0xee46de4a59973e 0x47408b88649b7b))) (q (q (w 0x370e10b81771b83 0x3026e2c5bf1951 0x47466e4dc7842e 0x372e33886129b93) (w 0x373611182110181 0x28e26e7c4f50ba5 0x12c3b94a39829a 0x37462e880108ee7)) (q (w 0xfa417481910181 0x2440e24dd387ce 0x282a6ebc5d11bab 0x9842204a0b802e) (w 0x2192220c3b10536 0x1f3a6ecc26104da 0x23046edc26304e2 0x377612582bf069a)))) (q (q (q (w 0x21926efc14914d1 0x2126f0c1190246 0x77c0bb8de38066 0x1b4c4e14de5816a) (w 0x1d1a6f4c8e31bcf 0x25e4470471b8e36 0x11d45c18ac68e8f 0x23141f788a09bd7)) (q (w 0x23841fe88a09bdb 0x335e66b889c9bdf 0xada6f8c0950fcd 0x93c3924df3869a) (w 0x13459888129beb 0x14145fa48138092 0x2fd608e87ee8a0b 0x37726fbcb9f0fdd))) (q (q (w 0xe3406080c300d2 0x47c6a9815d0862 0x5241d98d5d074a 0x1e9c39c8b1d108e) (w 0x2c345a784930056 0x14b459885a9093e 0x271436f89950b0e 0x1bbc311889f133e)) (q (w 0x1b6442381510262 0x10c64d58de911c6 0x23022c3c1311935 0x92c3e782711be6) (w 0x47c1d9838d1bbe 0x1b6444f89c5163a 0x10c4150827911c6 0xffc4e244319272)))))) (q (q (q (q (q (w 0x37ce43e8de98db2 0x10c649c843111c6 0xe940a886a70a19 0xecc218829b108e) (w 0x24400d443191c6 0x6545ab80c08a1b 0x13c6dc46a78026 0x170c2e88d6c96af)) (q (w 0x37462e18dd09b73 0xa9a6fcc20b0379 0xa9e1f383a50662 0x5442b9849b0ac5) (w 0x37ee12188468663 0xcc2601cc03108d 0x377c6ed43318862 0xff41c6891f1182))) (q (q (w 0x10c64e283b307e6 0x10c46edc3ff10f9 0x1b644e28b0d0202 0x238c198899f0a5a) (w 0x238c16389391356 0x10c61058dc68663 0x371e03c821702ed 0x371c0bb820b0181)) (q (w 0x22aa105c073023a 0xb326e3c11d022e 0xfc442d4ddf852e 0xd941b680c09bfb) (w 0x156212fc25f059a 0xe326ffc53501d6 0x4c45984e019a82 0x381606785f09c07)))) (q (q (q (w 0x5f40bd80db0101 0x1d7a704c1511c0f 0xfc44624e0b8bfe 0x37e60c88df89c1b) (w 0x464707c12308d9 0x54470485611a56 0x9e44234e118766 0x3856027817c9c27)) (q (w 0x385e08c814902f9 0x382456d8a291c1d 0x3722707c3b902a2 0x12162428dc984ea) (w 0x25ba70cc1490f9d 0x123c70dc511098a 0x4c40f385590be6 0x384a70ec17d0302))) (q (q (w 0x92c6ee82bb0292 0x384e08f83b3071a 0x2d3c2378e1d00ae 0x267c24e85a90a5a) (w 0x47c36c8e09138a 0x227c4dc83b31356 0x128470d449d9be6 0x79c2ac85f3091a)) (q (w 0x11bc0be81810262 0x15c7098dda9c37 0x2c345a781011c36 0x14b436c89c50b52) (w 0xecc24e8e11133e 0x24e4198889f11c6 0x28b41d2449d9356 0x85c0608297059a))))) (q (q (q (q (w 0x385c0c08d071a82 0x350608f83b9105e 0x50c08887490ea1 0x150c0eb80eb0056) (w 0x123c2ac85550a8a 0x110470c41438a5a 0x26e414d8309108e 0x1fc4b781430613)) (q (w 0x16a46a0807300f2 0x1b6470489c5133e 0xe3c0ae81a5023e 0x50e47183b9105e) (w 0xcc41dc8e171c01 0x1512220c8e3093a 0x267c29684410202 0x50c43e85ab1c1e))) (q (q (w 0xcc41dc8e171356 0x2d9a220c8e3093a 0x123c2a28b310202 0xc24543899f0a5a) (w 0x1e403f802f12de 0x21f42d5844100e6 0x12741dc88e30286 0xbe4d5882f0662)) (q (w 0x26520a1c52f0bb9 0x12e424d402f805e 0xbe58f802e8613 0xcc645c84751159) (w 0x14c41cc80eb0a89 0x1106655871f1022 0x6f402185951b9d 0x33f224ec095038a)))) (q (q (q (w 0x1cac39a80690042 0xafc0f882030502 0x185a25cc44f056e 0xc5c152459588fa) (w 0xe6409f89de950f 0x32c7024b67872e 0x1d86066876099fb 0x18e431a82430671)) (q (w 0x2d3c275861a8673 0x1d340884d4188f6 0x95c2988dcf8e4e 0x37ac5638543049e) (w 0x2fdc2494ac788ea 0x38060a58a6897ef 0x3816024804b0729 0x1c9249fc1f1127d))) (q (q (w 0xa146af4e0f86fa 0x380608b8e009c23 0xe5a242c0750909 0x8c0344e13864a) (w 0x165612b85949c2f 0x10626580410991 0x2ea2264c2631479 0x32f44f944cb850a)) (q (w 0x30c251ec2850c5e 0x78c0d04c318246 0x386603a8042997b 0x386e29685310289) (w 0x277a70ec4750951 0xfcc4524e1f86fe 0x32f41f64e21917e 0x123c47a4cbd87ce))))))) (q (q (q (q (q (q (w 0x388e1b28d7491eb 0x80c22780cf0be5 0x150c23e8dce9c4b 0x389e364837d0a8a) (w 0x2d8633a851916c1 0xe32714c26713cd 0x4041c64e2b84ce 0x38be7158a609c5b)) (q (w 0xffc717811f10e1 0x124a717c3c31352 0x1a243874e318f42 0x120e24180429c67) (w 0x1f3a718ce311661 0x1b2a71ac1190246 0x38de63186030e0a 0x1ccc57980691995))) (q (q (w 0x7c412b824f0882 0x110622784b91c4a 0x2d5c13880950905 0x66417487cf1ada) (w 0xfa41f38b950322 0x3fa25cc12f023e 0x3a40ca8e2713ba 0x254221849c93bb)) (q (w 0x27743e7827100ea 0x12e42058441067e 0x2b1c08f812f12de 0x247c2d4815d10fa) (w 0x238c36e89b307e6 0x27144ca83fd1182 0x24e401789010582 0x20b44af89851356)))) (q (q (q (w 0xb0449c89c507fe 0x21f471488c0805f 0x11061e183ff07fa 0x227a221c671137d) (w 0x2714471802f0882 0xbe58f89390582 0x12760b68b59089d 0x12e62d385170be5)) (q (w 0xd824eec47b0a95 0x170c6be477f8efe 0x14bc298818c963f 0x332e02d816c96b3) (w 0x1cc26bec51716f5 0x1ce43dd4e278e3a 0x129c290806b0f77 0x17cc0b680c9178e))) (q (q (w 0x170c6564e398a96 0x9e0138e389c77 0xb0a71ec28b11b5 0x204433d4e3f8f1a) (w 0x5b4012854a9c83 0x39161ae844e9c87 0x4bc08d81270f99 0x72723c85710fe)) (q (w 0xb641f14e49824e 0x46c09384609c97 0x46c7244e4d90c6 0x316662c8b089c93) (w 0x222a727c33513c9 0x4bc5ec4e51824e 0x332e0868cca97b3 0x21cc45c812f1a79))))) (q (q (q (q (w 0x51e02481469a7b 0x394e45e8bd910f1 0x21ea01dc03b08d5 0x33fc1ca446b9ca2) (w 0x39560988a689ca3 0x10a72bc1fd15e5 0x13740d04e5989ee 0xfa41f3814d048e)) (q (w 0x47c09183a7074a 0xe8e50383a3071a 0x21fc13882630f99 0x984136869e9cb7) (w 0x21da72dce5b04ce 0x376444d4e5d8cf2 0x119423486289bb3 0x21cc71488b89cbf))) (q (q (w 0x398e130888a9cc3 0x3996138826310c9 0x2b025fac11717e9 0x172c0e24e6786a6) (w 0x39ae08d865e9cd3 0x39b62df85cb0031 0x2bba737c08f1475 0x6fa577c06100ce)) (q (w 0x1fba738c1951cda 0x7140df8095032a 0x2f1c5774e73825e 0x702577c04702ca) (w 0x11a43094e7593a6 0x25400e4e7788c6 0x39e60df81c5032a 0x11ae43d811b08d5)))) (q (q (q (w 0x6f21ecc1ed07b1 0x26c00c4e7b87ca 0x1b40734e7d9ac2 0x3a064ef82ba9cff) (w 0xd1c7408df507b1 0x7b40fe89df057a 0x37d62e48e3287b3 0x38ce03487bb0a3d)) (q (w 0x395a347c2f30d1d 0x1dc41464e5783da 0x13443018db70f62 0x2b8c2ac47718c26) (w 0x2b8e296813b072a 0x184c082810d1a15 0x2f7a740c4751a3a 0x65c5c54e838d0e))) (q (q (w 0x3a161ff88769717 0x3a1e2d9867d0e15 0x2192744c6dd11bd 0x5aa745c1c5012a) (w 0x4bc73c4c15982a 0x31663608c589cf3 0x3a361d18a071cb5 0x3a3e1e186dd1cc1)) (q (w 0x38aa714c3c31c51 0x356a748c8bd1ca6 0xec41c686dd156e 0x2547344e9384ce) (w 0x7f47224e69980e 0x31346258c3e9c8b 0x48c08c888a9d2b 0x99c1e18d13071a)))))) (q (q (q (q (q (w 0x42c0b34e97917e 0x20441cc4e9983ea 0x1fa41ac82bc9d37 0x1522023c0470096) (w 0x1aac25745498d8a 0x3a7630184750c26 0x279a74fc6d511b1 0x47c5fa4ea1877e)) (q (w 0x357e3748d5e97eb 0x281a282c04d0a09 0x15cc5874a078766 0x97e00a825e961f) (w 0x82a708c6ed1c21 0xf0c730420b8016 0xe8e1d983a29cc3 0xb6a002c2ad0009))) (q (q (w 0x4bc6b942db8dfa 0x37960f28de49ae7 0x1d82685c4691a15 0x1ba447a47618a06) (w 0xc0e05a83028dd3 0x62247ac6ed16cd 0x13c438741898d76 0x19145874b6789de)) (q (w 0x132e37584ca961f 0x28f216dc66905b5 0x136c1814a3d8dd6 0x62629681888607) (w 0x235446d8a831199 0x3a8e36c88c29507 0x3a2a752c52f0b25 0x1b6446c4e8b9b82)))) (q (q (q (w 0x29a2754c6d51d4f 0x16cc740415382a6 0xea2755c671139e 0x15ac24d42438486) (w 0x3abe2b58a349d5b 0x2bb26a5c3b11a95 0x19f43094aed8762 0x1dde3bb87d89d63)) (q (w 0x18b2759c0c5057d 0x398a025c04d0096 0x348c45f4e6384da 0x3ade1fe88a29d6b) (w 0x2cf275cc6050c51 0x39d273dc08f1cf6 0x31bc0b44e758136 0x1a0c33782c298df))) (q (q (w 0x1a0e1bd8b008cdf 0x17c2079c0f302cd 0x22ea69dc4e51a76 0xe5275dc01d04c6) (w 0xa4c43246278c4e 0xa2c1448a4e9d7b 0x2b0a75fc3970732 0x1a415f4ac38766)) (q (w 0x4c00588409d83 0x33a62d08ce89d87 0x3b1646d849711a9 0xea763c12f1145) (w 0xfcc442403b89f2 0x298a764c89d09f3 0x38867108a6387fa 0x39c2765c3ff11c1))))) (q (q (q (q (w 0x4c08d8d611cde 0x39be1928e569ac3 0x342c30b8c8f0c25 0x1c246bf4c8f99d2) (w 0x22e419888ad0a96 0x3b3615a816a9ce3 0x1202767cd0b0c2d 0x39cc4504ed1804a)) (q (w 0x21e276ac85b1da7 0x1b4c41388bd1ba6 0x3b5e36983d49ba7 0x1bc18284f712fd) (w 0x35141f3886513de 0xdb45ca8387025e 0x374c74888bd10f2 0x4bc7244dd38da6))) (q (q (w 0x374c3698e529d23 0x1be42d08ea49ba7 0x3a965be86609ca7 0x379a69fcd3f07cd) (w 0x26c5ea4ed98e2a 0x39a44064bd58b96 0x1fdc4e988f70cbe 0x35b44e98bd49cd3)) (q (w 0xba46a28b950f9e 0x26ac460887d14e2 0x102c1f38a09105e 0x1c625eac3fd07fe) (w 0x1c7a76dc3e7066a 0x390e6338bcb1c86 0x120a76bced70719 0x26fc572896f00e2)))) (q (q (q (w 0x304093809504e2 0x2e540c887cf1ada 0x21f453882e91a8a 0xf9c504882f1182) (w 0xffc224840b07d2 0x120e5ea85a907fa 0x274c06085cb1ba9 0x2eaa5eac2ed0036)) (q (w 0xfcc48d4bab8dca 0x15c26289089bab 0x5ac23784a1091a 0x14b409d8b4f139a) (w 0x14e40ae85891222 0x2c72250c5110dde 0x39a241c4831412 0xfc01884ff0602))) (q (q (w 0x1fbc2e585271ce6 0x2e546a289d317be 0x2994537812f011e 0x25e46f7895510b6) (w 0xfe3f9870107fe 0x2ac20b9c1cd02e5 0xeec54882691cb2 0x2542180c08f00de)) (q (w 0xeec54886f309e2 0x282447143bb8126 0x80463b44838906 0x8046304a91902e) (w 0xd3475a4ab192ea 0x11141ea889d071a 0x1b043628c92963b 0x2f4c4fb80250a8e)))))))) (q (q (q (q (q (q (q (w 0x5b462a85dd0be2 0x31863a087c71842 0xb845e9800300d5 0x5b46108c610bba) (w 0x1d043e3872b0e6a 0x26a2001c0b10ef6 0xada170c87b0b96 0x14bc2a24c9384aa)) (q (w 0x3b7619a86a49cb3 0x3b7e0b1815f18dd 0x1ad2770c40d11fd 0xbec15b4ee38a22) (w 0x2b441d64ee58d5e 0x2b465ef8aad0136 0x70c0ed80e10459 0x1a2404d81c50622))) (q (q (w 0x14742f941db8ba2 0x42c2d58ae8845b 0xeec0d783009dcf 0xeee16089c48603) (w 0x315a241ca090906 0x39b40e04c5780ae 0x2cee4e98b3a9dd3 0x136c2e580911799)) (q (w 0x30e66338c38979b 0x3582775c4350749 0x387a6b0c1951cda 0x2c044e4839512e6) (w 0x17475f4e1f8276 0x77c21f4eed80c6 0x276c278850a9ddf 0x170c5ef4ef18bf2)))) (q (q (q (w 0x32747784ef38ba2 0xcec21f4c9d8e2a 0x32740ef87111de3 0x169c4ee41df8e2a) (w 0x1bf437f8c5893bb 0x158c0988e9898b3 0x3bb6776816c993b 0x3274756cead0ab9)) (q (w 0x3bb63738eec993b 0x2ef2756cead0ac5 0x124c5984ef58216 0x2b7c09b8ef78f46) (w 0x1b644ce41379a16 0x336c4704ef991aa 0x236a77dcea919b7 0x26ba46dc9b70db2))) (q (q (w 0x1a9277ec6d30dba 0x9a402146a58c46 0x16646904eff80de 0x3c0e1a589f69e03) (w 0x2b92782caa70e15 0x39d2783c5a90402 0x39b45ca8019086e 0x172c2fc4e6d832a)) (q (w 0x274c18a868b09e2 0x39d613480951c46 0xc541f28b710385 0x3c26047836d167a) (w 0x1b741338dd314be 0xff445e8bd9104e 0xffc43c83f31236 0x3b626e9c6d317ba))))) (q (q (q (q (w 0x31a44dd4ed9886a 0x39946b089a70402 0x5746e9889b1dae 0x246c76c8bd90906) (w 0xff443c88bd07e6 0x1b4c2228bdd07fe 0x10e4736815697b3 0x15b438a8d370aba)) (q (w 0x233446e8f0711ae 0x237c6f7874702ba 0x2f64765885b0fe6 0x2f7c26680c09ba7) (w 0xfa43f782e90322 0x1fcc5ca83e71a8a 0x274c2fd44cd825e 0x3c2e2b88b3a9db3))) (q (q (w 0x2cf41688a850f91 0x355a542c07d06da 0x1f45428041092e 0x15c4266843714be) (w 0x1fcc29c8dd30c96 0x37bc3a38ecb10b6 0x2a165ec88df0d9e 0xfa43f7830117bd)) (q (w 0x29bc5368b951a8a 0x1fcc46f8a85086a 0x1d1c765885b025e 0x3b62180cbd91bde) (w 0x1ad446b85110ada 0x23746d686710f2a 0x1fcc4668715086e 0x190c6aa4a6d91b2)))) (q (q (q (w 0x13361f384cd05d2 0x3c2c46b8dad1b4d 0x15c4266843714be 0x1d1c241815d14da) (w 0x3b2c42d87f31bde 0x2f6446f83010d9e 0x25440d78efe8603 0xdb437984f109ee)) (q (w 0x2f7c0c880950182 0x35141f487ef05d2 0x4bc3f98b9507ce 0x1fbc0ca8ee8899b) (w 0x4bc3f989d31cea 0x190c78388d68c87 0x237c36788cd11ba 0x297c1b6808f086e))) (q (q (w 0x1fcc765885b099a 0x29b65ec8def0e8e 0x3a6c5718e3d15e5 0x2ba42ec810d072a) (w 0x190c46b85a91196 0x1bb409d8a6d0c96 0x233c3f884831186 0x235446f86cf1192)) (q (w 0x23c06184370602 0x216c2668a5f06da 0x37bc3a387f31d96 0x1d1c266843517b2) (w 0x2f64765885b1bde 0x4341ec816a8c87 0x19c23a8547020a 0x232446787f1119a)))))) (q (q (q (q (q (w 0x2354461813b0a5a 0x1fcc2bf8b3a87b3 0x192c6d388d68c97 0x36b438a843714be) (w 0x1d1c241815d07b2 0x2364765885b0fe6 0x190c59288810d9e 0x2f643a388df0602)) (q (w 0x158a180cbf117ba 0x246a1ecc55d0962 0xff434f464387de 0x2c00a882b0c97) (w 0xff445a4a6d8026 0x10dc76d4a85933a 0x192e325846a95c7 0xab473183fd1cb5))) (q (q (w 0x46c00d864a9677 0x293a5ecc1a5024e 0x151c01288bf0686 0x2b4c0b68b0d18aa) (w 0x8042418ab1089e 0x3adc47f4d5594c2 0x70c06a81be9aaf 0xfb421b82ee9ba7)) (q (w 0x2f7a71ec195172a 0x2541b689510a4e 0x254452f84cc92a3 0x2541348e2313a6) (w 0x4bc3f98e6d0fde 0x31a463f8e5692a3 0x168438482c311ba 0xdf42a284e70e5a)))) (q (q (q (w 0x19ec58c8e4106fe 0x120c46186e71912 0x322646488cf0fe2 0x322201fc435007d) (w 0x39ca644c01f0202 0xba44e98bdf0b96 0x1aac71c4e738fe6 0x152c690816d004a)) (q (w 0xd8273ac5a90be6 0x1b0c3c08b990d56 0xe541cc8e9b0632 0x13dc34543618dce) (w 0x3bfc6a686f30c3a 0xd840988a690fde 0x17cc73a8101021a 0x30c1b6808f1b4e))) (q (q (w 0x10d452f83d11186 0x1bbc241844502ba 0xbcc46487f30fe2 0x8041808def025e) (w 0x133415688e10b52 0x2372266c8d71bde 0x347230ec88118d2 0x22ec27f867108de)) (q (w 0x6dc0da85230d1a 0x4046a283e90036 0x113464244ff9172 0x232c0b38395189a) (w 0x17f42b58a850276 0x19c469085990b66 0x274c06185291176 0x127c27f843714be))))) (q (q (q (q (w 0x120c1fe8e711172 0x13fe0808a6d0bc2 0x158c38c86311d59 0x28843468c1e8a47) (w 0x149c16985231df2 0x6dc0da8a010182 0x91c176801b0322 0x5741f38d4507d2)) (q (w 0x355c27f810114da 0xa5454088da85a7 0x113c24e82f705f2 0x19d46bf45238906) (w 0x15ac4b689bd0a4f 0x19d4642468d8aba 0x2b244de84e7072a 0x1a3477c852d0276))) (q (q (w 0x30c29181ed089a 0xb4c21c8a5f02ae 0x57427f88bf1362 0x355c53685e10906) (w 0xe24093864b0202 0xb4e59d86dd034a 0x13fe34f83fd1115 0x121c5a783d91169)) (q (w 0x10c2cc85cb08de 0x55c045806f038a 0xff469f843914be 0x2b8c4e986dd0a72) (w 0x2d3c1ec8ef88a47 0x16642e5846f090e 0x22c03781c50086 0x34fc21c8a5f02ae)))) (q (q (q (w 0x1b7429c84ff0a46 0x2cec5368ae313a6 0xf9c6a28bd48a47 0x2f5414a82488c97) (w 0x374a346cd371d5a 0x9241f28bd50b7e 0x2a1409d839504f2 0x2d40ab864b0d1a)) (q (w 0x2cec1698523013a 0x2b8c4e9848302ba 0x38f204eca6d1aae 0x34fa04ec09d002e) (w 0x2741d88435156e 0x13646bc84de813b 0xdb459e42d3825e 0x1eda169c0c105a6))) (q (q (w 0x11f428f83971022 0x1ad42d984df990a 0x19c46908d7f1a3a 0xcfc0f681fd1c92) (w 0x13c02982cd093a 0x1c5421b843905a6 0x393432f87970dce 0xe240938d5b08d6)) (q (w 0x69418084830202 0x358409785e10dba 0xdb473d42d384ce 0x2daa291c0c113a6) (w 0x20140e1809b195a 0x29d403541c387ca 0x395c0b3816b021a 0xdf41458c390e66))))))) (q (q (q (q (q (q (w 0x4ec5808c71072a 0x1f7475687df0a5a 0xb2452d464b8906 0x2f2c325863916d6) (w 0x70c1f681830332 0x14c02a881d0fee 0x2c022880b1006 0x10dc21c81570a46)) (q (w 0x574169838d0e2a 0x358409782ad0dba 0x276592809d04ce 0x70e0e08cad0a19) (w 0xb262e585bf17b1 0x158a0e1c3e50385 0xe5409d8a851526 0x70c12482790552))) (q (q (w 0x46c27f81570592 0x355c241838b024e 0x297c21c8ae313a6 0x70e536815d0e2a) (w 0x3204198833f12b9 0x22bc58c85450a86 0xb26061848310fe 0x227458c8c810a89)) (q (w 0xb241fe8981163a 0xe401981c50b32 0x355c241800d003e 0xf541c6824b0186) (w 0x360ae86ef088a 0x6a01cc50d0389 0xfb40cc80390b96 0xe340068277048a)))) (q (q (q (w 0x274c38a8a5f0386 0x11140ae83d515c6 0x27436e83010dde 0x2762006cb2514da) (w 0xdf42d087091d4a 0x151427386c30d8e 0x363c6278b190cf6 0x343c72687971796)) (q (w 0x49c2358e471a7a 0x1b740d284830202 0xc0437383e705b2 0x346c338801c8073) (w 0x70e6c78c4f0cf6 0x348c3ea87c108c2 0x3b5c12582711cb6 0xba473486e70072))) (q (q (w 0xfa41f38d450306 0xc04241844502ba 0xbcc2f086dd034a 0x176a01ccd61025e) (w 0x158c3ef4277989a 0x1f0c2d082771196 0x313c58c8e410a8a 0x1e5c23686e71b1e)) (q (w 0x391c69e8d0f1c9a 0x404093865f08d6 0x1b740d283010906 0x1b9c0e142778bc2) (w 0x20343ea87c108c2 0x92c1388e5b1a46 0x10e40ab82771dae 0x120c222815d0072))))) (q (q (q (q (w 0x4bc17986dd0602 0x2740068b251ac2 0x37ac1a58520801b 0xd843db876d149e) (w 0x22e42f98e43021a 0xff42d48e751152 0x2f2c1008483089e 0x22fc1a989bc8073)) (q (w 0x13840618039013b 0x8bc176801b0182 0xfa40c181911a7e 0x29b436e83e71a8a) (w 0x120c2278ab11522 0xc040068a610402 0xf642c64039855a 0x16a45a78a850aba))) (q (q (w 0xc04377853902ba 0x32fa0e1c46f14c2 0xd0c30c86c70c06 0x22fc4d882f705f2) (w 0x10c23781c312b6 0x7c093808b00de 0x57459d815709fe 0x113c55886e70dba)) (q (w 0x298410084831aae 0xfb2037c0c30602 0x1be037819505de 0x37ac05686c9072d) (w 0x1db43db834b0632 0x4346338361149e 0x22a445c85f317c2 0x1b9c1fe85a91cea)))) (q (q (q (w 0x2741008483089e 0x297c061806f045e 0xab401c84370872 0x2ac45488a6d0dba) (w 0x8042418d57089e 0xe6180800d14c2 0xe5c1598e751139 0x30c0b68d550d92)) (q (w 0xbb41c680c10202 0x64469f822f048a 0x1b9c53683e707d2 0x29841008483089e) (w 0x11d4056406f8602 0x390458c87b70a86 0x22a445c8c691996 0x120c1fe85a910fe))) (q (q (w 0x30c66b86e70402 0xe41ea806f14be 0x8045488ab1089e 0x5745308a6d1aae) (w 0x1b743778483088a 0x113a01cc301001a 0x40466282011cea 0x2dc46e9406f8906)) (q (w 0x27678480c08117 0x70e21c84371032 0x154122c5631029 0x13742378efe84ef) (w 0x3fc3608b5b0a86 0x198c1f28b991ba6 0x30404789ef167a 0xd84098813b04ee)))))) (q (q (q (q (q (w 0x17cc19f8e75021a 0x16a42278e251956 0x2a4403781c30402 0x1b740d284830a72) (w 0xab409782f30602 0x70e21c843704ce 0xf9404581a51cd5 0x3041b689ef167a)) (q (w 0x4bc36e81c30fee 0x22e21c843704ce 0x22c415846b0139 0x99c38a84370872) (w 0x4bc00686dd034a 0x332c58c408b8072 0x391c5868bed0402 0x2762418101198a))) (q (q (w 0xe540f38cff089d 0x22544558e550d4e 0x387c3ef41c3825e 0x396c2368ccb0ac6) (w 0x804241815d02ae 0x43415983608593 0x4c41ca8ad302d6 0x17cc164819501fe)) (q (w 0x16a42278cab1c4a 0x3b5c13881c30402 0x5745488ab1013a 0xbcc0d28483088a) (w 0x31a447d409d825e 0x27447b88830402 0x120c38a84370872 0x383c33d409d8602)))) (q (q (q (w 0x348c6c780e9189e 0x11ac37387871dae 0x23fc44e89b1080e 0x2744c0895b1052) (w 0xe4179812f0116 0x694241844502ba 0xc0400686dd07ae 0x187c021400d964a)) (q (w 0xc341898a5f01ba 0x322413a8e7307ce 0x25443f78881012a 0x1fcc01f8d371cda) (w 0x4bc37785390dc2 0xc0400688e11bde 0x187400684cd0073 0x3401c88d70402))) (q (q (w 0x313c33d400d8906 0x1db468d40398906 0x3a74484403f86fa 0x5845278917143e) (w 0xe6475f891104f2 0x19c401f8b01072e 0x1fe42418e450696 0x1b9c1f9890b120a)) (q (w 0x43408282ad0602 0x2e8419a830c8117 0x15ac2ae409d812a 0x9409c89f68387) (w 0x35fc68e816702da 0x39141a586710116 0xbcc36e89151232 0x120c22782ad1216))))) (q (q (q (q (w 0x2e82045c3f311ca 0x137a159c0951b02 0x1b9c6bf8d1d178e 0xfc1cc42c98d6a) (w 0xb24082810d02be 0x1b7448a89190ce2 0x1b9c48287f905e6 0x113447285e1055a)) (q (w 0x120c04581ed03fa 0xb42045c3f30602 0x12dc48b82d39566 0x16342468497096a) (w 0x1b7448a855d0ac6 0x128408683610262 0x38942f9833f1cea 0x244c10085a9089e))) (q (q (w 0x57415682670116 0xbcc37784830a72 0x239437389050ff2 0x2462045c30107e6) (w 0x57c2a242f998d2 0x144ef8599072a 0x14e40ae81e703da 0xdfc2418c4f1632)) (q (w 0x363c17c86e70072 0x22c44286dd122a 0xfcc47289051216 0x18a2045c3010906) (w 0x3bb401284911596 0x319c392828d02da 0xe6409a83971602 0x2fba198c7a30dce)))) (q (q (q (w 0x1a4c31286cb0a5e 0x319c146833118b2 0xdec1cc8135072e 0x2c43ba872b15e6) (w 0x1852146c6e70f3e 0xa34355823b0462 0x25b472284750952 0x158c757848d137a)) (q (w 0x113c18c8efb1d5a 0x256c4c082f3034a 0xe5c15685e11052 0x267437383990262) (w 0x23fc48e837b1602 0x388404584830602 0x12aa11dc00d0e8e 0xa3677d856308ea))) (q (q (w 0x58c14681c312d9 0xe644ce81310476 0xc0437384831602 0x22c48e88ff06f6) (w 0x8ee00687471c42 0x6142cc8c450a95 0x16c0b681e7089a 0x14e40ae8039021a)) (q (w 0xc04373895b1302 0x227448e88ff06f6 0x1d1c710808b0476 0x1bf41f1423b801a) (w 0x1d643d88239031a 0x4343e287c30e4a 0x169c2cd816d0bba 0x113c7128a7519fa))))))))) (q (q (q (q (q (q (q (q (w 0xcc20c6c2010906 0x318450682df0cba 0x1cac5798b011842 0xc643cf80b10eea) (w 0x12e4373837b072e 0xacc04e8712851b 0x30cc37f83e2813b 0x222c07f8efb0306)) (q (w 0x8bc11c8231013a 0x1dfc146810118ce 0x256c17982ad04ce 0xcfc1cc81311352) (w 0x20a44c0879f15e6 0x24741bd83970632 0x332c01c409d8dce 0x4d40c6809d113a))) (q (q (w 0x2c041cb8399089e 0x8ec4d482010f3e 0x247447f86e706f6 0x22c4c0895b1052) (w 0x1d1c0d283010906 0x1272045c00d1c42 0xe340808c8b0526 0x27624182670762)) (q (w 0x6361f9848305f1 0x120c04e82f91109 0xfcc3a3808b1c42 0x15c0b4409d801a) (w 0x28a46ae813104be 0xe340808c8b0526 0x1211cc2670762 0x57404e81e7120e)))) (q (q (q (w 0x8e444281a50a72 0xc043a38e210116 0x63204ec3f3001a 0x8fc0a3418d8402) (w 0x175c33587b0828f 0x11ec392873b18c6 0x150c3dc87b70f6a 0xad40338b49015a)) (q (w 0x120c1008c69195e 0x8ee1a385a917c2 0x221404e818d1225 0x22c71083f30472) (w 0x279204ec00d0e8e 0x2f34047836d0d16 0xa4c4be8d5d02aa 0x353c1c689d308d6))) (q (q (w 0x57413383b10dba 0x1d1c0458e21034a 0x63604e882b001a 0x79c0c285cb1b89) (w 0x63444e89bd18d2 0x274241853902ba 0x36745144185801a 0xec41c6810108d6)) (q (w 0x1504767418d84ce 0x227211cc5a70b36 0x8040c682b39b5e 0x69424181851352) (w 0x2743a3808b1c42 0x3abc433400d801a 0x27632082d08117 0x3afc439827910ea))))) (q (q (q (q (w 0x27dc4088d7f072e 0x15c15686e710c6 0x6163f2886915e6 0x61402e81c310cd) (w 0x14ac0c58e53160e 0xd2c3a087c70eba 0x4d409d886f10ee 0x59c53a81310272)) (q (w 0x21a43f2886302da 0x120c227833f0bc2 0x22a0c2c30107fe 0x58452788751d3a) (w 0xe6475f886f0262 0xd2c338803f1602 0x1b74439887706ba 0x113c0c28105021a))) (q (q (w 0x1f9443183d70906 0xab418086e710d2 0x216c1fe885904ce 0x1b746dd408b87fe) (w 0x6141648d14830b 0xc043f288630906 0x7b41ff885b0bc2 0x22c43b844d03fa)) (q (w 0xfa0c5c3ff10ba 0xe6443988770ce2 0x414086815f0dba 0x120c156808b0316) (w 0xff442d87e510c6 0xc041ff885d0dce 0xd1c5278e50807f 0x2e72045cc4f089e)))) (q (q (q (w 0x22c0f6844d13be 0x363c01c837f06fa 0x215c36e8c4f10e6 0x1b9c43488630906) (w 0xb4c43a418b90ba 0x16345858a6b1ad2 0x21bc2b1855d091a 0xd8443981310276)) (q (w 0x38942f9810d0dba 0x113c2d4833f1cea 0x99c01f8c0910e2 0x2174373818b055a) (w 0x1bbc241853902ba 0x216442d87e510c6 0xfe18083ff07fa 0x1b8c2ff8b9b0911))) (q (q (w 0x3a4c1d2887504f2 0x62e21a83b115da 0x19c433b8ca50a95 0x2bbc3cd86b50e12) (w 0x6360f683591cae 0x1ad42d985a11919 0x21cc3388d2118fe 0x31bc554818d0dba)) (q (w 0x313c43487e510c6 0x21dc63483591dbe 0x21640c588570906 0xc041ff843507fa) (w 0x2bcc19286ae831b 0x33644398c670ce2 0x6340b286dd057a 0x21dc634835903da)))))) (q (q (q (q (q (w 0x21a43f288630bc2 0x21640c58857189e 0x120c18083ff07fa 0x30246348876831b) (w 0xfc0c58857031a 0xffc1fe885b10b2 0x26f401fc3010906 0x2744db418b801a)) (q (w 0x20441cb8ebf04f2 0x276414895b1302 0x1744b68eaf1939 0x8c458b89b080bb) (w 0x1c7c4fb809d072e 0x2bcc4ce805d1022 0x4e409a813b00ae 0x5b419f834b0262))) (q (q (w 0x62c722844f1d32 0x20a44ad89810906 0x23fc373810b03ea 0x22fc13382ad0602) (w 0xfc470887b07f6 0x3c0c71c405d801a 0x17cc09c8025094e 0x3a640b68a1d1c4a)) (q (w 0x1744d485ab089e 0x7d44c08483055a 0xfc47f887b0216 0x7d424182b3001a) (w 0x2c94006803f10f6 0xffc1f9885e807f 0x3401f8bc500bb 0xfe1be8d0c801b)))) (q (q (q (w 0x237404ec6d90019 0xe6401f8ad28317 0x1e243a081391986 0x232446b84070f0e) (w 0x1b9c2418c770e02 0x34dc5ef403f9562 0xf5c006803f1bea 0x22844618301034a)) (q (w 0x62c72283530696 0x63604e8483089e 0x57c1ca8e9b1cdd 0x39dc35782c9021a) (w 0x1b9c7028efb18e6 0x7f40f684831186 0x198c46e844d0402 0x3436c8701136a))) (q (q (w 0x1b6446b818d0602 0x636006818d0402 0x59c09c813b0005 0x120c6348a911562) (w 0x216a001c35d0696 0x7b645081c387f6 0x158c319863105a9 0x15c46a8ead0e22)) (q (w 0x230c44081310276 0x216c0858e9902da 0x62c634844f067e 0x2741e8818d0906) (w 0xc04377844502ba 0x70c01f885c83fb 0x120c227834b1c8a 0x230c00188d68567))))) (q (q (q (q (w 0x62c22782b30216 0x120c04e81c303fa 0x6341eb800d0602 0x70e36c885a8007) (w 0x340c6800303ea 0x1bfc0034003964a 0x23520c6cc331692 0x120c46288c30d06)) (q (w 0x17340ef870e83eb 0xbcc01f88e483bf 0x113c1a58e451bda 0x63446c403f8906) (w 0x2bcc52782310daa 0x1e7c1cc8397021a 0x235c14686e706f6 0xfc46788c91186))) (q (q (w 0x31dc1a581f503be 0x62c634844f1c8a 0x341808483088a 0xfe001809d034a) (w 0x8040fa81df11ad 0x34222809d007e 0x274c5fc403f8006 0x1c54388843b0d22)) (q (w 0x173438786630fe6 0xe0411981d0831b 0x4cc38f8c331746 0x1ac4fb87330e72) (w 0x59c0b68d1d004a 0x122c37e8a0c83bf 0x1ac37e8e2683eb 0x8fc0e9816b07c6)))) (q (q (q (w 0xe0411986a903ea 0x15043b685ef0be6 0x43468586130c2a 0x2f7c2c781df020a) (w 0x233c3f882f30cc6 0xeb20e9c4b91192 0x359a0fac2970876 0x77a0fecbdf0d12)) (q (w 0x30842f88bd30d56 0x199474081de8463 0x31a461082311d2a 0x113c1a584b91c8a) (w 0x2b440ed41df8906 0x76e0fe8bdf0876 0x7f64f2808f0181 0x1c64692833514b9))) (q (q (w 0x36840ac81970a9e 0x7f414b843b03ea 0x3a040e941598de6 0x163c66f81590cc6) (w 0x1fc40ae81db09b6 0x12e446488cf0fe6 0x235c19f86d511b2 0x23640ef81011de6)) (q (w 0x113c722834b0daa 0x1fc446788c911ae 0x31a4440818d118a 0x3424184450316) (w 0xc04e8ded007e 0x11340f38c0a807f 0x173446e870f0cc6 0x27401f820111ae))))))) (q (q (q (q (q (q (w 0x383442d400d801a 0xe001800d013a 0x172c6b6400d9bce 0xfe0de8d730332) (w 0x49c76b8e2313a6 0x35843e78271012a 0x337204ec12f105e 0x16343e784b1096e)) (q (w 0x267c2ae8a690ac6 0x4341b081310276 0x227c0378e7504ce 0x6944af882d0a72) (w 0x17cc227812f0dde 0x120c2d48e250402 0xff4460809d1356 0xc480815d088a))) (q (q (w 0xdf401c406f801a 0x8040378ccb0116 0x24046d1809d1356 0x2614241844502ba) (w 0x230400686ef12be 0xfa006c00307fa 0x2540938a6f043e 0x4bc4178d610f9e)) (q (w 0x49c08d87ce8073 0x1be1d88e2a807f 0x1b0463387b70159 0x34843858c630e42) (w 0x16a4001895f105a 0x22e241820118d2 0x141c11d814702d5 0x22c335867d1d2a)))) (q (q (q (w 0x313c5f08caf068e 0x1bc44f8d8f155e 0x16a401f86dd1366 0xe3c01c89ab0402) (w 0xff4460812f001a 0x257c4c2882d0906 0x37cc0018b1b0006 0xfcc58d400d8006)) (q (w 0xc0068039923e 0x234a001c00311c6 0x1b7c4c8400d8dae 0x27646f80030117) (w 0x34ca056c6711319 0x27604e81478006 0x5662848d770d35 0xe920c5c1cd1b25))) (q (q (w 0x1b9457e418d875e 0x8946e6802e832f 0x74e1fb8902805f 0x76e7108937114e) (w 0x18e20efc40d19e5 0x95444341f58ca6 0x3852118c931114e 0x40c0b6423380a2)) (q (w 0x97e149825e8477 0x1412146c3511925 0x5062ab85550282 0x326c2aa813f17ed) (w 0x1e3c2ef42b38a5a 0x35ba164c47f0f32 0xba421042d58216 0x1a4c75c42df9a02))))) (q (q (q (q (w 0xf9c76e871285f3 0xcc63ce87b88603 0xd0e37b866b0e15 0xd1e1ad83491419) (w 0xfa21b0c6fb1205 0x4345d8438181f6 0x2c5c08282388717 0x2c421d6cd8f1bd6)) (q (w 0x1e82203c37b0f3e 0x1414249806118d6 0x9f4142828103b2 0x1564465839b1602) (w 0x3322210c13b0a5a 0x1bec365406380c6 0x120e1ad82bc88c3 0x216a244c6e511a9))) (q (q (w 0x512245c8e107f2 0x12761cd839703aa 0x117c22b822316d1 0x10ac0a48d2e8943) (w 0x1c7c02f84ac8957 0x21c5068af30a26 0x12c62158ac2895b 0x1d0225ac14b0abd)) (q (w 0x4da25bc34906b6 0x4de37286010bfe 0x12b2266c6db1255 0x36dc1cd8327027e) (w 0x176436386070c0a 0x1ba40cb87af0c5e 0x65e3728285091e 0x12b67438475191d)))) (q (q (q (w 0x1842f980cf057d 0x295c3e944df83fe 0x24dc682893289c3 0x2b1a282c8c709ff) (w 0x14362d481a502ba 0x100a291c02b0901 0x150c3af847b1c7e 0x30ac36086f70df2)) (q (w 0x249c49083d71732 0x24ac2d48505034a 0x2e62295c9370f52 0x24ac29589030df6) (w 0x32e428289370f52 0x30ac6e54505918e 0xb7c0e0452b8ce2 0x158e50789b88aab))) (q (q (w 0x5c0a48c03074d 0x4645a1458d8766 0x11642148a268b1f 0x11f4392442988be) (w 0x18662d58af68bb7 0x115a30ec1eb0bdd 0x1cfc240461f86ce 0x129c09c802509c6)) (q (w 0x287461085ef0c32 0x16ac085816d02ce 0x18a618c87448c4b 0x7a609c81e902cd) (w 0x2e92019c03301cd 0x167438546318cf2 0x102c1cc459d8df2 0x197639c87d88c97)))))) (q (q (q (q (q (w 0xb7c17481b10621 0xf1c250465f9a02 0x11641b78b688d07 0x6bc16f468d88be) (w 0x1b862b98b38835f 0xb5a30ec5ab0c39 0x3482374c07f078e 0x1cfe2d486f38ce2)) (q (w 0x2fb468f87451775 0xd6c35a475d8f3e 0x1be456f477f8a3a 0x1dde3bb85de8f1f) (w 0x128422c837116d1 0x6c1784797878e 0x1f761ff87da8f83 0xc3efc6df142d))) (q (q (w 0x354c76183af1002 0x2c0288013108e 0x2e40598053002a 0x1fde3f987f70176) (w 0x2052406c6df0fe5 0x13142b0846f169e 0x14342f988090a22 0x200c02280510b52)) (q (w 0xf0c3f58055009e 0x143600a8bf50466 0x14342b0c6d91055 0x206636e881c8a1b) (w 0x2cc0f3822b0a1a 0x22ac40687e70172 0x143600a800b0026 0x2fd43ed85ab16f1)))) (q (q (q (w 0x14428681790202 0x1f9c4558055009e 0x54009800b101a 0x1540288b788a1b) (w 0x86408087db0b56 0x14341df817f0466 0x1f9c455804f00a2 0x54009800b101a)) (q (w 0x7bc0b342338fe6 0x4ec56c450d8272 0x203450b482f9196 0x2ec05c80b3105e) (w 0x1c543e7482f8fee 0x54205800b0026 0xc27687fe90d3 0x1ffc0d581128fff))) (q (q (w 0x5ac01087270e9a 0xdec2f287cf164e 0x2c045a5837d06fe 0x2e40598803008a) (w 0x20543fb813b0176 0x5400580131156 0x366c40a882f10d2 0x3b0c00580131156)) (q (w 0x100a089c0150466 0x1cb433787ff8f0e 0xdf41bd870b0e4a 0x200c40580450d86) (w 0x1b644158bb70fee 0xc2ea8105021a 0x1f3c16a8ae90fe6 0x2c00987f71196))))) (q (q (q (q (w 0x2c00988ab002a 0x541198ec30226 0x2cc05d80b90fbe 0x1540288b770fe6) (w 0x2a0401686128227 0x153c40685888467 0x205216ac6ef0226 0xb5616a85899652)) (q (w 0x2fac54b86290575 0x19c54b462980ce 0x20be1ff882a8cdf 0xadc15d80c700d1) (w 0x11439a872504fa 0xaea434c7f71006 0x5da063c2b7018e 0x1443f98bf5077e))) (q (q (w 0x21d610c804f002a 0x2e62457c6d90fe5 0x2d3c47a86110d86 0x20242b988151392) (w 0x1fac40e8257158e 0x92c1c683c30dba 0x44c401880b008a 0x2fd42d48e2502ba)) (q (w 0x22ac40087f305aa 0x20ac3fb880d0fce 0x4c00a87db115e 0xac6e748db8016) (w 0xdf41bf85450a86 0x1fdc40180450d92 0x1fac7148a6c920f 0x202c075890b93be)))) (q (q (q (w 0x543ed87f71006 0x245e3f9800b0026 0x245c58685311215 0x1f6c3fb88031016) (w 0x20ac0058013002a 0x11f440c490b8fe6 0x37ac40e49178a96 0x20542b986dd1012)) (q (w 0x16a416a8113169e 0x20ac3f9880d0fce 0x2c00988ab115e 0x245a46dc8db002a) (w 0x236c11f890b0056 0x1fcc4838399072e 0x16a416a815d1c4a 0x22bc415880d0fce))) (q (q (w 0x2c00988ab1002 0x236e3fb86e7002a 0x1540288b4f0489 0x20343f385a91217) (w 0x5400580131156 0xac48b87f2924f 0x20343f3882b0b52 0x5400580131156)) (q (w 0x1445748244922f 0x20343f385a900aa 0x5400580131156 0x1a6c2658492848b) (w 0x2d4c6ff87a30fa2 0x17544ec8adf0f62 0x38dc4048573102a 0x20742718343158e)))))))) (q (q (q (q (q (q (q (w 0x1b742f985ef0fd6 0x29b422489071c52 0x200c40580450fe6 0x16a43ed815d0226) (w 0x14fc48b84150826 0x236c49388ab048a 0x20043fb82d50dce 0x20343f388af1056)) (q (w 0x21d400a80130016 0x4c00582d50fb6 0x16ac4854245802a 0x20343f388ab048a) (w 0x1a6e00a80130016 0x20043f986d9105d 0x54009800b048a 0x21a433f8e5a905f))) (q (q (w 0x41c6858adf0c2a 0x11f413b8ae90baa 0x20741a184e308ea 0x1b7441585f30bde) (w 0xe3436c81e70496 0x202c022805102ee 0x16ac0ae804f1006 0x1a6c40687e7048a)) (q (w 0x22ac41782d5077e 0x11600a800b0026 0x15cc4048acf1031 0x1140808ae9102a) (w 0x9142d582d50226 0x4c455880d0fce 0x1163f980150016 0x1582089cef50ac1)))) (q (q (q (w 0xefc0bb8101177a 0x114113804f00a2 0x1ffa089c1130fc6 0x201402242458e4a) (w 0x2c00981130fb6 0x30bc40e4277802a 0x198c33c86710d3e 0xb5600a800b0026)) (q (w 0x1c5c2b1840b0c4d 0xb54356869106f2 0x17dc2fc85110976 0x5400580130f9e) (w 0x1fdc40488230276 0x17e42c584bf093e 0x9dc36c882b0bee 0x21d4761813b0ab2))) (q (q (w 0x4c08987db0442 0x1b9c37780150016 0x153c29c80450fee 0x2ed452a41138a5a) (w 0x1f8c027801500a2 0x5400580130fba 0x13cc28542778006 0x38440fa881e85ab)) (q (w 0x15402986dd103a 0xf0c3f582771012 0x144022821b02ee 0xffc3ed8bb5009e) (w 0xc3f187f70dde 0x2c00981131002 0x2e2c48561002a 0x2cc05d80b90fbd))))) (q (q (q (q (w 0x3962005c7f30016 0x2d9422d40138b42 0x209c36987f2802b 0x188c328400b8016) (w 0x13e311849a808b 0x193a028c6230c99 0x18d42b140538c46 0x2ce31c856280ab)) (q (w 0x158a05cc6370ac5 0x18f42b140bb8c76 0x7d631182aa8227 0x1f2213bc6230551) (w 0x18fc2b142a98c46 0xde632285628557 0x158a24dc6410ac5 0x1a842b1429b8536))) (q (q (w 0x125e24b85628977 0x158a150c2a10ac5 0x18cc2b14295852a 0xa6614c8562897f) (w 0x158a151c2a30ac5 0x28d42b1429f853e 0x158654f856289e7 0x158a2c4caa50ac5)) (q (w 0x23442b1462794f2 0x18d65f285628c67 0x2a2231bcba70ac5 0x34442b146398c46) (w 0x18f669685628c77 0x158a31fcc870ac5 0x29ac2b146419a26 0x193658785628c8b)))) (q (q (q (w 0x268a327c6231575 0x280c2b146518c46 0x1a8650585628d37 0x158a3e4cd2b0ac5) (w 0x188c15343398672 0xc263118308854f 0x158a3eecaed0ac5 0x3a5c2b147df9a96)) (q (w 0xc0631183008ac7 0x16323f1c6231db9 0xd44357458d8c46 0x1f9c36f87ee8c47) (w 0x3b1c42e47eb8006 0xc0c06047f391ca 0x359418a89d505d2 0x2540c881b315f6))) (q (q (w 0x6ce00584ef09f6 0x31e2056c0ad131d 0x95456b47f78922 0x200e27689328fff) (w 0x2c06048059232 0x20260058b688183 0x28ea405c00b14dd 0x2c197480d8016)) (q (w 0x20560058a40865f 0x297a40cc00b1489 0x2c21e481d8016 0x207e0058a2c887b) (w 0x1362411c00b14cd 0x2c4a744d98016 0x20ae0058a30904f 0x2bea26ec00b09b9)))))) (q (q (q (q (q (w 0x2c0cf482f8016 0x21a60058c16833f 0x18ca43ac00b18b5 0x2c52346338016) (w 0x23460058d00915f 0x2cda46dc00b167d 0x2c6b149078016 0x245e0058a8c9217)) (q (w 0x3562493c00b1a71 0x2c513494f8016 0xe76005839c92a3 0x5524aec00b1b99) (w 0x2c6d841558016 0x7f600581fc92fb 0x10c2250c00b0941 0x2c16f44318016))) (q (q (w 0xbe005802e85bf 0x197a2aac00b0aa9 0x2c341465f8016 0x1a36005868c8d07) (w 0x1e5a0d7c00b035d 0x2c21447978016 0xb3403e80508017 0x20144df4429859e)) (q (w 0xbac0978cbc930b 0xbdc15e49a3802e 0xdc459a49b58576 0x1284108882e936f) (w 0x38406049b98d1a 0x77622c832b03ba 0x1aba195c5110c61 0xeaa17dc2fb05ee)))) (q (q (q (w 0x20241f443ab8536 0x235c36c89a89393 0x274e2b384f29353 0x27561a58413089d) (w 0xadc13c8587108d 0x211e24b84b48b0f 0x22da4f2cad5089d 0x6442aa49ef8802)) (q (w 0x280e413882f05fe 0x1182505c2230c65 0x1b7c096446186f6 0x4b600780170f66) (w 0x26a2507c4970ab5 0xef41ce49ef93de 0xfdc5308913125e 0x235c45b89a90e02))) (q (q (w 0x1f424f7c9ef10e2 0x2842ef85a11866 0x95416e8e0b1e0a 0x1b7c4c586dd1342) (w 0x19e44ba89490d5e 0x22dc1a888d71352 0x22de4d289ef112a 0x147a4f7c6dd1341)) (q (w 0xcc6271847f0662 0x1caa50bc2a11981 0x287e55a82bd00c2 0x235a513c3ff1351) (w 0xc4c58a2d8dbe 0x28d603c8dbc9463 0xee451dc1491495 0x212c3808e2e9483))))) (q (q (q (q (w 0x28c646b89a91462 0x29166e9880d037d 0x291e04788191355 0x6ee46881bb1b05) (w 0x6ec22a8a470619 0x99c37881a5198a 0x28c4497836b077a 0xef446b41bb916e)) (q (w 0xccc468845f148f 0x28c449788b706d6 0xccc0dd88d68667 0x6ec523890a8377) (w 0x26aa0ddca31125e 0x235c1de8457084a 0x28c449788b706d6 0x278e1b589e28667))) (q (q (w 0x26a419983f91225 0x3020ddc1bb10e2 0x12b2199c36d06ca 0x12b66658abd020a) (w 0x712518c3f31351 0x1c2c468859910ea 0x19c41fc8871198a 0x1b740c689a10546)) (q (w 0x26a437d842b142e 0x22dc518892f134a 0x4142a08c8e90eb 0x166400281e715d6) (w 0x19c435e8c630e16 0x27bc37d8cb307ae 0x25d44a488171096 0x6ec44a887511ee)))) (q (q (q (w 0x269436989a71316 0x1fd438548759352 0x19c435e80e918c6 0x98c6418c231156) (w 0xefc61889e70496 0x32cc1fc887110ea 0x252440b8a31125e 0x262c45b82f312ea)) (q (w 0x22544d289a90df6 0x1a4c33047f58376 0x16843658c6507c2 0x1c2c05386130312) (w 0x17fc35e865118c6 0x252440b860b0ce2 0x225465986e312ea 0x1bec4d2898b0376))) (q (q (w 0x1b4c4d389ef1352 0xf864d588d70fea 0x35d2328c2fd104d 0x198610688d1105e) (w 0xf8448984ed1355 0x209e1df8c308feb 0xd0c38587250f1d 0x1e3e3388c630d7a)) (q (w 0x21d63fa8a27125d 0x386246bc6dd11ad 0x1e3c07488ab012a 0x11bc23a847b12ca) (w 0x1afc30a86130496 0x25d44a488170e16 0x4bc6e381bb112a 0x212c45b83e11226))))))) (w 0x262c3fa892f0006 0x26844d489a50ce2 0x6ee43a887111ae 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,5704785945),(2,66498742336049359281397801),(3,4501537034272000925731),(4,14942159955973048942596),(5,869295895434567840),(6,16980017236),(8,14631403653),(9,68725584338964),(10,614076597166927524317113876632),(12,14631403667),(13,14631403683),(14,89070240825456),(17,26391030841349),(19,18611159562527035880692046929577803789),(23,9371729704300569567350),(25,62870636617056572025176197),(27,8707655931444423991429),(28,139650460459073),(29,116561655931021),(31,1144013822027341973),(32,574473094970082794893888233608),(34,1117020814115668071),(35,92366560567303),(37,64878099054599),(39,13423403111),(40,1117020815994978407),(41,1117020815994716263),(42,130857454583910),(46,102265051390017),(49,436889297707253777),(52,9740205143287027277828),(53,9740205152083120300036),(55,824258249222332564),(64,828762947555868816),(65,900803498022609028),(66,900812294115631236),(67,436889300727308305),(68,4501537032622934736915),(69,136351589531732),(78,8053596185),(80,61026049794084),(81,815240603533221972),(83,4501537032622934810643),(84,864774699727937560),(86,1026937271662518356),(87,8707732492637753811089),(88,14942214005766452543494),(89,127556637737062),(92,130857454321766),(93,1071984267951915110),(95,12550676639),(96,11678236816),(99,22542538801169),(104,8117346603139205333137),(121,144130033160716307),(137,130855172620390),(150,58337349278959048456372376),(151,102815948365981),(155,11053732454714251995808334837487724860887611260932),(160,2393576901411878191349221695012880),(161,12913148740845991256094),(162,10256777031044749778962),(163,16710639641),(169,7932942225441276723347),(170,9408807852679108083856),(171,819742003801809042),(172,33854018603800831694340102),(173,963870386419851410),(185,34636696854548),(194,6678423984951788412956),(195,184661330094096389),(196,1260132316336918792846868206885571883733925892),(197,34636696854536),(198,869299193969549478),(199,508967238280945737),(203,20106662764622693335685014427665768454),(207,986391133604241540),(215,7121285480700766822549),(217,547231461933678811951114969221),(221,123159530176604),(225,16979820572),(228,4501271293853754990623),(232,4501271293853754974231),(233,864793391425650733),(237,138551351525548),(238,7121298997548036710551),(239,463906499706937385),(244,247715023881969684),(246,98967590502465),(249,184663529318678545),(250,819750800901554279),(252,508960090381066257),(254,71333486338787744800817309),(261,55617007930405251917725829),(265,88521357598816),(278,508960090381090833),(280,8412580083309285474341),(281,486445391383642117),(282,10773348927049614794756),(284,16783471070798656966043445651969196036),(285,144131132672335880),(287,53332488216599),(289,828762947824410774),(290,1338797507697086627684096847953924),(303,55617339989819574940057736),(311,1031430429688012948),(315,819750800968704103),(326,508962286250303526),(327,10847144912193109418018),(330,92919941062758),(332,96218610196582),(333,100616656707686),(335,96218475946086),(336,100616522457190),(337,100617059360870),(338,819750800968704162),(339,7010605022307299950695),(340,100067035111527),(341,128108474212454),(344,292170473846228521325665894420),(345,1349355714737853091205345470804717856746422276),(352,2081021),(353,15053020595190753755202),(355,17047134292),(356,2251609940124371713167009396408324),(357,139652809531549),(361,4705954834024183015541213575815238),(362,114912388055181),(365,4169446102449913290797),(366,58830650449961),(367,7121285480700766822554),(368,9298154421375527026716),(380,531486885618180166),(381,62129789313061),(384,140200484757607),(385,4219248810406530747288944932692101),(386,71636086715060426458071173),(388,128106460422247),(401,4169419062158102487081),(405,941321049180839977),(406,16711483432),(407,131403519107230),(408,29017319088586640263872516),(409,97318390276254),(412,8560181062994285076582),(417,68726658211932),(418,508967237810774061),(419,18777495598732707710884511605890203654),(432,864793391426134080),(441,105564995944616),(442,797232803100295327),(444,128106594902118),(448,104466155217043),(453,414377899861417989),(458,34088551759894),(462,869297544769118365),(463,4353710857011635470358),(465,7010605021757409886361),(469,7010591510957722353766),(470,2048763556028991764263686665084934),(477,2080892),(482,833265447134494760),(486,136902687924377),(492,118210990481558),(493,1148524020133961888),(495,247607956756579826726766428164),(496,123159530176571),(515,160626238498426985074362314996870866403332),(526,119686534117683002794442758),(528,19607877717934596599143690807701348358),(529,105784588312519601408966686),(532,5030602137980610115930767615991911),(536,95668317429913),(542,140200551833744),(544,9371761233896007508033),(545,139646366228581),(560,4612217497064990793783),(563,255041340828938943801141018628),(565,9297974253752610160668),(566,109412279795844),(575,11953868503918762827780),(576,11953940561512800755716),(577,508929300431511560),(578,8449514104402369257605),(579,1026937276964864197),(580,117659824758903),(581,138550545973307),(584,179226167279687),(585,179227241021511),(586,179227241136199),(587,118210990497894),(588,14362935495),(589,128108473950310),(590,688330328327437770552456183826),(592,869297544769175705),(597,1148524020133732499),(598,170161456236138795050993318619106655805446),(600,9408807857626910466201),(602,972895730300821651),(603,121198982731834944844447750),(604,508960089911697440),(605,140203772993638),(607,131404995551334),(612,8707705475438841536675),(613,495452590638030889),(614,125906966970432),(616,59380809375812),(617,1121524412400320584),(619,14942340130748496445506),(620,112710814679172),(622,120407396073604),(623,3579082704007775592465),(624,13540234422471194910724),(626,53332622811168),(627,46734747738132),(630,17114341563),(633,972895730502123622),(636,837761898056785960),(639,1135012671361228864),(640,4612235519711112863829),(642,9298023790596242014249),(643,2150175607069896720337866078683142),(645,114912656949392),(646,436879402505281556),(647,531454995149824019),(653,436889300592893960),(655,12396644407632368042000),(656,12396716465226405969936),(657,11953940561512800755733),(659,4169419070954866581524),(661,563012082607030340),(665,35666890761363059643064389),(667,14647120165776485146642),(670,2292179711394543328832672076382214),(676,445906946349367316),(682,66498041364285305107202188),(688,1031442525658071142),(689,623978303760381189603921281068),(692,118211795796121),(707,30409761898564437040770773365505204260),(708,50174590937578916465377328),(710,6752323574879495544935),(711,55617340025843423485517960),(714,454917444138770437),(718,68726725288027),(727,508960089374457885),(749,982954919705794484847643869190),(750,1576312102422495262),(751,1648378493627318318),(772,4501537039771236974642),(780,436895898468065305),(782,436900846605951005),(783,869299194036609197),(785,508967238280519721),(786,247617327481424526622398324761),(787,8707894634869326946406),(788,1744467986620241946654752729407504),(792,563012081197359145),(793,869295343665283174),(794,69218936178212807294337126),(795,1071984269093052518),(796,17114341479),(797,140200685985894),(798,1071976021816033382),(799,968384433085423718),(800,842268249416818790),(801,102262634979373),(802,118210990096486),(805,860252403705200662),(806,7933005282983690838118),(807,139654620700775),(808,7121285482900595450013),(811,531458844850053142),(812,4612194978517299175441),(814,3006729),(815,71333744642745472147267741),(816,58337570657902331346264204),(823,3800358072196287201305),(829,19607695129203419520865495694713159684),(833,869297544232247449),(838,869297544769151136),(839,130307430383661),(845,1071982616738316390),(846,486444291267928132),(847,774708206148550700),(848,7896035226495378194534),(849,4353679326865300561939),(850,16040444007),(851,463042169349179571497212215443),(862,4612194980716322562053),(880,64987179224166896868991112),(884,70125113998057619821199513),(888,869294245496037524),(889,4612194980716792684564),(909,10219793473103403728900),(910,14352044320389790793794),(911,14499438098204019703812),(912,486444291267928137),(913,1825580282690812405835944039596036),(914,14647012050793696116740),(915,14794586003383372529668),(916,14794766178158820032578),(917,14610172612439680614406),(918,15089733908562725355524),(919,15089787958356128956422),(922,3252489),(923,3318025),(924,3350793),(925,14351918195407746891782),(926,869294245226520597),(927,4612194980717128228884),(928,14794640053176776130566),(929,8449356444876615106632),(930,3763523139640452431888),(931,138550948823105),(932,3219733),(933,3252501),(935,3350805),(937,3252503),(939,3350807),(940,3219739),(941,104466155430061),(942,160632054601169382626107940090377303957524),(943,563005485335552041),(944,237708969987889299084955287558),(947,3350817),(949,3252517),(950,163421384845592134983488684036),(951,3350821),(952,1204379092709686449326531617458029598448402472),(953,252563344060155608334577418256),(955,1328622920084013102),(956,144295842330118957532808900163662967341062),(958,3350827),(959,508966138030661649),(962,463901001410486280),(966,3350845),(970,4612194980717128228937),(971,869297543762411673),(973,3219781),(974,3252549),(975,531457195313979417),(977,3252551),(978,3285319),(980,14295760960),(981,12885590080),(982,8117346601489669456017),(983,531478088451285062),(984,14499618272979467206722),(985,869294245227561108),(989,2760969),(990,3285357),(992,981896881436475563),(996,828762947690086502),(998,756693807639068712),(999,139648849559684),(1002,1026909785281298532),(1005,729668911339962396),(1006,855784546662424678),(1007,824258248953741414),(1009,16040419431),(1011,954852191243370580),(1013,729663412841750553),(1015,98966919331972),(1017,6715348961458999623708),(1018,123159530971232),(1019,98531808194111718644039715),(1021,9777152703221035737092),(1023,3984951630217771065385),(1024,864780198695960640),(1025,140200282816576),(1026,140195249258554),(1028,106115691405456),(1029,842273747243344016),(1030,102815142985872),(1032,14499438109751106387972),(1033,117655663714311),(1034,855784545856987280),(1036,140200686117008),(1038,140200551866512),(1039,12819243169),(1041,7121285486199130292377),(1043,869294245495906437),(1045,70125667436400930001584260),(1047,106114751766686),(1056,729666712316706840),(1058,4169428086949006385193),(1059,7969961824273598406758),(1074,1116981777828708472),(1076,869295895434600608),(1077,119860458913820),(1093,1134996176338190460),(1095,119860459012136),(1109,1008895386771816544),(1111,1148524020201005216),(1112,119860459044908),(1115,15033794656),(1125,423386199433338905),(1128,106114550341789),(1133,7121271975400248189085),(1140,671105071203450965),(1141,65893984305373307922112576),(1143,463904850170945558),(1144,7121271974851029213238),(1146,14456936645536870513363243336462368772),(1155,17114341520),(1157,869299194036560029),(1158,119860459159610),(1163,97318457319579),(1165,12483231802),(1169,119860996178004),(1171,7121298997547969659037),(1172,4320608862524291282464005604655240),(1182,184665178854596613),(1183,123616244075262640916799494),(1184,756673464190672936),(1186,1026913082406707240),(1187,101167351193639),(1189,4501537037571811065906),(1191,1148524020201029789),(1192,106114751733918),(1194,140200283398314),(1196,9371698170855431282807),(1198,106114550341785),(1200,11544125607),(1208,212947450041573385342862540804),(1209,436871705521209361),(1212,102266662002753),(1214,66497819985342022083092628),(1215,136354073247864),(1217,247724370804678691),(1218,7516717114),(1219,8707678451092096893097),(1233,119859318202531),(1236,15033401440),(1242,24741763399688),(1243,62871263824369477196325004),(1244,869297544769151129),(1251,436899197472735261),(1252,106115422699664),(1253,508963389318815791),(1254,391858252256043033),(1255,454914145604223049),(1256,153824745646579196030606498570397433331716),(1257,968391031363125350),(1258,508942495712141344),(1259,4353823448651587272735),(1260,2150158270771006118228631549427716),(1261,864796144299327633),(1262,454916894383251476),(1263,1582191373794258791636246970105860),(1264,1026915284316102803),(1265,869299193835266217),(1266,3136315823438357200925),(1267,828761848245624985),(1268,108311895253074),(1269,1148482779856912406),(1270,7121298991500185829529),(1272,121504424476780),(1273,495452587550883862),(1274,104466155298973),(1275,193140408490553001469529890820),(1276,8560118009301033877541),(1277,17114341559),(1278,101167217672229),(1279,4353927053985890885673),(1280,100065961246871),(1281,8117436689976502100125),(1282,436900846606229533),(1283,855784546662293651),(1284,2089023),(1285,869295344202227814),(1286,2150158270771006118235229424582662),(1287,118761685852262),(1288,12147720276),(1289,833265447134036008),(1290,869295894494970001),(1292,101716168220736),(1293,7121258459103539544200),(1294,436895897662758932),(1295,869818906426977570860604792453488286340628486),(1296,47834460618772),(1297,138550947717149),(1298,140200686084250),(1300,828762948092846230),(1301,8117409653533988520083),(1302,15034130528),(1303,828762947891437715),(1305,56631627382820),(1306,1148518521636069513),(1307,842268249215500451),(1308,1148519072331456665),(1309,9408681751889541537939),(1310,7969961774242463146025),(1311,6899911046515867852950),(1312,9408681751338846199955),(1313,869295894494945425),(1314,990894732896059540),(1316,140200283332778),(1318,3726467505962992566307),(1319,1582191373794443236556237485244420),(1320,106115422871725),(1321,869299194036609193),(1324,5030493195932348730587519055364216),(1329,138550947881005),(1330,102816619552941),(1336,104466155413667),(1337,531476438915391510),(1338,35738288791561),(1339,279798025256529416402686427142),(1341,508966138030718993),(1342,508966138030858257),(1343,3726679198787327729689),(1344,59380540940324),(1345,65288746578253005542047816),(1347,819747502366670895),(1349,118761685508249),(1351,193137991266184144307630505990),(1354,106115422937242),(1356,463901001410486308),(1357,100063477383175),(1358,463904850171019305),(1360,968375087236694169),(1361,508960089106333704),(1363,67627213692964),(1364,328785314464317460),(1365,66498963696978244131807372),(1366,12483649703),(1371,855785096552456355),(1372,855784545856987286),(1374,328785314934104084),(1375,3579051196402905620505),(1376,508967237810782253),(1377,968378385771700377),(1378,139642339205161),(1380,454911396825079828),(1382,454910296172298260),(1386,46734747377693),(1387,486444290798067748),(1389,972895730301067417),(1390,486445391383535689),(1391,14610298737421724516418),(1392,139650191532151),(1393,17114292399),(1394,508960090381426720),(1395,508960089106317320),(1396,50583374045204),(1400,531485236082286662),(1401,14462598659850004201478),(1402,247711724743057416),(1404,1582186420220897410657437207363590),(1407,7121298997547969519769),(1408,391847256133091353),(1409,508967237542551600),(1410,91812442480648),(1412,67626139820052),(1414,563003285440184340),(1417,391843405828882440),(1418,17047134308),(1421,17047134332),(1423,9335038892430503157900),(1424,68726725247035),(1425,16711680064),(1429,75319298277412),(1430,508966138030923824),(1431,125352715067437),(1432,531472590490353686),(1433,67626139820100),(1434,62870636635070971071570060),(1440,869295893890916489),(1442,117659959255191),(1443,118761685459091),(1444,454910297178931221),(1446,563009333559468052),(1447,50583374045252),(1448,680108418610380838),(1449,2292174757820739162940200003551238),(1450,106114684551231),(1451,905319193217540233),(1452,10404346509172259651611),(1454,8560081976655522889765),(1455,508967237542289425),(1456,4169419077551936512045),(1457,119687825596956837415600194),(1459,16980254925),(1462,972895730300870809),(1463,144294679113638350865364395617479913684996),(1465,614076596871770609739147509912),(1466,1582186419313723367543556622385158),(1469,153826074712310752356334116195437035700228),(1470,17114316911),(1471,1148522366168072240),(1472,9408695223649988845616),(1473,3726656680788855390229),(1474,140203706032315),(1475,563017031214735452),(1476,65289410679062857581273236),(1477,4381461043699866340561761762181267),(1478,106115691372688),(1479,247722721268752392),(1480,12751929368),(1481,995408229403304106),(1482,104466155282579),(1483,6494033130149181694050),(1484,563017030879158357),(1485,1076425189040603174),(1487,6789181034780523896965),(1489,123314971882583162079371284),(1490,508966136889843753),(1492,531485236082286630),(1493,544987237797503046),(1494,131403183644834),(1495,2039932),(1497,1582191373794258791633498526580740),(1500,1556660),(1501,4169401049959085973529),(1502,562997787881611284),(1503,4169459609950059102241),(1504,1116978477548445755),(1505,1135009369000779805),(1508,11275305000),(1511,118761685434439),(1512,1026942225304035460),(1513,508960090515644448),(1515,4169401049958951755801),(1517,16980574328),(1518,1015928),(1519,14631403700),(1520,50583239335955),(1521,8117382639083049926789),(1523,184668477859241989),(1524,12961311734124079252163651856108781572),(1526,436871705521192977),(1528,2072696),(1529,463926291654434857),(1530,89070979195029),(1533,1582191373794627758048966672064521),(1534,123314344747336099095494722),(1535,463926292661215268),(1536,4169419077551936348201),(1538,436895898602283033),(1539,119860459126838),(1542,7896035226495579521173),(1543,486444291670253609),(1544,2271892346101135253292025345753104),(1545,1677885447),(1546,7010586928184062844936),(1548,14228635732),(1549,17113669695),(1550,508967234253758473),(1552,53332421550100),(1553,62129588445220),(1554,7822230220408129495172),(1555,136352395354232),(1556,106115221422129),(1557,68726725304412),(1558,508963388110790697),(1560,828761848849571973),(1561,973055026759360682935169073188),(1562,121501739794452),(1563,454889953395154949),(1565,302093036623936559932040830997),(1566,819722210310119483),(1567,17614096571487847502423012084151386128),(1568,1947304459941199242945950717706246),(1569,563009333827960900),(1571,7969822190145161560073),(1572,125906564653101),(1573,52232909922324),(1576,19042611016973841802141704),(1577,97309530832932),(1578,5704802324),(1579,8560226109437931724809),(1582,382819713698390024),(1583,508960090515742797),(1585,59380406231075),(1586,11145265872909527110849665386693454350641667293188),(1587,118780098020886115820675078),(1588,508942496181854240),(1589,973046562987099060803037364230),(1590,1819515279467397166),(1594,436899747496984607),(1597,436900847009046560),(1598,328785315336847385),(1599,508966138701799465),(1607,170157966688113974223202846770516189036548),(1608,864785694038827049),(1610,100067638714487),(1611,106115624075313),(1612,2072688),(1613,544987237797502998),(1615,14631403632),(1616,202684525636100104),(1617,16979787800),(1619,14228095060),(1620,138553096503420),(1621,6174711875),(1624,563017031214661709),(1625,563017031214604365),(1626,1260140483612286810789112826616193675690033156),(1627,36876332954686169194815514),(1628,105565263790144),(1629,1148524020201087126),(1632,1148524020133961894),(1633,382823562593116179),(1635,4353697344013394501654),(1637,382828510462550021),(1638,4353927053985890820137),(1639,90712930852872),(1640,1765463836863447070),(1641,495452588020785193),(1642,436865108451442708),(1645,16912449636),(1648,53332622319625),(1649,436879402505281544),(1650,97314363261036),(1651,76770700660638330011238416),(1652,68725584339012),(1653,220690126978818056),(1654,12147621988),(1655,62129654865929),(1656,122105640140007374858846224),(1658,125907504767117),(1659,207996898847158477818741964804),(1660,99516003680280),(1661,869297544702009501),(1662,53332622581777),(1665,531481387455619119),(1667,7969822189595405746312),(1668,140203706032303),(1669,250093812170447533423001124868),(1674,99516272115740),(1675,99517345857580),(1676,53331682893845),(1677,59380406312996),(1678,486444290798026772),(1679,531457195314110505),(1680,563009333223923732),(1683,508962289807106089),(1684,7969822190145161576581),(1687,869299193969320086),(1688,486445391383207977),(1689,2039892),(1690,563012082741321764),(1693,117269937010192386619605008),(1696,454911396825112612),(1697,563012083211083824),(1698,120409275457693),(1699,98967590248507),(1700,138550546104379),(1704,864776898751234107),(1710,101167352037535),(1711,463926292795432998),(1714,61963942288379895728021637),(1717,869297544769233062),(1718,17047437516),(1720,4353873004192218964018),(1721,76774906955189633609343124),(1725,563003285440069652),(1726,1260143205206608170497214324796108801478541316),(1727,486444290798067732),(1730,140200686084266),(1731,101167216762901),(1732,55617265986636958722130005),(1733,55617265986636958722170965),(1734,100067705520182),(1735,454910294360268805),(1736,80273208115235),(1738,563012082606833700),(1739,99517077585960),(1740,12147687536),(1743,17047396452),(1746,328789163828887577),(1748,15952379012785535331404239574199746564),(1749,1135043460841013357),(1750,98967321321521),(1753,16913178748),(1754,1745020),(1755,54429986775078),(1756,139654957080733),(1758,1148518521636069520),(1759,1148480032755671088),(1760,9150314730021503279224),(1761,5030493192607359946244923663122552),(1763,8264871014483444801632),(1764,69218235075823471862808709),(1765,563012082607079492),(1767,163418362088262686699541282820),(1768,139103053258885),(1770,102262970974273),(1771,9334975827192111595665),(1772,9150400302811999830056),(1773,139648446734401),(1774,76773468010057842678898696),(1775,55617340003333672759754888),(1776,9150400301163202388088),(1777,900812295524974729),(1778,495233748711197223085636001940),(1779,17047134328),(1780,139650123964445),(1781,454914145604149284),(1782,102266662387777),(1783,138550546104385),(1784,64079451742694310860136532),(1787,455616342502237248586607902865),(1788,6899798442230055862412),(1789,6752323573230899241110),(1790,98966516015163),(1791,531472589483319315),(1792,968376734759198867),(1793,680108420758151238),(1794,4161200135),(1795,7969822202789545296020),(1796,7969961814929762885780),(1797,563006585048506409),(1801,4353931535042644164655),(1803,653654103178505948025053118473),(1804,60755754297986471634763909),(1805,10256772556582583205911),(1806,454910296977907782),(1809,6899870508621260685452),(1810,436899745752399889),(1812,815246651652546713),(1814,101167217803285),(1816,118479084213250051027828758),(1817,237708971094869580593655521284),(1818,1144013822027309205),(1820,2271870063785038429046003174899716),(1821,139102919286941),(1822,9408681745291062517907),(1827,56523960545025250742829084),(1829,6309335946452026146842),(1831,72242025422943183422447756),(1836,50583642480660),(1837,815242252061605928),(1838,702630268661768220),(1839,64878568857667),(1840,68915450200581002192322588),(1841,9297974257601974780028),(1842,9150400307211321622648),(1843,508967237810921517),(1851,7248584771),(1852,66497819940298878983766128),(1854,66498963701488990584733843),(1855,62870636594534725597626501),(1857,1067479020399394989),(1858,85770296492097),(1859,563017030409297997),(1860,16644874360),(1861,5030582327614918996534729945268344),(1862,470473738999737565748578844712),(1863,6678482547139234070556),(1864,6899897530218219479152),(1869,973056536625236998775969464324),(1871,16980017252),(1872,869294244891959449),(1873,16980033590),(1875,16980410468),(1876,2072676),(1877,170159960854655918536981435418630655516678),(1880,563005485335814212),(1881,216195324518342673),(1882,9297974255401676275756),(1885,6678464528894581932076),(1886,74960153085638142573183096),(1887,19608202219155280939571775580621897732),(1888,653654103178505946925541490692),(1890,905332938588864598),(1892,1135009371953569832),(1893,138550545227805),(1894,1807965587151371051030),(1896,11953940561512800755721),(1897,66497819971824076375359532),(1898,66497819971824075770527772),(1904,9297978736455878959163),(1905,114906549289008),(1906,4169459583008668721190),(1907,436896998315237401),(1909,1148520721666203814),(1911,7084410014100092207265),(1912,8818408463377465000094),(1914,562997787881611289),(1915,119990241487768337496211478),(1916,14362312790),(1917,1015908),(1918,12147687524),(1920,995364244374069268),(1922,563009333827960868)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2546fc875b0181 0x1eb440e8b951156 0x16dc438812f1b8e 0x26ac45b81bb0b32) (w 0x212c4d483e11226 0x262c3fa892f0006 0x102c63441bb945a 0x144c2d685f287c3)) (q (w 0x15fe2bf81ba8a27 0x1aca3c7c4970165 0x15d40dd47ad86b2 0x88611081ba8aeb) (w 0x6ea2bbc5770375 0x160c0dd456d8ada 0x15e62bc81ba8b07 0x6ea2e6c5cd0375))) (q (q (w 0x86c0dd421f843e 0x171e2e381ba8437 0x6ea2e4c5c90375 0x17140dd45cb8b96) (w 0x14a629481ba8b8b 0x6ea2c0c5810375 0x15bc0dd456b8ad6 0x15962b281ba8adf)) (q (w 0x6ea113c2270375 0x16f40dd45bb8b76 0x16fe2df81ba8b7b 0x6ea10ac2150375) (w 0x8a40dd420f841e 0x89611281ba8453 0x6ea2fec5fd0375 0x17dc0dd45f58bea)))) (q (q (q (w 0x17e62fc81ba8bef 0x174a0ddc5fb0375 0x178411545d38bc2 0xbe05b802e8457) (w 0x26da005c3b50015 0x15cc42345e18446 0x1fd61d98e8c8bf7 0x3afa0a0c6ed0281)) (q (w 0x1bb415948178dd6 0x18960fb86248567 0x211e2c082270bf9 0x1a92425c6d9119d) (w 0x38c2fa48718676 0x19c435640e38bee 0x212c4c085090a06 0x14262b5855a8a07))) (q (q (w 0x14222fac6dd119d 0x140c4bd4509892e 0xb32281c5f512ee 0x35745c6895100fa) (w 0xec41308293156e 0x14a411481ba8beb 0x21d62b78ada9097 0x239244ac2150181)) (q (w 0xc45348ab87f2 0x1b6442948b7906a 0x4bc1f9883a919f 0xc093811b1082) (w 0x22dc00188cf023e 0xb43b648d7823e 0x1b8c5408d1d014e 0x1db430a48f78bfe))))) (q (q (q (q (w 0x1e3c4968137014e 0x3a1c23e892506f2 0x1ff40098d1d1afe 0x140c37d82ad1242) (w 0x136c27d8aaa826f 0x7f404780db0d16 0x35740aa833304be 0x24b447383b10fbe)) (q (w 0x4dc37286e71272 0x8bc14a824905ce 0x24dc097890304c6 0x23dc36989350c16) (w 0xab411789210ffa 0x24d409789030df6 0x1b6465c89370da6 0x46c09388010202))) (q (q (w 0x47c46b883d116e 0x4dc36c84fe826f 0x3c04002413791ae 0x392c12441558a72) (w 0x4d413c83930e46 0x32c0308169057a 0x347c0098be91882 0xdec3738d8f0f3e)) (q (w 0x7f628186fb045e 0x4c40658b050751 0xe4e030816902da 0x87c189866302a9) (w 0x2bcc0e380c1011e 0xa742ff80a70e3e 0x24843fe82470542 0x4bc48186fb045e)))) (q (q (q (w 0x91e281883d1b1e 0x14a43648c350bf9 0x310449281c90ad6 0x87c0b4816700ce) (w 0xb6417380c10262 0x9246068d5d0752 0x239c1c986fb048e 0x2484097890303fa)) (q (w 0x40441e81a50ffa 0x16645f041c98a06 0x15ac29487250bfa 0x19c10489250eca) (w 0x4c410f816902ce 0x30346ae83a90182 0x20f43fe81a50202 0x2dba104c22f1242))) (q (q (w 0x18ac6d2869908ce 0xa842ff80a71a06 0x2ac18b820904f2 0x1bec11783930392) (w 0x4bc48181fd11ce 0x363c0d287fd1242 0x140c080883d0026 0x11d428489248393)) (q (w 0x1aec37185470d42 0x240c0fe88e70392 0x1ff441e8921025e 0x24d42828101034a) (w 0x1b7449b89310da6 0x4dc44383890db2 0x22dc46b880104c6 0x72608d8127023e)))))) (q (q (q (q (q (w 0x20220fec8db10d1 0x14b44f24209811e 0xa7629484c4848f 0xb6636383910c59) (w 0x17da1bac0bd06e9 0x140c4fb4389844e 0x119e2818a4e8723 0x1caa262c50314ed)) (q (w 0x140c56f44ff8a06 0x1a662818bb28a13 0x2c2350c5030e75 0x140c57940b18a06) (w 0x1cae28187408e47 0xb0a397c5030e5d 0x140c3d842c38a06 0x1ca628187288e77))) (q (q (w 0x135a38ec5030e39 0x140c61f44d78a06 0x1d962818c328e83 0x28323d8c50318c9) (w 0x140c33d47df8a06 0x236e2818c408cf7 0x32d220ec5030839 0x140c5d148f78a06)) (q (w 0x24be28189d09227 0x2a3a3bcc5030ef1 0x140c4ef49498a06 0x25d62818bfc92cb) (w 0x2fea4bbc50315f1 0x140c0c4497b8a06 0x26062818b748313 0x23d249fc503127d)))) (q (q (q (w 0x140c68548f58a06 0x26862818eaa9317 0x205a3b8c5030ee1 0x140c4ec48178a06) (w 0x269e2818c8e934b 0xeb211cc5030471 0x140c60843ad8a06 0x101e28184069353)) (q (w 0x2d8a1a3c503068d 0x140c25b49ab8a06 0x1dce2818772896f 0x287a0cbc503032d) (w 0x140c25649b78a06 0x140e06288da895b 0x171c2e585bf1245 0x1e6e3cd847e93a3))) (q (q (w 0x1aa4ecc5110bf1 0x1e7428447fb8ff6 0x1f1a4f2c47f13bf 0x4644ac47a58f4a) (w 0x2a840a88e091a52 0x5ea4accae10766 0x25624f7c125077e 0x1b94471899f0ade)) (q (w 0xecc0a8808092b3 0x2564471899f044a 0x66452249598dca 0x34610e80d093ef) (w 0x6fc0e281951be1 0x1d6c48b4a0d825e 0x36c060475b903e 0xc3427b82e9060a))))) (q (q (q (q (w 0x644491875b062a 0x1f9c1388be3012a 0x28c4fb8a0d1cfa 0x1f416844f7825e) (w 0xd041a7846685a3 0x19bc6d28b8f04a6 0x2a023adc28500ce 0xfcc4874a0d8cfe)) (q (w 0x1b0c056870a942f 0x102c07f81310732 0x13dc2cc86dd0dce 0x22cc1f9890f11a6) (w 0x2c044c44a1f87fa 0x121c38583d90d86 0xc54021866309f6 0x287c3f3815704e2))) (q (q (w 0x23c0de881f01b6 0x2124479840b016a 0x13dc2cc86dd025e 0x243c1fe88b311a6) (w 0x3fc6f8415787e6 0x30440681e5037a 0x4bc1f682e902ae 0xfcc48783fd1166)) (q (w 0xe3419983d481ff 0x6e43f38271061a 0x3fc1f281e3032a 0x243c469812f09ee) (w 0x11141fe83f31166 0x55e65380ff8dde 0x6e648783f3194d 0x6e41ecc4351329)))) (q (q (q (w 0x3fe07f8a10903f 0x207404782170379 0x4bc05180ff132a 0x28e469881f0372) (w 0x28c45983fd194d 0x22cc1fe8a108147 0x3fe0ab81b709ee 0xff44c98dd71245)) (q (w 0x3fc218811f0332 0x174a0abc0b70146 0x10c4e886d909ea 0x23c3f3827100da) (w 0x55c459812f09ee 0x6640ca80ff023e 0x207438a40a38146 0x55e3388f0481ff))) (q (q (w 0x6de10a82290181 0x24aa0dcc6d31321 0x1c54508842507fe 0x28e051886c89ef) (w 0x109421a892b09ee 0x13de0dc8715103a 0x265240fc3bf1371 0xebc0fe44f789ee)) (q (w 0x136e26d868a83fb 0x285a491c6a50e21 0x1a4c1a3498989ee 0x16b431d84cb0a7a) (w 0x1446882210b3a 0x203c4a183bd1122 0x7f44798995131a 0x1c2c2cc89891256))))))) (q (q (q (q (q (q (w 0x263c27b890f0df6 0x253c106882e8c77 0x1b9c3cf863b115e 0x13dc48781fd11e6) (w 0x5744ca89891256 0x18ec1fc886c8c77 0x187a27bc4f7121e 0xefc457895d085a)) (q (w 0x24ac4ca84f71092 0x284436e81b91312 0xc46727831089ef 0x8a4417881908ad) (w 0x1b74056461f842a 0x2842056ca1109ee 0x13de05688b307ee 0x33bc01284a70661))) (q (q (w 0xd4415f861b0d6a 0x2542198c67504aa 0xef422b8459042a 0x2544114845e894f) (w 0x306231dc42f1032 0xf6627b890f07b2 0x146428b80250591 0xafc05082dd0c36)) (q (w 0x19d419886b50d5e 0xb26422835104aa 0x28a4a1c425094d 0x22cc38a881d07f6) (w 0x13b449540a3815a 0x2fc4a840a38146 0x2b61de845708b2 0x243c1ec80a31329)))) (q (q (q (w 0x205a051c1b909ee 0xd3454c41b98186 0x86c0c043d984aa 0x205e40483e689ef) (w 0x3024a7c5990bf1 0x16415f4989843e 0x15b42ad405986b6 0x2d2412889a49373)) (q (w 0x152c2978531021e 0x2a844cf49d18a86 0x1b8c3728ae10536 0x285e36989c30786) (w 0x21f408085b70a95 0x1b7c4ca8e290de2 0x35fc39e861a943f 0x11d450f88c10cfe))) (q (q (w 0x1b7c4ca86dd1366 0x1cf422089388e7b 0x168c2da82c28883 0xa408385430e5a) (w 0x186c26886c50c06 0x16d623a86131afe 0x2c6a220c4411635 0x1b7c4ca872d8b6e)) (q (w 0x4044fe8b488e7b 0xf0c39e85430a96 0x1b744d986df132a 0x230433f8b1a8e7b) (w 0x287e36e89b31c52 0x289e50f873d10f9 0x26cc1e189fd0c35 0x1cf443e811f0dba))))) (q (q (q (q (w 0x27f4553473d944e 0x287c36c89c51732 0x1b744d983c3023e 0x3c1250fc6df132a) (w 0xf0c2218a2793fa 0x16ac516c6dd1366 0x1b7c4ca8a1f10fa 0x20601780809463)) (q (w 0x28c458d4a4582ee 0x21f42d58ae90202 0x16042b9899f143e 0x11044b786df132a) (w 0x1b840a880809463 0x8bc29889a48103 0x40471a8e590a8a 0x2302370c95f105a))) (q (q (w 0xbc33f822b0de2 0x1b846838181144e 0x16ac36c89c50686 0x285c1e18a1f10fa) (w 0x1cf423e847b00fe 0x1b7c4ca86dd1366 0x285e220896f1462 0x193250fca2d1635)) (q (w 0x8bc300899f0312 0x38d43708ae90a8a 0x257c4168a1f0202 0x1b744d9847d08f6) (w 0x11bc4df86df132a 0x1cf6220896f0e7a 0x1cf227bc11f09ed 0x285c27b887d0e5a)))) (q (q (q (w 0x1b7c4ca83c31462 0x1106220896f00fe 0x3482396c6711a39 0x215408585b70886) (w 0xfdc460473d8882 0xe7422f891f06d6 0x1cf439f887d0442 0x21540018939077a)) (q (w 0xfdc48f473d8882 0x1bc443e88c1073a 0x24e41de81010216 0xe7622088550006) (w 0x27141ce873d137d 0xe761638b150db2 0xfe0de803f11c5 0x110610d85810bf9))) (q (q (w 0x9f42338c5d12c9 0xafc15d834906b6 0x14343a0473d99c6 0x14c408284e71842) (w 0x120e0308482942f 0x287e2338c6b0e45 0x1cf415e824f0692 0x1cf62418d8f19c6)) (q (w 0xe542f781d912f5 0x5840b282390736 0x2774286834682cb 0x308c50b81651842) (w 0x120c6c78349056a 0x1aba0b2c6e70e7a 0x23de47b86b51afa 0x5842a183230729)))))) (q (q (q (q (q (w 0x23dc2978c210b36 0x1c9439e848309fe 0x59415b824f0a1e 0x2f9a0b2c6e71b1e) (w 0xd244df473d84ae 0x1f3a47bc281056e 0x4bc18a8095172a 0x6540d987ce942f)) (q (w 0x197c22d4a2d825e 0x28b46b646518ca2 0x23c01f465f8332 0xb7c09786511012) (w 0xbfc01f46518cbe 0x2bc4048a1707d6 0x197c16f812f0ca2 0x27142cc88e8807f))) (q (q (w 0x198c16589951b72 0x8240de42cb807e 0x13ec6b682cb1a8a 0xfe32f82df007e) (w 0x19843e7827111c5 0x35cc16f81b1032a 0x3020d8c03f025e 0xc5417484f101ce)) (q (w 0x1f3c01e8d650062 0x26c0e081950322 0x23c4e44031825e 0xc46b681990aaa) (w 0xfc50181b1035e 0xf667189648063 0x165401fc47b1349 0x318c38586bf0c26)))) (q (q (q (w 0x9f412041af8686 0x1c944c5824f06fa 0x11f42a485948363 0xc7c1cb410f821e) (w 0x6c411e827d05ca 0x135c28489a50ef6 0x6c61a181af0cfa 0xe5c09a827d0e3d)) (q (w 0x349a104c8111d36 0x1e8c3fb423d8bfe 0x4ec09c84ff08ce 0xb2e2ef86b08483) (w 0x10941b78d471235 0xb7e22f84591032 0xb9646188f110b9 0xbfe0b3850302d1))) (q (q (w 0x21da18fc61f115d 0xd5c3c243eb8ce2 0xaf44da83628a07 0x17bc06685ea8a93) (w 0x20f41de8832819b 0xda44ae45559426 0x197e1df8afe8ca3 0x2122330c6df1121)) (q (w 0x141443046b18dbe 0x1dee09d8c9a8a0b 0x1e1606689810bdd 0x14d629a813f0aad) (w 0x17da2abc5811711 0xa543c747f78af2 0x10e410b86a68f1f 0x45c5ca881d086e))))) (q (q (q (q (w 0x23c62dd8c9e91d3 0x8944dac5290375 0x207419d8eee9407 0x17dc3888715087a) (w 0x17f250bc56f01c6 0x84c0604a2d8b32 0x17144784213844a 0x1fc2c0817e91e3)) (q (w 0x88c5c688149463 0x15e40c0400b8016 0xd946ef4815844e 0x21bc71488b486cb) (w 0xfbe1f883ef11aa 0x7b245ac22502fd 0x291e05b8b9f0416 0x37b40f68a3f0415))) (q (q (w 0x10cc46241ed8772 0xd9410580c11bfa 0x1cc52381ed04d2 0xee451741ed8772) (w 0x82c51487ee8417 0x248a0f6c1ed0772 0x7b4471829b052e 0x10f45dc41ed9572)) (q (w 0x3bac6f6420b91c6 0x238c0a683b904be 0x97e105807903da 0xd9647184351bd9) (w 0xe841b2825f1bed 0x5241dc820b1772 0x1cec66841ed83da 0x97e2738c4b0417)))) (q (q (q (w 0xecc51c84330071 0xe61d9814d074e 0x38d20a6c3b31c0d 0x5be1d9816f0486) (w 0x90e6f585a91635 0x30402b822502ed 0xea413c82a30576 0x41c38485b886cb)) (q (w 0x17c39489a50f7e 0x52464d8ddd0b22 0x180c30083650262 0x14b42a1861709d6) (w 0x90c2b78ad7133e 0x2ffc4af882d0766 0x11d41258acd0202 0xc5c28342439386))) (q (q (w 0xbc43e80c109ee 0x18044d28181020e 0x17c03284eb0c06 0x150c30b859100ae) (w 0x14b456b8c9b1bba 0x267c09881490dca 0x4041218e09029a 0x20b41d98475159a)) (q (w 0x90e12589c312be 0x124c3d08765137d 0x104029836592be 0x326c59885d5091a) (w 0x37744cf80570dca 0x14e4098814902a2 0x90c4b7824b0c16 0x227c36989c30072)))))))) (q (q (q (q (q (q (q (w 0x47c017822a8867 0x3772115c17d02fe 0x193c11580570b1a 0x227c01c83b3088a) (w 0x38d40a6422b8da6 0xecc219822b0f92 0x10ce6fd8e348457 0x182c029443d829a)) (q (w 0xa8c1f083a480a7 0xbe0f3802f0182 0x43c01786e10301 0x133c26a85a3137e) (w 0x10443e805306ca 0x3774246805709ee 0x5240a8899f1662 0x8ac4ac843d0262))) (q (q (w 0x270c30585390766 0x1b4c121896f0496 0x1422020c039113e 0x5dc2ea81311dee) (w 0xd64611802f0b0e 0x26fc6a086e50766 0xea2017c24b12be 0xbc5ab81710546)) (q (w 0x267c2c083b302de 0xafa017c96f0ae6 0x2912029c057158a 0x33320b7c3b30866) (w 0x1cc439d86a10caa 0x29d20b8c0690e66 0x17540b880c7128e 0x52464d8ddd0bb2)))) (q (q (q (w 0x1654029816f0262 0x350401785ff1502 0x16042b9899f0dca 0x92c121896f0082) (w 0x20b401c83b302ba 0x1b4c4e1889f12be 0x279c6ed89c4805f 0x22d2020c3b30db2)) (q (w 0xe8419b80c116ae 0x5fc2468e0280a7 0x3045ab8225053a 0x2c54017804082df) (w 0x29646de402f858e 0x24d2020c0170526 0xee4618800b03da 0x28d4020417190ca))) (q (q (w 0x2f02020c9c30772 0x36f448d80791b86 0xee40b881491482 0x10400589351386) (w 0x37841c640419136 0x226c00783b911be 0x28ec75e8eea82e3 0x24d432189c30772)) (q (w 0x226c0b888bd0016 0x190c49a41718082 0x10445e889b0016 0x28ec6ec81ec8083) (w 0x270c1dc81710082 0x10644d800b126a 0x2144613809d1269 0x8a422e41718082))))) (q (q (q (q (w 0x89444a845c844b 0x3d409d8536844b 0xedc1d7883681eb 0x22f436988a08457) (w 0xa4e0fd8ae48487 0x76a14ec33f124d 0x324445d4365886a 0xea66ca88ba8743)) (q (w 0x72445f83ff10b1 0xecc453838d0db2 0xd9446043b9916e 0xee472d86d9140e) (w 0x1b641b243e1916e 0xe8415b43659182 0xf841b283a504f2 0x22dc1d983b90496))) (q (q (w 0xe860ab88ba86cb 0x14a1dcc5811405 0xd9445040538b02 0xf8636f88a086cb) (w 0x1e3a1b2c3651166 0x27ec1b2443386f2 0x10f6067897686cb 0x115a1b2c3651181)) (q (w 0x27a40c041dd83ba 0x160405b807b02de 0x1b7445044d58a5a 0x22ec33888b909cf) (w 0x13de750885889d7 0xdf41bf85db0a8d 0x1b9c4f545378d92 0x230412183651146)))) (q (q (q (w 0x2261bf80888b0f 0xcf22dcc6e713fd 0x30440e829f05da 0x230434886930d3e) (w 0x22c435780970122 0x6440cc83731922 0x6fc75088a5032a 0x1b2c125837b038a)) (q (w 0x21fc37b86011846 0x90c1b288a30dce 0xc5c2ef433d823e 0x12445ab86af17e6) (w 0x4f409f8179068e 0x60c0c880f70262 0xd9445187ed037e 0x2164450811f115a))) (q (q (w 0x135c3eb85090f46 0x4c407b413d9152 0xefc0df817b0306 0x4f445283f3114e) (w 0xcf428489a50a6e 0x14ec4508581023e 0x1af43968c63115a 0x86c27388b91afe)) (q (w 0x166400988a90fda 0x16dc42c85a90b66 0xd94451887f1a42 0x13b4460413d89d6) (w 0x22dc1108155067b 0x16a42db8859027a 0x90c43f84eb1a42 0x55619f82bc827b)))))) (q (q (q (q (q (w 0x22b209ec13d1175 0xf0c74785571afe 0x86c4538def026e 0x229c1ff88b710b2) (w 0x4de09e84eb0e02 0x10f6357843d0d59 0x1c046a4833d1149 0x290c42c433d826e)) (q (w 0x129c452881907f2 0xcf446083bd1286 0x13ac5a6813d026e 0x4dc080826e826f) (w 0xdec1be8244827b 0xd9445188a90fda 0x15044fe8d94848b 0x22e445d8671144e))) (q (q (w 0x4dc08083bd027a 0x230471e81da827b 0x21641c68e5b04c2 0xf0c15681010e02) (w 0x4f445383ff116e 0xdf438d413d826e 0x1c1404486cb0222 0x9be29f802b0c1a)) (q (w 0xa142ef86af1175 0xe641cd84470826 0x269426b80eb0fae 0x1c2c63186c30df2) (w 0x1fb4015847b04de 0xd0c09b83ff1152 0x90c1b288a30dce 0xcf609e887f0006)))) (q (q (q (w 0x1b1429885950361 0xfcc19e8ce90a86 0x1b9c45388a90fda 0xd94451813d10fe) (w 0x161a19ecd170486 0x228c09b837f01d6 0x1af445d44d786ca 0x1fb445484d7134e)) (q (w 0x135e2d981370a82 0x16543818089134d 0x22e2275c5ff0c26 0x21fc19e84e709ae) (w 0x16cc275433d827a 0x139e1bf86a289af 0x8601080290575 0xe82275ceb1134d))) (q (q (w 0xe861d481370a82 0xea6362853109d5 0x21640828ea11069 0x150c2d985b7134e) (w 0xcf445487ed0752 0xa4125813d10fe 0x20d2275c1370742 0x13de082810709ee)) (q (w 0x14de37b86f90a11 0x42c29b82450d95 0x1c941c683bf106a 0x14fc23d860f09ee) (w 0x92c014824f09d6 0x1b9c45487ed0742 0x4f443f81370202 0x111412183651146))))) (q (q (q (q (w 0x4de4508d17067a 0x184c26885ff0bbd 0x90e0f78c74827b 0x916356831d12ed) (w 0x151401580eb0221 0x1d2c3a98e1b0a86 0xc712823f09fe 0xd9636c88a0867b)) (q (w 0x11fc015802502d9 0x11fe70b82bc8743 0xe62116c2030459 0x36da275c23f082a) (w 0xa2e4e5828b0826 0x269227bc69119c9 0x141c0a042f985f2 0xe5c1be82b28283))) (q (q (w 0x1abc35a83250bce 0x5044ea84130696 0x29f4373847b08fa 0x105422745878a5a) (w 0x104c709459583e2 0x182632d86088bb7 0x93c1cd80c70481 0x82438f8811064e)) (q (w 0x2fcc28784910f42 0x82637382850996 0x183e2c082270301 0x190e38a884b1031) (w 0x30c483464f8ad6 0x1a0c32887968cb7 0xd9409b88be8ca3 0xe6a09bc3e11166)))) (q (q (q (w 0x16041c4436592ca 0xf862ea82b28713 0x22022aec5650ab9 0xd5453d46839a62) (w 0x1a7e107898886ab 0x19b423a8cab13a1 0x14bc4d246a38d02 0x23fa370c5430a62)) (q (w 0x166c2a147039d46 0x7c410187228e13 0x17cc2c885f08e37 0x1e5e304873a8f1f) (w 0x1efe4fd839d11c5 0x116422f842f12a1 0x2e6418f887c8f93 0xfdc09b86df10da))) (q (q (w 0x122c1de86fb0ce2 0xc7e43981c310f6 0x17fc23a847b0311 0x20e26180828313) (w 0x1f244ae842d14a5 0x1e5446e448b878e 0x34cc36788d90987 0x238a3ebc6ef17ba)) (q (w 0x109418047ed93f6 0xc0459088c48603 0x19c4471864f0b52 0x23743778bdd1a66) (w 0x134c466864711b2 0x1bac23048358dea 0xc0448d48598bfe 0x34cc29688e310b2))))))) (q (q (q (q (q (q (w 0x191c46c86ef17ba 0x134c41a88d50dea 0x1fb446188cd0dea 0x2f842ce81ae8603) (w 0x1bd633886478b52 0x6be38586f9035d 0x34cc46c86f50c85 0x1fc45d788e30d9e)) (q (w 0x20dc46e88cd1192 0xc041e488810796 0x190e3d184fe8603 0x1c4c34884cb0975) (w 0x36b46a147ed886e 0xf3436788d911ba 0xc41b8bdd119a 0x238c38886911a66))) (q (q (w 0xc063778301118e 0x17f209ec13d0d5d 0x16f45ef48358a22 0x130c69948598b92) (w 0x130e18086ef17ba 0x216a43fc52d139d 0x13bc1ff8bdf0b7e 0x285c21b82130376)) (q (w 0x225647184450e2a 0x16dc2fb821b10b5 0x225446a887f0b32 0xc043778d3317ba) (w 0x130e36687470986 0x89c47186ef05bd 0x130c46383cb0fae 0x236418086ef17ba)))) (q (q (q (w 0x20da1e5c58305bf 0x51c46344c38006 0x160e3388b2c828f 0x119a31cc639028d) (w 0x1bac4ff89f30c0e 0x27ec0a346eb850a 0x10941cf88c490ff 0x2cc13c87150816)) (q (w 0x134c376813b028e 0x12344e6439f9186 0x18e443f88c3073e 0x15c446988d50a5a) (w 0xe7e3eb88cd0af6 0x134e08285b31315 0x150c6748dcb021a 0x15c623a852d1592))) (q (q (w 0x1fc436788d9175e 0x23342bb88d311ba 0xe7c2b688d50afe 0x1fc42b88bdc873f) (w 0x236418088dd0dde 0x5aa2b6c39f0d9e 0x15b46994571834e 0x23642468e1c8adb)) (q (w 0x6ec28886cf1372 0x234c38a88190452 0xe7c18081470da2 0xc043eb856d11aa) (w 0x22bc09b4147873e 0x16143eb88cc8603 0x51c41b82df0796 0xea42a141478d9e))))) (q (q (q (q (w 0xe7e23a8d8f05bf 0x4da0a3c14711c5 0x207438c43cb90d2 0x15ee2d68cb08adb) (w 0x2694082817305fd 0x363c74385b70b42 0x2d3c015811082e7 0x35145ef42ff95d2)) (q (w 0x20403d8b8c8aff 0x5441db8d2f1976 0x5461fe88c68103 0xb6a22ec22708b9) (w 0x2d4c35642db8c0a 0x18e633c86ae8b0b 0x173665485cd10d5 0xb862e685c905c1))) (q (q (w 0x137626c84dd0ba5 0x4da2e6c48d17e5 0x25cc01e46cf84d6 0xd2434b86ae807b) (w 0x120c3388c6308ce 0x21323ebc2850e7a 0x16042fb48698006 0x21fe51b886490d7)) (q (w 0xb8244ac6d3028d 0x1b544de48a18b7e 0x4ec6338e309147 0x229e2768918914b) (w 0x1ba2454c6dd11b9 0x230a135c64904d6 0x1b8c57846498732 0x22b62b5884a8dd3)))) (q (q (q (w 0x22c635a831d0d59 0x3a1a459c33d0731 0x2a245ac47b1666 0x215421a883b0856) (w 0x2a641b88cf1722 0x162a45bc273026d 0x18ec253458b8a52 0x125e24b8112894f)) (q (w 0x2e92168c24b05a1 0xd44560463b8cea 0x20dc2658cf89173 0x314418d84669177) (w 0x22f60b0815f0042 0x22fe6d2802312e1 0x26b20d0c19f0341 0x28244d948c18996))) (q (q (w 0x132c2dc86c7153a 0x120c01186ea919f 0xd64142828b1cbe 0x1cbc0108bec9247) (w 0x249e3d087a70e3e 0x124409c83490c85 0x27cc303804d117e 0x143c72f85b90c5e)) (q (w 0x190e14284830dce 0x250e467860b1df5 0x1aac3ef85a50e15 0x1bac01684af0a2a) (w 0x22f40b6834911b6 0x18140338da50cde 0x12409c86bf0c0e 0x16e466984830c86)))))) (q (q (q (q (q (w 0x1b9c49189f31cbe 0x2c46784515850a 0x2af401083de8b4b 0x112c55e46438196) (w 0x1d6c32188bd0b4a 0x4e402482850cde 0x8467549238636 0x1e9c38f872f00b6)) (q (w 0x4e449184910f42 0xa1402488bf0636 0x18bc66986071247 0x143c4f98e5f0b72) (w 0x233c30582850dce 0x145645d89430a2a 0x250e142813b13e5 0x190c573802d0dd5))) (q (q (w 0x19c467860b1246 0x249c248875b0cde 0x181c66988bf0636 0x143c02481390b72) (w 0x397c4a185150c5e 0xa144f988bb0dce 0x8441978d088a2b 0xefc22c845712ba)) (q (w 0x190e2658ea68423 0x3043b480c30d41 0x8c174819104ba 0xf9c4398137056e) (w 0xffc1fe844707d2 0x1241f98413122a 0x181c14289f303aa 0x26c4669840b0b72)))) (q (q (q (w 0x314a375c4cb0c86 0x197e750865f0496 0x197c43983f90835 0x24c4205828511b2) (w 0x12428a872b0f26 0x334c14289f303aa 0x1bac26586431362 0x404586898c8f27)) (q (w 0x23641df838d0dbe 0xc6c15b88bb8496 0x22ec06348cf9262 0xa1428a88cf0f26) (w 0x26c466985b90d8a 0x132c37589310c86 0x1bae2658efa8c87 0xadc063831b0b49))) (q (q (w 0x22ee1eb89848f27 0xfe443b865f11b9 0x24cc45d89191146 0x11fa451c40b050a) (w 0x124428e87a70e72 0x188245dcb030d66 0x1ab4331831519ea 0x124424f8519008a)) (q (w 0xc6c1ad872f0f4e 0xab437788bb067e 0x17c40d48980808b 0x167c20441a98bd6) (w 0x1aac5a9859d0b26 0x13143c483dd0352 0x6a618d835b096e 0x6a415b802307bd))))) (q (q (q (q (w 0x228c022813f0aa6 0x132c72f851502ba 0x75402486e70c5e 0x1afc669828513e6) (w 0x16e430286070d8a 0x6a2022c1370c86 0x6a60ea80490aa6 0x6a424e80e90fdd)) (q (w 0xadc3c984b70eaa 0x92c139826504ea 0x14540ae8137008a 0x124373862f1cbe) (w 0x334c14289f303aa 0x181436286bf0d8e 0x3b92022c6430b72 0xa1402288dd06a2))) (q (q (w 0x17c2022c6430dba 0x1e9424841a98846 0x140c06480650352 0x129422382bc80cb) (w 0x1f1c3d381a90922 0x1124032872b0e5e 0x104c0ea8049050a 0xa144f986e70c5e)) (q (w 0x13fa032ccd3008a 0x8c15e872519c2 0x112c3508d3a84cb 0x154c132835906ae) (w 0x104c0328197027e 0x1240ea8607008a 0x397c2dc862f19a6 0x11614286e713e6)))) (q (q (q (w 0x234a024c73509fd 0x123c31740658146 0x9ce08f8e8484cb 0x11fa13ac8a91181) (w 0xaf406484a50092 0x13420983590d66 0xd5e51084cc8637 0x10743928021004a)) (q (w 0x36a21eec35b098a 0x1acc01186770192 0xd5a1eec3dd0d5e 0x10743928021005a) (w 0xaec15e835b098a 0x24c4132813f07ba 0x397c2658045125a 0xc6c02685b90c0e))) (q (q (w 0x1b9c31789f303aa 0x14540ae827519a6 0x1b744694265850a 0xefc22e431b8db6) (w 0xb4510831b11b2 0x145409f87250042 0x397c20584cb008a 0xaec13285b90c0e)) (q (w 0x7541ad84ff067e 0xaf41a48cd313e6 0xa1413a862f009a 0x412e413f8dce) (w 0x1d543b5813f093a 0xd6c25b834909fe 0x132c15d82bd06a2 0x1342dc86070d8e))))))))) (q (q (q (q (q (q (q (q (w 0x1b9c31789f303aa 0xa140ae827519a6 0xd6c60e40018a2a 0x147c3dd847e809b) (w 0x1abc3598677094a 0x89c5aa404d809a 0x574022804d067e 0xa14373862f0a2a)) (q (w 0x9d4132800119a6 0xefc45740018dd6 0x10bc1ba8224809b 0x3e40c040bd817a) (w 0x15bc51e413f82fe 0x628a80450002 0x238a022c40d1271 0x1140eac87d0cbe))) (q (q (w 0xdec54e840b050a 0x1d5c161422587f2 0x89212ec52f1c36 0xdec54e840b0e2e) (w 0x26fa112c0010d22 0x22f2132c40b16fa 0x14bc00986cb0c0e 0x1b9c42a848319ce)) (q (w 0x1c5c0008693050a 0x1a4411282651966 0xa141cd8d1f0002 0xdec54e84190816) (w 0x1b9c1c786fb187a 0x99660d8a9c844b 0x1f5c6cf427586f6 0x9d442a8995137e)))) (q (q (q (w 0xdec142839b0002 0x1b9c1c786fb187a 0xd40424275844a 0x15340bc84bd01be) (w 0x15e42e381210bfa 0xd44f7885a806b 0x37e03282270af2 0x24ac430821b0069)) (q (w 0xe6c09882ad01be 0x89413a83f906f6 0xd6373828503be 0x2a742058b7d0001) (w 0x1c5c1dd40df86f6 0x102c0008691006a 0x902112c37b153a 0x2f4c35482758046))) (q (q (w 0xc6e14284830be2 0xd5e0308cfd18a1 0xdd623284690c59 0x1ed429080670a91) (w 0xc6c05886a10f06 0x10642f884e506ae 0xaf218dc28506ea 0x3164c080c50196)) (q (w 0xdd4354851904e9 0xb0213ac2850906 0x325c15e42c181be 0x58e14281e702c6) (w 0x16b42d480f50f2d 0x17cc3c787c50f86 0x314207ac13b0352 0x19540ac8061019e))))) (q (q (q (q (w 0x3d42f182750e16 0x271437d81630636 0x37c42a80450582 0xe6c68f81df0002) (w 0x1064205838f1536 0xdd4112837b153a 0x752067c6e7050a 0x33c142840b07f2)) (q (w 0x1161bd8a9d008a 0x1cac3e285dd0199 0x151470d87550ea6 0xeea0accae91842) (w 0x4da022c0df008a 0x1fc02840df861a 0x4da0b1c2cd059e 0x1b644de41d585d2))) (q (q (w 0x38a409b83fd03bf 0x122c4df427591ba 0x9d613a89330583 0xc174c6df131d) (w 0x2374186c275109e 0xba446e431b9266 0x23721bac00306af 0x242a18dc31b077a)) (q (w 0xc6c49988d1085a 0xc50888dc8777 0x9d442787010776 0x198c4c381368777) (w 0xcd437d8b9907ee 0xba457187111232 0x24cc468822106d2 0x23741dd89bd061a)))) (q (q (q (w 0xc3629c835685d3 0x263c00187c91265 0xba413a884f061a 0x237213ac9bf0636) (w 0x9d443b83f903be 0xc360858ae885d3 0x246218dc47d1c71 0xba64df880305d2)) (q (w 0x24ca19ac4c9026d 0x142c0dd435787fe 0x2b41b8880886d3 0x26fa1ddc3c30942) (w 0xb041ab43dd894e 0x1b644de827510ee 0xc50842c191ba 0x1c04160884f06af))) (q (q (w 0x35ea174c2e911ba 0x26b44c7810b0636 0x7dc15686dd0dbe 0xb0442788dd0b62) (w 0x9d443b82e9137a 0xb041ba884e84eb 0x23741de83dc8583 0x9d613a82c11266)) (q (w 0x20844d6847d0361 0x1b9c13a889912a6 0xfe420086dd0583 0x42c0098be10a96) (w 0x1c7a174c98f0b6e 0x22943d08b1300b6 0x2cc41be837f0926 0x201218dc13b0842)))))) (q (q (q (q (q (w 0x90c4b2437586f6 0x25cc45a8343134a 0x9f43a189ad1b1e 0x254c410839b04f2) (w 0x16a45f082751132 0x25943c9867a8487 0x269c597861109be 0x26b46c788b50c8e)) (q (w 0x226400189531042 0x16a45f086e704ea 0x193c12181390dba 0x127c18d899906ea) (w 0x9d444c89531042 0x90e00189330dce 0x20842d4839f19d9 0x263c121896912a6))) (q (q (w 0x229a18dc2751132 0x25940aa437586f6 0x19ec205818b08b6 0x19c37389530cb6) (w 0x24cc1ba82751132 0x41457a41558006 0x12bc2cc89d886eb 0x8840aa84770716)) (q (w 0xdd400189330636 0x21dc121896900ce 0x263c13a889905d2 0x90e7488e7882ab) (w 0x22644d68b2f0ffd 0x5544df42e984ea 0x1c940c584fe82ab 0x94c477834f0682)))) (q (q (q (w 0x19bc3ad8da5171e 0x106a0c5c28500ce 0x18b424888cb03b2 0x1e8400186c706f6) (w 0x26da18dc3270f22 0xe6c09c8467069e 0x94c38f83270636 0xd0612682850a1e)) (q (w 0xe54316813b0921 0x1c7c3d083411b6e 0xa142878253049a 0xe6c408831a849b) (w 0x28402d824111de 0x62c12682bb018e 0x1b9c142850f0002 0x319c0c3871e80b7))) (q (q (w 0x143c1cd837d0636 0x32c2d24187850a 0x62e0018ccb0046 0x4e40c5820919d9) (w 0x419381870276 0x226402d86e7050a 0x61e410895304ea 0x1e8418e818b0e3d)) (q (w 0x4ec09c8491117e 0x36dc1ca837d0c5a 0x143c0008187153a 0x226402d86e7050a) (w 0x4e6410895304ea 0x33b41cf847509ad 0x208437381550272 0x263c13a889912a6))))) (q (q (q (q (w 0x5561d485468273 0x16dc0c3c1fd10ed 0x23ec4c780031266 0x1844690818b8272) (w 0x20841258e2d02aa 0x1b744d68d8f12a6 0x24cc09c88fb075e 0x9d444c898f0006)) (q (w 0x26940c58be082ab 0x38b400989531042 0x24cc09c88fb075e 0xd8a0c5c98f0006) (w 0x18ac120c2b70142 0x1cec3c0818b04fe 0x254c71680130726 0x19f43358d8f0bfe))) (q (q (w 0x226437181551502 0x4dc36e89ad04ea 0x24cc09c88fb075e 0x9020c5c98f0006) (w 0x1e0413f862b018e 0x31e371873b134a 0x61a120c41f054d 0x31c2d08e590216)) (q (w 0x98c138801d01d2 0x2a04335867d0316 0x26b42ff8d8f02aa 0x254c41081370dba) (w 0x4e447d80031266 0x31e13a8899131e 0x22640638e0b19d9 0xa7415b40c784ea)))) (q (q (q (w 0x35ac12a82790546 0x21dc48c89ad083e 0x226420083f70dba 0xc49983af04ea) (w 0x61e0fe813682ab 0x4e447d80c702aa 0x31e4c780031266 0x32ec327813119a9)) (q (w 0xe7c4cc8969137e 0x21dc08585b71dea 0x26b44a98821018e 0x4e447d83af0dba) (w 0x22644c780031266 0x77466040c784ea 0x328209cc42b1976 0x31c0ef415580c2))) (q (q (w 0x62e2e189f6818f 0x77e2a286c5181d 0x11d4021807512d1 0x9c404a82df08de) (w 0x4bc474801d003e 0xffc1f988771232 0x1b744d683fd026e 0x254c41089bf04e6)) (q (w 0x16a442782751132 0x2e0c6bd401d937a 0x361c6bd40758b52 0x17ec4cc41fd80ea) (w 0x26fa126c6e30dca 0x2b544e342538956 0x23ec137837b0582 0x16a44a9882104a6))))))) (q (q (q (q (q (q (w 0x93436580e9165e 0x1834427847512d2 0x94e382853f135a 0x15cc25a85cd11f5) (w 0x9d444c80810bf6 0x20412989988103 0x4041c68ebb049a 0x209c0fe847512d2)) (q (w 0x26b46c48b2f026e 0x93642785a9077e 0x14c439280811b21 0x15144cc85090d76) (w 0x209c1268ae91842 0xd0c6c48b2f026e 0x16a445a89531042 0x7f423a896908fa))) (q (q (w 0x1b744d6884f077e 0x764de801d1266 0x1c5a040c22707b5 0x13540b788190976) (w 0x193c2c0846f1332 0x95470589690c36 0x4dc37382e9165e 0x20402680bd11f6)) (q (w 0x22644d68227077e 0x26f436e89bf04ea 0x327a040c84f003a 0x86c12185bf0b96) (w 0xfcc48c83ff10ee 0x20449983fd026e 0x20600e89bd109e 0xb6205ec81f026d)))) (q (q (q (w 0x2a744778131179e 0x31c36c808082df 0x31e6cc8081931e 0x4da0fec36f026d) (w 0xdb409b424384ce 0x94e1388136849b 0x4da131c263026d 0xc5409b426784d2)) (q (w 0x9be187813684d3 0x4da138c689026d 0x24c09b42738d0e 0x26604c81368127) (w 0x4da04dc09b026d 0xbcc177427f8626 0xa9e1b58136853b 0x4da160c2eb026d))) (q (q (w 0xbcc04f4095812a 0xb661b38136813f 0x4da16fc2fd026d 0xc2c09b42e9860e) (w 0xb9e173813685d7 0x4da046c08d026d 0x286c09b408f811e 0xbf6405813685df)) (q (w 0x2eb2183ca65026d 0x208c09b430b85e6 0xc4e5c98136861f 0x4da18ac82f026d) (w 0x23ac09b431b93da 0xc161828136863b 0x4da1a0c2f31921 0xbcc4b040af815e))))) (q (q (q (q (w 0xd8e1798372869f 0x4da181c303026d 0x35cc09b436794e2 0xdb65cb813686d7) (w 0x4da01bc037026d 0x4bc09b436f8de2 0xdce4be8136825f 0x4da1c5cdc9026d)) (q (w 0xbcc6f743938d4e 0xf6e2428136872b 0x4da1eec2f31bd9 0x3a2c09b43df9cca) (w 0x106671181368813 0x8c2037c06f026d 0xbcc0ed423185e6 0xbce17989e083b7))) (q (q (w 0x4da20dca51026d 0x1a3409b41b38366 0x5600a8136883b 0x4da211c641026d) (w 0x278c09b44478c4e 0xcce19981368897 0x4da22ec9a3026d 0x30c409b4465904e)) (q (w 0x346068813688d3 0x4da188c311026d 0xc409b448391d2 0x121630f81368063) (w 0x4da24ece83026d 0x9ac09b44a190fe 0x136026813684d7 0x218209bc3f31aa1)))) (q (q (q (w 0x24c20e4c3f90392 0x19c406344a590d2 0x12be1fc891a8957 0x9fa25ac7eb1081) (w 0x12d225bc33501ae 0x2b32008c0190022 0x1b8225ec47d021a 0x185c33982390c06)) (q (w 0x8e6611861b159a 0x225a0c4c47d0311 0x2632262c8b70486 0xc41c44a5894a) (w 0x139a264c8e711e6 0x141a0d8c1b1050a 0x13361168c2313aa 0x135629881070a89))) (q (q (w 0x135e1bd823f198d 0x4226fc475134d 0x9d444c40118036 0x210c00189628037) (w 0x214c001899289cb 0xb862de82e08a2b 0x82610482850e79 0xc3a290c09b0389)) (q (w 0x28ac204453f9416 0x84a204c12f1b82 0x27ec42e45478676 0x109c16c84568a93) (w 0xf2e1db83cb12ba 0xfdc42f842508b1 0x70c43d82270602 0x217c242841c8603)))))) (q (q (q (q (q (w 0x218c3f2822500b6 0x225443c83011062 0x16c253885680b7 0x2e1202dc54910b6) (w 0x896000885f0d22 0xebc42b885d006a 0x225443c805b077a 0xd642d81c310f6)) (q (w 0x215c42e80cf0449 0x216c1de83af077e 0x16e44a887910fa 0x1b7443986f510ed) (w 0xd442d88630fca 0x33e0e1887b10fa 0xc2406980830abd 0x1f6c16682cf01f2))) (q (q (w 0x9bc13480370552 0x2ba4690886f0cc6 0x90c1b7812d0202 0x16c2d4885b054e) (w 0x21f401a838f02ba 0x33c42b81c310f6 0x1b746c48872806f 0x216c01b8e5d0107)) (q (w 0xd40e1887b0b52 0x217201bc05b10fa 0x21f442d80370272 0x614041403780b6) (w 0x21ec2d4885b003a 0x21e443e80350386 0x7601b805b112a 0x14ec3b6837d0d95)))) (q (q (q (w 0x184c04482330412 0x1b8c2ff8a8115ba 0x100c3c682c2806b 0x11a451c81a0806f) (w 0xecc1f48a0706ce 0x345202dc43510b6 0x2a82041c85b07d6 0xecc01c8ac300a6)) (q (w 0x4c432583668073 0xf0c2348a310fb6 0x215c1328a3c80a7 0x2b8c5a3821300a6) (w 0x15bc37186c310fa 0x21f2029c89510f2 0x5bc067c40b0e32 0x21e400086910dc6))) (q (q (w 0x8bc3b640d3912a 0x2a0411987db0112 0x3a3c5a384690bfe 0x14c06988570786) (w 0x21741f9885f07fa 0x1b8c43187e50072 0x216c041889510f2 0x218400188310ade)) (q (w 0xff47474039803a 0x20c42b780d310ae 0x20c4338add0006 0x2172029c01d10c2) (w 0xe4027805310ea 0x7443080031062 0x16c43e403990b6 0x20c41fe805d00a7))))) (q (q (q (q (w 0x34e00e88610006 0xab4124843704ed 0x1f6c3b682c106ce 0x1b2c044811906fa) (w 0x8cc1258707071a 0x21cc2ff8a811b12 0x218c3f284690dba 0x217c42d852d0dc6)) (q (w 0x217443e808307e6 0x20c401c886f01a6 0xff444a88790006 0x21da01cc01d10c2) (w 0x2242d089a50d26 0x1b8c43187e50e16 0x3e6041889510f2 0x1c1c58484e71349))) (q (q (w 0x11ec07c86f90dee 0x17fc309823318c6 0x20c37188630fca 0xa1444a88790002) (w 0xe41e188571a2a 0x20c4069885d10b6 0xe600e88610006 0x36241e181b110ad)) (q (w 0x150c01586dd10e6 0x2e6436086f91a42 0x4dc02e805310ba 0x216c01c85a907fa) (w 0x20c437188630fca 0x21e400e88610006 0x163a00ec083112a 0x175463d40398766)))) (q (q (q (w 0x1a40cb814480a7 0x113c53a81cb040e 0x1ccc1bf88ef0006 0x2a7440887630ea2) (w 0x8e1428023057a 0x7600e81c310f5 0x185a02ec70105c1 0xfe35f86ff007e)) (q (w 0x31b2069c6fd1295 0x2eec4c040b18162 0x15cc2ad40f98e8a 0x4de2b78a0e825b) (w 0x30aa09cc3e11349 0xe320a2c75f0cfe 0x217a0b7c7db0232 0x199c5cc419789da))) (q (q (w 0x17ec41541a18dee 0x6c61bc807f0866 0x81e56b8d871afd 0x70c43d83f7032d) (w 0x21ec43e83fd10c2 0x6145cc41978386 0x21ec43b86fb10b6 0x20c43d41858386)) (q (w 0x1b7442d40838386 0x136113804c8413 0x1b9c1bd842110dd 0xebc433885d0c9e) (w 0x140f38485095a 0x824439831f10ae 0x20c429c88630fca 0x216c0cb8185009a)))))))) (q (q (q (q (q (q (w 0x1bec041870b0b32 0x21e443b84ed10be 0x20e0e1887b112a 0x21840e183f310f5) (w 0x283c0ad41858106 0x10e403d817f027e 0x2b8c38c856d0426 0x741ac86af0d22)) (q (w 0x19c410388670b02 0x21dc42d81c310f6 0x5ba03dc0031062 0x1ec42b82430846) (w 0x7436e846910e6 0x61442f805b10b6 0x20c43080031062 0x30c2b6407b832e))) (q (q (w 0x16cc3dc84df0a3e 0x218c3f281af0e4a 0x1a4435a86bd18c6 0x21ec1ac86710d5e) (w 0x1cba09fc8770386 0x30c22783990396 0x1b9c3f2856d019e 0x177c3ec889510f2)) (q (w 0xdfc29885db0c12 0x19c43578691027e 0x1b9c00e81c310f6 0x61442f805b10ba) (w 0xd6444a8879032e 0x216c03d83c310ae 0x218443b80031062 0x1aba00ec87d0106)))) (q (q (q (w 0x215c1a3872f0bb6 0x1b0c1e182c309d6 0x2e640d08d89116a 0x742ce8a7d0b52) (w 0x1b9c10488730ce2 0x61442f805b10ba 0x20c43080031062 0x21dc43187e510fa)) (q (w 0x21e442d81c310f6 0x9aa00ec197112a 0xa74187405b854e 0xa8c15083e70446) (w 0x1ee20f8d6b0c66 0x7600e86df10d9 0x184c12c825119ed 0x75c0b540838c2a))) (q (q (w 0x205c0fe826e819f 0x7600e885a827f 0x11141e38a131101 0x22141de88c482df) (w 0x19c42db81ae82ff 0x318c3bb828e830b 0x95414680a105ba 0x2a0435781978cea)) (q (w 0x70e12a867506a2 0x1ad415c8cef0a3d 0x1edc4df8279067e 0x1cec20f8d6b08aa) (w 0x7423a891f0442 0xfdc2d485b30b42 0xb740a284010c36 0x5164af82550cfe))))) (q (q (q (q (w 0x61c00e85b71b11 0x27141d781450ce2 0x26fa0a2cb15137e 0x13820c3c89f0592) (w 0x186c67785df08fa 0x95400186751cce 0xafc14089bf05ba 0x240424f82b71532)) (q (w 0x26540018855005e 0x227c1a682550dbe 0x2d4a104c9b3073a 0x16542ce81e713aa) (w 0x2154220836b0342 0xfcc48f86710006 0x896288895f105a 0x3a43e780951c31))) (q (q (w 0x310c0d7824b08de 0x4bc112859902ae 0x19c41f986b5123e 0x7446b86d9138a) (w 0x8244df83591bd2 0xc42a802f1202 0x20b422286df132a 0xe7444f89b312be)) (q (w 0x6be5c389be805f 0x89648f82098df6 0x13540c242658062 0x227c4af882d04d7) (w 0xb1c00e8599073a 0x16644e28265137e 0x227c0a282c6853b 0x88400e4145873a)))) (q (q (q (w 0x247c00283f90543 0xa8e6f3839d113e 0xc400e85b704d5 0x26fc33886470546) (w 0x227c4af882d10aa 0x2f4151c995073a 0x8944e2829d0dbe 0x271436f89950b6e)) (q (w 0x6fc2c08b8a844b 0xc413282190b52 0x38d43e78225003a 0xa8c23283bf132a) (w 0xc64e2829d0dbe 0x106c1248277141d 0x15cc104891f0582 0x4042db8bbd133e))) (q (q (w 0x98c750838d003a 0x265415183bf0062 0x27140a2829d0dbe 0xc649c86d9073a) (w 0x16043078b4102f5 0x8841df811f028b 0x19ec23381728413 0x21540aa88f7035e)) (q (w 0x20b423e8b990412 0x2404570893912be 0x95430d8c6305ba 0x19fc60786bf0d8e) (w 0x379c01886d9138a 0x61a0d7c39d113e 0xc448081af073a 0x26fa0c3c02f1366)))))) (q (q (q (q (q (w 0x227c0c3838f0386 0x26cc0178031073a 0x742008b1a830f 0x26cc0178031030e) (w 0xc633f87fe805f 0x16641258ea10545 0x16d4390861b003a 0x26cc23a895f105a)) (q (w 0x110c017896f132a 0x26cc36f89950062 0x227c4e2802f12de 0x95c1d44031873a) (w 0x1d62d480750a86 0x25bc23a852b137d 0x61e4d989c5005e 0x7408f821b06d5))) (q (q (w 0x1d40c385990b6e 0x25bc001847510aa 0xfcc48f83fd005e 0x27140188939105a) (w 0x257c1ce889f1366 0xbe36e86d9058e 0xc61a886791659 0x72017c02f11c5)) (q (w 0x33ec00e40758b8e 0x6be2b981b0830f 0x2d7a0d8c12f0039 0x70e3e984ff0bbe) (w 0x8260ff8cef02d9 0xe420b4c39102d1 0x48400e422199de 0x16642d8854d0243)))) (q (q (q (w 0x1b343688992844b 0xa7619480c084cb 0x2932151c21b0039 0x16ac00e42a98512) (w 0xae6080811f15d2 0x1982163c6a30b69 0x2a9a166c8330006 0x22d408689a504a2)) (q (w 0x16746908be10686 0x43633f85a91732 0x1b7436f88971122 0xb3e44e87e91112) (w 0x223c3e681b30a41 0x35145ca88d11c8e 0xb045128425034a 0x9a0d9cd8503aa))) (q (q (w 0x6b4312854b0e7e 0x7dc2d4810b1dea 0x60c0d9801d0cc2 0x9e4198883144a) (w 0x1c2c2cc80d1120d 0x4ac37d860b128a 0x9c44283f9003a 0x3461668887075e)) (q (w 0x34606886dd112d 0x198c26280af120d 0x250444286fb1732 0x1bec06888911732) (w 0x9c44283f9003a 0xb3c1668887075e 0x9e017889d1066 0x1062057c12b0039))))) (q (q (q (q (w 0x141444340d184ce 0x22443ca888c8257 0x6b600d889d112e 0xba0a8c15111c1) (w 0x99c06f40ff81fe 0x1c4c01741b38666 0xb3e38a802e859b 0xb861a683411265)) (q (w 0x2282180c56f0bf9 0x20446e4309834a 0xc7e0a388de861f 0xca644380031121) (w 0xd06300866d0c29 0x2caa1b5c56f1515 0x1a0c46c437f84f2 0xea608588d2873b))) (q (q (w 0xf8646c8d7f1199 0x24da10dc21b0811 0x282401743eb8a2a 0x107625d802e8833) (w 0xbbc1538aad01bd 0x109e2e0801c883f 0x72220c3ff0039 0x170c00e43098612)) (q (w 0x12161fb891a8887 0x129e2df85cb12fd 0xe32256c4fb0ba5 0xab41d9858d07be) (w 0x88c22f44bb8082 0x12ec1d9863303fa 0x12ee0e2801c8447 0xe341ef8a3b1ba9)))) (q (q (w 0x24d45ed89c10766 0x1ea111c223005e 0xfe449a891b0482 0x10415683b307fe) (w 0x10d40174041803a 0x88c08f804080f7 0x72020cbdb1382 0x9dc12442238906)) (q (w 0x302120c2c10836 0xfb40ce84db096e 0xb04250829f08ba 0x1b6400780170dba) (w 0x1784c6 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,544996034964021289),(1,5704785945),(2,66498742336049359281397801),(3,4501537034272000925731),(4,14942159955973048942596),(5,106115154387097),(6,16980017236),(8,119860458881089),(9,68725584338964),(10,614076597166927524316241395756),(11,74960300713631727009710124),(12,14631403667),(13,917544),(14,1277980),(16,22542538678277),(17,164713781124348191151046815471914577002502),(19,76169152746272812272721960),(23,254),(24,4612194978516494032937),(25,62870636617056572025176197),(26,11145299326751744223047959579625779201849000402950),(27,262470491963644319402568286236),(28,6752323570481449033864),(29,116561655931021),(30,16118228224111743219208161148293677060),(31,167436538844779713884246411355742506369028),(32,9150409318807817355308),(34,544992183720534057),(35,92366560567303),(36,1193479192034017286),(37,64878099054599),(38,9408708771836024586284),(39,13423403111),(40,1117020815994978407),(41,436899197473169440),(42,130857454583910),(44,508929300297293829),(45,8449514115398290841644),(46,139103052759068),(49,436889297707253777),(50,1736788),(52,9740205143287027277828),(53,9740205152083120300036),(55,824258248953724972),(58,121510329843740),(61,12819325111),(64,116560380239984),(65,2190750330704098028477787865759750),(66,900812294115631236),(67,436889300727308305),(68,4501537032622934777875),(69,136351589531732),(70,79724056453164),(71,86321394720812),(73,112709673787436),(74,86321126219820),(76,112709405286444),(77,112710479093804),(78,8053596185),(79,918820095353978925),(80,61026049794084),(81,14228562004),(83,4501537032622934810643),(84,12282167320),(86,869299194237984937),(87,117110136283164),(88,33551602663442038795665414),(89,127556637737062),(92,130857454321766),(93,1071984267951915110),(94,869297544567660588),(95,12550676639),(96,11678236816),(98,1298188117510212914352748025282566),(99,14228562032),(102,53332622934033),(103,427859558866821128),(104,6899870506420291018796),(105,4353913542086423437362),(111,792727003912568876),(113,120960775757920),(121,144130033160716307),(122,1393957206630356662638354644478207282345353239),(124,10322992783698475968646925417873894343079289290758),(127,1532048),(134,309515538777341530666325712902),(135,3726656680787043393541),(137,130855172620390),(144,117108257234972),(149,9298023796643555967004),(150,118210990489753),(151,102815277228076),(155,968384431071740000),(156,90552633021741463960893533676520913425216325118115844),(158,110620881945343517501292590),(159,8707732500334737915948),(160,1182078346846480990967247469579196805022875654),(161,12913148740845991256094),(162,60755643707597870551171168),(163,2039988),(166,7969817698090406297748),(168,138551351476269),(169,7932942225441276723347),(170,202684525636165649),(171,563012082607030308),(172,1967621538212811443480300559171590),(173,963870386419851410),(177,5030602137980610115930767616057447),(178,1349348908924422015234269492124276749498523654),(180,1460447394036899638902293786656772),(183,106115288473640),(184,136351723749416),(185,6277849672538466978469451492329212394730914733227169248624646),(191,869296995079503912),(194,2535581005433850487957568239058950),(195,869297544702009372),(196,2292167331389244811841292552388614),(197,1139531114798620820),(198,869299193969549478),(199,508967238280945737),(203,34156250040720328659148841),(207,986391133604241540),(208,563012083009724501),(212,12913157748044910034974),(214,76170739305892333002432552),(215,7933005268139209949286),(216,102815276302364),(217,6272654180269088088108),(219,106114550341728),(220,359033743667864827568477904900),(221,118761215754336),(225,8032114009535237776278403963666438),(228,475423684476616318183826481196),(232,4501271293853754974231),(233,864793391425650733),(234,102816082649132),(237,138551351525421),(238,869299194036543639),(239,32644723786275775028994068),(244,247715023881969684),(246,824257699197952065),(249,184663529318678545),(250,819750800901554279),(252,508960090381066257),(254,106114751537196),(259,6789217030038075646025),(260,4169450602746106511377),(261,32040076422541273087885342),(263,88521357631584),(264,1148524020603723929),(265,95668317397088),(266,106113677910112),(269,614084757305416853784137302060),(271,88521223315552),(272,279807092532163871304199512068),(273,9408681734844694495260),(274,65289853454955023696666717),(275,106113677860960),(276,106113677795424),(277,106115288719384),(278,508960090381361169),(280,8412580081103282741285),(281,486445391383642117),(282,10773348927049614794756),(284,18777394204017965327564128991555141636),(285,144131132672335880),(286,508963389520060457),(287,53332488216599),(288,477901379161595307763547562028),(289,99517145063468),(290,18777536138788881991925838679640244230),(291,3210116310532077518877),(294,97318121644076),(297,99516876365868),(302,262468981064669255241939746839),(303,262472306053435594436354752532),(305,99516876611628),(306,16711123028),(307,92919806599212),(308,1062946280089681964),(309,2535581005434108827956737793564678),(311,1062946280492531756),(312,139104127393836),(313,130307497500716),(314,1384560),(319,1062942981554798636),(325,508963387104223279),(326,508962286250303526),(327,10847144912193109418018),(329,4169401060404647960605),(330,92919941062758),(332,96218610196582),(333,100616656707686),(334,97318255968400),(336,106113677393948),(337,88520954478620),(338,819750800968704162),(339,106114751733804),(340,31133566345105060693049379),(341,128108474212454),(344,292170473846228521325665894420),(345,164713615153442403996075804781166853144580),(348,6678410487345971912789),(352,102815814148140),(353,1837526928123854914),(355,250091696365773243590967009286),(356,4169419070403902808105),(357,906206264896276632062570922030),(358,1949886),(359,190),(360,70125113921492577663721509),(361,4705954834024183015541213575815238),(362,114912388055181),(364,106114751782956),(365,508965588677648429),(366,58830650449961),(367,97318256025644),(368,105556404969513),(370,869295895366516764),(371,96218744381484),(372,97317853175852),(373,130304007315500),(375,7121258456904314716204),(377,1026913085091373101),(380,160632054621434458046784417203111749271556),(381,62129789313061),(382,842273746169495596),(383,83419276146178874316881938),(384,8117535780712035328096),(385,4219248810406530738278445800792108),(386,71636086706040582014279724),(387,102816619552812),(388,121504357154844),(389,131403116462125),(390,414379000178384921),(391,14228070512),(392,8818606619011618799660),(393,995408229403279404),(394,106114751643692),(397,7121298989300558536748),(398,65893984305373307787018284),(399,1474680),(401,4169419062158102487081),(404,954868685393428505),(405,941321049180839977),(406,16711483432),(407,131403519107230),(408,4169419077002918731817),(409,97318121750572),(410,8707705475438841454636),(412,8560181062994285076582),(414,1967621538213512563882384561463302),(416,58830650449956),(417,68726658211932),(418,508967237810774061),(419,2292174755704602402217194485432326),(423,11476983853),(426,508966138030694417),(427,99514124345369),(432,864793391426134080),(433,105564995911725),(434,19607451713049867542484281890147794948),(435,104466155331628),(436,7969912284128411254880),(437,118208171548768),(438,6494019602855007895596),(439,869294245227429932),(441,66497819985333225721593900),(442,382836206574133256),(444,128106594902118),(447,91818415169572),(448,104466155217043),(452,990902431893364832),(453,69218235003763677660749868),(456,21762362033678585266511876),(457,463042168869555217831149330476),(458,138550545227821),(462,8412526037910707560493),(463,2535551292152824576236997109293062),(464,97926090784102505085403161),(465,7010605021757409886361),(468,954862078995406869),(469,7010591510957722353766),(470,250093207523047748132936032262),(476,110511187435616),(477,869297544567791769),(482,833265447134494760),(485,106115154255916),(486,136902687924377),(492,3800484178484351311913),(493,8449514095606007636012),(494,102266661511213),(495,9150400302811999830060),(496,8412616116500324589588),(501,1135023667216056444),(503,7895967656003125125179),(515,19607451722954899014019324377672318980),(516,614084757305430366784257458220),(524,63),(525,106115422871596),(526,16040452198),(527,477901076893251419556918919212),(528,19607877717934596599143690807701348358),(529,842266049990410284),(531,121510733455388),(532,5030602137980610115930767615991911),(536,95668317429913),(537,968384432145981542),(542,2292184664664640061592714541776902),(544,10470006849),(545,139103053766684),(547,8707894634869057962028),(549,869299193835233324),(558,119859318120492),(560,4612217497064990793783),(562,869294244153565228),(563,163424709612943488351884935172),(564,828761847507230764),(565,9297974253752610160668),(566,109412279795844),(575,79791760641907464358526992),(576,11953940561512800755716),(577,9408681737044121247788),(578,102262970974253),(579,1026937276964864197),(580,117659824758903),(581,140200685936793),(584,179226167279687),(585,179227241021511),(586,179227241136199),(587,1071974922304405606),(588,14362935495),(589,128108473950310),(590,1067479020399394860),(594,1026937276159164516),(595,1117014214159827040),(597,954862635194359909),(598,9298226487771967160417),(599,102262970974237),(600,9408807857626910466201),(602,729666712316706881),(604,508960089911697440),(605,990879888884989980),(606,454910294024724485),(607,131404995551334),(609,98966247743553),(612,954868686333870134),(613,495452590638030889),(614,10322981633327372470253349459426768791821281918982),(616,59380809375812),(617,20771236202649517957442891528949252100),(618,50583239368723),(619,4353868501140803870751),(620,112710814679172),(621,138554371768539),(622,76170481051454408871673953),(623,20771236167982058295444023554628173828),(626,954873082366459969),(627,531454995149791251),(629,35666890761348763844231199),(630,17114341563),(633,972895730502123622),(635,131403518713964),(636,837761898056785960),(639,1783450743219552262),(640,4612235519711112863829),(641,3800322043399268081672),(643,2150175607069896720337866078683142),(644,1783483732595408962),(645,114912656949392),(646,436879402505281556),(647,531454995149824019),(649,563003284903239712),(650,1135023664531472449),(653,436889300592893960),(655,12396644407632368042000),(657,11953940561512800755733),(659,4169419070954866581524),(660,114912455172192),(661,563012082607030340),(665,35666890761363059643064389),(666,531476438915145747),(667,1783494180170465346),(670,2292179711394543328832672076382214),(671,7121285486197787639852),(675,1076465325107781728),(682,833265441161150488),(683,60755311598650549368684640),(686,118211795402848),(688,1031442525658071142),(689,623978303760381189603921281068),(690,119311441764448),(692,118211795796121),(693,119311441666144),(695,119311441272928),(696,130618134565658632),(698,119311307448416),(699,136903762026592),(700,119311307055200),(701,563017031214702669),(703,918838790139052189),(704,119310501748832),(705,4612194980717128130608),(706,18777576772945426987448546528529203206),(707,741812408284137754495781549230641761375462123767396229126),(708,50174590937578916465377328),(709,614083851607424051560550899808),(714,436884901674221599),(718,68726725288027),(722,277317913421027124641863434246),(727,508960089374457885),(730,32644723754743981976821766),(733,121510733455456),(734,139103053766752),(735,121510732996704),(738,121510330736736),(740,139103053652064),(741,121509793472608),(745,9298154428528259072097),(749,4353931536691911606319),(750,1576312102422495262),(751,1648378493627318318),(752,7674714822310257369228),(762,7416460412976784285859),(763,120960775880800),(764,120960239009888),(765,968384431072108646),(766,990910679237263456),(775,60755643707594021924831328),(780,436895898468065305),(782,436900846605951005),(785,508967238280519721),(786,30226724546072329909936153),(788,1744467986620241946654752729407504),(792,563012081197359145),(794,69218936178212807294337126),(795,1071984269093052518),(796,563012083210649645),(797,508962288599146537),(798,1071976021816033382),(799,968384433085423718),(802,118210990096486),(803,2535568626033900441594725897805830),(804,6715425555638550675478),(805,860252403705200662),(806,7933005282983690838118),(808,106115422822553),(811,531458844850053142),(812,4612194978517299175441),(814,3006729),(816,99517077291048),(829,2393487760056462351299445629517828),(833,6641584530653377765421),(839,130307430383661),(844,163424709428498565612926271492),(845,1071982616738316390),(846,486444291267928132),(847,95668317429856),(848,1751925545827958790),(850,16040444007),(856,99516003549208),(862,4612194980716322562053),(871,125905424130092),(884,544996034964398150),(889,4612194980716792684564),(897,12214829110),(900,436899197338927172),(909,14462684238689358585862),(910,1751958535203815490),(911,14499438098204019703812),(913,1765436344710070278),(914,14647012050793696116740),(915,14794586003383372529668),(916,1806001730732261442),(917,1805968741356404742),(918,4612194980716322783252),(919,1841997538375368710),(922,3252489),(923,3318025),(924,3350793),(925,1769972933713297474),(926,454886104903131141),(927,4612194980717128228884),(928,2150158272886626212480041504374800),(930,3763523139640452431888),(931,138550948823105),(932,3219733),(933,3252501),(935,3350805),(940,3219739),(942,160632054601169382626107940090377303957524),(944,237708969987889299084955287558),(946,118781131196211020866011172),(947,3350817),(949,3252517),(951,3350821),(952,147018932215537896041547062362339440705576),(953,30829600855720030204313616),(956,17614238565688349123615164721960976390),(957,4464535452037144829977),(958,3350827),(959,508966138030661649),(962,1967626492089252924174547663650822),(966,3350845),(970,4612194980717128228937),(973,14499519186090680950788),(974,3252549),(975,531457195313979417),(977,3252551),(980,14295760960),(981,12885590080),(982,508967236401635369),(983,531478088451285062),(984,1360506088001651258648036183776827110831734788),(985,869294245227561108),(990,3285357),(991,12953510057),(992,981896881436475563),(998,756693807639068712),(1002,1026909785281298532),(1006,855784546662424678),(1007,262470491963644309505084358662),(1009,16040419431),(1011,954852191243370580),(1014,9408681746936235483177),(1015,98966919331972),(1017,6715348961458999623708),(1018,57430876338236701049978920),(1019,990909026748538976),(1021,207996898847158481117142654980),(1023,3984951630217771065385),(1024,864780198695960640),(1030,102815142985872),(1032,14499438109751106387972),(1033,117655663714311),(1034,64382421166437909448949856),(1035,106115422830736),(1038,140200551866512),(1050,990910676015513681),(1058,4169428086949006385193),(1059,8117504251668567629920),(1061,972888033383817312),(1068,139103053447264),(1074,1116981777828708472),(1077,990902429678772320),(1080,16040583271),(1093,1134996176338190460),(1098,249),(1106,160630226608409319519566150775684569669638),(1109,837769594638090269),(1110,968384433756446816),(1112,62129655382063),(1113,160629395942323999849636179746614921101318),(1114,563005484933226573),(1116,508967237810757673),(1133,237703832053155936910962720774),(1144,121510329974880),(1146,1764733062343260568157081175195652),(1158,119860459159610),(1161,15053097153634834538516),(1163,97318457319579),(1165,12483231802),(1172,4320608862524291282464005604655240),(1175,18777434771307309832073100795773583364),(1182,184665178854596613),(1183,15089873537195483340806),(1186,1026913082406707240),(1188,19345137664821423367127046),(1191,114359947493469),(1192,106114751733918),(1194,140200283398314),(1198,106114550341785),(1202,163424709428498568361369796612),(1209,436871705521209361),(1210,15053020599040051159106),(1211,158471136067117589551607054342),(1212,102266662002753),(1213,163424709797464981081071755273),(1215,136354073247864),(1216,158470228893074475671022075910),(1217,247724370804678691),(1221,30529029805961730265759748),(1232,20771479596515615055783863879001645062),(1234,262470491963644302907209203716),(1236,277330608654923735874344075280),(1237,14610330273066020192322),(1242,972888031169224800),(1252,106115422699664),(1253,508963389318815791),(1257,968391031363125350),(1258,508942495712141344),(1259,4353823448651587272735),(1261,864796144299327633),(1262,454916894383251476),(1263,1463728159052103746),(1266,262470492258837264976979705860),(1267,828761848245624985),(1272,121504424476780),(1274,104466155298973),(1276,8560118009301033877541),(1277,17114341559),(1280,100065961246871),(1282,436900846606229533),(1283,855784546662293651),(1286,563006585048506404),(1287,118761685852262),(1288,12147720276),(1289,833265447134036008),(1290,869295894494970001),(1292,101716168220736),(1294,436895897662758932),(1295,115706971999730732094931335204995917201412),(1297,138550947717149),(1299,55617266090229096470323292),(1302,972891879459520605),(1303,828762947891437715),(1304,60755311598650549368701024),(1305,56631627382820),(1316,140200283332778),(1329,138550947881005),(1337,531476438915391510),(1342,508966138030858257),(1343,3726679198787327729689),(1344,59380540940324),(1345,65288746578253005542047816),(1347,819747502366670895),(1354,106115422937242),(1356,463901001410486308),(1361,508960089106333704),(1363,67627213692964),(1364,328785314464317460),(1366,12483649703),(1371,855785096552456355),(1375,3579051196402905620505),(1380,454911396825079828),(1382,454910296172298260),(1386,46734747377693),(1387,486444290798067748),(1390,486445391383535689),(1394,508960090381426720),(1396,50583374045204),(1408,391847256133091353),(1409,508967237542551600),(1414,563003285440184340),(1417,391843405828882440),(1423,9335038892430503157900),(1425,16711680064),(1430,508966138030923824),(1431,125352715067437),(1434,62870636635070971071570060),(1442,117659959255191),(1443,118761685459091),(1444,454910297178931221),(1447,50583374045252),(1448,680108418610380838),(1449,2292174757820739162940200003551238),(1451,905319193217540233),(1452,10404346509172259651611),(1454,8560081976655522889765),(1456,4169419077551936512045),(1459,16980254925),(1462,972895730300870809),(1465,614076596871770609739147509912),(1469,153826074712310752356334116195437035700228),(1471,1148522366168072240),(1472,9408695223649988845616),(1474,140203706032315),(1482,104466155282579),(1484,563017030879158357),(1485,1076425189040603174),(1492,531485236082286630),(1493,544987237797503046),(1501,4169401049959085973529),(1503,4169459609950059102241),(1505,1135009369000779805),(1508,11275305000),(1512,1026942225304035460),(1513,508960090515644448),(1515,4169401049958951755801),(1517,16980574328),(1518,1015928),(1519,14631403700),(1520,50583239335955),(1526,436871705521192977),(1528,2072696),(1530,89070979195029),(1535,463926292661215268),(1536,4169419077551936348201),(1538,436895898602283033),(1539,119860459126838),(1545,1677885447),(1546,7010586928184062844936),(1552,53332421550100),(1553,62129588445220),(1554,7822230220408129495172),(1556,106115221422129),(1558,508963388110790697),(1563,454889953395154949),(1565,302093036623936559932040830997),(1569,563009333827960900),(1571,7969822190145161560073),(1572,125906564653101),(1578,5704802324),(1579,8560226109437931724809),(1583,508960090515742797),(1585,59380406231075),(1587,118780098020886115820675078),(1588,508942496181854240),(1598,328785315336847385),(1599,508966138701799465),(1610,100067638714487),(1612,2072688),(1617,16979787800),(1620,138553096503420),(1621,6174711875),(1625,563017031214604365),(1627,36876332954686169194815514),(1633,382823562593116179),(1637,382828510462550021),(1639,90712930852872),(1645,16912449636),(1649,436879402505281544),(1652,68725584339012),(1655,62129654865929),(1659,207996898847158477818741964804),(1662,53332622581777),(1676,53331682893845),(1677,59380406312996),(1679,531457195314110505),(1680,563009333223923732),(1688,486445391383207977),(1690,563012082741321764),(1698,120409275457693),(1711,463926292795432998),(1720,4353873004192218964018),(1727,486444290798067732),(1732,55617265986636958722130005),(1733,55617265986636958722170965),(1734,100067705520182),(1735,454910294360268805),(1738,563012082606833700),(1739,99517077585960),(1740,12147687536),(1749,1135043460841013357),(1750,98967321321521),(1753,16913178748),(1754,1745020),(1755,54429986775078),(1759,1148480032755671088),(1765,563012082607079492),(1767,163418362088262686699541282820),(1768,139103053258885),(1771,9334975827192111595665),(1776,9150400301163202388088),(1777,900812295524974729),(1778,495233748711197223085636001940),(1781,454914145604149284),(1788,6899798442230055862412),(1791,531472589483319315),(1792,968376734759198867),(1794,4161200135),(1804,60755754297986471634763909),(1805,10256772556582583205911),(1810,436899745752399889),(1817,237708971094869580593655521284),(1821,139102919286941),(1836,50583642480660),(1840,68915450200581002192322588),(1841,9297974257601974780028),(1843,508967237810921517),(1851,7248584771),(1855,62870636594534725597626501),(1860,16644874360),(1869,973056536625236998775969464324),(1871,16980017252),(1876,2072676),(1881,216195324518342673),(1882,9297974255401676275756),(1888,653654103178505946925541490692),(1890,905332938588864598),(1892,1135009371953569832),(1893,138550545227805),(1894,1807965587151371051030),(1896,11953940561512800755721),(1897,66497819971824076375359532),(1898,66497819971824075770527772),(1904,9297978736455878959163),(1905,114906549289008),(1907,436896998315237401),(1911,7084410014100092207265),(1912,8818408463377465000094),(1914,562997787881611289),(1916,14362312790),(1917,1015908),(1918,12147687524),(1922,563009333827960868)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478455 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12ba026c04d005d 0x27044f3801d002e 0x88a00bc6d904c6 0x88e49a802f07fe) (w 0x9de1c683df017a 0x24d40268b991321 0x9dc48d86fb07e6 0x1c0436e8dab0dbe)) (q (w 0xcd200bc0171bc2 0x1174153827789b6 0xfe449a891b0482 0x1b7400e89c107fe) (w 0x5c1ef886513ce 0x1b644e084690082 0x3bf41258d348483 0x26ec1208119071a))) (q (q (w 0x5e36c89c1002e 0x1b64120c3f31381 0x5c1df89351236 0x35e06b881c853f) (w 0xb041b3833504fe 0x9fc06b826e866b 0x88c43240d787ce 0x9fe017881d011a)) (q (w 0x24c432819f0031 0x2644bf4019811a 0x3040cd819d10ca 0x2f7413f83e90032) (w 0xbc06b81d5066a 0x7200cc017077e 0x24e2cc85b70436 0x88c237804310c9)))) (q (q (q (w 0x16a404940999886 0xefc36e89af0132 0x36ac6f08bdd002e 0x64134837701ba) (w 0xcd436c80d703aa 0xefc01783c3053e 0x5c1c386dd002e 0xefc12089348033)) (q (w 0x12b42044093802e 0x7426d87ed0862 0xf1402088fd07fe 0x14e436e89af126a) (w 0x24c48d89c10032 0x6600b83bf005e 0x24d422084a70435 0xefc4e080931236))) (q (q (w 0x7200bc019002e 0x1b6400b40199a8a 0xff44d840178116 0x2e1401740419d52) (w 0x266276802e8127 0xbc4cb84b111f1 0x35e37286e711b2 0x2364017842b0421)) (q (w 0x676245802e8337 0xba108c48d00a9 0x754524421b8e22 0x88e5a9830e83ab) (w 0x1b473f82df0085 0x3b4c26c895509ea 0xe4c060802f1186 0x88c18b84130862))))) (q (q (q (q (w 0x14440ec809b1bf2 0x35142f985ef17be 0x2fd43f8840b0892 0x1940018837025e) (w 0x113c1a5830e8447 0xff41ff801d0446 0x1942d48cab12f2 0x14641258ec08483)) (q (w 0x13d418788810086 0x1b473f85d3049a 0x37e40de80c10332 0x120c3f7801f012a) (w 0x38943808511005e 0x2fd42188ed30b52 0x20dc4bc83fd025e 0xffc00e80650006))) (q (q (w 0x3ac324401f889a 0x2ba417f843501de 0x16a401785dd0e2a 0xbfc46a40ef8006) (w 0x20dc00e80e91c02 0x7c07785ea84ff 0x1ccc05583170482 0x1d3c111873b0f86)) (q (w 0x1942d48cab0586 0x25e41fe83ff003a 0x10c473f80c0803f 0x144419f802f03aa) (w 0x25449f85f3089e 0x1fbc04a8df9003e 0xb0c3a7822304fe 0x2fd43f885a91956)))) (q (q (q (w 0x20dc4bc83fd025e 0xffc00e80650006 0x113433b8b2c803f 0xf6c4668513061e) (w 0x74001883707fa 0x16a445a88d907fe 0x120c01740ef80ca 0xc3a111c837003a)) (q (w 0x90637b8b990cce 0xe2c0ea806d0181 0xc3c338802f11b2 0x7c674859d08de) (w 0x2540778df90482 0x4bc5fa82230fde 0xffc1fe801d106e 0x7e032800312f2))) (q (q (w 0x15fc02184ef0605 0xdcc3f7808f00da 0x255417e8435025e 0x25e41fe801d02a6) (w 0x150c1ff810108de 0x1224054802f161a 0x16a400f86bb192a 0x3b4a00fc0650006)) (q (w 0xbc0ea84311ba2 0x1940018837023a 0x7c6e888e08153 0xf9c185871681df) (w 0x3bc0e28217103a 0x7c47080a9001e 0x1940018837023a 0x25c5ef40a9805e)))))) (q (q (q (q (q (w 0x238408e818b0152 0x1940018837003e 0x238471d8bde812f 0x2460608091003e) (w 0x2a600f86d511c1 0xf9c5ca82ed0fdd 0x2dc017881d01df 0xfa440e802e816f)) (q (w 0x2dc04880b50322 0x20744fa4091812e 0x1c3c47040b78182 0xa540894153803e) (w 0x1a4457483631d8a 0x1ad42f480e70a7a 0x113c5ab85951cce 0x35fc18788cd06a6))) (q (q (w 0x30840a9866309e2 0x17446eb810117ea 0x23843f888c9088a 0x20dc21888d9003e) (w 0x2f7c05a80650006 0x2dc0488431163e 0x102c00f88e1106e 0xbc16784351186)) (q (w 0x1fba048c0650006 0x3ba05bc12f0906 0xbc05b8091086e 0x25c0328003106e) (w 0x24600f88e10daa 0x9a204bc1d5005d 0x133205bc08d04ce 0x131c46a84bf16ba)))) (q (q (q (w 0x2dc3f78bd10bf6 0x14443f888c90e1e 0x7ec2d788d90be6 0x20dc07f80b516ae) (w 0x1c4435283790846 0xc3c14988cd012e 0x281400180a9005e 0x742d5801f11c2)) (q (w 0x6ca054c0650122 0x165c1f2819f011a 0x2a4138870d17be 0xcfc6d686a50846) (w 0x102c21a844f1186 0x25c0fd87150e22 0x7401780ff016a 0x2a600f88e10122))) (q (q (w 0x2d605a8333016d 0x2de087896508fd 0x24400e83fb0151 0x2d3a054c3dd0123) (w 0x145c2ee86b509d2 0x169c267835918be 0xac076811081df 0x1bfc61085430b26)) (q (w 0x195435a412f8a5e 0x54e2f489750d66 0x3a7a0c5c5e716fd 0x1ba454141c58cca) (w 0x141c46a84910ae6 0x233435781c50d0a 0x232438c8b810d22 0x22ca0eac8e10fe2))))) (q (q (q (q (w 0x3254461837b081a 0x13fc3e587a303aa 0xc41b87f10d42 0x31a20eac02f045a) (w 0x113a0c5c40f0316 0x3ba0f8c1f10822 0x62c0ea872b0f8e 0xbc11681f10fe2)) (q (w 0x1b045ac8cb68317 0x150c3ac872b0d92 0x3bc27487c30f8e 0x18442a140ef845a) (w 0x1ef439486850a5e 0x2d3c0a1854283ab 0x50c3088efa8287 0x232405081d50f8e))) (q (q (w 0x1b8c05341d58caa 0x177c01581110c1a 0x1bfc61081430d0a 0x1f1c3a687cb0fb2) (w 0x1cac350872f0fbe 0x1ad432a80ef03aa 0x102c63485e70d66 0x2324001822d0316)) (q (w 0x7c18781f10fe2 0xfc444080a900ca 0x29e6d68091118a 0xc3c6d68dbf18d1) (w 0x29c2f285e3005e 0x1dcc23f40a79102 0x19943988c630a7a 0x2f4c28e8b530d42)))) (q (q (q (w 0x103c20684490be2 0x12a4329821081df 0x1a44308847f093e 0x1ad461680a1064a) (w 0x17a439c893f0d66 0x3bc634820302a6 0xc2cd86d511b2 0x22043f888c90dde)) (q (w 0x18fc46140ef83e2 0x11fc5d5828111aa 0x20dc3d187350926 0x9ec15b4111919a) (w 0x1d3430880ed0e4e 0x4bc2a185930056 0x50e29786ff1842 0x1cd4088828308fd))) (q (q (w 0x1fc446481431356 0x62e3a4812e8287 0x7140a1871b0fbe 0x7c43f888c90006) (w 0x146406685ef18be 0x1b9c32b41438bd6 0x11fc29e833d0ee6 0x1a843a48731025e)) (q (w 0x17bc0f880030e36 0x4be2f58519019a 0x11fc284818b0e65 0x1a5c34a83250222) (w 0x50c63186af025e 0x317c3f888c90006 0x3a7c2f58519019a 0xfc407785ef0892))))))) (q (q (q (q (q (q (w 0xc3c6d688e11102 0x2314032801f014e 0xfc36540a78122 0xac075860d0c22) (w 0x236412e85450a86 0x1abc36a85e9038a 0x23242ed82870d66 0xdec1cb83990fe2)) (q (w 0x103422781f1192a 0xc41b81ed1186 0x24fc0a9833c807f 0x232462f803f019b) (w 0xdec1cc83f10fe2 0x230c206844f192a 0xfe001883703da 0x14ec3b789130d95))) (q (q (w 0x184c119825b0a82 0x11342f886ab1502 0xdec1cb85ff0512 0x5041f740ef881a) (w 0x11bc29d864d01a6 0x2f4c35588cd0ee2 0x33f462f82ad0be2 0xe641a5833d0b36)) (q (w 0x32541bd88c907e2 0x20dc0f688c3081a 0x3bc22687f10006 0xd2c19e86d511b2) (w 0x1fc4464830f007e 0x32541bd8399055a 0x7b446183f1081a 0x1940018837014e)))) (q (q (q (w 0x7c4708091118a 0x386c069403f8152 0xd7439587df0eaa 0x179436a844f11b2) (w 0xc19e859b0b4e 0x2a60eb87f11192 0xc644ea85db177d 0xe5c1cc83f10152)) (q (w 0x230c2068c9506f6 0xc3c001883703da 0x24446280a7007e 0xfe00f806511c2) (w 0xba048c40d072d 0x7741d340a793f6 0xdda054c3af031a 0x25c06040ef81ba))) (q (q (w 0x4be36b803e8223 0xb320a1c5bb1951 0x62e35781538d22 0x720a1c5c50285) (w 0x36416a41c58d3e 0x5e369801683ab 0x158a0ebc6ed0a69 0x943fd41dd8db2)) (q (w 0x80e297870883e3 0x242108c46313c9 0x16cc45a409186f6 0x9067028e9a8447) (w 0x1082119c5ff0465 0x315412f425d8dda 0x99e37688a484bf 0xba07cc0f911b5))))) (q (q (q (q (w 0x1094017427b8856 0xa0e21d802e84ff 0xba149c42d005d 0x10e4017429f885e) (w 0xbe21b802e85ab 0x720cac1950039 0x64c00e41918322 0x6d60da801c8327)) (q (w 0x720ccc1990039 0x173c00e42df8ba2 0x26e04d801c85db 0x7208fc11f0039) (w 0x45c00e411b8236 0x86610c801c822f 0x7210bc2170039 0x49c00e421d843a))) (q (q (w 0x4a6094801c824f 0x7208ec11d0039 0x23c00e4095812a 0x836106801c811f) (w 0x7217ec5bf0039 0x87c00e43038b96 0x83e107801c843f 0x720dfc1bf0039)) (q (w 0x6f400e41c18382 0x27e0d2809e803b 0x86a0d2c21f1019 0xc6635681bd8d22) (w 0x3020eac1d50975 0xcd62fb80e3041e 0xcf610d8871059d 0xd2e093811b1001)))) (q (q (q (w 0x39a1a9c2fd0b2d 0x344060821f0a52 0x11744008077012a 0x6440ca81990666) (w 0xc0c0d281c080ef 0xfb41a9831d0136 0x23c073407780ee 0xb32068c07d0a52)) (q (w 0x1ab20d2c6910816 0x1ec166415382a6 0xd4e2008074863b 0xd761a5808f0975) (w 0x7021b1c1310c89 0xabc09e41c1811e 0xe642738403082e 0x286450988e70462))) (q (q (w 0x231c41e82070766 0x1e343e889a101d6 0x1b1c35c86c51316 0x16d401482c30e76) (w 0x33a430d84d10c26 0x24843fe872d0446 0xdce49884750ce2 0x117a1bbc4730fbd)) (q (w 0x27021c3c3c70432 0xf84032438b890a 0x5dc2b7815a8727 0xa4c060415b8302) (w 0xa8422f43c5853e 0x26c43ff896c87b7 0x10449843dd913a 0xf7e27182108083)))))) (q (q (q (q (q (w 0xf9604a811d0975 0x22e21f6c41d0599 0x149407343ef832e 0xcc134407180e2) (w 0xce04684fb09de 0x2392046cee11239 0xfdc472440987e6 0x93c15d440d91fe)) (q (w 0x18409a872704fa 0xb3209ac72b12e6 0x1754539440f8616 0x52e098814b133a) (w 0x79c2b980531339 0x52e0a5817702fa 0x269417a837d0551 0x464340847d0296))) (q (q (w 0x2a04519834101d2 0x20a41258e630486 0x1b8c1e1807f12b6 0xe3203fc6df1326) (w 0x5f61fd814b823e 0x5f2154c56f16d9 0x5f61e181191cc6 0x25b408085271df5)) (q (w 0x17f217ac1251326 0x14a42f0809f09fa 0x25440b182910182 0x28c4219814f0dba) (w 0x15bc11383c30dde 0x222c08f80c705ea 0x46473181250246 0x1ab204fc17d126e)))) (q (q (q (w 0x7ac4d28b7b0cd2 0x2b9428c847108ee 0x62477d414f8b56 0x7e40a7896d0866) (w 0x2674610854509aa 0x20a42d58a1d15d2 0x3bea0a7c22f12b6 0x16641c4896d1592)) (q (w 0x53c04f899d15d2 0x4944c9811f0202 0x24dc08c81231116 0xb3204fc9bd02fa) (w 0x23c060414f84f6 0xa460c883e882fb 0xbd608f80af0949 0x174c2438137132d))) (q (q (w 0x10c23784f5169e 0x6543ea825300da 0x12ec00e85990332 0xb541484137811e) (w 0x4dc224802284a7 0x1c044a6881b03ce 0x225c1ac82f500ca 0x26bc77d84a51cc2)) (q (w 0x25c12980c10da6 0x6940004291888a 0xa4410b8137089e 0x225c1ac82530182) (w 0x3bec38082f51cc2 0x1b4c4d7809700ca 0xffc0d88445094a 0x281c3ea41379df6))))) (q (q (q (q (w 0xecc03d846906ce 0x1114252813711f2 0x4dc1f98914826f 0x1ec1d141379df6) (w 0x1b7c09b89ac8523 0xf9c1a783a4826f 0x10409b42f580f6 0xdc41e24041888a)) (q (w 0x9fc1fb8914826f 0xe8e1148a14869f 0xd3c4984411878a 0xb640db44138082) (w 0xf12210c45708b2 0x10ae22f842583fa 0x2a2216c21d0181 0xfa448a40a984f6))) (q (q (w 0xc5448b820d07f2 0x24c422b845905b2 0x87422f42d98082 0xf1448a81fd07f2) (w 0x10449882d904fe 0x2fc14e881685b3 0x116407083f7122a 0x104498841308ae)) (q (w 0x148c00940bf85b2 0x38632c87df0406 0x30214ec3c508a9 0xd920c8c9c90322) (w 0x18a216cc06112f6 0x38411b8bbb0a66 0x14bc3ce8c6708c2 0x70c39182031842)))) (q (q (q (w 0x16a40d086590fbe 0x12ea070c0450dce 0x116a04dc2ed0136 0x94c18a80c1043a) (w 0x274c4b34237812e 0x265c0988bbb131a 0xe643a2857b01c2 0x1e7c68f89ad1602)) (q (w 0x30c37d837b008a 0x206c13f83c5122a 0x1b9c1de8897129a 0x24c405f83af11f2) (w 0x102c36989af0082 0x236c6654365859e 0x4c42ae898d07f2 0x1e7c68f83990cf6))) (q (q (w 0xef444b894d1036 0xf1406183650dce 0x24541bd8b01132e 0x26bc167840b04fe) (w 0x2fc1d788f90da6 0x51205fc0411262 0xd3c18a4145844e 0xefc1c6819d1bca)) (q (w 0x24c405f884d023e 0x89c22c81450082 0x47c0208931077e 0x378a1a7c0bf109a) (w 0x333c1c640dd81ba 0xd960208931077e 0x89c1df834f08bd 0x10449880bf109a)))))))) (q (q (q (q (q (q (q (w 0x123c29f8338869f 0x245429685590802 0x26341fc89970932 0x259c32981310ade) (w 0x183c0bb8181102a 0xe341a7822701ae 0x104498819d077e 0x1b4c4d780bf109a)) (q (w 0x89c61482be8303 0x225c1df838d0496 0x21340208931033a 0x6060c08057017e) (w 0xdac22e831504ed 0xfe42008997122a 0x104498870115d2 0x48c08c87d50202))) (q (q (w 0x604092898d0b6e 0x48e1a780bf109a 0xd920c0c6df1319 0x1b043cc85431da2) (w 0x16a40d08b990e3a 0x145c08f86df131a 0xd4431884010b3a 0x26b44a68b2f0062)) (q (w 0x24c40ce88970246 0x9de05f884d0082 0x14b45a780590f61 0x17ec4cb85d50a0e) (w 0x3a44a6881b12ce 0x26040658eb280b3 0x347c3c2805915ca 0x32cc47c804509ae)))) (q (q (q (w 0x245437d83f90336 0x1f544c681a1017a 0xe3412582630dbe 0x26b41df80d71036) (w 0x26bc0ce88970246 0x213413b84650da6 0x1660208931017e 0xb041318663027d)) (q (w 0x26343ea89151a42 0x47c092811907f2 0x9dc23280590202 0x10449880bf109a) (w 0x1042d481808083 0xb62020cefb0246 0x141c07c405982c2 0x2b9423885eb03fe))) (q (q (w 0x236205fcbd70a32 0xf1416740418082 0x4661e2845a81af 0x3e00782f10365) (w 0x1912091c27f0031 0x21aa09fc5971402 0x17da0b0c05d0546 0x11520c0c57700ea)) (q (w 0x11620cdc2a7076a 0xb0426e41b3884a 0x6542e983130066 0x23c25d801d0332) (w 0x9de13f83e68067 0x302160c84b01ad 0xff449a42d985aa 0xbc618f80170da6))))) (q (q (q (q (w 0x11ec37c86fb006d 0xde621870b0686 0xe340a482631001 0x5261d9814d08d2) (w 0x2ec0f183370181 0x12cc3568691059a 0x5e42fe85110982 0x283c4928581168a)) (q (w 0x2ee49285810292 0x132c04486931349 0x6fc04780bb0bfe 0x16842d987070976) (w 0x1ff415180370b32 0x318c35e86e71242 0x24942c0814911ce 0xdcc33888c7023e))) (q (q (w 0x231c36f80650082 0x22644382f11266 0x16642c088350c75 0x24cc1b98157124a) (w 0x8c43d580410546 0x12ea044c8870112 0x2ee129809702fa 0xfcc0808599118a)) (q (w 0x233423a872d0d3a 0x2b5a0a4c0410ce2 0x94c060414d8ce2 0x534484817d812e) (w 0x166425d83f3011e 0xe6c3f9414d82ae 0x2e404a846d04f2 0x3a4075869100aa)))) (q (q (q (w 0x1abc36386b90976 0x2b741f9859909be 0x88c0238dcb1cee 0xd6423a872d0d3a) (w 0x105402441e38ce2 0xa14145802308fe 0x30434880c30172 0x94c0d886af054a)) (q (w 0x23b41f98909012e 0xecc0f188071276 0x5341258257071a 0x5743298149023e) (w 0x10433883590dde 0x166441a86b48047 0x126338835902ae 0x52617e830317bd))) (q (q (w 0x5360d881950fdd 0x12ec0df80950e8e 0x22438082a30292 0x1fbc0d8874683c7) (w 0x1c040f1811d022e 0x192c166411d8112 0x12ec2cc870b0d86 0x3040bc808f0262)) (q (w 0xa8c04b825316ae 0x140a131c11f0b02 0x1f4428f85df19de 0x1be42ed873b0f6e) (w 0xd0c385847b0d86 0x1ad43578e771886 0x144451683590ce2 0x19c41ac86e70d6a)))))) (q (q (q (q (q (w 0xa161518581093e 0xecc17e8303180d 0x1022145c11f071a 0xa2c25d808f02fa) (w 0x92c1c683b3050a 0x160408e811f0092 0x224151830f0046 0x8e17880410a72)) (q (w 0x180c38e876904b5 0x1cb4024c4d10052 0xc3c4a28ad71b96 0x11d467488890a72) (w 0x124309411d8082 0x12623a8d7f0c36 0x10444682230239 0x12ea08ec02305e2))) (q (q (w 0x23c35f825b93e2 0x1c04764817d0c2a 0x13dc0734285823e 0x2d5c047852904c6) (w 0x3b2404b817d04a6 0xe341d988830dce 0x220408f82850496 0xc3c4a287010546)) (q (w 0x10429c8023023a 0x78a011c08905e2 0x8c03286df0242 0x24d2011c08907fa) (w 0x5c18f40899646 0x78e0118bdc823b 0x24dc131c6d9118d 0x126428883008517)))) (q (q (q (w 0x150c05985890b32 0x2b3415b8b4904f2 0x1622152c47517fe 0xe6413c81cb0ec2) (w 0x347c0488045089e 0x5f448e808d06f6 0x1b9c18484bb011e 0x92c1c683b311fe)) (q (w 0x194c4b68475054a 0x10437782a302ba 0x24608f882906b2 0xafc35a8cef1c65) (w 0xd6430d847b08fa 0x3041738248854b 0x3f40f08eb51116 0x6fc0bc808f012a))) (q (q (w 0xc2402b82790976 0xd6415182bf056e 0x1a443d640fd823e 0x5e60dd821b0a22) (w 0x18442a185910415 0x14b415986550ce6 0x1d844ce87ad0d6a 0xe6409881cb09e6)) (q (w 0xdec68f8045089e 0x23c0be891d011a 0x23fc37383090976 0x95c127838d0766) (w 0x127c2c080fd0496 0x20a44ad811f0122 0x104151815d11c2 0x3b8c2fc408d86b2))))) (q (q (q (q (w 0x23402e870f0cc6 0xa8c29c830f06b2 0x23601181e30516 0x192048c6d711c1) (w 0x2f240118db5011a 0x19d41ee408d8046 0x127c15240fd8082 0x19d412a815d01fa)) (q (w 0x1b7c03240fd8082 0x26f447080fd0397 0x3f60468023126e 0x19d456b81611249) (w 0x6f473341618082 0x14e41878161037b 0x1920b0c04104aa 0x3f40b0820b8dae))) (q (q (w 0x8c5e4808d03c6 0x236369831e8047 0x72c044800310a2 0x1c8a07ec023063e) (w 0x330c0608061062e 0x79c107821f02da 0x1e3420183d7000a 0x1d942a082c3134a)) (q (w 0x363c29c8d951846 0x16842cc8c630446 0x5f2030c671006e 0x58600281b106ba) (w 0x1abc37182af1751 0xa0c1668691083a 0x240c0e4838d07aa 0x83c10f80c1012e)))) (q (q (q (w 0x1664030824b02c2 0x1ff43778539006e 0x231c338883d1242 0x3f449988c70396) (w 0x98c49b80230082 0xbf4181801080c3 0x3ec09384b48023 0x440d881c10976)) (q (w 0x20ec0be808f043e 0x328c1f5883707e6 0x20da008c5390006 0x4a40a640fb8dbe) (w 0x23c10f81c10976 0x231404b82530182 0x3f636f807507e6 0x8c030801100ca))) (q (q (w 0x78e651885282c3 0x1b5c0b08a1111c1 0x8c030801100ca 0x18604483fd0023) (w 0x14544e0853904c9 0x8c0448bf100c2 0x19ec34c817280c3 0x260c15b80a105ba)) (q (w 0x65c6c786e702aa 0x2a040ab8aa71a36 0x55612a86390cfe 0xb8449988c70396) (w 0x18400889210ffa 0xa2c011883d0082 0xb241ce819680c3 0x10446e86751cce))))))) (q (q (q (q (q (q (w 0xc03286df0006 0x8c00883fd03c6 0x1b7c194401180c2 0x8c41980619102) (w 0x151c16740118022 0xb3a011c21b0bee 0x240c1dc809705b2 0xdcc1fc8231124a)) (q (w 0x16dc020893302ae 0x231c36f80650022 0x42c379893282c3 0x58441e81cb0b6e) (w 0x5860208011118e 0x1a405280c90595 0x39620b9c7330fa2 0x1d9438f85a3020e))) (q (q (w 0x186c631802502e6 0x2b5c69882bf05ba 0x24da083c67504aa 0x58646381610db2) (w 0x83e2db86711b11 0x36b4118c419048d 0x584032801111aa 0x92642c8022848f)) (q (w 0x91c2b783ff11c2 0x42123c1610022 0x5a132c16107fe 0x91c0b0801107f6) (w 0xa9636c896c8507 0xd6436c82311339 0x25c10981788463 0xfc436c856f123a)))) (q (q (q (w 0x2d3a0bcc23107f6 0x6ae23a8ac90356 0x9941418179061d 0x91c03281610022) (w 0xc1ff81e282f3 0x584008806502f2 0x6960d286ae82f3 0x5e400886d71d95)) (q (w 0x460bc86df02c2 0x4600882651791 0xa8c08f8a130aad 0x99c12f4161855a) (w 0x1c3cf80d30bfe 0x1e296837b08c2 0x15ac10d841d0669 0x24843fe892d006a))) (q (q (w 0x1dea01ac5990112 0x1dc4818035000e 0x58441e89210ffa 0x132404486e7124a) (w 0x1e032892502c2 0xd2c0e481b11205 0x1dc1b08006806b 0x231c01b803500de)) (q (w 0x1041b98671124a 0x1e03289210022 0xd608f8a130719 0x1a7467485b30091) (w 0x1c499406f88ea 0xab4509820e800f 0x5e608586f280ef 0x440208077107a))))) (q (q (q (q (w 0x231c03280070b6e 0x106458040079266 0x231c36f800680ef 0xdcc49940078516) (w 0x24940b088c68393 0x4400384010392 0x10fc0f28a3082c3 0x86c167833b1dde)) (q (w 0x1940b0828a8393 0x3bbc4ed836882c3 0x86c16785c90676 0x5820f2c56f0046) (w 0x134a0b0c8c70dbe 0x35fc34e861304b2 0x11d433f8ce915ae 0x26d2118c7fd0516))) (q (q (w 0x3fc0e94247843e 0x1c2a0e9c56b048e 0x1b0c10f8529129e 0xbc16a8b010182) (w 0xfdc48182cf0816 0x24dc0e9892d0cfe 0x239c0328231124a 0x1040038161107a)) (q (w 0x24dc20088c70db2 0xbe3d48263000e 0x1da0b0c401126d 0xbd40ed41d386f6) (w 0x1c00888c70762 0x2cd2003c263005e 0xccc060808f0a52 0xbe1518253012e)))) (q (q (q (w 0xfcc462806f119a 0x76e33882ad1cee 0x8c612183c30295 0xffc11881db04e9) (w 0x91e11888e083b7 0xfc448e833d03b9 0x76c12388e103bb 0x93406841db80ca)) (q (w 0x20ec272817d043e 0xab433883f300de 0x9d400181e3107e 0x19400181e307fe) (w 0xbc46241db83b6 0x440ed8006805f 0xff400341db8082 0x27043698394843f))) (q (q (w 0x81a123c007043e 0xa8a12fc2750cea 0x97c4b6855707f6 0x87c0a883c3013e) (w 0x1040038011048e 0x78a04fc1db00ca 0x1940ed800307fa 0xb3a04fc007013e)) (q (w 0x6640c9821b1de2 0x47465141938b2e 0x1c0477c411d8006 0x9c40c98bde83b7) (w 0x64e118805d0e1e 0x87e38082a51199 0x6ac10f85810491 0x27c651804103b6)))))) (q (q (q (q (q (w 0x1b6400380650006 0x27c0018ca30326 0x64e008800700ca 0x1b6422e80b50fdd) (w 0x16f45a381e50a16 0x84c0dd80230b92 0x15bc10d82cf0676 0x12343748ec4816b)) (q (w 0x3040e482a90786 0x198c05a83b901fe 0x1a442a782750d5a 0xcec10981bb0a22) (w 0x64c2b7821b059e 0x19408e80031946 0x4404f80070082 0x2d436c81ec816b))) (q (q (w 0x1c03280031946 0x1a04fc011013e 0x9d4020809f037a 0x27e36f80118022) (w 0x441fe83ff01f9 0x27c4704007800e 0x1e00886d7000e 0xc7c369801710a1)) (q (w 0x5e2b582c08023 0x266a04fc27f046d 0x16641cf407780ee 0x68c26d8268816b) (w 0x12ec0e0811b070a 0xc5404783db016a 0xa84020829f078a 0xb3c003809f0146)))) (q (q (q (w 0x44412895712d6 0xc7c369889b1382 0x246c1bd8077002e 0x1c18f86d3013e) (w 0x2a447e40178022 0x1c00b831f0da6 0x1c1508180802f 0x1c15087f680ef)) (q (w 0x10ac00a407580ea 0x1b7c03b807507a6 0x29c03bc0070542 0x56a00bc007002e) (w 0x11641798de501ba 0xefc1c683db028a 0xe2a05ac2a1023e 0x1c18f86d30132))) (q (q (w 0xf0447e4017802e 0x29c47f40dd85ca 0x4760db845a81fb 0x27040038099095d) (w 0x23d200bc017011a 0x231446a837b13ae 0x19c43738e770d7a 0x16642b78334811b)) (q (w 0xf4c4698037011a 0xa4c18a80c308be 0x102c13f829f078a 0x39dc15086ef088a) (w 0x62a046c671071e 0x23422d8145867e 0x220446e82a10ce2 0xe3c03b80170082))))) (q (q (q (q (w 0x166401b408d800e 0x2043388005800a 0xf6c0adc3bf107e 0xa84222829f062a) (w 0x10820c0c0990146 0xa84222818102b6 0xf6a0adc0990146 0x2340ad85550366)) (q (w 0x111402082a100ee 0x2361c78017000e 0x9fc0adc3f91189 0x7f407f4181800e) (w 0x10841e9822708b6 0x6041c786ef02b6 0x3fe00b808d000e 0x20ea0adc8f10bed))) (q (q (w 0x3fc04c804d07f2 0x2382046c007011a 0x17da07fc1e3009a 0x264c0a1c5790286) (w 0x1c04680fe8303 0x3fe1fb88c4811b 0x1c13f838f016a 0x62c1fb883a8317)) (q (w 0x211a0c5c00704fe 0x9540ab85990656 0x1943ff88cd11ba 0x64e020867f000e) (w 0x1c1c780b500ea 0xb7435e817280eb 0x55c2d08765057e 0x2a6442782550cfe)))) (q (q (q (w 0x21243ff845b067e 0x20fc15082550cfe 0x1c0c5807501f6 0x20203ac041011a) (w 0x64c03285b702ae 0x56a0b9c04104aa 0xcc42bc8007044e 0x5c02081730a72)) (q (w 0x16dc0ab884e82b7 0xcc4427417384aa 0x23403a815b02e6 0x100405a40758082) (w 0x1c03a88331102 0x60203ac08d071e 0x19d4184838907ba 0x26f40208007044e))) (q (q (w 0x20a4083899282b7 0xd440f1815b12b6 0x1d444e8041011a 0x78c00382270286) (w 0x1d603a89bd00ea 0x230a046c27b1185 0x1340468421076e 0xa8422d404d800e)) (q (w 0x20e40548836811b 0x1d4003804d020f 0x9fc13d840c809b 0x50e0268075000e) (w 0x116205ac0b51185 0x89c03a80b50456 0x10040a1804d000e 0x1d40038107009a))))))))) (q (q (q (q (q (q (q (q (w 0x136003807501fa 0x19203ac6ef16e5 0x9fc2228077000a 0x39dc00383c50452) (w 0x5e2002c0410ce2 0x16ec48640b58b6e 0x8a40dd85f709de 0x19c2b88aa881fb)) (q (w 0x15d448889090276 0x2d405180fd0aca 0x1040ae800507f2 0x3f600383c504fe) (w 0x23941fc815d0009 0xc54114807501fa 0x1c13f829f078a 0x1600b804d02ba))) (q (q (w 0x1d600381450119 0x132c19f841d0239 0x19c416686910d5e 0x3f404c88aa81fb) (w 0x19c4003800500ea 0xc1c08e40058082 0x51404683f9118a 0x19c4002827b0152)) (q (w 0x19ea002c041000e 0x347c2d28c3712a6 0x381448c837b0f3e 0x9fc20584450dce) (w 0x1c47d83c50186 0x25c0db40758082 0x1d416740fd88b6 0x5c0038005014e)))) (q (q (q (w 0x22b44464005809a 0x224c03b806500de 0x220c1bd8b0107f2 0x9fc13d83c5110a) (w 0x1c33888890816 0xfe4442406f8082 0x19c40a2808d01fa 0x6c003804100de)) (q (w 0xb22002c04d000a 0x24143fc88e502aa 0xd44222827f04f6 0x22e434882cd07ee) (w 0x15941a980e280df 0x2c0446e89990102 0x95433f8d1b11f6 0x1bc205827b078a))) (q (q (w 0x5c0038041059e 0x2212037c005009a 0x1bc00383f70132 0x15744c94005800a) (w 0xe6412b84bd0262 0xdec580899d0cf6 0x9fc1e2891d0186 0xb3c373895b0816)) (q (w 0x2274020800711fe 0x29c0268017000a 0x8541974005800e 0xc6200bc45908ae) (w 0x1a2c134404d8a22 0x17e40738303058a 0x9d4338804d011e 0xe8c11489510082))))) (q (q (q (q (w 0x1c002829f078a 0xe8c1de80fe809b 0xf14002827f009a 0xfe40bf404d800e) (w 0x9fc00283a3055a 0xb3c0268007078a 0x141de88e0809b 0x232026c04d000e)) (q (w 0x1044002406f854e 0x16167804d000e 0x4059404d97e2 0xdec1cb82791102) (w 0x1a4403ac499192a 0x1c3418840778436 0x86c01181bb01b2 0x194c46180770ade))) (q (q (w 0x9fc20588c50772 0x1bbc2288453078a 0x1c1df8005009a 0x3264422816e80ef) (w 0x17e45b3868e811b 0x1a4403a88c48167 0x102c020808d00aa 0x194c03b83bf04fe)) (q (w 0x1264002804d0dde 0x230c00383c50772 0x231203ac007077e 0x8c02e808d87ea) (w 0xefc03b80750ade 0x8e002800704fe 0x1bbc01186d907a5 0x29c1678005009a)))) (q (q (q (w 0x162c2fc4023800e 0xef442c404d81c6 0xf14229804d00eb 0xb3c36b83c70792) (w 0x70461284ba809b 0x1dc1d4839280ef 0x198c2b580d9001e 0x1d438780e30bf2)) (q (w 0xa7c1e2829308a6 0x1b5c02682cf04fe 0x8c1e38ca3077a 0x5fa026c005000e) (w 0x134156805d07ea 0x1c13f8023000a 0x8c059870e8047 0x1c002804d08a6))) (q (q (w 0x1742fc4023859e 0x13404681fc809b 0x8a4011845f01ca 0x1c002827f078a) (w 0x5e00b82cc809b 0x1c00b86d90099 0xc7a002c023000a 0x144638007807e)) (q (w 0x13540c28080802f 0x22444389370b6e 0x1943fe89210256 0x17bc0ec8c688047) (w 0x11fc19287df0e36 0x1abc29b873b0e6a 0xd0c5cc859d045a 0x19c411180471956)))))) (q (q (q (q (q (w 0x11e1ac85a90f2a 0x137427a8eb50085 0x3bc0ca81990ba6 0x23c019801d0976) (w 0x47c04b817d0362 0x3341cc404d87d6 0x13448e837b1a3e 0x20a41ac8c6903f6)) (q (w 0x106403286e712b6 0x284058404d91fe 0x9541ec834114fa 0x165402686751cce) (w 0x11c41488ff1382 0x8c369806506b2 0x740ca87cc809b 0x94c5ab808f0086))) (q (q (w 0x25c0be81b108de 0x47c764824b0d3a 0x16a41fe83ff050a 0x6b444e89451066) (w 0x5c0118065009a 0x5c0638041000a 0xecc2558d88802f 0x24dc09585b7118e)) (q (w 0x20f4020800500ca 0x11e02380c68087 0xc7c02386d31381 0x10c03280050082) (w 0x11c01f404d802e 0xe41bf8a2e808f 0xe61d9824b1d6a 0xe40a582911785)))) (q (q (q (w 0x1ec53140398766 0x95415b8279074a 0xfac1d98039069a 0x104026803f008e) (w 0x5c0218065000a 0x13e403d87f48073 0xcb40b8803f07fa 0x1401c889d1066)) (q (w 0x31a00bc0170086 0x39a01cc6911172 0x231a021c0c116ae 0x8e00280410046) (w 0x141fe80470021 0x11e011804100ca 0x79c187841918d1 0x11c00386d31382))) (q (q (w 0x8e00b80050046 0x298a023c21702f9 0xffc023404d863a 0x22741fe83f3110a) (w 0x5c0118833110e 0x1fba011c7a9002f 0x740ca892900da 0x6c4129817d011e)) (q (w 0xff4023812107fa 0xf3c3a3883707fe 0x2f7a00ec31f0dde 0x11c1f4809b0332) (w 0xffc3a3812100f6 0x5c00e8837072a 0x36cc00b86df0046 0x7cc4d44017802e))))) (q (q (q (q (w 0x2afc05a82230026 0x7dc2f983430216 0x231c0e580138b62 0x5c00289210256) (w 0x277c1d0401d8082 0x186c30a85ad0c02 0x310a011c59d1e0a 0x16742f9834307be)) (q (w 0xd640d28c6880bb 0x2372036c8dd0402 0x10436f806d0ce2 0x740018065000a) (w 0xd5c470401d802e 0x7400b806d926e 0x19c60a8c7c803b 0x5c00e806080eb))) (q (q (w 0x7602380ba802f 0x1872023c263002d 0xd2414789650bae 0x1ccc03482bf0576) (w 0x2438f89a50eea 0x37ac0fc8a8118c6 0x135411c847b1846 0xe5a030c5ab021e)) (q (w 0x5041be827d0646 0x1b9c23d852d0272 0x16ac26b840480d3 0x13fc1a480b68137) (w 0x135437385b50136 0x26aa04dc5ab03f2 0x1ccc04d86110406 0x2438f87250f16)))) (q (q (q (w 0x14e40034009849e 0x6603d8018800f 0x1b640028007008d 0x1e00b820b002e) (w 0x386200bc0030415 0x79c4ea4047812a 0x26e36c803e80f7 0x19c44638a191b11)) (q (w 0x24dc13a80b18b52 0x2de28c83188167 0x90c50981250719 0x20f40598065118e) (w 0x248401b40b3855a 0x16a402081790ce2 0x14003806504ea 0x7fc0f783768177))) (q (q (w 0x16742f98c430686 0x1ad2061c5190ce2 0x7fc0f780c7848a 0xb4108805d0a2e) (w 0x16746218f050686 0x1ea405d402d8ce2 0x10400280070166 0x48400e40b3926e)) (q (w 0x16a41e18d88803b 0x2f7a05dc065007e 0x231400e82ed084e 0x2ec1ff823107e6) (w 0x1ec391401d8ce2 0x5f4275824d0066 0x1b0c35b873b1072 0xec4116883b07fe))))))) (q (q (q (q (q (q (w 0xfcc5cc859d0686 0x1bcc08082231b12 0x19c4032803f0b52 0x3ec00e87e1107e) (w 0x1c0208011003a 0x1c13a80b3000a 0x90c0ee814a803b 0x44059803f0786)) (q (w 0x1400e8853000e 0x27e200ec01d1b66 0x2334011837900fa 0x1ee4648671016e) (w 0x34d40fa824b0851 0x1402083d100f6 0x1ee377815d000e 0x8c14d837905a1))) (q (q (w 0xc7405b86a5119a 0x5f404b833300f6 0xfcc46281b104a6 0x2741ff86df1192) (w 0x19410080070ce2 0x14020801d0006 0x1b400382750166 0x1764539401d803a)) (q (w 0x98c00e406d847e 0x14344bb853c80f7 0x169c024407d9396 0x12623a82030d3a) (w 0x1ec002809b0021 0x5c00e86d7003a 0x54a008c07b003a 0xff45ee40178a32)))) (q (q (q (w 0x1eaa00ec0890022 0x1ee02089370162 0x2672044c6750175 0xd0430d81af0b0e) (w 0xe34125826d00fe 0x20a41e1811f0cea 0x1fe5b0896d12b6 0x1a4403f804d11fd)) (q (w 0x54403280891cce 0x1c03d81510dbe 0x1400e80110082 0x1040868064803b) (w 0x231c36f89210ffa 0x140088937107a 0x1b7c28a404d803a 0x74026839507fa))) (q (q (w 0x1e00382750022 0x4bc003401d97e2 0x1c36c801d000a 0x4f432e806a803b) (w 0x1ee2868168809b 0x1ccc391806b19c5 0x24bc03fc07b18ce 0xe4450f40899396)) (q (w 0x1fe233807e8137 0x1e003801d04c5 0x7600383fb0021 0x1ac2ee80c90bd9) (w 0x301204ec7330f86 0x7c411d40b18312 0x16bc1aa80b10106 0x7dc54082510c26))))) (q (q (q (q (w 0x582058c5ff0cea 0x74003801104c6 0x116409b8386800f 0x2702008c219078e) (w 0xf345ed801d8802 0x2692059c0070022 0x62426a847b1ae2 0x94412c869d05b6)) (q (w 0x19d42ff85ab1502 0x3446487f10dc6 0x231400588c306f6 0x2cc00380110ca2) (w 0x10400282ad0036 0x3420088e0801b 0xbe2006c0070022 0x187403685d70922))) (q (q (w 0x7e438f87a10e46 0x1a744e584d508f6 0x964414895b11fe 0x16ac540840104a2) (w 0x2ee37186750bfe 0x2c05d84011421 0x2cc00686d9093e 0x1c00882ad0036)) (q (w 0x1a0a005c041000a 0x2c02088dd0cea 0x20636f8080801b 0x34059c6d31376) (w 0x32636c800c8177 0x33601a824b1501 0x10433a8007088a 0x2274200800d0176)))) (q (q (q (w 0x19d4698800b0192 0x35a005c0410176 0x1ad419f82d700f2 0x2a04440816f0496) (w 0x1444668519047a 0x1c00288dd0cea 0xc7c02086ef0016 0x117a03cc6d9001b)) (q (w 0xefc10c8459026e 0x3403c83bb1446 0x2ee0068d97000e 0x1c22280cd0081) (w 0x34005896d0802 0x6c020867500f2 0xd622280348193 0x10044c985691339))) (q (q (w 0x58c13c8d5f006a 0x92c56e86b5067e 0x19d406485191502 0x2c02780050036) (w 0x1e4003800d077e 0x2e05d80410dde 0x227433f84010199 0x1c22280410016)) (q (w 0x26f2005c079001a 0x3612a823d141a 0x2e02080790016 0x1b5c0328add0111) (w 0x2a041aa823304a2 0x1efc461801b0cea 0x1fc446488371102 0x1c7c04e40358bfe)))))) (q (q (q (q (q (w 0x2c01a8004809f 0x237201ac0070082 0xd60208035047a 0x1e62ff87950111) (w 0x1740b585ad03e1 0x252412087228113 0x128c02882d28177 0x25440448057093e)) (q (w 0x2ec0e381ef19c6 0x11144e5892f00f2 0x1437186ef000e 0x6c02085ff0c26) (w 0xd540c388c300a3 0x96446288810036 0xfdc125825504a2 0x238433f8a0d0802))) (q (q (w 0xd43f888c9106e 0x1c0028041063e 0x22636c80358016 0x115c22f821d0789) (w 0x246c13f80ac8193 0xf141068458815b 0x3241b88951019b 0x3666cb80d7877a)) (q (w 0x2b66cb80ad07ea 0x3664054884501b9 0x1040038035015a 0x2b42008bdc815b) (w 0x272c286809a815b 0x81c4b685f50e06 0x404057846b1326 0x94412c87b306aa)))) (q (q (q (w 0x22741de8a810496 0x17fc414885312b6 0x362c35840dd8cea 0x396222855501c7) (w 0x12c03c80510cc1 0x1b8c0728e770bfe 0x104002801b000e 0x2bc0c3890e80a3)) (q (w 0xef43d98d8b05ca 0x9c6c5866080f3 0xd54028807901cb 0xfdc125825104b2) (w 0x6c33a80dd141a 0x1c00580350112 0x14600280ad0082 0x2c403cca7f1421))) (q (q (w 0x1004414885312b6 0x2c002801b00a2 0x340208089006a 0x17ba005c0410112) (w 0xe640e6854103b2 0x36233809b00f6 0xd1419283271b6d 0x185425e8603001a)) (q (w 0xd5468d8ad70c36 0x4e446a400d8cea 0xc9434a86370a1e 0x22c41a285170d22) (w 0x1fc4466837900fe 0x19d41aa88811192 0x341288259016e 0x29c41b88c3192a))))) (q (q (q (q (w 0x23243f888810022 0x1b5c03288dd0cea 0x44c0a08ec4806b 0x28428b82790d8a) (w 0xb7430a8691032e 0x188c31d8355051a 0x95433a88c90fe2 0x237401a8c01119a)) (q (w 0x2c00380050082 0x51422a4035863e 0x5bc1fb88c504fe 0x10b2028c67f0432) (w 0x18e419f845b041a 0x9fc04983ed0d22 0x3c142f4802280f7 0x19fc35682fb00ff))) (q (q (w 0x7bc45887228113 0x8c03f857b0e76 0xd542ce8aa70682 0x13204dc10d0cfe) (w 0x119c05d8ce303e2 0x2dea026c6b50a2e 0x13405583250a1e 0x96417b86b50a2e)) (q (w 0xfdc044809b04a2 0x43433f83550b3a 0x61c4618c95002e 0x20dc1fb88c504fe) (w 0x23243f8844500a2 0x1c46e88810cfe 0xc7c01a88e10082 0xb240cb404d800a)))) (q (q (q (w 0x19fc0ab85a90c46 0x13446e805184aa 0x14020803511c2 0x194404640358016) (w 0x3b1462b404d9102 0x3b9c34e816d0a22 0x7dc2d5810b0c32 0x4ec4e988d48113)) (q (w 0x180c38f408d8262 0x40c03580830e66 0x1ae0b3816b0212 0x230c13d83b50755) (w 0x234c0358131011a 0x2dc46683790112 0x20dc0fb85af06aa 0x10446e8675009a))) (q (q (w 0x1fc40058007000a 0x13644080351192 0x16ac03083a903bd 0x53c46182c90a72) (w 0x237433a86230d22 0x13412a88c90fe2 0xd40208007000a 0x1a026c6d9006b)) (q (w 0x72041c03501b2 0x13401a80830da6 0x20e13d87dc803b 0x22600380d70069) (w 0xf9c3d98261081d 0x267415c8a2304fe 0x1a744b6846f0c9a 0x20a433a85ab058e)))))))) (q (q (q (q (q (w 0x6c2008a1112b6 0xd4020804d000a 0x26e04480070016 0x5b41288259009d) (w 0x13540068c210a1a 0x7dc2d5810b061a 0x274c4ce400d8dce 0x264c03581310276)) (q (w 0x256c414849f001a 0x19d41aa81f70b5e 0x3403c896c801b 0x1004041885311fe) (w 0x2c01a80050136 0x6c00e8089000e 0x362a006c041009a 0x19fc33084451426))) (q (q (w 0x104006804d113a 0x3940028007006a 0x134006889d0cfe 0x3601a80050082) (w 0xd40408d990069 0xe431e8c46803b 0x47c15b8279057e 0x2c00383bf0432)) (q (w 0x341a88255006a 0x2672027c01d0082 0x97413c8039092e 0x214c47f8d1b056e) (w 0x954414895b1326 0xe624f83510cea 0x13401c838f07dd 0x104006800b009e)))) (q (q (q (w 0x25b201cc035003a 0x10401c86d91802 0xd4002801d001a 0x18201cc0350dbe) (w 0x20a433a825502ba 0x42c0ef404f92b6 0x264c2d5804f10a6 0x340208675009a)) (q (w 0xe601c8005003a 0x14401c86df0069 0x104002800d003a 0x44440400b8016) (w 0x23c1b6400d800e 0x86c16787e3078a 0x10444082a70bfe 0x2352008c0070016))) (q (q (w 0x2334462813f03a6 0x20dc5ef80490246 0x1c3c3318e7704e2 0x110c5ef401d9186) (w 0x29c00e803585be 0x104006801111a6 0x36003800b000a 0x11434880931189)) (q (w 0x230c000c0070002 0x1c00583cb001a 0x23c17581188023 0x10a00ec70f0976) (w 0x6d435683150a22 0x165c348841d053e 0x2f7c1f0821b059e 0x7433182710202))))) (q (q (q (w 0x1c10c800b0e1e 0x4446e88d3006a 0x7f406683148023 0x29c1e9401d8192) (w 0x341568011003a 0x36377800b000e 0xf12008c2a7070d 0x238201ac40b0372)) (q (w 0x2202006c31f001a 0x4b201cc007033a 0x233403488d51d8a 0x1fc46f58c230472) (w 0x7e426a810f1192 0x2446e88d30b56 0x43c26a800111ba 0x232446988c30b56))) (q (q (w 0xf2c18f80390fe2 0x1114002804102ba 0x60058007001a 0x1c7c16682891735) (w 0x94364809d006a 0x30140f48a1d1842 0x7dc186816d14fe 0x135441b88c30752)) (w 0x16ac2ff804b1956 0x9992a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1026937275353866364),(1,5704785945),(2,1867872),(3,1867968),(4,2364141719275097131702419020618726951721697309),(5,1867821),(6,1026937275353628700),(7,56221470840213115388338220),(8,869287647083069468),(9,309515538777341530666057310233),(10,614076597166927524316241395756),(11,855746058855915593),(12,120409074098204),(13,917544),(14,106115220471836),(15,7822230203913374277697),(16,22542538678277),(17,20771378184469712380677541749804236825),(19,76169152746272812272721960),(22,1393950399321483278853942272146047749144649734),(23,497706303690294129259576655900),(24,4612194978516494032937),(25,41874982201103597483019781765073305628),(27,2535568626033715974153990345949212),(29,116561655931021),(30,16118228224111743219208161148293677060),(31,954862085170012225),(32,1867876),(34,544992183720534057),(35,497711139209105175631515451420),(41,436899197473169440),(42,130857454583910),(44,160624244433294611387716967714339827032068),(45,8449514115398290841644),(46,2535568626033900473129820974481412),(49,436889297707253777),(50,1736788),(54,4353868501142683164703),(55,7121298989296262676508),(56,61964864639088881522802821),(58,57430728268811178697031705),(59,36558070200627937442969352434000166940),(61,58337570441701507725631516),(62,692768809075429272462666902772816909139762192449561296902),(63,20771378184469712380718077446998753305),(66,900812294115631236),(67,436889300727308305),(69,136351589531732),(70,64382716296300646503751703),(71,79724055724060),(72,14295662716),(74,77524495597596),(75,12550791212),(76,1581243),(79,106115421798428),(80,61026049794084),(81,14228562004),(83,1581239),(84,12953510069),(87,117110136283164),(89,1482864),(90,4612194980716322463769),(92,130857454321766),(94,869297544567660588),(95,692767312406397636105820000565934001949709128107129249798),(96,11678236816),(97,20771479596517730934182070265711894534),(98,1298188117510212914352748025282566),(99,2292179704442002173759811773136902),(100,106115221553180),(103,427859558866821128),(104,497705094764506066768378560540),(105,4353913542086423437362),(111,792727003912568876),(112,766338323705350836229873413634406299284145931652591460358),(113,455616643958730710874564861976),(121,144130033160716307),(122,1393957206630356662638354644478207282345353239),(124,1260130953213365679449002533137231382912827398),(135,3726656680787043393541),(136,102814941577260),(139,84122639949852),(141,99515802738716),(143,99516071190556),(144,117108257234972),(145,120409476784156),(147,99515802624028),(148,117107988668444),(154,545829700012189236221973287023873815003140),(158,110620881945343517501292590),(163,2039988),(164,121508115251228),(165,828761848245592092),(166,6899893016721308876828),(168,138551351476269),(169,104461188825168),(171,563012082607030308),(172,1967621538212811443480300559171590),(178,1349348908924422015234269492124276749498523654),(183,106115288473640),(188,37783101282031965672022041),(190,102814001233948),(198,869299193969549478),(199,508967238280945737),(200,869297544097824796),(204,120409073868828),(205,7121298996997743968300),(207,986391133604241540),(208,563012083009724501),(212,12913157748044910034974),(216,102815276302364),(217,869295895031840812),(223,990879889287708700),(225,8032114009535237776278403963666438),(226,95668316930076),(232,4501271293853754974231),(234,8117508754716224552988),(235,51682885427219),(244,247715023881969684),(249,184663529318678545),(252,508960090381066257),(254,106114751537196),(260,4169450602746106511377),(262,106113677910044),(263,55617265986639707501142045),(264,32039855012065095822385156),(268,106113677860892),(270,106113677795356),(272,279807092532163871304199512068),(274,65289853454955023696666717),(281,59380540940293),(282,10773348927049614794756),(289,99517145063468),(297,12550660124),(301,48362493651403660512296988),(302,1764780107087473812536668566265862),(307,16949421726364764853336067889973862406),(308,1062946280089681964),(309,2535581005434108827956737793564678),(311,1062946280492531756),(313,130307497500716),(314,1384560),(315,12953542826),(317,12953575607),(319,12953575611),(330,92919941062758),(332,96218610196582),(334,869295894964732048),(335,12953575583),(336,106113677393948),(337,88520954478620),(339,106114751733804),(341,128108474212454),(344,292170473846228521325665894420),(353,1837526928123854914),(358,1949886),(370,869295895366516764),(372,97317853175852),(375,7121258456904314716204),(382,121510732496924),(383,83419276146178874316881938),(386,71636086706040582014279724),(389,131403116462125),(390,414379000178384921),(391,14228070512),(394,106114751643692),(397,7121298989300558536748),(399,1474680),(409,97318121750572),(414,103),(417,68726658211932),(419,2292174755704602402217194485432326),(433,118210989703191),(435,104466155331628),(439,869294245227429932),(442,382836206574133256),(448,104466155217043),(458,138550545227821),(468,954862078995406869),(470,250093207523047748132936032262),(482,12953575568),(498,8117288052494147354652),(515,19607451722954899014019324377672318980),(525,106115422871596),(526,16040452198),(527,477901076893251419556918919212),(529,842266049990410284),(537,968384432145981542),(542,2292184664664640061592714541776902),(547,8707894634869057962028),(549,869299193835233324),(563,163424709612943488351884935172),(575,79791760641907464358526992),(576,11953940561512800755716),(580,117659824758903),(586,179227241136199),(589,128108473950310),(590,1067479020399394860),(604,508960089911697440),(605,990879888884989980),(609,98966247743553),(616,59380809375812),(618,50583239368723),(619,4353868501140803870751),(639,1783450743219552262),(640,4612235519711112863829),(644,1783483732595408962),(646,436879402505281556),(653,436889300592893960),(661,563012082607030340),(665,35666890761363059643064389),(682,833265441161150488),(688,1031442525658071142),(701,563017031214702669),(705,4612194980717128130608),(706,18777576772945426987448546528529203206),(718,68726725288027),(751,1648378493627318318),(763,120960775880800),(764,120960239009888),(786,30226724546072329909936153),(792,563012081197359145),(794,69218936178212807294337126),(795,1071984269093052518),(802,118210990096486),(803,2535568626033900441594725897805830),(812,4612194978517299175441),(845,1071982616738316390),(856,99516003549208),(871,125905424130092),(913,1765436344710070278),(914,14647012050793696116740),(916,1806001730732261442),(923,3318025),(925,1769972933713297474),(926,454886104903131141),(927,4612194980717128228884),(928,2150158272886626212480041504374800),(930,3763523139640452431888),(933,3252501),(942,160632054601169382626107940090377303957524),(946,118781131196211020866011172),(947,3350817),(949,3252517),(956,17614238565688349123615164721960976390),(958,3350827),(959,508966138030661649),(962,1967626492089252924174547663650822),(966,3350845),(973,14499519186090680950788),(974,3252549),(975,531457195313979417),(977,3252551),(983,531478088451285062),(992,981896881436475563),(1007,262470491963644309505084358662),(1011,954852191243370580),(1015,98966919331972),(1032,14499438109751106387972),(1033,117655663714311),(1077,990902429678772320),(1098,249),(1112,62129655382063),(1146,1764733062343260568157081175195652),(1182,184665178854596613),(1188,19345137664821423367127046),(1198,106114550341785),(1202,163424709428498568361369796612),(1209,436871705521209361),(1211,158471136067117589551607054342),(1221,30529029805961730265759748),(1234,262470491963644302907209203716),(1253,508963389318815791),(1262,454916894383251476),(1288,12147720276),(1299,55617266090229096470323292),(1343,3726679198787327729689),(1347,819747502366670895),(1354,106115422937242),(1361,508960089106333704),(1363,67627213692964),(1364,328785314464317460),(1366,12483649703),(1371,855785096552456355),(1375,3579051196402905620505),(1386,46734747377693),(1394,508960090381426720),(1396,50583374045204),(1408,391847256133091353),(1409,508967237542551600),(1417,391843405828882440),(1430,508966138030923824),(1447,50583374045252),(1448,680108418610380838),(1469,153826074712310752356334116195437035700228),(1484,563017030879158357),(1501,4169401049959085973529),(1515,4169401049958951755801),(1519,14631403700),(1520,50583239335955),(1526,436871705521192977),(1545,1677885447),(1552,53332421550100),(1553,62129588445220),(1565,302093036623936559932040830997),(1569,563009333827960900),(1572,125906564653101),(1585,59380406231075),(1598,328785315336847385),(1599,508966138701799465),(1610,100067638714487),(1621,6174711875),(1625,563017031214604365),(1645,16912449636),(1659,207996898847158477818741964804),(1676,53331682893845),(1679,531457195314110505),(1680,563009333223923732),(1690,563012082741321764),(1732,55617265986636958722130005),(1733,55617265986636958722170965),(1734,100067705520182),(1735,454910294360268805),(1738,563012082606833700),(1740,12147687536),(1767,163418362088262686699541282820),(1791,531472589483319315),(1851,7248584771),(1860,16644874360),(1893,138550545227805),(1894,1807965587151371051030),(1898,66497819971824075770527772),(1914,562997787881611289),(1922,563009333827960868)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478455 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x59c46a83631199 0xea40fb830d14fe 0x1c0208009106e 0x1c05380050b56) (w 0x25940b2400991a6 0x23741d481f303d2 0x43c3f888371186 0x1040048cab09aa)) (q (w 0x1c05380050b56 0x234c18f800d0002 0x14740d440018122 0x3613d8ab68013) (w 0xf1406a80db083d 0xef4225845f04fe 0x1c44e8243054e 0x9600580010db2))) (q (q (w 0xd606482190365 0x93c61d86ff0ec9 0x1c8c1cd872502b2 0x7e426b896509fe) (w 0xd42d5810f09aa 0x26f4373837b1a3e 0x2a405e88ff123a 0x264c1df895b1052)) (q (w 0x1b4c4e088530dbe 0x1040128007000a 0xe600580010db2 0xdd428d8467080d) (w 0x11d41d68067049e 0x308a021cd8f1a3e 0x30843a084670562 0x22024cbed13ba)))) (q (q (q (w 0x16401e896502be 0x9f43e38049020a 0x10c0b2813504ba 0x1e7c68f837b1b1e) (w 0x1b4c4e08a110dce 0x24744de882912b6 0x5944de4009813e 0x2f840f48bed12ca)) (q (w 0x256c41485ab0216 0xf650881f7127a 0xce0fe821d0065 0x1b4c4e0803d0011) (w 0x2405488fe8013 0x436c80250072 0x2c00380050082 0x32415388328003))) (q (q (w 0x5bc41b4009806a 0x2600580070012 0x96106821d0221 0x2244487827f0635) (w 0x9fc0128454806b 0xf61fc80008073 0xc6c021c09712b9 0x220401e88c504fe)) (q (w 0x2441b800b000e 0xf604c89188013 0x16a425d812111a5 0x177c0c740498b32) (w 0x100c2be8d1f119a 0x234c3e8878d044a 0x16b4237873b0586 0x36546118d350b52))))) (q (q (q (q (w 0x19c42ce88c91e0a 0x1fbc02388cc8097 0x1c9439480e908e6 0x4840d887870f12) (w 0x234c23788c50806 0x1c2c01b852b0df6 0x167446487f10686 0x74407b40478ce2)) (q (w 0x4f408a82e3068e 0xb0c3e8874b0efa 0x1b144c5873b0a12 0x136631861309a2) (w 0x8942be80171199 0xdec68f804d08de 0x60c0a688c50df6 0x25409083c5037e))) (q (q (w 0x16b402488d3011e 0x95c02385990b52 0x318c2ce804b0496 0x232446188dd0ce2) (w 0x2c22282190fe2 0x1400383b7192a 0x1040008009063e 0x1362d8826a8097)) (q (w 0x127c108851702a5 0x11cc0f58346809f 0x13c4668b2d15ca 0x167412b804f809a) (w 0x237433881570a56 0x231413f87f11192 0x12c2d883f90686 0x1040028001000e)))) (q (q (q (w 0x5f2025c8370012 0x11a01cc03903fa 0x55c1258257049e 0x212023c8dd088a) (w 0x7840bd81770afa 0xf140df8455062a 0x234c04780950242 0x8642cc85a90092)) (q (w 0x14aa023c2ad008e 0x1fc42ce8343009e 0x55c12b86711192 0xfe4462827f0b62) (w 0x12c41b88dd008e 0x1c00280410012 0x1f7a004c0010016 0x1fc61181ff1162))) (q (q (w 0x11e338859d0046 0x1260ff85e9018d 0x184c21e86930421 0x12e2ff89cb0466) (w 0x5ac20b80290441 0x12c046839902ce 0x167446488cd008e 0x1404469857b06f6)) (q (w 0x1e7c37d870b0092 0xc7c33888c3192a 0x18c4bb40298fe2 0x146445886ad01ea) (w 0x1c2c0248029165a 0x1fc437d837b0f3e 0xc7c64a86711192 0xdc01640299186)))))) (q (q (q (q (q (w 0x7bc024404b8ce2 0xe0409487ee8093 0x16a446980251daa 0x960d8827f0b32) (w 0x12c28c88b10185 0x111401488c5004a 0x237433888c90fe2 0x30414b83a4804b)) (q (w 0xed40cd820d043a 0x24440802504f6 0x14003800b0002 0x3c406940258082) (w 0x95c15887df12ca 0x23402389730736 0xdec68f879f0af6 0x234c2ce86fb008a))) (q (q (w 0x1fc446486710c8e 0x2334461831f192a 0xf4c01c88c48053 0xe6156815d028e) (w 0x34c5bd855103ad 0xd1c23c86ad0e8a 0x2f5c28c8bbb06b6 0x1e7c014857b165a)) (q (w 0x1bec022837b1a3e 0x318c64a88c30072 0x1fc446486710b3a 0x1342014c31f11ba) (w 0xe63ef87230f36 0x13e0ff85e91162 0xe0c1f180ed01e5 0x1abc4d28321064e)))) (q (q (q (w 0x13c01c834918fe 0x318c323804704ae 0x1c2c2bd877f0b3a 0x33a01cc6710df6) (w 0x7bc35a85f1056a 0x4cc766813c808f 0x1cec4d282110fa2 0x13e12b80ab18c6)) (q (w 0x153436585670911 0x4cc0b3810101e2 0x13442378cf70706 0x8c12b804f0c02) (w 0x1c2c2cc803903de 0x318c32386fb0af6 0x1c2011c6710b3a 0x5340fe808f043a))) (q (q (w 0x6454a817d17be 0x234c4668023118a 0x1fc446486710c8e 0x66014831f11ba) (w 0x1fc41a3869300a9 0x8e348848d1192 0x19c40f7804700e9 0x194c35680230a32)) (q (w 0x14642c18bbb08e6 0x9ec00c849f17ae 0x94156859d0052 0x2c00388dd0ce2) (w 0x400481470082 0x5e40164019800a 0x8e0fb85b115ca 0x1c222804111ba))))) (q (q (q (q (w 0x6400487f10016 0x172012c001000a 0x2374338802995ca 0x7dc012893d0026) (w 0x2446480190b62 0x260208001000a 0x22009ce77006d 0xba414e40198166)) (q (w 0x92c553825b011e 0xefc08f814b0432 0x19c401b86b0804b 0x16a4358402d907e) (w 0x643388025005a 0x240038041088a 0x9600280010016 0x1b7c01a8043121d))) (q (q (w 0xd63388d8a805b 0x38c01a83f90059 0x11142aa801b0ce2 0x2c0048041000e) (w 0xb60008005004a 0x243a01ac27f06cd 0x36241fc86df017a 0x16c41df80b30ce2)) (q (w 0x213c02686b0806f 0xb401b883f0fc2 0x1040008005004a 0x96003800b0012) (w 0x1f2013c3bd004d 0x15c17782950bfe 0x34172816d0412 0x40408d81270fce)))) (q (q (q (w 0x203c448804906de 0x1e041af400d888a 0x11cc39d88b10196 0xd0c28c858315ca) (w 0x203c006804b1886 0x362c73b859d0dbe 0x104222801b0ce2 0x940ae80270016)) (q (w 0x1c00087010012 0x203c011400d800a 0x9c00d820f088a 0x3436f870102ba) (w 0x2400080050082 0x3601280070016 0x5f200dcd990011 0x255c32340238066))) (q (q (w 0x22c33886d3104a 0x10400486d3001a 0x1401280010036 0x19c589875c8037) (w 0x6c448780450072 0x1434609873f0fce 0x404057811b024e 0x9e37386711cee)) (q (w 0x19c437d8b990145 0x4e2d48012805b 0x1c040168023121d 0x9c22286710026) (w 0x7bc01c40238dbe 0x4c44878aa902ce 0x9ec1d783a70362 0x49c60988f30fce))))))) (q (q (q (q (q (q (w 0x39dc08080af0236 0x8c22286710026 0x308c63e8210804f 0x16b4125873d1b2a) (w 0x634513838d04f2 0x19c42ce827b075e 0x4c01180271b1a 0x2422280190ce2)) (q (w 0x10400080070016 0x94002801b001a 0x2e1fc803c8013 0x2c33880b50051) (w 0x242d881f7127a 0x1c0008025001a 0x642000c041000a 0x182c00040058836))) (q (q (w 0x2636d8000800f 0xfe4005c0991189 0xa041a482bc801b 0x6636e80008027) (w 0x200dc6d50001 0x1c240402384e6 0x9e0038234804b 0x2014cc490001)) (q (w 0x1584000402d9d12 0xde31a80008067 0x189201cc2ab0001 0x1a6c000403d800e) (w 0x10e24d80008083 0x2022c49d0001 0x16c0004047888e 0x636780008093)))) (q (q (q (w 0x336a025c00701c1 0x2f5c46e4007800e 0x1364408837119a 0x2202020c2990081) (w 0x234c41b88cd157e 0xee01d8268809f 0x23344408bbb11b9 0x23c0024051906e)) (q (w 0x1600082a704d2 0x4153803b008d 0x24469403b8012 0x9bc0028aac80af) (w 0x2d42002c001054e 0x198c5cc86450d86 0x20dc13c803d000a 0x162a780490066))) (q (q (w 0x1bec68c81231189 0x9d45cc8d210a32 0x233401d8663008a 0x325447085a9000a) (w 0x1c13b8028800b 0x10c21986370616 0x9d433c80168087 0x23341fb88c504fe)) (q (w 0x14021801791c2 0x1e740158024800b 0xc1403988368087 0xfa41f38ef5033e) (w 0x231413f84230246 0x198c0228b990df6 0x2ba42378101008e 0x238446a85a9169e))))) (q (q (q (q (w 0x10620e8040808f 0x99c4a482870735 0x12632c8b010276 0x86422a83710321) (w 0x1b0c0248837078e 0x9fc13a86791732 0xa42008ae900da 0x23542d483f7093e)) (q (w 0x111447088c9002e 0x11c64a88130082 0x164618057000a 0x347c3cf8cb30095) (w 0xf40d888c50df6 0x373a00bc7f11192 0xe6c0ac80eb0042 0x23141bd8d1f09ae))) (q (q (w 0x8bc3f888c90362 0xfe401a88c48043 0x237413c80170042 0x220464a80370066) (w 0x153c00488d30b52 0x128c00980be802f 0x1340278051106e 0x1fc4464800911a6)) (q (w 0x4e46688dd1102 0x9e40628021150d 0x8644087f1192a 0x2c0c4088327072d) (w 0x81414083490ec6 0x2a8c043805f01f2 0x70c05282048067 0x12543d387a30ece)))) (q (q (q (w 0x69c3bc40338066 0xb343488b030692 0xfe40fc88c504fe 0x73c009815d0066) (w 0x2b9428c81a10bd6 0x11142a78017119a 0x16a43f888c9192a 0x237400488d31102)) (q (w 0x99c1be825c8027 0x1ca43a682fe802f 0x843d78dff0972 0x1b402a80b9091a) (w 0x127c00b8039192a 0x23243f8888115d2 0x1e2a010c00911a6 0xd24201847f0e6e))) (q (q (w 0xce05282811a3e 0x1e742c286770049 0xcc3c281c30baa 0x1b40d080210d22) (w 0x127c00b802b192a 0x1fc444085a915d2 0x5e00488d31192 0x14c284879d0049)) (q (w 0x5c68c8ad50a2e 0x14b40d088c9093e 0x16a45a78ae90056 0x23d200bc00911a6) (w 0x2940508327004e 0x1f443b58b030bbe 0x11c439d8509068e 0xac00b88cd0a66)))))) (q (q (q (q (w 0x23545748b4f00da 0x111446e80130342 0x16a43f888c9192a 0x238400488d31102) (w 0x142402185428027 0x34842ce85170d82 0xc40d086311732 0x16a400988dd0cf2)) (q (w 0x234c47088c91102 0x6c46180050012 0xfc46340058032 0xb400c80050012) (w 0x1bc06883c4800b 0x1c04c8029054e 0x1e0028041038a 0xc41b83f3005d))) (q (q (w 0x194463815111c2 0xe00280070012 0x3c3e082fd00ed 0xf14011808f01be) (w 0x400a803b053e 0x1040e28009054e 0x2a003c0050132 0x1c005c8e107ee)) (q (w 0x2c00840038006 0x130c46340038006 0xbf40cc8596800f 0xccc0478269008a) (w 0xfcc462825302fa 0x231c0a888e10002 0x752000c0050006 0x21ac2fb85f902ea)))) (q (q (q (w 0xa8400e83d30292 0x1ec4624003800a 0x24001830f07ee 0xf9408b87ee8007) (w 0x23140a481b11daa 0x1c005c2a307e6 0x238400188c702a2 0x4002800911a6)) (q (w 0x341ff88c68003 0x6c00c88e10002 0x60538019063e 0x24000800700c9) (w 0x2400f800a8007 0x447088c7072a 0x3b2c46340038006 0x6c00c80010006))) (w 0xcf444a8019063e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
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
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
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
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h44 h52 h58 h63 h64 h111 h117 h120 h122 h123 h125 h128 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3912,(R u1 Z5 1),(R u1 Z5 1)⟩,Z777,(R u30 Z1520 30),(R u57 Z2493 57)⟩,⟨⟨Z188,(R Z3981 u26 26),Z188,Z188⟩,Z922,Z1735,Z2772⟩,⟨⟨Z440,(R Z4049 u63 63),Z440,Z440⟩,Z1106,Z1958,Z3158⟩,⟨⟨Z598,Z4128,Z598,Z598⟩,(R u57 Z1253 57),Z2267,Z3546⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3931 u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,Z800,Z1581,(R Z2590 u113 113)⟩,⟨⟨(R u7 Z303 7),(R Z3999 u26 26),(R u7 Z303 7),(R u7 Z303 7)⟩,Z958,Z1819,Z2850⟩,⟨⟨Z479,Z4065,Z479,Z479⟩,(R u7 Z1145 7),Z2034,Z3320⟩,⟨⟨(R Z647 u69 69),Z4147,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1384,Z2335,Z3644⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3947,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z833 u145 145),Z1603,Z2677⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4016 u63 63),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1004,Z1863,(R u57 Z2924 57)⟩,⟨⟨Z512,Z4084,Z512,Z512⟩,Z1183,Z2135,Z3386⟩,⟨⟨(R Z702 u94 94),Z4165,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1433,Z2362,Z3750⟩⟩,⟨⟨⟨Z158,Z3965,Z158,Z158⟩,Z892,Z1659,(R Z2722 u181 181)⟩,⟨⟨(R u71 Z368 71),(R Z4032 u26 26),(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1044 u5 5),Z1905,(R u122 Z2998 122)⟩,⟨⟨Z548,(R Z4102 u63 63),Z548,Z548⟩,Z1205,(R (R Z2221 u111 111) u123 123),Z3469⟩,⟨(R u71 Z742 71),(R u30 Z1452 30),Z2435,Z3895⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3916,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z782,(R u30 (R Z1526 u26 26) 30),(R u57 Z2506 57)⟩,⟨⟨Z247,Z3985,Z247,Z247⟩,Z932,Z1760,Z2799⟩,⟨⟨Z451,Z4053,Z451,Z451⟩,Z1115,(R u37 (R u7 Z1974 7) 37),(R u30 Z3178 30)⟩,⟨⟨Z618,Z4132,Z618,Z618⟩,(R u122 Z1330 122),Z2272,Z3602⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3935,(R u1 Z43 1),(R u1 Z43 1)⟩,Z804,Z1585,(R (R Z2615 u52 52) u179 179)⟩,⟨⟨(R u7 Z311 7),Z4003,(R u7 Z311 7),(R u7 Z311 7)⟩,Z968,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2869⟩,⟨⟨Z484,Z4069,Z484,Z484⟩,(R u71 Z1158 71),Z2055,Z3324⟩,⟨⟨(R u30 Z668 30),Z4151,(R u30 Z668 30),(R u30 Z668 30)⟩,(R (R Z1391 u89 89) u123 123),Z2341,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3951,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z859 u89 89) u113 113),(R u30 Z1609 30),Z2689⟩,⟨⟨(R u7 Z341 7),(R Z4020 u26 26),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1014,Z1868,(R u57 Z2928 57)⟩,⟨⟨Z522,Z4089,Z522,Z522⟩,Z1189,(R (R Z2142 u58 58) u170 170),Z3413⟩,⟨(R u7 Z707 7),Z1438,Z2369,Z3756⟩⟩,⟨⟨⟨Z163,Z3969,Z163,Z163⟩,Z902,(R u37 (R u1 Z1678 1) 37),Z2757⟩,⟨⟨Z387,Z4036,Z387,Z387⟩,Z1051,(R u37 Z1911 37),(R u57 Z3013 57)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R Z4110 u120 120),(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,Z1213,Z2253,Z3488⟩,⟨Z759,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2450,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3922,(R u65 Z23 65),(R u65 Z23 65)⟩,Z790,Z1556,Z2560⟩,⟨⟨Z288,Z3990,Z288,Z288⟩,Z944,Z1787,Z2806⟩,⟨⟨(R Z461 u26 26),Z4057,(R Z461 u26 26),(R Z461 u26 26)⟩,(R Z1126 u94 94),Z2011,(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨Z628,Z4137,Z628,Z628⟩,Z1355,(R u37 Z2278 37),Z3608⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3939,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u1 Z814 1),Z1590,Z2626⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4007,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z973,Z1846,(R (R Z2882 u52 52) u184 184)⟩,⟨⟨Z493,Z4073,Z493,Z493⟩,(R u71 Z1167 71),(R u57 Z2074 57),Z3351⟩,⟨⟨Z680,Z4156,Z680,Z680⟩,Z1422,Z2345,Z3668⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3957,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z871,Z1637,(R Z2698 u120 120)⟩,⟨⟨(R Z360 u136 136),(R Z4024 u26 26),(R Z360 u136 136),(R Z360 u136 136)⟩,Z1019,(R u37 Z1880 37),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z529,Z4094,Z529,Z529⟩,Z1195,Z2181,Z3424⟩,⟨(R u7 Z716 7),Z1443,Z2375,Z3820⟩⟩,⟨⟨⟨Z180,Z3973,Z180,Z180⟩,Z907,Z1723,Z2764⟩,⟨⟨(R u1 Z396 1),Z4040,(R u1 Z396 1),(R u1 Z396 1)⟩,(R (R Z1075 u69 69) u117 117),(R u101 Z1934 101),(R u122 Z3092 122)⟩,⟨⟨Z581,Z4114,Z581,Z581⟩,Z1225,Z2257,Z3500⟩,⟨Z768,(R u30 Z1503 30),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z3903 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3926,(R u65 Z32 65),(R u65 Z32 65)⟩,Z796,Z1565,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z292,(R Z3995 u120 120),Z292,Z292⟩,Z950,Z1813,Z2819⟩,⟨⟨Z469,(R Z4061 u120 120),Z469,Z469⟩,(R u7 Z1135 7),Z2028,(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨Z635,(R Z4143 u120 120),Z635,Z635⟩,(R (R Z1364 u28 28) u155 155),Z2329,Z3632⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3943,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u1 Z823 1),Z1595,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u71 Z327 71),Z4011,(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R Z993 u52 52) u148 148),Z1854,(R u57 Z2920 57)⟩,⟨⟨Z499,(R Z4078 u63 63),Z499,Z499⟩,(R u71 Z1174 71),Z2117,Z3359⟩,⟨⟨Z687,(R Z4161 u63 63),Z687,Z687⟩,Z1428,Z2353,Z3691⟩⟩,⟨⟨⟨Z153,Z3961,Z153,Z153⟩,Z883,(R (R Z1655 u94 94) u128 128),(R u37 Z2712 37)⟩,⟨⟨(R u71 Z364 71),(R Z4028 u26 26),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1023,(R u101 Z1890 101),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z541,Z4098,Z541,Z541⟩,Z1200,(R (R Z2194 u44 44) u171 171),Z3443⟩,⟨(R u7 Z725 7),(R u30 Z1448 30),Z2389,Z3825⟩⟩,⟨⟨⟨Z184,Z3977,Z184,Z184⟩,Z917,Z1728,Z2768⟩,⟨⟨(R u65 Z415 65),Z4044,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u30 Z1091 30),(R u101 Z1938 101),(R u57 Z3111 57)⟩,⟨⟨Z594,Z4121,Z594,Z594⟩,(R Z1234 u120 120),Z2262,Z3521⟩,⟨Z773,(R u30 Z1510 30),(R (R Z2485 u111 111) u128 128),Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3913,(R u1 Z6 1),(R u1 Z6 1)⟩,Z778,(R u30 (R Z1521 u26 26) 30),(R u57 Z2497 57)⟩,⟨⟨Z189,Z3982,Z189,Z189⟩,Z924,Z1751,Z2773⟩,⟨⟨Z441,Z4050,Z441,Z441⟩,Z1109,(R u37 (R u7 Z1962 7) 37),Z3166⟩,⟨⟨Z599,Z4129,Z599,Z599⟩,(R u57 Z1254 57),Z2268,Z3550⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3932 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,Z801,Z1582,Z2594⟩,⟨⟨(R u7 Z304 7),Z4000,(R u7 Z304 7),(R u7 Z304 7)⟩,Z961,Z1822,(R (R Z2853 u117 117) u120 120)⟩,⟨⟨Z480,Z4066,Z480,Z480⟩,(R u7 Z1146 7),Z2048,Z3321⟩,⟨⟨(R Z651 u69 69),Z4148,(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1388 u89 89),Z2336,Z3645⟩⟩,⟨⟨⟨Z87,Z3948,Z87,Z87⟩,(R u65 Z840 65),Z1604,Z2681⟩,⟨⟨Z334,(R Z4017 u26 26),Z334,Z334⟩,Z1006,Z1864,(R u57 Z2925 57)⟩,⟨⟨Z514,Z4085,Z514,Z514⟩,Z1184,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3388⟩,⟨⟨(R Z703 u94 94),(R Z4166 u63 63),(R Z703 u94 94),(R Z703 u94 94)⟩,Z1434,Z2365,Z3752⟩⟩,⟨⟨⟨Z159,Z3966,Z159,Z159⟩,Z895,(R u37 (R u1 Z1666 1) 37),Z2753⟩,⟨⟨(R u71 Z369 71),(R (R Z4033 u26 26) u63 63),(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1046 u5 5),(R u37 Z1906 37),(R u57 Z3001 57)⟩,⟨⟨Z551,Z4105,Z551,Z551⟩,Z1206,(R (R (R Z2222 u105 105) u111 111) u123 123),Z3470⟩,⟨(R u71 Z745 71),(R Z1473 u157 157),Z2437,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3919,(R u65 Z19 65),(R u65 Z19 65)⟩,Z785,Z1553,Z2541⟩,⟨⟨Z284,Z3986,Z284,Z284⟩,Z935,Z1763,(R (R Z2800 u117 117) u120 120)⟩,⟨⟨Z453,Z4054,Z453,Z453⟩,Z1118,(R u101 (R u71 Z1988 71) 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨(R Z620 u5 5),Z4133,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u122 Z1334 122),Z2273,Z3603⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3936,(R u1 Z44 1),(R u1 Z44 1)⟩,Z808,Z1586,(R (R Z2616 u52 52) u179 179)⟩,⟨⟨(R u7 Z314 7),Z4004,(R u7 Z314 7),(R u7 Z314 7)⟩,Z969,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2875⟩,⟨⟨Z485,Z4070,Z485,Z485⟩,(R u71 Z1161 71),(R Z2060 u120 120),Z3325⟩,⟨⟨(R u30 Z671 30),(R Z4152 u63 63),(R u30 Z671 30),(R u30 Z671 30)⟩,(R Z1392 u123 123),Z2342,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3953,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z864,Z1614,Z2693⟩,⟨⟨(R u7 Z342 7),(R Z4021 u26 26),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1016,Z1869,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z523,Z4090,Z523,Z523⟩,Z1191,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3415⟩,⟨(R u7 Z710 7),Z1439,Z2370,Z3810⟩⟩,⟨⟨⟨Z164,Z3970,Z164,Z164⟩,Z903,(R u101 (R u65 Z1692 65) 101),Z2758⟩,⟨⟨(R u1 Z389 1),Z4037,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1054,(R u37 Z1913 37),(R u57 Z3014 57)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4111,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,Z1219,Z2254,Z3491⟩,⟨Z762,(R (R Z1497 u94 94) u125 125),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3923,(R u65 Z25 65),(R u65 Z25 65)⟩,Z791,Z1558,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨Z289,Z3991,Z289,Z289⟩,Z945,Z1788,Z2807⟩,⟨⟨(R Z465 u26 26),Z4058,(R Z465 u26 26),(R Z465 u26 26)⟩,(R Z1127 u94 94),Z2022,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z629,Z4138,Z629,Z629⟩,Z1358,(R Z2299 u173 173),Z3610⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3940,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u1 Z817 1),Z1591,Z2639⟩,⟨⟨(R u71 Z319 71),Z4008,(R u71 Z319 71),(R u71 Z319 71)⟩,Z976,Z1851,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z494,(R Z4075 u120 120),Z494,Z494⟩,(R u71 Z1169 71),(R u57 Z2076 57),Z3352⟩,⟨⟨Z682,(R Z4157 u63 63),Z682,Z682⟩,Z1423,Z2346,Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3958,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z876,Z1638,(R Z2699 u120 120)⟩,⟨⟨(R u71 Z361 71),(R Z4025 u26 26),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1020,(R u37 Z1883 37),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z535,(R Z4095 u120 120),Z535,Z535⟩,Z1197,Z2188,Z3425⟩,⟨(R u7 Z720 7),Z1444,Z2376,Z3821⟩⟩,⟨⟨⟨Z181,Z3974,Z181,Z181⟩,Z908,Z1724,Z2765⟩,⟨⟨(R u1 Z398 1),Z4041,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1076,(R u101 Z1935 101),(R u122 Z3093 122)⟩,⟨⟨Z586,Z4115,Z586,Z586⟩,(R Z1230 u120 120),Z2258,Z3501⟩,⟨Z769,(R u30 Z1504 30),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3904 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3927,(R u65 Z33 65),(R u65 Z33 65)⟩,Z797,(R Z1577 u63 63),(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z293,Z3996,Z293,Z293⟩,Z952,Z1814,(R Z2830 u63 63)⟩,⟨⟨Z472,Z4062,Z472,Z472⟩,(R u7 Z1137 7),Z2029,Z3317⟩,⟨⟨Z637,Z4144,Z637,Z637⟩,(R (R Z1365 u28 28) u155 155),Z2330,Z3633⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3944,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u1 Z827 1),Z1597,(R Z2645 u123 123)⟩,⟨⟨(R u71 Z328 71),(R Z4013 u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R (R Z994 u28 28) u52 52) u148 148),Z1855,(R u57 Z2921 57)⟩,⟨⟨Z503,Z4079,Z503,Z503⟩,(R u71 Z1175 71),Z2122,Z3382⟩,⟨⟨Z689,(R Z4162 u120 120),Z689,Z689⟩,Z1429,Z2356,Z3696⟩⟩,⟨⟨⟨Z155,(R Z3962 u26 26),Z155,Z155⟩,(R Z885 u26 26),(R (R Z1656 u94 94) u128 128),(R u37 Z2714 37)⟩,⟨⟨(R u71 Z365 71),(R Z4029 u26 26),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1032,(R u101 Z1891 101),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z545,Z4099,Z545,Z545⟩,Z1201,(R (R (R Z2217 u105 105) u111 111) u123 123),Z3445⟩,⟨(R u71 Z733 71),(R u30 Z1449 30),(R Z2406 u63 63),Z3854⟩⟩,⟨⟨⟨Z185,Z3978,Z185,Z185⟩,Z918,Z1729,Z2769⟩,⟨⟨(R u65 Z418 65),(R Z4046 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u30 Z1094 30),(R u101 Z1939 101),(R u57 Z3112 57)⟩,⟨⟨Z595,(R Z4124 u120 120),Z595,Z595⟩,(R u57 Z1248 57),Z2263,Z3524⟩,⟨Z774,(R u30 Z1514 30),(R (R Z2486 u111 111) u128 128),Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3914,(R u1 Z10 1),(R u1 Z10 1)⟩,Z779,(R u30 (R Z1522 u26 26) 30),(R u57 Z2499 57)⟩,⟨⟨Z190,Z3983,Z190,Z190⟩,Z926,Z1754,Z2778⟩,⟨⟨Z444,Z4051,Z444,Z444⟩,Z1112,(R u37 (R u7 Z1971 7) 37),(R u30 Z3167 30)⟩,⟨⟨Z609,(R Z4130 u63 63),Z609,Z609⟩,Z1328,Z2269,Z3598⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3933,(R u1 Z39 1),(R u1 Z39 1)⟩,Z802,Z1583,Z2607⟩,⟨⟨(R u7 Z305 7),Z4001,(R u7 Z305 7),(R u7 Z305 7)⟩,Z964,Z1825,(R (R Z2855 u117 117) u120 120)⟩,⟨⟨Z482,Z4067,Z482,Z482⟩,(R u7 Z1148 7),Z2050,Z3322⟩,⟨⟨Z652,(R Z4149 u120 120),Z652,Z652⟩,(R (R Z1389 u89 89) u123 123),Z2339,Z3647⟩⟩,⟨⟨⟨Z88,Z3949,Z88,Z88⟩,(R u65 Z843 65),Z1606,Z2683⟩,⟨⟨(R u7 Z339 7),(R Z4018 u26 26),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1010,Z1866,(R u57 Z2926 57)⟩,⟨⟨Z515,Z4086,Z515,Z515⟩,Z1186,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3390⟩,⟨⟨(R Z704 u94 94),(R Z4167 u63 63),(R Z704 u94 94),(R Z704 u94 94)⟩,Z1436,Z2366,Z3753⟩⟩,⟨⟨⟨Z160,Z3967,Z160,Z160⟩,Z897,(R u37 (R u1 Z1672 1) 37),Z2754⟩,⟨⟨(R u71 Z370 71),Z4034,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1047 u5 5),(R u37 Z1907 37),(R u57 Z3002 57)⟩,⟨⟨Z557,Z4107,Z557,Z557⟩,Z1209,Z2250,Z3471⟩,⟨(R u71 Z748 71),Z1487,Z2439,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3920,(R u65 Z21 65),(R u65 Z21 65)⟩,Z787,Z1554,Z2547⟩,⟨⟨Z285,Z3987,Z285,Z285⟩,Z940,Z1765,(R (R Z2801 u117 117) u120 120)⟩,⟨⟨Z455,Z4055,Z455,Z455⟩,(R Z1123 u94 94),(R u101 (R u71 Z1997 71) 101),(R u122 Z3201 122)⟩,⟨⟨(R Z621 u5 5),Z4134,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1335 u89 89) u94 94),Z2275,Z3604⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3937 u63 63),(R u1 Z45 1),(R u1 Z45 1)⟩,Z809,Z1588,(R (R Z2618 u52 52) u179 179)⟩,⟨⟨(R u7 Z315 7),Z4005,(R u7 Z315 7),(R u7 Z315 7)⟩,Z970,(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z488,Z4071,Z488,Z488⟩,(R u71 Z1163 71),(R u57 Z2067 57),Z3327⟩,⟨⟨(R Z674 u142 142),(R Z4154 u120 120),(R Z674 u142 142),(R Z674 u142 142)⟩,(R (R Z1393 u89 89) u123 123),Z2343,Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3954,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z865,(R u30 Z1620 30),(R Z2694 u120 120)⟩,⟨⟨(R u7 Z343 7),(R Z4022 u26 26),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1017,Z1870,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z525,Z4091,Z525,Z525⟩,Z1193,(R Z2165 u105 105),Z3417⟩,⟨(R u7 Z713 7),Z1440,Z2371,Z3814⟩⟩,⟨⟨⟨Z178,Z3971,Z178,Z178⟩,Z904,(R u101 (R u65 Z1698 65) 101),Z2760⟩,⟨⟨(R u1 Z392 1),Z4038,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1060,(R u101 Z1932 101),(R u57 Z3015 57)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4112,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,Z1220,Z2255,Z3495⟩,⟨Z764,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R Z2457 u44 44) u176 176),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3924,(R u65 Z26 65),(R u65 Z26 65)⟩,Z794,Z1559,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨Z290,Z3992,Z290,Z290⟩,Z947,Z1791,Z2810⟩,⟨⟨(R Z466 u26 26),Z4059,(R Z466 u26 26),(R Z466 u26 26)⟩,(R Z1128 u94 94),Z2023,(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨Z631,(R Z4139 u63 63),Z631,Z631⟩,(R (R Z1362 u28 28) u155 155),(R u101 Z2311 101),Z3611⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3941,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u1 Z819 1),Z1592,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u71 Z320 71),Z4009,(R u71 Z320 71),(R u71 Z320 71)⟩,Z982,Z1852,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z496,Z4076,Z496,Z496⟩,(R u71 Z1171 71),(R u57 Z2080 57),Z3353⟩,⟨⟨Z683,(R Z4158 u120 120),Z683,Z683⟩,Z1425,Z2347,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3959 u63 63),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z877,(R Z1653 u94 94),(R u37 Z2703 37)⟩,⟨⟨(R u71 Z362 71),(R Z4026 u26 26),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1021,(R u37 Z1885 37),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z538,(R Z4096 u120 120),Z538,Z538⟩,Z1198,(R (R Z2191 u44 44) u171 171),Z3427⟩,⟨(R u7 Z722 7),Z1445,Z2383,Z3823⟩⟩,⟨⟨⟨Z182,Z3975,Z182,Z182⟩,Z909,Z1726,Z2766⟩,⟨⟨(R u1 Z402 1),Z4042,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u30 Z1085 30),(R u101 Z1936 101),(R (R Z3103 u123 123) u128 128)⟩,⟨⟨Z588,Z4118,Z588,Z588⟩,(R Z1231 u120 120),Z2260,Z3505⟩,⟨Z770,(R u30 Z1508 30),(R (R Z2482 u111 111) u128 128),Z3905⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3928,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z798,(R Z1578 u63 63),Z2579⟩,⟨⟨(R Z296 u69 69),Z3997,(R Z296 u69 69),(R Z296 u69 69)⟩,Z954,Z1817,(R Z2831 u63 63)⟩,⟨⟨Z477,Z4063,Z477,Z477⟩,(R u7 Z1139 7),Z2031,Z3318⟩,⟨⟨Z641,Z4145,Z641,Z641⟩,(R (R Z1366 u28 28) u155 155),Z2332,Z3635⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3945,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u1 Z828 1),Z1598,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 Z330 71),Z4014,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R (R Z995 u28 28) u52 52) u148 148),Z1857,(R u57 Z2922 57)⟩,⟨⟨Z505,Z4082,Z505,Z505⟩,Z1177,Z2124,Z3384⟩,⟨⟨(R Z699 u94 94),(R Z4163 u120 120),(R Z699 u94 94),(R Z699 u94 94)⟩,Z1431,Z2358,Z3701⟩⟩,⟨⟨⟨Z156,Z3963,Z156,Z156⟩,(R Z889 u26 26),(R Z1657 u128 128),(R u37 Z2716 37)⟩,⟨⟨(R u71 Z366 71),(R (R Z4030 u26 26) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1034,(R u101 Z1898 101),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z546,Z4100,Z546,Z546⟩,Z1202,(R (R (R Z2219 u105 105) u111 111) u123 123),Z3446⟩,⟨(R u71 Z736 71),(R u30 Z1450 30),(R Z2407 u63 63),Z3866⟩⟩,⟨⟨⟨Z186,(R Z3979 u63 63),Z186,Z186⟩,Z919,Z1732,Z2770⟩,⟨⟨(R u65 Z424 65),Z4047,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1103,(R u101 Z1940 101),(R u57 Z3123 57)⟩,⟨⟨Z596,(R Z4125 u120 120),Z596,Z596⟩,(R u57 Z1250 57),Z2264,Z3525⟩,⟨Z775,(R u30 Z1515 30),(R Z2487 u128 128),Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3915,(R u1 Z15 1),(R u1 Z15 1)⟩,Z780,(R u30 (R Z1525 u26 26) 30),(R u57 Z2503 57)⟩,⟨⟨Z192,Z3984,Z192,Z192⟩,Z928,Z1759,Z2798⟩,⟨⟨Z447,Z4052,Z447,Z447⟩,Z1114,(R u37 (R u7 Z1973 7) 37),(R u30 Z3168 30)⟩,⟨⟨Z615,(R Z4131 u63 63),Z615,Z615⟩,(R u122 Z1329 122),Z2270,Z3601⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3934,(R u1 Z42 1),(R u1 Z42 1)⟩,Z803,Z1584,Z2613⟩,⟨⟨(R u7 Z306 7),Z4002,(R u7 Z306 7),(R u7 Z306 7)⟩,Z966,Z1831,(R (R Z2856 u117 117) u120 120)⟩,⟨⟨Z483,Z4068,Z483,Z483⟩,(R u7 Z1149 7),Z2052,Z3323⟩,⟨⟨(R u30 Z664 30),Z4150,(R u30 Z664 30),(R u30 Z664 30)⟩,(R (R Z1390 u89 89) u123 123),Z2340,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3950,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u65 Z849 65),(R u30 Z1608 30),Z2687⟩,⟨⟨(R u7 Z340 7),(R Z4019 u26 26),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1013,Z1867,(R u57 Z2927 57)⟩,⟨⟨Z519,Z4088,Z519,Z519⟩,Z1187,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3412⟩,⟨Z705,Z1437,Z2368,Z3754⟩⟩,⟨⟨⟨Z161,Z3968,Z161,Z161⟩,Z901,(R u37 (R u1 Z1677 1) 37),Z2755⟩,⟨⟨Z386,Z4035,Z386,Z386⟩,Z1050,(R u37 Z1910 37),(R u57 Z3003 57)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4108,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,Z1210,Z2251,Z3475⟩,⟨Z758,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2444,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3921,(R u65 Z22 65),(R u65 Z22 65)⟩,Z788,Z1555,Z2551⟩,⟨⟨Z287,Z3989,Z287,Z287⟩,Z943,Z1773,(R (R Z2802 u117 117) u120 120)⟩,⟨⟨Z458,Z4056,Z458,Z458⟩,(R Z1124 u94 94),(R u101 (R u71 Z2000 71) 101),(R (R (R Z3208 u94 94) u125 125) u128 128)⟩,⟨⟨Z626,(R Z4136 u120 120),Z626,Z626⟩,Z1341,Z2276,Z3606⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3938 u63 63),(R u65 Z62 65),(R u65 Z62 65)⟩,Z811,Z1589,(R (R Z2619 u52 52) u179 179)⟩,⟨⟨(R u7 Z316 7),Z4006,(R u7 Z316 7),(R u7 Z316 7)⟩,Z971,(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z490,Z4072,Z490,Z490⟩,(R u71 Z1165 71),(R u57 Z2070 57),Z3328⟩,⟨⟨Z679,Z4155,Z679,Z679⟩,Z1421,Z2344,Z3666⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3956 u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z868,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2695 u120 120)⟩,⟨⟨(R u7 Z344 7),(R Z4023 u26 26),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1018,(R u37 Z1875 37),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z526,Z4092,Z526,Z526⟩,Z1194,Z2170,Z3420⟩,⟨(R u7 Z714 7),Z1442,Z2373,Z3818⟩⟩,⟨⟨⟨Z179,Z3972,Z179,Z179⟩,Z905,Z1712,Z2762⟩,⟨⟨(R u1 Z395 1),Z4039,(R u1 Z395 1),(R u1 Z395 1)⟩,(R (R Z1072 u69 69) u117 117),(R u101 Z1933 101),Z3052⟩,⟨⟨Z576,(R Z4113 u63 63),Z576,Z576⟩,Z1222,Z2256,Z3496⟩,⟨Z765,(R u30 Z1502 30),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3925,(R u65 Z31 65),(R u65 Z31 65)⟩,Z795,Z1564,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨Z291,Z3993,Z291,Z291⟩,Z948,Z1799,Z2813⟩,⟨⟨Z467,Z4060,Z467,Z467⟩,Z1129,Z2025,(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨⟨Z632,Z4141,Z632,Z632⟩,(R (R Z1363 u28 28) u155 155),(R (R (R Z2325 u105 105) u111 111) u125 125),Z3613⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3942 u26 26),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u1 Z821 1),Z1594,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u71 Z321 71),Z4010,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R (R Z992 u28 28) u52 52) u148 148),Z1853,(R u57 Z2919 57)⟩,⟨⟨Z497,Z4077,Z497,Z497⟩,(R u71 Z1172 71),Z2086,Z3357⟩,⟨⟨Z685,Z4160,Z685,Z685⟩,Z1426,Z2348,Z3690⟩⟩,⟨⟨⟨Z141,Z3960,Z141,Z141⟩,Z880,(R (R Z1654 u94 94) u128 128),(R u37 Z2706 37)⟩,⟨⟨(R u71 Z363 71),(R Z4027 u26 26),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1022,(R u37 (R Z1888 u5 5) 37),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z540,Z4097,Z540,Z540⟩,Z1199,(R (R Z2193 u44 44) u171 171),Z3430⟩,⟨(R u7 Z723 7),Z1447,Z2386,Z3824⟩⟩,⟨⟨⟨Z183,(R Z3976 u120 120),Z183,Z183⟩,Z913,Z1727,Z2767⟩,⟨⟨(R Z410 u137 137),Z4043,(R Z410 u137 137),(R Z410 u137 137)⟩,(R u30 Z1087 30),(R u101 Z1937 101),(R u57 Z3110 57)⟩,⟨⟨Z593,Z4120,Z593,Z593⟩,(R Z1233 u120 120),Z2261,Z3506⟩,⟨Z771,(R u30 Z1509 30),(R (R Z2484 u111 111) u128 128),Z3906⟩⟩⟩,⟨⟨⟨⟨Z35,Z3930,Z35,Z35⟩,Z799,Z1580,(R u122 Z2584 122)⟩,⟨⟨(R Z298 u69 69),(R Z3998 u63 63),(R Z298 u69 69),(R Z298 u69 69)⟩,Z956,Z1818,(R Z2832 u63 63)⟩,⟨⟨Z478,(R Z4064 u63 63),Z478,Z478⟩,(R u7 Z1143 7),Z2033,Z3319⟩,⟨⟨Z644,(R Z4146 u63 63),Z644,Z644⟩,(R Z1367 u155 155),Z2333,Z3641⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3946,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u1 Z830 1),Z1600,Z2676⟩,⟨⟨(R u71 Z331 71),Z4015,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R (R Z996 u28 28) u52 52) u148 148),Z1861,(R u57 Z2923 57)⟩,⟨⟨Z509,Z4083,Z509,Z509⟩,Z1182,Z2126,Z3385⟩,⟨⟨(R Z701 u94 94),(R (R Z4164 u63 63) u120 120),(R Z701 u94 94),(R Z701 u94 94)⟩,Z1432,Z2359,Z3746⟩⟩,⟨⟨⟨Z157,Z3964,Z157,Z157⟩,Z891,(R (R Z1658 u94 94) u128 128),(R u37 Z2719 37)⟩,⟨⟨(R u71 Z367 71),(R Z4031 u26 26),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1041,(R (R u101 (R Z1904 u69 69) 101) u117 117),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z547,(R Z4101 u63 63),Z547,Z547⟩,Z1203,(R (R Z2220 u105 105) u123 123),Z3449⟩,⟨(R u71 Z739 71),(R u30 Z1451 30),(R Z2408 u63 63),Z3868⟩⟩,⟨⟨⟨Z187,Z3980,Z187,Z187⟩,Z921,Z1734,Z2771⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4048,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1105,Z1957,(R u57 Z3124 57)⟩,⟨⟨Z597,Z4127,Z597,Z597⟩,(R u57 Z1251 57),Z2266,Z3545⟩,⟨Z776,(R u30 Z1516 30),(R u57 Z2490 57),Z3910⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
