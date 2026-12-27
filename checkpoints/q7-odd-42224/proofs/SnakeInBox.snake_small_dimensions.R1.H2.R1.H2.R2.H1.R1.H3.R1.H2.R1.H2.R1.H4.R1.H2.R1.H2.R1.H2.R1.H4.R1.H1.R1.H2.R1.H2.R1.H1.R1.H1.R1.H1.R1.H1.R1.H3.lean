import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1570484 : Store4 := (node (node (node (node (node (node (lf 141839281831940) (lf 1148555359906676926) (lf 141839281831940) (lf 141839281831940)) (lf 95119098552453) (lf 140200686117023) (lf 1585320401323032608)) (node (node (lf 3288473609) (lf 3457321) (lf 3288473609) (lf 3288473609)) (lf 102816082665643) (lf 21878325319) (lf 132506789388489)) (node (node (lf 31338296188949) (lf 3277151) (lf 31338296188949) (lf 31338296188949)) (lf 132503030849709) (lf 1008921229187940496) (lf 69826438324271)) (node (node (lf 12819112095) (lf 94568469331996) (lf 12819112095) (lf 12819112095)) (lf 105016045559987) (lf 14967087323) (lf 7852564565))) (node (node (node (lf 11074084997) (lf 3178761) (lf 11074084997) (lf 11074084997)) (lf 10847144907794660253730) (lf 35738222010401) (lf 6913024035)) (node (node (lf 1812111379) (lf 3522871) (lf 1812111379) (lf 1812111379)) (lf 130304007577771) (lf 7969930299079227113608) (lf 15906726115)) (node (node (lf 7969822186296669536392) (lf 3408231) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 8855301943827497320592) (lf 51132995510293) (lf 1144046262788341934)) (node (node (lf 53328528777241) (lf 116559775957036) (lf 53328528777241) (lf 53328528777241)) (lf 68723570860077) (lf 68725987057741) (lf 8523833451))) (node (node (node (lf 84122371432581) (lf 3227925) (lf 84122371432581) (lf 84122371432581)) (lf 31338833174565) (lf 869299194305118384) (lf 107598678076771388835266596)) (node (node (lf 46731190542357) (lf 3547567) (lf 46731190542357) (lf 46731190542357)) (lf 3288719399) (lf 7315496973) (lf 68727060930605)) (node (node (lf 981886983952621714) (lf 3457393) (lf 981886983952621714) (lf 981886983952621714)) (lf 93696104730989123407855654) (lf 14967054535) (lf 132507057856721)) (node (node (lf 106113677893777) (lf 109963377180726) (lf 106113677893777) (lf 106113677893777)) (lf 139101174472861) (lf 139103322218653) (lf 68727732019261))) (node (node (node (lf 86321394720901) (lf 3391773) (lf 86321394720901) (lf 86321394720901)) (lf 128105521160329) (lf 125907840344261) (lf 128108608643271)) (node (node (lf 1237015) (lf 3293515) (lf 1237015) (lf 1237015)) (lf 1450033) (lf 53331750363153) (lf 139104396091597)) (node (node (lf 8117414157133615939732) (lf 3506557) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35737953558553) (lf 1843417) (lf 1007715)) (node (node (lf 11476983971) (lf 131954818023496) (lf 11476983971) (lf 11476983971)) (lf 34638576148527) (lf 140202833862875) (lf 69827243663455)))) (node (node (node (node (lf 10872832132) (lf 3227907) (lf 10872832132) (lf 10872832132)) (lf 774711505958748292) (lf 140200551866543) (lf 123709622460577)) (node (node (lf 5436219409) (lf 3260715) (lf 5436219409) (lf 5436219409)) (lf 129205167022243) (lf 40136939708425) (lf 128108474212521)) (node (node (lf 10330320810210796666888) (lf 3440993) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 106114751766697) (lf 6107603027) (lf 132507192090855)) (node (node (lf 14966579355) (lf 94569274638376) (lf 14966579355) (lf 14966579355)) (lf 138001528610971) (lf 16846151899) (lf 15638143161))) (node (node (node (lf 11074183301) (lf 3195149) (lf 11074183301) (lf 11074183301)) (lf 100617059377319) (lf 11806208975238779568176) (lf 15772475619)) (node (node (lf 82814444134824463330082835) (lf 3195197) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 130303739125901) (lf 181426532859980) (lf 15772442795)) (node (node (lf 32437539397651) (lf 3539303) (lf 32437539397651) (lf 32437539397651)) (lf 3691405347) (lf 12544308438262509879316) (lf 62129856946225)) (node (node (lf 53328528744465) (lf 1490998) (lf 53328528744465) (lf 53328528744465)) (lf 68723839311901) (lf 68725718556701) (lf 8255135803))) (node (node (node (lf 110511187370117) (lf 3277079) (lf 110511187370117) (lf 110511187370117)) (lf 89462576903014139050622984) (lf 869298094524989600) (lf 1062977070778040516)) (node (node (lf 10182981046450943836164) (lf 3227975) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 7449468967) (lf 14832738501) (lf 68726792233005)) (node (node (lf 51131384602653) (lf 3359091) (lf 51131384602653) (lf 51131384602653)) (lf 105015777091763) (lf 14967005335) (lf 1085498367919390896)) (node (node (lf 123708011454609) (lf 126456051843126) (lf 123708011454609) (lf 123708011454609)) (lf 1135012671898730652) (lf 139103053652125) (lf 14020088513050675216444))) (node (node (node (lf 95118293049477) (lf 3359011) (lf 95118293049477) (lf 95118293049477)) (lf 8560118005452542083208) (lf 125907571875973) (lf 1071984270166999206)) (node (node (lf 1252017190694215698) (lf 3342673) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 62126769446959) (lf 12396716465226405969936) (lf 139104127590573)) (node (node (lf 1302559) (lf 3408255) (lf 1302559) (lf 1302559)) (lf 12416639145) (lf 15101272277) (lf 811059)) (node (node (lf 24741763391523) (lf 126458870415456) (lf 24741763391523) (lf 24741763391523)) (lf 69823216705567) (lf 17114587355) (lf 14093884496544902529118)))) (node (node (node (node (lf 2483101701) (lf 3293443) (lf 2483101701) (lf 2483101701)) (lf 30239321546787) (lf 7084410014100092207262) (lf 1013431976714698912)) (node (node (lf 11879456905) (lf 3522861) (lf 11879456905) (lf 11879456905)) (lf 26941055131685) (lf 12101424440460528091144) (lf 8855486620552901755048)) (node (node (lf 10330428900450345582600) (lf 3539297) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 132504104607917) (lf 14698586323) (lf 140203907735727)) (node (node (lf 1318945) (lf 123156577386536) (lf 1318945) (lf 1318945)) (lf 9224227824150619963546) (lf 53332555817045) (lf 15571026104))) (node (node (node (lf 1122313) (lf 3260687) (lf 1122313) (lf 1122313)) (lf 127005875298467) (lf 11806208974138999439392) (lf 1876069)) (node (node (lf 12013723795) (lf 3277119) (lf 12013723795) (lf 12013723795)) (lf 130303739076749) (lf 15705260236) (lf 68727060930667)) (node (node (lf 10404224882845128286226) (lf 3309933) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12550856883) (lf 121510599237829) (lf 13577312605488510795824)) (node (node (lf 88521357631641) (lf 1736788) (lf 88521357631641) (lf 88521357631641)) (lf 106115557187757) (lf 139103053766869) (lf 16980598971))) (node (node (node (lf 756688309946753156) (lf 3424537) (lf 756688309946753156) (lf 756688309946753156)) (lf 10920724719606218129416) (lf 55531042054213) (lf 1062977070777794724)) (node (node (lf 86321931657349) (lf 3424585) (lf 86321931657349) (lf 86321931657349)) (lf 16040468655) (lf 14832738445) (lf 139104396091627)) (node (node (lf 85837127663781805736230924) (lf 3449251) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 101717107859607) (lf 122060287918230) (lf 1007733)) (node (node (lf 1335331) (lf 138550948364346) (lf 1335331) (lf 1335331)) (lf 35738356244527) (lf 9298154428528259072156) (lf 139105067180221))) (node (node (node (lf 148437157003280) (lf 3211559) (lf 148437157003280) (lf 148437157003280)) (lf 32438747504683) (lf 125908377182341) (lf 132506789404901)) (node (node (lf 12282175639) (lf 3424597) (lf 12282175639) (lf 12282175639)) (lf 62126769446957) (lf 132506252353741) (lf 8855504637150434525356)) (node (node (lf 2080595991) (lf 3539327) (lf 2080595991) (lf 2080595991)) (lf 12416524441) (lf 15101272217) (lf 2056403)) (node (node (lf 55528357437477) (lf 139653278580836) (lf 55528357437477) (lf 55528357437477)) (lf 106115691405495) (lf 53332690051153) (lf 14093884494345342271550)))) (node (node (node (node (lf 4630683653) (lf 3482023) (lf 4630683653) (lf 4630683653)) (lf 56628540153895) (lf 35738356260913) (lf 6913040483)) (node (node (lf 14027202705) (lf 3408183) (lf 14027202705) (lf 14027202705)) (lf 59927477723173) (lf 1477224663142137864) (lf 7449960547)) (node (node (lf 101715094446217) (lf 3457381) (lf 101715094446217) (lf 101715094446217)) (lf 132503030800529) (lf 14698569875) (lf 140203773452463)) (node (node (lf 53328528793625) (lf 138549740404776) (lf 53328528793625) (lf 53328528793625)) (lf 35738222026797) (lf 68725718605853) (lf 8523849851))) (node (node (node (lf 40133852274697) (lf 3490065) (lf 40133852274697) (lf 40133852274697)) (lf 1035927981531660455) (lf 106115557171377) (lf 13134604257418382426180)) (node (node (lf 15944596496403) (lf 3440961) (lf 15944596496403) (lf 15944596496403)) (lf 8707709976289488486540) (lf 7315529805) (lf 68727060930661)) (node (node (lf 102814874558611) (lf 3342703) (lf 102814874558611) (lf 102814874558611)) (lf 12550824083) (lf 990910679573102740) (lf 132507192107241)) (node (node (lf 123708011454623) (lf 1966192) (lf 123708011454623) (lf 123708011454623)) (lf 139100906021037) (lf 139103322218709) (lf 16846250171))) (node (node (node (lf 1155085) (lf 3195163) (lf 1155085) (lf 1155085)) (lf 128104984289445) (lf 55531042021381) (lf 13208400242012121219142)) (node (node (lf 702645114753925252) (lf 3162443) (lf 702645114753925252) (lf 702645114753925252)) (lf 12819226791) (lf 62127843418185) (lf 139104127639725)) (node (node (lf 121506572230805) (lf 3391869) (lf 121506572230805) (lf 121506572230805)) (lf 855785096552431766) (lf 15101272277) (lf 1007735)) (node (node (lf 87650737709102135901454371) (lf 125357211287616) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 35738356211743) (lf 69825498701855) (lf 139104999932092))) (node (node (node (lf 11678236816) (lf 3326247) (lf 11678236816) (lf 11678236816)) (lf 10994520702001000833058) (lf 1026937276696404100) (lf 16175145191)) (node (node (lf 1253401) (lf 3359067) (lf 1253401) (lf 1253401)) (lf 62126769446929) (lf 123709085524113) (lf 69826572574823)) (node (node (lf 6375596055) (lf 116558433779736) (lf 6375596055) (lf 6375596055)) (lf 94905178124558541550665770) (lf 6376087579) (lf 1728691)) (node (lf 10773348923201055662084) (lf 106115691372719) (lf 12986944728738600452128) (lf 140204511707358))))) (node (node (node (node (node (lf 1204357) (lf 3162371) (lf 1204357) (lf 1204357)) (lf 125905692598437) (lf 105015911309487) (lf 123710025212121)) (node (node (lf 5435957257) (lf 3506473) (lf 5435957257) (lf 5435957257)) (lf 102815948431523) (lf 15503794375) (lf 132506789388457)) (node (node (lf 31337759285257) (lf 3318163) (lf 31337759285257) (lf 31337759285257)) (lf 106114751783081) (lf 1080978823225868432) (lf 69826438291503)) (node (node (lf 14966595743) (lf 1277980) (lf 14966595743) (lf 14966595743)) (lf 105015911276715) (lf 14832853203) (lf 8523800679))) (node (node (node (lf 13221568645) (lf 3227913) (lf 13221568645) (lf 13221568645)) (lf 10847144912193109418018) (lf 35738221944865) (lf 15504023779)) (node (node (lf 1812127763) (lf 3359035) (lf 1812127763) (lf 1812127763)) (lf 103915460059301) (lf 8560262138234951729288) (lf 15906726059)) (node (node (lf 7969822190145161560200) (lf 3424615) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 8855301943827497287824) (lf 64327672045589) (lf 1144045712696983726)) (node (node (lf 35736342732817) (lf 123156845821996) (lf 35736342732817) (lf 35736342732817)) (lf 68723570860061) (lf 68725987057693) (lf 8523833435))) (node (node (node (lf 92918464454789) (lf 3277077) (lf 92918464454789) (lf 92918464454789)) (lf 22542605918217) (lf 869299194305118368) (lf 13134604257418382180388)) (node (node (lf 46730922074117) (lf 3178821) (lf 46730922074117) (lf 46730922074117)) (lf 4228259887) (lf 14027432133) (lf 68726792429645)) (node (node (lf 1286173) (lf 3482023) (lf 1286173) (lf 1286173)) (lf 93696104730989123407855638) (lf 14967054487) (lf 1085498367919587536)) (node (node (lf 123705863938193) (lf 116560447045686) (lf 123705863938193) (lf 123705863938193)) (lf 139100905906333) (lf 139103053717709) (lf 68726792364093))) (node (node (node (lf 95117487743109) (lf 3522845) (lf 95117487743109) (lf 95117487743109)) (lf 6789194545579406164104) (lf 112713432342661) (lf 131407277777095)) (node (node (lf 17044108140563) (lf 3342667) (lf 17044108140563) (lf 17044108140563)) (lf 26941189365801) (lf 62127843385361) (lf 139104396091565)) (node (node (lf 8117414157133615939724) (lf 3539325) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 31339772715033) (lf 1777865) (lf 1007699)) (node (node (lf 15235113123) (lf 123159530176596) (lf 15235113123) (lf 15235113123)) (lf 34638576148511) (lf 17114603743) (lf 69826975227967)))) (node (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (lf 1026913085091496068) (lf 140200551866527) (lf 1013431976714764496)) (node (node (lf 82209907429036952849055752) (lf 3309867) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1053937981860438178) (lf 44535120453641) (lf 16175145161)) (node (node (lf 10330428900450345598996) (lf 3473761) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 97318390276241) (lf 5704933395) (lf 140203907735787)) (node (node (lf 12819095703) (lf 1376296) (lf 12819095703) (lf 12819095703)) (lf 7010609527555859234970) (lf 14967070875) (lf 1900760))) (node (node (node (lf 13221666949) (lf 3162383) (lf 13221666949) (lf 13221666949)) (lf 127005338443943) (lf 11806208975238779568160) (lf 15504007331)) (node (node (lf 10134659219) (lf 3244349) (lf 10134659219) (lf 10134659219)) (lf 103915728511141) (lf 1794253) (lf 9224444023324234498218)) (node (node (lf 50029725442067) (lf 3359083) (lf 50029725442067) (lf 50029725442067)) (lf 3691405331) (lf 12544308434414017740820) (lf 62129856716849)) (node (node (lf 53330676293657) (lf 1523770) (lf 53330676293657) (lf 53330676293657)) (lf 68723570745373) (lf 123709890978005) (lf 17114833147))) (node (node (node (lf 110512261111941) (lf 3326231) (lf 110512261111941) (lf 110512261111941)) (lf 10920724719606218145828) (lf 1613893) (lf 1062977070778040484)) (node (node (lf 86321931657363) (lf 3342663) (lf 86321931657363) (lf 86321931657363)) (lf 7449600047) (lf 15906480325) (lf 110016382146554406048989228)) (node (node (lf 51131384569877) (lf 3391859) (lf 51131384569877) (lf 51131384569877)) (lf 101717107957911) (lf 14161600663) (lf 1085498367650955440)) (node (node (lf 7084274890716363292816) (lf 131953610063926) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1135012671898615964) (lf 9298167940976811344076) (lf 14020088513050138345532))) (node (node (node (lf 112711552966797) (lf 3195173) (lf 112711552966797) (lf 112711552966797)) (lf 8560118009301034123400) (lf 125908377247941) (lf 1044962122311188646)) (node (node (lf 1252030385236402194) (lf 3227987) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 35737416605737) (lf 12396716473473078755344) (lf 130307497500845)) (node (node (lf 2214846487) (lf 3441023) (lf 2214846487) (lf 2214846487)) (lf 12416639129) (lf 14564368585) (lf 679987)) (node (node (lf 55528088969251) (lf 131956428636256) (lf 55528088969251) (lf 55528088969251)) (lf 69823216672815) (lf 17114587295) (lf 14093884496544902529086)))) (node (node (node (node (lf 4630585349) (lf 3326211) (lf 4630585349) (lf 4630585349)) (lf 56627600613411) (lf 9371810785588483047582) (lf 1013431976446263456)) (node (node (lf 14026940553) (lf 3178801) (lf 14026940553) (lf 14026940553)) (lf 33538393350181) (lf 12101424440460528091144) (lf 1925227)) (node (node (lf 101715094462613) (lf 3375461) (lf 101715094462613) (lf 101715094462613)) (lf 132503030833297) (lf 14295916691) (lf 140203773485287)) (node (node (lf 18144022470681) (lf 125355600674856) (lf 18144022470681) (lf 18144022470681)) (lf 9224218816401005428890) (lf 68725987057755) (lf 15571026104))) (node (node (node (lf 22541666164741) (lf 3293455) (lf 22541666164741) (lf 22541666164741)) (lf 127005875364007) (lf 106115691421881) (lf 59930162520101)) (node (node (lf 14161240211) (lf 3350935) (lf 14161240211) (lf 14161240211)) (lf 6936768500368374268044) (lf 1679437) (lf 68726792478821)) (node (node (lf 10404368998033204142098) (lf 3211631) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12282388643) (lf 990910679573217476) (lf 13577312605488510795824)) (node (node (lf 106113677910173) (lf 1835104) (lf 106113677910173) (lf 106113677910173)) (lf 106115557187741) (lf 121510733455517) (lf 17114816747))) (node (node (node (lf 900803498022609028) (lf 3473689) (lf 900803498022609028) (lf 900803498022609028)) (lf 101716705222823) (lf 46734143692805) (lf 1892455)) (node (node (lf 117108525703317) (lf 3457353) (lf 117108525703317) (lf 117108525703317)) (lf 11745452199) (lf 8707854109071898083468) (lf 132507057873069)) (node (node (lf 88521223397525) (lf 3187075) (lf 88521223397525) (lf 88521223397525)) (lf 855785096552530086) (lf 118761350283414) (lf 958563)) (node (node (lf 2617548835) (lf 109964048269376) (lf 2617548835) (lf 2617548835)) (lf 35738356244511) (lf 9298167940976408625308) (lf 139104127525053))) (node (node (node (lf 1302673) (lf 3227943) (lf 1302673) (lf 1302673)) (lf 32438613270563) (lf 1026937276964864197) (lf 15638257893)) (node (node (lf 12282159251) (lf 3473749) (lf 12282159251) (lf 12282159251)) (lf 35737416572945) (lf 123709085556881) (lf 1957999)) (node (node (lf 4228112411) (lf 92369177608216) (lf 4228112411) (lf 4228112411)) (lf 864792845495894168) (lf 14564270233) (lf 2056371)) (node (node (lf 55528088969221) (lf 131956831289446) (lf 55528088969221) (lf 55528088969221)) (lf 106115691405487) (lf 53332690051105) (lf 115457101795695841518534718)))) (node (node (node (node (lf 4630814725) (lf 3514795) (lf 4630814725) (lf 4630814725)) (lf 56628540137507) (lf 35738356260897) (lf 7181475939)) (node (node (lf 7674638256168252833928) (lf 3424567) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 90673421238059478307651620) (lf 128106595147973) (lf 7449960491)) (node (node (lf 101715631349897) (lf 3506533) (lf 101715631349897) (lf 101715631349897)) (lf 132504104607889) (lf 1744981) (lf 1144046262788374758)) (node (node (lf 53330676293663) (lf 1409068) (lf 53330676293663) (lf 53330676293663)) (lf 35738222026781) (lf 53332555767885) (lf 8389615723))) (node (node (node (lf 40134926016521) (lf 3358995) (lf 40134926016521) (lf 40134926016521)) (lf 1035927981531652258) (lf 106115557171361) (lf 13134604257418382426148)) (node (node (lf 46730922074131) (lf 3473729) (lf 46730922074131) (lf 46730922074131)) (lf 8707709974640019669132) (lf 7315497029) (lf 62129722662989)) (node (node (lf 120409073885339) (lf 3375473) (lf 120409073885339) (lf 120409073885339)) (lf 1499191) (lf 14967054547) (lf 132507192107217)) (node (node (lf 88521223381137) (lf 2064508) (lf 88521223381137) (lf 88521223381137)) (lf 139100906021021) (lf 123709890928797) (lf 16846119099))) (node (node (node (lf 24740957921293) (lf 3244315) (lf 24740957921293) (lf 24740957921293)) (lf 128105521160357) (lf 11953868503918762827780) (lf 13208400242012121219110)) (node (node (lf 954848893111279762) (lf 3195211) (lf 954848893111279762) (lf 954848893111279762)) (lf 16040452263) (lf 62128917192781) (lf 139104396091621)) (node (node (lf 121506572230797) (lf 3416479) (lf 121506572230797) (lf 121506572230797)) (lf 855784546461073558) (lf 14564368585) (lf 974947)) (node (node (lf 11208532131) (lf 126456722931776) (lf 11208532131) (lf 11208532131)) (lf 69823350956087) (lf 1576312652513886238) (lf 1139548160517701820))) (node (node (node (lf 1187857) (lf 3375401) (lf 1187857) (lf 1187857)) (lf 10994736874783114616866) (lf 1026937276964839556) (lf 15638257865)) (node (node (lf 18143619768341) (lf 3391835) (lf 18143619768341) (lf 18143619768341)) (lf 91882494582086001678942224) (lf 132505178546321) (lf 62129856897071)) (node (node (lf 6375858207) (lf 125354526933016) (lf 6375858207) (lf 6375858207)) (lf 94905178124558541550665754) (lf 6107586587) (lf 137454121795762)) (node (lf 95119098552483) (lf 106115691372703) (lf 1585320401457348640) (lf 140204511707326))))) (node (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (lf 125905424130181) (lf 105015911309471) (lf 123710025212113)) (node (node (lf 3288604689) (lf 3522857) (lf 3288604689) (lf 3288604689)) (lf 129205167038635) (lf 15436677319) (lf 15638241481)) (node (node (lf 31338296188937) (lf 3375457) (lf 31338296188937) (lf 31338296188937)) (lf 132503030849705) (lf 1080987069898653840) (lf 13503521126143666995246)) (node (node (lf 10671579287) (lf 116558702215196) (lf 10671579287) (lf 10671579287)) (lf 105015911276699) (lf 16846135515) (lf 8523800631))) (node (node (node (lf 11074117765) (lf 3326217) (lf 11074117765) (lf 11074117765)) (lf 100616656707747) (lf 35737953509409) (lf 15772459235)) (node (node (lf 3422740499) (lf 3391803) (lf 3422740499) (lf 3422740499)) (lf 95119232770189) (lf 8560262142083443769480) (lf 16040943843)) (node (node (lf 1269787) (lf 3457383) (lf 1269787) (lf 1269787)) (lf 1466419) (lf 12544308438262509879364) (lf 1974385)) (node (node (lf 53330676293661) (lf 126455380754476) (lf 53330676293661) (lf 53330676293661)) (lf 35738221912093) (lf 68725718556749) (lf 8523833403))) (node (node (node (lf 110510650499205) (lf 3211543) (lf 110510650499205) (lf 110510650499205)) (lf 26940786663433) (lf 869299194305052832) (lf 130307497681093)) (node (node (lf 46731190509573) (lf 3227973) (lf 46731190509573) (lf 46731190509573)) (lf 7449485359) (lf 14832771277) (lf 68726792429613)) (node (node (lf 51129237069845) (lf 3506545) (lf 51129237069845) (lf 51129237069845)) (lf 93696104703966975552176150) (lf 14564253847) (lf 1085498367919587504)) (node (node (lf 123708011454621) (lf 123157516910646) (lf 123708011454621) (lf 123708011454621)) (lf 864795044787617948) (lf 121510330736797) (lf 14020088513050675347548))) (node (node (node (lf 95118293082253) (lf 3440927) (lf 95118293082253) (lf 95118293082253)) (lf 8560118009301034123428) (lf 125908377215173) (lf 128108608413863)) (node (node (lf 30238247673875) (lf 3178833) (lf 30238247673875) (lf 30238247673875)) (lf 35737416622121) (lf 62128917192721) (lf 132507057627309)) (node (node (lf 8117414155484147122316) (lf 3359103) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 35737953443865) (lf 1777817) (lf 1007667)) (node (node (lf 8338730055520019054755) (lf 125358553464916) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 69823216705591) (lf 15101321375) (lf 69826975096895)))) (node (node (node (node (lf 872488965) (lf 3260675) (lf 872488965) (lf 872488965)) (lf 1026915284114751620) (lf 140200551833775) (lf 8302034753247350751392)) (node (node (lf 10805715085) (lf 3326251) (lf 10805715085) (lf 10805715085)) (lf 1053944579064422562) (lf 44535120437257) (lf 16175145129)) (node (node (lf 10330428896601853558792) (lf 3490145) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 132503030833321) (lf 1522266157712302098) (lf 140203907735783)) (node (node (lf 14966579351) (lf 100066832859176) (lf 14966579351) (lf 14966579351)) (lf 9224227824150620029098) (lf 9224371956933029675162) (lf 1900728))) (node (node (node (lf 13221798021) (lf 3211535) (lf 13221798021) (lf 13221798021)) (lf 127005875314855) (lf 11806208975238779502624) (lf 15772442787)) (node (node (lf 10403094675) (lf 3277117) (lf 10403094675) (lf 10403094675)) (lf 130304007577765) (lf 1925325) (lf 1941613)) (node (node (lf 50031738724379) (lf 3391851) (lf 50031738724379) (lf 50031738724379)) (lf 3959840803) (lf 102762974726246480931749908) (lf 1657386792662171728)) (node (node (lf 53330676293649) (lf 1572928) (lf 53330676293649) (lf 53330676293649)) (lf 11658630518499585654812) (lf 139103322218715) (lf 16980599019))) (node (node (node (lf 110511187435657) (lf 3375385) (lf 110511187435657) (lf 110511187435657)) (lf 10920724715757726105608) (lf 46734412161093) (lf 1044961022799544484)) (node (node (lf 117108257235091) (lf 3375433) (lf 117108257235091) (lf 117108257235091)) (lf 11879702695) (lf 13758931085) (lf 110016824881924623630434348)) (node (node (lf 85837127537679366701088780) (lf 3539315) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 105015777091751) (lf 14966907031) (lf 1085497268139327664)) (node (node (lf 8264866511433774596240) (lf 139650191573046) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1564735) (lf 8265136760400524181660) (lf 114852565098911132447113276))) (node (node (node (lf 918828891648401540) (lf 3227941) (lf 918828891648401540) (lf 918828891648401540)) (lf 8560118009301034107016) (lf 117111747289221) (lf 1071984270166769830)) (node (node (lf 10268893331) (lf 3375445) (lf 10268893331) (lf 10268893331)) (lf 26941055115281) (lf 123709085556937) (lf 139104127393965)) (node (node (lf 4228128799) (lf 3473791) (lf 4228128799) (lf 4228128799)) (lf 12953526441) (lf 14564368537) (lf 111830139851395718072385586)) (node (node (lf 55528357404707) (lf 126459138850916) (lf 55528357404707) (lf 55528357404707)) (lf 69823216672799) (lf 1144037465621479582) (lf 14093884496544902398014)))) (node (node (node (node (lf 4630618117) (lf 3350935) (lf 4630618117) (lf 4630618117)) (lf 30239724216359) (lf 1581121) (lf 1013430876934635680)) (node (node (lf 11879587985) (lf 3309873) (lf 11879587985) (lf 11879587985)) (lf 59927477755949) (lf 1477220814650114056) (lf 7449976939)) (node (node (lf 101715631349911) (lf 3391845) (lf 101715631349911) (lf 101715631349911)) (lf 106114751733905) (lf 1794259) (lf 131407411994799)) (node (node (lf 35736342749213) (lf 126455112319016) (lf 35736342749213) (lf 35736342749213)) (lf 9224227823600260169882) (lf 68725718605909) (lf 15571026104))) (node (node (node (lf 40133852209157) (lf 3326223) (lf 40133852209157) (lf 40133852209157)) (lf 819750800968704162) (lf 106115691389105) (lf 64328745918501)) (node (node (lf 7748434236364146507923) (lf 3375425) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8707709976289488486564) (lf 5436448837) (lf 59930565189677)) (node (node (lf 10404369013426366930962) (lf 3285391) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 12282388627) (lf 990910679573217428) (lf 1657386792661942320)) (node (node (lf 123705863954589) (lf 1867876) (lf 123705863954589) (lf 123705863954589)) (lf 139101174472891) (lf 139103053766813) (lf 17114816731))) (node (node (node (lf 900812294115631236) (lf 3490073) (lf 900812294115631236) (lf 900812294115631236)) (lf 128105521160359) (lf 55530236715013) (lf 65428391780423)) (node (node (lf 117108257235077) (lf 3490121) (lf 117108257235077) (lf 117108257235077)) (lf 12819226795) (lf 1712209) (lf 139104127639781)) (node (node (lf 121506840682651) (lf 3219847) (lf 121506840682651) (lf 121506840682651)) (lf 855785096552530070) (lf 122060287819926) (lf 958547)) (node (node (lf 2885984291) (lf 116561118134336) (lf 2885984291) (lf 2885984291)) (lf 69823350956091) (lf 1826911) (lf 139105000063196))) (node (node (node (lf 1433745) (lf 3260711) (lf 1433745) (lf 1433745)) (lf 58826892337187) (lf 954875284611965060) (lf 128108608659657)) (node (node (lf 12282224791) (lf 3490133) (lf 12282224791) (lf 12282224791)) (lf 62126769446953) (lf 132505178579089) (lf 69826572574827)) (node (node (lf 6375596059) (lf 94568200896536) (lf 6375596059) (lf 6375596059)) (lf 1531963) (lf 1794139) (lf 1859795)) (node (node (lf 10773096719422698307588) (lf 139653412798566) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 106115691405471) (lf 53332689952801) (lf 140204578824415)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3522821) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 56628540203047) (lf 35738356228145) (lf 6778806307)) (node (node (lf 1204243) (lf 3473719) (lf 1204243) (lf 1204243)) (lf 90673421238059478307602444) (lf 128107132035271) (lf 109412288176133265261609002)) (node (node (lf 7969714099905612644488) (lf 3539301) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 7084346957107568115856) (lf 51132995624981) (lf 1080995317913796782)) (node (node (lf 18143888220177) (lf 102266124582956) (lf 18143888220177) (lf 18143888220177)) (lf 68723839311931) (lf 68725987057749) (lf 8389615707))) (node (node (node (lf 40134926082057) (lf 3522835) (lf 40134926082057) (lf 40134926082057)) (lf 1384489) (lf 106115288670369) (lf 13134568224772871192612)) (node (node (lf 46731190509587) (lf 3506497) (lf 46731190509587) (lf 46731190509587)) (lf 8707709976289488437388) (lf 5167947789) (lf 62129722662957)) (node (node (lf 120409073868947) (lf 3408241) (lf 120409073868947) (lf 120409073868947)) (lf 34638307581975) (lf 14564352199) (lf 132507192074449)) (node (node (lf 106113677893785) (lf 2080894) (lf 106113677893785) (lf 106113677893785)) (lf 106115557073053) (lf 139103322218701) (lf 9372081034554964132026))) (node (node (node (lf 24740957888517) (lf 3277083) (lf 24740957888517) (lf 24740957888517)) (lf 128104447385737) (lf 11953940561512800755716) (lf 13208400238163494748198)) (node (node (lf 954846693886673028) (lf 3244363) (lf 954846693886673028) (lf 954846693886673028)) (lf 16040583343) (lf 53331750395921) (lf 132507057823949)) (node (node (lf 103914654638229) (lf 3441021) (lf 103914654638229) (lf 103914654638229)) (lf 1515577) (lf 1777877) (lf 974931)) (node (node (lf 11476967587) (lf 131954281152576) (lf 11476967587) (lf 11476967587)) (lf 69823350956079) (lf 1576329145188302878) (lf 139104060407996))) (node (node (node (lf 3288473613) (lf 3408169) (lf 3288473613) (lf 3288473613)) (lf 10994736881380318601250) (lf 1630279) (lf 15638257833)) (node (node (lf 13745439023113) (lf 3211615) (lf 13745439023113) (lf 13745439023113)) (lf 97318524526761) (lf 132506252353681) (lf 69826572574767)) (node (node (lf 86441664369572614550798358) (lf 139648178307096) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 94905178124558541550600218) (lf 8255135771) (lf 8389566565)) (node (lf 125905424130211) (lf 140200686117047) (lf 12986944728738600452128) (lf 140204511576254))))) (node (node (node (node (node (lf 1335443) (lf 3195139) (lf 1335443) (lf 1335443)) (lf 125905692565637) (lf 140200551866551) (lf 123709890961569)) (node (node (lf 5436088337) (lf 3195179) (lf 5436088337) (lf 5436088337)) (lf 102816082649251) (lf 1646665) (lf 15638241449)) (node (node (lf 84626873552489231146975240) (lf 3408225) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 132504104607919) (lf 1728595) (lf 13503584176538450182190)) (node (node (lf 12819095707) (lf 123155772080156) (lf 12819095707) (lf 12819095707)) (lf 105015911211163) (lf 14832853147) (lf 7986798647))) (node (node (node (lf 13221601413) (lf 3178765) (lf 13221601413) (lf 13221601413)) (lf 127004935774371) (lf 96716463925156082222497824) (lf 15369789603)) (node (node (lf 5570256915) (lf 3506491) (lf 5570256915) (lf 5570256915)) (lf 130303739125925) (lf 8560262142083443753096) (lf 16040943787)) (node (node (lf 32437673631771) (lf 3506535) (lf 32437673631771) (lf 32437673631771)) (lf 3959873587) (lf 12544200348022960848916) (lf 62129856946257)) (node (node (lf 35736342700049) (lf 131952938975276) (lf 35736342700049) (lf 35736342700049)) (lf 68723839311917) (lf 51132995575837) (lf 8255266875))) (node (node (node (lf 92919001325701) (lf 3227927) (lf 92919001325701) (lf 92919001325701)) (lf 26940786647049) (lf 869299194036617376) (lf 130307766132933)) (node (node (lf 10182728842672787832836) (lf 3211591) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 7449468971) (lf 15906513101) (lf 59930162339885)) (node (node (lf 33537319477269) (lf 3539313) (lf 33537319477269) (lf 33537319477269)) (lf 93696104730989123407757334) (lf 14967005383) (lf 8892402629997261095088)) (node (node (lf 123705863905425) (lf 125356540198966) (lf 123705863905425) (lf 123705863905425)) (lf 1135012671898730668) (lf 139103053717661) (lf 14020088513050675347516))) (node (node (node (lf 112711552868493) (lf 3178785) (lf 112711552868493) (lf 112711552868493)) (lf 8560081976655523119240) (lf 117111478853765) (lf 1071984270166999238)) (node (node (lf 30238650343447) (lf 3211601) (lf 30238650343447) (lf 30238650343447)) (lf 62125695688745) (lf 12396644407632368042000) (lf 139104127590605)) (node (node (lf 8117414157133615890572) (lf 3383707) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 12953526455) (lf 123709622493385) (lf 811091)) (node (node (lf 1351717) (lf 138552693194836) (lf 1351717) (lf 1351717)) (lf 69823216705583) (lf 140202833862815) (lf 69826438225983)))) (node (node (node (node (lf 1409359877) (lf 3285391) (lf 1409359877) (lf 1409359877)) (lf 1368103) (lf 140200551833759) (lf 1013431976714764448)) (node (node (lf 10805715081) (lf 3391789) (lf 10805715081) (lf 10805715081)) (lf 1417261) (lf 1477224663142154308) (lf 15638012073)) (node (node (lf 10330428900450345598984) (lf 3514795) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 106114751766673) (lf 1745107) (lf 132507192058031)) (node (node (lf 14966841503) (lf 116559507521576) (lf 14966841503) (lf 14966841503)) (lf 9224227824150620029082) (lf 1810525) (lf 1769656))) (node (node (node (lf 7231862348606289805445) (lf 3244303) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005338427555) (lf 11806208975238511067168) (lf 1053968771944571042)) (node (node (lf 10403111059) (lf 3326269) (lf 10403111059) (lf 10403111059)) (lf 130304812884133) (lf 1925339) (lf 62129722712165)) (node (node (lf 50029859659795) (lf 3457387) (lf 50029859659795) (lf 50029859659795)) (lf 3959840787) (lf 12544308438262509764628) (lf 1657386792662171696)) (node (node (lf 87046200935750735069642768) (lf 1638472) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 11658900734477227884572) (lf 123709890977949) (lf 16980599003))) (node (node (node (lf 110512261243017) (lf 3408153) (lf 110512261243017) (lf 110512261243017)) (lf 10920724719606218145800) (lf 55530505183301) (lf 1062975421309026468)) (node (node (lf 117108525670547) (lf 3408201) (lf 117108525670547) (lf 117108525670547)) (lf 12819243183) (lf 15906611405) (lf 132507057873125)) (node (node (lf 85837127663781805736280084) (lf 3252619) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 105015777091735) (lf 122060287918278) (lf 974965)) (node (node (lf 8265006124671624741008) (lf 105565599039546) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 35738356244535) (lf 9298167940976811344028) (lf 14020088509751603462204))) (node (node (node (lf 385041) (lf 3309861) (lf 385041) (lf 385041)) (lf 1400875) (lf 125907840311429) (lf 1071983720075411622)) (node (node (lf 10671562903) (lf 3391829) (lf 10671562903) (lf 10671562903)) (lf 62125695672361) (lf 114912724066449) (lf 9298240007368016167116)) (node (node (lf 6375612447) (lf 3506559) (lf 6375612447) (lf 6375612447)) (lf 12953526425) (lf 15101272265) (lf 2056419)) (node (node (lf 24741763391493) (lf 131956697071716) (lf 24741763391493) (lf 24741763391493)) (lf 96114251522628260181950494) (lf 1843297) (lf 14093884496544365527102)))) (node (node (node (node (lf 2483200005) (lf 3416479) (lf 2483200005) (lf 2483200005)) (lf 56628003282983) (lf 35738356260921) (lf 1859683)) (node (node (lf 14027071633) (lf 3359031) (lf 14027071633) (lf 14027071633)) (lf 59926672416781) (lf 1477224663142154248) (lf 7315742763)) (node (node (lf 101715094462601) (lf 3424613) (lf 101715094462601) (lf 101715094462601)) (lf 132504104607913) (lf 1728659) (lf 140203773485231)) (node (node (lf 35736342749209) (lf 131952670539816) (lf 35736342749209) (lf 35736342749209)) (lf 1548349) (lf 51133398294557) (lf 2056315))) (node (node (node (lf 22541666230281) (lf 3457297) (lf 22541666230281) (lf 22541666230281)) (lf 1035923583082487970) (lf 106115691389089) (lf 59930162274341)) (node (node (lf 1220629) (lf 3408193) (lf 1220629) (lf 1220629)) (lf 8707655931444491223180) (lf 6241787981) (lf 68726792478765)) (node (node (lf 102815008792731) (lf 3309935) (lf 102815008792731) (lf 102815008792731)) (lf 12550824099) (lf 972894631594852500) (lf 1657386792527724592)) (node (node (lf 123705863954585) (lf 1884262) (lf 123705863954585) (lf 123705863954585)) (lf 103916399599773) (lf 123709890928845) (lf 17114816699))) (node (node (node (lf 900812294652502148) (lf 3522841) (lf 900812294652502148) (lf 900812294652502148)) (lf 101716705222821) (lf 55531042086981) (lf 61029808136231)) (node (node (lf 117108525670533) (lf 3539273) (lf 117108525670533) (lf 117108525670533)) (lf 16040452267) (lf 53331750395977) (lf 130307900350637)) (node (node (lf 103914386186389) (lf 3375485) (lf 103914386186389) (lf 103914386186389)) (lf 828762948696850582) (lf 122059885166742) (lf 958515)) (node (node (lf 2886000675) (lf 123158187999296) (lf 2886000675) (lf 2886000675)) (lf 35738356211759) (lf 69825498701915) (lf 139105000063164))) (node (node (node (lf 1433759) (lf 3309863) (lf 1433759) (lf 1433759)) (lf 58827831877675) (lf 1026932878649892996) (lf 128108608659625)) (node (node (lf 819742003801809042) (lf 3539285) (lf 819742003801809042) (lf 819742003801809042)) (lf 62125695639569) (lf 132506252353737) (lf 62129856929839)) (node (node (lf 4228112407) (lf 1245208) (lf 4228112407) (lf 4228112407)) (lf 94902964506261946789871642) (lf 6376104027) (lf 1859763)) (node (node (lf 10773348923200854310916) (lf 139654083887216) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 140200686117051) (lf 1585320401457348688) (lf 140203773386943)))) (node (node (node (node (lf 10000343173) (lf 3547567) (lf 10000343173) (lf 10000343173)) (lf 10846928735012546469922) (lf 35738356228129) (lf 7181492323)) (node (node (lf 1543675923) (lf 3506487) (lf 1543675923) (lf 1543675923)) (lf 97318390292645) (lf 8560262142083443769540) (lf 16040960235)) (node (node (lf 7969822190145161576596) (lf 3359079) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 8855234388183685070992) (lf 46734814781461) (lf 1144046262788374702)) (node (node (lf 35736342732825) (lf 109962706092076) (lf 35736342732825) (lf 35736342732825)) (lf 33539064438813) (lf 53332555767837) (lf 8389615675))) (node (node (node (lf 9740205152083120300036) (lf 3195157) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 26940786663461) (lf 7121298999747529801888) (lf 13134604253569890156580)) (node (node (lf 15944596496389) (lf 3522881) (lf 15944596496389) (lf 15944596496389)) (lf 1433647) (lf 7315628109) (lf 68727060930637)) (node (node (lf 981871590655615122) (lf 3441009) (lf 981871590655615122) (lf 981871590655615122)) (lf 93694038668630720082395158) (lf 14564352151) (lf 132507192074417)) (node (node (lf 123705863938201) (lf 102266795671606) (lf 123705863938201) (lf 123705863938201)) (lf 139101174472877) (lf 123709890863261) (lf 2072701))) (node (node (node (lf 9887797121270329483268) (lf 3326235) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 128105521225897) (lf 117111747322053) (lf 13208400242012120989734)) (node (node (lf 954848893111279748) (lf 3260747) (lf 954848893111279748) (lf 954848893111279748)) (lf 8781505959783715651750) (lf 62128917192777) (lf 132507057823917)) (node (node (lf 6936696433977169445004) (lf 3473789) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 35737953558569) (lf 14564368537) (lf 974899)) (node (node (lf 15235063971) (lf 116561655005256) (lf 15235063971) (lf 15235063971)) (lf 69823350956063) (lf 15101321435) (lf 2089087))) (node (node (node (lf 2214731785) (lf 3424553) (lf 2214731785) (lf 2214731785)) (lf 96218878664867) (lf 21878079559) (lf 16175145189)) (node (node (lf 18143619751945) (lf 3244383) (lf 18143619751945) (lf 18143619751945)) (lf 106114751783085) (lf 1080987069898653896) (lf 69826438324327)) (node (node (lf 10805829783) (lf 92369446043676) (lf 10805829783) (lf 10805829783)) (lf 94905178124557991190806554) (lf 104576584825608357357961242) (lf 8389566549)) (node (lf 125905692565667) (lf 140200686117039) (lf 1585320401457250336) (lf 140203706269886))))))
set_option maxRecDepth 524288 in
private def p1570484 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cda5e3c30f05fe01e2449c89300e12f1648c8638978706843004acf8f8a2466567891897831df442bc6b90f8d21464a88850903f207c42b482d905a01c25dfc6190cb12ef61b88a3297771dc430a84c30a652ee645c889b16d92ede33d878a910301ac15d4819903222025dac07111ca254c4154bb3845a0d4a5d8ca2504a121fe4a8887e975f19c43254b8981822e225d6ca870c012156107881b90aa093c40d8882975709442178a25944a21fa5d4c4df035612642178ba7944a23425d2c4df0c012e8e079835697430e6c5d048dd91ba12a25d0c19f08552e7e440894310a5296652c88ee973b245443e4b9b8c3218e25ccc7ab13792e5e2288642972b06ac0854b938b3e2e325c8c6190d7a18ea5c7c63f0ece14aa5c6c4510a4d2e2e2b2878e971306845c24b878d0a1e2a5c2c03d02212e0e1b585710f1d2e061df87dc96ff0b6c38f4225844a0d4a46fc3990851203e254880f11bd2df603582bc96f708541f0834096f3243c42a4b77944a21425bacb4b040a09a4325864d0996008c23a4b7389be125a5b8c0f106ad2dbe31184830cea19aa598c67b16612db63c38219068129161de8441089210045224b6b8f3e0f3c3e38b69947210a2569c77d15a52d9e10c824a95571d943af8aaa96cb19cc3344b63843209325b0caf90fae132457d4b5f8cfe1e325aec1ab15161f1a5adc4cf0d4612c25acc0ad1163161c09f43ef80e20fbc418893511612d5e102826896ab060c5a9c09500f12d3e3b88b4e96a3188c23286750c992d3e29987ad0f5e2d3623584b096970814238864c96931c2c3688742968f177c28a854e968b0f6c2144b439452255a182c30500f12d0636786250c912cfe06a8536967b1dbc3fd48d986360c1c03c4805900a23642544b3b8c3218ea59cc955100d2cde17c84e50e6d2cd63cc87c696671a7c38f82dd05ae0e3257cc7dd0fb21b443708af89663120c56a8b2f8eea19aa297c78507b61be429746998d2a1a6431c47f18312162c2f647ef8fe21d643f74b2d8f4a0de2595c75f0eca1fb2594c2db05a209aa593c95d11e325444784b258f0a0f941a14b238eca1f22590cb1700f22c7e09b8405071d2c5e1408b16963b1be43964b1b957e1cda58cc8db09512c5e201838c902f205c477852a962b102420580789627178c3fe4b118ee21542587c28307252c360698b0b8b8e143c29a4b09866210141aa4b07909612a440ac81511c50fd61f983f4960b0e3c1c98ae783022b9a581c2fd00f12c061dd87d895db0dc43478aec95ff1a2c3c54afd89da185257dc7ad15f31ebc2584af78b8e0f043ec4af594ea255a579c3ff080201e2578c26b03b609b254ec59d0c01247e54e891e95df0fc41aa4aed8ae61e4a575c339066e0022574c9b10f0226d2573c2d500f12b96311864895c71ba4325486192b62182570c6ad0e8d2b7e356858f0fa92b7618686e30e99072e30586150306072a56dc30d04d92b6626584c90fa92b5e3d587d495ab120c2a94ad38f321b143e34ad18ec61f22567c94312bd2b36232864c95970ff43fd43f587ea01e2564c919128623ca563c2cf158b060403c4863903e218a561c30300f12b0639b8643157f24f448ac95b12290836136826b03b6083255ec3f70ff92aee37187d69573129425184c308f52ade1018266956b211442cc95510b1223e4ad888e95671804541ca8311dd28f651e891495631ba43eb4aaf8d0a1e42443c955110d2ab651e8860922f254448b4889926a222243ac93510e92aae52e8428955319cc3c54aa78fd22a9653a8904954728a443d4aa1831204fa54fc55d0f1d2a764b3893a95370f943f64897912e259c4264a9980e212a4416895511b52a5e2dd8534952b19fc3c54a938b8e1f62548c7ab0fad2a3e2dc8534951b19cc3c64a8b947210c2544c5fb150f22f4486c90f12192a162fd895992b22a0e4ad89069503143c2a94a7f946e24f253ec72f0fd229ee53a893a94bb1fac4b2ca5d12c9248e4a889229143207c4504a798d0e192a53bc59f034a17ea53ac96712c929ce1b2842e94e3248c4a8896a94df247c32d4a6d830a02bc07b4a6b833e10c2534c6230cd1299e4b5889b92a2226a532c5110ef5298e3a9874f14bd298635687d694bf086432d4a5d92ce22d252dc50f0a9d29664ad884e94af16a43e4494992921db252ac071007e20ac4a9882094a71e1c32d8769068929462c787c4949f019415e4a4d919620d603888151069292e03280789493168c2fd4a4780ca026a522c1c100f1290e33f86df0c9523d640d88f494830af415c81dd051928ee0d58a3a947f28e42154a3d92b622da51dc42b0f9228e645b8a3792b6256251ac36b146715b43c74a31922628be4b3891e945b0d04515c8b51453259c44b4a278d1a1e32512c9511171288e0a8814f00ba04a40938a21800201c440389551059202e00088099016202250fc9431231287621388bf903e22fa50dc5b10b8612c250cc3fd080e0f1250bc95b11dd28562de84b0942701cc03a8410942300042548809129e23722e8c4af0ba1283e135826d03b608ea506c4fd06321d2a505c8970685224e4158953112528261db83870571281e3d98a058f6a12c2501c1c3036a01e2500c3bd038a1112297c21906be196c3b483408a4f149c3aa852e93ff172425849fd843a1bec32d49fb88ca14ca4fcc36112ed) (ReplayFast.packedGroup 6 0xd044a78b9184222f4a5c7cb870f1619ec34589b905de2c644db89b515d207c45ef4b198d7a26d2581c10d112e2c9247fc4530a4d0dde4d58983003a26ea045c03d135d017626f885117b50076060878b135e00f404581a1032606744d9861509aa0074086884d10a628a44348b2517321f54356874113720bbc39b401d89aa00f402e801d07ca0cf45cc87d50d5a1d044dc82ef049e1cdc43f893e80bb00f443d88cd12e612642298bd3042a0b8c127401d807a0c9c0608a291146253c5b68967092e235c4678885142e25cc1bb805d08a607bc00e408b935e00f43c580c102222134427885310a228a44518861142e2064484808b1366167c30085fb0a4e053c270817508a604a4096897316062c942ee880b11fd2c0e5e983e106ed25ce10881e90499022e060803d0222214c41e884d114628a442883270c2a183c26a85d5092e12642298973164a2e643ea8741098e140c03d808b07c60f844b3878704320d12045c08b024e05f24b9c03d1032039c04583e1067a093c12682ed03d22f4a045c327129e2db441e849712ce0bb402d808a92cf2934240495b83e21e045c847a785e21cda2d3c35f06c225ca2bec6730c46193432584cb08e90dde07280c1064e204c5e9827106ee0de42be87510ec61e9c29485a711c5255633c878a92a707c412849518f0a0d024a7c327042a09c41a0875906f125361db80650565252e3b8853492870ba43588a9892830edc52749358e2618a4355430b86162c0a497c283189612c2496c7bb0b1924ae312877a924b04dc202838a921f0cc420389038f6e0e3247dc04301350bfe1d882ff061e23aa47cc9930d72265a475c3f500f204dc1c5413d8b0e1eec09e88e1866e0e4a46ac7710a6d04f63dd8009027a0ce41c9413d827a0022459c2b90da612c23aac3b70ea9204e4598812915f22cc4574879916621e242fc8b310bd212e459884a904b22cc41244a9920612a2038c90300e100064818000901b24d4406450d929e1432439c94f10e521b64a7886c908f253c4234841929e2102464c94f119123064aa8b18900f255440348a992aa22a241fc955107d20a64aa8828903b254c40e40a9918202a200ec8c10039221646088849123230444848d192a2234241dc95b107520de4ad88369067256c41948a592b62292415c90f1055234e48788d49073250c41c408b9286022a434c943128121964a18924907b250c469469d92ce1a722bfc9670afd07664b381d8905f259c417476d929a1db241dc94b0ed91a76495869c907324bc34e4837925a1a722bfc8f90afd20ce47d857e8a1b23ac28644a991c212a20ecc86903b105f6432817c815320f4054482f907602a2045c837011520ae41c808a80e320cc038481d905601c2408c82f00e1007640e801c80032044000480d901a0002409c8130001288e1cf8a22860f318c1834b218f022e3a3aac3311641147e3aa851e972f1e045cb4bbb8b6e2eea632c33106a927f63c389fc98c70c446124b318ac62cc258bc331162d2c961938b2498af101c62b4c6186da289a5fec2d717f92d660ac8b5898bf1be462ec6190cb5316e2f1860e98b3120c3334831906201c259cc0011672211262bc7b71001201e403800098ab114424a4c538232026a40ac4a9102a21e2451c96711452b1e04a8ac698a3131c04d4c4f8f760e3a4a4c96712910c06189830100f13136141838c98971ee41c644fb809a13ea404c1330002202442d48db89521c1446d8955126531263ba8668988f0e1c159488d84f612a440a888c8b0b16142c087fc988b133c26882b897a32f443e44c4186620edc6204c43866231063dc8285071930fe26284cf0e9130f603d8a9898771b7c3284c238f721a7c3fd430787660c1c6114c398fd61f1437986ad0e9130de28f8524986b17542fb43078f6e0fdc1d9830711b204dc1c5838f066e2ff43fd4c338e1a1d12433c0711056254c4334c3184061942617c7130ff5282e4b38a0a985b1bcc39a4c2b8f321f22435c95510d52cf62418554906324d441843918e1a2cf45f8438b87221dcc1c54c298d5a1f12523c5850b0e0e3a27dc4fb148d309e032815e984b0ec4611c3f7088929be4b38a6e98432bcc03c82ff0889307e07083448a3f1d9c28f863e983b03b42a84c1b8d5a194260cc6f30e95305e3a5874d099e305634f84b098271bcc3f54c118b0616042a74c0f8992131424f4c0d87f60fe403c4c0b8896127a207c40d081e01e22e8c4ad0ba130263e48c078ec61492602c4af0b952d5e26f87368ba71a0432445cf8ba612ac2e7404b80962d5a601c0e10aa1300607085d50aa12ffe31186250e452ff6353828a97f708143254bf983f60a0c1594bf7850607925fac95d0f892fce3cc87ec9007254c4018000918b253c46248ef92b6112c47785249047253c4114bf18e1a199a5f7c77306921fea5adc7710fb21f5c2c18b5a97db1b843ea4beb8aa615545f4c5150bd927d64fa878713992f9e2b0855097cb1a343c94be38b461f22471c8e309512c8e3ab8b2297c3043c5bb843097bf18645b38b9d0c751e561b687948acf16ec2b3853897bb138424b4ac586ae0d5416c8ac497b724243004bd98efe16742944bd78d1615bc3c94bd58ec614a25e9c0e701ca28825b5c39d16d52e6e2288b9a97a32c9c2944bcf8ac21e3a5e6c20f049d2f2e3e38bc994fe)) (q (ReplayFast.packedGroup 6 0xc40884cf18f5a1b543ed401d803a26c2677c3d5174133b6402882699d70d9c674c44908860fec5e34cdf841e03841ad4cd586ce1e32650ccd50aa51d0645a8a750fdd0aae1ee83df1021007600e89770e8226ac4d489b915f20aac4d68ca106ce2d7c1e0899b0f1e1e3457489b5130607c43458679018226bc4db84510c3218fc48d88f50a4e167c66dc56113650aae15589b895572cec4db42ab86ca2be41cb82ab0d1619fc4d789b5007a2aac4cd86e307861f544c187ad0f5e0c7425889b309e2336a555c36515550aae1b28af9072e1e2c2b08563136626bc0d5803d055626d418e89830786266c555c2eb03e22ec466f431d8182167c6728b888557105457c83970db61f543b787970f5a1ebc5cc86490c9612c41ea84b3098610ac3a1874d116a1bcc17082ab05a2228c53a8aab0fde266c18e83790bb2175c03d827104ee2a62673c915119d33964278a1717191d0600e89770e8226a44d689ab19420d9c4cd878f05de339c1cb83c1130603042b08563136633944d74ce786ce1e3c4cd87dd0fb21ebc6718ae9136a07c42b08563136626bc2288ac099cb06842cf803d09be1804488890b10c6207c434814f02a2042439b87350146049c09684c101d61a54583474193561d044bb4ce38dce1b542584ce18d761cda66ec1f10c75327634f871c8e830d9417a8cdd072e337c45c88bb11a221a467089bd17321f543568c9d136615843a04c9d917a243445d8869116e245417a81ab192226bc6438c9d15d226d44db86190e5e18ec37981f10ff2266c2ea83c30bf6167c4c14ce186ca0bd41ea8cb9136e32744d7803d19b226cc2b08615155213544da84510931337e218842903560f341ea89b3137a2e6458949878356067c4c34cdd86ca0bd43ee87d90d5a2e641ea8c7713360e6446f8cb9117626dc4348c9d135e336439b89b309aa336e2b0861499b30d9417a81ab192210ba4fbc4df0e6a251c49f8945103e27da66bcabf0e5d335607a85ed0a9d32d665a873499a724344a24cd18182167c2944ccf85b208da666c6230ce6192a665c7a51955324645e890d117223444288365192133263b787710cd60d442a94cc78ce6188c657856309062dbc3338351046608c456a871f0a2e002434f8cc588d219225bfc66716fe19aa661c4830c462dbc33382db0e3e08d434f81db0c952b0617786bd09be2b02660c2d10e3932fe228863e997b16442cd88e299771ab4379872e99731e941ea8965885225946554cb789aa184265ac945121a1802659c6f5118132c6311883d10d21cdc39a86ad0de61924333844b08fa123a657c563195b19ec3c94cab8f061be43f5401d803a26ea654c787191d329e468893e991f086430c865c990f158c5c34c8588a22c8200ec01d135531b633d866898d7175c2ec8a9898c700dc0d4811098b700f412845a786c60444085803717a500762d3801d12ed2e3e019824c80b70bb402d829c8e831d043c54b198ac2316a1cfcc8f134d0dde2858528803b0d8c650837707ca2e643ec8397135a0f044d8801d13350dde6508363135a26c44cd837717321f641cb83c1003b260c1cf8b8f00390dde4cd89b106c60c9c3d2837713662c644dc8af9072e0f044c1839f0c2a13dc00e4b198f0a266c1b182ef18c62db44db8561155218543078b1909aa17546544c6393360bbc3c2889d113621a44b587ed0baa183c308839f09aa0f0464243778f0a266c4d8836318da26e457c83970782260c1cf8377018206842cf868b18d6318c0884c6d93621e943c2899b06c60c9c1778ca318da2db45928341136e038407280e7041e084459889af007a017426f898307821f743568737127e21a44688ca716e606a44b34c6d8f0a266c4d88363113a227c44d883d16f224344b587ed0fd617642eb86f51956321c63d8c6c995706840d48983105a0f0446087d909662bea654c73714f61fb2642cc850fb9329e26f890b10a625b43008b850fd616442cd80c30dea2842652c88511ad328665089ac99471e1410a86fd0682299c3f54ca1877e31da2d3c5a71375327e35e8b96993b19ec64cc5630f152ea601e82f5175131ce3b787f88b4f169c64c8c729937114c24c4c99878631da64bc2f51371325626d8a9899070004445827a98e70cec63949f791a2243464347418d5a185430784d50e821cdc2f189f68b4f26ac4bb83cf064e320c2d384150676266c4d8837311be22d445c88bd14522144468890d16da26dc2b18561135e26cc0d58c871372324e33c878c992306ac6434c8f8dc212c2646cb31135d322e241866719131dd42a74c87807a137c5c284990a421802642c6ad0e6d320e20a833b18e132065148b6c91bf0bac46f4c7f94ea1faa02ec1a10b3e01745c44c7d96da2a8c1254c738b4e31cc4bb89b11356260c1e780c1033e2e8445c8851170a31ee2b189ae98f3120c2504c778fb231d63ee87ad0f5e1bb42584c73882a31c61b9878e972300f45b94a23842a2e421cfc9ab073e26ac4c18563144531be2ea87fc944715844d9808b0342167c06083630222213442788531452228c430881902a2016c4b98a23129f0f844a74c6d971e26ba1cfc39f130531ae193884d109e28a445188610682253c0a8821100b6288a631c3e50f0a00c46348a2918c62c92634c8ed120a319e2938601089613542534c63806e00cc1938a291146) (ReplayFast.packedGroup 6 0x2eda4cecc77133938de50b852894e706ac5394db387fe1c7206fc5b50b9238da06dc0db0006037a561c36d1c8a36cc60681b315861102722c1c1062a112271fce3f1c871f643ee8e418f5e338a71fc5b50b92338c25887ad0fad38f6394863a9c7716d42584e398da212c2564c6391592149250ac7dd0f5e1eb450a4e378f5a12c271ace130e5d38c61b28e309c6728a45178de29c6306ac17a803d09be0444429885110d222e44848735085e1f9c2ff4e2f8ade1e2a716c9fd17a538ae3d5877a96c31b6c3eb8b610ede1922515cb6d145610ba714c8b9084d389e2dc87d89c4b09445cf810e9c4720f44854e2186ca0bd462d4e1f86e21e4270ec1ff040e00225d8cbb10861386e5cc8d4e9c330e541c683b3027d385e1ec819b085538561ce89aa9c2721a445d49cf9b16273a708ca290681383e2ae8a5a9c1b0b6416d87fa9c171e042288b8d1592190a18cc2d30631313619b8c4c9c130ce409c838e86330784145430586320c12703c78b0cf21a2c2424e0586ce1e3a701c5610bc6153c2aa87710a2e2f3c5898369031603da577c33115dd05ce0a7815102e6017c414882c9c0311fc46488dc949b196c32c8217149937fe5bc890d021630042fd4a4d949a11fa6fec865113937ee29985351bf300ac23b494b872e111246ac8d50992252a6fbc033017e04426d1c7650fd51ad635a8da29beb0ccc19a80089be707c417786bd17bd37c6194832b100d32060f88b6717be21ec3ab8c809bdf1dd429b4ded8f8a1e6c3ce88e29bd72a2c3e74d158f321dfc2ce8d149baf0d8c6eb4de98ffa1dc42a74db989be00f43bf86b91b7211443b0863919ce12626f3c7e91bcb29ec39647178e2e1fea6f1c3630f0e086432d86f31a860d026f0cb351bbf29fc3974ddd90d21cda6edcdd30d8a287c4af87c69b571df435c8daa9bb3149c6808d1b889a2a6228fc59d0efe1f244ae891711e2255c2288b8d1b92369429286c30d661dac3ae850b0a3e238c68d81f31025375e01e878704322d8c4b98345049e07bc6eac2ed17a5374e3628cdc9ba319ac3338dcf85b608d26e6c5610f15372e2958a590219372622886390ece14926e3c4f70ade18526e2c3650182067c5c24da58efe14242ca8da50f91370e17383e71b8329ec39a4aa7954e17da6dfc983077a266a6dec0f30a2e2b526d3c77f0b3a369c3e24dbb907a23ca535c2f514d5064e27281a91539049e0938193029d36b61b2877f0b3a36b26dcc6b9007a11446db4d1589be1f144ae895f12c22344434890d16e61cdc39685f705ce0bdc37c8d149b6f1dfc2ce84df1b6b1f1424c88d112b936ae1b28daa9b670d9c60684429b6326bc33d89b694771dfc2ce8a3a9b5f0c9c1f28b6d14ce332a6d6c79f073a06ac17a8a8b0f9136ae3cf839d16bb0bd45ae4da9946e1f226d3c95d11e2149a6d2c95d11e21492527c2eb16b90c3e1878a4e9b47186c66e4da1865a187441d4d9f865e142c41d4d9d8f3e0e8c52b48db858a236a6cdc61b0c712dee1938b7a87c70c9c07383e29b331c2c3d987f89b2f083c1a94d9591ba18744054d93867a093a6c8c2e507ba10a26c7c8871059363631582310cd12c8648a8a1708b207cc5904d8b873a26b26accd5906f136261938b6c9b0f0f943f54d8587ca0dfa365c6cb126312a44984d8390b204ca6c0c5090a4935fe38087ea9afb0bcc6bdc1a7086135e60cc80e7021d35de1fe83549aeb169435f87c48b2f165c22e4d3f8c3a34fa6b9c2f1131135c601c81109adf0d0451183429adb069c4084cdf99be043a6b5c627001135a601981f304a1359e034802e9acb09440e9824e9a7734ec3344d63806e3586111824e9abf079c1284cdf99be093a1f1c3e3068534666818d190d7623026aec6bb0d5e18dc47188130a16356e05d852a9ab30cbc4054bb5976a139a6abc72f0de61aaa6aac5d50fd9354e0d5842a9aa313543064d4f8db61f526a6c037033a04426a5c9b90db626d26a4c20f0cb5351e3768d458db212c26a1c3cd0ff505f66a08bd3105a17640cc817c9a830fb41f5882c9a7f07ac31d4d3d806e069c0884d3b841e079c1254cb38e6e32cc272882c9a730e6c0d2842a9a6f092c008824e8def201c405882d0dee237269ac3d511bd34ce2c885fa9a63188432e4d2f896e12d42934d2985ce1cd439b82c90c6e092a2cbc033003609422bfc509025a165c694857e998719d46614d2d832e0f4c2154d2b85ca0f442144d298a1215dc2944d2183523482693c5090b22175c2bf4d258a162ce659c80ea87d31e940bc83e89a4705b40b787ec9a4300dc17b84e51055347e1968d1a9a3b1e942ec83e89a3707ac30e851f129132ce39b872f09b632ca1f3c7a507ce1bf43f54d199a06190c22b88c0803b00744c54d178de619a243ac7a50f0a0f3c193842b116a28a44518a75164a0d04596837b1a261fb43f580e501ce0b240eb85790266088443a885c9a2b17644b34d1387aa332a674c3bf19d1007600e89ba99230bd41b281ab192210c2688c1a10b3e32d626f8cb4995b15bc6564d0f8ade2e1a686c6851a17158c3c84d0990e6088a683c6f90f061fa2682c5ff0e561fba681c6af0c3618ea680c5090b2214a267fc6f50d5e1cba1f4c3e90fd9174e23085d299fb24344414cfb88c219d43244a7d8df229f267cc067148133de03b8073064533d653d872e99e7))) (q (q (ReplayFast.packedGroup 6 0x137c48d8917121a24fc39b872d084a1bcc7268e868c0f1eac729878f144e0c5454887d908921104267860715e639147bb8db309613dde26784af153e17324e9c77d0b3a274c5cd4c09942e28dc6044c578b8a16cc25849d392321f2a4e0c5370a6a132423b49598342168c30089590f951f3e4e9836113810c861328f41064114fe3db84070662315c1a98355045214fc38e86a50ef5089619982248f971f3c3a887ca923f247c3974f75936e3d4c4da43a18742266a7b9c6c116693dc611689b69edf1e0c37c86b91eca1cbc1e6893b06a628bc7b6c20f18b929fe35c859d0e5e29fc3e24f6b8f060f7438187ea9ed31ba41454f67898e141271bc1a50b3e38da7b2c7990d723b527b1c77d0d72378277ec77d1df93d862c787d89ebf107c5424f5d874e2b4a5e8c77f17a111ee265847a9eb7275417889a09dfb1ae477e8f529eb31df44da443f887e0b7c0d9427584ea1a727abc7fd0baa3bc27aac3ff0e221fea7a9c77d0d722cea7a8c7851a8220b42ec87ec9c6f38dc2fd4f4b8d721e647a54d9d8efe36727a5c7c50f063d2a4fcc9f913593d3e347835d0f193d363a6874b05b61a7c3914f4b8df2255c5178c5c93f327e44d4426d8d1e013c1364f4983560d945c24a8f8ab22a3a7a3c5e10f6a1ff25a1c327073a2db45a187c8883b1e643c186f9166a37844ab841d18fd3d162ce87c89e87008c23d420b8006001c1054f4184ca02441344f3f8b462a12750c79917c52e8e19a8ba28a8b08b433e8ea10cd215143bb83569e7b08140fe800895072a0c2fb40b38662188c339866b16fe199c11887b90d3e1a9c3bd8ccd0c920e540598f3b805a002279cc67d0f213cde28785590b7237ea79ac5070ec635542c64f3385aa0b640f24f318dd22a42797cbd50f893cb63cd86b30f8d3cae29587670c713ca626f85f69b2b186c6ca4f2781e2157c5404ecb8b323b2a0a3c14702961802401c8031186116a792c71907fe1fea791c12302fe0482790c2c30c0217ec044817b10213c7e16282c10cb53c763388ae49e37172437087da836707040d94f19861a2df20d9c1b300f136ce2c085851b661fe278bc5e30ff13c565b682190ed2196a789caf50fd53c4645a8d529e1f15743c84f0d85c209aa785c50f0aba14d2784c1ab0861380e2b08e031e0f1e2c782c67d0d1e12125aac9010bb90c5618a8303062e0db4579844316aa1ff43ff87b31ca61c72781c6b118d53c0601080529dff07142244efd92322cd2568ca37142e16745688bd89df71214775494385f21afc4a14ef983520bdc087873710d2214a510c2150422288277bc18d01ed3bd618886df0c92192c3a68207098611d2779c5e30a9e15543b8851701ee062c3fe4e5786c6395a778c1ab1ddf16742fd4eed9be220b2772c2191dca32aa60bc56f09ee127c252802300a2023c0488dc70c26160460b4bf18e1a0e445f8866d0c560b6411a4aa58fda2a942fd4eeb8a1e15747078a811d0a063429a8ee98b0217b2773c6b303d62842772ca67068d33d667a87ea9dc7093c55183469dc3043476fc0bb0186201a6c9c3631b25329e39b8ca70931364e40f88851b26043a76ec1070172202a76dc3d907ae0d8c4508885049a093c0f981eb05e62f4c4168ed99be20d1276bc0b7020d3b5665586f919e93b4e51b887c9da329d46554ce78c72339c2474ecf8d0e1e42766c59d0bed3b2e3ce87c8897f1f243e384bf0b2623725e4c73717922f2c4a385930b421e6c45f84290862385c1eb81ad15313b2633987909d8f0bcc0d684309d8b19fc3c94ec386d2289a760c56b15fd3afe2dd860e9d1f07040d98c0d1d1d3af61b48ebb8d0e1e325e4cbc90f9d3ae61b48e529d6f1bcc3f94eb58a860d52759c3dd07be2a6237dc6fb0e693abe3588eae9d630ba44a18a991d5f1e6c3e34ead8dfa1bd454c4a85950a1f22755ca7517e53aa62158b77021d3a9e26f8b1c9d4b0acc351828c9d47033c06b8008949306845244ea18cfa19b26ddcdbb093136de35c84511b4e040c6db47bd895612b431587bd0ef538de71b890686131a1c184820304da0c3c328802300a53a7e35c8bca9d3b158c34787909d370b9c6354e998b1e14ca74bc6b909be2e6c54e890d12353a563e289590bed2efe3c186f9177d365e1e68d97049d38be3458e2e9d272cd41ed8a3e9d230e9c2144e8f978e1102746c4750dce1324745c7db0ede192a744c6270c9a192c37384749d0f137c2ff4e858aa6153c0c680ab01ed29ee3f78a7b1c95196665587610cb13a0e3958c950f421faa740c563090939fe31184ad0daa39f66668e559caa192273cc6e91cf139ee2178e130e6537061ee86fd05d237043f74a8395061492736c7a11cd939e61018ccc9cef0f74174842e9ceb34fc13c4e738a1e14ca738c6f919561fbc3d08c6a9cdf137c30c86bb089e2c7455f86389cdb1e8c54c4e6b98d6259c227848e915320b445483ae9cd303842aa4e6792d225bc4b6891511a621a431f84990e6a079c131c03105c2098a732c6290ef5035606a853700460482731c5b10a6932562728c948c831d9c3204e61945e196272fc67f0c92130c72ec74d0e860b443914e5b8d16326272cc74d0e860b445ff4e578ed61d746b74e55805a11d2729c67d0f1939463fc87fb0baa0f342ff8e4f950e10ba726c5d50ff1392e26f87349c931af43974e478ad6) (ReplayFast.packedGroup 6 0x36926bac77f1ae935f61b28d7c9a7b0d9469e4eb58efa3cb273ec0f913f109b61b8826c975f188c5d749cf9c2a273a693c7a31a4d33ee3118cfa8ba71b742e9430f877a0c3a737c39d13750e7e6a3839e9cd71b6c78e49358f6624d2733c1e1046d380617a824a973f043c5cf82489bcf00dc0198eec8edb22843b64dc3910a092a6ddc28507251e5634387949a931b643eb4d1589be123a5a1c79f079e2d0a67cc9190f992ffe5bb810a94d716dc25845d1917210ba153c36514d50a8e38e848509f2184c30581c30ba1018e1e186d90fb900860318003005a0084151829f054e0e3c04d84d302aa04fa5f4c18f17d12b2645887da958711442954ab387e20cc41a94a0d8b1e17da344c5d71c01012e344804a87f728dc3e2431f819e002216cc6d50fad0a3626f87990d721f1474a895d12be25842ec88d110d2243439686010dea1bf40d48e6a84d71e6435c85a10b263ab46f3410981c20422134c28d056d0416311866716fe12b434f8e7c80a73d04029826882030c7c4da83fb0c321e0c37c81050cb6083c1ae8ac91cce04044c584df090e17bc3ef8bff13622ba4506845113aa39bc4dd8ab313062b0c4d681ab1a2626ac19887b104520d4c16c83cd00f232ac3f7807b0ec61e8463582e90e6a24f413589150d5a2e6a082c3fb0df20c7c4da835d1592399c080898b09be121c2f787df124e28bc469890d12762c7439a86b90d5e1aec4dd8bff136211444ea8499130600e40828ac31d0e26b41748c6a84530cc4114840306a50fee1ae810113160fe672989b6863f2b240808ebd131509ae49e8945142e243466886011306163c1dd87da82030d743c6835d063e04041fc878e82030c7c733803d15920d74339878f136e0fec1358101066226aa1fdc2f705ce0fea674c5330a6a00ac0558008981b16744d847d19b7614921fdc79909be1e0c37c8a9f1362167468a8aa70d621afc6354101863e0d944d68e6709be2b241ae826b13560fc41a9820f07f219cc4db87830df2392c49d893d128a2a7c5178a17121a26c432d8a9d0ece04045ec43f99cce26d45068f4c84d700f413589b7151a26d435c8f6c84d700f426f87830df2392c6e1893b127e251454f8a7511a224344d8826b093211340c98f031a290c7e1b289ad1cce00f411e84df15921c941ae89bb0f1e35244db8a8d136a33a43b987ad15f61ec475a83f906a608cc1fd86ed0fa211042218095063d0fee7bd898313aa3d321fcc3f907f630347b686ad0d7a266c1df8bc719f13ad617082ef1d6a266c1fc8c0d077e1bb467c4ce986ba0d945648e67135a26ec6a489b7151a26d43c7803d09be3c047b682ef13360efc67487d90fae3a3c26786d9130612c44ea85b113613db626f8f6d194d3c0635686bd1e013e063568ddc9eff24fc46884991edb11447a6c55d1361352611e84870e4a194c3c186f90d222a7c4d88f6d0f2e1d843d28f4d135624ec1f88331145e35241a94f6d8df2137c7b687af15f6338c7bd89830342167c68886011d6a24141e68ed09ef70f042e487dc9edb1be47a6893b14ea32ac1e68eb51a22260c1e087d90fae16d46714eb585c20bbc75a84409e9b137c3968e4b0d5a0bbc780c7d71d6b0efc4cd4e67935e158c6dbc35d0f1d2b0e1e08ac297ff3c3c287855d0d0e19f42428b299c1e3284578c4ab0b0237ea564ca0f1e9e26bc1ae878d141e19f44db86f90f061a1c26f80f913f20d744da8a9f15d226c4506845113aa26ec4c183c11c8a0c0c1e683f51356332c559c61912da399c4328f6c8607110422183030365283e4d48363131528363cc8db693ab06842cf8ab30f9f03045c947938c56089c33445458a8a1e42304c4e1035a180229fcbff0c9112fe1db813902c910963be8f2d097d0c5e2708498847708ec76189f8862b11443c0863e85b30d5c0c5835284771a340818f4f06ba0c5c3c98e531d8608ec16c87450e96131c280807508490b6618a874d0a7e01d416d82d88a7f1c8c2568501084b024c50743158d3e1cec3918f4d00ea0b665948f0104c909ae3cc87e884770c5c11d826504d600840298075141a13f4391869f0e9908ee18b8f4d0c1213f422382d9047600140298af08207040c1ae8a271371040e1ae8ebb136a0c54081835d0f1e394c39289771e9e15842ae84250a7e26bc4d989ab0f3e36dc4d8453f8a7e101c1988eb4884b1ae43be87cf084a27542ce8db708a21d843b18ac892b31edc20387fa862b040c1ae89771e9e2f3c7bd89af13661ae41ae8959062a260c1ae83b313561e7c6db8f7e8c0f39145798606862b0d7435c8959062a260c4ebc44908820ffc0d9495992b20e5c1d189ab07ee181e18a844082070d7475d89b50c0e040c4dd49d5938a0d844eb49c388a2137c6dd8b8c884b270c1b089d482070d7472989771d763d3c3d5835d0f1e26bc4db86190ac215744d98ae91362137c2288f810932040c0828f830d5a2e6c21289ac9f07137c3d587d50b1e2acc5c64f8188a2137c46788d1142e245448486390d5a1f542c78b8d020218027bec5691365181e4bb8f4f13760d74729860706ba0f041df8f7d135e260c7c080c11efd3e064cd86bd136626dc1ae8f8117363dfa7c0c35d123623d45c98f7f953e26c2726c6f31c993df61ae8bce9ef70d7475d89b492b3137c4ac4f799d7226da7bbc5410ff12e6e3c08b9a884b)) (q (ReplayFast.packedGroup 6 0x255c4ae8a75122e340c7eb8e9b0eb61fa258cc9b5136236e457ecc79135d077e1b780dc80ff077c57e82b113823f7c0f381df03f60edc0028b0f05063f545748479055a3f1438386ad0f7e0cdc003807f0f6e0e341e68409162a355c58c80dd02ce280c7ed89ac9633079c0dd8167016e2c644d789b3136216747054d57988a172c567c4b10d3e3c5a03fcfef135a26c464b89a9137a26bc3cc878507b62e5c67a8913123a245c37e86f514ea22fc442895d17e610bc12887c51aea05bc2bb807f15311c1e35683371fd22bf44d689b1135e2e5c48e88851c422dc44bb447993820edc0028b0f05060ac47ea81fb03be079c7ef82b905c20bfc7f58707121e26e435c89b1137a1e6456782cf0646026423c8afd8cf6120c335447993621ae400289af08f22e5c25889170f7224fc6ab4acf8506243c170865303f6079c19b8c4306a63f841ae836b1b1a19ec6d88f891f911c1e14182b1076e0ae47f58707137124ce14182b1076e0ae40028b0f096224bc49a8fba8e0f3f7c35c828305620edc15c82ff1fde0b8432989c1000a2c3c7ea8ae903be079c19b89a91fda1f7c3db8935071a12c41e68ac7162a12cc04c8acf0eca1d643b0879d0f3618ec4608913122e24cc514893f06821cbc10a8706959f26c423c867b0cd21bcc53f89b30b7e15bc57e447993621ae45748479135e134c5cb858f159d3fb614182b1076e0ae417f8fef03f63fac67b82e10ca627040028b0f1faa2ba40ef81e71fbe3eec4de8c4d125e1e643dc8fe11fda19a27f7c9ad06be26a27f6c6b9096626b44d889bd135236c41ed8785172e33d4489891d122e29d445f888512ba2fcc21782510f8a05bc2bb807f1d593fae14182ff03f60edc33c8301124a1e343c5856506e53fa61b38ab29fbf00145878fdf1a8e26ea7f3c4cf02c53f963b4875b06813f7e7ef89ba9fc730043f64fe185a21c7a7efc3b71fbb1ec43eb4fdb92ee26bc4d889b308a22ea263cc56318f12dc61b58b709a13342415542b1800a2c3c1db806b056224ba5fbc22717ed3f661858bf89faf0ae415986ad03ce18ea4ecc9d913792a4e3d88a9293b31e646558ed512d20bd448a8f5313b13f560ff8fc305753f4e64b8fd193763d644da89a913162f7c4db4fcf866e0a0c1db838d0726061c1588005161e3f361808fc49f970f6c4d44e9f89be3a7a64bcc9713153f264bb89af18b6262a4e0c50f0aba27027e3cfc7085d3f0e36b8fc29f8f06ac4bb42b18506001458783b7066e01ac03284b107ea2c5431688e10f72061c3aa84131e660b7415886aa9f8b0ae437288b29f871bac25849c1800a2c3c19b89c11f6e12c43168fc18f721dea7dfca751f7b26e465589b69f770b3c17f841282b314cc0ac853693830a0c0028b0f076e0cdc7dd89c103fe189c7998fbd08d612c436b88e10576061c5254fbd8c4e07fc299864f0b8a1b5c25849c19f760a0c0028b0f076e27047de85330b8a056447084b09f7b0a0c1db8337000a11dc26584c9099a220415c81df158e058c1c4877a9f770a0c0028b0f076e3134497838b0f6223542e2806b026e034c299844b099611ac44082b903ce07ec1808bc7135a26ec4c5897713723eec43e8e21135d3eee7ac8915136a3ee635c86429f6f117c2e28532929b076c0f0822f129a23aa7dac46701ae14da7d9c7ab1f631f5c26787d89f5f1d3c3ac87c680db05840b2808d00d925461f28950980b12b46024b0f876e04ec3dd8aeb161d27ee2b589fa9643030c590437781760dda74dc2f71d351c9e39386fd0c0217dc0d48c6a92070fdc4814cd78df2335a7d6c5c117321f62560c78108a22b027d5c06b05713ea63db8f549f4f1d2c26387449f4b03ac7cf4fa38b3a149a7d0c06905793e7e0d48037021d3c7650b8a371e3923863dc88e09f3b1b3c3254c4b8f7604ec1c746a38d46312a78dc7d71e3616d471c4c1d8a2e30727cdc831109203aa7cccd531d573aac45a4f978d862a627cac6e516f93e4e3cc8eb5166a1f243618f918b262a627c7c03d021d3e3603282b89cdf39bc65c4f258cda199c3b7862b15963c9411a48678dba1b3c25841af90ce06ba44bc897068538a643f8e289f1707c44a986bd1f132e745cb4f87879a0f3c3fe87b713553e1630c8785043219744948923114225ac7c1cb2b16d92fde19b862b03f62fda7a5c10f112e0d1a76dc2190f0e00f476d8f4a9edb143c52d8e85031a270400180f69e9708643c3803d114222145b6834716c6093c19481f305e60b945e94d17841e345a7a0c2850da61c243554f358ae20dc45f2492d827624b2797c7750c913be65cc85b10fa90a8e03a82a29d6300dc77c487586c221d253fc78114fd0c261de83089d2f1dfc74b4e5f8dba397a560c1f1158136ce3da8db297530d945d445458cfa1512547c50f151d357617c8eb08c6b18d46ae4ef989ca3be268fc7811a3d35be1b18d6e86130db41844d198f0234625a1c35f16853cb63ae8f349e571e047954f1d8efe3cba746ce8d08f136ce2578db29d1f0ef47474e9f8efa3a7a78ac7871e2929f63c18a7c9b931e046e44a2b86be28aa6edc77d1bb515fe3d4857e99d31dd46744c098efe3022744c77d1e952dd60028e8895a31dfc56848eb876623aa497c337125d012e0258b748a8b0da42a246fb85ce1bea78cc6e51e31305e3458c169ba71df46e94da58f3a) (ReplayFast.packedGroup 6 0x1dfc3be89e481233f7c1db82830122243c1588239124a0bfc21f8005161e3f544e0892f05060edc00282b10122243c4928fd904720bfc21f89c1095a1c6c08c82ad079a31343b78337000e079c15d8577099e02540b380dd06d603c4632492f95d20b844974903920626d2497c9b51372240e4db89bd0d7223ae66b8b3a887f0edc14182b10472024449282ff055a0f346268797095a243c38d8fdf138200145878fd5066e0acc62281db06a60d6c16f843f02ce280c14182b315d2079c15c86ad137223ac60689b291d71f144ae89171ee910fe00280070226037217fc3010dca0ae2156c3b705620a0c04889251fb2243c11c84ad1fbe00145878fd50e36046417f82ad13720e2635c89b485ff0edc0f389b905660b8450042ad93160ab44be89b882330fc408c42ad93b627644ee4091847212b47ef89c1076e0014587828305623f5419b809105fe240c15c82b30d5a1b940f3871b02320f3415689cb139a271a156cae9136a26e44db89bd0df22cec3c3879918fe244a08cc283076e0ac417f82b303b608e415c84c7188a27040028007087e0b7c47581b30136059c08c80dc812308e41db8283056202441568389158e24bc0fd8fd9057604dc7f3492f8122262a1c4cbf913150ab604883b705060ac41c581370559024614183b7012224bc1c4838b026e0c044dc492f812208e41db8283056224bc15c4389812208e41db828305620e2415d892f8dca26e21c4cac705c20f34048823909663f7c4e083b7000a2c3c14182b11faa079c7f789b91f9e1e5c3db838902c6057c2c785bf016e26cc11e87bf1fa226dc4d489b1136a26f435987830c3208645b3887b10fa28bc53a8a170cba1fb45c6868888f7057c09b830081233f7c1db8005161e0a0c1588fd5125e25e44db82f5136a26a404889bd07b63d92048c3b7000a2c3c14182b11faa24bc4db83371fbe25e44da89a90f0e08644e089b10c3208e40f382bb098e133c23d86ad047a1c941598cf7000e1edc1c68393158e2c540b38091016e03744a689b30b3a25ec4d78573094211f432e8f1d124124be7f789c1076e0014587828305623f545748fdf135a0bd457e42399fbe27041db8005161e0a0c1588fd5096224bc31688e10f7204dc11c82bb05721aac0f382e105fe0c041678ae9159e24cc390890f1fde26e457ec9b5136e26a435c8bde926708e414183b7000a2c3c25888e1026e06f44994acf85060edc0028b0f0962238409b82b1055b3f644c5423985620a0c11c82ad12f30edc0f382b305fe26b2156c239135a0ab40028b0f0d5a0edc1588283125e0f347ef89c11faa0cdc481805112f12aae2ce8e88939b27244e68f530f323b444894979936a2ba4555891314ea26dc4de879919550ab60028b0f09621b4c4dc4239800a2c3c25886d31372001458784b1076e0ac414188e1026e3f644c58fdf000a2c3c25883b705620a0c47081371fb224bc1e6862d1faa0cdc17a82ad12f207947998239121e28064db89b51eca26f24bec41513b226da4bcc3b705620a0c0028b0f0962238409b8fd91faa1b4c1568fdf082a1ab449783cd0f7e079c4db89d9121e3fbc7e942ad800a2c3c25886d3076e24bc1e6807f855a0cdc14183b70f6e0e3458a82b108f200145878fdf00fe0acc1c9840b1382026404880951faa001423d89b112f22bf44bdc9b10d720bd44bd89b309be1cdc49e8a17122a37224bdc94d02ce133c567494d800a001c5ac894c92f30014003858f0b3a059c4d9894d81ba15c430a43478efa07cc22c8fb8867f0d1c3af833e855b11e40288bf70c560ac414183b7066e0ab403f8577856607941668322855b00141db8b0f05060ac44e08fdf08f206f4028833700ea01cc2098c4d125e1e5c25982ad00fe0aca156c07b0c560ab40f2820f0aee26a2383c8bf14e515de35c82f50efa0d7c3838899113a28a444d8a3710d222d44b587c50e5e10bc4de8cff0f0a1bf43f68d230aee2a62383c9b10e0e1e144de470786be1ae43be8341068e26f41af82f519ea1bf43838ead105a20d42ca8df11bda3b4c69b470782d605e4755842e88f30edc0028b0f05060ac47ea89b487e70ac414183b70576076c23c407f83b6014403f41bd876e0a0c49281bd06020cdc315823103ca01445fb8005161e0ac47ea89b5137201fc4c541bd876e0014587828305623f547e289c105060edc15c83370c5608c40f281e717ee26d44dc8707131501465fb898b066e0a0c15883b7000a2c3c7ea89c117ee0bfc7e281bd00a20ae44a689030c56001c77f8a0106de0fd406e816702be163c1c48b3318da015c04d877b09aa141c57489b5136225dc4d7803d08a21f420dec3b705060cdc4818fdf037a1e644de41bd800a0a0c1db82b105fe2c3c7e289b900a22704002800705060edc15882ff161e3f7c3df81bd02ce037415c83f3098e11142248c5307e90fce02889c1000a001c14183b705620bfc5878fdf0f7e06f40b380dd1f8a0ae4356894d0c563f54258892f0d3e0fd41f9809b18da13fa1f9c031009a19bc23e89b307e6233c5b989ae87e72ba451b8c0d0f8906f662285ca80a30edc0028b0f05060bfc5fb82b11f8a3f544e082b908f6253419b89031fbe07140de81b303823d9c02883f305be313449786f30f2e12cc4dc89b313162ba415981e705721ab458c897b12fa25e42ce8a7f0f8a)))) (q (q (q (ReplayFast.packedGroup 6 0x3fe64cd8ff7874a260a7fac5b502c13fce0a0818702bd3fc61ad838d05a608da79fc1a507523cfa4c0c42908560bac0d2898083470bcc1554195832a068c4084fed90220aac172842e9fb313247ec4feb93760e9c4cd4fe993560e644cd4c3788a2245450b8c3717193f9e0cd85fa9fb738544dd4fd99cd61b6c23a802d175d01560398054820b19cc0824f2781963c9a7eac23308060d6a4f8c7590e9e27c25bac1ab0eb21d3c2ce8a3b0fca2a1219ac3350a2e03cc5ba80b497b71d743a7844b0046149425288f109aa2f6a5f5c7ad1cc908c6315823093ef06ac4c583651372325c66c87e313ed060e5f585550312060c0af4fd3827202d27ddcfbb0ff93f4637682bc967f034402081bb023911c62388b3e97a302dc5e84fcf8bd61ffa617c7b3185d3eee2f580789f6f13d418d874c8a9b15344004f758992172a7b6c7f90a82199a7b3c7b50bd21fe26b3c0d11acd2b8e1018ae29eb70f5c17484289d1f06ec03c4be38eba1d643a7895f11e63a3c3e24a8b834a2a2c5f14ded850a24d24c4c3b90fad25fe4bf8ded1311268e6a289a29e8b1d643a78f449e8316745fa4f3d8cf615943c54f338f561fea27dc313037613ea797c74301321d1240ac81504453c9e0688008846308c43354f17950e10c2747c5250d5a3a3a6efcddf0f8d32fe17a8e4a96e31d743a784510a4927d64fa87830f0a2722598c56509062cc4336866b01da045c314862b00121294251871f08c6141603a85048ccb1d6c3a78cbe81ab03c4787850f1e4e03543328df516e13c362e48a00956b05c455a4eff9d0a14da77bc16102ca05fc04681ce9da30eec1c74eab8a1e156c7db4e9b8a2e1dea2acc559169a39ca747c44b15c91b9e2e186e715ad3916313877a88d711ac375865088db17142364e1f90ee088a706c0ab01b1382e40f80e1021d31962b08c6490af103c3fe87fb0bd61c4403c42a3854601e21acc7590e9e215a199c3fd0ffa150c1aa83590666383411b4ceb9d1e33aa67bc58f19ed37e639287d70fb21ce4368839f0b021fe26f6c5b51a89376e0bb810e9b73188c101864c9b1b0ffc6abc1db046933de3568ad699e31eac3fc4ce985e23c2266ec70d0cd1335e1a78a8098ff16e458d45318a62192431284b098cb178c2a7439187221c341a6866c98a7143c7b685528c8f191c3ea4c4586720022606c58f1e152fe677b854e97ef119479789fa97c71d643a78be296ff16ec28789fa90df21bc240414182be059c2c3814096eb1fc42a84b6f8dd62d6a236c0d708da14e25adc20708de19425acca4709612cce62184b0809719dc0254b278a6600ac29a4b1b8a6614d456c8df880a7287c31c404b8c463cf402580529633188c6788b7e961f18a43dc8f4095fb27642418a8106a219aa569c51512592b3e3ad874f0d7a337255ac0a302662ad40754abf8cfe3732059c4831d922dbc1a680b295272e7431f4a2d9d463c2a500c7b10fb527c654287c90fca28fa4eec84701d50d5e40f88bf06ae0d4c07083cd021e10bc0188f0c93b70cc41ab49d98c561dd4241855b15aa296c650858119d127361b48790938f2e6c55f872c8e2b1c54217499f90e60aaa4bec1ad05f210c24bdc01114a921be40988ca83eb000443781f492f30bc43608de092a31afc3e5494d85ea10a2499ca21068912de25b8a98925f0ea415348e18432317a390c32706811c6e3bf84510d72149459387c48e2b384c39a466f8d76238a2c1c3a71bb515de76f882c88f33224337443f835a20d2209c219067d0fd61008fa087e70c9c4a8432185d60e9c1af83db04b62d143ab8a2c851324545cd428786de2e2a12dcb4504b328e459a41bd865603941a2415b80721262036c06d135a04f61b681bc80db26ec09e815b0fbe10543d883bb066e1c9412c87db0b9201b431682890d56096c1c642598f620eec12c82618b821f6212dc2dd0e410966392841504b601b402886ad0daa09744da825904bf1a3c64c425d87762a4a12dc3bb0f623ec212cc415136e1be412c82f11eb6267c5cd8917127e3a9c4d142598e5e24f448a89b104ab2e6c4d7423989be2c6a036c05107761ec419b8005000e12c409d85b507261f6c03681e1050e078c378823914ca0dc406e415b93760eec3d883370e4a0014003805104aa056c4f8862703fa1a1c3bd864b0dce1b542588a6507e62dd406e85731c3d056e3d883bb066e3ecc3eb87d90b8216d4258862d05121a8c34f88e10ef62c543fc815502b614ec3c5878f0d1e097c130832084ab18c44dd83bb0f620cdc39289bd1f661f5c378862d0d461a7c3bd82590ff214ec3c582550f1d09664dd86310e4a1ec419b877b077626f47d982590fae2d6c37881e50d3e096c3fc853b0f1509663d883370ef60eec7d98b150fb22d6c3c685c107260794347825d04b205540ad832189fe026a11cc1fd0d0e0c820dec3b31c8a0fd4181413d8e4a18ac113867d0cd208e47298369137618ac19b80050f620eec3bd81bd1f661c4c3ec8b5b027a12c20dec3bb0f620cdc0de43f3895604ec2c1806c837b2ccc0de42b189be1cb211cc36d1ca506f631583370ee21f6c2c185c909620a2447086ab0e2a0e3409b841280ff0e9c7488a3915a501460488bf7131602440de805104720edc23c83f30dca26a44dc89ad00fe0f341ed8c4d0f6e26f2156cfef13150a0e0bb810a8233) (ReplayFast.packedGroup 6 0xd7c1ed80f913761e642ce877f137213ec2438049136a28c444c889d146e21943e28c8f0d661b0c3444049968626ac60e80f90642226451b8c2b1fd60144024800886430864329835f07b62db4209832b01c203a42a888450eea14546f885d3001612c40048693012223044cd86c9064113ee32985d506be0f6c4d784850aaa153c07085070826226444f889b142e24344b585250c12113473342358bb2175c1af83db05ea26ec3cc859d0efe08bc0aa89b50d7229fc3e286fd12be21a4659422f8df232ac5b28a711e2903be24184fb167a153c077877500f23744117866a8307407408b83db0aca03e40c18155137616743bf8bf312d226dc4da90051e7a26ba0c1c35f07b608647c188b512ae08d415c89ab201626ec4da8ae90b3a2fcc7488c2b1f0a25c44cd839708fa2284028841300120384068806903050ae63d283f314ce1fb211ac35f07b63e0c4ab88b50ca626ec2ce877f17e62d0c7488c2b12e226ac1cb88a12016104c4cd80e100a200240688069009212140c14155955226da08bc9b1203a15945f48235022e26ac0aa832706be0f6c15c8a29116a34d4297cf75133627fc4dc40df81be2be215ccb6d166105564d5835f064e0f6c3d28ca305ea17642eb815505722274514889b10d222d44b5842f0fd606b42fa86f5136a338454c42b986be36bc1ed80f9164a03842ea855508fa26dc59e82f5135e26d457484df08a2123c46b88cf117e14ba0aac9ab06be36bc17a87250baa0f6c15c8155113a28a445a842f0bea14164db89af0ce632c20aac9ab0f4a0d7c1ed850502aa1bcc52e88de857319d44db41559eea26ac59280e10aa214542aa8505090a198c73f84b11fc21c7c671899b00d60b5c15c4117846a17642ea901d06be0f6c2b28be901f20eec3d88f1b1372325c58289b515d2055444c8a2916ca22d408b852f885e17cc802415587761ec478d89b9136a2ba48058c9706be0f6c601852f022e2b04228899b00a20024005806902aa038419f8343065637c451088c7035a00ec240842f174e12520aac0d108a2137c1dd80f90aaa2cfc23e8155091e059c467858f20092c161dd87b11e36325c4dc85d506be0f6c582889d145222d421785f516ca26dc3398675196226ba5b2c89b12d6227443282190fc232aa582c3bb0f623c6c1af83db180614bc4db86230ce619d43bd8e7f0a2a12c46718f0c8a5f26e41af83db0ca62db42978765124625ac7de4505964a0fcc070820f0aaa1544242877516c905563d883bb03222c14217815511763e043ed4235a03a0d7c1ed8565046a26ac19387a50fda25c44508b6d0a0a2cc64db8ab992aa26e2282c35f07b61e943f6897111420fcc1078b2501c20c9c5b6819b85ea26dc0cd8c8c846b40742b28be907761ec478d89b90f6236ec39282f514f6066c08bc9b7135e36c424181a3166232bc08b8ab9094a128c00284630a0a08d26ddd0171372325c53d89b70cea066c4d74a7b87b61be43f7897112da2284432852e83370d7c1ed8e4f09be29ec0cd81ad1b821be437a8967106a137c65e8f29120a242453a88d10fda123c2268e6c9b530ce409c8dbb096110863cc8421082e3d7a210c79917e62a944b484211b512cc6657867b166140765f489a8a0370a0403c501984323172741c21907e5368e6d18340912b02240388e83112a0bea776c3db0c322db478a870316ce11641798eec9463186410c8b6d08260cac07080e90aaa211423e8df10cba28c422c4ffb957200b4251445983e611626b3ca751452359a601c3250ef2300c1a14d6789062cf4661c0e108f30cfc1a1820f0eca2cac3f585d50de611e20d1cb3d15aa1fc43bc81a2809301246b349318106180233ac4830cea188c66181db1ff51b3649886cca017032c8054e4f85ea393c7434145828a149280ac1f1193e28f480a50178cfe2d8280ac2eb074a10a2809c61f0cb534e63bf8a3f875228fa4c0c1a51a7210bc21589ab072e1ec44c08abb192d10fe0cd843e947f28fc6155011980e1faa807c02708ed40364b188bf1d2115f6339857ca0170ce40768fd2a0131e646ba8eaca00f0ce47e9500588a2285c61b8b8d0a4a07ac0f9850b1087203442180c69feb163c6e44e9185d63a426e7c13b1fe9076e335866703b6373a69bca2f14520f6c10c8b6d1f06104c78a8329065605e438180e9108a212469b8806a0070eec78dcf1b0fb13dd61e1899a80a723cc3b080528afb188c6e8866b000a076c2be4a1b8dd22622042c0851435116622c863e8b0f01a40b3815f005e161c7ba4f83945229d47c149bf87b60f544df4d3790620bcc69b4fd38a2e3f4a6b3c469040e359a56dc68d15b5400678287909d1f260c74789ba9d3f0ee44cd4dd385ea3a7a5f4c565158b0dac3c7468185ea32e20d1cbe9071d06566c881950856068c21841218c32374a08fc4650d02127a047c0f10242047c0478ac49fff1ec43bd4a1b811217fa4c2ca1b1309078619881e09a67175c69948179242114440b4ffd8736260a747c7991e7d06c60d88e8e9aab141c3b18d550aad399e3f58f6b0dfe31aa3f0c7610fc2196a4ffcabb0dc61eb43d789ff0fb9333e36f83010579276e19889db199e0d524c4c7b113110b4e198838d06a60b4c7334ff1885210ac17981ae83c307847f84c278272309c03c4ffb8db61a0432541e186b607841c649819302)) (q (ReplayFast.packedGroup 6 0x196652385cc8a8b20d46598cff0cdd129e3d8826306623b4409d8b3285f7224c17d44698b36136c30042359d5a0c8411a82e90be239ea210ce77085e0c842ec8d0485531764756426d8de61512133ce6d15323ab430d883684c7172437687da830304ec49c816500ca0aa40e781810715089e4c087ea841b0444131842e83f70dc476741d18d0a194432584691ad506360f38c1a803300644de40d18df228bc53a8658818f07ec1138266803300644d940c58d0e1ba41018a30817b189436a8bfa80931444731401980322ef402440a1a002143c74e8e0f15023b3c0c685ed095616c46fd4019936226b400c839703a240741ed804906e215944dd87990b3a1dfc615895714ea1e4433e868d1f79006600c89ac809f19044ae401983a201242b2901d07b60dc411e89bb0f3216743bf8019034a0ea479f8ea10bae17644ab896312ba258453a88bf121a3b3c3f5842d0c020b8404482c509aa1cac4dc868d009e0a3c44a404f86e20284027826d094e00b410640a18b3a1dfc4788799133626bc4da8f511726114436280bd018a19040f6880680330124576804903a215941b88ecf1306031c4da89bb0efe16743cc901d07b603e406889af135638542288327185600646048da512ae2574210890712d2228c47885d90fd62cb41bd82c70d3626bc3048dd91ea202846c140d186e23b3c4dd900b00a226bc4da8009008e0344100858715b6064479c89b91d2e26da063c04915da266c1b88ecf13761dfc2ce80f91fd630ac4ae859d0efe23c44d789b508a22e3436285250c82142c00b81ed108500662ce877f1856258448689c112ba23c41ed879912ae29d43f58963117e28a45a2871f058a031c416876b1be22f6400c85248c83245c47886410a4922ce028800883a326c40e889ac8f4f1af426f87a68ea73a744d741d1a03a0f6c024837103a206942cf856517ca3ce44dc8e9d1d9e26bc57489b5174a1144482890714ea285c6038fbc83a3407402483710aca3ce44db898306e22f944dc86f91d3a22cc76789af15d226d426f89c708a2186435e86af0d76266c51f8753135600243d283271a2607444b4896f122a367c41d88d30c7e142424c88e30022204a51fc8b30f7e3f7c004875384021d4a518ce8d0ca127fe53a83db0eca2cac73385d51ace26da063c341018e0d0a4e0c5d91fcd26062178601058a225238fc1ad085e0224300419b950e29da074c99b0e3e260a063c0c70a521d8c0cd87eb10920b2441840c7813e03a44228849107e20c406382c90032404249cc3bb1b9d08e635e82f10472327a459c3710a2e03b43c88f050aa51d4e1e183711d9e011c06880691e46048c01781bb00f23a7417e8fd108e51c7e0d283a508551a263be835f05ea1ae412d40ef86be0f6c077454b922a18fa024c049136503be0778a7a88f329d451480e10a9611e231ec8851a6d16ce5918b6c887f3c2c29b8465090a383c2a9818d1dd1033619c877a80ab18f43a98642809326b44c58be91fde0334024856500aa2fa44d483db0a1e10fc45a8a2914ea26ec5f985d50aa203841a187570cea260a21fc9bb0d9a260a02acbe90aca012406689a907b6034c2878f0b0b8a16cc25889bb00aa22d45148a750e3e0c965f989b70baa18a460186890ef60c9c3dc89aa80ab034c78585b30b8a12c4349858f0a1e14dc1ed8e9113360c94214842b1b220b8417a8c97032210fc3698939116626ac4c08f5908e219fc232805493031e641ed8b430f921c1478948b3a0160edc4e08285001201a445943258f32034c287853707b60e5c70a900b13821ee4142800908e201a40168f5905761ab435087c50ef6255c192868888db1df47c9411d93820edc3bc87710a22144c004838d08da0a1425840558c4a192c70e80ed183a047402a85ec819b03344c54187871a061c1c947e189961bc2066cbe91fde01242b28b0d0a1e2fa44d4898307b606943a088b5117a28a453a871f121a26dc598866b135e137c3f08f0b164e0334004862b1356212e3d28fe316491f86287858f0b62170c2fe84b10baa300c5f547419302260a38fca291f063004209462b8c560cdc7ff46cd834a0ea42154689945229d41a18c0117e519d60d285a3147d19ae56a8483198517d64db8675135d17ce25c86cc809301244d643219d5a39b43f540498092262a11ac7ef0fda1e8c756419b8a1603a2024c565009240744d8819b0baa0d7c0d2859f046a0c841ed89b71662325c21788b5117a359c2e9c90d09f72e944d7432186be0f6c07789b8846b167c0cd80f912aa26dc10c85d90baa0d7c1ed878b0cfe1a2c57489b509f628c46fe87e0833726c411a832113720d7c1ed81a505ea10bc45a8a2914ea2cac1a1834101c2083c0cd432194f626e211ac59f06be0f6c0d28955136e3e0c48285fa830f061c09f422f85ea32d20c1c6f905ea17642178715116a137c27284db145e29d452687611ccd045e17a86f90e8210ba077cb65045e1d945b64049930626c408b901d0306159411a89b90aca01244dd8be907b60d7c2ea8c1d0f3216743bf85d301f226dc19089b50cf217cc07789ae8be71dfc2ce879906be0f6c8028899120e18242f987c512ba23c448b8dc88be717642eb86b30d8631ac471821510960d0419f832b01d1174e4db83210dbe38745d743219fd6266c80687c8809308d42ec85d70baa) (ReplayFast.packedGroup 6 0x1902136c4e911ce2394460881d0f4235fa074c2eb12a50316412801913660c644c580c5072e020c1e683db07aa26a44d5836906620eec1dc8a2706aa260c4cd89b901c203041788101172a2ddc7844083872e262c0d580e91306020c4dc810102b604fe543842a8107167c06081ab0e4a08ec21588b7117222f44308a1710a224340a880830a4d03a61cb898b0356050c1dd8f7513561e9407489b902020bc46748875197222d44d489b714ea09b43f540e993561e940d5823b08563b0c45a88bd135228a44518a75121a0c9c1f18b2507e603943f58d3306f62cb41648e5b026609dc4d7885d10be32f43048830818b0c644c589b3104a00644ee89b9018a0f341ed83d5135226ac1b483310f620e341aa8229044a0e3c0c280af0fe21d4c26f806d130604fc45889d5095e28047b489b480db0da43a984a700da266c11c89b4818b26cc41280190632262c4ee89b9020206ac06289830182167c0ad89051222241c53a88bf142e10bc074852705f2112c1908ae9136a334468084570ec60aa2190c6870dd230c20adc59f018204040d58d3314ee27043008469174a17543a984e5135e158c1b4868f135227fc4268cf318d103164d9882500320c644c589dd137204040d580c50b1e166c2c8815b120a24444838a75117e24542178e7705e20be4190899b0552176405e87510ec21fbc71e89b482b726cc4128319131600644ee80c50b22166c2c781431372056c4d785f515d226d433589ab11be25c445f88a1020206ac74e836913520f8c52e466b936626e408087bf06ea1ec450086ad14d222d445b8915167626dc23cca7514523a742b183691352068c23c866a94d306ac6a9842f08420bc44b483af122a22b4681880e8beb262c34789b3137204040d580bd1126266c178842f116a29d43f786f9136e120c58c415b9366209418c898b0032277406285910b36163c4dc81010356137c74385d50bb2224c57489b508a208e44cd85f513561e9452e88b5117229d4468815b055129762178e7708420be454c8969122a340a2fac7b1140217d41318d44912726cc2ea8143137204044c581ab00da26ac05e899b1fd20bc443a8cb90c773de44d440bd84062972036c6870f7e01b42fa80bc818b050c4dc810103561efc44989051222241c53a88bf122a10bc17082f105f2266c062848711be0dd445485d90fde2a9437c87290ea21d844db863b1cf226d2062c9af14d2031437482031f4129a65748c371369224e08081ab0f7e34cc4e085fb0c0211a45d285d509ca26bc3a9868f0ac60da44d489ff116a244c2178e77084222a4178882d12e20c9c4cd8d1911420d0c4da80e1112527fe5148a7513fe359c1908341043a26da454c1ab1aa610bc73b82f1115102f63d88ce30fb617242588625017a002419c8e9a93bb08ec80b80df0d1a3b0c4da898313520f6c72d89af0f9e275447b84d5117e2b740744083802a020a210c42f05f210822fac5b515a50c6641289b3035608f41b28319072e17d464b89b90862324445a88b7117222f44d78a7510c2214448688df0776260c060859f1a9a2e540c1814f13820f6c15580a313b9237e4d789b913561e941ea8ccb0ac61fac7de87ed1b621bcc2418c590baa32222fac397035617d44c1859f0d4637142f846a381820d94427885110c2285c45c81510a4e10c42158d911afa005425e82eb02e517d61b283bb1eea26ac17583d511be22e443f8e5b18b626ba1a8ca69136d0c664128365047a26cc0d580190632036c4c1859f0bea325c4dc8a7b03060f341ed83d5135226ac3d88331071e1fc43518ae9136a158c19a8ac90cf6120c65781a30a9e0d445974ac98f620cc41c789b703c223ac0c286ad15911a8e4d981ab047a0d942cf8a7b192e0304342823d1366158c66381e101c238940858031109e214450b890918cd060e1b289b3035629c43a8818315d117d61b29017136a0c742f8ce5b135d0c664128365047a26cc06f8c97137217d42c7859b0b2217c41e683db07aa0f7c1ee89a913561ec42538a0106621ab43518ed1071a04ec137831919c60d6c4da80e11d6232cc133893c8be326e411e8c9706ca06ac5398cd9116a22e44d78a7510fe045c4db8db10906092c107866d0de61c542f887ee8beb037c4128365047a26cc0d5801914f62b6c3a88ae903060f341ed83d5135226ac19887b11c123b441c6813b15a9060e24389b9047a26cc5528183136e331c2fa4adb803226cc41281ab047a0d9406f8a7b090e26e464b8a71079a0f6c1ea89a913560cc43d88e091da2129c1c687f10276266c56a89b50d7a23ac4db8db1195e08c62b18483167a08c42a7835117fa312256ac68519c61f6c0e885c903ba12c400486a9198929ee4dc8c97135e3f2467e8ba494e326e411e8c9706ca06ac5398cd9116a22dc45e89af14ea285c4868d330c0217ec26a84db09ca060c15489b71b621d8c2b184831816149206fc0df1e35209600c89768107149c3008111010634bc24684e9007e20944744a5d8d0e1ba47454a4d855200fc3d088051041291e3d88b0085531fac15487ec947f19fc36f864b0ede2602518c5a91a7126063aa831312811c0638088dc927300cc08848958f62400a08bc183022d073e09d893902ca01940e748938aa21dd457148439a9e3f6473546599f62196234dc6d9050a0ad2337c68f1399))) (q (q (ReplayFast.packedGroup 6 0x20b2123c1ab0b3a1dfc615896312ba22fc40f88f11afa3c241bb82471f36043a062cb95109e285c78e86370a4d01be3ef84150a36031403744b98ac61e3a11dc1ab120a24445148a75117e207c53981d1047504c645a88b9026221440e8429f8f0230da11dc2f305ca22c20e8c0c3127104c653a8a291ade22c43b2832b06521fac405870080df00644bb806f011704041b289b90476262a037c9bb0b3a006403783cd07b60f544d489ab0662022c1b48ebd06a626d4107822d136e3a2476189b8811726ec2ce89770356262c045829f0e4612e2045c3d513560f6c4d4833107ba0f7c1e689bb0efe16743cc81ab1222241c40f8885142e28dc1bb87c90f8a3fac1d484190d5a1c140458f9f1aea1ac4418866b10ba04c2045c9ab13520cc40d581d10e0a158c045429f937616744bb81ab053e12e64dc8c9714f629fc25c429f93763bc42ea81ab0b3a18044c583d513560f6c4d483dd07be1dfc392829f1856258c4ae88bf103e23c47638377155a211c4da84d70d97321c4d7429f8e4a26ec2ce860109aa0e5c7f583a90d96260c2b18789135e182455689b50dbe39643a6864b06020a7c492472387aa26ac1ed89a906620f341a9820f06aa03844c5872507ba0f7c4dd877f0b3a06ac3918c2b12c622fc40f8ec7021e2ab401e89b51a1a26ba391c9bb1de217544c583db13520f544d583dd07be06ac20c86cb0ac626bc01e8b9e83a326ac4c1805113520cc40d587051f3e074456489b48e0b0384075835b1092083c4188037049107460d58b95021e02dc01e8335135e002410381d08d972bd439289bb072e3fac1d4898300a22bb4004830100d20b244da8aad00f61d5403c87bb05023f12164c207199d01be4dd877f0b3a1e6400c897703562a945348a3b0bae17644cd8fdb00de08f434a86010582135475d89b505922b6c4dc868d061a1d3456e86ad15a6089a34ac9bb0f322414488890714ea22fc51b87eb1f8e1f1437982e10d5a250c4dc868d0e890b064dd89770b3a06ac3bf82c1137211a45d28adb135e12e664389b485830da44d4823d13761e644bb859d035634e44c18a3b072e29a44cd877f0d1a0c3434a8563057e26ba037c9bb0f3225dc51d8fdb0efe16744c58a710d960b041b9806f13510b064bb81ab13761674365860109aa1dfc53887250f322a94534899b0bb20b045af89b50e0a2b7425c83008e0b16747e3871f05ca2ab2365c977137616743bf8a710e4a1e6451d839d03562a942ec8d39120a24444838a75117e28dc3f58fc70f8a1bcc16282e105e61ab456487450a7f19fc4da42c192ee26ec2ce877f14e21e640d58aa514d2266c69c898300a228ec1cb85d90baa180426a82c1116a22dc56e8a75146e0c043f587c515da1bcc35687890e850b064bb81ab1376167430084d50e4a29a44cd8fc70e3e2b8c17082e500122ab457a89b50f121b7c3a642bf8e4a26ec3cc89770b3a06ac55285d90bae29a43bf86010c1213545708fc7044e0bec4b88969057e0b044508a17146e0d043e2876b0d5a14943a3844b08a214fc4da469593360c3411e872500a226ec3cc897703562a942ec85d50d9624144888907145229d445f881f146e300c3f58fc70f8a0b1435682fb0102044408780b701c23f4c34a46cb861a08f43928799154a17642eb85d50c0213545708fc70e3e089c17d897112d20b044508a37067e1f1407086ad0aa2145c34ac3f5001109b6346823d0e4a1e640d58aa50bb20da4114826d120a244453a88bf0fd63f1c16282fb00f601e425cc0f5161109b61148331061a08f43cc81ab154a175c30084d515c2089c4b8896906ae28dc11687c50d5a1d1c39187b9050a3e343aa406f8e4a26ec3cc89770b3a06ac55285d90bae29a43bf8601160222d445b88b9145228bc53a8915146e21fc3f587c50d2a12e425486cb126e3bb446d870500de1e8c1364b0192ee06ac4dd859d0c0213543928799154a29a44cd85d91f8e1c7c17082e5105a2ab44da867f1a1a1b7c3a389af0de61fac4b8881f11423d2406187508117022c0874af58a2e03cc2a84ae18f3222d445b8a75146e1fac3e286f315c12bb61988b1f01ea2c42571c977137629a44cd81ab0b3a34e44c180690e4a1e6451d83971f8e1c7c17082e5155a26d436f820705792b763cc88b5116e29d451b8c3895b71e6455285d710ea1ae41548ad395ea1f12564c77f0b3a1e644168859155a24144838a17146e0ddc3e281310d861acc6938a98955b20d4474877f0b3a1e64699860105922a6427486b3009f114402787c485931dfc36182c917e929fe3bf859d0f321ae43e28a7f12c21f9c4868ef0908f0f741ef83db055620d442388e901d63e3c2744a698f320e9c51d42279382089a52ecbff085d267626f89d4915f22bc498c8bd121a06ac419826c916335bc3a887651ea117460d58c6305e621442e848af917222f4428890d1262044243ac2f909ca2eb4217401380260bd4756844d007d217e3d28aa50bae11a415448338bb227045528907104b285c190426d8c0234cc45a88b7117229d450b88510222149c1908d2f04d91e8e10a824901fa0cfa3a8cdf11add1ba61d28431155a053a335cc6b153239b42fd85091066241a320c7d90f62267225ac81f10c637dc02f814c84db1234154826c86431d445ea43198f4a1e843d183af115e238a164c4b50972) (ReplayFast.packedGroup 6 0x56c45a88b7117222ec53a8a1710a221a479681110a5600442288b371499056e0d58d53085e39dc1d7831905f222b41548889101e25a437a861b106e075413c4131835620cc0988875115104ce3ef8415133601bc00c8977011602944dd80af022e262c04189dd137205340d580b70176030c0ad89ab0f4a04cc2c785910b36147429180bd136a07d46d088b7120e25a42104133835621d409988b5117a29d4486885e82671e940d58aa50bae176443a80bb1cee20b442c8edf02660cb40ea837f114e22944868969044d056e3ef841500de00644bb808b014a26ec05781171316020c4ee89b9029a260c3d8826302b6163c50086d9030212c20adc0a50fbe10544dd806f003225dc04580af022e262c04189dd137205344c187b104c606ac0f3887502b622d445e890d1a6617ec234816993822e942ea89af0ea6158c1b489ff1351056e1ba8983011625dc0d589bb082a10bc45482e102d21a6c25885b5039d05364c581ab0182167c0ad8833120e20940094117882a1f7c00c806f014a26ec057808b12ee06ac0a68983022e3dd41cb83bb03de07c40f480c5135626d445a88b9117a1e944518a7510a224343f58d1d1a66060c5c286ca830702ec76f8809108a0dec1be8327058e19aa08bc7df082a146c05289bb003225dc045806f015e05344c1823d0356037c4dc8c9719b2045c53989af136e36c445a88b91176060c53a885110d2163c2c8859b0906237c0e88a0116321ab44da81eb19fe2cdc65e82351026061605d80e314b9053611e81430182167c3a085d1126102be0458977079a0f541ed89ab13520cc40a6898b06d20d5451380e1137202bc1cb83bb0772260c4cd80c119d22ddc5ca40af87b626a44c58369144e26e41ea89ab06620f341a9822d136e1be41aa822504521ec41ef83dd12ee06ac1c7838d030a01e403d8753055620d426f886d015e0a3c178828b0e6a1a4c4a28cbd121a2e92057c98b06d2289c4dc84df044a0cc41aa87b1071e02bc004800b133607e425389d5130505361ea89ab07be0f741ed81ab029a0e5c1dd83b91306266c060859f0d460bac3748c63021608be0518f9a829b0f6c4d483d513560cc43d883cd03561f7c1c7838d024a1fc40a682eb03e226d480b89b90476260c704813b19c62b54500858f045d08ee0d580c10b3e1ba20a6c3cd07aa26ac3d883db13520cc41c78125047a0f7c1ee81ab1336129c6268abb130626e464b80c10b3e38c411d89051222241c4858d27103e218c4428a1710d2318c0a685270556151425e88c50b2d08ee0608e31135e167c1ed89a907be0f740d58d3308d218042728c950ac60aac4168af5118a20a400484b5001623dc4a3852719fe1172098c1ab115d03160d58d53052610ba009c1ab10ea24c473b881d104210bc55285d7018a2414488890714ea207c50b87eb0222004c29340c5835621d44988e77174a11a42108971103e25ec08840a58fbe1054052898b0b3a1e6400c89770356031455285d70bb204c41ae8a3b1c2a1dfc3df8695058102963df84150fbe00644bb813106ba1e640628a3b1fd638543bf86751306167403781e7047a29c41b987250676029451f89b4814b16743cc81ab154a17643bf81f303d60294409880d101623a442480eb0e3e00dc01e8fed116e22f451b890d0f8a180436184e8818b1f7c20a83db13520f7c1ee813106ba00644bb87bf00de079c1b4898b048e3fac1d48419130603144da83db13520f544d581ab0b3a28fc4dc8c87045f26bc5d284df045e242c37c8504818b07ac0f98799014a202c155880d10920f7c1ed823b122203ac40f8f9e814b16743bf80bb0a160ddc06288ed11e202944ae89490c661f1211dcef10fce16740d586011a6607ac0f983db07ba0f7c123841910262034000880b1196212443b82ab01d63e7c30484dd0e46213423f8d951cc2088a098c7df082a146c098898b0b3a1e6400c897703561c1455285d70bb21efc0458a3b1fd638541cb877f0cea260c534806f03ce1d4c74e823b0d1a0c3413682650f4626a410789b5057e114448289071452285c1a0876b0a4908ee20a87df0032022c4bb81ab13721a545d241318fbe10542ce8799003225dc0d58705154a1764045877f00de29c43a289a90972167420a87df0032146c4bb81ab011608ec300877f14e21e6455285d70f7e28ec7f583970cea260c03781e7135e00f430484d702623f1c17082e5047e3d2c3d189b503e607ac5e947a38dbe19fc3288b7d057a1d1e01384748e8b1e6451d8e1506620cec11e87bf1fd61dfc33a898300a216740f384b9135e00f451f89b503e607ac228871f01c234944ed8b090a4a3f5418088f100f2257461489408e3f07ac0f981ab0b3a043c0628851017622e4484880b0e3e3fb2382c7df082a0f544d583db13520cc41e6835300de00644bb808b0e0a262c11689b706aa038410781ab0b3a1efc0f38ebb136a031474480c11372260c3a28feb072e0cc46218f19189612c23a2c6190b3a1e643bf8c2b150a255c3f38a6e8e0b0f544d583db13520cc41e6835501c20d4c10783df07ba06ac2ce87bf03ce091c1cb8feb08321c8c38289b48e4707ac0628edf105a3e7c01b881a818b16740624705847a0f6c4d483d513560f343808a4313721e345468685136e26bc37c822e8e031dbc31182d28117022c4bb466b9f4a)) (q (ReplayFast.packedGroup 6 0x1e643bf87c712c622fc2188d7d12ba245c478888507be0f741ed8d3f179606bc684824e835f03fc69782b081e3262c3bf808f03aa00442f780f112ee090c1cb83a7073a0ea44d5826d130606fc4cd80511e4e05842c781ae82c301440b3816100d204e4004426d8d5a1ae44da8673199a2b944cd8983005a01440df80091e4e04e41448160835f1e643e282f519ea1bf44ab896312be29d445f8869085e1cdc6918087035d090e17a87990efe075421488b5116e22e453a8a3710fe1fac59a86f30d5a1ae44da86730c4634ec666423587ba0f7c416888707aa0bd47598ead19fe186c49d893d0d3a245473a40f187b626a4078836b12ed03c61ea89ab06620f341aa80f112ed023e04789ba83ef00f4127408f931626e44db808f04da0dac17a87990efe075400885ef0df239bc11489ab046a3fac4bb828b19563d9476a897112d225b435886bf0f8622fc4428a1710ca21a42178735032e069c15482431aca093c10b882d153221ac76f850903ee006c296424381fe090c29487670cb50aa617a8e0104a2085c158428b935608d41d48983012225dc1cb879905ea075437c833100221f7c20a83cd0836310c14582ab0d5a1ac435f87c30582079c15487351276251453a8d07057e01ec01b882b00b20b4e15e82bb05020c8a15fc5d5079a310c75982bf0aea12c42b08aed110213cc80d42a985a601ec2718755135e1dbc15442d389aa1e643bf8eb3057e15d42848d07096225a42df806b11de134a160c9770df20bd416087351276251c53a88851a0e3f2412880371d660afc2ba84ed09610b061ef83dd05ea17bc26a82b104a221ec53a8d07057e01ec2718755135e1dbc3dd86850c92118425842bf8baa3acc2ba84b10ac22bd42df806b09a611bc00442b1806e00f45da42ab879a1e6417a81d50df21dfc114872f1276251c49e8a2f103e221451b8d750f8a16541558cdf006e090c8098eb285570f7c1ee86f905ea38041288213006e3acc416861f106e221c13c428b8efe26d448186b90c321cbc49d8947127a28bc40f8915146e317431c87c504861484088423592ee0bd4098877f0df237840ea879903d226d411a83cd0452266c62083b70d7e1ac4356828b116e22ec51b88690f921cd42ca8eb300f6069c01b84e30eaa2ec44d7876f03ce0aa6342864a85171be43bf822905ea37840ea879903d2266c11a86bf0d6200442188d7d03223acc2ba85950a1212c42df806b17a2059a144c5af0b7e36a43dc84b0811f262c047827d937209b64db80ef135105be6c8842b02de3fc2123c8b5117221fc69b408f931626dc04789b88477067c51841f98c32160a047c08f03aa0bd473789ab03f226ea11bcdc516ee0a9a0fcc1d5002207e411a82470df21dfc114879906620bd44cd809113b6038411b89af007a08ec1328fbd12e222fc442842f049e35940cb81a7042e15da132c3cd08360d4c42a810e848f15bc557423b807a0434426885314ea20646cb8fbc846f1be4114899b076e02443cc833105ea37840f486ad079a0d4c62082d3046e1eec14082cd1f5612c211ac799044e260a0fcc2f503f108a61d38978844f0ea4153822594720532047c98b137626dc4dc81d500220bd473789ab066208944bb8571011d08960ea82f51cde26ac11282271fd60ea44bb898300a23c9a113c3310df20bd43cc877f03aa146c0f48de1079a1ab4360835501e20cc41aa80ab12ea036c06e83b7005600a4380864e844b08944c5421f933e087a112c9bb136e26e40ea82f51cde26ac0fcc3311ede26d20f4c2f512c907561ae8bcf0021073e3bf86b908a21f1c4ae88f1122e3caa0a2c6391e561da43b3814506f5060e7ae86c512ba245c5cd418182d21af4144893c82d30bc4724415b874e3dca0a6c77f0752295a099c5950f9104c637c8f62822f1ae45cd40c583e21af447540bd83e21ad469f829b1b1e09f2008c01113650296265802e8107069c416406f945229d41f98d170fd5004e09c8ef7097e02d403587710a3236a2008c4150fbe00640458977035602944dd806f03ce02bc08b898b010627744dc8013018a0bc445a88b9117622f453a885110d224346998469017a163c0998131022200440a684e500721ccc4d786f9136e237c3ef87b108f1053615482350f4217644028e87104200fa099c6ad0d7a1f6c4da876f14f104c620a87df003225dc06180bb0356022c052806f137602bc08b898b010627744dc8013018a22d445e890d017a163c45d886905e205344c1813109ca1ccc2ff86f5112632f44da81ed102504c620a87df003225dc06180bb0356022c052806f137602bc08b898b010627744dc8013018a22d445e890d017a163c2348d3314ea05344c182a9046a1e842ec8cbd1d0e204c4d781ed0bea26d205ec4691a6621d40b485fa80271f7c20a8019014a26ec4bb8117131601bc057808313ba26e404581ab133604cc09889ab0f4a004c2c785910b3602f44da815b116a22e453a885111be35c4154415b8f4a262c0d5842f1cee0be4154897112de25b440f88a1121a21a4088801102b617641f18e8713520da43a9415b95323ab452a86af0561004e0d58833002504c609987df082a146c4cd806f003225dc04580a5137602bc08b898b010627744dc814d130606ac1ba87b104c604c42c785910b36280405e86ad0db22ba44da84b10276) (ReplayFast.packedGroup 6 0x3fa2163c397057e3fdc160427d807a03e43df851b046e260c2e08a47003a06445d881f113363dd463b40a3814600444bb8571152a0004008857112aa26dc008827d135e00440ea89b50f0211441638233072e266c1a6c6e3142a2aea163c21907b607543c084510c3208cc4cd86e3131226ac3d2832707e6226444e88a5122a367c4328379173618fc22c9019058e1a5c0f58c8284fb2e0c4d442338c320bac0f88a9316cd028e008823301460c6413e432d935215c40aa80ef13710c662b08aa8814708cc00089b9192e26a44da89af07b600440ea80a3072e0c644cd82c113560c8e7fe85c118ea0982160c99b06ea1ec44c486411f621b641604319851e40547f482ff93060afe2e08a46814707545a28a3d07b6004405189ab057e07c44cd898907721bb436c8641058316b425842bf972e327c35682479312266a000c0011375090e2568e5e823713dc2b7868b17ae127c252811b1e86303c6e340018002262a047c33f06520882000c08f000219e40b5cdcd0021058e1db8162800305ac07c8011011e00040c1c56f1c0e305a0bac3cd07aa26ac1db8c4b048500060478011157e05ac07c8011082a00041b98bce81e322840708412800312140b58011011e0754078823b136e26d44d789830306266c0008e150ac205d2000c9b5136e060c4cd81d50476260c0088561000226ac0bac247179d00062288da5007a060c3bf81d502ea29d45f985d51cd218640ea800101862c84427810c82eb00f445a88cd12ae35f46968d91093230ac75a84b6800336943cc877f03aa00442f788a314ea2fcc3f58f6b0baa1bfc2a785071b96252405d832d100e000447e888b0bb609ec0ba837c848f2d1c1db805104860d3c20184050aa6280c18080790a2e002427e80650136007c7e2838702bd03c62428011079a0f544d589b7136a26bc0c1899b0ac22d1c1218983075203c2121cc41076e12c427885bf00d6182c30a85e514060a0417f416b8022023c55f808f002205ac33c89770ae21e2a0b5c08f04861e640088233136e25dc4d489b50c32160c4cd816b02df0e5c1d48e15130601440df8f2702c216bc2df828909620024142806908f63f120b5c1d5048e1e6400885ef08563644152814d02de3fc45f9816b12e2228420942a592ae18f44b1424387b626a4119c011170625da111c1971ad906be6b28d60830b333465d8668811f023c4dd40a3864e1e9417a81d5085222d445b88bb1452228c53a891510d233fc1f98b7b164a0de41bd87eb0fda08441f485790146061435d86bd111906165cb873703e6138c26c86f6811f023c4dc40f1833e16a43518dc4811f023c4c5409d86f2075c110408f81e203e404786530022105404e8233030a0dcc155418585ea1e643bf81d5136a1ae40c28cf5085e1bf40cb81a7035e40242ca87c4830b0bd445d88690e6e1dfc45b89151a7e0d1c45c887f0f3233d437e81af0f8a16546ba86f503aa00442f7818511c6230446e887911ce0a946b184e6835f0bd40ea80110bde258c4ae895f117e2214478891710d210bc69f8737032e069c0d7824f00e221dc1218222854b1dfc45a88b7145224541a38d3f1016039419583428487255c4b18a29117e22142178d69032e069c3a8882c8467023c078809d04860e744d583970f32089c17a80f903aa00443ef82a50ce6188c1558feb1306058c33485610de61fac4b8888504661ab466681e701663f22119c79919e9058e028833104660d345018c4b188212c42df806b0dd62d6c0b08163015a0022152c3890676090c1ce89ab0f32089c17a877f0ca6075400885ef1fd6260c4da8cf50de61bd437e82a51aea1f142ca82bf051607cc0c242bf900a239417a89af057e2a6427381970e6e384c21742bf80f6069c01b8755085e1dbc45c8c6d10fe2f32152c2f50efe258c4ae88bf122e10bc69f8197034e01c470f82a4830b1e6417a8cf50dfa1bd43bf81d5007a11441458ca703d6136427182bf0f8a165446e8a991016065c0c242bf92c6257445f88d1085e12540cb896685173e24710409d81e2023c1ed828b13520e5c1ea89ab079a1e6411380110662027435686b9136a19cc6668ae5005a3fac4c180511882312c00484b1051204e403582bf071502761ea89ab0662106c1cb83df07ba0f6c1e68799044e0bd40ea82c1136a19cc7f5898300a2310462584b10dd633345728cfb16b6079c22589af0012027401e8ca709c63e6c71242c187aa26ac198841b074e0e5c1ef83dd07b60f343cc822705ea1dfc32981d5002217bc7f58983056235d43e2858f0b2a08d401b82c1016e02ec061852102c2365450186391faa382c48e42c1806e0bd43bf865303aa0b04107835b01c2041c4278853122a21a469f8cff10290b0601b81d5049e220c5bc8d3c85631dfc4b1895d054a207c48b820f1a7e0d6c11180e110e221dc76f8071006e041a152c77f12c625744af888511e2245c4348d69049e34fc39b8037056220b42d284571dbe201c285852c851700442f781d50ca609b41ea89ab079a1e6411389b513060a2c35686c1199a266c10381ff076e0024144813907160a9415fc2811406058a145c0110f3217bc0ea865304da26d4311867307be0f7417a877f0f8e258c45f828b08610aae2b08ec885171e643bf87c712ba23c44b188851bc22f2c37981af179a19a2136c6b905ea))))) (q (q (q (q (ReplayFast.packedGroup 6 0x89c4c1823d0fbe1e0c4db874f079a1f8c11a89b50ce602cc4d789f7136608a44cd8051076e31040b18c4b06b612c40798b6f001108d61ee83df00021f8c1e6845d06ca0bd43c289a913761e0c3ad87590e9e1ae453f826d0b061cbc20d8947127a0ac440f89151aea1f1431c85950a4234f411a426580021e144d483310f0609941558db11a1626ba155c45d06ca0bd411e872500021e0c4db89bb0eb61d3c4fb803d13660aac4da86b908f7114431c8ca7123a246c48b84e3117e234c49f842f092a1cbc0cb86fd12cd09960008783136e09941aaccaf135d099639280010f0a26a41e6835501c211741b282f5047a1e0c4db89bb13ee00f44d98265055609b44da447981e6401a22ec97700021e1480e439b873610b62cf81a5085a2a1c5d2409d864e1e9404e83f288b329d451486fd042a368a211c3631db500862558020835b06b443a44218f5637e215cc785057103be3c180ee86d71e1c80c40d586d60352201c7ab15ed0fa626284c70fb902463c0809085530d9415443c38dea1c9a010c07300410a363be828c875f3d64481437f8ab62bf2191c7831dc908c633d823085ff0d942e840b38ac602ca17ec3eb194505861db816081a31e0c06842b987ca0ae2050c55d01410be61db8c2685bf0ea454542c18776129a144c78108b10a06267897e81ab159406a42798f062382133c77d1f71098e1e1826284af0cc458f422b8d0a2fda110c6771b71087e1df8f30841b158470341f5899a403a0eacdf10685073e0cf80c10215069e0d382f9085d05ae14082de82b70e9c1788b6902b500fe061803f021d03fe37c8f6305ea046a008c2570e99000600080110d0e05aa062cfc30c95004600889b480c71b8c4c4401180c60042051c9af136e01ae2b78bb68023004400089b70cfa3732031c06b039e004400080ff0c321e04008800103aa15846e68bcf0d1e3c141b48b47137226a44d786f90302266c0eb89ab018a260c2e08f7500c6028a0ebce9f0581074e350862e839f00440008131179d05e650185e50bbe01e425884fd0b7e1852035c06b0022000407fc68d1b9902462288f2b0c7202ec0618d9480d726e428d8ae900d63f6c4da80911376000411e811b01fe0da40e940919376000411e80110236023e4bb89b70ae20dc479c406b8a362ba44da806b137501c62b7866e80d702441ba8001047a07543cc86b9039e0da410680ff074e3fac4d483db00d625c44b4896d117e228451b88691aea1f142ca817905f20ba4047807101ce0d0c19f8769065208844388887118209e441c407180e2099c44582790652075c1a0408f8dea3ab446080e710e2023c1a1417986d226a41ed86b9085e065c0d390090e5d01ae07f89a907b6000410689b70cfa0ea44c183a7072e1ae43cc81d500221fac5f986f30dea1bf42ea81f51aea1f142c785951182231c041806b05f21cac80481790902158410f8c8b135d087e2288ce7091e1da450588cc80d70f6c4db800103aa004421788b711762454434867d0e6e158426a860d140608ac17e82810cd2185c3ba86291fae24b403584b08107065c04141f58baa1bf44d483db000226dc11e81d50022255c4b1895d117e23444788917051210bc395821f006b11445cb84990c723cac01a861d017607d2144c95d122e23c44ab89a907b626dc0ea8011032e069c10f882d08a218e4795861d1dbd03fe10686b90f3207540088b3512ae258c4ae8a75117e23447e587eb17e610a4215872b0baa03fc4db821f935226bc2b78d66841b1ae43cc800100221be430c89a907b632ac4b4896d122a21944348b9b0c722efc39689af089611f426a868f0ade127a0e7c091039e074e1fc8000839f1ae43cc8001047a075432986190236073c7b28fbd084625c44b4896d117e207c48a8a3710ca3d4c31c87c518be079c290820f0419073e1ed841913520cc47b7409180020244098c37112ed02464dd80010022011c0008011136e3ce42b88976808f08f4329811b072e0ea47f58977130615c404881bf1e4e048c0b080470512002208dc6f90d721e6459a8efd0262255c17c82e9145e29d462f87eb03a60f6c10f40ff88a2073c07f8498818b0c9c1ea87a5174222d45148a7512922c940708d54800300044c540a386fe12c2000c0110146343c00880a30ade146c00081831c0e046a000c0010022028c2b7848703aa031417f839706450d3657d86ed1fd10bfe4d5856f090e08da062c51b018908de4dc8681028903163d880c50fae0b0435682eb15d226d44dc81f111d60512062c3b915d226d44dc8c97133603140a2cdb10f15028e0518011000207540a289af157e0c644dc8c97136e08dc1cb82c71fd20dfc57d8ab0846f32e411b82ff1355051605183af135e0044000851b15d226d41f489ab028a3ff41cb80de828b00441f489ab07aa1e9439287bf080614bc4cd8983028a0d32201c3d50f4a114401e81d5002217bc17581f112a621ec43e888310fe285c48a88d3117232143218499084e347c76f86c7034e239c275414588a200f420a8143018237141e2884d109e214c14788a3142e245441e852b0afe051424c876b0be61a5c1bc43e988a21ec415f8983018237144278a17122a149c56f8f2a875f26bc051800103aa09f4008437f8b7a1bb43ee437d9b8a2ddc677427d936a26e464b827d072e0b1c191c9ab0646) (ReplayFast.packedGroup 6 0x6407c804702c6157407a8f0713150656346878a82c7011c0ca8163136d06560d189b91d86262a023c9af003208f411680f9082a011c0bac55d18e1038e7cc8c011d51011e00c803d008e0d943be8799045a1f7c2ae8175130626dc07181f11336065415889b308fa374c4dc81f91aa622dc45c8a3711a20a943e341958a1e16ec54b8e73164e033c00484771bea01443de40e39306006401e83650f32146c3ef8195137205e415889b308fa06ac1288bb113360b9417981f91aa63aa445b88b9146e2144468846d084a3d2424a80e31082115406441f987aa26ac587805118ae28b20bac55d0a1e00f43be814302ea26dc4dc817913663a3c600825a832b1df435c8e211da62cd20bcc56912a905d63be86b904b20a9a023c019045a03e43298485008e03d62ae8c52808f26bc00c822d02ea07ac0f981e70ca612143c1877d01fe1e640fc87df007a15742878a811c1e0ac407080f301ea266c4dc8301032a260c2dd8e73164e002423b8047095a09fc0bc41958a1e15743cc80f9028606544b182ab0f9106560cf8365117e207c76e819484b7067c1b2877d0f323aa45f0810f05e6213c51b825b0f8d05d632984850fbe05d4158c55d0a1e2ca20bac653090a1e0c3be80ff0f3207e430c85690f1e26bc4cd89b9007a2a0470780e1069603cc2ea82b1130616ec0ba8e7317e6112c2a589688563143c1b280f90286067c05982ab8b1e3c2c59380d881671df43cc80b31856112c4b18537103e3b5a12dceb51d961b0c75942238d72096c74982e904450a9631b8494845b006407c81fb054a2ba44d889b5137626bc4d9806d000211442ce81ab011626e43ae87830f0a27c4292868d136e26a470a88f7045a0da41988356854b07ec00c811b0e9e1d6c3ae8265136226d44dd89af131626cc01e84510b3a06ac5b887d111ee23cc47884d7103e287c4848f4903a2199431c8d3301763b9a128c3650efa0e9c3628a4e84630ac44d841fb83ae046c3c189b70ac225520ebc9b102df01b44dc411b800226c2089c6251f39011e0fa847709960ada00cc9770aca011c0fd8047046200644bb407f8ee21ee43dd8b4d0a6500663ef841500fe00644c58565146a2a5419640d5952a26e2023c231008e25da047c5b90a1e2c6a023c9b5177a1f7c20a807f0032011c4dd85b9022628d44d4856513160ab404789b71662255472380d5135d044e1cb82c70fba0d343ec40d585ea0f6c3ef841500322d1445a88bb035e28a44518a7508b221a40eb8cff13560c9c3d283f306f60de43f682110baa15e413d860f0c16222c0e384a90966140a047c4150fbe01fc00c8a35131626a42b280ef1372083454f8a8f02262a0203fc7830f0a26dc06a89a8808f1df43df807f047a0dc479a808f13721e0c08d80471c2901fe20a856513162e0c4d482ad07b601fc4cd816f136e09443448ab884a338541d48983037e034c2dd816082df262c5c189a907b61054156807f133603bc4dc816f041a1df45198565054a2a046158113181908c622e89b0845f143c5478dcd1e0a3a12113c6190eda2db20d7c6bd03e222dc45c88bb122a21fc434805504a2123439b407f85d601fa0d1c77d0f06046a059c77d0c3218fc48c87c8815f1b0c31c406d80021e0c3c289b713523ae400087850f0626dc3ad874f055601b422e8725192e262c05789b3035627dc5398db1135e22dc45c88bb117a158c6438483142e2454428887f10d224340d789b4815f262c0008783136e02cc155845d0e4a373418c827d1b6101b603683d5135501b600087830f0a26a44db8eb908ba000405987b1044e260c1dd8261136606ac3c189b70f0a26a43ef806d05561c9464b898b13ee10bc4d788b7195e158c6438915034626d41a78acf0582266a036c22701661ec422e80f90e4a1f7c1e683db00021e0c4c189a9136e0eec1608331071a0e3c13087f1136602bc03689f7135e08c4657417182e208ba113c227056300043c187850c750aae22e835d02020a2e5e789b2844f089c22e88b71172285c42880010e9e1d743c18cd1131626cc6e280a2844f1174132819f01661c940008c97131610c411383a503ae26ca136c19f054e35cc218426586ca262a11ac6a903c618ba04ec873013908a61b08897039d06be0e884691a6633fc4608871035e18e431f81eb0c6906be22584a3093e00c426a8d29035d089e22e875d0e9e0bd40608cd11c6e23dc3f2870683ff07c414540b380021e0c3c289a9136e02cc0b1ceb91315056e35c871b0b4a0242059c0010f0626dc3c289a913761d3c22e80f9047a0bd41b280b313563f6c1ea8dad0852056c4d988b71172266c2b08a3710fe3ebc1ac86ad136a33340f3820703fe3f246de800881671c94000845d0eb226ec113898306ca0bd411e87df0f0626dc3c289a90e9e03e428d82650452056c4cd82350ce602cc3118105135e11f44fb803d136615840b186690de609b439786ad199a2b940f3844b1f92329424a426d9276251c49f886914ea22fc4688be30fde10bc24b858f0baa06446a84235800211743ac89bb044e260c1b2874f0452056c4cd83b700a209943c189b70f0a26a428d89b50d7208d46d889af0ac6120c6de8cc900121d5402284a51ff6128c27c80970056161a11ac45d06ca0bd43c1875b0e9e00f423d422984ca1c94000878513520cc422e87591376)) (q (ReplayFast.packedGroup 6 0x7c45d54047803203e4023808f015603cc2ae87df01420da477580c7090903ce2ae8bcf06d208ba045c0f9011626ca063c67d0f1502ae118808f9316023c0558047003203e43ef8415023615740e580c701e611f44d78a95137209fc4d940c78aba0dcc06341cb8aba37342dc8e73169e191a08dc08f0156011c00c80f9082a046c4d789ab03962afc80b8b5f072e0dcc19d89b10f4a00f41b280010ebe26cc0d58d531d520df445a88bd114624341bd8d331569072e4d781fb136201b400089f713d505764d8809580da072c000408f9316006407c87df082a057404780950aba2a7c4aa8373090a0ac204ac08f02ba1c940558047003226bc4d981ab012a26ac4d8836506fa0d6204ac9af06ca02541cb82be812b1ec41b28abb0fb21f5c3688095136a26cc06f831d130507d61cc8360812b00f41b289e513c622544d0898503560e941b0408f808e0574392801901f210542b081cb000226c4047809483971e0c598415d803202ac023815d1372072c4d7855d03ea2c2c05b8e31136507d64c3836505ea10bc45e890d136609fc743847d0475072e20289b9007a0d9403682f513ca278c53981ab09be2ea445d8bab1c9e1c54227863710d217642eb8b371d590576023801901f210542b083a704fa02562878a8f1e6e16e458d8b270a6612b45dd84cb03ea130c3ee815d01b2072c1e28007041601d404a826884fb0d944d8827d08090e9e1b280f90fbe10541d382c7057e10164ef806d13c10d661ee839906b10f76297898286c30bac7148952854b16c4258408f8ad2023a0ebc6e11c71023e3d8808e8157011c00c80f90fbe0f541ed89ab054a0d8434381d71b9a143c0558eeb090a188c3158b4b188a3ffa1b0c019008e0f544d582a501f21f7c20a811b0aba02ac1b98bcf018f3b2477d40ab8a1e15743d883311ffe188c24280ab0b72031a08dc7b102361e0c4d889b700da210c4dc42a58f620f6c3ef82a503ae15742878c7f01420da44d441d79352075c4d842a5935e03e415283db079a1f7c20a8361074f1ec42ae850f18fe2a7c3c5837306620ac47ff866109090d8615f83970f6226a44d8833100da26e406f8af9058e196215fc7b113620afc036899b1d3e2aec4dc42bf857e06ac1acc98b136a00f407142bf931626d44d9803d01c60afc0cf8982854b03e41ae808b051508b62ab8a6d0b1905e65c281d10176204a0b7c6c90d6e238a0b2c7b91255038e0f8822c808f011c4dd4093909a0432023c04702de024c34380cd8aba1e2a049c09302de011c00c80f9082a03340b289ab18e20cec2878265073a0f543cc898b135e26cc01e81ab1aa6038c75488b50e9e1d7c4f888a30cea0dec2c98ab481e7143c5408e0f194203cc2c08589164e00246fa8e4482cb03e420a8c710fbe2aa4055c50f0662121421f8a811c1e328405585810f762c9c6b5877a819b15740b740c78a1e2d1c4958558812705bc2b48799008e006420a82a50d0e273473e80cd135638544df89a902ca188c0bc89b900de22d45a28cef08560b8417889830322266c2dd820308d6088466686d7169a14442ef81f90c1a031c049850282cb1e142b4848502ca28a444d88b512d633bc2158bf3130606442ea8ebe82cb2c940708a80819b03341d481651fd503362b48687139a26a43c283db00fe105473e879906b226dc3118179169626e41a688b514ea1fac37987930012144c066434d87b60d321acc5690d0e27344d484151cfa03541abc3db0f3232ac4b888bf069b2d1421582f1033e266c0b2c983076e0592037c78500dd061617a86230ce600f40c28e20854b0a944d5839d07aa05bc2b48047003203e454a89af04ca262c4dc8c97007a1a0421489b7117222ec339862310fe21a47e48185849e079c1078184854b05bc2b48047003203e420a82a5131626a41b98ec51d9226e407789b68697105473e42a582de15a402382a5072e0ea47f5807f13062c5c2dd8a0300a23a8c0b042a5803215a454a82650662262c4dc8c9700fe0a94311850f0ef50a963cc89b7054a0f340f4407f8f721eec535807e854b26bc01e83310ad212144db834b13360a944c1819f054e22e4428887f19bd0d2e3cc86c114fa08ee2ea8e0e82df08c40b741d780021e0c7bc416f83ae011c00c816f13560f541ce89b10f32099451d89b282df0d2c4d880010f0a26a400087830eba1dfc3cc826502de08ec33f89b30b3a06ac51d89b7135e262c7f589830c461b7c0288a4315ca081c22580090a4a11e447b80b7103e2e121a5c9b10f3201b400087e506961e0c3ae877f137219fc1a6841b136e26cc7f5859d1dde1b7c48388ef15c90d360008b7513650d2e3bf8365082e107c4c8859d1509075e0238abf03ad0cb603689b082c7058c29a431f81ae059a18cc3cd07aa0a944d542c18dca1d32152c11d0549011e02389ba856f29d4514884a8557059c0fa8538845b0bac5d84047808e26d2071c1ab01c5011e116801901f2011c2ae898b153e0da478380f482cb01442b485bb03f2144c08e800901ae0804034816102ca2b1c6234047845a006407c8415047a011c0ba42a580a207e213fc2f517222e9c5394047808e0e744d583a9072e08b43ef855d0a1e3fac4c1805103f21e3c12d8405069e154457885ec84b701445168c4318ad09662ff8e23092d07e62dd8a9702c72c9c18f4047845a) (ReplayFast.packedGroup 6 0x262a079c13313520f641eb89ab0f6e105407c89f9079a055c3ce879b02ba26e43ce879b0efe26cc0d5859d192a18044888907117e28dc06b80f282bb1ff43fd87110baa26cc2ce8ef1120e28dc60485eb0f9601e425d8c3c82af04cc4d587b7079a1dfc4d981ab0b3a31bc54240f38f3a1e6c079414d860a1a343a6413393561edc08fc3cd1625046e2b08ef2823304840f88dc3123903ce54c8d5d1af502062c58aa0801b16a4060800d086222dc50b8a3706420532006c5a9018203cc4b1895d103e218c478811102a2149c040800d097a05ca079c5a9018205343e5832111ee207c431811102a2020400684c102e503c656889071ddd03be51b80d10efe1f243e58c090f3612ec40740d18efe034206bc5a512a103463ce8132819f365431f40b38116365431f8ee70c7102b61d489ba812b0e5c4c58feb0d061b7c101830d057a30ec2668746811f3954325408b8b2a360203fc191086101667938160808f0d041a1821d04362f4a00cc171029d0006023825f008e006407c87df082a02540598e5b015a0d2c775847d090600044c8898d07b601641b98d0c80b306ac4cb899513262efc0688923116a24ec4b581a71cee39c426d86bb16390006023801901f2025405987df015a3bac241847d0696000472d850f0ad601fc20a80cf06e63434787849b1ce6171c047805913563ff4045408f93960f6c047405983563f2c02c408f93de272c06b89f280b31f7c4fa841505ea29cc45a88b9117622f45148a7501a221fc43489c913da35a422c88b100f600dc6908b37011e2eac02c86ad134a079c16940cf819e27aa056c0b3008e02543ef80ef015a262a077c119195d02b60238c870032025402380011cb602cc287856b00fe03e43ef80ef136602b44d587a513720bd45398fbf116902b628783311ffe02b42e38eab1402058c35080510de102b619887b1015a18bc003800503c603640248186815b0cc425786a9030e0e4c056833481df0f341ea89ab0f620cc47ff82350719033e4f480ef138902ce023856302b90256000807f008e07ec2b785b91c4e1dc43d687af0a6601b622f84b0800326ec023856300fe006407c87df082a0254000850f09720dcc08c806d1c2a0ea47f5898300a23ed412d8009069e033c803406d882a006407c8047012a099400084b906e601b4643898b008e158c287851b00323d6405989b31aa622d445b88a314ea245451b8c2b0b1e39cc0b1844b136a30ac2c985a10f32011c243801904a23ad44db899b11ba12a430c8f6b00a22314445863f135607cc0e540b38a1e011c2b18fb51d5601fc1e683d513560cc462584b10f7238243bd862d001101b6059806d131502ce643804680db006404a8987082a03e4023826509720dcc7ac89b51306000428780470ac601fc00c87df136619d41e683d513560cc4036847d13663a842d1895712c628bc45f8f09136e1e0c30c865d041e08fc122835b01c202ca036c3310a1e383c65087f1189d00060238563003226c4036800113721e0c3c2868b136603cc4db89a90356167470a83a91fd6120c6de898300a200245ed84a3008a1d54664879081af3e1465485d5125203c42a84095808e158c00c80f903f6060c6438e47012a0ea47f589b9192e26dc4da898306323d9204ec11d02c5025604e81fa80ff011c12f807e811726a44db89b907b60344788407f808e158c00c80f9082a02544d88c8702ea011c06b807f0ac602544d88ec10236006404583970fbe047c4d583d51372354c45a8a751a26121c4db8db106fe32ba08fc50f0032022c02387df06623ffc4ec8397136a3a7c4db89b919d2384c37c8168823701fc4d941198cf60dfa06bc04701ae396c4dc40f3811626c44d989bb16ea000206bc04701ae1a14196856b0f15035e023825f00fe1c940238019072e035c723856b090e36dc07989ab046e262a079c7250fbe03cc0a180ab137626d44c58c9703e20eba079c39701e503fe3cc8bc081e71c944d989bb136a325c4db898305be3d6407f40d780da279c4f289e3131e1e6408c86b906ca2d7205eca37178101fe02380bd03f6011c03f8e47136e343c4da856f003203e437c80f30e4a0e5c0238487003209944c5823713560ee41dd8e9f130605a4709826c80ff07ec023856f072e027403f89b909ee083408f407f872e07ec04e89bb008e006420a807f1e9e01c44d480d7136e0d5c5bf83c881af11942b78b51044208140fe83cb0012144c0fc407f808e0e5c0fd809d0d0a26ec3cc85ef00321054132898b01ae16ec03f89fb04560f1c3ba82af1599035e3928c971316011c23289bb0f320e5c00c841513060f2c15388b514ea046c4db8fbd07be035a08dc46516a20abc57240d7917621a445c887f0df21cbc39a86ad0d7e19440f382a880ff15bc03f84650d0a0e5c2dd856713f6035c0ab80cf0eea1de40048acd03ba0e541e68e4703d226da04ec047013a02f671789b8813b26ec7ac89b50f32011c2b780190e4a2f0408d895712c628a445188bf017a08f403881a313520f6c1a68f5b044602744d540bd8f3226d45e0895d122e258c44888bf0d721c947ac80191316325c1538d7d1b2210a44c183d507be0c6405e899a8397116c31f81eb04f6356208dc04700320d741b28f4f195a264c4cc88f9132e26543be841c8157260c1db899a814300f40fa408f85d6))) (q (q (ReplayFast.packedGroup 6 0x26dc12a89b481a317040688ad681af131c28140d1829a1b4425885e119e21c4439d8a030c21020e4dd81770106024600689b3035628ec21587970f3e22f44d5890d080e3d5a041c177034601ae00689b9010626dc75c898b129a22dc45c88bb142e245451b887f10d2034406b806b030a26d435c8090810726e42f7877f02a622dc45c88bb122a28dc428887f10d2034406b8eaf1182238c47381171316325c04189af1a1e26d435c86190f9618e439b85211a7a139a041c03d1aca093c0bc82170105045e75e8071136a045c4d7415393721dfc006842b0852065c64b81531d7a01c44ae89b5135e245c08b41a3841a061a0cdc67907221e320c3cbcf0ac2178c63285550ee20d3c5894177830205da0c1c9550cf21c3433686690a8231ca0c0c41501f22f3c701837282f71e2c3c7868f06e505de4d480ef136505d6345878c82e71af40ff417192aa19e43868f7717e105765b68dfd1951046e3db8b131b9a15842f1811b081610243fc8663054503be00680010356167451d842b0eca1d643ce88b5116e22f451480ef121a0d0c4808ef101ce17720a9c0d701a23572006c001001a26f2052c6ed15ad019e2b18c7909421c742a681e08033019c0a980a4801b042c000800d173200641cb83cd0271055e317877a829b1b842e48ad680d701ac4d741379f6604da09cc7fb0fb216147d88137982a1f5a078c6a705ae1c7200cc3cd000200345cc8b1301e226cc09b81ab079e26a41e88f330ffa1bcc2ea8139130603042cf8a77122222fc40f886312fa006209cc725035600045cc81391316325c6488f09135e22ec45e8c8710d224344da81690bf63dd47b041399d7a0da472989b50ea626dc26f8181138e3dd45304137879a00045cc8b1313660f3c4d48375082a26e442b87fd0ff617a438584b109ea1b840398e5b029a3ecc56b89af131617244c183c5063a14fc01f41338a1214a200cc019039d047e0f8824a801b00344dd40f3962626ca078c0f3001a03c44d583cd001a26ec58989b30ffa17542f4811f07763a7c4c1819b19d1047e7d987d7184612c2079c3cd001a03cc08f89b9001a03c41e689ab1cb61ff43fd8ec3137626cc4d785e90e16262c01e84b11f661b8456c83bb1d3e260c1758b89063a214c4da88190cfe357c328411f93720f3400680f301e210544d58e5b0ffa1fec2f485eb0e221c2c07c89bb136626bc25880791f661b8427a83bb029a260c4c58373063a2d7c4da40f3962603c63d587b713a1003600089bd0f7e00343db8fdb0f661ed43cb811f01e60cec3bf89b3135612c40d5859d07a20f4c2598a850f92258c4ae8961117e207c478890d06ee1804078810b81f204ca078c1ab000210c40448831103a3e6c48088e50216043c2ee80c31b4a12342748dad14a9019e033830b07ea131c47d403f89ea0c4c160400d81f204cc08f89b30b3a06ac079833b0efe05744dc800d073a1e7c1e883d31b5a1f244b1895d12c222fc40f88f1121a3c244be83771e422e947cd8823007e2e52006c11f02ba26e44d9859d035603cc3df83cd13560cc4006839707523fac487838f18862c5c6268983027604dc09c84b100f200240788eef0c022e942ea84d5135e2004231804518f21c72078c3a9130626ac1e68331072e0e3c09b87bf1fd62c5c03c807b0276310c25884b300ca04e4626800903560cec0008911120e242c40f886902ae0fbc1658171016e02944c58cbf135e13bc231804501e102960328043014905c63bf859d142e0ddc5ca8d011e3a03ac3588b0682af3fac4d583cd06620e5c1c78137162e01e40328139189a002409d8c43096205dc0ab810f016e00c4052898b007a26bc277846301e3008401740a5861608040528b7c801b047c0ae89b9136616740d580f3079a000407885d502f620040068431116e28dc07780d116a903c62ce81ab1de203c44888907016e030445f8a3713063c2467487cb08f20b8464b899b01561ab41fa88b282bb047c4d9859d035603cc3bf83cd0ffa1fec42b85d50bd217ac38584b102ba0e743cf8a8482bb13d41e680f30ff61c344db807b0de61ff42ea811f13660cec3df89ab066205741cb83a91fd6243c1c7898300a21b944c08139004200220aecef1120e28dc488881f117e2414517859d03561dfc0008f09150a3d143e582c30ec21ab41f7814d02ee262c08782450cb5055e0b68282823f03cc1e6802b023d04ce081826480571efc1cb83a91c2a3fac48789830f6e0cc458b8755188601440328e091896280c25880090b7e13cc0b0802b003e134c150809a823f1dfc1e680f9023e1dc43cb81330e4a178c6e68e0318ca1ffc64b86630de612146ef8d0f071104ce3b889b9041a3192006c9b9079a0b0c178800d066226e41788c97133602ac1b48bb3162e310c38e40f381e60f3c4d440f3879a26ac3db813313520f5c1ec80f30832106c4d9859d02ae1e6c3ce87c102ba26e464a86011bba242a0aec7fd0ff61c2c38885e90bd612c403c84b31879055e3df8feb0752260c3db8397189a38240048069136626a40ab89b90b3a1edc3bf87fd0ff617547788907146e1f1435686b9136a081c15e82bb199a0b44142871c82af1efc7f583a9130601a42ce83970efe1ff43fd85d50de61c2c388870d1de226dc4828907145e28dc2f485eb0f8a12c403c82c90d5a13d44da814d06d6) (ReplayFast.packedGroup 6 0x1b64009401980160064008802100573ff44d5402184be00045cc8011072e0b1c4d989af13060e944cd8abb156226e44ce89b48033097c0058001173200441cb87d90b6a1f5c6a3800b00220e5c0008b9900271f642da826101be26cc09b89af133626e40d584df05e23942005c9bb00223f6c3db80ad1fd6004c1cb800d1372260c028800b0662101c58b875504ae00ac6208e0918960e3c4d984b1001200644c58cd9135e13bc231804500cd002e4dc800d082a03e44d4800b047a0bd41b98181136606ac66c8fc7135e22d445c8a29145e214443f81d1004232bc4db400b8022262c4d489b91fb6146c07c811b1366002c12f89ae801700342ce81ad035600444c580ad13061dfc7f5828f1fb60e5c07c84df174a24144888907121228a445f881f142e24544688fc705c20ba4005833f021e083c018803f136a1ae401a403f8d0e2ada005ca3709be1674028877f01c2039c4088835105a23240058481007e00241fa86ad1e3a1f1407e879b0f3a124422688e2807f285c2ce9007007e02dc1018b8d1369002e2ce80510f0e3a5c4da8203007e00240058df1008d00fe3db8e09200e2c5405b89410d5a3c72010c2f5043228ac2098fe5049e0ca401b8e2c802726ec0088fdb0f6e02b47f58397130601440098331080e243c3aa8c4118963824258800909ea1b94010898080271dfc20a80f9135206044d9859d0026262c1b9878d02ea2d7c33c89af136a26dc038803d08a2108c05d80c311ae23dc48e849909ae02ca009c68d0f1600447f5830d1fb6097c009870d161e3d9c7d384b0802700447f5830d13523f6c056898300a21edc1cb80f9090a004c19c8009040201a41fa8f1905661b4c1c184b10ffa160405140138a36004411e8095136a26bc2288feb061a26cc7ed80ad130601443db8725072e105407c807d162a01ec032803f08e6024405080b70086004c00440438086080401740a199ca2e52048c9b5136e18643c3823d00223fac7ed80ad130601441478397001a03e407080e70122149c29280b70a0e401c3bd800903a60fd2048c8ed11ee28bc45f8fc71e3e0bea03ec7b70ffa0e3429d828502ad004e0098517180a055a038c59d0356003417f8b85109a213c5148a1717b2149c2298e568023000400889bc80d7384c214401182160044038807d00d602440508563190e167c060819f0a362ba409388b7117a285c66885071bfd049e0cf800d02f102862cf819f001a02840bc40918b3e067c1b48e9d0122028645e890d09f626e2048c19f001a10aa035c06b136501f6008806b00e2067c0068ec31cb626cc04889bb00fa109c45c885102f501f62cf8e5b0182067c0508861142e054429389af131601f400a84bd08a20bac172805f136a266c4138a1b024d028672d89af109e37144c54011802201ac0008071033e003420a80f901422e6408b81391366167c4dc842b0ba622f209cc67912aa060c3868c9302e2094c7b38f6d1f4e18a42584011802201ac038841501f2045c4d989af0b3e067c00689b9027e2e92077ca2908250346544842a802301ac038841501f2396c008837316be26bc4c589b3063a26d2008c0011cb602845cc868d144e08f4242806b0e4a01c4060819f0286003428d89af136e26a44d987870b3e034400889b50c322e4c47688f711e628bc45f881f10c6287c21381cf022205445cd8f1f01ce00e414b82fa8023386c00885cc81a300342f4851501de155c3ab80d080231b6c56c84c500221942077c5e90a2a04e42ab8cd101c205ca050c06b135226cc07789ba80d702840c0806b030e178c0bb406b830202840c2806b13750616106819a82f7262c6e289ae8143146c0c0817b030a063c6878ae9000215bc3c7878b00e203040cf800d030e178c24e860b0b1e02844dd8b9916260d3c5f385070a5223dc64b8a1c831f12140c3418583020da45e7417b834606020bccc97084d05de6e6866319e102862d4842b0142209445b41279356049c40e417394b2073a0a9c079081e1c643fd414d945228bc78a4139801a141c3b5855701a3038411440a1844a10aa038c10b00e1020e1dd8407027101c64c1800101062e640068071136606ac06880a1085622dc45d88bd122a21a448681530b1e16d42fd85d50ff2053409b415380e226cc06880a1001a06ac21588bb10d222dc48a89830002020c5cc87d9029b3dd40a689b51d7a321c4c58c91135d05363d389af04be32644c5895b1b6102860688071136606ac4c18083001a26e40a68ec307ba037c4c583bb05d626ac21388bd121a054c2c785b5096236642ea85f909aa396c5a489af0cfe02844da415393723b0c4c5800d15ae352c05085f081a301c44d981ab130600040418b99001a105407c80d1085622ec45e8869121a054c2c78ba5022e26ba0a9c1ab082a03e43ec8ad71eea1ab41788117135e137c39986f31ca1045e2b1817a81a3020c4c189b9029a01c40008b99082a037c1dd80d10b6a1f4c258870b1b321fec0c78a1308220b3c72d85010e91034600089b9173203e456b86d109623d9c38687390f163a04051c5150bd208b2038c983010606040008fad1eea03444dc82f1001a10a40008fad1eea03444dc82f10b822b5c35688b71176245443480711316045c67189b502e6256c05141178b8217847a38cf1081a1bcc5018cb70e6101c675c8ebd00e2)) (q (ReplayFast.packedGroup 6 0x266c4c58f7b13060794324878d09920dbc3ee843b0039079600089ad135e19fc11589b905de0794165c28712ed079637c8001135a07944d483671a220a2a104ce410ede0b2a001c003000e0822137cf711745094e0d9816683cb0c9c1f2821906c631f205acb99000202d406dc2c7135902d63d889ab173200041ca87af0f5a1e5c3b887730ede079467184b1135a262c7bd864f0c96094c23084c908de19fc4d78b810fba26e44cd839705de0a1c4d4898b04320c9c4bb80db141e07dc05a887a83cb2e6400083950f5e1eb43b789b119c612c44d6898b1ef6193c325867f0d0a08ac1b38e05130613244dc89af17021be44cd82ef05163444092c56512ed02d64518a29164a0f941f980e106f60de4107812504de079405a8008872b2bec2e187ad0f5e2d3405043938a1e37ea04bc371012e0da212ac2ff0fb108ce122874a81671df4059413986c604e2113c787044d0836106825483db0d7c119411d86be04720e7c785039d06b60f681ac83eb0d940fa41718f0a05c20e5c785039503f63be80fc839b17bc0e643918bde17321c6c5ef0b950e262f78500870717bc27f437f8bde17b21bec5ef0b9d0dd630989b286e3183c4d943698c1626ca1b0c6151365071e0e389b2839307244d941b5836a26ca0dbc1b7136506e60dc89b286b7177c4d943598b5a26ca1abc5ab13650d5627989b2869b13f44d9434b89f226ca19ac60513650cce2f289b28663179c4d9432d8bc226ca190c5e313650c7e27889b2863316dc4d9430f8b7e26ca186c5bd13650c2e2dd89b2837f06fc4d941c3838626ca183c5c113650c1630189b285ff16e44d942838ae226ca0e2c1c5136509ee1838fa90365096e36c8282813b014404e406f87ca01ba06cc27b04b50016003800501b10b361d882cc83b708741158cd503b50bee7aa81e0859b0cc420380ce855f153c3ff821b04490956157821d04aa192c1668d5685d321f448a8120855f083410e82ae85bf0d7c4a642d786c63a0a169c363064e253c6eb419d83e2327a0c5c111021a06745e9417f81ee062c0bf844485a31b5456b42cf89c6259a165c4610d0a1922164c36d07f10b1e1b68eba823b08645b68aa31c01011e08e804685832e947118b90807300e45ee42bf88860b340bf8b5283bf001400381de85270934149824e85770874115864c856f11fc69842b38aba046e5fc855280a716743bf84510d72014c3b1876702350ac63298cc081e3194c07840cf8ca6033a0c7c18f136d01f603e89b6855f33744db42a98ca632720a9c153136d031e06389b680df01bc4db42a792aa26da151cbb7136d0a8679c89b6852f210c4db41db83b626da082c105136d0a462be89b6850b324c4db42839bda26da140cc2f136d09fe329833284fb2b944db427b872226da025c04b136d09b679289b684d32c3c4db42658ca63972130c6531b65097e3298e8084b72fc44db4257975e26da121c6530485095661989b684a733344db4251926a26da125ccb1136d091638789b6846f1c644db42358e2626da118c709136d08be3298690845b198c4db422b8ce626da114c6530e39089638689b68447194c31742218c5226da10ec623136d086e3298484841b19c44db420b8cf226da103ca8d136d014e22887810b3a1c6c0298524840b0fdc3db87fa826716540994203807a2d8a100c3bf1a9107fe4b38b9083fb0dc475d41fb9e2e2e920fcc36719d507d617a8f0883d31ec41da87d883c70a3c1ba83b90c8107865798fba83b319fc66a41d38a1e157c29a41d18f3a164c3e241cf87d611620e5c7a5153506b630e821104e607620d3c917033d068e5e3807900ca3a94187406980d20c7a0cfc77d0d7218e20cdc96704323e6a0cbc2e705ee20c2076c51701da154a0c3c77d030e04820c7c6790e1a3c920c3c6c519f106161df8aba83071eac3ec41818f661c5a0bdc9bb0746260a0bcc6c7053a12f402a403b807605de17b824e82e70f9415b41718f4a361a0b6c5a90f8a258406088f50a4d058e0d085f882af1864228878115262d8a09fc0390352043a01ac67f006a2a5209cc32707c624ca006cb210f02245450b829f190a02ec0064137818623fa093c0f50aba2554242411f9a86104a08dcbc50f89045e17b82e7153103f63cd86b30f89033e3db838d01e21fea01fc1ab007d013e1da8fdc80871dfc362804e8057010c015406180060fdc57980611fe502862ae8e72812b0bbc08f4091945e28a437c821914a5020e1e78d8880fb1ecc732407182da376a033c4f50dba1d32023c33100a20edc62081630b8a2d62018c98b0027004c0218030808b199c4db404386d22a7a01fc4df185a3942015c25f005500d637387df0db6008477c8530806303e412f8013005715743c586871e0a03d2010c7ab1a9d00661488378802726c4005c001137a042c005401194962902006c59b0b221484067400b8016004c01580108017004c000800b173200441cb87d70fb23ecc00c800d0a36105407c898b13060b1c1d285cd1366266c2c0858515761fe42048407137232741b98cd906a9004e0058001173200441cb87d90b6a09840a187d70b1e3ecc00c800d002626ac1cc8281134606ac01882f5085e22f448685fb0baa0082018cd47073e1b444d34021826e1fe2009c011072e002c0008b9901061f642da87d71f66105407c84b1022e) (ReplayFast.packedGroup 6 0x26b40008b99005e2b144bb800b136226bc5c389b50f1e26f457f89b9009a262c4ac8bef0ff226ac0a284b1065a160453280490066060c1118f750009051656c811d8b8639ca017c9af010226b400089bd009a262c57f89b9192e26a4156802f13762e645c389b5028a26ac19383cf0106047444e8a2903e2219445a899b06d61bcc3fc81e31a8e05ec3eb41e38b02060c0bdc397085105164d78081135a00044de8aff137200bc4dd8b87136a01345cc89a913160ab464b80cf02f61bcc0a2417b9e661fe41e68c8113363a7c4c481e31f661b640bd40cf8d5a1af4123402f935e02044d6804d0e4a325c4d7802f019d05862d18260805f02044d689a9135e01344c586b9028a1bcc017404d8d1e004c0988790805f1e2c4d7868f010226b400089bd1352262c1ce89ab0f6e1ae43be82ad17be079c10c811913361efc4d7878f0ff61fe40ac8373079a2c5402682790752260c0d880cb00ca01440048f27005e058423384630b020e34190427986be0b7c3b280bd817a22da130c1a51bd505ee2c084b082b310243fd86f3046e051648f836a810326bc57f808081d737c46a04081935e0204067cb871369025610c8787068a104c19483eb07da35046f38ee081031e3c1b6898b1372051470289a904320dbc4bb835d0c3202044dd80eb122a033c4de8b9901fa266c04a8df310f61d5c71940fd877e08047d987d904c212c2067c63104321be413c8929145e207c450888512763a0c1a880951356266c74f87b103d208047d88f01096216d41ac85b1130626c457481a101821cbc69f82e70b4d02064dc878f06da262c0a2835d1c0a26a43be8df313361ae430c878706de25dc07e89b101d6245451b8639089605ec4d583b113721ae43be8219010226f4744858f1ce5020608f83f70ffa1fec06780f10ef20ce41c58159010105ee51b879f064e20ec2838a510a65047e3df87710f2e1edc3d985331356163c62b817b0f9903ae30c82190f0e2264490887d037a09e44fe803706a203ac4de40fd93721e3c1b6898b028a0d7470289a90efa37cc30c82190f0e0dbc4bb89af05f23a2407e89bd1132248443e81bd13fa00dc1a880eb823e03ac3db813913550be61fc82f91379047e30c82190f0e2264490887d06d627f401b83510de603ac08f42f99336163c2ce85a905f2260c6df807500ee071461040fd8efa1ae448a8a37142e0ddc3e2879d01f90fe610c8aab05e1010e3cc859d03e2010a084c03d063a068406087cf141e23dc6bb881f02110fd619d898b141e0a2418e899b148a260a007c78704320c9c4ab8a29068a03844b0890d04be003c3b885570baa3ca21f7c77f1e99003e10c83270f0e255c4b1895d145228bc44288f116f60d146f180370ece18845e9855d001e2f644d843e3820201ba1efc36d0c0d0ad628382b487bb3df452d43db8a4a142c2848a108387145c10441b5836a070a1ecc1b706c1028605089b085b31eb416c40a181420f044d640a1935a0f642e38e430fba2bdc3d686f1099602821ecc5c715f10f56271873687a710043fe43d18b462f0a1bcc3190a650be6171837106c20cc417c418983120de2185cf7d06150cde31383370ef50f2e12a87dd0ee21eb43f08532815f232424040178ece142c05780b2801f003c00b824c8793071422443c7843229ba15fc2bf08810bce7be8e7285870b0c01e82f300e20fba110c2211f810ee6115827c875f2a7c2ae850f06ce3bfa066c20b01990e4e2cf80c113850c2e0e2830b1ce60e4c2618360874f0db45f243a58a1e0cca1a9c1a517490bc610c86b90f3209e47448a2f1246163c49d896b05e10b6e1fe87fd0ffe1dcc3d9822905b60d4a1d1c5b10f5e144458d436585fe2c6a1a5cb271c1a14d218ac79f1bbd071e30c8314836f071c0db807885f30d2c03c41bb86960d82065c7b7076e032c7048b150812102c0dd82f88683352c3eb42b786ca00f417a84df128e251445f881f110a243453984311e92043c6b480711b26051c064428986c607c40908b9d040503ae073881117a6232415b40c9813e03ac422883f019107566f881d506820394108880681fb03f469f87c50ec218e4144845714210e7e04d807886a307cc5c7417784560d4201bc03702ed0e6617f87d481471ed460880a286670c8466d854e865f1c2c6cc833106fd0bc637c8d070e5a09ce2ea84d506d1070e0e1807884e31924261874282d328940fb412f83720ccc1ba40e38df23794665403386ca07c41cc82f10d7a06ac78480e3116a22dc45d81af006e00cc451888f122a21a414d817900aa05a4139827704e2200c22d86f3065e230c7998805103a0f343d4812f06f504a6094812d14210e761ce8327079e0d7e1af8bb912990ad6190854e811b112415e82b5011a2b9a1cac2f5129a1ae471a437f86021d22171c1b9039201e2134c3d7153107be10c803d040607dc4b981ef05c63752118cc3f071107e61de81f883bb0864193836304062a8c1a04113843a08c40898b410d9e1ee435582690006077479d43798b160dfa168cca5172108263d9892a83cb08d43fc40b58dce0bfc1688369065a12c200ecb990002036c1ca89b1173200044d6801d077e405c7208b8117322bec4c589b904123dec18689af13060a1c4bb810100b900763d889ab1732000472080b503ce0e543d787ad0ede1efc2588209135a)))) (q (q (q (ReplayFast.packedGroup 6 0x1e3c4c5835d06de26b402889bb1eb201644d58fdb0f3e0c9c1e78083044e226428388a5146e0abc190837b0a3e10942bd80a70a19016610c89bb017a266c30c87b70ff61ff437987390e7a1c44385873f0baa0dac4948921124e221448a890d00be3134079807d00da260c0d8805880db02b4036407d8b1e161425884d1057a079c126863f091a17da02fc7b70ff61bcc1b58219137602f44cd839701560edc02f83d900db248451b8929117e168c3668ec71c2e1f2c75a8ecb07ae3e5a02fc7fb0de60dac4908a37125222fc4dd8585096212cc02f89b106321b347638e171d6a3b2c134405f8a360df407940518f1e0d744de819513161e2c00289b5054e3ccc5cc86f30e721c2c1b587d715ae24a42c288a10962020c2e189ab13622ba474f845103d900be0268005136a26e402089a901f2121c4de878b0f1e0d741b78131135a262c1178c97050201444dd8f590d722dac4d587b702b21fec3fe86f30e5e24f451b802f036e0cc4196807909620d541b0858f061e1f2c1d48982805f26ec35c805309be00bc4d8805f13063fac62b809c80a326f414080f90f1e04c44c5836f135a0d740028f3317321bcc11b87fd0baa014426f8cbf128e251445f890d00d728340c1806b072e0f3c21889ab034a291c4c14051836e0cc4196807909620d541868360808303e44da8005090e0f3402089bb009a26f43c58b990f1e0d741b78131135a262c02889b9045e325c036828f00fa020456b8183014a284c1e281bf01ae0d82052cb150642025a040c30d06b212c411a83210ff101f60f8828f047201ac0d789b10852171c7fc406d937226b43c7835d079a26d4002899b00da137c035858f00fa02044d58fb3019e096c5ab84b1128a16d44868353130501ae56b81830d5a0e5c0358b5680fb266c03e84df0b1e02043eb86ad0db22d5c25889470b6a22fc7fe842881030e5c7ba8429130622f40d2890d0bfa393438a407d84c61bb44c18ad70736170c4d8406d93360014243806d142601f4040830d0149020628184b1065a0d641b4407d8db208d412887f905aa0cc4208406d93363a7c12d8fb30fb20d64258405181f21e3c098898b06de26b41ae83cd1352001424382a700a207c44cd842100c61b8c1cb8f751356284c56b8983010601f444e8a29034a219445a842706d60b8437982310e91014600283cd0f1e0d741b789ad01f204c44c582a7090e086c0288b6316ce0bac4cd842100c61b8c7ba89ab15ae260c19380830b1e01f40ae8899113e0a7c0d2848b121a26c411d85f880a3121c10d887b10fa28a448a8413038e038454089b0809b00040264041808201364d6836f0f1d01067ac83cd135226d40028487082a00044de8041009a26e415381950f1e1e2c10d898b055a086402880bd133601f4036834d162a26ac3cf8327056a089a036c36900da0cc43fb832d09621b941bf407d810201f205ec2eb0231020639e831f066a1fe46cc8a0480fb01b403e83310b021fdc1808c3f096101f6243821b06ea04542aa406d8da60cba028c001137a0f3403686ad0d8a266c03e858f168626ac58a8313017a1b34215898301560644028806514123c9c0af407d80da1b144cd8001137a0f3403e8b431356102458a808113061b3405ec8b5116e28a451b85b2810301441db81b100ca3c9c0b3407d8b3a168c03e89b080db00044de89d3136201b42c785a300fb260c06981d280db0f345a187cb1356255c4b1895d162a28a451788bf122e01ec5b6836b1c2e10a459d8d3f06560b1441681f3100d01364d486b9009a1e3a02fc725082a26a41568c97179101363928001137a0f3407c800506ba04c44c58c9705be2dac45b88bb135628dc43484090f962d5c39b858f036e13541b04041800226f43df83cd01f226d40028487072e38541d48feb0f6e102458a840b13060144065806503623c9c004815f02ce010459f8387070a04ec091835d0262262c7e689b9009a1e2c1878321045e0794258404d81c226a402984df05ea1ae44d8873718ae143c49d80ef00f900164d78005054500be0568160800b00bc4d78081135a00044de8aff137201344c58b87158a26d44bb800b136200144dd805f0ee21edc3d987b5135601b42588dab06f1017e04089af135a00044de8aff1372013464b802f0f1e0d745c389b5000a26ec02486b91eb22b144bb800b1362262c3fd86f30e5e251c49e88bf122a24bc09089831336011c4d589cf062901264d68001137a0f3420389ab139e1e7c05e842880671fe43fe86f3079a101c4e78394800b02044d68001005e2b144bb800b13621e3c4de8b99000a00cc3fc87fd0d4a0d242878e2a806700143498081135a00040178ac512ee002c4d78b87136a1e3c1ae878b137a01344c58aff1372175402483cd069210342078407069e01ec4d5805f15ae060c36c899b143200cc0da81ba80bf175404089ad00022e6400589b1135e26f40268aff192e26e44c5858f05fe171c0d5803313063ff4214850f0aa622dc45c88bd0ef6126c430887f121a37bc6b485fd016e136c0a78151025a33b402f4049800a02044d68001173200bc5628977001626c44d789bd009a262c57f89b91e661a7c3eb8ad707320e5c2c781ab151207d2002c081135a00045cc802f158a25dc00589b1135e26f457f800504520b743fe85e900da047425840058102) (ReplayFast.packedGroup 6 0xbc01089b500620d744bb803d06ce26a4144899b0622049c05189b1063a055c4c18dbf03ce001c3d980728043013454a802f12ee1e3c0ca8021131501360338b5f136a02a44d7807500b625dc0268cda80eb3d342b28977017202a44d78067014226b41428b5f136a336c3c68a270b3a262c05f8447088202f41cb807500ee3d540e687970286061c6df40bf91b21cfc7e740bd9316111c1fa81b31352260c13f8773021102e60928f4d014226b41fe89a915e60c6c1ff806716be02a44d78285136a336c51383f4815305d4033c067014f26b4050c55d0aca26c4005897680cf31841b3898b19b602844da8067044a08347b3886680cf31844c5836f12ee0d9c4d48cdb004215744d8859d0efe02844da8c87135e1e241ae825f0f0e086403380a90dba1b3c0538a07096226ac2f48abc8153112c10c8787135e00f44d880a913560c9c05582fb0ede1dc4325808f03ce09c410187f510f6155c5148c1e81571e1c18d8f2f0e9a1bcc26a87d109321d9c1e388cc81531edc1fb82051f521ff438581e10bd23edc2584067968202a44d587b707ee3ea43fe81e10bd20c6c03384b081532d0410c8787064e029c32486510c2e1dbc0f382031c6621ea053c3270f3e1ab436e86df09620e843da85e90f9a1ff44ab83cd1c21028663d8789047a028411280d90a823d9c6cc87ff096210d47d340a186de25dc01e802106ce26a41ae82891336157418889b102ae0c740f389831b7e001c3d987b500e73e54258400784f63d540d981e100e601940d1800703be0502018ccdb12ee02844c58031074e26b2050c005054e25dc050800b135a0d9c4d48289014a0c444cd40a586ce0014243821b06660c843b885170ffa1554219817e8143001424389b1054e086c1d2409d865a0d5c04b840f0ff9020617480e8804326ec3d580210c62020404e89b11efa3b041cc83a303ad02764dd802101021eac1ae800b135a06141b3899b135207c466d8005054e00f40ab4081809a00d64d78563000900863d58725136a352c33f8a95006a2d8401089b1001626b4219843907821ff42c2874d060a13141c8405b80b626d42b28a9480b718c42b2802e809b26ec3d5805b131600f402689b1001626b40c2899b03e200344678c5508fa063c03ec1c7123623d43e789830782037a02dcc6100ab004c4d6404d81f226ec3d584870c62033410d8055009a170c5f64055890e15741d1404d89621c2c3fd855d153e335c09340419316042c00581ab1372325c15b803e802b18c44dd8487002a26b40008b99008225dc00589b11efa143c1b24041850600ba00accdb082a18c44dd802f1c0a25dc4d4804d05fe07a44d58055002a01044c5405585fe0efc5c086ed15f6095200ac363007a0c9c17f851b0c621c944cd80a107961af417781f113060e5c4a9887b10fa28a445181ad111e24544a7817900b60a6c14e8acf00aa09dc00a844b02522f4c29985390272141c05b882e809b18c401789771c0a26ec4d8807d013a060c3ec87dd137a2bec02686ed1316283c040899a813b26ec4d88631005e25dc70283bf133601044c58a0f010300f41778f8a80fb18c4017897708a226ec2c7830706b20c344c18afb0962030478082010a4e266c4798a1f17360674063898a80b30dc41b4809708760fa4281405193360efc4d586410f620d641868201096100de0178977000a01344c5803d000226b47028a0f136a26a43c282f10d7200dc028807d17e6175402c407d8d7225c44b4896d11422454434819f00aa1da47f281f31ade08fc1ea40598f323d6400089ad12ee121c02c89b102da260c0e2837106ea163c26a8db480b31e647ac8785000226b4287830b0aa20d2c2c7835706321f142588957145205cc6018221135501464da86b905e21e647ac8785089611444d8850f05e6163c1ab83190f8a12c44ab8a2914ea0c9201bc051136a1ae44d487991eb200044d6897707ca26ac0368059109e28dc3e2858f006e112c22882f3136100de4da8977006e01b601e81f308aa099c48e891b110a234c6b4872b0931016637e89b50d721e647ac8977007a26a44d6848700b2112c22889b10a1e0c2c17985371306163c05b87c512ba245c69f818a80b326b401bc3cd0dfa1bcc4da86b90f323d644d4878512ee016446688d7119e23445148885122a28dc49f8d3f033e01543e280370ed207c42c783451336083c11f873709aa04bc1b08bc702d60b8a02cc9a907da1bd437e89b50d720bc43cc8f5912ee00f424380591362314c185847d1306124c27184d90e56350454c8df10b321f144b1895d110a245c127819f144628843b380b9025602a202cc03d18aa0b3c24c4051936a1ae43cc8f5913521e1400089ad12ee0144478891700b20f944d5806d136211440458347002e056a036c9b512ee26a43c28f590d72014443f89171a7e01641f58037079a2344428803d090e314c287830b08fa260c0368107016e02e405f8537100e112c6a084e3092501b63cc819100be1cbc6f0893d02920fea02fc2e105de11141d8899a806f0cf401b835117a5016635c878500a221443cc803d0fd625a44b68a3710d203fc3e2872d0b1e13541b08191038a260c0a5811080a31e644ae893f12d61f1439687e90b1e09ca026c001135a01061b6878e805f2b1402089a9136a0014243802f054e01344de878b032a)) (q (ReplayFast.packedGroup 6 0x6cc1cf40219c0a028c2878a81056603d41d780b104122d32009c00f000a002c00d878f06da262c01e835d0f1638144d480071372137c243847d04362e440aa822d11ae233c46889b51ece207c48a8a37127e35e400987ab0f6626ec25880531eb21ae402084b31362074439682f705ce047c54c844b0d31004e1ae803d08fa2e4446b881f040a26ac468893f1212233c48a89b5090e137c3fd87f915e610cc2ea854700f6007c4d8802113763d643cf86b9008234fc74a83d10e5a0b9c2c7898300da2f4c009402188062c6c4c1858f02c5007e01e8053033a26ec4cd82010055006e005832100361ff4579800f03920dd404c8097098a0ff43fc80f90f161e3c052822d046a028c258401b8642003c002848700161dc43d987b50f161e3c19984b1043608b43ff8af3086e0d541ba4013821a043c05b81910555003e66d800f18f500461e081831f661614258400f8016001c4dc801305c2006c4da82c713160bbc17b82e71336087c4dd8021130636fc0fc89d71352283c3c48011003e0fbc02287290aba08144d889ab0b3a1e7c00787c4803f004400580211306004c17080071372006c4da82c713160bbc6df89d70f12266c0fc821d04da05dc2a08f67018a36343ff4011801600844c1801305c2001c4dc801b136a0b1c4c582ef1b7e275c3c4899b03f2283c4d4821f13760b9c17b848701f21bcc0228237046a06cc2228c2515e6100400880650dd60e0c04d8057003e0182022c98b007a137c3c3821907de15744d8859d008a12643e888cd0ece29ba022c44b08a600cc43d893b04060634396403384321e1c5148a2f14be294c3108bd28043001c4dc801b136a002c00982c713160bbc4cd821f137600f426f81a107a2168c488890712120b0440f8a3711a211f424c844b004215744d88d9d171226ac1668a0e80430b1c019401b80260b8400580071372137c24380f90c62006c164898b007a0bbc4cd80210de608dc11a802b136201144c1804713761eac1df87d91f660a92023c6b907a2334c396404588060ef462b81b3088a01a46128af30802015c008806518a21bba015c99b00a60e4c4dd89831b7e1eac1318e3b0fb1008600389b90026002c00d82c913160bbc4cd803d0aba3d9c4d88053072626ec4c187ab0402098c258401b80263d3400580071372014c01089bb12361eac07e88f513361f3c177898313160f041ef40138016001c4dc84df01f2004c4c582c70592040c4da8619005601044dd87ab0aba3c044d88ae90e6211445cd86f319ce244c00d87fb040a195c32a8a2913520f3439089aa8057002c16389b50592001c4dc80f9127a2454010802b136100860298b9b13761eac78040138042004c4da803d000e26e400584df008226ec3d58f010aba26c41c98451130612641e088cf0fb2285c48a8ff480831ae45ab4021802626d401e80071372137c7bf4013807a001c4dc823d09be002c010893f11a22e4424c847d0896004c019c1db0575004e00389b900422514486893d146e24ec514800b09be15744d88013006626ec3bf859d153a17dc0c885d5007e1ff43cb87b30f920ac44a5403f847a0f341fe83f71352283c6c489aa80671eac10f899b0066338c15485e907fe1ff2019c7ab128e221440f893b114628a411e8a91009e0e5c1e089ab13060b4c5c489a906ba09fa010c0071372157400986f31c95004e01e800713720084103817700260d74107847d05a2093a010c00b040a26ac4d8823d000e26e426f801b1352283c193821903ee21ec4418a29121a2db41e68f330ffe26ec2ea8ecc80370d9c56582db0ee6150c6bb4013843a08ac022400b935a02840028487000e26b40098c971316002c4d880f913721e2c3c7837306760084115821b00360e92018cce30731006e01e800b1362042c26f81ab006200fc4a3893f128a22fc40f888511a224340fa8a731e9201c40878e210932051c00d80c880631dc43db87ab0f661ed47ed8b4d1d3207ea010c005135a004c4c58007137226d401080410f6e1eac4d58dab137500860038005090e26b4009800b0f1608bc4da80f90f1e0dcc4dc8c971362042c00a87bf0d723d64024828100421e5c3db87b51fb612c45e08bcb0632258c26a88bf00fe0d82010c007000a121c4d6801300161e2c11789b901f21e3c1b989b50216325c00a804905021ae44c589b1006602743fd833109621bcc11b815306320d543978361128e06d445f892f1305001e0268a95005e25dc00383a700a9001e026878f009a2a540178021136a00c41ae800512ee262c01e8f59054e001c4d683730102266c02d80470b42019a023c9ad001626c419d81ab0f7e1f7c03989ab080e011c3fe89830baa02b452480d1122222fc40f82c31e1101ce0d5879f1b162a143e485d512c61ff445f83cd1aa5019e0268005152a26d40178977007a008401882a7000e26b47ac835d00b601dc040899b001626c419d87bf0b1e164c2d18983008e26ac7ed806700ea01ca023c407008d01de03d885680e701cc54c407585ca085c0b48d2a80e706ac01e86b31d6a258c4ae881f122e3d240878d9b1a7e027c22a8b3880cf002c4d88d2d117221447a480b71e15016e00589b10f7e1e5c3db87b30f6a26ac7ed84b10966235405b8f49109e214451b88b90f923ad46958d2d1d8e3e42003c04d000a121c153821b152a) (ReplayFast.packedGroup 6 0x120437c803280731dfc2ce87991132227c51b890d1aea1f147818f28806300144de8001135a008c4c183b306ce2bbc1f882bf156500be3bf859d0f3200f4127887d110621fc51b890d127e35d43e283c31c9500ae00289bd000226b4011813d1305008e00f89b1000a26f4080803509be000402e89d51316036c4da401f800a26f4011801f13561e94287855d020200d400089ad153e38141b689a913161e14193803d1b5e00ac0b982fd027e35e446681fe8047143c2ae8005137a040401a84df090e00044d680e10aa22a042ea847d0436381416481551352262c4da878501ce00f45c88259119a23440d081a902e624244c189ab1e52097413589ba803f157400289bd020200d400089ad153e38141b689a9131600f4015810f021a06440d080b713063c2c585858f1376008c4668a290122007c14689b48057157407c8487109a214c048883d02aa2e4423e8c52804700144de803501f20cec00089ad00562e444c5836d005e00d4243821b00463452015c0f9067600d42438005137a00044d6847d0056262c1b6855d1d9e03d2017c55d054100ae01a84df01f20cec01e84990047112c2ae850f1dfd006e00d89ab006a00144de8001135a008c4c582c706da04f451389b5130626744dc4023803600d44d58005137a00f4010884f10a620f4011878108a2003424c81f109be266c4dc8063004f26ec2ce8006804700144de803500360084428890910a620f440c884d145e146c4da8023047a0cec243803908fa0a44209821914a607dc3f38084804726d400289bd006a006c010884f142e213453a89ab000226b4013802308a604dc7d1858f03d226ea011c005137a26ac00d80350042213453a89b5004e214c41e884f142e214401e8785000226b401583eb07da008c41a850b037a232c5ec8219090226ec5b983b50f620d02015c78506860cfc72b81d50eae0cac194821502fa3344680880b10b604d2013c785018602ec0118343067e104c3b2820f144205dc2ec8eb680471e141f68d4114423b62010c03d0f0a04fc0868d79018602ec510833f01d60d1200dc9ab006a00144de8001135a336c145878b06da262c01e801b13060304086884d109e005c4da822b152a02444dc4017922a285c00289bd000226b401a878108a22c846428ac303e2005c02889ba803700d400289bd000226b4145836d131600f466d81c5003626ec3bf801f136a003c009401f8f1600144de8001135a08ac54a8413043226e41e6809100be21ec12740138efe00d401e8005137a001c0088013109e26e408782a7010e025200dc30703d1004e22887990d721c6c3e28767034e2572003c451142e24545908006802300f422887d10932233c50b89151642005a007c03d08a2163c2d285a9130607141b084d50932233c50b89151642005c6ad80b2801700f422888cd001212642c785a909aa260c0e28360801311444768913026e001e00b8524800b002c4bb800f135a00140508155005d00160058977001e26b400389b9003600bc0fe8ac51316325c4d482ad001200144dd839d13561edc19087fd0ff23e1c16e86f3036e0dd426a8735029a24ea002c0090036002c4bb802f158a26a40fe898b001e0ab400389ad192e0014243801113620c843d58ac5090e086c3fe87f91f0e0b7437981b704520dd41b884ad0c4a0b642c7850314260e0471585071cd21e1c10c833f1dc6226444e8a1710ca197c53184890a4900463d586e705fe02d40188503065a025a004c00b12ee001400887ab003600bc0fe898b158a26a400782ad000e26b464b8487043626e40098a29010626ac00489b1003e1bcc7b387fb19c60f343eb8397077610b44c1401f800e26e400789ad001625dc0028011003600bc0fe8c971316004c5178a2909be2b1415689a9197e3c544a389451f0e22fc48685d500d5006e00780a680271eac49d801319ee2d5a002c9af0ae60012008c9bb001e26b40058977000e26e4243821b002226c42b68a35177a00bc4d4898b073a26ac3db800981da143c23883370011004600389b909be26ec00789ad001625dc3bf859d00a626d40fe898b192e2e2c5f4835d13520e7410c89ab0f6e004c5148a2f0022006c3798cbf1e2a25147c3890d1869006e10c87fb0ff20f342ea8b6d0bee1dac4888a83110a1224127401389be241449d85f71c9a32fa008c787145228bc32f865d0de6350c7f2400f8596002e00389b901f2002c0078005090e006c26f878f06da262c01e8013004226c400889b500a611444dd84990f56233c48a801e802303e4005800f000a121c00d8013004226c470280a30f1e0db44c5835d1352001c4dc8155004612c4013887b110628a401f80110baa37a2013c219007a080c12781e705c20bbc4cd8fc300ba260c6df8b7c802303e4005800f000a121c00d8013004226c43c7836d13160d7400389b909be2de44868b891306004476689ba804726a43c38219136203e4051803d06ba26e426f8487095a1ecc31283830046009c08d8779005615542ea85eb00821fec0c086f301e20aa403c8e190c9e01ec4d581e70406077443d888307c2234c64d8032808310cc01f82d9113e26ec4868ecc805715241e980f6804f145c0e180b10aa5008e3d984ad136200f4243844b08ea12640118027119a235c514881f110a00fc5c4824f0ffa06044c182e10bd6))) (q (q (ReplayFast.packedGroup 6 0x144de8001135a0074467849909aa2ba418887490d5a1b8c5cd89bb122e1e647a0401d942e245400687cf1736079c0f886ad133636fc188808d0881006600289bd000226b4165801919b61e2a00cc0f9002a26e400289bd000226b466a89a9000626d430c80350f06121c0938c6113622ba44c58a0f063a00f44c1815703e2266c6df831101be26ec2ce8009002228bc26a8c1914bd000e00289bd002a26e400089ad18c200144de8001135a00544dc800312ee0dbc5af40039316008c00f8005137a00044d68015137207644d487850cfe00d42438a0f0aba26c4001821b004a00644d5801d0c2e1dbc3ba87770052006c07085570baa0624015887b110629d45bc8b8913060ecc5b0838f13760f345f9402b807a2d8c0f781e71876266a014c015137219fc5a08005137a00044d681d91352086401a803d003e1e1444e889f103220f44328b7916c607dc52f8d7903ce0b8478f86f30dfe30ec3a58fa71336135425882ed093215d468d4019843200f43c287a5064e0f9474181dd113222740f388a5103230ec0fb899b05260062012c98b000a26f400089ad002a26e40ec89a90006086401a803d141e1e1433f844b004a1e941f28e83113a226c40c883d12d607dc24c82e109aa304c3a540258896000c011855d136200d44c5803d003e00144de8001135a00544dc81d9135219fc24389ab003a18943228265009e130c4dd83890b3a0fbc055401d806a262c00180230aba26c400289bd000226b400a89b903b2283c00f89a90cfe18c42438ef50486266c04786ad1a9626ec3cc859d07de1f144ab8963145222140f7801a8007008c2ae89b1006a262c01e8005137a00044d6801513720764507801f135219fc243821d05223bd423e853d133600744dd859d0efe00ac3cc89ab022600bc514801b01ce000c4b1895d12c2207c46888f1121a2e2409b8983004a112c2488525011600b4270816f1cae0fac41a4025800a26f400089ad0766087400a89b916be007c33f8035090e0aec1dc86dd096204ec3dd877b15d600a4012815f087a07040d98389046500b62ce813714521e643bf803d1b4e124429280fb09c2135c3b385fb1cae0fac3f38c6b04ea2f4a001c005137a00544dc80230aba00d4243801d13761e644d8877f003e167400089ad0cfe087477a899b01f21f143e486ad072e0eac12b827d011e260c001802d04e2132426680dd048a094a017c77f007a21ec4768957026e1f143e486ad0d6e1b2414a829904fa0924225821107b500ae3d2802b00de255a00ec01d052d00ae2ce877f07421f22011c01501a9007e00a89b919b62a5200ac01f0046005466d8154802b00d400289bd003e0052011c01f006a00144de8023002b26d400a8cdb006d008e0108977006a121c10d8005137a00044d6801f004626c47be8e0513521e544c58a0f04320f741d7850f150217541ad82b3169a02c40b282b91355008e01585d5000a26f401189bb0f3200844bb8035090e086c00089ad003e336c14585550a9e0b1c702835d01c2145c4c589a901220c8c07b82191b5e21ec1e681b903ee017c4d5402b804626ec3bf8005137a1e640108977006a1be43c18001135a007c683897112d225b44508885142e28dc4328d7519b60a2c1638e0506ba262c4d4821914be3c5401d86210c3e0fac1f68d4115323b7c0994023803e336c00289bd000226b43ca8005137a00044d6801f1c0a26a401089770df21e0c4c58a0f004617541ad8ce3009e26ac3d283e51d06299c3f94023803e00144de8001006a00844bb89ad1c0a26a44c5828b007a283c243821b0e4a01642aa830701c2260c04880c10125008600289bd00020a1c4d6401f800a26f400089ad059600144de803509be00044d68023130600ac010898b06da007c4dd83c105920c0c1e680e30d5a1f5c7bd8afa803f00844c58005137a00ac3d280231306007c4d880f9006a121c00089ad0b3a1dfc02989b5005e1f1451b801f13621dfc2ce8005137a00ac3d28001135a00d424380f90046260c010898b00a626d401787c512ae1a1c1b6893d1d4e08741f189a904de3dc4025402f8d5a1b04184899a804300144de802b0f4a007c4d88101006a137c3928487007a00842ce8053136a00c423e81050f061be4553803309321134229802f120e24f40c98ea70df63c0a017c59d09be1e0c37c8aa70bae17643bf8a17146e0ddc3e286b1022e2844109802e80671dfc2ce87a5119a233c4688a75146e24241f38d750f8a064c78140318efe16745c882c1119e23440cc8a37121224fc6ba87c51e521ac41e185d7022e392a010c023130600144de8001135a26ec1e080211c7e26d2010c035007a00144de802b0f4a008c4c1801f1362040426f8001135a114456084991336233446b88cf03f228a44518a75103e003459089a902e200846bc81eb03960c9c0e786f501ca320c2eb88091b0900ae0118983003e26c400289bd006a00044d689ab0056262c01889bb009e07a43d885c90b6a12c46718201136a2b044cd40319356007c4d88005137a040401889a9006a00ac4c584df0b3a014c4da8033005e0864115824b113a242c479801b032604dc5114033803e26c43bf859d135600144de8101006226a401a802b1316008c00082ef05ee0b9c01c801b01ce065c40888ad11920eb4615895712ba23444788b91026e) (ReplayFast.packedGroup 4 0x26d400781f10015003e01a8003136a00844bb8009002a26e400c868d131600f400289bd000226b466d828b1c0a0d740ab89a8801700544dc800900321a344c58003136a07ac0f9800b051600844bb80c1000626d43c08035002a26e400c868d131600f4243821b000a26f400089ad06ba0d9c3c489a9001e04340c580e10e06154c1b58507102d003e004802112ee00544dc80190d1a262c00189b5000a26f4426884f14520b5c00b400b802a26e400289bd000226b44cd8311000626d43c08009006a0064346898b004225dc01e8783130636fc0e281f901be0f2422289a9141e26ec3c483cd0432002c0078a29145e004400380131e2a075443e80e70e06093c044882c801300d400a89b900321a344c5802112ee00f400189b50c3200144de8783090e00044d6801d06ba0d9c3c489a9024e26c45748023063a055c4c18dbf03d607cc06f89bb0b3a00240088a29145e13840098a5f0e062f4a00ec02112ee00544dc80190d1a262c00189b50c3200d400289bd0f0600044d68a9f13620074490884f0046266c00f86f306d6196c4d481f913062e243e7824111e6287c0e34023804225dc00a89b900321a344c58003136a00d400289bd000226b402181f100fa26ea00fc035000626d400a89b9153e26c422880190d1a262c0108977007a)) (q (ReplayFast.packedGroup 3 0x7c46df8010802711443c28899119e0fcc5bd8c55062e066a003c005137a00044d6801513720024164898b00160a141ae8035000626d41b78977054e336c18e89830f0200f44d583b301be26ec3cc859d0086147c00383ad119e22ac0578c54801f00144de8001135a00544dc80090592262c005828506ba00d400189b506de25dc1538cdb063a260c3c0820b19aa26a400789ab00360ecc44c801181be009a007c03d164a2c0c44c889d018602ec006883d03d621bc62a400b802a26e40048f4d054d00260018015137200d42438005137a00044d680210012002c4d88f7d1c0a049a005c01513720064346898b0006) (ReplayFast.packedGroup 1 0x144de8001135a00d400a89b9000626d400482a704160b241428cd513160d741b789a912ee00f4005878119b60c744c1800f01ce03940038013001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1570484 : (runProg 6 (evenMask 217) (s1570484,get4 s1570484 0) p1570484).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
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
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h26 h44 h52 h60 h64 h90 h107 h122 h123 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u124 := (R (R (R Z4031 u26 26) u60 60) u90 90)
  have good : Claims4 f s1570484 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R Z3263 u123 123),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z902,Z1589,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u7 Z340 7),Z3512,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1051,(R (R (R (R Z1791 u3 3) u33 33) u39 39) u43 43),Z2685⟩,⟨⟨Z558,Z3754,Z558,Z558⟩,Z1212,(R Z2059 u103 103),Z2821⟩,⟨⟨(R u71 Z739 71),Z3961,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1474,(R u101 Z2304 101),(R u57 Z2954 57)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3351,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z940 u3 3),Z1618,(R u57 Z2503 57)⟩,⟨⟨(R u1 Z392 1),Z3579,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1106,Z1866,(R u101 Z2732 101)⟩,⟨⟨Z596,Z3786,Z596,Z596⟩,Z1232,Z2135,(R Z2857 u103 103)⟩,⟨⟨Z771,Z4008,Z771,Z771⟩,Z1509,Z2343,(R u57 Z3116 57)⟩⟩,⟨⟨⟨Z178,Z3415,Z178,Z178⟩,Z972,(R Z1654 u128 128),Z2566⟩,⟨⟨Z453,Z3620,Z453,Z453⟩,(R u7 Z1135 7),(R u37 Z1915 37),Z2768⟩,⟨⟨(R Z651 u69 69),Z3829,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1363,(R u107 Z2201 107),Z2897⟩,⟨⟨Z798,Z4038,Z798,Z798⟩,Z1542,Z2371,Z3167⟩⟩,⟨⟨⟨Z284,Z3452,Z284,Z284⟩,Z1016,Z1750,Z2623⟩,⟨⟨Z493,Z3668,Z493,Z493⟩,Z1182,Z2029,Z2793⟩,⟨⟨Z701,Z3878,Z701,Z701⟩,Z1400,(R u124 (R u107 Z2255 107) 124),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z849 65),Z4110,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1564,Z2411,Z3225⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3321,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R Z911 u90 90),Z1594,Z2479⟩,⟨⟨(R u7 Z344 7),Z3522,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1067,Z1822,Z2689⟩,⟨⟨(R Z568 u44 44),Z3760,(R Z568 u44 44),(R Z568 u44 44)⟩,Z1219,(R u57 Z2070 57),Z2833⟩,⟨⟨(R u71 Z746 71),Z3980,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1489,(R u101 Z2316 101),(R u124 Z3098 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3373,(R u65 Z69 65),(R u65 Z69 65)⟩,Z948,(R Z1628 u64 64),(R u121 Z2525 121)⟩,⟨⟨Z410,Z3599,Z410,Z410⟩,Z1112,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u101 Z2745 101)⟩,⟨⟨Z605,Z3792,Z605,Z605⟩,(R u57 Z1250 57),(R Z2140 u44 44),Z2863⟩,⟨⟨Z776,(R (R Z4017 u26 26) u90 90),Z776,Z776⟩,Z1516,Z2348,(R u57 Z3124 57)⟩⟩,⟨⟨⟨Z182,Z3427,Z182,Z182⟩,Z991,(R Z1658 u128 128),(R Z2588 u122 122)⟩,⟨⟨(R Z465 u26 26),Z3645,(R Z465 u26 26),(R Z465 u26 26)⟩,(R u7 Z1148 7),(R u101 Z1936 101),Z2773⟩,⟨⟨Z668,Z3833,Z668,Z668⟩,Z1368,(R u107 Z2209 107),(R Z2909 u128 128)⟩,⟨⟨Z804,Z4045,Z804,Z804⟩,(R Z1549 u90 90),Z2375,(R Z3181 u64 64)⟩⟩,⟨⟨⟨Z290,Z3477,Z290,Z290⟩,Z1020,Z1754,(R Z2642 u123 123)⟩,⟨⟨(R (R Z515 u3 3) u43 43),Z3696,(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,Z1191,(R Z2034 u39 39),Z2797⟩,⟨⟨Z705,Z3882,Z705,Z705⟩,(R u124 Z1429 124),(R u124 Z2261 124),(R u57 Z2927 57)⟩,⟨⟨Z865,Z4148,Z865,Z865⟩,Z1569,(R u107 Z2420 107),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3325,(R u1 Z38 1),(R u1 Z38 1)⟩,Z919,Z1600,(R Z2485 u128 128)⟩,⟨⟨(R u71 Z366 71),Z3534,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1077,(R Z1840 u44 44),Z2696⟩,⟨⟨(R Z572 u44 44),Z3764,(R Z572 u44 44),(R Z572 u44 44)⟩,Z1223,(R u121 Z2096 121),Z2841⟩,⟨⟨Z758,Z3992,Z758,Z758⟩,Z1497,Z2330,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩,⟨⟨⟨Z141,Z3386,Z141,Z141⟩,Z958,(R Z1632 u64 64),Z2541⟩,⟨⟨(R u65 Z427 65),Z3610,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1121,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2755⟩,⟨⟨(R Z620 u5 5),Z3816,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u121 Z1274 121),Z2154,(R Z2882 u52 52)⟩,⟨⟨Z785,(R (R Z4025 u26 26) u90 90),Z785,Z785⟩,Z1528,Z2361,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3434,(R Z188 u67 67),(R Z188 u67 67)⟩,(R Z996 u52 52),Z1726,(R Z2593 u122 122)⟩,⟨⟨Z477,Z3654,Z477,Z477⟩,(R u71 Z1165 71),(R u101 Z1940 101),Z2781⟩,⟨⟨Z678,Z3861,Z678,Z678⟩,Z1375,(R (R u107 Z2219 107) u123 123),(R u57 Z2915 57)⟩,⟨⟨Z811,Z4063,Z811,Z811⟩,Z1555,Z2380,Z3193⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3500,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1025,Z1758,Z2674⟩,⟨⟨(R u107 Z529 107),Z3710,(R u107 Z529 107),(R u107 Z529 107)⟩,Z1197,Z2051,Z2802⟩,⟨⟨(R u7 Z716 7),Z3886,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u124 Z1440 124),(R u124 Z2268 124),(R u121 Z2940 121)⟩,⟨⟨Z877,Z4157,Z877,Z877⟩,Z1580,Z2437,(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3335,(R u1 Z44 1),(R u1 Z44 1)⟩,Z926,Z1608,(R u57 Z2490 57)⟩,⟨⟨(R u71 Z370 71),Z3574,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1094,(R (R Z1844 u44 44) u52 52),(R u37 Z2712 37)⟩,⟨⟨Z586,Z3780,Z586,Z586⟩,Z1227,(R u121 Z2109 121),Z2850⟩,⟨⟨Z765,Z3997,Z765,Z765⟩,Z1502,Z2339,(R u57 Z3106 57)⟩⟩,⟨⟨⟨Z159,Z3397,Z159,Z159⟩,(R Z968 u67 67),Z1643,(R Z2562 u52 52)⟩,⟨⟨Z441,Z3616,Z441,Z441⟩,Z1126,(R u37 Z1908 37),Z2764⟩,⟨⟨Z631,Z3825,Z631,Z631⟩,(R u121 Z1280 121),(R Z2169 u122 122),Z2886⟩,⟨⟨Z794,(R (R Z4030 u26 26) u90 90),Z794,Z794⟩,Z1535,Z2367,(R u121 Z3149 121)⟩⟩,⟨⟨⟨Z247,Z3443,Z247,Z247⟩,Z1009,Z1732,(R Z2615 u52 52)⟩,⟨⟨(R Z487 u90 90),Z3661,(R Z487 u90 90),(R Z487 u90 90)⟩,(R u71 Z1172 71),Z2023,Z2788⟩,⟨⟨Z685,Z3874,Z685,Z685⟩,(R Z1392 u123 123),(R u107 Z2250 107),(R u57 Z2919 57)⟩,⟨⟨Z833,Z4073,Z833,Z833⟩,Z1559,Z2392,(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3506,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R Z1044 u5 5),(R Z1762 u97 97),(R u124 Z2678 124)⟩,⟨⟨Z546,Z3733,Z546,Z546⟩,Z1202,Z2055,Z2811⟩,⟨⟨(R u7 Z723 7),Z3951,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1469,(R u37 Z2291 37),(R u121 Z2944 121)⟩,⟨(R Z890 u26 26),Z1584,(R Z2457 u44 44),(R (R Z3258 u123 123) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3317,(R u65 Z21 65),(R u65 Z21 65)⟩,Z903,Z1590,Z2462⟩,⟨⟨(R u7 Z341 7),Z3514,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1054,(R u107 Z1799 107),Z2686⟩,⟨⟨Z560,Z3756,Z560,Z560⟩,Z1213,(R Z2060 u103 103),Z2824⟩,⟨⟨(R u71 Z740 71),(R (R Z3962 u26 26) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1484,(R u101 Z2307 101),(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3353,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z943 u3 3),Z1620,(R u121 Z2516 121)⟩,⟨⟨(R u1 Z398 1),Z3589,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1107,Z1868,(R u101 Z2736 101)⟩,⟨⟨Z598,Z3787,Z598,Z598⟩,Z1233,Z2136,(R Z2858 u103 103)⟩,⟨⟨Z772,Z4010,Z772,Z772⟩,Z1510,Z2345,(R u57 Z3117 57)⟩⟩,⟨⟨⟨Z179,Z3417,Z179,Z179⟩,Z973,(R Z1655 u128 128),(R Z2567 u52 52)⟩,⟨⟨Z455,Z3632,Z455,Z455⟩,(R u7 Z1137 7),(R u101 Z1932 101),Z2770⟩,⟨⟨Z652,Z3830,Z652,Z652⟩,Z1364,(R u107 Z2203 107),(R Z2906 u128 128)⟩,⟨⟨Z799,Z4041,Z799,Z799⟩,Z1546,Z2372,Z3178⟩⟩,⟨⟨⟨Z285,Z3458,Z285,Z285⟩,Z1017,Z1751,Z2626⟩,⟨⟨Z494,Z3670,Z494,Z494⟩,Z1183,Z2030,Z2794⟩,⟨⟨Z702,Z3879,Z702,Z702⟩,Z1402,(R u124 (R u107 Z2257 107) 124),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z856 65),Z4133,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1565,(R u107 Z2414 107),Z3229⟩⟩⟩,⟨⟨⟨⟨Z35,Z3322,Z35,Z35⟩,(R Z914 u90 90),Z1595,(R Z2482 u128 128)⟩,⟨⟨Z360,Z3524,Z360,Z360⟩,(R Z1072 u69 69),Z1825,(R u124 Z2690 124)⟩,⟨⟨(R Z569 u44 44),Z3761,(R Z569 u44 44),(R Z569 u44 44)⟩,Z1220,(R u57 Z2074 57),Z2834⟩,⟨⟨(R u71 Z748 71),(R (R Z3981 u26 26) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1494,(R u101 Z2317 101),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3382,(R u65 Z70 65),(R u65 Z70 65)⟩,Z950,(R Z1629 u64 64),(R u121 Z2529 121)⟩,⟨⟨(R u65 Z415 65),Z3601,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1113,(R u101 Z1891 101),Z2748⟩,⟨⟨Z606,Z3801,Z606,Z606⟩,(R u57 Z1251 57),(R Z2141 u44 44),Z2869⟩,⟨⟨Z777,(R (R Z4018 u26 26) u90 90),Z777,Z777⟩,Z1520,Z2356,(R u121 Z3132 121)⟩⟩,⟨⟨⟨Z183,Z3430,Z183,Z183⟩,(R Z992 u52 52),Z1712,(R Z2589 u122 122)⟩,⟨⟨Z467,Z3651,Z467,Z467⟩,(R u7 Z1149 7),(R u101 Z1937 101),Z2776⟩,⟨⟨Z671,Z3835,Z671,Z671⟩,Z1370,(R u107 Z2211 107),(R Z2910 u128 128)⟩,⟨⟨Z805,Z4046,Z805,Z805⟩,(R Z1552 u90 90),Z2376,(R Z3182 u64 64)⟩⟩,⟨⟨⟨Z293,Z3489,Z293,Z293⟩,Z1021,Z1755,(R Z2644 u123 123)⟩,⟨⟨(R (R Z519 u3 3) u43 43),Z3701,(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,Z1193,(R Z2035 u39 39),Z2798⟩,⟨⟨(R u7 Z710 7),Z3883,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u124 Z1430 124),(R u124 Z2263 124),(R u57 Z2928 57)⟩,⟨⟨Z868,Z4149,Z868,Z868⟩,Z1571,(R u107 Z2427 107),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3327,(R u1 Z39 1),(R u1 Z39 1)⟩,Z921,Z1604,(R Z2486 u128 128)⟩,⟨⟨(R u71 Z367 71),Z3545,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1087,(R Z1841 u52 52),Z2700⟩,⟨⟨Z575,Z3775,Z575,Z575⟩,Z1224,(R u121 Z2100 121),Z2843⟩,⟨⟨Z759,Z3993,Z759,Z759⟩,Z1498,Z2332,(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩⟩,⟨⟨⟨Z155,Z3388,Z155,Z155⟩,Z961,Z1633,Z2548⟩,⟨⟨(R u65 Z431 65),Z3613,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1123,Z1905,Z2758⟩,⟨⟨(R Z621 u5 5),Z3820,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u121 Z1276 121),(R Z2164 u122 122),(R Z2883 u64 64)⟩,⟨⟨Z787,(R (R Z4027 u26 26) u90 90),Z787,Z787⟩,Z1529,Z2362,(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3436,(R Z189 u67 67),(R Z189 u67 67)⟩,Z1001,Z1727,Z2594⟩,⟨⟨Z479,Z3656,Z479,Z479⟩,(R u71 Z1167 71),Z1957,Z2783⟩,⟨⟨Z679,Z3866,Z679,Z679⟩,(R Z1389 u123 123),(R (R u107 Z2220 107) u123 123),(R u57 Z2916 57)⟩,⟨⟨(R u1 Z814 1),Z4067,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1556,Z2381,Z3204⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3501,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1028,(R Z1759 u97 97),(R u124 Z2675 124)⟩,⟨⟨(R u107 Z535 107),Z3712,(R u107 Z535 107),(R u107 Z535 107)⟩,Z1199,Z2052,Z2806⟩,⟨⟨(R u7 Z719 7),Z3940,(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1441 u90 90),(R u124 Z2269 124),(R u121 Z2941 121)⟩,⟨⟨Z880,Z4158,Z880,Z880⟩,Z1581,Z2439,Z3237⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3337,(R u1 Z45 1),(R u1 Z45 1)⟩,Z932,Z1609,(R u57 Z2493 57)⟩,⟨⟨Z386,Z3575,Z386,Z386⟩,Z1098,Z1847,(R u37 Z2716 37)⟩,⟨⟨Z589,Z3782,Z589,Z589⟩,Z1228,Z2117,(R Z2853 u103 103)⟩,⟨⟨Z768,(R (R Z3999 u26 26) u90 90),Z768,Z768⟩,Z1503,Z2340,(R u57 Z3110 57)⟩⟩,⟨⟨⟨Z160,Z3401,Z160,Z160⟩,(R Z969 u67 67),Z1644,(R Z2563 u52 52)⟩,⟨⟨Z444,Z3617,Z444,Z444⟩,Z1127,(R u37 Z1911 37),Z2765⟩,⟨⟨Z635,Z3826,Z635,Z635⟩,Z1341,(R u107 Z2197 107),Z2888⟩,⟨⟨Z795,(R (R Z4032 u26 26) u90 90),Z795,Z795⟩,Z1536,Z2368,(R u121 Z3150 121)⟩⟩,⟨⟨⟨Z261,Z3445,Z261,Z261⟩,Z1011,(R Z1734 u33 33),(R Z2616 u52 52)⟩,⟨⟨(R Z489 u90 90),Z3663,(R Z489 u90 90),(R Z489 u90 90)⟩,(R u71 Z1174 71),Z2025,Z2790⟩,⟨⟨Z687,Z3875,Z687,Z687⟩,(R Z1393 u123 123),(R u107 Z2251 107),(R u57 Z2920 57)⟩,⟨⟨(R u65 Z840 65),Z4074,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1560,(R (R Z2404 u39 39) u43 43),(R Z3209 u122 122)⟩⟩,⟨⟨⟨Z334,Z3508,Z334,Z334⟩,(R Z1046 u5 5),(R Z1763 u97 97),(R u124 Z2681 124)⟩,⟨⟨Z547,Z3735,Z547,Z547⟩,Z1205,Z2056,Z2813⟩,⟨⟨(R u7 Z725 7),Z3954,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1470,(R u37 Z2294 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z891,Z1585,(R (R Z2458 u44 44) u64 64),(R (R Z3259 u123 123) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3318,(R u65 Z22 65),(R u65 Z22 65)⟩,Z906,Z1591,Z2463⟩,⟨⟨(R u7 Z342 7),Z3515,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1058,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u124 Z2687 124)⟩,⟨⟨Z563,Z3758,Z563,Z563⟩,Z1215,(R Z2061 u103 103),(R Z2829 u39 39)⟩,⟨⟨(R u71 Z742 71),Z3971,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1485,(R u101 Z2310 101),(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3359,(R u65 Z67 65),(R u65 Z67 65)⟩,Z945,Z1623,(R u121 Z2519 121)⟩,⟨⟨(R u1 Z401 1),Z3591,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1108,Z1869,(R u101 Z2738 101)⟩,⟨⟨Z599,Z3789,Z599,Z599⟩,Z1235,(R Z2138 u44 44),Z2859⟩,⟨⟨Z774,Z4012,Z774,Z774⟩,Z1514,Z2346,(R u57 Z3118 57)⟩⟩,⟨⟨⟨Z180,Z3424,Z180,Z180⟩,Z976,(R Z1656 u128 128),Z2573⟩,⟨⟨Z458,Z3635,Z458,Z458⟩,(R u7 Z1139 7),(R u101 Z1933 101),Z2771⟩,⟨⟨Z659,Z3831,Z659,Z659⟩,Z1365,(R u107 Z2205 107),(R Z2907 u128 128)⟩,⟨⟨Z800,Z4043,Z800,Z800⟩,(R Z1547 u90 90),Z2373,(R Z3179 u64 64)⟩⟩,⟨⟨⟨Z287,Z3463,Z287,Z287⟩,Z1018,Z1752,Z2630⟩,⟨⟨Z496,Z3689,Z496,Z496⟩,Z1187,Z2031,Z2795⟩,⟨⟨Z703,Z3880,Z703,Z703⟩,Z1411,(R u124 (R u107 Z2259 107) 124),(R u57 Z2925 57)⟩,⟨⟨Z859,Z4134,Z859,Z859⟩,Z1566,(R u107 Z2415 107),Z3230⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3323,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z915 u90 90),Z1597,Z2483⟩,⟨⟨(R u71 Z362 71),Z3525,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1075 u69 69),Z1831,(R u124 Z2691 124)⟩,⟨⟨(R Z570 u44 44),Z3762,(R Z570 u44 44),(R Z570 u44 44)⟩,Z1221,(R (R Z2086 u33 33) u43 43),Z2837⟩,⟨⟨(R u71 Z749 71),Z3982,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1495,Z2325,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3384,(R u65 Z71 65),(R u65 Z71 65)⟩,Z952,(R Z1630 u64 64),(R u121 Z2532 121)⟩,⟨⟨(R u65 Z418 65),Z3602,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1115,(R u101 Z1892 101),Z2753⟩,⟨⟨Z609,Z3803,Z609,Z609⟩,(R u57 Z1253 57),Z2142,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z778,(R (R Z4019 u26 26) u90 90),Z778,Z778⟩,(R Z1521 u26 26),Z2358,(R u121 Z3136 121)⟩⟩,⟨⟨⟨Z185,Z3432,Z185,Z185⟩,(R Z994 u52 52),Z1723,(R Z2591 u122 122)⟩,⟨⟨Z470,Z3652,Z470,Z470⟩,(R u71 Z1161 71),(R u101 Z1938 101),Z2777⟩,⟨⟨Z674,Z3841,Z674,Z674⟩,Z1372,(R u107 Z2214 107),(R Z2911 u128 128)⟩,⟨⟨Z806,Z4049,Z806,Z806⟩,Z1553,Z2377,Z3183⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3491,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1022,Z1756,(R Z2645 u123 123)⟩,⟨⟨(R u107 Z523 107),Z3707,(R u107 Z523 107),(R u107 Z523 107)⟩,Z1194,Z2048,Z2799⟩,⟨⟨(R u7 Z713 7),Z3884,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u124 Z1438 124),(R u124 Z2265 124),(R u57 Z2929 57)⟩,⟨⟨Z871,Z4153,Z871,Z871⟩,Z1572,(R Z2432 u103 103),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3328,(R u1 Z42 1),(R u1 Z42 1)⟩,Z922,Z1606,(R Z2487 u128 128)⟩,⟨⟨(R u71 Z368 71),Z3550,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1091,(R (R Z1842 u44 44) u52 52),(R u37 Z2703 37)⟩,⟨⟨Z578,Z3776,Z578,Z578⟩,Z1225,(R u121 (R u107 Z2102 107) 121),Z2845⟩,⟨⟨Z761,Z3994,Z761,Z761⟩,Z1499,Z2335,(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩⟩,⟨⟨⟨Z156,Z3390,Z156,Z156⟩,(R Z964 u67 67),Z1637,Z2559⟩,⟨⟨Z436,Z3614,Z436,Z436⟩,Z1124,(R u37 Z1906 37),Z2760⟩,⟨⟨(R Z624 u5 5),Z3823,(R Z624 u5 5),(R Z624 u5 5)⟩,(R u121 Z1277 121),(R Z2166 u122 122),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z788,(R (R Z4028 u26 26) u90 90),Z788,Z788⟩,Z1530,Z2365,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3437,(R Z190 u67 67),(R Z190 u67 67)⟩,Z1005,Z1728,Z2611⟩,⟨⟨Z481,Z3658,Z481,Z481⟩,(R u71 Z1169 71),Z2011,Z2784⟩,⟨⟨Z682,Z3868,Z682,Z682⟩,(R Z1390 u123 123),(R (R u107 Z2221 107) u123 123),(R u57 Z2917 57)⟩,⟨⟨(R u1 Z817 1),Z4070,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1557,Z2382,(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3503,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1030,(R Z1760 u97 97),Z2676⟩,⟨⟨(R u107 Z538 107),Z3713,(R u107 Z538 107),(R u107 Z538 107)⟩,Z1200,Z2053,Z2808⟩,⟨⟨(R u7 Z720 7),Z3941,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1447,Z2276,(R u121 Z2942 121)⟩,⟨⟨(R Z885 u26 26),Z4161,(R Z885 u26 26),(R Z885 u26 26)⟩,Z1582,Z2444,Z3251⟩⟩⟩,⟨⟨⟨⟨Z61,Z3338,Z61,Z61⟩,Z935,Z1611,(R u57 Z2497 57)⟩,⟨⟨Z387,Z3577,Z387,Z387⟩,Z1102,Z1850,Z2722⟩,⟨⟨Z594,Z3783,Z594,Z594⟩,Z1229,Z2124,(R Z2855 u103 103)⟩,⟨⟨Z769,Z4001,Z769,Z769⟩,Z1504,Z2341,(R u57 Z3111 57)⟩⟩,⟨⟨⟨Z161,Z3410,Z161,Z161⟩,Z970,Z1649,(R Z2564 u52 52)⟩,⟨⟨Z447,Z3618,Z447,Z447⟩,Z1128,(R u37 Z1912 37),Z2766⟩,⟨⟨Z644,Z3827,Z644,Z644⟩,Z1358,(R u107 Z2198 107),Z2891⟩,⟨⟨Z796,(R (R Z4033 u26 26) u90 90),Z796,Z796⟩,Z1540,Z2369,Z3155⟩⟩,⟨⟨⟨Z264,Z3446,Z264,Z264⟩,Z1012,(R Z1735 u33 33),(R Z2618 u52 52)⟩,⟨⟨(R Z490 u90 90),Z3665,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u71 Z1175 71),Z2026,Z2791⟩,⟨⟨Z690,Z3876,Z690,Z690⟩,Z1394,(R u124 (R u107 Z2252 107) 124),(R u57 Z2921 57)⟩,⟨⟨(R u65 Z843 65),Z4075,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1562,(R (R Z2408 u39 39) u43 43),(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3509,(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1049 u5 5),Z1765,(R u124 Z2682 124)⟩,⟨⟨Z548,Z3752,Z548,Z548⟩,Z1209,Z2057,Z2815⟩,⟨⟨Z728,Z3959,Z728,Z728⟩,Z1471,(R u37 Z2296 37),(R u57 Z2951 57)⟩,⟨Z894,Z1586,(R Z2459 u64 64),(R (R Z3260 u123 123) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3319,(R u65 Z31 65),(R u65 Z31 65)⟩,Z909,Z1592,Z2474⟩,⟨⟨(R u7 Z343 7),Z3519,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1060,Z1818,(R u124 Z2688 124)⟩,⟨⟨Z567,Z3759,Z567,Z567⟩,Z1217,Z2064,(R Z2832 u39 39)⟩,⟨⟨(R u71 Z745 71),Z3973,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1487,(R u101 Z2311 101),(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3372,(R u65 Z68 65),(R u65 Z68 65)⟩,Z947,Z1627,(R u121 Z2523 121)⟩,⟨⟨(R u1 Z405 1),Z3595,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1109,Z1870,(R u101 Z2742 101)⟩,⟨⟨Z602,Z3791,Z602,Z602⟩,(R u57 Z1248 57),(R Z2139 u44 44),Z2862⟩,⟨⟨Z775,Z4013,Z775,Z775⟩,Z1515,Z2347,(R u57 Z3123 57)⟩⟩,⟨⟨⟨Z181,Z3425,Z181,Z181⟩,Z982,(R Z1657 u128 128),Z2579⟩,⟨⟨(R Z461 u26 26),Z3644,(R Z461 u26 26),(R Z461 u26 26)⟩,(R u7 Z1145 7),(R u101 Z1934 101),Z2772⟩,⟨⟨Z664,Z3832,Z664,Z664⟩,Z1366,(R u107 Z2207 107),Z2908⟩,⟨⟨Z802,Z4044,Z802,Z802⟩,(R Z1548 u90 90),Z2374,(R Z3180 u64 64)⟩⟩,⟨⟨⟨Z289,Z3469,Z289,Z289⟩,Z1019,Z1753,(R Z2641 u123 123)⟩,⟨⟨Z499,Z3690,Z499,Z499⟩,Z1189,(R Z2033 u39 39),Z2796⟩,⟨⟨Z704,Z3881,Z704,Z704⟩,(R u124 Z1427 124),Z2260,(R u57 Z2926 57)⟩,⟨⟨Z864,Z4138,Z864,Z864⟩,Z1568,Z2418,Z3231⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3324,(R u1 Z37 1),(R u1 Z37 1)⟩,Z917,Z1598,(R Z2484 u128 128)⟩,⟨⟨(R u71 Z365 71),Z3528,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1076,(R (R Z1839 u44 44) u52 52),(R u124 Z2693 124)⟩,⟨⟨(R Z571 u44 44),Z3763,(R Z571 u44 44),(R Z571 u44 44)⟩,Z1222,(R u121 (R u107 Z2093 107) 121),Z2839⟩,⟨⟨(R u71 Z751 71),Z3990,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1496,Z2329,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨⟨Z87,Z3385,Z87,Z87⟩,Z956,(R Z1631 u64 64),(R Z2537 u97 97)⟩,⟨⟨(R u65 Z424 65),Z3604,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1120,(R u101 Z1901 101),Z2754⟩,⟨⟨Z612,Z3806,Z612,Z612⟩,(R u57 Z1254 57),(R Z2143 u44 44),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z780,(R (R Z4022 u26 26) u90 90),Z780,Z780⟩,(R Z1525 u26 26),Z2359,(R u121 Z3137 121)⟩⟩,⟨⟨⟨Z187,Z3433,Z187,Z187⟩,(R Z995 u52 52),Z1724,(R Z2592 u122 122)⟩,⟨⟨Z473,Z3653,Z473,Z473⟩,(R u71 Z1163 71),(R u101 Z1939 101),Z2780⟩,⟨⟨Z675,Z3854,Z675,Z675⟩,Z1373,(R (R u107 Z2217 107) u123 123),(R u57 Z2914 57)⟩,⟨⟨Z809,Z4050,Z809,Z809⟩,Z1554,Z2378,(R Z3184 u64 64)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3495,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1023,Z1757,(R Z2646 u123 123)⟩,⟨⟨(R u107 Z526 107),Z3708,(R u107 Z526 107),(R u107 Z526 107)⟩,Z1195,Z2050,Z2800⟩,⟨⟨(R u7 Z714 7),Z3885,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u124 Z1439 124),(R u124 Z2266 124),(R u121 Z2939 121)⟩,⟨⟨Z876,Z4154,Z876,Z876⟩,Z1579,Z2435,(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3331,(R u1 Z43 1),(R u1 Z43 1)⟩,Z924,Z1607,Z2488⟩,⟨⟨(R u71 Z369 71),Z3572,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1092,(R (R Z1843 u44 44) u52 52),(R u37 Z2710 37)⟩,⟨⟨Z580,Z3778,Z580,Z580⟩,Z1226,(R u121 (R u107 Z2106 107) 121),Z2847⟩,⟨⟨Z764,Z3995,Z764,Z764⟩,Z1500,Z2336,Z3105⟩⟩,⟨⟨⟨Z158,Z3395,Z158,Z158⟩,(R Z966 u67 67),Z1638,Z2560⟩,⟨⟨Z440,Z3615,Z440,Z440⟩,Z1125,(R u37 Z1907 37),Z2762⟩,⟨⟨Z628,Z3824,Z628,Z628⟩,(R u121 Z1279 121),(R Z2167 u122 122),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z791,(R (R Z4029 u26 26) u90 90),Z791,Z791⟩,Z1534,Z2366,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3439,(R Z191 u67 67),(R Z191 u67 67)⟩,Z1007,Z1729,Z2613⟩,⟨⟨Z484,Z3660,Z484,Z484⟩,(R u71 Z1171 71),Z2022,Z2786⟩,⟨⟨Z684,Z3873,Z684,Z684⟩,(R Z1391 u123 123),(R (R u107 Z2222 107) u123 123),(R u57 Z2918 57)⟩,⟨⟨(R u1 Z823 1),Z4072,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1558,Z2385,(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3505,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1032,(R Z1761 u97 97),Z2677⟩,⟨⟨(R Z540 u67 67),Z3715,(R Z540 u67 67),(R Z540 u67 67)⟩,Z1201,Z2054,Z2810⟩,⟨⟨(R u7 Z722 7),(R (R Z3942 u26 26) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1468,(R u37 Z2278 37),(R u121 Z2943 121)⟩,⟨⟨(R Z889 u26 26),Z4164,(R Z889 u26 26),(R Z889 u26 26)⟩,Z1583,(R (R Z2456 u44 44) u64 64),Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3339,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z938 u3 3),Z1612,(R u57 Z2499 57)⟩,⟨⟨(R u1 Z389 1),Z3578,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1103,Z1865,(R u101 Z2729 101)⟩,⟨⟨Z595,Z3784,Z595,Z595⟩,Z1231,Z2126,(R Z2856 u103 103)⟩,⟨⟨Z770,Z4005,Z770,Z770⟩,Z1508,Z2342,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3413,(R Z164 u3 3),(R Z164 u3 3)⟩,Z971,Z1653,(R Z2565 u52 52)⟩,⟨⟨Z451,Z3619,Z451,Z451⟩,Z1129,(R u37 Z1913 37),Z2767⟩,⟨⟨(R Z647 u69 69),Z3828,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1362,(R u107 Z2200 107),Z2892⟩,⟨⟨Z797,Z4034,Z797,Z797⟩,Z1541,Z2370,Z3158⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3449,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1014,Z1749,(R Z2619 u52 52)⟩,⟨⟨(R Z492 u90 90),Z3666,(R Z492 u90 90),(R Z492 u90 90)⟩,Z1177,Z2028,Z2792⟩,⟨⟨Z699,Z3877,Z699,Z699⟩,Z1399,(R u107 Z2253 107),(R u57 Z2922 57)⟩,⟨⟨(R u65 Z847 65),Z4105,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1563,(R u107 Z2409 107),Z3211⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3510,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1050,(R (R (R (R Z1787 u3 3) u33 33) u39 39) u43 43),(R u124 Z2684 124)⟩,⟨⟨Z557,Z3753,Z557,Z557⟩,Z1210,(R Z2058 u103 103),Z2817⟩,⟨⟨(R u71 Z736 71),Z3960,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1473,Z2299,(R u57 Z2952 57)⟩,⟨Z897,Z1588,(R (R Z2460 u44 44) u64 64),(R (R Z3262 u123 123) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1570484 ok1570484)
