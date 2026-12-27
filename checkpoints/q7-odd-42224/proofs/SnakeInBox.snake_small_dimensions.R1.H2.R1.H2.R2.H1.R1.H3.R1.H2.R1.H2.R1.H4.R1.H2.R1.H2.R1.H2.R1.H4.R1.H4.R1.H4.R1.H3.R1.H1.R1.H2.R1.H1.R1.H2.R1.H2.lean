import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2460968 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109961363914776) (lf 57349) (lf 57349)) (lf 11208532131) (lf 113263053914246) (lf 139104127590573)) (node (node (lf 918828891648401540) (lf 1597494) (lf 918828891648401540) (lf 918828891648401540)) (lf 90673421238059478307651620) (lf 132506252353681) (lf 8389533793)) (node (node (lf 117110136316053) (lf 13422608456) (lf 117110136316053) (lf 117110136316053)) (lf 11363464596172608667668) (lf 53332555817045) (lf 3506487)) (node (lf 85837127663781805736280084) (lf 103916399599773) (lf 13134568224772871192612) (lf 3473779))) (node (node (node (lf 1409359877) (lf 10469531676) (lf 1409359877) (lf 1409359877)) (lf 99517413499043) (lf 8560262142083443753096) (lf 131957436268750)) (node (node (lf 1187857) (lf 12482895930) (lf 1187857) (lf 1187857)) (lf 1433647) (lf 12544200349672429617172) (lf 3490053)) (node (node (lf 47830836371475) (lf 16912449615) (lf 47830836371475) (lf 47830836371475)) (lf 11437260579666835947542) (lf 139103053766813) (lf 3195211)) (node (lf 4228112407) (lf 1564735) (lf 13208364209916567142438) (lf 3441023))) (node (node (node (lf 73735) (lf 105564659515436) (lf 73735) (lf 73735)) (lf 10846928735012479320070) (lf 6241755205) (lf 811091)) (node (node (lf 82814444134824463330082835) (lf 12885606464) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 35737416605713) (lf 12617996332616565440534) (lf 3408153)) (node (node (lf 84628054252200188107210760) (lf 1032278) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 104466222637210) (lf 69825364451415) (lf 3539287)) (node (lf 53328528793625) (lf 96716463925156082222497824) (lf 1908937) (lf 12885426183))) (node (node (node (lf 10268778629) (lf 12080144436) (lf 10268778629) (lf 10268778629)) (lf 32438747504683) (lf 1712335) (lf 16980476124)) (node (node (lf 29139004465157) (lf 15301640259) (lf 29139004465157) (lf 29139004465157)) (lf 132504104607889) (lf 119311307448473) (lf 3211559)) (node (lf 32437539397651) (lf 35738221977629) (lf 1013431976714764496) (lf 3408231)) (node (lf 106113677893785) (lf 46734143692805) (lf 68726792429645) (lf 835591)))) (node (node (node (node (lf 1106053) (lf 10201251864) (lf 1106053) (lf 1106053)) (lf 1351717) (lf 99135754527523827993837576) (lf 9298240007368016167084)) (node (node (lf 647215) (lf 14227767350) (lf 647215) (lf 647215)) (lf 130303739125925) (lf 5839167571) (lf 3162371)) (node (node (lf 117110136283269) (lf 14227767375) (lf 117110136283269) (lf 117110136283269)) (lf 12617949332) (lf 53332555767837) (lf 3440955)) (node (lf 103914654638229) (lf 106115557138589) (lf 128108474179749) (lf 3449251))) (node (node (node (lf 78582687194285503361908741) (lf 13892812828) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 11611185285) (lf 12175328519692063703106) (lf 62129856946257)) (node (node (lf 3288473609) (lf 123157785346106) (lf 3288473609) (lf 3288473609)) (lf 11879702695) (lf 121510330671253) (lf 3383707)) (node (node (lf 84023517438318590189256710) (lf 14227783764) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 35737953558581) (lf 139103322218701) (lf 3178833)) (node (lf 10805829783) (lf 34638576148527) (lf 57731273498697) (lf 10200743943))) (node (node (node (lf 1122439) (lf 13892943916) (lf 1122439) (lf 1122439)) (lf 11879637157) (lf 15906513101) (lf 1908953)) (node (node (lf 84672462880915) (lf 131954281152576) (lf 84672462880915) (lf 84672462880915)) (lf 106114751783085) (lf 48934106603545) (lf 3522841)) (node (node (lf 119307280507017) (lf 138553498501216) (lf 119307280507017) (lf 119307280507017)) (lf 1548349) (lf 123160269373646) (lf 3318163)) (node (lf 53330676293661) (lf 106115624206496) (lf 109412288176133265261609002) (lf 13422362631))) (node (node (node (lf 13490135177) (lf 13893009460) (lf 13490135177) (lf 13490135177)) (lf 96218878664867) (lf 1712209) (lf 139104060407996)) (node (node (lf 83418980732527781374738436) (lf 16107044931) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3959873587) (lf 14564270233) (lf 3440941)) (node (lf 10404369013426501148690) (lf 68723839311901) (lf 1013430876934635680) (lf 3539303)) (node (lf 123708011454621) (lf 117111747322053) (lf 139104396091627) (lf 16912449543)))) (node (node (node (node (lf 1204359) (lf 131951596797976) (lf 1204359) (lf 1204359)) (lf 29140078338053) (lf 114912455598217) (lf 9298240007367613317292)) (node (node (lf 1433745) (lf 835638) (lf 1433745) (lf 1433745)) (lf 130304812884133) (lf 5839151123) (lf 3252619)) (node (node (lf 7822230218758660702340) (lf 15033172047) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 31339772796967) (lf 68725718556701) (lf 3440961)) (node (lf 8117414157133615939732) (lf 139101174472861) (lf 127558718357668) (lf 3391869))) (node (node (node (lf 10000375941) (lf 125354795368476) (lf 10000375941) (lf 10000375941)) (lf 15369281669) (lf 1794255) (lf 1085498367919587536)) (node (node (lf 11879456905) (lf 138550948364346) (lf 11879456905) (lf 11879456905)) (lf 12819226795) (lf 120960574849172) (lf 3162383)) (node (node (lf 86871553228934) (lf 131955623329876) (lf 86871553228934) (lf 86871553228934)) (lf 1531963) (lf 139103053717661) (lf 3473749)) (node (lf 12819095707) (lf 69823216672799) (lf 132506789388489) (lf 11543085063))) (node (node (node (lf 1122313) (lf 125355869110316) (lf 1122313) (lf 1122313)) (lf 15637815433) (lf 15906611405) (lf 8523833451)) (node (node (lf 46730922074131) (lf 13423370312) (lf 46730922074131) (lf 46730922074131)) (lf 12953460909) (lf 53332287332425) (lf 3391773)) (node (node (lf 119307817394313) (lf 138553766936676) (lf 119307817394313) (lf 119307817394313)) (lf 68723839311931) (lf 6510338141) (lf 3514795)) (node (lf 87046201075363972919820304) (lf 680003) (lf 130857723322538) (lf 14227767303))) (node (node (node (lf 24740957888517) (lf 125356405981236) (lf 24740957888517) (lf 24740957888517)) (lf 129205167038635) (lf 53331750363153) (lf 69827243532351)) (node (node (lf 99516339626131) (lf 1032259) (lf 99516339626131) (lf 99516339626131)) (lf 3959840787) (lf 6241869907) (lf 3391797)) (node (lf 120409073885339) (lf 68723570745373) (lf 7181492323) (lf 3211631)) (node (lf 123708011454609) (lf 125908377247941) (lf 139104127639725) (lf 85772107743256)))) (node (node (node (node (lf 1597603) (lf 98966515908636) (lf 1597603) (lf 1597603)) (lf 10773348923200854310916) (lf 8560262142083443769540) (lf 62129856897071)) (node (node (lf 1433759) (lf 105565599039546) (lf 1433759) (lf 1433759)) (lf 8707655931444491223180) (lf 12544200349672429731908) (lf 3350935)) (node (node (lf 47830433718291) (lf 835663) (lf 47830433718291) (lf 47830433718291)) (lf 34638307680279) (lf 139103322218715) (lf 3408201)) (node (lf 1302559) (lf 139100905906333) (lf 56631493189671) (lf 3539325))) (node (node (node (lf 13221666949) (lf 10470015004) (lf 13221666949) (lf 13221666949)) (lf 8412526040113556504708) (lf 1053962173398220994) (lf 1085497268139327664)) (node (node (lf 14027202705) (lf 109964048269376) (lf 14027202705) (lf 14027202705)) (lf 16040583343) (lf 12617996333166656897094) (lf 3522835)) (node (node (lf 31337759301641) (lf 15301640278) (lf 31337759301641) (lf 31337759301641)) (lf 94905178124558541550665754) (lf 53332690034775) (lf 3408215)) (node (lf 8191210140627843104918) (lf 105565935583390) (lf 15638241481) (lf 442375))) (node (node (node (lf 40133852274697) (lf 11543756844) (lf 40133852274697) (lf 40133852274697)) (lf 127554490237064) (lf 663631) (lf 2072701)) (node (node (lf 46731190542357) (lf 704579) (lf 46731190542357) (lf 46731190542357)) (lf 132504104607917) (lf 123709622493385) (lf 3522845)) (node (node (lf 972865490711134344) (lf 1032294) (lf 972865490711134344) (lf 972865490711134344)) (lf 33539064438813) (lf 123710025179345) (lf 3457381)) (node (lf 106113677910169) (lf 1613893) (lf 59930565189677) (lf 15033171975))) (node (node (node (lf 95118293049477) (lf 12080627764) (lf 95118293049477) (lf 95118293049477)) (lf 1053944579064430763) (lf 132506252353741) (lf 8523849793)) (node (node (lf 99516339658901) (lf 116561655005256) (lf 99516339658901) (lf 99516339658901)) (lf 11363464596172608782372) (lf 14967087323) (lf 3522869)) (node (lf 1286173) (lf 139101174472891) (lf 13134568226422340206660) (lf 3539313)) (node (lf 2617548835) (lf 8412634141899923931268) (lf 139104396091597) (lf 102264782405656))))) (node (node (node (node (node (lf 155653) (lf 10201194520) (lf 155653) (lf 155653)) (lf 11476967587) (lf 1646665) (lf 130307497500845)) (node (node (lf 253969) (lf 13422362678) (lf 253969) (lf 253969)) (lf 90673421184014633310388236) (lf 8265082710607389065360) (lf 8389533761)) (node (node (lf 99516339626117) (lf 131954818023496) (lf 99516339626117) (lf 99516339626117)) (lf 103915996881045) (lf 68725718605909) (lf 3522871)) (node (lf 85837127663781805736230924) (lf 139100906021037) (lf 13134568226422339960868) (lf 3506547))) (node (node (node (lf 2483101701) (lf 13087506460) (lf 2483101701) (lf 2483101701)) (lf 125905692565667) (lf 647245) (lf 131407344681134)) (node (node (lf 1140957193) (lf 13893058618) (lf 1140957193) (lf 1140957193)) (lf 3154468903) (lf 121510599237829) (lf 3514795)) (node (node (lf 47832446984211) (lf 16913129596) (lf 47832446984211) (lf 47832446984211)) (lf 11437233557518980268054) (lf 123709890928845) (lf 3244363)) (node (lf 6375596055) (lf 35738356244535) (lf 13208364209366475784230) (lf 3473791))) (node (node (node (lf 188423) (lf 13087637548) (lf 188423) (lf 188423)) (lf 10847144907794593103878) (lf 5167947789) (lf 811059)) (node (node (lf 10134659219) (lf 123158187999296) (lf 10134659219) (lf 10134659219)) (lf 62126769446957) (lf 1777753) (lf 3424537)) (node (node (lf 84628054252200188107194376) (lf 125359358771296) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 855787295844155546) (lf 52232909938719) (lf 3359067)) (node (lf 18143888220177) (lf 869299194305052832) (lf 1925227) (lf 12886007872))) (node (node (node (lf 13490004101) (lf 13087703092) (lf 13490004101) (lf 13490004101)) (lf 32438613270563) (lf 1695943) (lf 16980476092)) (node (node (lf 46731190509573) (lf 15302418532) (lf 46731190509573) (lf 46731190509573)) (lf 8855301943827497320592) (lf 14564368537) (lf 3309863)) (node (lf 50031738724379) (lf 68723839311925) (lf 1013431976714764448) (lf 3424615)) (node (lf 123705863938201) (lf 55530236715013) (lf 68726792429613) (lf 1106022)))) (node (node (node (node (lf 1204357) (lf 123155503644696) (lf 1204357) (lf 1204357)) (lf 29140078338083) (lf 99135754527527676485877768) (lf 8855504637150434525356)) (node (node (lf 9961593105864873607174) (lf 704566) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 130303739125901) (lf 6107603027) (lf 3195139)) (node (node (lf 6641530511650192507012) (lf 14228774996) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12148048020) (lf 68725987057693) (lf 3522875)) (node (lf 121506840682645) (lf 139101174472885) (lf 130307497435301) (lf 3187075))) (node (node (node (lf 10000343173) (lf 116558702215196) (lf 10000343173) (lf 10000343173)) (lf 15369347237) (lf 1695949) (lf 7584211025)) (node (node (lf 5435957257) (lf 125356808634426) (lf 5435957257) (lf 5435957257)) (lf 12819243183) (lf 120960776315076) (lf 3178761)) (node (node (lf 87421443301523) (lf 123159530176596) (lf 87421443301523) (lf 87421443301523)) (lf 31339772813337) (lf 123709890863261) (lf 3375445)) (node (lf 12819112095) (lf 34638576148511) (lf 62129454243913) (lf 10201653272))) (node (node (node (lf 1237127) (lf 116559775957036) (lf 1237127) (lf 1237127)) (lf 15637733513) (lf 14832738501) (lf 1900760)) (node (node (lf 1220629) (lf 138551351017536) (lf 1220629) (lf 1220629)) (lf 12953460911) (lf 53332287348809) (lf 3195163)) (node (node (lf 88520954912905) (lf 15033417824) (lf 88520954912905) (lf 88520954912905)) (lf 35738222026805) (lf 122610177917086) (lf 3375457)) (node (lf 35736342700049) (lf 106115489988768) (lf 16040960235) (lf 13422878792))) (node (node (node (lf 7379382255801213173892) (lf 116560312827956) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 102816082665643) (lf 53331750395977) (lf 8523833439)) (node (node (lf 86321931657363) (lf 16107724912) (lf 86321931657363) (lf 86321931657363)) (lf 3691405347) (lf 1008925627771322520) (lf 3457325)) (node (lf 87421711769747) (lf 33538661785629) (lf 6913040483) (lf 3391851)) (node (lf 106113677861009) (lf 125907840344261) (lf 132507057873069) (lf 16912539772)))) (node (node (node (node (lf 1335431) (lf 138548666662936) (lf 1335431) (lf 1335431)) (lf 55528894341157) (lf 119310502109321) (lf 1957999)) (node (node (lf 1695889) (lf 16107044918) (lf 1695889) (lf 1695889)) (lf 130303739076749) (lf 1744981) (lf 3285391)) (node (node (lf 7822230220957885309060) (lf 15034081376) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 34638441930791) (lf 68725718491165) (lf 3522881)) (node (lf 8117414157133615939724) (lf 103915996946589) (lf 1062977070777794724) (lf 3416479))) (node (node (node (lf 11074117765) (lf 10469818396) (lf 11074117765) (lf 11074117765)) (lf 99517413499013) (lf 1925327) (lf 1085498367919587504)) (node (node (lf 14026940553) (lf 12483280954) (lf 14026940553) (lf 14026940553)) (lf 16040452267) (lf 990910679573102740) (lf 3211535)) (node (node (lf 1253401) (lf 138552693194836) (lf 1253401) (lf 1253401)) (lf 67624193466427) (lf 139103053652125) (lf 3490133)) (node (lf 12819095703) (lf 106115691405487) (lf 16175145189) (lf 11543830572))) (node (node (node (lf 13745036271621) (lf 11543560236) (lf 13745036271621) (lf 13745036271621)) (lf 96768164659336) (lf 14832738445) (lf 8523833403)) (node (node (lf 46732801122323) (lf 1695939) (lf 46732801122323) (lf 46732801122323)) (lf 11879686289) (lf 53332287332377) (lf 3440925)) (node (node (lf 720660063086346376) (lf 15301853284) (lf 720660063086346376) (lf 720660063086346376)) (lf 33539064504365) (lf 53332690051105) (lf 3375461)) (node (lf 88521357631641) (lf 811075) (lf 1941613) (lf 14228185172))) (node (node (node (lf 42334217805837) (lf 12080431156) (lf 42334217805837) (lf 42334217805837)) (lf 102816082649251) (lf 62127843385361) (lf 14093884496544365527102)) (node (node (lf 117108525670547) (lf 1597566) (lf 117108525670547) (lf 117108525670547)) (lf 1482805) (lf 6241869851) (lf 3424565)) (node (lf 120409073868947) (lf 106115557187765) (lf 6913024035) (lf 3375473)) (node (lf 7084274890716363292816) (lf 125908377182341) (lf 139104396091621) (lf 94568200896536)))) (node (node (node (node (lf 873787397950718084) (lf 10469425180) (lf 873787397950718084) (lf 873787397950718084)) (lf 11611185315) (lf 8560226109437932765320) (lf 69826438324327)) (node (node (lf 1695903) (lf 12482797626) (lf 1695903) (lf 1695903)) (lf 8707709976289488486540) (lf 12544200349672429731860) (lf 3416479)) (node (node (lf 30238650343447) (lf 1695846) (lf 30238650343447) (lf 30238650343447)) (lf 30239992635415) (lf 123709890977949) (lf 3424585)) (node (lf 2214846491) (lf 7084401006900703232156) (lf 13208364209916567371846) (lf 3359103))) (node (node (node (lf 13221798021) (lf 98967589650476) (lf 13221798021) (lf 13221798021)) (lf 1368103) (lf 1679437) (lf 1007715)) (node (node (lf 1204243) (lf 12885549120) (lf 1204243) (lf 1204243)) (lf 8781505959783715651750) (lf 12617996333166656897046) (lf 3178773)) (node (node (lf 84628054144109948558278664) (lf 835670) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 105015911211163) (lf 69825498701915) (lf 3424599)) (node (lf 1318945) (lf 105565935485086) (lf 16175145161) (lf 1105974))) (node (node (node (lf 9739988966106397196292) (lf 12080037940) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 127555161342088) (lf 647239) (lf 68727731888189)) (node (node (lf 29138736029701) (lf 1597526) (lf 29138736029701) (lf 29138736029701)) (lf 12953460881) (lf 15101272277) (lf 3178785)) (node (node (lf 972865490711117960) (lf 138554572243056) (lf 972865490711117960) (lf 972865490711117960)) (lf 68723570860077) (lf 123709890961617) (lf 3506533)) (node (lf 123705863954585) (lf 46734412161093) (lf 68727060930661) (lf 15033491552))) (node (node (node (lf 112711552966797) (lf 12482723894) (lf 112711552966797) (lf 112711552966797)) (lf 1417261) (lf 132506252353737) (lf 8523751521)) (node (node (lf 117108525703317) (lf 13422477384) (lf 117108525703317) (lf 117108525703317)) (lf 11363464596172608782356) (lf 14832853147) (lf 3359031)) (node (lf 51129237069845) (lf 103916399665325) (lf 13134568226422340206628) (lf 3359091)) (node (lf 2886000675) (lf 8412670170696942895236) (lf 139104396091565) (lf 105563317338136))))) (node (node (node (node (node (lf 286725) (lf 13892780056) (lf 286725) (lf 286725)) (lf 11476983971) (lf 44535120453701) (lf 139104127393965)) (node (node (lf 647185) (lf 647222) (lf 647185) (lf 647185)) (lf 90673421238059478307602444) (lf 8855378520966094717072) (lf 8389402689)) (node (node (lf 117108525670533) (lf 138551887888456) (lf 117108525670533) (lf 117108525670533)) (lf 103366241058964) (lf 51133398294557) (lf 3359035)) (node (lf 103914386186389) (lf 139100906021021) (lf 130307766132933) (lf 3539315))) (node (node (node (lf 4630585349) (lf 109961632350236) (lf 4630585349) (lf 4630585349)) (lf 125906229436579) (lf 745551) (lf 1974385)) (node (node (lf 5435957261) (lf 116560715481146) (lf 5435957261) (lf 5435957261)) (lf 4228243495) (lf 121510599237781) (lf 3522821)) (node (node (lf 47832447049751) (lf 1032271) (lf 47832447049751) (lf 47832447049751)) (lf 11437260579666835849238) (lf 139103322218709) (lf 3260747)) (node (lf 6375858207) (lf 69823350956091) (lf 1908841) (lf 3506559))) (node (node (node (lf 319495) (lf 109962706092076) (lf 319495) (lf 319495)) (lf 11745419427) (lf 14027432133) (lf 679987)) (node (node (lf 10403094675) (lf 125357211287616) (lf 10403094675) (lf 10403094675)) (lf 62125695672337) (lf 53332287348821) (lf 3473689)) (node (node (lf 88520954929289) (lf 15033221216) (lf 88520954929289) (lf 88520954929289)) (lf 103366643761306) (lf 69825364418591) (lf 3277149)) (node (lf 35736342732825) (lf 106115624304816) (lf 7449976939) (lf 1105987))) (node (node (node (lf 10268844169) (lf 109963242962996) (lf 10268844169) (lf 10268844169)) (lf 58827831877675) (lf 1827023) (lf 16980345020)) (node (node (lf 46732801187861) (lf 835651) (lf 46732801187861) (lf 46732801187861)) (lf 3691421747) (lf 15101272265) (lf 3309867)) (node (lf 10404224882845128286226) (lf 35738221912093) (lf 1013431976714698912) (lf 3457383)) (node (lf 106113677893777) (lf 55531042086981) (lf 59930162339885) (lf 16107044871)))) (node (node (node (node (lf 1335429) (lf 125354526933016) (lf 1335429) (lf 1335429)) (lf 55528357404707) (lf 119311039013061) (lf 9298240007368015970476)) (node (node (lf 1187975) (lf 15033172022) (lf 1187975) (lf 1187975)) (lf 103915728511141) (lf 5704933395) (lf 3219847)) (node (node (lf 7822122132367603810436) (lf 704591) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 103366241058964) (lf 68725718556749) (lf 3375425)) (node (lf 6936696433977169445004) (lf 106115557073053) (lf 129757943210180) (lf 3219847))) (node (node (node (lf 11074084997) (lf 10469687324) (lf 11074084997) (lf 11074084997)) (lf 12148056197) (lf 1794253) (lf 111225344864161882050265136)) (node (node (lf 10805715085) (lf 12483084346) (lf 10805715085) (lf 10805715085)) (lf 16040468655) (lf 120960776315028) (lf 3211529)) (node (node (lf 83573018345606) (lf 125358553464916) (lf 83573018345606) (lf 83573018345606)) (lf 35737953558553) (lf 139103322218653) (lf 3391829)) (node (lf 14966595743) (lf 69823216705591) (lf 62129454227529) (lf 10469212167))) (node (node (node (lf 1368199) (lf 11543429164) (lf 1368199) (lf 1368199)) (lf 11879620745) (lf 15906480325) (lf 8523849851)) (node (node (lf 15944596496403) (lf 12885934144) (lf 15944596496403) (lf 15944596496403)) (lf 16174686383) (lf 53332287348761) (lf 3244315)) (node (node (lf 119307817394325) (lf 15301656676) (lf 119307817394325) (lf 119307817394325)) (lf 35738222026797) (lf 1843297) (lf 3408225)) (node (lf 53328528744465) (lf 565315) (lf 15906726059) (lf 1105999))) (node (node (node (lf 1155085) (lf 12080300084) (lf 1155085) (lf 1155085)) (lf 102815948431523) (lf 62127843418185) (lf 8523735135)) (node (node (lf 99516071190675) (lf 16912449603) (lf 99516071190675) (lf 99516071190675)) (lf 3691405331) (lf 1794139) (lf 3522861)) (node (lf 102815008792731) (lf 68723570810925) (lf 7181475939) (lf 3441003)) (node (lf 123705863905425) (lf 125908377215173) (lf 139104127639781) (lf 1032199)))) (node (node (node (node (lf 1335443) (lf 10201579544) (lf 1335443) (lf 1335443)) (lf 55528357404677) (lf 128106595131529) (lf 62129856929895)) (node (node (lf 1302663) (lf 16912449590) (lf 1302663) (lf 1302663)) (lf 6936768500368374268044) (lf 48933972369429) (lf 3293443)) (node (node (lf 1237015) (lf 15301640271) (lf 1237015) (lf 1237015)) (lf 34638441930775) (lf 105181121531399715726917660) (lf 3547567)) (node (lf 8117414155484147122316) (lf 139100905971885) (lf 57731273252903) (lf 3441021))) (node (node (node (lf 13221601413) (lf 131951865233436) (lf 13221601413) (lf 13221601413)) (lf 125905692565637) (lf 1794243) (lf 8892402629997261095088)) (node (node (lf 11879587985) (lf 12885450816) (lf 11879587985) (lf 11879587985)) (lf 12819226791) (lf 48934106587159) (lf 3244303)) (node (node (lf 13745439023113) (lf 14228111444) (lf 13745439023113) (lf 13745439023113)) (lf 94902964506261946789871642) (lf 8265136760400524181660) (lf 3539285)) (node (lf 14966579351) (lf 106115691405471) (lf 15638241481) (lf 12080021511))) (node (node (node (lf 40133315338245) (lf 131952938975276) (lf 40133315338245) (lf 40133315338245)) (lf 127555161342116) (lf 15906480269) (lf 8255266875)) (node (node (lf 15944596496389) (lf 14227767363) (lf 15944596496389) (lf 15944596496389)) (lf 16174686381) (lf 48933972287513) (lf 3473693)) (node (node (lf 972865490711134356) (lf 16107044966) (lf 972865490711134356) (lf 972865490711134356)) (lf 33539064504349) (lf 106389051217826615441096736) (lf 3391845)) (node (lf 106113677910173) (lf 1614019) (lf 62129722712109) (lf 704519))) (node (node (node (lf 86321394720901) (lf 131953475846196) (lf 86321394720901) (lf 86321394720901)) (lf 129205167022243) (lf 101553901350691461298487312) (lf 8523849841)) (node (node (lf 117110136283283) (lf 13422420040) (lf 117110136283283) (lf 117110136283283)) (lf 31339638464533) (lf 6107586587) (lf 3473717)) (node (lf 981871590655615122) (lf 106115557187757) (lf 1876069) (lf 3408241)) (node (lf 8264866511433774596240) (lf 8412670172896167502018) (lf 132507057823949) (lf 98966247473176)))) (node (node (node (node (lf 1089541) (lf 102265050841116) (lf 1089541) (lf 1089541)) (lf 12148056227) (lf 8560262138234951729288) (lf 69826438291503)) (node (node (lf 1695919) (lf 13087752250) (lf 1695919) (lf 1695919)) (lf 8707709974640019669132) (lf 12544182333624451366932) (lf 3449251)) (node (node (lf 47830836387863) (lf 16107044943) (lf 47830836387863) (lf 47830836387863)) (lf 34638307581975) (lf 139103053766869) (lf 3457353)) (node (lf 4228128799) (lf 9298010295745849426076) (lf 13208364209916567371814) (lf 3383707))) (node (node (node (lf 7231862348606289805445) (lf 11543167020) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56628540137507) (lf 7315529805) (lf 1007699)) (node (node (lf 1812111379) (lf 13893107776) (lf 1812111379) (lf 1812111379)) (lf 1450033) (lf 12617969311018801217558) (lf 3211543)) (node (node (lf 84628054252200188107210772) (lf 16107044950) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 855787295844155546) (lf 69825498701911) (lf 3473751)) (node (lf 18144022470681) (lf 105015844126878) (lf 1974505) (lf 12482723847))) (node (node (node (lf 9740205138888510980100) (lf 102266661453876) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 127555161325704) (lf 778319) (lf 14020088513050138345532)) (node (node (lf 46730922074117) (lf 15033172035) (lf 46730922074117) (lf 46730922074117)) (lf 16174817457) (lf 123709622493337) (lf 3391779)) (node (node (lf 1269787) (lf 16107159664) (lf 1269787) (lf 1269787)) (lf 68723570860061) (lf 123709890961569) (lf 3539301)) (node (lf 123708011454623) (lf 55530505183301) (lf 62129722662957) (lf 15301640199))) (node (node (node (lf 774704907479523460) (lf 12885426230) (lf 774704907479523460) (lf 774704907479523460)) (lf 26941055131685) (lf 123709085524113) (lf 8523751489)) (node (node (lf 99516071190661) (lf 123158724870216) (lf 99516071190661) (lf 99516071190661)) (lf 11363446580124630417428) (lf 122060556427418) (lf 3408183)) (node (lf 51129505521677) (lf 103916399665309) (lf 107598382910851810972958756) (lf 3391859)) (node (lf 3422871587) (lf 8412670172895966150788) (lf 132507057627309) (lf 10201096216))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 116558433779736) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 93469629776035) (lf 99135754527527676485877828) (lf 9298240007368016167116)) (node (node (lf 647199) (lf 1695798) (lf 647199) (lf 647199)) (lf 130304007577771) (lf 8855446076609906966672) (lf 7584096321)) (node (node (lf 117110136348821) (lf 13422805064) (lf 117110136348821) (lf 117110136348821)) (lf 12617949348) (lf 68725987057749) (lf 3391803)) (node (lf 121506572230805) (lf 106115557138605) (lf 130307766132901) (lf 3252619))) (node (node (node (lf 4630814725) (lf 10469629980) (lf 4630814725) (lf 4630814725)) (lf 12148121765) (lf 876623) (lf 7584211053)) (node (node (lf 2214731785) (lf 12482953274) (lf 2214731785) (lf 2214731785)) (lf 7449468967) (lf 119311307415701) (lf 3547567)) (node (node (lf 84022336846697872777953286) (lf 1695870) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11437260579116744491030) (lf 123709890928797) (lf 3342667)) (node (lf 10805829787) (lf 69823350956087) (lf 62129454243941) (lf 3539327))) (node (node (node (lf 581639) (lf 11543371820) (lf 581639) (lf 581639)) (lf 95668720124038) (lf 14832771277) (lf 1666398938913718322)) (node (node (lf 10403111059) (lf 12885737536) (lf 10403111059) (lf 10403111059)) (lf 11879702701) (lf 48934106603593) (lf 3490073)) (node (node (lf 119307817394327) (lf 131956428636256) (lf 119307817394327) (lf 119307817394327)) (lf 104466155389082) (lf 105785658228184424664121374) (lf 3211615)) (node (lf 53328528777241) (lf 106115624304800) (lf 7315742763) (lf 1597575))) (node (node (node (lf 13490069641) (lf 12080242740) (lf 13490069641) (lf 13490069641)) (lf 10994736874783114616866) (lf 1958095) (lf 139104060407996)) (node (node (lf 46732801122309) (lf 1597542) (lf 46732801122309) (lf 46732801122309)) (lf 3959857203) (lf 15101272217) (lf 3326251)) (node (lf 10404368998033204142098) (lf 68723839311917) (lf 1013431976446263456) (lf 3506535)) (node (lf 123705863938193) (lf 55531042021381) (lf 132507057873125) (lf 16107233392)))) (node (node (node (node (lf 1597573) (lf 10201382936) (lf 1597573) (lf 1597573)) (lf 55528894275619) (lf 128107132035269) (lf 9298226494919463764140)) (node (node (lf 1302673) (lf 15301640246) (lf 1302673) (lf 1302673)) (lf 130304812916909) (lf 6107619411) (lf 3227907)) (node (node (lf 7822230220957885309074) (lf 1695830) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 103366241058964) (lf 51132995575837) (lf 3408193)) (node (lf 8117288054694580748428) (lf 139101174472877) (lf 129757943210148) (lf 3375485))) (node (node (node (lf 13221568645) (lf 123155772080156) (lf 13221568645) (lf 13221568645)) (lf 15369412773) (lf 1925325) (lf 132507192107217)) (node (node (lf 10805715081) (lf 131953878499386) (lf 10805715081) (lf 10805715081)) (lf 11745452199) (lf 118761551593620) (lf 3227913)) (node (node (lf 86871620378758) (lf 14227914836) (lf 86871620378758) (lf 86871620378758)) (lf 35737953542169) (lf 139103053717709) (lf 3424597)) (node (lf 10671579287) (lf 69823216672815) (lf 16175145189) (lf 10470088732))) (node (node (node (lf 1630343) (lf 123156845821996) (lf 1630343) (lf 1630343)) (lf 15637815461) (lf 13758931085) (lf 8389615675)) (node (node (lf 29138736029715) (lf 13422362691) (lf 29138736029715) (lf 29138736029715)) (lf 132504104607919) (lf 48934106505241) (lf 3375389)) (node (node (lf 119307280490633) (lf 131956697071716) (lf 119307280490633) (lf 119307280490633)) (lf 35738222026781) (lf 53332690051153) (lf 3490145)) (node (lf 53330676293657) (lf 581699) (lf 16040943787) (lf 1695879))) (node (node (node (lf 24740957921293) (lf 123157382692916) (lf 24740957921293) (lf 24740957921293)) (lf 129204227498147) (lf 62128917192777) (lf 8523604031)) (node (node (lf 117108257235091) (lf 16913031292) (lf 117108257235091) (lf 117108257235091)) (lf 3959840803) (lf 6376104027) (lf 3375413)) (node (lf 102814874558611) (lf 68723570810909) (lf 6778806307) (lf 3539307)) (node (lf 123708011454617) (lf 117111478853765) (lf 130307900350637) (lf 1106046)))) (node (node (node (node (lf 1597587) (lf 94568469331996) (lf 1597587) (lf 1597587)) (lf 55528894275589) (lf 119311039013001) (lf 69826572574823)) (node (node (lf 1433735) (lf 1032246) (lf 1433735) (lf 1433735)) (lf 8707709976289488486564) (lf 51132995624981) (lf 3326211)) (node (node (lf 30238247673875) (lf 15302516836) (lf 30238247673875) (lf 30238247673875)) (lf 31339772698647) (lf 123709890978005) (lf 3375433)) (node (lf 8117414157133615890572) (lf 139100905971869) (lf 61029808365639) (lf 3473789))) (node (node (node (lf 11074183301) (lf 138548935098396) (lf 11074183301) (lf 11074183301)) (lf 125906229436549) (lf 1925339) (lf 1085498367650955440)) (node (node (lf 14027071633) (lf 13087801408) (lf 14027071633) (lf 14027071633)) (lf 16040452263) (lf 52232641470487) (lf 3293455)) (node (node (lf 31337759301653) (lf 15033172054) (lf 31337759301653) (lf 31337759301653)) (lf 94905178124558541550665770) (lf 1826911) (lf 3359063)) (node (lf 14966841503) (lf 105565935583406) (lf 1908965) (lf 12080701492))) (node (node (node (lf 40133852209157) (lf 138550008840236) (lf 40133852209157) (lf 40133852209157)) (lf 1044931881714614408) (lf 8707854109071898083468) (lf 8255135803)) (node (node (lf 29139004497941) (lf 14228676692) (lf 29139004497941) (lf 29139004497941)) (lf 106114751766673) (lf 53332287234073) (lf 3490077)) (node (node (lf 972861642219094152) (lf 16912449638) (lf 972861642219094152) (lf 972861642219094152)) (lf 68723570860085) (lf 123710025212065) (lf 3424613)) (node (lf 123705863954589) (lf 1630403) (lf 68726792478821) (lf 1106006))) (node (node (node (lf 95118293082253) (lf 138550545711156) (lf 95118293082253) (lf 95118293082253)) (lf 1053937981860438178) (lf 123709085556937) (lf 8523849825)) (node (node (lf 86321931657349) (lf 13893173320) (lf 86321931657349) (lf 86321931657349)) (lf 93089501971846011145191444) (lf 104576584825608357357961242) (lf 3506485)) (node (lf 981886983952629915) (lf 106115557187741) (lf 59930162520101) (lf 3482023)) (node (lf 1335331) (lf 7822338331541218279556) (lf 132507057823917) (lf 10200989720)))) (node (node (node (node (lf 872488965) (lf 105563585773596) (lf 872488965) (lf 872488965)) (lf 15369281699) (lf 8560262142083443769480) (lf 110621361578709332567638062)) (node (node (lf 927837191354318982) (lf 109963645616186) (lf 927837191354318982) (lf 927837191354318982)) (lf 8707709976289488437388) (lf 12544200348022960848916) (lf 3482023)) (node (node (lf 47832447000599) (lf 16107823216) (lf 47832447000599) (lf 47832447000599)) (lf 11437260579666835947558) (lf 121510733455517) (lf 3490121)) (node (lf 2080595991) (lf 9298023808193998979228) (lf 13208337187768711561254) (lf 3408255))) (node (node (node (lf 1105927) (lf 102266124582956) (lf 1105927) (lf 1105927)) (lf 56628540203047) (lf 5436448781) (lf 1007667)) (node (node (lf 5570256915) (lf 116561118134336) (lf 5570256915) (lf 5570256915)) (lf 35737416622125) (lf 12617996333166656798742) (lf 3375385)) (node (node (lf 84628054252196339615170568) (lf 16912449622) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 104466222637226) (lf 53332690001951) (lf 3490135)) (node (lf 35736342749209) (lf 1581121) (lf 16175145161) (lf 12483354682))) (node (node (node (lf 9731907717) (lf 105565196386356) (lf 9731907717) (lf 9731907717)) (lf 1400875) (lf 909391) (lf 139104127525053)) (node (node (lf 46732801155093) (lf 15033983072) (lf 46732801155093) (lf 46732801155093)) (lf 16174686353) (lf 14564368585) (lf 3178789)) (node (node (lf 32437673631771) (lf 16912466044) (lf 32437673631771) (lf 32437673631771)) (lf 35738221977645) (lf 123709622460577) (lf 3359079)) (node (lf 88521223381137) (lf 55531042054213) (lf 68727060930605) (lf 15301927012))) (node (node (node (lf 918820095555379332) (lf 548918) (lf 918820095555379332) (lf 918820095555379332)) (lf 59926403964965) (lf 132505178546321) (lf 8523620417)) (node (node (lf 117108257235077) (lf 125357748158536) (lf 117108257235077) (lf 117108257235077)) (lf 11363464594523139899412) (lf 1810525) (lf 3473719)) (node (lf 85835946946058649289785356) (lf 139100906021045) (lf 13134550210374361710628) (lf 3424627)) (node (lf 87650737709102135901454371) (lf 56630687899719) (lf 139104127590605) (lf 13087473688))))))
set_option maxRecDepth 524288 in
private def p2460968 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15405380a9022a0574094828310021fcc1b589ff0b7e16e4408880f13ca20324ffc01d00a2007c0128021004602840298055014e02a408a815d02520a0c3f9880106d627864f08991100d278651689bf93e2202a3cbc7770f2d1b5612e830705ba20441a4838b102614442ef86d485071fd43fd88010b8227e440382830fe60b44113825c9323137c3254283900217043d587f50ff620140bc84931322027c14189bf045e09244068a2310260e2c1e581ab078926fe185810d002a091a141c7f5100217043fd89e10506288c12f88130716192c272880b101214244df834506b21fe24c8c2cb04ba096c11782b5101a288c4c8881282530154094897b941622e21f4c21b058e091412b4305889e01fa102c75d0df20bf20b4c41f083a0fa4243412982d2282c02a801d00a202840bc88d10f96081443288f7022a029c0118021004a007c18285a50b6e23fc480856b0afe1d5c3ac869d0d3e1b4c398896711fa04a450d88f9120a0e3c4bd496783de139c0ac430580aa1f2c46882d1022a014400e825d0436006c18288f909c627fa182c055003a0144050817911a21f2c102886505a223dc08a80a700460084012801f060a027c0ec815909ce23f4516834906aa0f0c1da889e860b015400e8051014205e446887cb040a2194168825d045623fc12d80230042009415b82b511062404172856b060a240c2d3857f0eb21a7c37a873105fe04a41a488fd03de0f0a182c63305220f12102c2d11402089c1c38a37060a08144b34a3b87aa0f5c20e4a39930215fa51bc295052e115403f4a35856a027a094c0a700a6020c0118021004a007c0018001145a142424f835509ea12240944a33876a027a4ddc7590eee1cc20b4c1150152029c02a80230042009400f8051141622e44228169137621941b58a2b8b6e16f447f890313ca24024ddc7cb11a20bcc51589bb120905a602a88450152029c0118021004a007c0b4884510ca0dac32584e309ce23e451688fc82d30bcc0b44a31855606ac04f4a2f88c2118c20f4a2d8a12060c369869d0de61cbc17f8645093d1b6635386d88dd71ddc37549bb93be288c4dd416991a21f2c4328a2b120a26c41b885e302d2278a515c38b12c526c647f89c713620c2a514c3ed0b21289e165809e8eab1e4c3aa4a25843a0c1a511c3710bc6144436ac6d5050928861c58306943f17ec3314a1d883e107422283fc94370dbc28581829433122424e4a1789d228562da864a8dab060c37587770da9284e1b785110cb928462bf81698ad62402094c12902d2283e35e878d0d950a0e12d82dd1022177414185a7101d28361c58308941717044ee4a0981da0c224eec4e90c950a0e2c189dd0505281e3c486e8940b13a40ac4a0394060b4416a88c89407210416e885494030b44113825293fb03b4064470f8c02198a17bc36113fa0bdc4b6870e93ff03bc0ab49fd86c20f024fdc395060d27e626f89f78b82192a46bc8d7003527d623d841e93bf21944ef88f893e716e44f8c4e50c95271e4e3886493df0fb42c649eb8fa6242c04f49e988f615a24f2c56b0bba169c14289dd0af9278e142858113bb1ba444ec7890ead1efe44e87bf003527661c589c3845e0c1a4dfc1830da61b5434e869f0e5e1bac14289eb1386178c2ee89e913b2277446887cb117223e4482838b137d277627088bf13ba24c24e1c5d31386177c4f189e510ca21c443583ed0b7216324f2c9e5117223e448288ff07160404117830e93db0e2c33249e990021fec40889dd8b7e279a4ecc86510ea16fc4f449c393b2270c4ee89e5101a16c440849dd90e216c443a49c3938623fa4ecc9dd13b227a24f5c489093d27a642f887513cf0b7412d49d993ca276447f49e589c2276c49644e1820213840ab49df89c6277a4f1c80113c320342da89dc93bf04040ab49dd901a27643fa49db8b722766117825893af0b7431b49d58b6e192a4e9c13d0df71bec3ce86be93a3022c21486b30f1a1c824e7c4db139b149c256497b8cc619942f8897a9393136c4e449cb8a6219924e4c5250959271e11788fe8e9f1d443a749c581ea0c224e1c5b312051d8e3c487628e071a9c38149c18b6e163a3cdc79d0f3526fe183830901ea25aa4dec7a10e771e2439d49bb8b6e23fa37cc6a70df126e609f86f18de226de3c986c0936b266c37b49b381de12b24d8c8d1020203f42c8858f089a0fda0f6c1ed013d26be3bd86468d570b740ec83c880bb022c02e86b10f161aaa4d6c36d1357084c17c49a9840a091a4d3c1dd03e2027a4d1c5af134526961ec849c934717dc2c749a18912191a4cfc2e70cba0bec4cec9730f29266e351873293330b9c17d4997891223ea4cac5bd0c711e463c98790932708bc185499187160f124c7c23b131b082412a498b8ea61d7e3ce875e93131c344c3c79d0df526160c1818100e205840af8983800e022c345878d0d651a46003868f8d221a3a4c0c6f512ff1ddc3ac497d85ca0bea389c6a70e2525ee28e852f087125e63c9872c92ef001c214868f0f0e1c8a4bac5250cc125ce34e86f292e3120416f86368d2f001c34c869692df1bec190496d8f261bc20f3c1e703ae027a4b5c21d045a006a4b4c89f115622941ef849892cf03b400d4619823e133425e459d847e18642ce496587da12aa4b1c307061203b407e821d00352586194832d0fe9) (q (ReplayFast.packedGroup 6 0x154e2a9813c94ab0f7c2d6858294a7134c0e7813c94a30394525c5091495293e42c82130b4a15fc2b58958949713445254a4d87be2862525c3df0941292606f849c948f0e643344a45872207843348455032d1c9630286688d2710a434987248de701ec14f46c78b1e254a34fc7510d8d1a7637986f50d3a1a7c3ca87590cba18ec2bd429d870609c414e41ed93c608c412c858f0b22113401783f683b7076c0f64a438b4a15e42c1856b0426214a520c09105ae0ef41e44a3f81be0c0239bc79d0e6d28de1b682f89467031427d8174945f07ac16d83c894470dcc1834a1b8b6e1aee118825881d3001c07486890f161aea4f1c23107e616424c8c2cd013d25ae2f3858c92c703fc257474d85c20b3c04f472f85ce0d2c17c47218ad615ea36ac321063e048c11f823d13051a6e24484ba81571024055840687d3037c26a82fb0c8a127219ec653066d0a0e2bf81e393020be20b2c1e103c6230a054c2b7055a096a041c79500ab1e24397405385a2258a010c3ad0641007e0f783ca8003045405580a9014e015402980a100460084012801f00a2007400087210ff620042e08991100e05943fa808310260a0c1c483870fe21fcc36a8a2306790a0e3fa87ab0ffe20042e0899112d60c243f8810d018a0a0a041c5c10716020a19ec22f101905963ff87ab100a17044c888070006059417f83490106204c1b7836d06ae1fc43f987f905a205fc1f483c3067a0754135809e8107192c26184e50106202c404872d0cca205429e869b09fe1d342aa472180a6000402a89e310011b5e390842887d305b40b7809f07d2006a351c6a30dad278e2e089e289c30d2c27049df85a20f2a4e3c8c50be623224cbc23b040d258e10d82528eaf1aa438283388d9709b41a2469981f614c425646878d321c9a0bfc3b3146504a60d38341068a06ac50d4127858e027a000c001022a02a4053805500460084012801f00a2049c4e38115145e0bcc50588d10f96277c4b1834902fe1b4c34e872f0eae04a42618997093904a632589d50b4a1b2a093c11500aa008c010802500a200740948179024e282c34384e711fa19fc483468782b2192c0f185bd11fa1a1c4814a07870a199217bc33f030a0d1a094c0010152029c02a80a10046008400f8a0b10ca209417b88b9025205fc369869d0de6220c17282fe82531f2c47b834906aa0dac44f884505a20f2c1e281d90766027a000c053140e000402a8801025228dc3f84a3d81e20c2251bc7ab0ffe28d4405896b072e0e2440986850ff525ae184830701e225aa51ac5c113e1281e0008129022a02a402a80230042009400f8051145e271e07c815709d203e40ab84c305e623443e589df12c60c2c47d8349072e0e4c4e38489120a21142f1849d050a281c3974a2f94162092508c5310e670e4433240018252015402980a1004600840128051003a000409388010f5620143fd87f10fea17040018991100e2844272808310161ccc35186f705fe0d24516881105ba096c1e583c503aa28d2516c67b10292846029805513ee2002093c115141623443e588b9104a259c0f088fd02b2054c26184e301d623e447d801b09121274398869f0eb2049c2d285b70d97284447f4127824e240c2a4c2dd0403096c100825c824f19ec483400385ca1fda000c129022a015402980510a92200443288250002049c47c84e30005000602a8023004a1b2c32585a50b6e23fc48080010ad628e2365c05300aa200401080250986138c47c88fb0912000435ec9b5093915260298a0b0fea1524346c9610fed15262e0805300a21a3440384df0a911a360298021004a014400086f70d461ccc04185498a92204440287ab0ffe100440a841f0cfe11ec40545498cfa20520b2c6f70d461ccc3258083898612742448808800703ec0ab40018252014c04180230042000c000830105fa0d2c172854902c9127e1af836310ad049e09480530106008c01080250006000419481270d7a1a34365816702ca13d427982e70696127c515c9b505fd286e158809e8da318042c7414d8f261b42094c05500a6053440085c10251283e2f9858e93ff13fc33041f385aa17ec31c41ad8ac215a40d681f293fb0b5412e49e5889a112c330412980a6053402a88010252278e32584e51016278633f8814829b01545058129029a02a4053802300420bde4838883074e0b9419482f69363139c32547c78be619822a4ca0f024d0fae517841d083e0fac24344e187460f020a6c129015201540118025003e053427085c10f9513862e088d110ca16f44b18903069228ac42283950d0624120a6c129022a0154028801d09c205344ee8865044e0c1c12e839505aa2414341890289f3262c2bf416982d22872270c7c7009a013c3db87cb13b613842748a1c829b0074028801f004a00840508055014e04540ae812913c20efc054802313ba2344422886513be0d944b189b1144624140a6896b060603220a6c8d112c60dfc42288f704b20c2c154809f0c962404273814d0ad60edc4f181b90ba6152427c8660936326c443249e184b60974026820113ba234443289fd003504a602a8053025220042e0805302521fec4f282d1003a014400f80250042008c0508055014e02a408a815d0506200412e89e106920d541b787f910260d14144866293cb0074028801f004a008401180a100a6) (ReplayFast.packedGroup 6 0x13de24581630a0a1b6c27b4aed87a20f3424e4aeb8c02199a574c1bf034604f236dc48b09de126a29dc0df1519140624585010a7613da0e8c6db03a12b9e3d187650b352b96119830e87d7003c1f54ae3928a2b8c49d48e7917a239a571c4891535234600788d095c31d5438c4adf8eba15fa56ec5ff0bda23ae43488ea95b7073c0e2882e95b3221c00c800f002e1e0a560c97915352a9e39b86be9537134c06c8509093529fe0738976937b26f425c4a7d87be15fa2a9c11f0912134c37786f70e6e1a7c4cd8552948b15ac2cf45538e16154c24d48d3801e234a520c7cf05f905f62648489023e126c0be813c94770e3c3324a33909221542fc88d7801e235a479c0170ed523be246849a91d7006400b800f0efd239e00c8017001e1e02471c0df05f5237e2ee8a5491b7088418346c58e3a1b12372ca3d0f15001e00386e504cd235e00b80190e91234e00c80170f7d234600c80170ed90fae00c83ea916f09844c14881827e1bec010486387c21282421c899116227b442e48238e021cfc25e41af835e205c1a6881c8fff16442c7834f889a0fda0d7c34f06ca20fa063c1af018e04c23edc8dd12221f644c147d785a20f0a3e9c2e50dbe0bec3e7c96d0df91ebe228844d09611e7621a83408f27027c0b683428f1b13ec1a246df85ca0c82344c2e5063d10d60b9843487d7005c3be42198d121a4436f87230bc208620b4c3eb02d104a604a812880371f9c00d478b8fb61e2a3c4c7eb0f111e163d587848f071eec3c147818f861e023bfc7b70efd1df63e988d68eef1f5c3be476f8fc61dda3b6c7af0edd1dae3ef876c8ea31fbc3b547498f661d4238ac7cb0e910abe02682ae87af118c1eb44398f9e1c5200cc0190871003e0078438802f005c21c401b91d6006a3c5c8df00351e26477801a8f0b1ffc00d47839102006a3c0c8b700351dfe431801a8efb236c00d477791ce006a3b7c82300351db6471801a8ed723cc00d47519086006a3a4c8d100351c56469801a886b10d400d43d587aa006a045c7490115001e3a480068daf1e3436b468b8f1a1a2a352c78b0d49030638a80c080531c5401446ed8e2a1bb235cc7890d711c6e3c4871a8d6f1e4c35b46b18f261ac20ffc79303fd1c1e3c987068d2b1d4434a473f8ea21cfa38fc7510e3d1d963bb87648e3b1ddc38e44f78f3a13da323c7810c8d1d0e3c186468dbb1e1432346b98efe191a35bc77d0c8d17263b685c88d6b1dbc2e446b18ed6172227bc74309ed07fe36e81fe81831ae4060408b8d6e022a352c6b101151a8635a808a80531a9401446958d4200a2003c695000d28c61ed8a7e930b0d644c24169947605a2513c04b144d045e021811683db003c0f64a1d811e29024edc2d7158126a61e98a7c8253026c094405d94762872020c04100b91c2e264870a8c4714cc52244e186521382310c5bf154d0a762f8829c80430ba4010461f80d2276a120c0450481090e02282428a97117c30f454788ba151a02dc04100b511d622c847487ef0f541fb406b809201aa242c4610909120e2308482890f11842434131809604c2097c04b025d0abe15789a8848f013412343f587aa0fd21fcc3d507f10fee1ea83fa88cb119c310440188ca152a1ebc3d70801173e2338622825b012c09642b38566173a4d7c0491535061e0c38a328e17122408f84ba8e0b047c453468b8d16001a373c7150e151b3619c86ef05a71e7438240b5816a28c2093c2d3024d1a3e3ca865c8d0f1e744d743b984da0cfa0b3c167000e1a3c36643b7877202641db442988521a1c3734a6d94da0bea56bc06502a52b561b7835710392b4e0ba834095a307a41e54acf8a8a15044e846db81161ac43c586da959b184c3194acb8122023c1de4ac988ca11842b34ac7875a2572562c4fb06812b0e45488b30a7a229a560c08f03e229041ba83ca87fb0f541fe4abf8912126a55ec6130c6d2aee0d9809e9573112c2238418944f0f1c1e581b3144d2ade3278336956b0b6c5134ab38b66179c2c74ab188ce118431b4aaf891212f2556c5e30bbe253a35dc0630d75173e2e78276955708c42c74aa9843609b414a4aa785be019c12d4aa585ce0d5c17f4787891e14e425c46898f161a2400346af8f0e1aba551c407154312e439b8716953f17e43304a9d85a20f1254dc0af0056052c0354a9985f62a5e4da849a952b16f43254a9387be254a393c72708512a460a18a8f8de20bea546c2e706960bea545c2e506452a2628b84ac950f0e241874a858912131c1ef849d137615e2541c37d060d2a0627485c100d2107253fc5ab07c229f42cf859b047a18544bb4a7d8ae215cc4bb4a7b8a0e126a4c4c32d07460ba41e0898914d529e62dd89f094ef18f424d4a7585ca28da08bc11b022e260a539c2e505f926661ab899894e3141c4a54a6f92a608bc2c849a187be2682536c6450935020e32e8083093529a62de85b714d22572535c11f064129a62ed895294cf16dc2c8479787fe167a3acc2d70592027a364c7970eb11b0e3c486c28d4f1a9c3644a658b36189c2bd46b38d66022a531c6f1028529861ff8a5f8ad6166a52ec98105fd25be08383088d531aa408f896e94b718143794a5989fe12824dbc20906151c8e39184288e5b26dc39649a18ad615e23bdc56b091212744d0877b0e55295e20384990a9e12e23bdc79d0ef5))) (q (ReplayFast.packedGroup 6 0x19dc458412187be16a42b583ff134215fc3c380ab0b36167c2f085d7042e083c1538120974b2a5445781130cea22c25d1c48901be29ea5d0c02f007609625cfc05104b52e762db822b04a92e6e2d583ff0815297e2d3861714bd298630b8a609733176c4554b978b5e16425cac59f17272d7425f4b9187ee17fc2258666971f16442c785ff07ed274e4e986de971b2cac25f47bf81fa1efa5c5c22713f5030e0ac815b018604c25c4c48909712e1e203859b170b1d7c38b4b83822a05625c0c4b916ff19042cd45c581fe12bc01781568227044c44c85c5115219fc4594b7d8b5e163422282ad8c7218c415685ce96ef16345b4c58f13ca00ec1fb4b5b951e04f25abc2e501be154c4714ac387fe166a3dec51d0cc9044e3de85c5115222cc2de867b115d043e087800b0225226e0f282db07951ef6456887b0f7a217417285c51152226c4ee87f90656229c266811f0c96137c4528ac301be12242a98b4f16c6238c1d081bb06920f1a4b4c3230df604fa44dc89f10f61ef442e85c51152192c4538ac307fe25a41a48391103a226c07280d7114a138c3fc489b8986226c3fc84e3114a2d56284884291370b94195811f11360bea4b4c4c30cca198c27f896916aa22940728489103a12e4290873916ae25e45b44b5589c614c43fc80d7103925a627f84c305ca210c45284e30a3a2d543fc8b57107e0cac08f88ab04260bf444dcb7b097d210e244849b0cbe12e23dec87b0b8a0e2c32584c30cca13fc18488ad114e2b0c06584a5114a122424d872b0e6e1c2c25c87f907fe13a444f465f92f21ce22e2cb5b1156197c32584e5113e17142d488ac8cbf16942e085c5915a22cc5ad88ab1086229445384890cbe1ef444d88a1113e131c5bb83df0ba6198c330838f09fe20fc4b485e50b892d6e2db88a7108622944f9889f098e22b41ff865f16b60e2c42e83490912192c43d84e705ca1fe4195811f11c612f45bdc73f0ded210e32f84db10f619641df85251086234c3fc832b05ca28ec32586610cca12ac4e485d306920f642c280cb05f622ac37a897f1485234e29284db03de15a43258661095627242248585081e2cf232fc65f11a622945bac4db0c95234e46988ac93ff266c38048d3914e234c2e9889916ea139444f8b77115617cc4ff88ae96ef16a45bb4b758cbe192a5b3c0df0fa5197e46985d30b4a229c5ba88a50cbe2d6c45588ad16ce2dde2b58489098e2ddc1ef84ff0af22de64dd84988cbf22b4469865f16ea229445385a50ba6170444f8b770b6e22aa5bbc4c707fe12242b583df150a15e43a9875b0e6e1c7c25e84b9080e102429b8469026a158427387f896eb234c26d8525095627242c2844d00722dce2e083f896cb084c18048d391a625d445248d396ca234a4ffc67d11651716398897f0e3a1cac3af87370ad60ffc2bc84b90b3602ac2e2861d159d234e453848913fe169445588a30f7a226c4508661116622b427f85290a3215ac2e08b6911a6227c39587310b860f7c26383ff0e6e1d7c38e897f0af212e42cd8407015615042a2861d161310f44e849ff8926229c24489ff16112dc60e28b6f89362db6396813c96d71a1c3774b698912124c44f84c712d12d9e2e0889e9613229c32584c309ce139443d88ad0ff2227c4b4811f07fe2c243954b6596b616dc2c7822f04560e6c296866096ab198c33285f116a92d8e25d8aa702792d56451851d16a92d860e3813c96bf17cc3314b5d8e7e1d9a5adc6650cc614645ab4b598a4a19925abc8a30bda17fc4694b558a5e234a1b3c5b3141d0d461a8836696a726d417d4b45842e0bf2012c023004a2d125a8c16f06812d3e5358b2b0e152d3619480e5168d264616f89909697169406c85bd12b617042db890512ae2544314893e9693015c4c14b4786c20e9c3e9462987be15ac26a83ff150a286439587310ebe1c742cd8629080d0dee113837b060d0fa64b6897907d12d1635e82fc968716dc4a8442188f610825a0c52701f612b259fc7650dfd2cf601c83f89677123c24889768a8712f425f84910d22150a391c275040d150e39185430d4104864e887230a7e1a44090869a96730bac176868a86d30e2440e436786920d8c1b3836910ba20fc40e830704421b6e36d8308966f13ac3254b3587120c22599c49d0e5a04fa598c5790c821262597c47b09ca15a2596c4d509120ffc08f882306452cae39f87009653213c1c6882e964f20641c6883a964b205c51e874881e320cc08180f09647206c08187829433132450c4b2189922afa58fc15f037a060258ec4d314f514060b1850081e320cc078876e9637123424e4b1985e2123435b43ab85d2046c1d54b178c82167a58ac7230ade1a42410c7ad10422742589c35106ae217a588c48b093107060e0811b02812c3e1c48387102d2c3648a88e10fba2742585c05902852c2639b84bc960f0e241e341cb83961a82582c63d0caa195c3498726960701ec22b4b01854a0c8a1d5c3ab06412bfe4918019001e005c3c443eb92160faa479caf911e52bf647385f911912bee2fd860515ed2be62f985ff15ef247c00c800f002e006a479c94f122e17e400c800f11e52bd643a85f310e12bce17388e295e30ec41d786b28db703c408187be8a2b1b6c24d86930a292bbe07881030f091d161c58397103d1a4e24d84410939145634987450a29) (q (ReplayFast.packedGroup 6 0x24ac4a28c1b17a5307e312894b181a1a044af89ed07162e2c50689d90cc60c1c01b8451043a307c3a84b2382062c8a610cc1d0c15306e4f6838b141a13fc18386630196174c60d89bb1641307e3058a3d183b10dc29a4c1b841208bc5ff8942982b0cb4310867d112d304e1bf83409823206c1cb89e0964708b418749e1903628f41838309043a2c8a310c5c10c42192c2728c1313c23042609c3bf065a30345dfc67f1119283e1178a0e8c43170432584e509be2f7460a8c130c42230446188cb117e21f4244853d0e161ce44bc8a9b177e30663a28c1789fe19925dfc48916422a6c0658745061118862e0864b09ca137c310893d12b6251c44989310a7a27b4506870b09fe032c5df4c15902218843fd4c1397ba170432584e51826188433b88c28c43170432584e50c41304e2e0864b09ca2fa633b894697bb170432584e5119a2574310c2dd17ba0874609825b0c42105c31b86390b96173c04c82b917d1304e5f6824708fe026415a8be987920f141c481f497bb0b742e0864b09ca137c44f8bdd04ba018c5f44c11902229e440543fd889a0ff2607c897065621e2606c8cd065a225a605c2b104ed3026444832b10d5301e437832b11193016024804d04b52e7e19788be897719dc49a413b8656170432584e509be130c3db886b10da2f8c43788791032122408f853d17f603640e384bb02261d041d682e90d4e1c0c193813b04762e7a601c5c10c96139444688870f760e445fd8bfd0cf6224a0c5c5c10c960e4433283c50796226c0c58a0d0cf61edc43a8be302fe2ff2600c5db17ff15ac2d3857a97fb0f141e58acb0356027c15a82b904b6105c31b4bfb86f20f140bf83b300ce2fe612d8bf78402091a5fac67710f12fce464832f10e92fc6445832b10d92f8e434832b110d0e4e1c9830e92c325845f1887c92c30cbc4b04bef91260cac43a4bed8c7218dc15b85cb0b9d2fae33d88c297d30c1c1858389021a00541238099056a07d41e44be785d20eb41934be597ca2f9c49584cd12512f9e26984c9126d2f96403880b098a20225f1c85f06561fea5f0c4c30c9525864b0885a97bf1704034825c97bb1704033825c97b7036c02b814297b300bc1fe4bd78a222c825e9c94b12922ede33a8946976309540588258975f039406b8806974f0dbc1b088ca91a320a44684ba596be1f1c1a484ff15311b36173864f0d9a28da0b5c0eb0192054c0b581df013d2e7615882b5040d2e66112830693d30d6419c44d989b227a259ac3a10dbd2c562b68b14963b0e3c00fc2d1003d06a60ad81a902ad2b5629288a7895a12ac06583d914720c022fcc5330bf2199a0eac1e503a9227e16e82548de70b5437941d583aa027a229c191031a114c04046db8bd2198a1a8c1e10795044e459887b17620d44195885d065a226408988b1174a19dc36d84c3115222b426d84e5114e229444f8b1d0cbe2eea568c30b005601aa1a8c8b3022622c41a8867911311c8615e825a86a322cc08988b106a2217436d87210e562b4432588a7163a229433b84db11512b460898ad511611c8608988b111662b5439b898711660d4442e86db115a21ec59a8051176204cc325825b0402130c11d8247114e024404c82b5023e0f241e28323071219140fa84bd09ca0ffc44f46db82262f4c45843519166044c4588bd310f60b941a88b3500a22ec4568883f0db60f2c1e4838d0742207406b82fb0dde1bd44c3897f0d1208ec3904ad1966a01445cc825b04762b425ccc113174e22c256ac5bd176d2b4643d82e5166a01445d88113116209741048a750dde261c56846db90f60b941a88b3500a22ec436d881d01ae0bec37786f5130e25fc390823b15a31c14191472184b62e7412985a5173222ac104872111591b6e4598113116207a45d74351822622c41a88899069222cc36d885d06da2b5441f82d115a22eba36dc11311620d4444c88b30db62f4e16e8bb78cea22ba36dc11311620d4444c8349166a01441e283cb03560ef415a8a0104a620fc10e83710db6207259ac11311622cd444c867911652cd608988b1166a22a433b88b2966b044c4588b35174f16f45db4b35974e0d245d8887b0c96130c26d84e5114e229444f811f1372217459a813f115a1afc39b8bba974f044c4588ba705ba2ede5db88ae974f22cc5e98ba697ab00b40354bd397a62ec408988b115a20f2c40e81bb17aa229406c851102861b044bc8b21114d2f4e5d884c317a622a432585c1113e13545ea88a497a72ec426688a6963b2cd42448bb1022622c45908b1d0a2222a440e81e917a52cd65d880cb01b22cd440e49b98992047c17280df1372238a5eac4db174a22ca5e9c38907952f461ff84be8df71bec5354bcf8e8e151a5e6c527139a07a42558569020a2f2e22283f897930b642fb858d0b1e18e411a844507ed2f1e1ec84aa978b047c26783ff178212f4322864106462f0e59f859e97831d0439e87030eca0c8c321859e977f197c5904bbd8c8a12f25ddc11f07fe2aba5dcc0d101ba1a2a5dbc67511652ed6271864a97632ec43fc4ae18af22b8420341218e6e1d7c38e897f02412e6608988b10b7a16dc5cc88ae976322cc5d288b302262ec44584bb383c203ec0aa4bb189ce2ebe33b88a8975b25e424c4bab87c20f6e1ed89a88a7f16bc32545398a7e14e44e84ba98eca1cc25d3c8a90226) (ReplayFast.packedGroup 6 0x4cc09d85c1119a073c5fd834906c60d841a5835f12be20e408988591282047c2a989d314a60bf41d086bf0d8208244c3897906462c8411d84ff04aa2ec433382c7050e1e4a5fdc897026604ec5cacb5712812dfe51e8a2516461d42584c56b0b5215ea568c3b3068a080c13b4aa18a7a2d3a0b9c173002a002c21b879d18160d1254ec341068a0ecc13b4a7d8b560ffc522c7370ebe2dfc25e4a2d81be1aee1ef849c8b7316e435d49a58bda198a4c9c641134a16423cbcbb100d609622b0c2130bba2ffa27cc38f153904e61e283c70596075209bc10d02761a345168c0d09f230bc1a78c3f026e19ec61241378b56185c6138a6107fe1d843b387550e3e1cfc09b8c230ac2136c5e381388ac3149433a8bfa82730ffc267856b0b562e1c2048469027212fc29b85610af214942ed8bfa826f133c1ef8136869f16dc4ea822f13261c6c2c8858f094e0d3a38dc0390b211b8606c8a4a8c5f26ec52a457d86fe289227cc893065a23221dbc5a914890c4639b84b8848316a42b58a7c83af16a42b58796830b00ac185412d862e167a086cc370b7a04ec32584c30c5e0af416f82d50d1a06140eb89910332043411d812d04120874116822f0482200440a8809101e1fec3fb880d07fe0c5c2d4856b062230ec26d8807076e2aba188c3df1882201a120c5bd0c9628b46138c0d185e30fc188887d107a09041ef8c2309b62b42120c5bd10fa2a846178c3f0ad616a461383ff0c96130c27c859b0c3609042f2857d0eba1d6c376871f050a10fc20342418b7a21f4550887f110a30bc61f85a9184e0ffc022864b0986184c30e86e104821c6c0fd86e90502174c2f18631112a19842ad8ad18cfe3092550c34906ca278238dc71b0e7602ac2048acf183d1b8637086e30dae022c2a0848f154202aa188c56b0b520ffc02284c3065a047c11f823d06220c4c45a88bb0f0202ec3d58c2309b6271461283490a7a12fc60187410e721cf430d86e70eaa1c7433b88cb06fe1d1408986530672058c4b0857d01562c24203496187ba0f8c4bb47ab8ad616a41ef8bbb076f2f0c2bf41d78f861eec19687aa830b22f4402832d110d04362de8c370d1a18bc16f864b027604340968209045e06144068801102a202440787fb0b5215ac1ff859f0ec21d5433f880b09b629f44034185898628b46138c0d185e0ffc61f85a90ad606142cf8c230ece136c39f8c250a7a12fc08f81b98cfe21f20c2c3ff07be16a42b58960825b2b4412c410d8b7a30dc346862f059a192c261813b048e092400a800d144a0c2c09680cb187228b46138c0d185e0ffc5ca8b37021a308c1be81d7030a12241db81b90a6e12e439c897914320f641ef8591187d2e561ff84c309b6129c61285910a7a19fc462887d0b5215ac08f8b949873192c40a87fb1872310626d8c3b8cfe202a61cc7fb102a04341cb8acd8cf2204a4b0c59f026f1d843b389790e7e286409b8aae8c5f16f43258c37027630e426d862f08d211e45668c3b0d1b258434687fa987708bc4c9859100720fda317c6390c5e18da566c5bd0c9630e426d84c3186e04ec61d8a2d184e308c6178acd187f2314196888e959b0f7c1ff85a90ad62b845c385d3159930ee4008807101a20244078c3b07be0ffc2d4856b0c262b842e98632987b16a42b58ae098772004403880d1012203c1ef83ff0b5215ac5c34c39827616f461a4c378b7a04ec16e864b005a30d661a86330c6e11242418bed81222fb261ac62f0c7230dc04882b7186930de2e7842f09062fb60598bf892e325c4409462f8b9618bc2e78bed012230d60548bd597aa0952619c6330c6e112405b848292e30cac44a402d85ba30cc12a825b005a01ac04889710902173c2e5863898670b745f6855f09020f2415a8247001a01ac1004c3187be2cc22a8c753113a1cdc3ca84bf0aa21972617c8c7065a22420ffc2e90ad608f4131820d0b3e07fc3b04c2d897a30ae39f87428b93185413285c89853122428880d90105309e460832d11153096446832d1185308e444832d117d30762178c1c983f04e425f4bc38e7e1d6a193cbc3064d306e2ee821314ba2ffa601c3ff023e2e4c2cd4b318cba1e5402a889d16612ff61b6821305fd112e25784ad08960fe25fdc895065a232a516c8b9065a220a4dbc57f019626da4dfcb5d0979188612a802d04b5165e437832f11851406340895c8317193c041413b8b2e188460785970c42170409d864d0ca6044c28087b710d221dc0c589608a03165c195813b0ca6044c32685970c4217044b08be30f7622540c5c37917f60b6c1658a2c8277165c31085c1137e258409d832b17c2222c19587b9110a1eec5f185c10a7a27e460484890cee037c44a864b112219ec5f782dd17f6300c0898bfd10360b9c1a4838f038e142454d883d0e561cd439b85010d0e1be436c869b05fe060c08c821100e626a209dc5970c4225844df885b0cee21dc33d8bef05ba062c09d4b9f973e21aa4dfc5970c4217044f88c068b2f17044df86210b2e1fd2516c17f013e04a41e34597902a1704325880909be201c24484c3100a1eac33d867f0a7a19dc40887fb10260b743fb880f17f60b940898bfd0ca60eb41c887f101ca142424d88430e561e6c34385970ce518862e08621182a192c2728a2d1015305660a86210c4a170432584df09ca307c33d89371186)))) (q (q (ReplayFast.packedGroup 6 0xd3c1898305102a21e446682bd05be0b541668991039e01ac42c835f1312044c0b68169043e2e5c12c84a307e20abc0408347016a063a0b4c751019206cc1a382b304ee10bc2f384830c61028e41c81b5129609a413780a312ba16f45da889710f20b944a08815021a05a2051c89704de21e4172883904d206d44a5894101462054607816981ae2a3c23740a38c4a028c0da87ef07ae249c271816913aa112a0b4c5c100d2056c0b480b7083d11be60784108147225c137887905ca20e413481b5129625044ac80cb0146142c29c8329181e233440a84e301de1d4432585a50b8216dc483895307fe132c23782ff0dde1bdc37a875f0e3e25fc1db840b0ac208ec028805310b114e644b8941107206d4134826f10f2032c051894b0a16256418086ef0dee1bd43af869f12fe104440a84e30c9616942e085b7120e254c1ff856b14c9142e4ae85bd12960c4c466832906021bdc34f841102972ed440a40a384de21e40da889701460ca4466814b0627257416e8304829709bc0518c0f102a138c43c814b10b2084c285414b84de028c607881501de1d44271889710f20ca4466820905ca20e413481b5129625044ac82d117be241c265846f0b56052c189850b93aa254a189c9590b5606d44a5894109960ffc2b5859f0ece1c7c28083d909561a044af851d0a5e0e3c4ff82998be2198a0a5c95912820b445ef890707fe225c11d831304a6081c028814b04be09b420583cb11661c5c1c782d3156e257a051c2090196225c137887905ca20e413481b512961fbc1eb894112b224943f688f105f61bbc37b86f50ebe1a7c351871f0e9e25fc31589530ad6084c42c82990822205427180ef095613fc2858a8112ba241c2d3846f07fe132c2ce8b9b080e166c35783dd0c2a060c2aa80a30a71142e2b585bd05aa2f7c12a890704760ffc2d4859e8823047c2668b60860b16f432584df09c630d214cc959107206d44a582690196225c137887905ca0bec31589530ad61bd44bf86f70e3e1bbc3af898712820f6425486350822142c14c85d30af21654191811f0609142e4ac856b0b4e15e42e985db0cc2257a208c3d912b215ac44b82e505f61bd44bf86ef0ebe250420885a70b36189c2bc441185ca0bec4b987950dde1cdc41c895d0532174c2fd895f0a16197431e8619060b282c40a429992ba0b542e0863905aa104423f8257060a0abc14c463587b2254c2b5890707f20ffc26585a9089a1114280859b12ba184c2de82d50c6918ae2db8591094e192a280c46f0b56101a161c32317821bfc25e8765162d09be137883904d206d44a58941112e14044af839507160dfc42c88cd116607242918a9512ba0b0c4c4881502020c2c1178bb08a47250444b864909be138c40a8989057a0b0c61a895c8a0309bc41c8269036a252c4a088970c562164280830b0e46225c4a08839036a252c134826f0c562164280830b0412142c364894112b2225c29183d9095e130c26f84e3120e20541ff8b09023e1d4c2a887370c7a1862291c6850c9e044c1b985228e47178c364c22f12a51a162b585810d921972280c0cb01ea04043a8881503ee047c266814d021a14020a6c1c70a1624943f688f1027a1afc3608987029a060c0378685119a0dcc45982e9130a0ea4190462b870e148e34288cc84df28945d14269869209bc43c8269174509be1a4836f06d6257c42c86650cc617c428e852f13fd09a61a48309060e0884101885906e20d941ac895f119a044c3328345067e0ed40c341b5972a06d443c826906922892134cb6f09b6254c134895f0a4a198432584ab089a2dca134c4db152a257444b8941043a0c2c0808815023e256449389250fda23c45ba8907099e0ffc0fb84db0bb609a41ec83dd07c612ac27f8ad50b862cec25e87390e7a1e443b2865d076e193c11d8723022509a62ed85a907fe15ac2bc8ae10ea618ac52241db86fe19920dacb6f146a0bcc5ca801509b620e4225810b036a0d841b788cd11a6257a0dac01509b6225c0ed8329119a192c0f785bd04d2145c2918159090a159c20081b5036e259c12883c882b3023c032813102b109a62558bcb0ad1076e26d844b019625644a989070b5225041ff856b112e0b943f7892705f61bbc37a875f12fe0edc2cd823b0c26229c1048213040e2164134826f15aa12ac1fc844503b615a256ac5170a460062453c927114e15ec56a85170a46174c4af80190ba2178c137885897f70f8c10b857e8d5f06ec0998051014e056409881990d421abc02d83e3004615fa5cac4db107225044ac89250fda23c444b875101762dbc4a98b9517f621e41728b75120e112c2d480cb01de205408f8c0f178a2d6c26782fb047e08f40e181bd0dee1a8434f869100ae04fa5bac5c116e92fee3a884db01ea2ec64fb844a972b0d245d8887906de2e525d8c349174727143a84b9596b2257a5adc4cf16b52dbe2db8b7493c704cc2db89e31282256444b8a29120e16ac529cbc504761e5a4ffc9270032005c3a84793912e04cc09d8b950f26225c17287ef124e037c099813b0692294c0e3883916de257c3328139128213fc1d08b2113fe29aa5b7ca5303760d243c9836d13be2162529c349112e134c06f81330276294c4af894109a6037c5d1811f16d9294e099813b0cca250427f8489023e2dba3c9c89705ca1fbc49384d301be) (q (ReplayFast.packedGroup 6 0x139c483894b07fe052418580cb01f203f40a788390ffe254c525872b0ebe241c1a7825912a608ec1db414992b2250440a84e9120e0ffc273894b0986014c49a8489041208bc4a9856b0b520f7c2bf87530eb61cdc38f899b14ad04ae40a81b509d204ac0b488788257130c32484e905ea08244ac8941120e0ffc273894b00a624d424487ef124e24943f688f1112e0b94194818f119a254c118821f04561d4442c80bb049204ac032814f049a05440a480c907960f240ae8349074205fc459816b01ca039c41c839112be141c32783390dce1cd43a086dd09321e1c1ed416b85fe1bbc37b82d313360ce419a849d160a098c1f086968257014c49a889705ca250424487ef124e096c16582db013e0764095816b02a620e4065836b062509261048249048e0ad41e483c503c20d2441c80e506271424182ca9705fd0bd64838053126a25044ac889702d221e40c7895305bf16442c7844d07ee0034166c06114360ace12e82a9048d063e244856b0b52063a0b4c90700a624d41a7895307be05a2137c64f0a22020c2e985e30d8d06d60da881484a31a1c3a941b5836a073e505890680bb01740e0c0fd045a0c2a0dac1b510f2014c49a81c102d20f641ef8a6e82d307044a08053126a131c201848912b2225c0e7830b019603f424e872b02d21ffc4a941cf841208bc4a9856b0b5205a43a9857e838325040298935098e12244ac88970b4a16dc4a9856b07be05a43958753136e12720dac94100a624d42448959112e02d45058907098e16ac32585b712a615ac0c7c3df02d21cac3a9849d05ea15fa0b4c3ff0e6e1d7c25e8317076d02d654a895c80a7014c0b480b5181e20540a5c4e3031d02d60b48879029602d44a98053003a25044ac89250fda23c444b81b50986192426f84e309b6241c40a894b07fe16a45e2811f047608fc11e825900a209440e786bf027e07040678982839f261c39b86df097e12f40d281ce84a311c40e6840b0d8a05020dac0b512a605a443c8053003a1fbc1eb894112b2225c0c78815023e06d40658105007200ac41c84ab04a2261c39b86df04de241c2e0841c84df047c49287ed11e20ffc2d484cf178a08fc11e84bf097a069424784910d161d1c359854708e2016423786c50815094643c82e50d7e1bbc23782fb12960dbc292895e836b014c0c78815095e12b41ec83ef005e06d448341cf8922260a0dac959112e250405a89530b522f1411e823b099e047c0b4887905ca052c2b58053003a24943f688f104b2094c2de895d0352293c2bc82d10ba6176c466895f0a622724331883915b60d2406b8b5a83530ffc3a9875b0e6e29f438f84bd0c2a101c2368b3a831f002c07f80610b8a04c60d4813082d3052c02981090615052e029822d112e2504029803b006e12bc2718815023e256405a895309be241c2d484db1296082449287ed11e221e460782e5178a08fc11e822910b206d40b480d7107102d6029823100a60fcc53340a38b6a28a2040c2710689014e051808112a6052c20182b3102a014c05a8209031e112c26d894b039e21640da837d16fd073e10d83810ea205bc5a880c9036604ba0dac959112e25042d48c0f178a08f411f887905ca133c08f89250fda23c40b480cf01b61a2c3b881b505f226b41a482de836b16a41ff86ef0dea29144bf8b090ac217642a54169899e16a41ff856b05fa1bbc37b86f50e6e1a7c4bf813d16122fec0e68168831f02d41048053112e250405180810296100c1598815023e032c08380f310f2303c3a882e505fa080c37782f7130e2cd205ac053014602040a58403056620544ac89530b52250444b81cf020e03cc43c8c0f0ea20b945e281f7047608fc103826d10b2084c0c7834906da0b7a029c8971282028c040814b08060acc40a811f12b2254c2d488b305d206d40e780cb020e03cc43c8c0f0ea202d45e281f7119a08ec11f879704a2014c42c821306a6063a128c251135e01ac56583c8839f028c040814b08060acc40a895912a616a44a0889708960c2c3248c0f14a506d605180810296100c1598815112e08240da875101e6112c26d894b059a09bc5bf822706920e2442c88cd039e148a137c89705d2250443c826f06920d5c16fc9cb12bd0b363f7892707420e8c4668139071a0e2411c41b58412225c17480a30102052c20182b3102a25040fb821d043621e442c835304de0e840da42b389c603ec225426f90f2303c17c82698f9e29aa0dac87906a602044a9889705d225644a0814b07fe100c05187ef124e0e8c1d488cd031e112c26184e309b604e440a894b06260e4408f85610bba257c3278550831f21e42d483ff0ad624943f688f1019603ec17f88150dde1bdc37a811f181e133c39b869f12fe04fc5848bfb00b205a62ec85e50a8502d61a580b4829727e4483408182d20204051814b036a257c5b7818e836b14c4258858b0cc1052e0b480810b6e0c2c0a58c0f13c5063e340894a82d30204051810701f603cc40a8751181e087c4f140b587461f4a040c5b7014625044ac89250fda23c444b895d0102032c08380fb01e621e440a810d0ea20b9408f81f7043e28a42c78367120e17dc4af83ff099e21641b682fb0fa62d6c37786f7033a261c39b869f064612f409f823f092201645a440818146273c4ae85b7014625043f78927112e252c4ea84df09c6) (ReplayFast.packedGroup 6 0x178c61846098cee00922fbc2dd079517d61b685e30426193c552899d0cb9177e13582948bb305c41a045b98b9a0cfa2cec1e500ea065a2cac5210cc902c602483cb078e0aac0588aba8aa3254c1d3888e8a9717f42f58afe8a8f05c40ca453b89ce2a5229cc17109f911ce57684728a4717d45be451586562d9a285c329168d141e1958b568a030cbc29d4173802205ca27bc609085e18420d4c5ab035111ce22e8514879b0f34518417d81b205f2238ca0b17b911be1e689608817133c60143f197220fea1f7c32b13a50f6e22e8ace87af195c27b40638656018a1e8c4cf0f550ede0068b8e87470f4459d43478b5618a219ac827104107b62dc81ec8667169c5304313865626e217ac4c717750a0e2fe86f284df16a44d04137826604da0e7c121146504a60478128831713745a0414d961e2c9a0a4c0f915dd04862f88afa80a717b457c404f9092235a013c04f07ad009602989350242009406f826f10f1009601288cd004e014c49a894102421324099848912b2225c0a48c0f182a0434483895d0f56062c4e1895282930094466802700a624d44a081210992225c08f8133091225640e7823d062621e414182f510720d240a483870316257c42c895d016a05342de8bdd005a252a189c4c905ca0bf437785530e6e252c5dd8a35120d0bd626484890506270c41c89530f56241c51a894b08221cb454d41cf804a23340138053126a250409084c9112e047c244895900c621e4141883905ea270c4a987ab120e28d44a581cf15350bd646684c9026612241b9818b11660ba45ee8b2d120d0a0e1c48b7e83170d241c5838707120dcc4af8859107222cc2ef8511031509be01288cd0242014c49a80cb01b20c241c48838839f047c3958735130e1a9c1928411027a0e8441c81bb160d063e1c58b5e80c70b9406f8a410645009644b8121065a009c02989351282132408f848912b22494031887905ca037c17e86ef0dee261c39b869f06461c2c5dd813d027e2ba411f80a7004a0102031c89702420cb40138053126a2504264811f09122564031822f12a615ac3d589070b82063c41c80d9038a04f44f886c11582252a0c7c32d16fe0e5c1be895f11660ba41d1864f025729ac38186dc80c7225c090832d00a624d44a084c9023e12244ac830b060e032c0a4895f025620e454188b305d20e8c341864f14d6257437e85bd031d009e0908133004e233409b81ce804f225c4a0812100a624d4264802710f20824183830b019605244af834900c612245118387071222cc42c826f1071073e0298935112e250409084c9004e21e410483070616032c0a4895f00c6047c2448959025620e454188b305d20e8c3278a6b0dfa063e4bc86b70ad6264c4a94149823e04cc1cb838b06fe20e446681371166071417483a30df604f2095c51116e1018e01388790412014c49a894112b219240c740278242014c49a894112b2225c0138925029217042db8a93120d009e0908053126a037c44b832b05ca08244a084c9023e1fbc1eb8959124a05241ec80270b22254c10983df10b2241c031896900a2107427287931295018e48389590b22254c2b5812100a624d406f889706560b944a084c9023e122411d823f04b20144031813f13721afc34386a906920484029893501be25043f78925112e0e840958b2109fe0ccc32d811312be0cfc33385f104da18143ce89fe8257037c19584c9023e1cac39a87370d4e1c2c09e812b027d052606f832b05ca132408f848916662924011872b0e6a261c39b86a714d60c8c3858bbb027a08fc095c1a5014e0102090c815039e0c4c40a8053126a052443c889705ca04ac4a089590fde24943f688f108060ffc263812112a60b7c1048231043e1d4405d822b10b20a0c4af89b112962ddc2ff85f30bda25744ff84ed05ea0be41a4835302e6044a17ac6ef0dee1d7c38f8a310a010a0e090895300a62054189840305be08ac42c8231043e1d441048941126a131c4ac83ff029221e40958489112e0db453a86ef0dee25cc4cd87370f2a12f408a828307b216342e982f51362252a17ac053126a2504244850714f6197406580e50c9e032441c816f02250a0e02988150626100c090895305be08240a488790256225c115885914ea1bdc4cd8941126a131c244828314e21262141c815062626c2090c053126a0f7c4ac85a90ad625042638313102a052443c889705ca04ac24489250fda23c432584e7129604844af816b05ea0d2442c8213050504861ef84c70912141c24c872b02421cc2189c81500a624d40a488791282256449287ed11e2225c2d286490b8216dc2de890712a625741ff84c70ad605a41ef8213042e083c42c82f512be29a44d08a8515c21d4c0d480d308e61d7c09286910b3a1a8217ac053126a0f7c4a084c7029221e4095848912b205ac1c783990706233441c88b301ca1af4546416b87be198c33285d309fe2de44d04149902a014c49a894112b205240b582f5041227542e0895302d2241a17ac16b02922504029893512b2063e18580cb031d09262b5848907fe131c1ef859f036b2ea424e418f8b4a27542e085bd12a6241c4ae856b150a17742ed885913f6257a0b5c1490c9505a626383ff091215ac2d483df0afe1d4c3ad87370e3e266c25e8409093a045402880cb02ad052640a8053126a25044ac864909d2))) (q (q (ReplayFast.packedGroup 6 0x1d1e00c87148e4723242f48afc8df7135451646e98a5e239a365c525043519262c286608127024c39140b1812602c22e8c0931569127e04986ca80ef024c03b4139812604e20eac09303a910e60498990801f024c00740178126005a219c0930eb1006604980188863024c513442b81261d32209c093134d05fe049817e813f024c04f41e78126079a1f8c11306962c4c465436392ae0d8c463437b893e232c1b6884086772e9c41b8363103d0a1e33286c70cc6195c28c88d10be2205a13cc3851395096625580390959086e25584ad13ca2cf20bec679112905de4ce88e282db1be44714145816602e412d40c98b76192a04ec5310a3a14bc468409b8b7a2552049c02502fa1eac0b6890f004a05f404982790e8d024e0648917100a024c45186e91246246c012817d013a026c44383bd0cc60eb427c838b028a212443486fd025f1d542b040c981261ba44918431013616dc37d864b025e19843318aab0b1a27641c88439094605dc08780c882db024c45186e9124600940be8625086610ac0b684f91092182c2db864b110e276448783ad10d20d4c10d88050eae242c26d8746843716dc12c802482db024c04e809b0779024e3748923004a05f404d843306f21fb4332888706f621a4172816d04361bf44b6875501261d3c2db86011052212454e836b030e19ec48989b1139220144858be311c5086e0b686e912460de43f6837b004a0274219821b0ea6243c04985b70c0209dc19f83a1028a201412cc9b10f9d0516443886905ca0fc2049c09302fa1ba4491842b0fda1d3c12c800b00fe0de441085d31236189421989170c16169c2b58bff05a213e410482550796094c2e885c1135e01ac19d8145019109660be86e912461fb43a7816d06f220842e9891b0862026c219843902ea0d1454e8289050e1c3c12a83cb04a6245c2e08649135e00bc47b84af04de242a10dc16d0ebe221c37489230fda0dec43482e506f200940be8259067e0e8410d890f0cf6244c4d8880507e32f8c535421b923600940be85b704350966374892306f220843f6891b004a05f404e843304ee0a24143870f04aa086e48b85c111ee0ccc487416d8dd2248c1bc8821085619943f6817d0c4a10c404d8433002a00340b6821b02ea0d14136860b0b6e164432582590946104c1f848218dd205f4218809d0136091c157801502da05d41a247ed86f2198a3e7c74702f91eae33e88bc86f71ba4491837f02fa1894219842b06f60c1c117860a8f3b0dac4be479393862e2c3054787845a11823b8c333131609ba3abc11f0a291ba60be86c58cea0092318c3ff0971119e568834088c303f4187417d82fa247c23084670c6109e627382788c6316f4318462786fe0c22307c2290c4d118e29e8bd0883708f434543fd85d21b1213cc1ef159109d63aa826e82fb247c0be82d504e909a619482e5074e0c7a0bec849123e05f449184330856183a126c5b3045e227a0bec91f123609e42e98431086623cc0be88a30dd222f43ab888705d2199449385bd0ca62ac4487824d04d221a2126c5bd0be6118c2308a9509860c1c184824d045a032c252890b07fa1dec20d83df11ed1d5e45186e9117a0d3448d85d304d221a4215843108660e5c46880250b7a2ac444382bd121e1d5c402853b0cfe244a3abc1c5131109a61a6856b042609a42bd875d0df21dc2374c46108ce1e1a0bec5d3013605f43ab8869068a1ba44f6818706111ba6374833e8eaf11842338757117a1e1e2de89d68eaf15ac10982690af61d7437c835f0ee109a6109846108ce16942d489d711ee22f40128a0b06be221c0868805121e0b9436483a704d105f62b585d308c610c4219846108560d241bc837f070a22f443488d10426221c19486c90dee1bd434f899b0dd625fc2c0857b16120f642d288f71562282c20c84df057a2014487890b02fa0a12374c09d01360eea13cc91f08620274219846108ce1d5c09081cf11e609e413b80150b7a275c55888bd057a1ba445e8431013a026c012867f0776244c1a0865702e91ba612f85d306920dfc434821305021ba44b987718d92221a3abc91f086610ac49187570c1f183c3c3877111791e1e2d982dd15611d5e48f82870eae2ac23b8c67900491d5e2de891e84eb118423385bd0c6d05b60b68275070a195c00980250e9e1c8c5f5474f804a0e1432b87478cf6244a10dc21f0436182a0f1c5610426078a0b6c16d06ee232c13ac67d004905b649180770c4a1d3c4a8821f0b6e163c2c8844d0c1a09d42dc8345173a05b43a383ba8e9f1d3c3a388ca8e9f255c3a78877124601dc42b85610eba1be4109835f0d9222523a7c37d14491d1e49180130e470ddc44d817f02711bee10f89c08d930b9419482f88d5f068409e46818d921a044ae46838de204f2340c6590d022f4a093c6830cea233203bc38104da01dc093816d068901de1c080770771049e00981271551174614d82950ba608242bd429385ca29aa03bc26d00261abc1c0807b00ee00640bf834503620eec5ce82b905261742379c8c311921b7633d88cc8d9718142f880188d9319dc5e946c78cc6114433246c5875a0c7a357c38102e21b2a354c4df12c91a8606f849a8d0b034447743b382f227821a1c3b30685195e29686648c6b18dc22486328c570b9c5fe46298bd219a2313c079053d18660ae87568c23) (ReplayFast.packedGroup 6 0xaa44e1841f051e11f4171471b845e16dc3ed871b0615235e065865305d21dea3edc22f0b6e1ffa3c1c06502b51c462d985f316d21b4e2d985f30b19087610e87888d8716fc4fa40f9844e03e2112c225046e006a1e7c3cf07a6166a342c489098e18c2335c09f057218da124c5a9049118f621b8ad28afb131c1ff8aaf16ba16821b2c22d0ed90bae33f83bf092619e4175894885830ba408942bf857e0b0435989850d161b4c02a8684806b00d41fb42ed8cf6043443a42eb8afa1e0c33f88d70c7a309406c81c5111a23ac1b2867d128e25142de8a950986283c49b89430912047c2b5813d16c61afc36086c30d3e19ac2a2898712f21c443a18325093a0f0417682eb047e0f9c16087da91d72e2c42748d78cfe1e0c41783970dcb289459186e48ccf14cc33348d3955e2a9c09f4897845a087400d4783846a1c8633f886e82930e5c1848397144a052227dc3a1074a1fe41bf8c130cc6199436384fb0b72006211ac23511861c844fe47238c0a239a390c03d046a230c3fd88bf0e420a7443e85071181199e2ff86668e4308d45f546f38ff60bcc33d810d17e50a761a488c90cca287c3318841053a1c8a11ac2350cfe19e44a4457d807a30ea11ac2350af906361c2818c846b00f433f823510160d24379863d874e223211ac03d0cfe19f44a3880b046a1c841d083a502261994363863c846b251c11a88a9074a202c390c6bd0de7223436dc757126d1af61b0835f13c620ba328c6f914e518f656285348bf317e433286630a4217a400c457d8cfe24aa239c67f12910e4e31e865108e503e607c8392807b00f401240d381a62d4c16340f794721b2201ec0f7007a252433c88c284530034114403d807a03dc46184e30af900f607b88c3007a15f654a8968869708ec390403d81ee24ac461888d074e1f6446e8911098613a449b88fd091200f4437834b1152194c17482cd072e20bc35e894307be25141ff85a90ad61dec2be812d87fe16a42b586b7185a1d8409646bd8b6e08bc1db82290f1603b6076830a8afb1adc071cc2d01c61bf438c812501561b52166ca2505990d2e2be837f059b1e1c504878a807b03dc4958937091213a426188c3111a0b94194867d128e251401e88a90ca60d2c166882f01ca0bec5d286ef128615ac34342cd8b7a244c42782cd128615ac1098916859b1f1c2f98533138100f64a3888d11860ca4172892b126e122427488fd098600f411a882f01ca0bec5d286f71286266c5264235870a243a114c5b7059901ee36d8946807b230c1b0835f007a20bc03d884e807b0d241b0835f069620bc42788a900ee1e2c11a803c81ef19fc07b84e30451118650581b8848704040dcc30b045e234207bc0f70cfe27f20a3c0770f0103de07b867f117d03de33f814701ee19fc0dc84c309d22304121885f0e8a142424488b9118e0ffc478834f0e72235c46242438a7a22e4121881f12c20ffc463424385ca0e1444c86530de6122445c86250b7a231c1ff88f10e721adc2b588c5138e2aac3e388970b1903de12184c301ed090e33f8229952a1bca0a3ca950cf6232207bc67f09d2230445c848904861bca01ec0f70452051c01e424396be231c46281f98b5205aa01ec0f70079054e0fc824281cf039c1f386bd02a508a6030822911a50fd607383e702a626d4250415381ce2d1203cca2514121df44918460807b08a40308079007a00240a988d2858f034c58d415382a60fd41638a5a877708c41dd45df858e177a1ddc21f0f05064619f819106890a76290836b103d09c606988ee832306c40ba418d8cca1b1c33185210bd20faa075c5f90cca198c29085e911d501ee1c280eb02de2d441a2827104d60eec0c6819100f6148400b408182de020400b4235870a2bac290853300f208d414e800e8f9f14743e749fd8cee232a4fdc0e512f927c6021804506490eee0d583ba93c7244c42746018c0220a2469c07911a521ee1d383a510f527860658a4c93af282c47e49d38b7a27f24e7c5bd139d26e634d89b8939f10e412d49c195560fdc2c649b9897e0ffc47c447f8b7e11fa48bc2e7122d26de1048168935f075c26583ff1725269e33d883488ff11fc20f49a18cf62152374c51d0dd1267612f82068b630fb42d8841893230dfc183498987320a5a4c1cb85081106d624483df036a0cca4b4c67d128d25962db85bd12860ccc4a349638ad6191e19987650c8d25860728b5492bf19ec43a49418cfa24f20e9c21d045a1e2a0a9c15303a5249e10e822d0f01248e10e822d0ef9247e10e822d0eed21a607e830a83bf018407b886883a7074c04f415380ca077c0a9486982a6074c434491b8ad60f7c5bc857e922f2dac39749138732287a487c6630cca1b1c4a385e90a421d3a485c96d12f229b247bc50901ca2afa478c53d1711011e0218047155e1f5246bc3df1759234e0cb803d0a660fd2468c30b045a112a02dc4090156016a45ec52f003122ce42b838d106d221e1c7870e8033003c00c8886914f11a420348a387e6258a44fc1eb03b2027a44bc53307ed1b4611586d0910f005c3c2486983be027a424c00f002e00643b548298706198a410c821098a134447d48219252132c47c43f185e60fc22aac5090aa920164c085808f9f14bc3a747ab931a0be23acc00f002e00643bb474f802e003c00c878a8e9b005c00c800f0edd)) (q (ReplayFast.packedGroup 6 0x135c267893689df13bc24784b88b9311e42fe8b028a2b011c28a45518c2e16ac2cd450185ce044a23fc5fb0fb511f61df847d0a02275423f454b8a4a1f1a23fc47d08fe0efc01e85010a560efc01e853b05c514ae2928a350435145633c89328a03139c01e446189c6040423044fb839629e4468447f808e11f41df803d0a7619f4498447d808e201c6208a9513c10876116821c887b17842bc402981aa00a21f4c5a9123508a61188228869b17541a643d3898a23da1e0c4c511e10ece4f886d4872708ac4d1402987c600a20dac4c703690176274805c86cf0f4c58a4363898a25821a6c6550b910bae1ad86cc831b09e40c641df8012077a15fc3810a550aa6033847e81030e04040428f87120eca0fec1eb15ad07ce29287ce835f0e2c512417d8cb21a020a4c5fb0a95011e1758493008e05240fe81bf02fa21cc0d784030e2105f60f9817d02920efc49d889106c627d20bec2eb03fa14ec4078149808e0bac24981fd02920d9c36982310551052617581fd0a760524566817d051e19e453c8904851f0b941d3828f0cf224fc5358b2b05e907f60a480470b6e0bac1718287136207f44f04149808e16dc2ba82eb0926052431281bf03e62bd43698aab0553148c53c83f683e70bac0a48047037e19e443b41bf94f20d3a0a4c04705d613ec0a1ca35069d045e2c787ff0c0617bc00740e38b6e08bc0f68796808f0a3c17584930726011c4a6867d129e14ec406888f0aa224e4013811f01a623fc17a87410e061b7c010887102260dfc477404785d60e4c14780e3050e050c02381af022e037c0a480f71275052606f84d51116293439a86f90a0228fc0898213107a17ec414411785d614ec40740f7898e25f44da8a4c808f0bac1c981430b7a14ec07182870926009c02380d313fe2002069c5bd057d011e2b5828f0b520f7c0a484d501be0fa437e87610e721c6402381f3074e0b9417a851501ee0c7c069890d11b2085c107823f0d22045c0df8059152107ce02383df0b5215ac43f888b07fe2a14342859b0156101c30d861d087a0f6a0a4c3df0b5215ac3fb880901ee0ffc26382130fe617ec16a81f30c6611a43098b86828705240a141af85d606bc4078287127627d444841af941624020a4c39301c6052417581af050e07f64a089f502d506be4f08a0b035d0526175839301c60a1c14783df02920fa439c816b05ea25020b5c67d112505261ef85a905d6278427389410912131c0b4816b04260524089865305ce258c3bd885501ca0e6441a4149898e15fc1c1881710aa03940da40e385d60e4c14780e30292050c29d834d0fea21843da885b10da13541d3811f091207f440c80eb0afe0d24089865305d200841548b4f0dfa15bc2a085450e0e25e419c8a4d017a03740b341fd89aa07f21a6c53b152a130c49d880f1122195c08f883303fb071406c8b6d1499052651a8900828719f44aa40e385d60e4c147849301c605242de8027028611f40fe8865057f139423d86c3083227945ec41fd89922a5427288830cae047c41281c501b204f435f86c1130e25e40108b21022613fc0ed414385d6052414784d50286216c436811f05ea1d0439c870312f20084526811301b2187a0a1c3df0b5213542b5828f1716050c244816b06920dfc089887b0ca60aa444287b910fe304441e81c501b200a45428249149a1dec2e9873503fa198438986d909fe0f0458f82be85530ba4095414385d6195c5c583df0b5213542b5828f121a2364445884d074e235c089865305d20d3415486fd0d820c8418f823d047e20b40e280d90052050c02c81168caf0e5c32b48d786fe264433186650d8e247c2f48519002d13ee33e887482930bac0a4867d146a240a23eca3511f5052614789410b5213540a4847d023e0bd41e8874104121c0c4c88021022511f626a8893182203640da41af8cfa240a0a4c3ff09120f7c43a890f066606d409a89be81c715ac1758393051e28d423e853b152a1ea43fe88030fea1fdc4048801098623ac46b84fb029212242d483df07fe044c3f987f1035e194c17482a901c61dea23ec2eb072628d433e88751022240c449893d09ce05a42d483df098e122423e49e18cfa20421c9c3930cf225421c9c2e30cf2255c17589e1127e122429d8813051e15342b58895074e0b941c9812a93c314ec409893f099221dc53c8957112a241417a83d10e7208244bc89e1061527fe44188fb13eb0e9c3ab439385ca0e9c5a782e501be132408f8a6b169a1bf44bc839293c70b944714985898e29324c1c5ff009d1d1e00b800f0e8d245e2948724921f21d4436833307fe260a477c6630cca1b1c2f48519109123ae1bf86630cca1b1c2f485190031235e1ca8a1e8fb714b4523428786920d841af82868c3f20642bfc52d140d148e21785228397139c29f41bf837e072a0f3c1e7032514ae28d852b0101107e31b86390bd2173a014c071042a015c0148ade851f0efc09b828e85c719e433e895a85530f7c2b587070eaa0b8c19b428f8cfa0bac20f828f0a760aa2147c2eb09ce192c2d2867d0cf2124c1df853b14160a3c04d8893127a256c481894f09120f7c263816908fb05ac104837f0616235c089441f821a2042159c2b317410b8e137827f0afd0aa643a8329112501762e08069004e0172147c53b09ce08bc2db871b17be163c01380690c3e) (ReplayFast.packedGroup 6 0x6d4464458b892627cc38d45818a7a12fa254c51d11790f5630a83d4873f0b9c109835305f10d0e0bf85b885230e040ea826b0685079e28d81e6847316dc4e0420381b21042085c203043e08e408585bd09b62324466852b051b19d4465410b918600f410180150cfa217c46686f3021508e633e8203176a00540858bb50d19080e33e80370f0203bc34680370f0203cc101867d0472232c1cf822b051a0a4446284a90d8a2322254c67d10be032c101834904120c04377875f0b7a009433b88c30c6618e423d86131172231c2c088c08473032c10183490cfa217c10483010dde261c01b878101de1fec11c838311320b9c012887d075a29ac46042398cfa00dc11c85b70952232434186610b1612ac26d86808d07149434044a98be61984254858c8407080c34188c90d5e0432101c6831192080c357c53b0079080e34188c90406230c17bc4db1529080e34186af004a232433e80370216005411c8677143e232a085c0250ff619f442f803704121e040858203019621f453986ef130e230408f829300420e8417b88988d5f1a0c464867d10be00dc06582090456087c4208781018a03bc07987fb103e0dac08683010dde261c012887d1182047c149802107420d0444c46838d06049e09388ca8d4b1584348c98b06651a0e5ac86818dba230a305c42d086e182a33ec0f5124d19e64dd8984856714942554157805e0aca098c13102ad197e11785b304b9151e3a087691701147e28f854683f7171c0fd82a3000d195e341897c8b63035c15445818ad616a4561454b8a3e2bda28ac4db0955142e2f184f184262c2226cc5e30c9e0ba42d4856b06421bf438387550f221adc19b83390af2197405f84f104ca098c237447d8ad6102a154c2a912f9073e15a8246824304840e785e910a911ce08f83ee865f0cbc49d4237846e1042227c0d917ad10e62e98082874f305c590439b842629521b0c74f0bd2251a029c05311e617a44a7432f90e61d5c448432d8a522a7a0d2c07b004906062848180834306940d042ef833a1aba171c9850cbe1a120d0c19d03422d8a16ac0df13c61324154c11f0d050a1e21c899484d312245b142578dde1cdc38542378e5a2c820e2c45b171224320c6c103046e0c320c4c2ef04c60cf201ac44f006905262818b1081a7004400487848173190c2c0407b8cfe034c05c847316b219f403d81f30cc902e60a48a35017105ae00d822110a9034e33f80d3008e02e449584df152a1a420a4c67f0d99034e05c89f30cfa02e4272814902d6011c23e832f0692009c06985251392032c0c68385031221ec5978893035b0bb449e418d817211f409983bf031a224c49e850b1069063623d82a90359034e01380d31261052605c84e50a2a052433c867d031a256a0a4c0b90a2a170423e816b065e13941a4867912a222541b083a70426215c33e895b127e11ec16a811f0c721f4c0a480cb151105ae05c84e508fa04cc1df816b05c614940e2867d10ea11ec01384d9055206b40c489c8838b05ac0a182e2831b11ec01385b0814708bc051416b817229e436140b9865a0a1c340847308fa063405c85d50d221c840b5867f126d05ae33f888d023e1f1c0e28531105d02e60c685b7065a0a1c340847308fa0efc26d854b0a4a1b445ac8975139212ac2ff858b02d60e6c0c485630ad214dc24280b30172095c11d867d120624f443a889312aa133c08f826907fe2e320b5c54b02d50bb608f87d2831b0cb4143868108e611f432b85d505da063408986910cfe21bc35e82e70d4a24dc4a1888d122629ac42786fd042625b4364418d8baa124c348818d0e421a9633f8937111a1a944174597967e0cca176c133077e0cbc17685968caf0a1c32b847282d715fc0b5867d120624f443a8835099e1a9608f81c4865b0d3c23e8473050e050c2ea868102660cb454a810d0d4a044c36a867f11f91b5633f8937128622344a282e9023e15ac2d483ff14d61bfc38087650e7e166c33684be8d4b0dfc31384a50cc90cb623982870d22050e0a18656850f0cb43408473050e19f438886a4838b071406b83ee850f0efc02386d510d60a1c23e8b9f125224b43e7882b0afe044c173867d0d4a222453586fd12da1c1c397833d0412084c12f884b05aa17ec4c447cf81ae2224285c11f0a150cb61a7832d0f9d1f6e5918a3d144a1df23e7c47d026613ac54a86c38cfa1a92196c68108e611f43618047125224b449784cf0ad616a41ff87cf0226222419682e9023e29ac37f87010eca1cfc2cd866d13711f3e1bf89910c4e199436386631246146406280170e5317341a247198c9212aa389c5ed07d51b5611a886a8da70ba453546cd808e24aa361c04711f11a9602389308d2319fc4b4468188e60e9c340804711122efc29287c702d51a061d380470cfe2224446865789b614aa30eca63060111d6352872908e917562ea88fd0baa133447d43d58ae2166a1d2c11f130e1cdc30e436188fa0cbc1b08113074a0b9c39786ef130e195c44a436189b60cbc1df8895074e0b941b0883707aa1b2437789870caf29ac49f43d58fd60f541bd4361874e0cbc06b83610fa6047c49f44738cf20b8c23946558cf6256a171c51509b62a54171461f938a04243c4461d977a29aa1eac0770a4e2734255825901e60f522a1c7370a8517f6099810c8bdf042407a801a8bab))))) (q (q (q (ReplayFast.packedGroup 6 0x120a05ac44b095e002c098405b85060afc27180b51416192c0a585a50b7a16dc04d824308961f9c449895b120623a448e87e5127a253c1ff856b10ea032c07d80ef0c9a0b9441a801b06de07dc125805b024a08643b487610df21d5435b82ff17f6082418882070c36175c12f86b084330dbc172864d0ad60ffc32585a50b36186c19d8491091e11bc3418213042e086418883a3113a144c347433b8ad60ffc32585a50b36193435b87390cda1302188c491091e0e8c237843c824b0b942b583ff024a048c18b897d0dde1bdc37a89870ebe1a1c38f897f0b3612d42478bfb0c360ecc23780aa80b70b942b583ff03ae0c9c3b087670ec6048c3aa86b70e3e1e845fd84b5091e12dc34586730d5a186c237805a8497169411d824504960c9c44f8b82857f24c429d892b097624ca141ca0b0506222449888f9125e2a5416e85bd0a7624d42618c05125624a429e83ff057e0d241bc88a50ca60bdc1c582e90c2621ac33987a70f4a1e8c37c873f0eca12e44dc86410b4608ec18b87aa85ef18d4619863707922b2c24142c795ce19ca15fc3c50796227c15c8c32853b0e3c50f42839416138c3258a95016a052c49e85a50b6e026c4498903123a1f9412186990d96112c4a7821b0ad60ffc43a8835128e032c077852f0a3a0b94265853d00362bdc0fb85c3046e2154090838f0cc508de109836b0d060bfc1ee83e30dde0e8c18840f581ea06e20a3c1471081050e2f282850886160a085c5b7021622e4466800f10fa231c30b81e70b56050c4e4852513622d6442f868d019623043fd834905ca0ffc08f84cf14fa2d6c159871703760f64453856882170fb44f78a290bda042c37484b283cf233446181cd8cf6003a081c4890bb60f7c52a84c70ea61d743ad8b310d0e1be44cd850d0a0615b42b782ff058e29fa07bc64f0d0d020602c81cd0281003e040800f0ff5020635788c8801f2304007885f10fa0b9404088b9119216f432584c3026604dc08f81e7117e13ac06f80f71196122446480250c9a231c1ff8c2d0ad623141c9810281ef22fc007885f010222e4464829d0e2203dc46241e7823e003c42f8081117223242de864b0986136c46188cd118e14f41ff84bf0e821a9c3818021113219dc4658279103e068606b8410801f020445c88c90b7a192c261800f051a0d3c3fd810d004a0c2c462887d118e082408f83ff07a222fc26d88c30b021d0438180211132189c4fe4081919216f4325800f14f2277426f88c30ff6043445f858b10be11c429e887d061219dc040870a828f17c4391411181ba218a087c4df09ca3072040c74111961a9c1018744801f232400788b90b76192c00788b909be1394040858b10bd020600788b9118213a43fd887d09be22fc27288c30986032c040872b0e6e1c2c29e84708103122454d8a7b16423064465400f801e020401e8107826e1fea040c00f1186232404088c50b5e041c466864b0216129c2c989fc820f003c01e800f0102231420188c90b5e2cda040c00f1186032c43e808110be0a343fd84d7118208dc08f88bf020e207c20886bf0e6e009423188c68103231c43e800f1186100c06588cd007a162c3fd8147118217544be83ff023e1bbc39b8580801f232429d88c9021a003c46081e7117e068446280cb046d003e201800f0342079c1fd88bf118a032c464885f0222043c17b829d07e20a0c15f85c9010214e4460853705c6231a17bc1e7117e0684462885f0196230407b887c828f003c14e83f106760a0c079814685070a741bd41e785ee23220d0c8c9034222fc26d853e837f1cdc267811f074a19bc25f41a1919223042a680cb0f8222ec2498489098e06fc29d810d10be1fec087887d023e05e417281e7062625f4154875700b21bbc0d08987160207420f3c8c9053a0e4c1bd400f919200dc01c800f172e2312081c8c9118206fc42f887d06f6278c018cb7b05e9003e464802b0072040c46184211172032c007885f0212183c45f400f9192040c461847f006200dc3e1861506920dec1f8833b09f60a0c2ef85eb001e05c40f3461588fe232c464802b0072040c4618421117200740658615117e041407f881f0ff60434463856b0b52231c3e088bb116a009432688c110fa047c26782a907fe2f1417287d3038608f46168af109221a2a210c4e50841185623f88cb005600dc06588c91182261439889d312fe231c42085e304dd11fe08188c3007200ac01b80cb1192164c30a885f053a21f4172867d117e1a04463856b08fe108445c83df0b521a0a210c5bb084111fe42f8213108211fc29d810e8d0728e417f468189ce139408688b901ee230233ec4db0a4a096230ac0370072164c08188c3021222fc4648a791172032c307c8c1046f0a343fd887d130a1cac39b82f5118d040e065860f051a042408187fb117e207c284887d026e08dc460460f8a9a00f433e88cb10be153430781050b15183e42f829d01962324086887d0c1e1bc44be460f90fa232408687fb0196207c20888c08b27232446289c70b5e164a2c5c235119913ee13d8a030c1d0df61be881e851b162c45f810109c600f414684fb11910a364668615051904c601781308c2b162c45f8101139200f22c5c03d0b16124c02e88c51172185401e84e711820c2c4db88c68c2b185401e467d8cee233230ac0cb118a233429d88c1118e) (q (ReplayFast.packedGroup 6 0x12e01680130012004432585b70eee012c29587510cea1e22016c02d0fcd01260d287c30f76047c3e5804d00921f143e6803f069e280400f87df0f660f441ef85dd042a08340d4826e8097004c00880090efa1eec024804b01361f0c4b38a350c96034c3e585b7003e1f7c1a383d10196037c06c82090f6e2a1c3b6409b80260044004807b0ea100b63f7807b0f8616f4026804913cd00ae2cc8686803f00ac4a2815309ce2a540d288c7005a214c015894502a6007c1c780f112ad00b615d802d10e62534109818b054624bc0728833019600ac4a28153034a231c0f7893b0566255c1b682cf02aa056c0588377115a0b9c3278153005625144d885a5005a21cc48c88e50fc20a4404d810312010b3e0a9802b09ce2512159c02d10e6062c151892f01ca20cc0158945034a231c29687328547062c06581530056251426e81a5118e07bc4d882cf02b612bc20a80b4831709ec015894502a6069446381ef005a21cc15d894d0426139c4d885a5054624bc448818b05ca20cc1b582ff0dea25fc15989570bc61a7452184ff178d0ace29282b30d96103c2b442a38056251401688730576253410982ef12aa0a8c49d42ef82a600ac29d8944859f054c015894509ba069446381ef136214fc4f9895912aa19d445189570a4a0acc2b484450c920fe2163c37904960f1c16d817e8577054c015894509ce2752148ca0b02a5072e15c85ce82a70aec407802d10e60a444ab8153118e072c163883305de24bc28882cf0e6a1be44f1889085df00ac4a284db152a03c60788024858f054c463802b128a28d43f18093115a0b1c49784db0c9616dc5e642c78522255c4078153118e072c0168891058e0092167c02d10e6037c590893a839700b443987e306de0d5c0e5883285230a4401589450576203c0168873059e24bc29288910442091c456893b004a272408f83ad01961f4a167c02b128a28d40128901101e1354016887301be0aec48c87e1127622440118b2109fe088412388ad058f0eb419742bb901e00b4439832b11210a661c78298854b0e3c575427387960f1c16b817e848f0d2433242458cf60092015c02b06222552110c3790cc908061e1889f03b20914139863d08ca0aea0f2c3830cc907561bb81cf03ca07540bf82c6839f0f1c1e582e102fd00ae0d288c70a9a1f8c015834900bd072e04988ac837b16fc16e83c5079606f410081cf04b506f60d580af082e19aa02fc2dd0b7a192c2fb83c5037a06ac0bf809f056a0ae44e78637082e0bda015c6250136192c02f8a0b0055017e0d288c705ba153401686250136017c1e483a10c96203c0e584df065e24ba0e5c625013600ac325405f8c96130c44882dd0fc606ec0de81cb0442203c086824700be30cc03582b70c41091e016887309be24ec16a892e8443192c505815100bd072e0dd802d10e61f8c0ea889f1066203c08680d7055224ea0dec091011e02bc5fb89ce823707841e4402d805a0a4201dc11b037a04f201bc03b0b121054225402d806e2554016838b12ae19d44ac40f18cea255201bc0f1128a00dc4078625005a0dcc456838b12ae193c1c38853071220cc1a48891039604c449d89b1129a24044ac85a5075a016c28884c70c2103c6016838b0442255a01bc02d071220cc44885fd0b7a192c0158a3509be2514177892e805b00b44e1894c805b00b44aa8247127625140788853060e0c2410480cb006e24bc151ca351202099e33c88de805b0a94123894514f2240449d80f110a60f7c13389570bc60c1c184820901962614398897f0b0616940164267848e251419689ed0cc614641334247870204cc448822112ae091c4aa89ed0cc61b1c2f4874d0a421474419892f021a0bba133c5e90e99091e07888530bba0e040998891006e24bc1238833060e0824133890102760bba133c62f0dc1088633b895881e3088449780f1076a255c288833b076609ec1c083a11122246447287e3059e24ec4ac89db023e1224227817f0e560154456898705a61cdc3ca82e906ba2f9c3858687066e19742a0856f0ada0a8c13385e108510ed61c08221125e03c41da82cf928a224449d8ae30e561cdc167870a876b245c4f686630a3217c43a641878c4e26441da81870e52119a1fdc1c303050a9601b892e8443271411088db054a0c3a1d9c64d12b10e064078a09144a1e1c3b7433b878e1f8c1e282dd0ba225540ee8945062319ec4ac40f181e220ca177c54d12762b8c3968202859f14f44ac42c7859e0f12116c22d057f04241874247947a2c8c12342a582121dba01bc307061200dc4e282468523054c4634247944a1dba110c23304421dba078ca3d11b603c4572876e805b00b4325419387020a440c9415380f62562092c151015230ca015c6250fc6009403d800f05ba00b44a2805f005604940328151079205fc33b82f712ae0ae420f85cf085e120a092c62500f6003c16e806b012202cc33b841f12ad017e16e820104b6091c05482b518660f22015c00d005600bc02f80610c4213ac12384b1056e049431b402d936200b2045c5db0b5a15e2011c11f01be0b943958735130e1cdc37c86a705260c8c55782fd027e04f417782a50046029c020808b07fe1b8c0a9428385ce194c343424b87960f140f5817e84330b1c3398641137907de3298339067a057c0b088b6826316ec4ee4125888e) (ReplayFast.packedGroup 6 0x5be03d894a808f011c0b5c1a51185011e4a4804710de0e2c166817502de011c4378949071605ac32583070cc61b1c2c38a95035e2e2c0978c2082d705d40b7804710de25240b58c1d0326065e1c581bd0cc61b1c3c9419382d613aa0c8c5d30cc505f60db83c682d705d4252816a82eb011c43789ed129105be023886f12920e2c372416b808e21bc5068948825f27143c581d3057d03c60c4804c813f0de40c5405786d62d92023c0571256027c0238024813f015c4a48025118624ac04f80f1101605ac1a48379025e044a0b5c92b013e230c078880b01be0bcc3ec8911126e2f944468c0700460e9a078c943126e03c4110811305ce282c47e866506920e3c1c8884f105e084c0728a2b130903c64eb894309fe03c4427838f00ee044c49b848907be131c24c872b050604862b5801e81ff0d5417f40f1926e12241098a0b11fa131c1f4801e813f230c49580f109fe027c08987ed06f2180436385ed109e1d3c290882f01ca0dac44682e501fe202c49b8121142e23f2090c92b0912100c26380f3060903fe446836b01ca0bcc603812113f5027e49580f1118603fc04f880b01fe04be44683ad0db5048637b899b020b2c8449b40ff86920d4c387884e813f24ac0828937003e0b9c27f87d91222027c47e80ff01e60bfa082c0cb01ca20bc1c886230a4226943a740ff898e122432982e70dde1bdc39b868713361a1424c82710a822eaa079c2090b6e0b7a078c8c30b6e088408986650692027c47e86610bda17fc3a78391105e0a9442787c7128e194c173888d075a007c325893707fe185c2d584c3043214dc27e815d13d21c244b9873b0ec627ec55783170b41027e2da89dd126e202c44683ad0ead015e4a4802500f6230c04f81f301e203cc4058a3b109e088408982e705e61f6446e8911003e1aa450887c7111a301c49b88fd0baa20bc4a383ad023e0ffc06b85ab052611cc16188810dfa070c11e80570e0e0132079c4e30e322ed2078c09f03e6250c07884e31416086a078c07b1186027c0f98a3b109e088408982f31016301c49b839f0dde261c44680c5823e008204fc9f9013e19842f68943085e10dc1b088fd00f6230c14c884f003e1a9449b409f80f6230c14c884f142220bc47e801f126e03c440584e3176a031454a8965013e250a078c8fd126e0ffc44682e506d6170c17987d911ba244406b8c070baa047c5ad81c3018a250c10985a90ad626ac3e98bc500521a0c37783af047a0f742a140c58bda16dc2c684a30c95027e4a3812f0ec102361ff8aaf178609ba041c4930106138c408893d023e224a041c931022a24f40128893023e204410a8bb30b8a0eb418c831d062a20d44578bb5003e16dc2e0894f0896240c12181d7019621d43b486f905f60d241b5885500ef08040c581d901a501d607e8a090035002e457809f1192002c03a80770036020c303860d044609b41dc809b05ae0a54056820081071134228895b0a2a05f203bc0c510ea01dc03a895d002a02344ad849306820e8410a889301062bdc3068345051603c428b8be881e3064c07f408388a211343d784ab019603cc49e84c309b620d423981c7128d01de03a80c509262fbc408821509c60e8404189b3003601dc30684f7089a087c533407780ee0b440fb40c5860e2714112816b04f613da04fc8af119201d40cb408d803603c4062808c80eb124c21b85cd0b720e8404f805302420854082807517dd0416449807510ea04141b582791069041617289ab0dde261c149893c813f16e41d087290b9a224c21b849312b6085403a887517de027c0b780ff906a035c1b781ac813f173421b81a91136064203ac9c512de0642005c09f068a232404f8075086e002c07f810502ea069c0d883c7119104162988105046503fe4ad80ff00160834119852702f908ce2ce81a8841b10dc0c840ff886e002c082819080eb027c4648197067e083443a83a1013603fc41a810500ea167428f845115ed0836006800b0bde0c34112823309ed03fe44980ff12b6124c4ae85d305e60dbc10a8bef01ae08344be421580b6204204fc5cd013e065e332852f0a3a2bda04fc5cd1192027c0cb84510a95065e08285cd12b6167404d85d915ee11540cb81e902f903fe1f9844d0c0d027e41a895b0b9a003400588c9013e03fc3068277085a02641588ad2841b25cc3ca820c81ff0fcc449895d0b9a174c1448603060e2bdc43a836f041a1e6437c80ff0962145c0be420d8c9a19740be84ff0a29027e4ad85cd09ee181c1358451089205f426d809f0ad103fe06580ff12fa0cac408400980120b1a100c00904e507de004820083ab00240ea41cf8012073a0dec0090379017e004805e832700240c941a980120d0a0c5c009049505fe004828682a700244e741398012227a049c0090125040e004813881e3002421a40d3801210ca058c0090855027e0048412813700240bf40978012027a04ac0090ba102363d78af6810711445628af6809b0d640fb404b81ae2d8201fc38b079500b629b867280271444072836f00220bfc37b897313361e5453b865c802318fc32280828013004c0048011007e1e2c01680498cf61d4201fc0130022002402584e70f0a023404b809509b627ac27287150eee122426187bb0f9a00fc01680490efe0cac06f80230df61dac00f85b705ea1ffc3a082090ca1))) (q (ReplayFast.packedGroup 6 0x62e293801282f714b4009417589ba004a0b7c525002505b6273801282d7136c009416583d2004a074c37901d103e6272801280bf007c023c14f124a011c07c891508b6017c48e8a5f0ec21d542b088470cf6004c58e86751241011e0b2804681f3011c07c816590060cac44240f981f2053e0d288ba81f3117422d85b7121a26c40098925029e248432584e3121219ec1b1891d104e0e445af4047808e03e40b289150b6e053e4d8814e82cb011c0b2891d0cea24920b2c0f900bf14ec00985bd02622ed447a882100be24220a9c05f122903e607c8047029f004c092c677124903e640180f9008e117422d84c309b61394486890911ea069406f86851176210c3a085110df2209c4cc81058126044a07cc8851006117422f890d146a192c2db88f50b4a11f448a4047808e03e447a81051006133c4864105820a26c4490810501f223d402384c30b6e14ac48684c71211041607c88f5008e004c265890c81f3011c26189f6808f117422d81051212011c5058803034a22ec51a8885002624341728b4f06c6141c1d088270692040a023c921020a242422e88f500be24542db80471006192c44284eb0da2071417288470e8203e40b6405f88be116c22c856b0b520f7c5c34047820a242422e85b71362071402387410df216dc11489b1004a22143ff80130cf60b94104891d05f20d2402f4105804a2484082801308b619ec023891d152a138c26f880311ea243402f88850722047c0df88270d7e012a082c4db0c9616dc29540f986da0d4c1b58921114215fc41340ed88b6117c2cd4047834a079a00ac1cd1199004e0a98015105e0414009827b01f221bc023888d0652230c0b28b290795011e00982d102d5005600f888d008e00544a1812501d9005600a886f05ca011c0a9814f0cb2252c3268a0b11fa2f4c2de8bb5125624dc072803c82a706a4082414f8986064a097c2d1070e0f12082c1a7020a250c092c3930025041600a886f034e252c092882f008e0414454835d0c9e004c13d88dd0fb2223417483ad0b7a192c09784c3125602f428889fb091a0fd43778973130e0b4c3ca8689066e07ec509412f976a202c06b87d3023e24da082c105025e011c092882f06de0694461801306ea0b4432c888d05ca053c40580d712fa1bbc4c3816f011e02bc1e283a1063e08ec0a98bd282df0694461801306ea0b4404d83c4829f0694461801300ef0dd403b412f834a230c009837513bd04960d288c300260e34023894b00be2eda08ac1eb0f05004e0098105802a21ba079c373031503a616e818a80bb15ac1288b0880272234427801300ba069a05ec0e50a222a6202ec05d074216f4505864b017a0ca446182dd0d5628bc1e48125012d02f602e85bd126e192c271892b0912130c172804706da03a454c8511017903a602e85bd0c96138c49580e5017b20bc2de864b09c6009411a83ad03aa22a202ec3a1008e0db4405832b00ba16bc0b7802511860eb416e88a90c960f240ea84c3126e06ec2d8882e80bb202c19583a105ca011c1b689430bc6084c4d686f512fe0cac0b785bd11860b7432583c90376017449582d5126d017626f801f161223f2009c84f00ba069c195880b0652230c02386250b7a0b7402d8131176a192c26180bd01d2250c29189c10ba6179c009882f03c2024c1e481cb05ed03a619488c30656202c09885bd176a02f449b84890c96130c47e82e5008e178c009882f012622a4327812d003d02f610980f3128501760b7884f05ca017434480bd0dea25fc02388c301d2250c2f18213003e2c2447e8a0b10160a4c49b40e985ca0c84344823b022a011c32c85b717a6192c16e825b126e148c535880b02622ed40a781fd02a2270424183c90bce072c31b40bd8476011c1b68659135628dc4a182090b6e0694461825505ba2f4a02ec16b00ba22a4023884f06da1bf44b6817505ca0bec049882f13f6035c02d880a80bb011c427836d05ca1bf44b682fb019628dc1058211041226ac4a189870e1a1c0434f87910e0e244446e87d90c9e0cdc19c827f04ca09f405e865d0d2e13fc279817b0e4e059c2868199033e066c49580e909c2230c04a805d01db1b144a3405d8b6612b4261814100a2097201ec3df0ef50056082880b059a007c0768015020a202c0e9830b00ba251c2de864b029e152401e405d820a202c076801503a60c2c08080cb001a01742db8a0b0ffd017649581051016011c4a1805d0bb615ac2d388fd150a24da076c105101604bc07688690f1504be02386c5045e250c023812f0bc6089c427412f820a202c49b8947003e04c447e83ff0b5215ac104857b0ea61d7c2cd8613020a202c4a381310b7a00f41b982dd05ed041600f8105128604bc0d288c3008e0764417822f1446044c1ae8047125616dc4a5864d0266163c2e9893717ca30a2082c04712961934082812f1256069446181d9105e011c49b844f137607ca082c12f1256069446181d9105e0364023851106920e1c42785e30cba1e5402a810483e7230c02383070412300402f894683b30e2437241ad8a2218420d4c10d034f251c0bac1a7129504be02381751286064c26f88fd02de230c097801f070e213c1b98113069224dc09987d91222223408f894b034e0eb44a3810d09b1064e4a58193034f19d4023412f944a04ba0c9ca95128d05d64ea84df069d) (q (ReplayFast.packedGroup 6 0x199413cc5e90951094e1bf838b113108763268653102622c410e837314110876465821d144622c2100c26504c209aa057c85b051e206a056c37504020b4427c809b015a02bc14a82af04a508960d182a704f102de0b7866080f302dc4988079069e06a612282c2816f24d417980b70565050e0f5819907d502960cc866080f306a40d288bf044a24cc1c58079114a0ab40944079926a069445f822500f224cc1c58931125a0aec33d80a5057a0f141d0829f10960b143ed882b003e169c2ee87d111aa24a444482e902861d4c2c182c311f20f8c19980470dce1da20a1c807130e1d7c5358333027623e2052c653003e185c14f884b0fb620ac1ac85a70bba029431687730ef21dd43cd86ed0eaa0a04142814304ca098403782c6814b007c2d3829f10961774052875d0ed2160c52f84050cf623e4161c5c101f2192a052c653003e185c14f884b0fb620ac1ac85dd0dda0a04142826504c210fc05282c30f360b1e33d87d111aa0a8c49483a107b619ca161c5dd0ea62ffa15dc1a5117e0894499838b04120c1a159c07b117d0ab614f89330fda061c4f64129878a0f1c0948094855305840b1827c85470f141e381dd01290a7e17982a9034a22fc1c380b7126224d433a8663126506ae1e5829f052e02b40d582a2855309cc49986050be20fac1ca866503d617ec148c9310cf624d2139c1a9044b24c433a8934838b19ec0f341a9817e068645f807b1269059e0ee81f1012d01e6499838b00f1036e20682ac817f007c05f862500b60e8409882dd0b7a28bc35583c90c960a4c04b8151015218d41058636817f02fc1d080b7126a0b742de83c50792192c0dd888909860d2440383ad114a0ddc4158baf049624a205fc807016e24d42de864b017e03e44948889044a06f433b870112661a7c1c881a1105502fe2de864b035220ac0ea88a5126a194c05b82e7105623e4261810d100e1f4446a8889125208341ff8225023e05941d286fd0e0217dc37787070e7e0d241c8838d066e0ce425f84bd1266212c13180bf09ea15144cc80db02cd06a62de864b0986043440380b7175e2224494811f08e606ec2fb83490fa502de2de886b03520a440e288a506e6026c0e782e1016e18da0e2c86b1252222431282910742016c403811f0352192c00f893505d20b7408686330c6e00842e984690dfa1c1c13985f7037a08340e242738ca6130c3e88349070e0e2c1c48339066e212c499882b02c2058c13182650cee03e447c834f07fe24b42b585a904e62b82148c1a910d6192c49a82dd078a0f2431b838b052207120d4c86b125206a432584c3111224d431282dd078a0f241c58373037624cc45283ad00b6201c086811f00421c0434f81410cee01440ee81f10152025a0d4c61310d624a4444864b126a007c31283a10396016c2e58807023e0b740868639035223e41a7820d07fe24b40df856b0b52026c2cd88a50ed21c0c01041a985ba21ac3258935035206f41c58290854b193c4cf42a38562025a0d4c5bf03510a4e0b6864a852319dc499428b86ea08041e281f1013503b60f5819901d90a1e1c48a3c84ff0e2c187423385ce0bec37789870756154c535823306260ea405381d081e31224263849a808f011c0784023808e008a026c047009909f6023897684f3011c23a4277808e0d9a139c04708dd09c602383a283a3011c0e8426d808e2bc2135c04713a1093e02386d68393011c35941a7808e26a20a9c047079901060238040829f2bb4244869307b504961fe83230e0a1fe2076c07b11cd017e321831b0b3d011e0238921004a19d433b891d00be23d4051c0f90191017e48680a31212131c201805f10ce028c484801f069e054a051c047124204940b58a95123a011c3628920811305ac4ea4087833219a2023c1a7008e093c48e408589fe27b2023c01f008e219c042818f029d02162de8be1110a243400f81a7010a24542b580ed0ece1cfc0438909008e219c22e845b097e047c40184e30202032405a408788ba116c2628b88810b069c00f890d008e219c22e845b0146242424484c509721ce44bc826b123a021448a85a911ea282c54a8803034a2a6c45d874503790216135891d003e243422e845b034e028c48484c5091212e439b874b008e219c213842508460224043808508b22d7c0c7839711760cd40e4855484d7069c127c67b1249028e00f804710ce109c21284230112021c042824f123a16ac2d388f501462c32127c01f049e24542d489f911e9093e0d3801f008e219c012818f0cfe22ea0d3c90d034a22ec00f804710ce0e2c0d3880302da079c32583cb049e0c1a0d3c01f008e219c45d838b08ba116c18489ed019613fc0b789090992210a0bec66503d6069c0be8400835306a431c425182de199211bc05f046d03c61ac80f080470cac011424b86560aa2121c32b0cad02f61b780bc83430cac0d0405b8266016a040c4d7010108d62ee839a84670cac16a422586560a4a111c32b13c507d62a681f48433153429a420d8a9a13aa105c54d090507f62a684868027159c00941fb8aca004a0fbc563002507ce2b4801283e307c400941dd83ba004a0f7c51b002507ae28c801283d3157400941e783de004a0ecc5590025074e2ad8012838b157c00941bf8902004a0d4c47b0025069e2ab8012833711e400941998a52004a0c9c4770025) (ReplayFast.packedGroup 6 0x47c086801f05ea1d0406e870300422172044c01f02c6034443c87b503921fd40448871062e09d4261816b10da21ac199808b0ec102260b180bb011221aa05dc879062a03440b1886d07fe07243fa84d50b5621e430b840310c21ed42db885b05ea047c39c873d0e7615f44bc871d0eca1e8411d823d047e03ac2a883d503da1e5c42e863b043e0eb43bf8673017615040a78153015507260b18319036705b44ea41638cf621e20a4c32503920c8a06ec87900f6217c06e873912f203ac43b844f01262062075c87900f6217c06887ed044207ac0bd8add103221c406c898481bb21e403d885f0a7a19dc38588770e820de4353820301ba2062068c0d110ee06cc43284df10d621b424480f910f214f40b187f500f6217c42d870b0e7225e454d881907220376075895e81a306cc4328bf501f1022e1ef848912f21d544c284990292022c06e80d10a1a09da16cc2d9009d0c6e2978a9e862f0c5c42f807b10f10c660b68310862f21dc18b816d02d61fd4436886b063205ec40c80d906350c6618b816b10d621b40b687f510ee0c6418dc347003d0c6606c873310310c5e2ba887904eb06cc312807b10be007c13a83158cea21da188c31110ee21e40d9807b10be007c54a827590da21c4201887512be0c3c199821b0ec209d44354311804a2a5433a8874857f174c2ee82ab9052013a0e4cb3904d9053e2a284c9029e2ee40e441b393ee219207ec3c707962b2c0d982ab012d027604e80fd0d8a20da10cca25057d03f61df81af0e8a0afc03c866301fa1fc400f88310ba608641618825105a206c26a811f011908661df87450c4a19940d783bf0e8a0afc22882191716182a04ec831013a0092187c5d30bba198c0d4c38f009d027640c830f106e06a400f82e70ca620b42b583330ec21d5435b85610912013c415838f013906a60d48824861f19d441c42bf938a0d9415f876c813b199414c809c861b0dd41c788b086130dfc12842ed891a122c13e429f86b2194c4f4818905510a4624585050931078e027829f052222fc1c880bf00f2024c00f8931111221ac45282e506a6078c49686650cce198c2908712852322fc1c8829102f6059403c83cb078e025460481b7100e05b40fb4291917e02fc148429f94220a7c42f8397147a249c183429f853e0bcc34684e30d310a7e02789cb053e0e441cb885f070a22641738349001e05ac085824f11890a7e1c88014849f078c00f424b85b6026a004c29f0011091e2bc898112f905361f0827c81d305941e540b1878e0f140ee80b0809f03a442b8609009d03a6127804f01d20534428824710760e2c1258817003e06bc18482ed1096064442285c10c96065c087866483230e2c370873112fe064413742ed938a04243a4424b848e20ec0bc838b035e2c8c5924247907a03a419582e5048e205c4268391020621641d0804f01d22a84508884a848f213407480d7009e071c1df84cd08e6092c1d08349078a280c33d8858829b013c074814d102e071c2db80250c9620f426189d9109a20ec08f80d707de0e841d6811304420de43f68ac5061905361c886630cca1484186404f803e053442b824f01d21ec402784c302d621344258489048e198c330838b09fe20ec35080231079091e41e85d3009e05ac42580f9108a2134261814d10ae03a408f82f5011a1d04428834f0df20c3441d81eb048e088a027c0e9107a0094426811f061e174c027885105da212c264808d05862112176c14d10ae093c074813302de09444f682ed1075013e127814d10ae20f4012884d061e03a418681eb044219944f6883f069220ec1d687571096013c325430f829a215c12780e9016e1fb4331884b107e0d241c583ad0eae20ea186c5ed1305013e2ff804e829b1b140a642fb80461bea0a6c84d10aa16f41618845029a007c325816b109603a417a883c829b16f4127864b02d6212c0748133021a1d0439c86f912f2113c40b8165012617dc41f834915e60532127c2fb1081047626783ff09de12f4318824f023a2f3a182c1310e2103a607487f2809f17b42c2804f0a3a12aa074c859003e03a42db88510b8221142de885500f621044d081e7060a212c186867510ad0c3641e856b001220fc42682e90ca61224323430582da19d442b821b82de086a074c01f05260c1442c807b1416192c41e8841108a138c42689a101d20ffc42584890e2220fc1e0885105d2194c39f856b0e850c1614988570cee2162176c3490fe60bec4208379072220fc40b885901ae20f442683ad06560bb217dc07b10b10136038806f05d2013217cc70905a622743c785790882197217bc61b04ca1ad4373833c835b16a40d642ef86a6084c34142e183e20f2216fc3ff0c2e19cc3d287a30e7e1d9425c86410aa10b5e31b86390b96072a16ac3c9078a05941ce42cf8992178c61442cd89aa06b200bc5ff0bda005a135c24f179d058e505886482bf058c0af826a855f0b9c15742c787ba1794570417583ce05d40ad40ff85ce03fa162c953057b19ec4a742bb929e19d44a842b389d223ea026c1890099092648189310492253a034c06914090abe1a98c1a83f710b40cd81fb036e1002156c19b07f103f61c58a09035e1db41b280fd04fd0a9e153837306f90a9e1b48898853f0b2c09c42539322094c3fc8899035e09fc50487be851f0de440388110fda)))) (q (q (ReplayFast.packedGroup 6 0x244ea8903009e256c4a780b506d6142c10980cb14b9002e01280210226024c41a828d00c221d406b8bef11260b9449e8083077e030400587ed12b619dc1b780fb05860e8448183c703762d6a060c0210226024c41a828d00c221d406b8bef003e224c1a4837906ea256c027867712fa05ac16186f513aa240c4bf850b129d01865118373138a225a010c0211125016e1788161019a12440608741097900860128021106a0ba4146893d01061f941d68653042a016c030835d01f621d408a8a6b17ce04ec11d890301c6133c4a7867702d6007c07a812d047a15ac2d481b9112e17bc1838207070e097c02783370bc600a417b82f904e1045649e86fd0dfe1c1c3b2808b0cee097c0b582c3003e03d44ea89030372225c4a781d7132e17ba07dc0d706561f4a030c08312b603ec43a8bef00c103ee0d7838b138a17bc04ac89704fd018606b83550fa5008614680830036017443a832b004a008437e896d00c228444ad40619332032c33b814e80bb224c030837702260174563821480bb01841bb81130722256c00d8875071a013c1a4881111260b94505890300ba18240b6405d8c9e2754325894f155a169400f821307be15ac02e82ef092a125c308406190220784030889b02060d4421880950596077a04ac95d03c2226c1a88a0b05a2025448181b1036e114c06580c709a219dc4ad801f127a0ffc29e8c171085031e0b6801303ee111c242406190220784146821501f6138c1d0811502aa056c3eb80c700c2114a00dc389147a2894591801a836723240d9802505da03c41e982b3129d0bb63958737127a14f449e8a0b003e1a1448142b394a20acc4fb8902852b0a542bb8a12836705b40d989d5129d06ce0b6864b0b4a079c072801f1416240c1ef893d130a0b8c26383ff0e6214dc38e88a7002503c60d288c901e2256c0f68811127a0f4c0d940f181e22044227893c81e31444072893d07a603c40b68a1512050b1e33b895c852b01543ca872b041e085c32782e714261a1c2eb85e105d909e639a86f9034a232406b82f304d60dac1aa804f0226224c5f78a73041202b20f6c887009e0dac0f6826b8e6a1be4111889283db027c0f6890301f227520f6c0d7127a2c8427f81ed0442044a0f6c2f305ce007c01283ff11262fbc1d681ec813f0f4c49e40098012027a133c295009d08e603b804e846f01e443541f582720f220d1c38b13da09e4331417f8196039450687f482a70e442fc4005800a09c2070c46b058d001600280e1046d048e61584b881330e540274091812202640fa403d807a06943fd403d82fe03e40b58267101a00f43308199047100f6133880d062e0de43fc838b0fea05fc0b5880707221fc45d7838f009e202407c8801098600f440885ff0bda006427687f70912048c377872b01fe127410483d914cd048e00f83ff0b560b9c24487a90e6e1d7c25e812302a6127439a873100aa1be438e80ff080e0844236873705a612243d487fd003e0ffc34280bb097a068c135866f053d099e1878267062b28ec0274267861e05fc0b5880901f2200401e8811100e27b433287f50722084c3f88baf04cd0c3e0bf816b100e03e440083df10121224261803d102213fc24c830f0e6225fc137801e82ff007c0bf866502fe0c5c40687f7007a20440bd816f062a1fc44038299009e0c643fa8809102a283406581b50586200218cc2e5175e084c2b0836b14b90c5e33289a5062905fe01e881107220e2c1bc838f0fe21fd43fc804f003e05fc15789d5101905fe0658baf02de12b201ec81500f61fec0bf8317014620044f687f506f21fe4173865307221fc400f8a95098605ac4048807175e1c4401e880c862f19940bfc317062a17a440a807b0ff605fc2de82dd0132107a18bc1d315290c560f5831485df0b9c177431583320062188c52f0cc10c160f58848827f047c264813e851b02fc498427792ba01ec007427592a601ec462422987420eb41e28375022507b6244811f14d6132441141c9823e037c26488d282c7009403d88c0829f05ac0c584ac82370b740a288130926041448281490a7a0ffc34287390e7a1d543b2814f12a20d3c11480890a460d8c1fb80d5106e25ac31b81cb0235053e0eb898f048105262de8654828b124c29e8105120a2254099870b041a1cf44ea8a950eca25444ad8333003d041644a85c11416192c409813b0986137c08f8933004a14f434d87410d4e1c0c1018021020a20da0a0c22b009d03ae30980dd8c6e18d406acbed0415034614687fa817715c41a6408b85d20eb419e4089803e022443a85bd011621c42b580d10b5221e4044887500f6217c05d87f506320c445da886d098621ac29e83ff07be12241e08aa30e7a11a43b2859b05ba2af205dc08910ea21e403d885f10b6034404588710b5204cc05d886d152a0b74086816b178a21ac11d898d07a102ee436808910ea21e403d885f10b6022c438856b01a216a4201853d023e102c4d7861305ba08ec31b8635028a082a045c08910ea034443c807b10be21843da85af10b6022c05d84c3003e0b7443683ff01ba1fd4086811f0b021d0435387030102008408980931032071c208814101aa014412d823b029103760458879011221d42d78bb5060a19dc43b40bb81122a5443a408b811221d454a8879011221d442d80d102da05ac3fa886d10d6) (q (ReplayFast.packedGroup 6 0x6940078065021a03ec04882410eba1d6c37c899b00ae12840428088812308241098a2101110206409893f112a03644c2872b0e6e0bd400f4071803e18940d2800f000a01640388065000a00f431281a5001e05ac14684c300b20b74040882d072203a2040c48903f20e2c1c8808910361eb40b940718c4a05ac146806510261fa444a893f106e05cc0b2808900df0e242fb4059800a028c31281a5001e019400f806f0b5e192c01284c302d60334146871110261fa44828895127e0bd41ff811f021a0d3c3a080890df21a9c38180df03921b7c111813d00b20ec41d7836b03a101be31281a5001e00144a880531062012e31281a5001e007c032880d0b7a043454a82dd0586130c0b5888f11fe24e4146811f05ea0ffc06c874111a61a9c028813d04b62fe40dd82b50791001631281a5001e0194012800500960a340378071101a134c0298831038e0364086888f1272047c29e826880a70e442ca80530cc501c631281a5001e16bc38887c716be17cc32583910b1a043c06d406f8c4a0694007804b051a009400f811b127d012e31281a5001e001400f802500ca01bc40989510fd223b449f85af099a192c44a84df0a46047c48283ff0b0204341a782dd01aa1d0404481270d4e1c0c36f81bb010204f4545826d17b6033c20d40058096001431281a5001e02fc037c625034a003c03285bd152a0b7426f8a11063603540938091083d001631281a5001e007c2b58005004a24fc2de82dd020a14f444a89050b5203ac205404b800a009431281a5001e012c0a2893e8097124c0028625034a003c032804b01120e2c54a81bd0419012e31281a5001e03ec025849300ca083454a404b8c4a06940078065080616ec064813b009601bc0de83490722141c40d406f8c4a069400780c9105a0e440de404b8426037c26981c70a12015c1b5861d12161bdc02886c10d46012c0c08183033e01c4037804105ba0a845fc4005804a18940d2800f00ca204c0a9801f021a2a5407d87f109861fdc4048005092614240bf8489041a126c0de873507160de437c8089073e044a002c53d098615ac03281530fe203ec3d48625100e0a3c26f81a302262004044865305d216a41ff839f024607fc07086f9030e0012032c5bd0c4a009403d800f02622a5416e816d015207d409c82dd17f2049c032820b085e072c31a40a9952a05b416e81310b7a06cc1e48151015203720d9ca9502da0b7409885bd057203720d5c35706b606460108088830f186c2a3416984821d6c38f87530e6e0f7c1ff8169098e1224342816d080e153c1f44173899e122417d412b9272141c406412785ae0f2204cc6650d8e26940f588e680bb19ec00540218042069400a80990043008402e40ed891204aa02ec05d060d02660d2800f119a049c04c866501da02543314161826e0342027c887009d056e114804e82ab09ec16a414f84f6078a097c30d009d04b6392804e82530a2c02740ad815a013a08bc27b030d045614c804e8207079402740fb853a013a07bc117009d03ce13d837a81c7127c02740d384f605ca066cbc9009d0306069804e81572874027409f8592013a04ac5f1009d024e144804e81070e64027407d85a2013a03bc27b00f901d614d804e80c31814027405f852e013a02ec227009d00be1c6804e80430e1c027401b86e603cc1258128801709dc1df800b0036204402e8835036621d4010895b071606bc504807501290086005801b10220efc02e8835036621d444986590a2200840b682c3003e275449e890312ba253c24484c702d208741ef856b093208243958a2305821a1a010c00b0036017441a851110220efc0d988751126124c00f8a0b12060d3c49e8821129e12241ff856b07be16a41f4849904121cac51187370ebe044c25e805f01ed006e01088750036253c1a789d9058601844ad401b804221d4005801b106a007c06c84930fca15d42b5802f12b6144403b82c3127a240c26484891642092417183ff07be16a43958731150a1cdc3af871d0bc212f42cd80ab044a101a03bc02f12b615d401088750016006c41a801f077e018448186e10e6225fc120826f0412174c556804f140604bc1c381aa80c3008443a83bf0cee11c2017c02110ea002c099801b106a007c017872b0e6a1cdc35380610322240c09d893d0406224a030c00b003e0b0c49e890305ea224a017c02110ea002c00d883501b200bc161893d130a240a017c0d90a122c8449e402180160084030894f005e01dc4ad8279013d01de030894f058e00ba030c00b004203c40f6873512b6224c37c836f044500be017811300160084161890309aa037c1ef806112b614441b7826b0941018606f827914b20882017c00b00420b0c48184d501be124c1df88e90fca01840278a03005e253c1ef805512b609e44c2893c80ab193c28884a10e6a015437c8795052a03fa017c5b7045609743ff802f14cd0186010800b0586240c26a80df0fca01844ad85110bea253c49e80f10046224a030c00b0042037c0f6801f00c2253a010c00b01be0bcc1df87e5106a0084049811311262fbc03b8353046624f203bc3bf009e280c1c680e880c315ac1ef85a905dd00861798bef0126044c173800b0c12256c1c8810312ba0e844498aa11279002e449828d0042044c030887505ca024c00f8835001620442718a0b00ee) (ReplayFast.packedGroup 6 0xbfc172800910f9006e012807b0266006c068408197fe082410982530111018e08182ab03d608e40a34007804a19ec012802d0092018c044807b0d8a232c040823902260b9c329816d0c9616940f388ed0fd2000c03e82c3003e225405583cb0792056c482856b0c2e031c1a488b307be14dc0db80e50ce6025c34187a70f3e0a8410b820f0dce1d5458c808b04de171c0034081804a19d400f802502da192c2d28049005a018c0448213127e05a404040638042177400f8675127e282c3b88904809301240b6805d80060174012404994160122020c1a9022a010418286648093000c00580250cea0122009c1e70006031c009808f0166030a024c0030092275416240498092275413a4049809200b4001802503ce007c005800913aa044c47f888f1272194c1d684c705be14dc0638acb145d01264ea8950805b01c4012807b0006002c0168933117e007c505892911f219ec0b681e713aa24b419987610eaa018c01bc07d03520f2a016c003001601c4012807b09c600b4465810b141619ec271821a805b009403880370006002c0168049010a01f40e283ca8093138c001800b04a21994331851d141627540a58009016a044c077809101c60122016c025006e000c005802d03520de4089809189c6007c0018a0b13aa02d410d80cb055e0b12016c02500e200dc27180030016007c44a8617010a04bc32983ad176a282c4ea893f1686241405a8149066603bc0f3876302b21e8401680c6810b007c001800b176a282c49f8b430d4a241201bc4e30006002c03d81330112034433d80368103282c4824071804a01be33a8064806f192c0448237020205d41858037095d0196001800a80c7000c498823713aa007c2b0892c805f00bc018405986be0dac02bc14f0061012e0b2803080830664096403f902624fc36988b08063010400f80311062000c41a809d103a00fc02a85dd004a0b0c41283bf105a0ccc3b0875509e209bc044804b1055015603e8128807f00fc012404b854e0862018c003106a00c441c867b001b16dc16189d502d6299c3ff800d02ad00c60188041903e01ec41c4031845e02240a085b70f5a0efc41c803102260d4c325881b105a00fc0b6816b0fe201c4415403f8006269a018c21f04621db40a0807b103e000c41a80170cea20da00bc7ed06f2034c00b401984ae088a008c0df0a220dbc25089b5044500160188222800701940088809003e18940d2800f0022019400280250cee2a540b5828d0912000c3f882dd01d20e24044816507920e840ea81130082130c08685bd007e100c1ff812708d2066c0ec81d3009620344e085e7003213f40ae81b105d60ef410482b504a9012e1ef85e31879000e31281a5001e00440028065004a19dc54a816b051a01bc261810d0c9a00fc20180030112008400f834f035a2032001c4c3000602f2008c025000a19dc31281a5001e004405f816b1529004600280250c9a00fc31281a5001e004402585e300aa022400f85a904de018c3a980af0e6e0bd402c882c80ab178c1ef80df0426015437d86450c8220145fe40558426178c39a87310df225fc05c8bfc809700fc00883df0c4a069400784d5000a01bc032802105b20104044812901be044c02589850e6a1be40868af280971f5446c8055105900462de8493007e100c31281a5001e00440668080802318940d2800f0b7a192c249806f000a0094326803f0806196402582f301be0044040801f0a4627042f3805705ba021440d8ad903aa05940f781130a020554093899907420764377861909f9021631281a5001e0b7417980570b7a01bc012803f0806001432c806504460b9437789870e6e0bd441681d5024a055411d8acb17aa096a040c04b002218940d2800f00de1f7449c883103aa044c447807181be0cac11940118b7a00fc26a800500de00443ee8939089e008c4474011800a144406f82f3007e135424980250c9a100c29189c10ba630a4509801117e205da025c0890096022401f84030c4a0694007834f00b220c2025c03f08060d3c025406f800a18940d2800f069206ac0588113013607c40e7406386e20b3201fc025000a00fc33b80a2807f241c0028677007d015e032810c807f241c0328801000a18940d2800f11f600fc0ea81130356015c47f85af0c96220c0b583ad051a1d5c0448389050e06345cc871480af18940d2800f007e059447d857500ae122403140578aea00fc31281a5001e059402b8063817e05ac0c581f3095609641564057803e15ac01f80410c4a069400781d502260014483864d00ca200403180570111018e31281a5001e00fc02cc16500dd015e06f82e716d618aa020c625034a003c16c802f01d100fe41288fb000a241c3268065100218940d2800f003e2a54261816b051a122406c8511007e23fc2d78523019a27041b88438807f0014227872b091215ac343803f06e20b3a01fc625034a003c01082d90252140404440058c4a069400780050146015c48288fb00e2209454a8057000a028c44180651002047c482801f00b218940d2800f098605ac146848901b2043416e80fb012200fc04482e506d6090c03180e70eae0c4c0ce80a7047e010201fc03f03d227b2038c165072205ec2ca80b10c5207ec3a34057952a01640028625034a003c03284c302d60a340388081007a036400f83df0c4a))) (q (q (ReplayFast.packedGroup 6 0x2043bd87090176010202dc905071606bc4e2822d0e2900f601280650cea0224012807b001e0194000803d000e0174004805b04a201341bc80d702260abc00f405b8002084c023802500ca1774482801f17fe1a4449f403d811200f40238883003e0004109802500ca17745ff87530ebe0ccc445403d80020224109804700ca177402e803d00b624cc11a87530ebe017c00f40618fd20a4c0048173127d017e012800100ca0ccc49f405b80020194172804d06d6093c02cc32b000e0022026c02500f6003c024c0a90146199201ec2e5120a23e4003801f007a2ffc19580df0409011e02e82c280830f9c1f2829e806b0d64024808a806304cc09d8882805b000c4ad40239002220c06b832b0f39007626484cf11f1002601e8812800b19ec03240018006009415d827500ea0004003880d003e011c43882c311fe24e400480051259004e26783ff00b6122437786f712e60a0c4cd80bb0ae600b450c86930299004626783ff00b60b9c24485ab11c62a6437786f70a0a143c05582831336069c1f08a18801305ac10d40018002001c40683bf008e21c43ee803500b2004427f888f1272037c0044001800e000402388710352025403088490f7a010402f8665125a004c4558355111e011c0958870802706a405680930f1900260118b208003001c02388710fda22ac000866109fe198c08a8353101a0024496801311fe007c49c8005800a223a009c0a3008e21c440680d7111e04ec4fd86f713362c8449c40098006253c12280b6800300244248001062224b2000c88f001221240128001012e021a000c1a90fda22ac1d68653008e21c4018835505ce039421d88e10fba025c0cc809b13f61f4c37786f705a60cf44f4804d031209941548013003a0844050800100ee1a541ec83e108ae064c47f409b808e21c419580071019002603a8008812f000c15e408583b6025c3f6407f878a0f1c04f8166808f000c02389510d8a253a034c38b0545011e0d288c5071619940d288c500ea24e40348079000e2034264838b0006253c01088e10fba13fc05480d90cc6009403f864b003e223c30b811f0b820a8c47f83a1012e0bd453e88ab0e821b3c39583590dce011a03fc1a5118a01d41c58663004a001c406806900f202a406c84ff1272008447087dd01f207a447f83c70742025c4558359003e223c17a87410e721b9c36c8979008f0214023407580060b12034c1a5118a0e2c001894f048a094202fc6630cca1b1c04a8069109100ce03a805f006601fa04cc37300cf289430f4039830a00e2028c2b70b9d00e631b825d037e01aa01ac11306a60222018c0a3013a19a2008c2210021005620e841900ce07f2007c0250022232c33a800e80230094007867b003e00c442f80110342003c0b5816f0216231400a85a70ad612ac25680b704a221f41ec80cb0ba60d241234031804a00440d0800f0062042c33d816a806300c445c8025001e19ec1614031918a034401280110342003c00f88c10cf60ccc184876911321c0c43e81610189005600381068023230400a88b9015e217c3e0887d002223140b9809a802b004446280af10be001c3fd813b10fa037c1728015006202bc42f80df001e1f04012816300462c8433a84ff0206232a018c0af10be003c10982fd0dea25fc2b0801e802b048444c80af10be0b9401281630ca60eb40764011815e217c3e085b70062001c3fd8015006a0d2404c88cb002203e409d887d11820b9406f84890992008c0138a491642264c1ec865b0d0e107435f8051027d004601a8015000e00c42db80af10be0d2404c80f30ff61a340084035802a001c3fd801f015e217c0b182c310fa001445c4011892616443ff80f707b200d401c8010806300c404dc0070ff500c643e801f001e009430b8163041202bc42f80df099204dc08f867b14e61bbc53e82c31171004643e88b909aa232c057885f0022037c018897d0dee266c50c88c080630d241f8809b0062182405340af803e00940e682c3015d02362ee826f0eb61c7c1ef85ab09aa0ffc1a3808d026a1022057c8b901a20084007887d069e23142ee826f0ea61cdc17a816281570ffc39b875f07aa0472046c5dd011901fe0bc807e80ef05e403b4031832a00c2054c17b0061029e0f7803081470e44018409d8a6600c204dc171006101ce1ac807280270d64009404d86b2013204bc379022d016e08c805a81230d5c15240238992008a046c4c70119023e18a81a0810b13540884083851a0682022c0031205010e021804515161ee202bc0d701be015a023c2e9009a0fec023408185d21ae2029c0030aea014c018827901e101ce142828100e60802034c5210061018e494811f11110126131826504f900b606c83d6803705bc0a14013866e27a4130815e801307ac33040078006002c00f8007004a01ec099824502da002400d808901a20e2c0f3817d01fa01a4009401b8012044c0038245009200b4012801b00c605ec01880e50102079c01b4063804a00b40248007048a0024089801b00c61994041803101ca020603d88c1036a25ea031c16d03ce06a40be81f6803715ac03d8561055e1d4c0728283006212240bd8733118100260038245004a012403d813306620afc03180810ea61d743af86f900120884460833312f50026024801b0112084c016802500f605ec01880e506d6) (ReplayFast.packedGroup 5 0x13401e85d3006600dc172803b05ea1ddc3ac801709da044c00d812500e601ac1a5401580c60052007c0890002003402f8209112a25c4261816b127e24cc08f80df001e1bbc5394023800a0184006401d800a007200cc089000200144008027003a23e402288830cea2414024836b00461bbc00f8737130e022419582e50002017c26188fb023e1d5c00c8489155e2a2c338802a804f0004022804f0cea241200ec16b00bd006e16d8acb05c1005600f892914fa23e2007c01f120a29f449f400383862c2a000c00f003600041c5864b00ba065a000c2c3004a022401380150cf6006c00789dd0006020c0008810801f0b0c0078024802b137c00e801b0006005455c84aa806300c40524037806e00fa007c609001d00be017800a8003014c000400d801a0002033cab30001005e00b800080c30504000404f809e000202fc9d5000101764d2800080b7063c00040558cbe0002026c9c10001012e1dd8000808f093400040418ffe000201fc3b7000100f62f68000806f087c000403384620002018c5ff000100be2d98000805316dc0004021845e000200ec3ed0001006e2da8000801f19ec016400180ba0074012802900f6003c00080211266023c08a801a80430004014827280030074000802f0042001c03880890012019406f832b0062007c1a38bf0805f001c00e802500f6003c019804b005e01f41e540338066009403d800f003a0152019c113000200cc28880370112039404885db00c900de00e802080670094000807b001e0074004819106aa2bcc37b899b006600dc06c82c3120a261449f4033803a009403d800f03220d5457986f512fe1bdc35180d9000206ec0ee816703e2030401e81a90006002c01f84ff0332060c03680410066099c2e9820917fe007a020c02500f6003c00e81a9056201fa01fc001004a01ec007801d03220c5401ec2c3169624140308894806b01ec00740298586001c012807b00ca0074038800f0042022401a8971005100d60d482508053007402a8113004a00044828895003e0eb449f8597007d007601280650cea00f4012807b001e011c032800100ba001c00f80090ad6169c00e816b00b603d40dc821b00ce042404c8303127e22541a4878902260ccc1ff811f05d20eb43b483270dce08ec4ce808a803b0004032803d004a01ec007805d003e169c2b580070012177403c801d07be09bc26a808d0ea61d6c49f87d511b20b4c4cd804d052201a406c8029010a1aec250888b022612342878034803b00f403c8001004a01ec007805d003e15ac0038009008e019448287c9119e23ec026801d091201a406c83a1010a220c089865305d2)) (q (ReplayFast.packedGroup 3 0x12000c6750cee000c000800b004200bc033804705ba01540288038800b000c0108001005e0704230804080070094003800500ca000c33a80088007007c011801901120efc00280650c2e01bc007805700920074001805918121ee443f888b001a082402580170226004c07f4003803e00740448023000a0064032861700de003c024836b077e015c2d58001001a017c10484c306021bbc4c3875f00860f3c00a80030096222c00b80110225000e00f800100ca185c00e80050032008c037800f00be130c044804906d60efc02b800d04120c0437780150dee1a7c00185ab0ebe0f3c4c380430dea1bac39b80310052) (ReplayFast.packedGroup 0 0x128035004a000c010800d0cf60004001802d00b6002a000c0010cea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2460968 : (runProg 6 (evenMask 217) (s2460968,get4 s2460968 0) p2460968).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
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
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  intro h58 h60 h64 h84 h92 h122 h123 h124
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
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
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2460968 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3948,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u65 Z840 65),(R (R Z1817 u107 107) u115 115),Z2797⟩,⟨⟨(R Z296 u69 69),(R Z4037 u91 91),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1098,Z2057,(R u64 Z3278 64)⟩,⟨⟨Z482,(R Z4109 u115 115),Z482,Z482⟩,(R Z1314 u58 58),Z2330,Z3578⟩,⟨Z675,Z1534,(R Z2566 u58 58),Z3839⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3966,(R u1 Z37 1),(R u1 Z37 1)⟩,Z895,Z1870,(R (R Z2853 u115 115) u127 127)⟩,⟨⟨Z334,Z4054,Z334,Z334⟩,Z1129,(R Z2143 u58 58),Z3336⟩,⟨⟨Z506,Z4128,Z506,Z506⟩,(R Z1364 u59 59),Z2365,Z3663⟩,⟨(R u7 Z722 7),Z1553,(R Z2619 u59 59),Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4002,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z938 u20 20),(R u37 Z1910 37),(R u57 Z2926 57)⟩,⟨⟨Z410,(R Z4071 u107 107),Z410,Z410⟩,Z1196,(R Z2196 u59 59),Z3433⟩,⟨⟨Z571,(R (R Z4146 u107 107) u127 127),Z571,Z571⟩,(R (R Z1496 u89 89) u125 125),Z2394,Z3724⟩,⟨Z765,Z1627,(R u124 (R u84 Z2693 84) 124),Z3909⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4020,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1025,(R u101 (R u71 Z1988 71) 101),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z457,Z4091,Z457,Z457⟩,Z1228,Z2264,Z3500⟩,⟨Z605,Z1512,(R Z2482 u128 128),Z3786⟩,⟨Z796,Z1727,Z2770,(R Z3929 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3952 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,Z864,Z1842,Z2801⟩,⟨⟨(R u7 Z316 7),(R Z4041 u91 91),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1109,(R u57 Z2067 57),Z3317⟩,⟨⟨Z486,Z4114,Z486,Z486⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2342,Z3593⟩,⟨Z690,Z1538,Z2583,Z3861⟩⟩,⟨⟨⟨Z61,Z3970,Z61,Z61⟩,(R u84 Z902 84),(R u37 (R Z1888 u5 5) 37),Z2862⟩,⟨⟨(R u7 Z340 7),Z4058,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1161 71),Z2161,Z3341⟩,⟨⟨Z515,(R Z4132 u107 107),Z515,Z515⟩,Z1395,Z2369,Z3689⟩,⟨(R u71 Z736 71),Z1564,Z2650,Z3895⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4007,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z997 84),(R u101 Z1934 101),(R u124 (R u123 Z3086 123) 124)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4075,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1210,Z2227,Z3439⟩,⟨⟨Z581,Z4151,Z581,Z581⟩,Z1500,(R (R Z2429 u107 107) u127 127),Z3756⟩,⟨Z774,(R (R Z1657 u92 92) u128 128),Z2722,Z3915⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4024,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1050,Z2011,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z462,Z4095,Z462,Z462⟩,(R u57 Z1248 57),(R u124 Z2269 124),Z3530⟩,⟨(R Z625 u5 5),Z1516,(R Z2487 u128 128),Z3792⟩,⟨Z800,Z1749,Z2781,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3956,(R u65 Z25 65),(R u65 Z25 65)⟩,Z881,Z1857,Z2805⟩,⟨⟨(R u71 Z321 71),(R (R Z4045 u91 91) u115 115),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1120,(R u57 Z2080 57),Z3322⟩,⟨⟨Z490,Z4118,Z490,Z490⟩,Z1343,Z2348,Z3616⟩,⟨Z701,Z1542,(R (R Z2591 u113 113) u122 122),Z3874⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3974,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z906 84),(R u101 Z1895 101),(R Z2906 u128 128)⟩,⟨⟨(R u71 Z366 71),Z4063,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1169 71),(R (R Z2168 u105 105) u122 122),Z3382⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z4136,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,Z1447,Z2374,Z3712⟩,⟨(R u71 Z745 71),Z1572,Z2685,Z3901⟩⟩,⟨⟨⟨Z141,Z4011,Z141,Z141⟩,(R u84 Z1015 84),(R u101 Z1939 101),(R u57 Z3116 57)⟩,⟨⟨Z444,Z4080,Z444,Z444⟩,(R u84 Z1219 84),Z2234,Z3452⟩,⟨⟨Z590,Z4156,Z590,Z590⟩,Z1504,(R u64 Z2438 64),Z3763⟩,⟨Z782,(R u37 (R u1 Z1677 1) 37),(R (R Z2748 u113 113) u125 125),Z3921⟩⟩,⟨⟨⟨Z264,Z4028,Z264,Z264⟩,Z1058,Z2029,Z3227⟩,⟨⟨Z472,(R Z4101 u127 127),Z472,Z472⟩,(R u57 Z1254 57),(R u37 Z2281 37),Z3564⟩,⟨Z635,Z1520,(R u57 Z2499 57),Z3820⟩,⟨Z804,Z1755,Z2788,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3962,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z887 u20 20),Z1865,Z2813⟩,⟨⟨(R u71 Z330 71),Z4050,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1125,(R Z2138 u58 58),Z3328⟩,⟨⟨Z497,(R Z4122 u115 115),Z497,Z497⟩,Z1353,Z2358,Z3653⟩,⟨Z705,Z1546,Z2610,Z3879⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3979 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,Z915,(R u101 (R Z1904 u69 69) 101),(R Z2911 u128 128)⟩,⟨⟨(R u71 Z370 71),Z4067,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1175 71),(R Z2191 u59 59),Z3410⟩,⟨⟨Z554,(R Z4141 u107 107),Z554,Z554⟩,Z1470,Z2383,Z3718⟩,⟨Z754,(R (R Z1602 u91 91) u127 127),(R u84 Z2689 84),(R Z3905 u91 91)⟩⟩,⟨⟨⟨Z159,(R Z4016 u127 127),Z159,Z159⟩,(R (R u84 Z1020 84) u92 92),(R u37 (R u7 Z1962 7) 37),Z3158⟩,⟨⟨Z453,(R Z4087 u107 107),Z453,Z453⟩,Z1223,Z2260,Z3458⟩,⟨⟨(R Z597 u92 92),(R (R Z4161 u115 115) u127 127),(R Z597 u92 92),(R Z597 u92 92)⟩,Z1508,Z2466,Z3780⟩,⟨Z790,Z1712,Z2760,Z3925⟩⟩,⟨⟨⟨Z290,(R Z4033 u127 127),Z290,Z290⟩,(R Z1073 u69 69),Z2051,(R u64 Z3268 64)⟩,⟨⟨Z478,Z4105,Z478,Z478⟩,(R Z1310 u58 58),(R u101 Z2304 101),Z3570⟩,⟨Z652,Z1530,(R Z2562 u58 58),Z3832⟩,⟨(R u1 Z814 1),Z1761,Z2793,Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3949,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u65 Z843 65),Z1818,Z2798⟩,⟨⟨(R u7 Z304 7),(R Z4038 u91 91),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1099,Z2059,(R u64 Z3279 64)⟩,⟨⟨Z483,Z4110,Z483,Z483⟩,Z1331,Z2335,Z3579⟩,⟨Z678,Z1535,(R Z2567 u58 58),Z3840⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3967,(R u1 Z38 1),(R u1 Z38 1)⟩,Z897,(R u37 Z1873 37),(R (R Z2858 u115 115) u127 127)⟩,⟨⟨(R u7 Z335 7),Z4055,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u7 Z1141 7),Z2154,Z3337⟩,⟨⟨Z509,Z4129,Z509,Z509⟩,(R Z1365 u59 59),Z2366,Z3665⟩,⟨(R u7 Z723 7),Z1554,(R Z2620 u59 59),Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4004,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z940 u20 20),(R u37 Z1912 37),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z415 65),Z4072,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1197,Z2223,Z3434⟩,⟨⟨Z572,Z4147,Z572,Z572⟩,(R Z1497 u125 125),Z2395,Z3733⟩,⟨Z769,(R Z1653 u92 92),Z2700,Z3910⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4021,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1028,(R u101 (R u71 Z1997 71) 101),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z458,Z4092,Z458,Z458⟩,Z1232,(R u124 Z2265 124),Z3505⟩,⟨Z609,Z1513,(R Z2484 u128 128),Z3787⟩,⟨Z797,Z1728,Z2771,(R Z3930 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3953,(R u65 Z21 65),(R u65 Z21 65)⟩,Z869,Z1843,Z2802⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z4042 u91 91) u107 107),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1112,(R u57 Z2070 57),Z3319⟩,⟨⟨Z487,Z4115,Z487,Z487⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2345,Z3596⟩,⟨Z691,Z1539,Z2586,Z3866⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3971,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z903 84),(R u101 Z1889 101),(R u64 Z2867 64)⟩,⟨⟨(R u7 Z341 7),Z4059,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1163 71),(R (R Z2164 u105 105) u122 122),Z3351⟩,⟨⟨Z520,Z4133,Z520,Z520⟩,Z1397,Z2370,Z3707⟩,⟨(R u71 Z739 71),Z1565,Z2653,Z3896⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4008,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z1006 84),(R u101 Z1936 101),(R (R u124 (R (R Z3104 u92 92) u122 122) 124) u128 128)⟩,⟨⟨Z440,Z4077,Z440,Z440⟩,(R u84 Z1213 84),Z2228,Z3443⟩,⟨⟨Z583,(R Z4152 u127 127),Z583,Z583⟩,Z1501,(R (R Z2434 u107 107) u127 127),Z3758⟩,⟨Z775,(R (R Z1658 u92 92) u128 128),(R u101 Z2729 101),Z3916⟩⟩,⟨⟨⟨Z189,Z4025,Z189,Z189⟩,Z1051,Z2022,(R u64 Z3214 64)⟩,⟨⟨Z467,Z4096,Z467,Z467⟩,(R u57 Z1250 57),(R Z2271 u107 107),Z3531⟩,⟨Z626,Z1517,(R u57 Z2490 57),Z3803⟩,⟨Z801,Z1750,Z2783,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3958,(R u65 Z26 65),(R u65 Z26 65)⟩,Z882,Z1859,Z2806⟩,⟨⟨(R u71 Z322 71),(R Z4046 u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1121,Z2117,Z3324⟩,⟨⟨Z492,Z4119,Z492,Z492⟩,Z1346,Z2349,Z3619⟩,⟨Z702,Z1543,(R Z2593 u122 122),Z3875⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3975 u115 115),(R u65 Z67 65),(R u65 Z67 65)⟩,Z907,(R u101 Z1896 101),(R Z2907 u128 128)⟩,⟨⟨(R u71 Z367 71),(R Z4064 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1171 71),(R Z2169 u122 122),Z3384⟩,⟨⟨Z546,Z4138,Z546,Z546⟩,Z1451,Z2375,Z3713⟩,⟨(R u71 Z748 71),Z1581,(R u84 Z2686 84),Z3902⟩⟩,⟨⟨⟨Z152,(R Z4012 u115 115),Z152,Z152⟩,(R (R u84 Z1017 84) u92 92),(R u101 Z1940 101),(R u57 Z3118 57)⟩,⟨⟨Z450,Z4084,Z450,Z450⟩,(R u84 Z1220 84),Z2236,Z3454⟩,⟨⟨(R Z593 u92 92),(R Z4157 u127 127),(R Z593 u92 92),(R Z593 u92 92)⟩,Z1505,Z2439,Z3775⟩,⟨Z785,(R u37 (R u1 Z1678 1) 37),Z2753,Z3922⟩⟩,⟨⟨⟨Z267,(R Z4029 u115 115),Z267,Z267⟩,Z1060,Z2030,(R Z3237 u59 59)⟩,⟨⟨Z473,(R Z4102 u127 127),Z473,Z473⟩,Z1288,(R u37 Z2285 37),Z3566⟩,⟨Z644,Z1527,(R u57 Z2503 57),Z3826⟩,⟨Z805,Z1758,Z2790,Z3941⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3963 u91 91),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z891 84),Z1867,Z2817⟩,⟨⟨(R u71 Z331 71),Z4051,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1126,(R Z2140 u58 58),Z3331⟩,⟨⟨Z499,(R Z4123 u115 115),Z499,Z499⟩,Z1355,Z2359,Z3654⟩,⟨(R u7 Z707 7),Z1547,(R Z2615 u59 59),Z3880⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3999,(R u65 Z71 65),(R u65 Z71 65)⟩,Z917,Z1905,(R u57 Z2923 57)⟩,⟨⟨Z387,Z4068,Z387,Z387⟩,Z1177,(R Z2193 u59 59),Z3412⟩,⟨⟨Z568,(R (R Z4142 u107 107) u115 115),Z568,Z568⟩,Z1487,Z2385,Z3719⟩,⟨Z758,(R (R Z1604 u91 91) u127 127),(R u124 Z2690 124),(R Z3906 u91 91)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4017 u91 91),(R Z162 u20 20),(R Z162 u20 20)⟩,(R (R u84 Z1021 84) u92 92),(R u37 (R u7 Z1971 7) 37),Z3168⟩,⟨⟨Z454,(R Z4088 u107 107),Z454,Z454⟩,(R u84 Z1225 84),(R u124 Z2261 124),Z3469⟩,⟨⟨(R Z598 u92 92),Z4163,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1509,Z2472,Z3782⟩,⟨Z791,Z1723,Z2764,Z3926⟩⟩,⟨⟨⟨Z293,(R Z4034 u91 91),Z293,Z293⟩,Z1076,Z2054,(R u64 Z3272 64)⟩,⟨⟨Z479,(R Z4106 u107 107),Z479,Z479⟩,(R Z1311 u58 58),(R u101 Z2311 101),Z3572⟩,⟨Z659,Z1531,(R Z2563 u58 58),Z3833⟩,⟨(R u1 Z823 1),Z1762,Z2794,Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3950,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u65 Z849 65),Z1819,Z2799⟩,⟨⟨(R u7 Z306 7),(R Z4039 u91 91),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1102,Z2060,(R u64 Z3280 64)⟩,⟨⟨Z484,Z4112,Z484,Z484⟩,(R (R Z1335 u89 89) u92 92),Z2336,Z3589⟩,⟨Z684,Z1536,Z2579,Z3841⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3968,(R u1 Z39 1),(R u1 Z39 1)⟩,Z899,(R u37 Z1879 37),Z2859⟩,⟨⟨(R u7 Z338 7),Z4056,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u7 Z1146 7),Z2156,Z3338⟩,⟨⟨Z512,(R Z4130 u127 127),Z512,Z512⟩,(R Z1366 u59 59),Z2367,Z3666⟩,⟨(R u7 Z725 7),Z1557,Z2647,Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4005,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z944 84),(R u101 Z1932 101),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z418 65),Z4073,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1198,Z2224,Z3436⟩,⟨⟨Z577,(R Z4148 u115 115),Z577,Z577⟩,(R (R Z1498 u89 89) u125 125),Z2401,Z3746⟩,⟨Z770,(R (R Z1654 u92 92) u128 128),(R u37 Z2703 37),Z3913⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4022,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1032,(R u101 (R u71 Z1999 71) 101),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z459,(R Z4093 u115 115),Z459,Z459⟩,(R u57 Z1239 57),(R u124 Z2266 124),Z3524⟩,⟨(R Z620 u5 5),Z1514,(R Z2485 u128 128),Z3789⟩,⟨Z798,Z1729,Z2772,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3954,(R u65 Z22 65),(R u65 Z22 65)⟩,Z871,Z1855,Z2803⟩,⟨⟨(R u71 Z319 71),(R Z4043 u91 91),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1113,(R u57 Z2074 57),Z3320⟩,⟨⟨Z488,(R Z4116 u107 107),Z488,Z488⟩,(R (R Z1339 u89 89) u122 122),Z2346,Z3614⟩,⟨Z699,Z1540,(R (R Z2588 u113 113) u122 122),Z3868⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3972 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z904 84),(R u101 Z1891 101),Z2882⟩,⟨⟨(R u71 Z362 71),(R Z4060 u115 115),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1165 71),(R (R Z2166 u105 105) u122 122),Z3352⟩,⟨⟨(R (R Z543 u91 91) u107 107),Z4134,(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,Z1400,Z2371,Z3708⟩,⟨(R u71 Z740 71),Z1566,Z2659,Z3897⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4009 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z1008 84),(R u101 Z1937 101),(R u57 Z3106 57)⟩,⟨⟨Z441,(R Z4078 u127 127),Z441,Z441⟩,(R u84 Z1215 84),Z2230,Z3445⟩,⟨⟨Z585,(R Z4153 u115 115),Z585,Z585⟩,Z1502,Z2435,Z3759⟩,⟨Z776,(R u37 (R u1 Z1666 1) 37),(R u101 Z2736 101),Z3919⟩⟩,⟨⟨⟨Z247,(R Z4026 u107 107),Z247,Z247⟩,Z1054,Z2023,(R u64 Z3219 64)⟩,⟨⟨Z469,Z4099,Z469,Z469⟩,(R u57 Z1251 57),Z2276,Z3534⟩,⟨Z628,Z1518,(R u57 Z2493 57),Z3805⟩,⟨Z802,Z1752,Z2784,(R Z3937 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3959 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,Z883,Z1860,Z2807⟩,⟨⟨(R u71 Z327 71),(R Z4048 u91 91),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1123,Z2121,Z3325⟩,⟨⟨Z493,Z4120,Z493,Z493⟩,Z1347,Z2353,Z3620⟩,⟨Z703,Z1544,Z2604,Z3876⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3976,(R u65 Z68 65),(R u65 Z68 65)⟩,Z909,(R u101 Z1898 101),Z2908⟩,⟨⟨(R u71 Z368 71),Z4065,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1172 71),Z2174,Z3385⟩,⟨⟨Z548,(R Z4139 u127 127),Z548,Z548⟩,Z1468,Z2377,Z3715⟩,⟨(R u71 Z749 71),Z1582,(R u124 Z2687 124),Z3903⟩⟩,⟨⟨⟨Z154,Z4013,Z154,Z154⟩,(R (R u84 Z1018 84) u92 92),(R u101 Z1941 101),(R u57 Z3123 57)⟩,⟨⟨Z451,Z4085,Z451,Z451⟩,(R u84 Z1221 84),Z2238,Z3455⟩,⟨⟨(R Z595 u92 92),(R Z4158 u115 115),(R Z595 u92 92),(R Z595 u92 92)⟩,Z1506,Z2457,Z3776⟩,⟨Z787,(R u101 (R u65 Z1692 65) 101),Z2757,(R Z3923 u107 107)⟩⟩,⟨⟨⟨Z284,Z4030,Z284,Z284⟩,Z1067,Z2035,(R u64 Z3266 64)⟩,⟨⟨Z476,Z4103,Z476,Z476⟩,Z1302,(R u37 Z2294 37),Z3568⟩,⟨(R Z647 u69 69),Z1528,Z2541,Z3827⟩,⟨Z806,Z1759,Z2791,Z3942⟩⟩⟩,⟨⟨⟨⟨Z35,Z3964,Z35,Z35⟩,(R u84 Z892 84),Z1868,Z2824⟩,⟨⟨(R u71 Z332 71),Z4052,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1127,(R Z2141 u58 58),Z3333⟩,⟨⟨Z500,Z4124,Z500,Z500⟩,Z1358,Z2361,Z3656⟩,⟨(R u7 Z713 7),Z1551,(R Z2616 u59 59),Z3881⟩⟩,⟨⟨⟨Z87,(R Z4000 u91 91),Z87,Z87⟩,Z932,(R u37 Z1908 37),(R u57 Z2924 57)⟩,⟨⟨(R u1 Z392 1),Z4069,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1182,(R Z2194 u59 59),Z3424⟩,⟨⟨Z569,(R Z4143 u107 107),Z569,Z569⟩,(R Z1494 u89 89),Z2388,Z3721⟩,⟨Z759,(R (R Z1605 u91 91) u127 127),(R u124 (R u84 Z2691 84) 124),Z3907⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4018,(R Z164 u20 20),(R Z164 u20 20)⟩,(R (R u84 Z1022 84) u92 92),(R u37 (R u7 Z1973 7) 37),(R Z3183 u58 58)⟩,⟨⟨Z455,Z4089,Z455,Z455⟩,(R u84 Z1226 84),Z2262,Z3479⟩,⟨⟨Z599,(R Z4164 u127 127),Z599,Z599⟩,Z1510,Z2474,Z3783⟩,⟨Z794,Z1724,Z2766,Z3927⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z4035 u91 91),(R Z294 u69 69),(R Z294 u69 69)⟩,Z1077,Z2055,(R u64 Z3273 64)⟩,⟨⟨Z480,Z4107,Z480,Z480⟩,(R Z1312 u58 58),(R (R Z2325 u105 105) u125 125),Z3574⟩,⟨Z667,Z1532,Z2564,Z3835⟩,⟨(R u1 Z825 1),Z1763,Z2795,Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3951,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z859 u89 89) u113 113),Z1839,Z2800⟩,⟨⟨(R u7 Z315 7),(R Z4040 u91 91),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1106,Z2061,(R u64 Z3284 64)⟩,⟨⟨Z485,(R Z4113 u127 127),Z485,Z485⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2341,Z3591⟩,⟨Z685,Z1537,Z2580,Z3854⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3969,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z901 84),(R u37 Z1880 37),(R u64 Z2861 64)⟩,⟨⟨(R u7 Z339 7),(R Z4057 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1148 7),Z2158,Z3339⟩,⟨⟨Z514,(R Z4131 u127 127),Z514,Z514⟩,(R Z1367 u59 59),Z2368,Z3670⟩,⟨(R u71 Z733 71),Z1560,Z2648,Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4006,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z969 u91 91) u115 115),(R u101 Z1933 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u65 Z424 65),(R Z4074 u115 115),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u84 Z1209 84),Z2225,Z3437⟩,⟨⟨Z579,Z4149,Z579,Z579⟩,(R (R Z1499 u89 89) u125 125),Z2406,Z3752⟩,⟨Z771,(R (R Z1655 u92 92) u128 128),(R u37 Z2710 37),Z3914⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4023,(R u84 Z186 84),(R u84 Z186 84)⟩,(R Z1046 u5 5),(R u101 (R u71 Z2000 71) 101),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z460,(R Z4094 u115 115),Z460,Z460⟩,(R u57 Z1242 57),(R u124 Z2268 124),Z3525⟩,⟨(R Z621 u5 5),Z1515,(R Z2486 u128 128),Z3791⟩,⟨Z799,Z1732,Z2780,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3955 u115 115),(R u65 Z23 65),(R u65 Z23 65)⟩,Z873,Z1856,Z2804⟩,⟨⟨(R u71 Z320 71),(R Z4044 u91 91),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1117,(R u57 Z2076 57),Z3321⟩,⟨⟨Z489,(R Z4117 u107 107),Z489,Z489⟩,(R (R Z1340 u92 92) u122 122),Z2347,Z3615⟩,⟨Z700,Z1541,(R (R Z2589 u113 113) u122 122),Z3873⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3973,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z905 84),(R u101 Z1892 101),Z2888⟩,⟨⟨(R u71 Z365 71),Z4061,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1167 71),(R (R Z2167 u105 105) u122 122),Z3353⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R Z4135 u115 115),(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,Z1406,Z2372,Z3710⟩,⟨(R u71 Z742 71),Z1571,(R u124 Z2684 124),Z3898⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4010,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z1009 84),(R u101 Z1938 101),(R u57 Z3112 57)⟩,⟨⟨Z443,Z4079,Z443,Z443⟩,Z1217,Z2232,Z3451⟩,⟨⟨Z587,Z4154,Z587,Z587⟩,Z1503,Z2437,Z3762⟩,⟨Z777,(R u37 (R u1 Z1672 1) 37),(R u101 Z2742 101),Z3920⟩⟩,⟨⟨⟨Z261,Z4027,Z261,Z261⟩,Z1056,Z2028,(R u64 Z3221 64)⟩,⟨⟨Z470,Z4100,Z470,Z470⟩,(R u57 Z1253 57),(R u37 Z2278 37),Z3563⟩,⟨Z631,Z1519,(R u57 Z2497 57),Z3809⟩,⟨Z803,Z1753,Z2786,(R Z3938 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3961,(R u65 Z32 65),(R u65 Z32 65)⟩,Z884,Z1862,Z2811⟩,⟨⟨(R u71 Z328 71),(R (R Z4049 u91 91) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1124,Z2124,Z3327⟩,⟨⟨Z496,Z4121,Z496,Z496⟩,Z1349,Z2356,Z3652⟩,⟨Z704,Z1545,Z2606,Z3877⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3978,(R u65 Z69 65),(R u65 Z69 65)⟩,Z910,(R u101 Z1901 101),(R Z2910 u128 128)⟩,⟨⟨(R u71 Z369 71),Z4066,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1174 71),Z2183,Z3388⟩,⟨⟨Z549,(R Z4140 u107 107),Z549,Z549⟩,Z1469,Z2382,Z3716⟩,⟨(R u71 Z751 71),(R (R Z1601 u91 91) u127 127),(R u124 (R u84 Z2688 84) 124),Z3904⟩⟩,⟨⟨⟨Z156,Z4015,Z156,Z156⟩,(R u84 Z1019 84),Z1957,(R u57 Z3124 57)⟩,⟨⟨Z452,Z4086,Z452,Z452⟩,Z1222,Z2241,Z3456⟩,⟨⟨(R Z596 u92 92),(R Z4160 u115 115),(R Z596 u92 92),(R Z596 u92 92)⟩,Z1507,Z2465,Z3778⟩,⟨Z788,(R u101 (R u65 Z1698 65) 101),Z2758,(R Z3924 u107 107)⟩⟩,⟨⟨⟨Z287,Z4032,Z287,Z287⟩,(R Z1072 u69 69),Z2048,(R u64 Z3267 64)⟩,⟨⟨Z477,Z4104,Z477,Z477⟩,Z1309,Z2299,Z3569⟩,⟨(R Z649 u69 69),Z1529,Z2548,Z3830⟩,⟨Z811,Z1760,Z2792,(R Z3943 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3965,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u84 Z894 84),Z1869,Z2830⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4053,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1128,(R Z2142 u58 58),Z3335⟩,⟨⟨Z503,Z4125,Z503,Z503⟩,(R Z1363 u59 59),Z2362,Z3658⟩,⟨(R u7 Z716 7),Z1552,(R Z2618 u59 59),Z3882⟩⟩,⟨⟨⟨Z88,Z4001,Z88,Z88⟩,Z935,(R u37 Z1909 37),(R u57 Z2925 57)⟩,⟨⟨(R u1 Z405 1),Z4070,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1184,(R Z2195 u59 59),Z3432⟩,⟨⟨Z570,(R Z4145 u107 107),Z570,Z570⟩,(R (R Z1495 u89 89) u125 125),Z2389,Z3722⟩,⟨Z764,Z1606,(R u84 Z2692 84),Z3908⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4019,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1023,(R u37 (R u7 Z1974 7) 37),Z3204⟩,⟨⟨Z456,Z4090,Z456,Z456⟩,(R u84 Z1227 84),(R u124 Z2263 124),Z3488⟩,⟨⟨Z602,(R Z4167 u127 127),Z602,Z602⟩,Z1511,Z2479,Z3784⟩,⟨Z795,Z1726,Z2768,Z3928⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4036 u91 91),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1083,Z2056,(R u64 Z3274 64)⟩,⟨⟨Z481,Z4108,Z481,Z481⟩,(R Z1313 u58 58),Z2329,Z3577⟩,⟨Z673,Z1533,(R Z2565 u58 58),Z3837⟩,⟨Z833,Z1773,Z2796,Z3947⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2460968 ok2460968)
